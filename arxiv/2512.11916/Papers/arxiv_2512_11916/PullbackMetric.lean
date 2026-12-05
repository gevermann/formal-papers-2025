module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Daras, "Conformal
   dimensionality reduction / increase", arXiv:2512.11916 (v1),
   https://arxiv.org/abs/2512.11916. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11916.Conformality
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Riemannian Pullback Metric and Manifold Conformality of Stereographic Projection

Riemannian pullback metric identities, conformal-class equivalences, manifold-differential
conformality, and manifold tangent/curve angle preservation for generalized stereographic
projection $\mathcal{P}_D : \mathcal{S}^D \setminus \{\mathsf{N}\} \to \mathbb{R}^D$ and its
inverse $\mathcal{P}_D^{-1} : \mathbb{R}^D \to \mathcal{S}^D \setminus \{\mathsf{N}\}$ (Section 1,
Theorem 3 Second Method, of Nicholas J. Daras, *Conformal dimensionality reduction / increase*,
`arXiv:2512.11916v1`).

## Formalization notes

* In the metric-based proof of Theorem 3 in Section 1 of `arXiv:2512.11916v1` (line 338), the
  pullback identity is written with $4 / (\|u\|^2 + 1)^2$ on the pullback side rather than on the
  Euclidean metric side; the exact relation is $(\mathcal{P}_D^{-1})^* g_{\mathcal{S}^D} =
  \frac{4}{(\|u\|^2 + 1)^2} g_{\mathbb{R}^D}$, equivalently
  $g_{\mathbb{R}^D} = \frac{(\|u\|^2 + 1)^2}{4} (\mathcal{P}_D^{-1})^* g_{\mathcal{S}^D}$, and
  `printed_pullback_factor_counterexample` exhibits the failure of the printed placement at $u = 0$
  for every $D \ge 1$.
-/

public section

noncomputable section

open Bundle Metric Set Filter
open scoped Manifold ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2512_11916

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact
  TauCeti.Manifold.instRiemannianBundleOpen

/-! ### Riemannian Pullback Metric on the Unit Hypersphere -/

/-- The round sphere metric evaluates the ambient Euclidean inner product on the images of
tangent vectors under the differential of the inclusion $\iota : \mathcal{S}^D \hookrightarrow
\mathbb{R}^{D+1}$ (Theorem 3, Second Method footnote). -/
theorem sphereRoundMetric_inner_eq_inner_mvfderiv_coe (D : ℕ)
    (χ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)
    (v w : TangentSpace (𝓡 D) χ) :
    (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (D + 1)))).inner χ v w =
      ⟪mvfderiv (𝓡 D) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 →
          EuclideanSpace ℝ (Fin (D + 1))) χ v,
        mvfderiv (𝓡 D) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 →
          EuclideanSpace ℝ (Fin (D + 1))) χ w⟫_ℝ :=
  TauCeti.sphereRoundMetric_inner χ v w

/-- Pullback of the round sphere metric `TauCeti.sphereRoundMetric` along `stereoInv D`:
at $u \in \mathbb{R}^D$, the induced inner product is $4 / (\|u\|^2 + 1)^2$ times the Euclidean
inner product on $\mathbb{R}^D$. -/
theorem inner_mfderiv_stereoInv (D : ℕ) (u v w : EuclideanSpace ℝ (Fin D)) :
    ⟪mfderiv (𝓡 D) (𝓡 D) (fun x ↦ (stereoInv D x).1) u v,
      mfderiv (𝓡 D) (𝓡 D) (fun x ↦ (stereoInv D x).1) u w⟫_ℝ =
      (4 / (‖u‖ ^ 2 + 1) ^ 2) * ⟪v, w⟫_ℝ := by
  let f : EuclideanSpace ℝ (Fin D) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 :=
    fun x ↦ (stereoInv D x).1
  have hf_diff : MDifferentiableAt (𝓡 D) (𝓡 D) f u :=
    ((contMDiff_subtype_val.comp (contMDiff_stereoInv D)) u).mdifferentiableAt (by simp)
  have hcoe_diff : MDifferentiableAt (𝓡 D) 𝓘(ℝ, EuclideanSpace ℝ (Fin (D + 1)))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 →
        EuclideanSpace ℝ (Fin (D + 1))) (f u) :=
    (contMDiff_coe_sphere _).mdifferentiableAt one_ne_zero
  have hd (z : TangentSpace (𝓡 D) u) :
      mvfderiv (𝓡 D) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 →
        EuclideanSpace ℝ (Fin (D + 1))) (f u) (mfderiv (𝓡 D) (𝓡 D) f u z) =
        fderiv ℝ (stereoInvAmbient D) u z := by
    rw [← mvfderiv_comp_apply u hcoe_diff hf_diff,
      show ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 →
        EuclideanSpace ℝ (Fin (D + 1))) ∘ f = stereoInvAmbient D from rfl, mvfderiv_eq_fderiv]
    rfl
  rw [TauCeti.inner_tangentSpace_sphere, hd v, hd w, inner_fderiv_stereoInvAmbient]

/-- Pullback of `TauCeti.sphereRoundMetric` along `stereoInv D` equals
$4 / (\|u\|^2 + 1)^2$ times the Euclidean inner product on $\mathbb{R}^D$. -/
theorem sphereRoundMetric_stereoInv (D : ℕ) (u v w : EuclideanSpace ℝ (Fin D)) :
    (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (D + 1)))).inner (stereoInv D u).1
        (mfderiv (𝓡 D) (𝓡 D) (fun x ↦ (stereoInv D x).1) u v)
        (mfderiv (𝓡 D) (𝓡 D) (fun x ↦ (stereoInv D x).1) u w) =
      (4 / (‖u‖ ^ 2 + 1) ^ 2) * ⟪v, w⟫_ℝ := by
  rw [TauCeti.sphereRoundMetric_inner, ← TauCeti.inner_tangentSpace_sphere,
    inner_mfderiv_stereoInv]

/-- Pullback relation for the differential of stereographic projection from $\mathcal{S}^D \setminus
\{\mathsf{N}\}$ to $\mathbb{R}^D$ with respect to the round sphere metric. -/
theorem inner_mfderiv_stereoProj (D : ℕ) (χ : PuncturedSphere D)
    (V W : TangentSpace (𝓡 D) (χ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)) :
    ⟪mfderiv (𝓡 D) (𝓡 D)
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
          stereoProjAmbient D p.1)
        χ.1 V,
      mfderiv (𝓡 D) (𝓡 D)
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
          stereoProjAmbient D p.1)
        χ.1 W⟫_ℝ =
      (1 / (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) ^ 2) * ⟪V, W⟫_ℝ := by
  have hcoe_diff : MDifferentiableAt (𝓡 D) 𝓘(ℝ, EuclideanSpace ℝ (Fin (D + 1)))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 →
        EuclideanSpace ℝ (Fin (D + 1))) χ.1 :=
    (contMDiff_coe_sphere _).mdifferentiableAt one_ne_zero
  have hp_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (D + 1))) (𝓡 D)
      (stereoProjAmbient D) χ.1.1 :=
    (hasFDerivAt_stereoProjAmbient D
      ((ne_northPole_iff_last_ne_one D χ.1.2).mp χ.2)).differentiableAt.mdifferentiableAt
  have hd (Z : TangentSpace (𝓡 D) χ.1) :
      mfderiv (𝓡 D) (𝓡 D)
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
            stereoProjAmbient D p.1)
          χ.1 Z =
        fderiv ℝ (stereoProjAmbient D) χ.1.1
          (mvfderiv (𝓡 D) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 →
            EuclideanSpace ℝ (Fin (D + 1))) χ.1 Z) := by
    rw [show (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
          stereoProjAmbient D p.1) =
        stereoProjAmbient D ∘
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 →
            EuclideanSpace ℝ (Fin (D + 1))) from rfl,
      mfderiv_comp χ.1 hp_diff hcoe_diff, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
    rfl
  rw [TauCeti.inner_tangentSpace_sphere]
  exact (congrArg₂ (⟪·, ·⟫_ℝ) (hd V) (hd W)).trans
    (inner_fderiv_stereoProjAmbient D χ.1.2 χ.2
      (TauCeti.inner_coe_mvfderiv_subtypeVal_sphere χ.1 V)
      (TauCeti.inner_coe_mvfderiv_subtypeVal_sphere χ.1 W))

/-- Equivalent form of `inner_mfderiv_stereoProj` with conformal factor
$(\|\mathcal{P}_D(\chi)\|^2 + 1)^2 / 4$. -/
theorem inner_mfderiv_stereoProj_eq (D : ℕ) (χ : PuncturedSphere D)
    (V W : TangentSpace (𝓡 D) (χ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)) :
    ⟪mfderiv (𝓡 D) (𝓡 D)
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
          stereoProjAmbient D p.1)
        χ.1 V,
      mfderiv (𝓡 D) (𝓡 D)
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
          stereoProjAmbient D p.1)
        χ.1 W⟫_ℝ =
      ((‖stereoProj D χ‖ ^ 2 + 1) ^ 2 / 4) * ⟪V, W⟫_ℝ := by
  rw [inner_mfderiv_stereoProj D χ V W, ← conformalFactorInv_stereoProj D χ,
    conformalFactorInv_def, div_pow, one_div_div]
  ring

/-- The round metric on $\mathcal{S}^D \setminus \{\mathsf{N}\}$ expressed as
$\frac{4}{(\|\mathcal{P}_D(\chi)\|^2 + 1)^2}$ times the pullback of the Euclidean metric. -/
theorem inner_tangentSpace_eq_pullback_stereoProj (D : ℕ) (χ : PuncturedSphere D)
    (V W : TangentSpace (𝓡 D) (χ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)) :
    ⟪V, W⟫_ℝ =
      (4 / (‖stereoProj D χ‖ ^ 2 + 1) ^ 2) *
        ⟪mfderiv (𝓡 D) (𝓡 D)
            (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
              stereoProjAmbient D p.1)
            χ.1 V,
          mfderiv (𝓡 D) (𝓡 D)
            (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
              stereoProjAmbient D p.1)
            χ.1 W⟫_ℝ := by
  rw [inner_mfderiv_stereoProj_eq]
  have hpos : 0 < ‖stereoProj D χ‖ ^ 2 + 1 := by positivity
  field_simp

/-- The round sphere metric `TauCeti.sphereRoundMetric` on $\mathcal{S}^D \setminus \{\mathsf{N}\}$
equals $\frac{4}{(\|\mathcal{P}_D(\chi)\|^2 + 1)^2}$ times the pullback of the Euclidean inner
product along stereographic projection. -/
theorem sphereRoundMetric_stereoProj (D : ℕ) (χ : PuncturedSphere D)
    (V W : TangentSpace (𝓡 D) (χ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)) :
    (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (D + 1)))).inner χ.1 V W =
      (4 / (‖stereoProj D χ‖ ^ 2 + 1) ^ 2) *
        ⟪mfderiv (𝓡 D) (𝓡 D)
            (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
              stereoProjAmbient D p.1)
            χ.1 V,
          mfderiv (𝓡 D) (𝓡 D)
            (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
              stereoProjAmbient D p.1)
            χ.1 W⟫_ℝ := by
  rw [TauCeti.sphereRoundMetric_inner, ← TauCeti.inner_tangentSpace_sphere,
    inner_tangentSpace_eq_pullback_stereoProj]

/-- The manifold differential of stereographic projection at $\chi \in \mathcal{S}^D \setminus
\{\mathsf{N}\}$ is a conformal linear map. -/
theorem isConformalMap_mfderiv_stereoProj (D : ℕ) (χ : PuncturedSphere D) :
    IsConformalMap
      (mfderiv (𝓡 D) (𝓡 D)
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
          stereoProjAmbient D p.1)
        χ.1) :=
  (isConformalMap_iff _).mpr
    ⟨(‖stereoProj D χ‖ ^ 2 + 1) ^ 2 / 4, by positivity, inner_mfderiv_stereoProj_eq D χ⟩

/-- The manifold differential of inverse stereographic projection $x \mapsto \mathcal{P}_D^{-1}(x)$
is injective at every $u \in \mathbb{R}^D$. -/
theorem injective_mfderiv_stereoInv (D : ℕ) (u : EuclideanSpace ℝ (Fin D)) :
    Function.Injective
      (mfderiv (𝓡 D) (𝓡 D) (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1) u) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 := inner_mfderiv_stereoInv D u v v
  rw [hv, inner_zero_left] at h1
  have hne : (4 / (‖u‖ ^ 2 + 1) ^ 2 : ℝ) ≠ 0 := by positivity
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hne)

/-- The manifold differential of stereographic projection on the sphere is injective at every
$\chi \in \mathcal{S}^D \setminus \{\mathsf{N}\}$. -/
theorem injective_mfderiv_stereoProj (D : ℕ) (χ : PuncturedSphere D) :
    Function.Injective
      (mfderiv (𝓡 D) (𝓡 D)
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
          stereoProjAmbient D p.1)
        χ.1) :=
  (isConformalMap_mfderiv_stereoProj D χ).injective

/-- The manifold differential of the open-submanifold inclusion
$\mathcal{S}^D \setminus \{\mathsf{N}\} \hookrightarrow \mathcal{S}^D$ is injective at every
point. -/
theorem injective_mfderiv_subtypeVal_puncturedSphere (D : ℕ) (χ : PuncturedSphere D) :
    Function.Injective (mfderiv (𝓡 D) (𝓡 D) (fun p : PuncturedSphere D ↦ p.1) χ) :=
  TauCeti.Manifold.mfderiv_subtype_val_injective χ

private theorem mdifferentiableAt_stereoProjAmbient_coe (D : ℕ) (χ : PuncturedSphere D) :
    MDifferentiableAt (𝓡 D) (𝓡 D)
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
        stereoProjAmbient D p.1)
      χ.1 :=
  ((hasFDerivAt_stereoProjAmbient D
    ((ne_northPole_iff_last_ne_one D χ.1.2).mp χ.2)).differentiableAt.mdifferentiableAt).comp
    χ.1 ((contMDiff_coe_sphere _).mdifferentiableAt one_ne_zero)

private theorem mfderiv_stereoProj_eq_comp (D : ℕ) (χ : PuncturedSphere D)
    (Z : TangentSpace (𝓡 D) χ) :
    mfderiv (𝓡 D) (𝓡 D) (stereoProj D) χ Z =
      mfderiv (𝓡 D) (𝓡 D)
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
          stereoProjAmbient D p.1)
        χ.1
        (mfderiv (𝓡 D) (𝓡 D) (fun p : PuncturedSphere D ↦ p.1) χ Z) := by
  rw [show stereoProj D =
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
          stereoProjAmbient D p.1) ∘
        (fun p : PuncturedSphere D ↦ p.1) from rfl,
    mfderiv_comp χ (mdifferentiableAt_stereoProjAmbient_coe D χ)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply]

/-- The manifold differential of `stereoProj D` on $\mathcal{S}^D \setminus \{\mathsf{N}\}$ is
injective at every point. -/
theorem injective_mfderiv_stereoProj_punctured (D : ℕ) (χ : PuncturedSphere D) :
    Function.Injective (mfderiv (𝓡 D) (𝓡 D) (stereoProj D) χ) := by
  rw [show (mfderiv (𝓡 D) (𝓡 D) (stereoProj D) χ :
        TangentSpace (𝓡 D) χ → TangentSpace (𝓡 D) (stereoProj D χ)) =
        (mfderiv (𝓡 D) (𝓡 D)
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
            stereoProjAmbient D p.1) χ.1) ∘
        (mfderiv (𝓡 D) (𝓡 D) (fun p : PuncturedSphere D ↦ p.1) χ) from
      funext (mfderiv_stereoProj_eq_comp D χ)]
  exact (injective_mfderiv_stereoProj D χ).comp
    (injective_mfderiv_subtypeVal_puncturedSphere D χ)

/-- The manifold differential of `stereoProj D` on $\mathcal{S}^D \setminus \{\mathsf{N}\}$ is a
conformal linear map at every $\chi \in \mathcal{S}^D \setminus \{\mathsf{N}\}$. -/
theorem isConformalMap_mfderiv_stereoProj_punctured (D : ℕ) (χ : PuncturedSphere D) :
    IsConformalMap (mfderiv (𝓡 D) (𝓡 D) (stereoProj D) χ) := by
  rw [isConformalMap_iff]
  refine ⟨(‖stereoProj D χ‖ ^ 2 + 1) ^ 2 / 4, by positivity, fun V W ↦ ?_⟩
  have hinner := inner_mfderiv_stereoProj_eq D χ
    (mfderiv (𝓡 D) (𝓡 D) (fun p : PuncturedSphere D ↦ p.1) χ V)
    (mfderiv (𝓡 D) (𝓡 D) (fun p : PuncturedSphere D ↦ p.1) χ W)
  rw [TauCeti.Manifold.inner_tangentSpace_open]
  have hsub (Z : TangentSpace (𝓡 D) χ) :
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 D) χ Z =
        mfderiv (𝓡 D) (𝓡 D) (fun p : PuncturedSphere D ↦ p.1) χ Z := by
    rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
  rw [hsub V, hsub W]
  exact (congrArg₂ (⟪·, ·⟫_ℝ)
    (mfderiv_stereoProj_eq_comp D χ V) (mfderiv_stereoProj_eq_comp D χ W)).trans hinner

/-- The manifold differential of inverse stereographic projection $x \mapsto \mathcal{P}_D^{-1}(x)$
is a conformal linear map at every $u \in \mathbb{R}^D$. -/
theorem isConformalMap_mfderiv_stereoInv (D : ℕ) (u : EuclideanSpace ℝ (Fin D)) :
    IsConformalMap (mfderiv (𝓡 D) (𝓡 D) (stereoInv D) u) := by
  rw [isConformalMap_iff]
  refine ⟨4 / (‖u‖ ^ 2 + 1) ^ 2, by positivity, fun v w ↦ ?_⟩
  have hinv_diff : MDifferentiableAt (𝓡 D) (𝓡 D) (stereoInv D) u :=
    ((contMDiff_stereoInv D).of_le le_top u).mdifferentiableAt one_ne_zero
  have hd (z : TangentSpace (𝓡 D) u) :
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 D) (stereoInv D u)
          (mfderiv (𝓡 D) (𝓡 D) (stereoInv D) u z) =
        mfderiv (𝓡 D) (𝓡 D) (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1) u z := by
    rw [← ContinuousLinearEquiv.coe_coe, ← TauCeti.Manifold.mfderiv_subtype_val,
      ← mfderiv_comp_apply u ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        hinv_diff]
    rfl
  rw [TauCeti.Manifold.inner_tangentSpace_open, hd v, hd w]
  exact inner_mfderiv_stereoInv D u v w

/-- The canonical real-analytic Euclidean Riemannian metric on $\mathbb{R}^D$. -/
@[expose] def euclideanRiemannianMetric (D : ℕ) :
    Bundle.ContMDiffRiemannianMetric (𝓡 D) ω (EuclideanSpace ℝ (Fin D))
      (fun x : EuclideanSpace ℝ (Fin D) ↦ TangentSpace (𝓡 D) x) :=
  Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle

/-- Unfolding lemma for `euclideanRiemannianMetric`. -/
theorem euclideanRiemannianMetric_def (D : ℕ) :
    euclideanRiemannianMetric D =
      Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle :=
  rfl

/-- On $\mathbb{R}^D$, `euclideanRiemannianMetric D` evaluates to the standard Euclidean inner
product. -/
@[simp]
theorem euclideanRiemannianMetric_inner (D : ℕ) (x : EuclideanSpace ℝ (Fin D))
    (v w : TangentSpace (𝓡 D) x) :
    (euclideanRiemannianMetric D).inner x v w = ⟪v, w⟫_ℝ :=
  Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner x v w

/-- Bundle-level pullback of the round sphere metric `TauCeti.sphereRoundMetric` along inverse
stereographic projection: $(\mathcal{P}_D^{-1})^* g_{\mathcal{S}^D} =
\frac{4}{(\|u\|^2 + 1)^2} g_{\mathbb{R}^D}$. -/
theorem pullback_sphereRoundMetric_stereoInv (D : ℕ) :
    (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (D + 1)))).pullback
        (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1)
        ((contMDiff_subtype_val.comp (contMDiff_stereoInv D)).of_le le_top)
        (injective_mfderiv_stereoInv D) =
      (euclideanRiemannianMetric D).rescale
        (fun u : EuclideanSpace ℝ (Fin D) ↦ 4 / (‖u‖ ^ 2 + 1) ^ 2)
        ((contDiff_const.div (((contDiff_norm_sq ℝ).add contDiff_const).pow 2)
          fun u ↦ by positivity).contMDiff)
        (fun u ↦ by positivity) := by
  ext u v w
  rw [Bundle.ContMDiffRiemannianMetric.pullback_inner,
    Bundle.ContMDiffRiemannianMetric.rescale_inner, euclideanRiemannianMetric_inner,
    TauCeti.sphereRoundMetric_inner]
  have h := inner_mfderiv_stereoInv D u v w
  rw [TauCeti.inner_tangentSpace_sphere] at h
  exact h

/-- Inverse bundle-level pullback identity on $\mathbb{R}^D$:
$g_{\mathbb{R}^D} = \frac{(\|u\|^2 + 1)^2}{4} (\mathcal{P}_D^{-1})^* g_{\mathcal{S}^D}$. -/
theorem euclideanRiemannianMetric_eq_rescale_pullback_stereoInv (D : ℕ) :
    euclideanRiemannianMetric D =
      ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (D + 1)))).pullback
          (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1)
          ((contMDiff_subtype_val.comp (contMDiff_stereoInv D)).of_le le_top)
          (injective_mfderiv_stereoInv D)).rescale
        (fun u : EuclideanSpace ℝ (Fin D) ↦ (‖u‖ ^ 2 + 1) ^ 2 / 4)
        ((((((contDiff_norm_sq ℝ).add contDiff_const).pow 2).div_const 4)).contMDiff)
        (fun u ↦ by positivity) := by
  ext u v w
  rw [Bundle.ContMDiffRiemannianMetric.rescale_inner,
    Bundle.ContMDiffRiemannianMetric.pullback_inner,
    euclideanRiemannianMetric_inner, sphereRoundMetric_stereoInv D u v w]
  have hpos : 0 < ‖u‖ ^ 2 + 1 := by positivity
  rw [← mul_assoc, div_mul_div_comm, mul_comm ((‖u‖ ^ 2 + 1) ^ 2) 4,
    div_self (by positivity), one_mul]
  rfl

/-- The pullback of the round sphere metric along inverse stereographic projection lies in the
conformal class of the Euclidean metric on $\mathbb{R}^D$. -/
theorem pullback_sphereRoundMetric_stereoInv_mem_conformalClass (D : ℕ) :
    (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (D + 1)))).pullback
        (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1)
        ((contMDiff_subtype_val.comp (contMDiff_stereoInv D)).of_le le_top)
        (injective_mfderiv_stereoInv D) ∈
      (euclideanRiemannianMetric D).conformalClass :=
  pullback_sphereRoundMetric_stereoInv D ▸
    Bundle.ContMDiffRiemannianMetric.rescale_mem_conformalClass (euclideanRiemannianMetric D)

/-- Explicit counterexample showing that placing the conformal factor $4 / (\|u\|^2 + 1)^2$
on the pullback side $(\mathcal{P}_D^{-1})^* g_{\mathcal{S}^D}$ (as printed in Theorem 3,
Second Method, Step 6 of `arXiv:2512.11916v1`, line 338) rather than on $g_{\mathbb{R}^D}$
fails at $u = 0$ for every $D \ge 1$ (giving $16 \ne 1$). -/
theorem printed_pullback_factor_counterexample {D : ℕ} (hD : 1 ≤ D) :
    let v : TangentSpace (𝓡 D) (0 : EuclideanSpace ℝ (Fin D)) :=
      EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ)
    (4 / (‖(0 : EuclideanSpace ℝ (Fin D))‖ ^ 2 + 1) ^ 2) *
      ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (D + 1)))).pullback
        (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1)
        ((contMDiff_subtype_val.comp (contMDiff_stereoInv D)).of_le le_top)
        (injective_mfderiv_stereoInv D)).inner 0 v v ≠
      (euclideanRiemannianMetric D).inner 0 v v := by
  intro v
  rw [Bundle.ContMDiffRiemannianMetric.pullback_inner, euclideanRiemannianMetric_inner,
    sphereRoundMetric_stereoInv]
  have hinner :
      ⟪(EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ)),
        (EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ))⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_single_left]
    simp
  change 4 / (‖(0 : EuclideanSpace ℝ (Fin D))‖ ^ 2 + 1) ^ 2 *
      ((4 / (‖(0 : EuclideanSpace ℝ (Fin D))‖ ^ 2 + 1) ^ 2) *
        ⟪(EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ)),
          (EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ))⟫_ℝ) ≠
    ⟪(EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ)),
      (EuclideanSpace.single (⟨0, hD⟩ : Fin D) (1 : ℝ))⟫_ℝ
  rw [hinner]
  norm_num

/-- The round sphere metric restricted to the punctured unit hypersphere
$\mathcal{S}^D \setminus \{\mathsf{N}\}$ via `restrictOpenTangentSpace`. -/
def sphereRoundMetricPunctured (D : ℕ) :
    Bundle.ContMDiffRiemannianMetric (𝓡 D) ω (EuclideanSpace ℝ (Fin D))
      (fun χ : PuncturedSphere D ↦ TangentSpace (𝓡 D) χ) :=
  (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (D + 1)))).restrictOpenTangentSpace
    (puncturedSphereOpens D)

/-- Evaluation of `sphereRoundMetricPunctured D` on tangent vectors to
$\mathcal{S}^D \setminus \{\mathsf{N}\}$. -/
@[simp]
theorem sphereRoundMetricPunctured_inner (D : ℕ) (χ : PuncturedSphere D)
    (V W : TangentSpace (𝓡 D) χ) :
    (sphereRoundMetricPunctured D).inner χ V W =
      (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (D + 1)))).inner χ.1
        (mfderiv (𝓡 D) (𝓡 D) (fun p : PuncturedSphere D ↦ p.1) χ V)
        (mfderiv (𝓡 D) (𝓡 D) (fun p : PuncturedSphere D ↦ p.1) χ W) := by
  have h :=
    (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (D +
      1)))).toRiemannianMetric.restrictOpenTangentSpace_inner_mfderiv_subtype_val
      (puncturedSphereOpens D) χ V W
  rw [← Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_toRiemannianMetric] at h
  have hcongr :
      ∀ h₁ h₂ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (D + 1))) = D + 1),
        ((@TauCeti.sphereRoundMetric (EuclideanSpace ℝ (Fin (D + 1))) _ _ D
            h₁).restrictOpenTangentSpace (puncturedSphereOpens D)).inner χ V W =
          (@TauCeti.sphereRoundMetric (EuclideanSpace ℝ (Fin (D + 1))) _ _ D h₂).inner χ.1
            (mfderiv (𝓡 D) (𝓡 D) (fun p : PuncturedSphere D ↦ p.1) χ V)
            (mfderiv (𝓡 D) (𝓡 D) (fun p : PuncturedSphere D ↦ p.1) χ W) := by
    intro h₁ h₂
    cases Subsingleton.elim h₁ h₂
    exact h
  exact hcongr _ _

/-- Bundle-level dual pullback identity on $\mathcal{S}^D \setminus \{\mathsf{N}\}$:
$g_{\mathcal{S}^D \setminus \{\mathsf{N}\}} =
\frac{4}{(\|\mathcal{P}_D(\chi)\|^2 + 1)^2} \mathcal{P}_D^* g_{\mathbb{R}^D}$. -/
theorem sphereRoundMetricPunctured_eq_rescale_pullback_stereoProj (D : ℕ) :
    sphereRoundMetricPunctured D =
      ((euclideanRiemannianMetric D).pullback (stereoProj D)
          ((contMDiff_stereoProj D).of_le le_top)
          (injective_mfderiv_stereoProj_punctured D)).rescale
        (fun χ : PuncturedSphere D ↦ 4 / (‖stereoProj D χ‖ ^ 2 + 1) ^ 2)
        ((contDiff_const.div (((contDiff_norm_sq ℝ).add contDiff_const).pow 2)
          fun x ↦ by positivity).contMDiff.comp (contMDiff_stereoProj D))
        (fun χ ↦ by positivity) := by
  ext χ V W
  rw [sphereRoundMetricPunctured_inner,
    Bundle.ContMDiffRiemannianMetric.rescale_inner,
    Bundle.ContMDiffRiemannianMetric.pullback_inner,
    euclideanRiemannianMetric_inner,
    mfderiv_stereoProj_eq_comp D χ V, mfderiv_stereoProj_eq_comp D χ W,
    TauCeti.sphereRoundMetric_inner]
  have h := inner_tangentSpace_eq_pullback_stereoProj D χ
    (mfderiv (𝓡 D) (𝓡 D) (fun p : PuncturedSphere D ↦ p.1) χ V)
    (mfderiv (𝓡 D) (𝓡 D) (fun p : PuncturedSphere D ↦ p.1) χ W)
  rw [TauCeti.inner_tangentSpace_sphere] at h
  exact h

/-- The round sphere metric on $\mathcal{S}^D \setminus \{\mathsf{N}\}$ lies in the conformal
class of the pullback of the Euclidean metric along `stereoProj D`. -/
theorem sphereRoundMetricPunctured_mem_conformalClass (D : ℕ) :
    sphereRoundMetricPunctured D ∈
      ((euclideanRiemannianMetric D).pullback (stereoProj D)
        ((contMDiff_stereoProj D).of_le le_top)
        (injective_mfderiv_stereoProj_punctured D)).conformalClass :=
  sphereRoundMetricPunctured_eq_rescale_pullback_stereoProj D ▸
    Bundle.ContMDiffRiemannianMetric.rescale_mem_conformalClass _

/-! ### Manifold Angle Preservation for Tangent Vectors and Smooth Curves -/

/-- The manifold differential of inverse stereographic projection preserves unoriented angles
between tangent vectors. -/
theorem angle_mfderiv_stereoInv (D : ℕ) (u : EuclideanSpace ℝ (Fin D))
    (v w : TangentSpace (𝓡 D) u) :
    InnerProductGeometry.angle
        (mfderiv (𝓡 D) (𝓡 D) (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1) u v)
        (mfderiv (𝓡 D) (𝓡 D) (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1) u w) =
      InnerProductGeometry.angle v w := by
  have hconf :
      IsConformalMap
        (mfderiv (𝓡 D) (𝓡 D) (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1) u) := by
    rw [isConformalMap_iff]
    exact ⟨4 / (‖u‖ ^ 2 + 1) ^ 2, by positivity, inner_mfderiv_stereoInv D u⟩
  exact InnerProductGeometry.IsConformalMap.preserves_angle hconf v w

private theorem angle_mfderiv_comp_stereoInv_aux (D : ℕ)
    {u₁ u₂ : EuclideanSpace ℝ (Fin D)} (hu : u₁ = u₂)
    (v₁ v₂ : EuclideanSpace ℝ (Fin D)) :
    InnerProductGeometry.angle
        (mfderiv (𝓡 D) (𝓡 D) (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1) u₁ v₁)
        ((show (stereoInv D u₂).1 = (stereoInv D u₁).1 from
            congrArg (fun x ↦ (stereoInv D x).1) hu.symm) ▸
          mfderiv (𝓡 D) (𝓡 D) (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1) u₂ v₂) =
      InnerProductGeometry.angle v₁ v₂ := by
  cases hu
  let f : EuclideanSpace ℝ (Fin D) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 :=
    fun x ↦ (stereoInv D x).1
  have hf_diff : MDifferentiableAt (𝓡 D) (𝓡 D) f u₁ :=
    ((contMDiff_subtype_val.comp (contMDiff_stereoInv D)) u₁).mdifferentiableAt (by simp)
  have hcoe_diff : MDifferentiableAt (𝓡 D) 𝓘(ℝ, EuclideanSpace ℝ (Fin (D + 1)))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 →
        EuclideanSpace ℝ (Fin (D + 1))) (f u₁) :=
    (contMDiff_coe_sphere _).mdifferentiableAt one_ne_zero
  have hd (z : EuclideanSpace ℝ (Fin D)) :
      mvfderiv (𝓡 D) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 →
        EuclideanSpace ℝ (Fin (D + 1))) (f u₁)
          (mfderiv (𝓡 D) (𝓡 D) f u₁ (z : TangentSpace (𝓡 D) u₁)) =
        fderiv ℝ (stereoInvAmbient D) u₁ z := by
    have hcomp := mvfderiv_comp_apply u₁ hcoe_diff hf_diff (z : TangentSpace (𝓡 D) u₁)
    rw [show ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 →
        EuclideanSpace ℝ (Fin (D + 1))) ∘ f = stereoInvAmbient D from rfl,
      mvfderiv_eq_fderiv] at hcomp
    exact hcomp.symm
  rw [InnerProductGeometry.angle, InnerProductGeometry.angle,
    TauCeti.inner_tangentSpace_sphere, TauCeti.norm_tangentSpace_sphere,
    TauCeti.norm_tangentSpace_sphere, hd v₁, hd v₂,
    inner_fderiv_stereoInvAmbient, norm_fderiv_stereoInvAmbient, norm_fderiv_stereoInvAmbient]
  have hpos : (2 / (‖u₁‖ ^ 2 + 1) : ℝ) ≠ 0 := by positivity
  congr 1
  field_simp
  ring

/-- Manifold-level curve angle preservation for inverse stereographic projection: the sphere
tangent velocities of $(x \mapsto \mathcal{P}_D^{-1}(x)) \circ \gamma_1$ and
$(x \mapsto \mathcal{P}_D^{-1}(x)) \circ \gamma_2$ at $t_0$ make the same angle as
$\gamma_1'(t_0)$ and $\gamma_2'(t_0)$. -/
theorem angle_mfderiv_comp_stereoInv (D : ℕ)
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin D)} {t₀ : ℝ}
    (hγ₁ : DifferentiableAt ℝ γ₁ t₀) (hγ₂ : DifferentiableAt ℝ γ₂ t₀)
    (heq : γ₁ t₀ = γ₂ t₀) :
    InnerProductGeometry.angle
        (mfderiv 𝓘(ℝ) (𝓡 D) ((fun x ↦ (stereoInv D x).1) ∘ γ₁) t₀ 1)
        ((show (((fun x ↦ (stereoInv D x).1) ∘ γ₂) t₀) =
            (((fun x ↦ (stereoInv D x).1) ∘ γ₁) t₀) from
            congrArg (fun x ↦ (stereoInv D x).1) heq.symm) ▸
          mfderiv 𝓘(ℝ) (𝓡 D) ((fun x ↦ (stereoInv D x).1) ∘ γ₂) t₀ 1) =
      InnerProductGeometry.angle (deriv γ₁ t₀) (deriv γ₂ t₀) := by
  have hd (γ : ℝ → EuclideanSpace ℝ (Fin D)) (hγ : DifferentiableAt ℝ γ t₀) :
      mfderiv 𝓘(ℝ) (𝓡 D) ((fun x ↦ (stereoInv D x).1) ∘ γ) t₀ 1 =
        mfderiv (𝓡 D) (𝓡 D) (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1)
          (γ t₀) (deriv γ t₀) := by
    have hm : mfderiv 𝓘(ℝ) (𝓡 D) γ t₀ 1 = deriv γ t₀ := by
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, fderiv_eq_smul_deriv]
      exact one_smul ℝ (deriv γ t₀)
    have hcomp := mfderiv_comp t₀
      (((contMDiff_subtype_val (n := 1)).comp ((contMDiff_stereoInv D).of_le le_top)
        (γ t₀)).mdifferentiableAt one_ne_zero)
      hγ.mdifferentiableAt
    exact (congrArg (fun L ↦ L 1) hcomp).trans (by rw [ContinuousLinearMap.comp_apply, hm])
  rw [hd γ₁ hγ₁, hd γ₂ hγ₂]
  exact angle_mfderiv_comp_stereoInv_aux D heq (deriv γ₁ t₀) (deriv γ₂ t₀)

/-- The manifold differential of stereographic projection preserves unoriented angles between
sphere tangent vectors at $\chi \in \mathcal{S}^D \setminus \{\mathsf{N}\}$. -/
theorem angle_mfderiv_stereoProj (D : ℕ) (χ : PuncturedSphere D)
    (V W : TangentSpace (𝓡 D) χ.1) :
    InnerProductGeometry.angle
        (mfderiv (𝓡 D) (𝓡 D)
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
            stereoProjAmbient D p.1)
          χ.1 V)
        (mfderiv (𝓡 D) (𝓡 D)
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
            stereoProjAmbient D p.1)
          χ.1 W) =
      InnerProductGeometry.angle V W :=
  InnerProductGeometry.IsConformalMap.preserves_angle
    (isConformalMap_mfderiv_stereoProj D χ) V W

private theorem mfderiv_stereoProj_congr (D : ℕ) {χ₁ χ₂ : PuncturedSphere D}
    (hχ : χ₁ = χ₂) (hval : χ₂.1 = χ₁.1) (V : TangentSpace (𝓡 D) χ₂.1) :
    mfderiv (𝓡 D) (𝓡 D)
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
          stereoProjAmbient D p.1)
        χ₂.1 V =
      mfderiv (𝓡 D) (𝓡 D)
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
          stereoProjAmbient D p.1)
        χ₁.1 (hval ▸ V) := by
  subst hχ; rfl

/-- Manifold-level curve angle preservation for stereographic projection: for smooth curves
$\gamma_1, \gamma_2 : \mathbb{R} \to \mathcal{S}^D \setminus \{\mathsf{N}\}$ meeting at
$t_0$, the tangent velocities of $\mathcal{P}_D \circ \gamma_1$ and
$\mathcal{P}_D \circ \gamma_2$ in $\mathbb{R}^D$ make the same angle as the sphere tangent
velocities of $\gamma_1$ and $\gamma_2$. -/
theorem angle_mfderiv_comp_stereoProj (D : ℕ)
    {γ₁ γ₂ : ℝ → PuncturedSphere D} {t₀ : ℝ}
    (hγ₁ : MDifferentiableAt 𝓘(ℝ) (𝓡 D) γ₁ t₀)
    (hγ₂ : MDifferentiableAt 𝓘(ℝ) (𝓡 D) γ₂ t₀)
    (heq : γ₁ t₀ = γ₂ t₀) :
    InnerProductGeometry.angle
        (mfderiv 𝓘(ℝ) (𝓡 D) (stereoProj D ∘ γ₁) t₀ 1)
        (mfderiv 𝓘(ℝ) (𝓡 D) (stereoProj D ∘ γ₂) t₀ 1) =
      InnerProductGeometry.angle
        (mfderiv 𝓘(ℝ) (𝓡 D) ((fun p : PuncturedSphere D ↦ p.1) ∘ γ₁) t₀ 1)
        ((show (((fun p : PuncturedSphere D ↦ p.1) ∘ γ₂) t₀) =
            (((fun p : PuncturedSphere D ↦ p.1) ∘ γ₁) t₀) from
            congrArg Subtype.val heq.symm) ▸
          mfderiv 𝓘(ℝ) (𝓡 D) ((fun p : PuncturedSphere D ↦ p.1) ∘ γ₂) t₀ 1) := by
  have hd (γ : ℝ → PuncturedSphere D) (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 D) γ t₀) :
      mfderiv 𝓘(ℝ) (𝓡 D) (stereoProj D ∘ γ) t₀ 1 =
        mfderiv (𝓡 D) (𝓡 D)
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 ↦
            stereoProjAmbient D p.1)
          (γ t₀).1
          (mfderiv 𝓘(ℝ) (𝓡 D) ((fun p : PuncturedSphere D ↦ p.1) ∘ γ) t₀ 1) :=
    congrArg (fun L ↦ L 1) (mfderiv_comp t₀ (mdifferentiableAt_stereoProjAmbient_coe D (γ t₀))
      (((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).comp t₀ hγ))
  have hcongr := mfderiv_stereoProj_congr D heq (congrArg Subtype.val heq.symm)
    (mfderiv 𝓘(ℝ) (𝓡 D) ((fun p : PuncturedSphere D ↦ p.1) ∘ γ₂) t₀ 1)
  rw [hd γ₁ hγ₁, hd γ₂ hγ₂, hcongr]
  exact angle_mfderiv_stereoProj D (γ₁ t₀) _ _

end Papers.arxiv_2512_11916
