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

public import Papers.arxiv_2512_11916.Stereographic
public import Mathlib.Analysis.Calculus.Conformal.NormedSpace
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Calculus.Conformal.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Conformal
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Conformality, Fréchet Derivatives, and Angle Preservation of Stereographic Projection

Differential, conformal, hyperplane-homothety, and Euclidean curve/tangent angle-preservation
properties of generalized stereographic projection
$\mathcal{P}_D : \mathcal{S}^D \setminus \{\mathsf{N}\} \to \mathbb{R}^D$ and its inverse
$\mathcal{P}_D^{-1} : \mathbb{R}^D \to \mathcal{S}^D \setminus \{\mathsf{N}\}$ (Section 1,
including Theorem 2 items 1–2 and Theorem 3 First Method, of Nicholas J. Daras,
*Conformal dimensionality reduction / increase*, `arXiv:2512.11916v1`).
-/

public section

noncomputable section

open Metric Filter
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2512_11916

/-! ### Conformal Factor and Fréchet Derivatives -/

/-- The linear conformal scaling factor `conformalFactorInv D u` is strictly positive. -/
theorem conformalFactorInv_pos (D : ℕ) (u : EuclideanSpace ℝ (Fin D)) :
    0 < conformalFactorInv D u := by
  rw [conformalFactorInv_def]; positivity

/-- The linear conformal scaling factor `conformalFactorInv D u` is bounded above by `2`. -/
theorem conformalFactorInv_le_two (D : ℕ) (u : EuclideanSpace ℝ (Fin D)) :
    conformalFactorInv D u ≤ 2 := by
  rw [conformalFactorInv_def]
  exact div_le_self zero_le_two (by linarith [sq_nonneg ‖u‖])

/-- Along $\chi \in \mathcal{S}^D \setminus \{\mathsf{N}\}$, the conformal scaling factor
`conformalFactorInv D (stereoProj D χ)` equals $1 - \chi_{D+1}$. -/
theorem conformalFactorInv_stereoProj (D : ℕ) (χ : PuncturedSphere D) :
    conformalFactorInv D (stereoProj D χ) =
      1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D) := by
  have hinv : (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D) =
      stereoInvAmbient D (stereoProj D χ) (Fin.last D) := by
    rw [← coe_stereoInv, stereoInv_stereoProj]
  rw [hinv, stereoInvAmbient_apply_last, conformalFactorInv_def]
  have hpos : 0 < ‖stereoProj D χ‖ ^ 2 + 1 := by positivity
  field_simp; ring

/-- The explicit continuous linear map representing the Fréchet derivative of
`stereoInvAmbient D` at $u \in \mathbb{R}^D$. -/
@[expose] def stereoInvFDeriv (D : ℕ) (u : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin (D + 1)) :=
  (2 / (‖u‖ ^ 2 + 1)) • (equatorialEmbed D).toContinuousLinearMap -
    (4 / (‖u‖ ^ 2 + 1) ^ 2) •
      ((innerSL ℝ u).smulRight (equatorialEmbed D u - northPole D))

/-- Action of `stereoInvFDeriv D u` on a tangent vector $v \in \mathbb{R}^D$. -/
@[simp]
theorem stereoInvFDeriv_apply (D : ℕ) (u v : EuclideanSpace ℝ (Fin D)) :
    stereoInvFDeriv D u v =
      (2 / (‖u‖ ^ 2 + 1)) • equatorialEmbed D v -
        (4 * ⟪u, v⟫_ℝ / (‖u‖ ^ 2 + 1) ^ 2) • (equatorialEmbed D u - northPole D) := by
  unfold stereoInvFDeriv
  simp only [sub_apply, smul_apply,
    LinearIsometry.coe_toContinuousLinearMap,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  ring_nf

/-- Representation of `stereoInvAmbient D x` as a dilation of
`equatorialEmbed D x - northPole D` from `northPole D`. -/
theorem stereoInvAmbient_eq_smul_add (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    stereoInvAmbient D x =
      (2 / (‖x‖ ^ 2 + 1)) • (equatorialEmbed D x - northPole D) + northPole D := by
  have hpos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [stereoInvAmbient_apply_last, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, equatorialEmbed_apply_last, northPole_apply_last, zero_sub]
    field_simp; ring
  · simp only [stereoInvAmbient_apply_castSucc, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, equatorialEmbed_apply_castSucc, northPole_apply_castSucc, sub_zero, add_zero]
    ring

/-- Explicit Fréchet derivative of `stereoInvAmbient D` at $u \in \mathbb{R}^D$. -/
theorem hasFDerivAt_stereoInvAmbient (D : ℕ) (u : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (stereoInvAmbient D) (stereoInvFDeriv D u) u := by
  have hpos : 0 < ‖u‖ ^ 2 + 1 := by positivity
  have hinv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin D) ↦ (‖x‖ ^ 2 + 1)⁻¹) _ u :=
    (hasDerivAt_inv hpos.ne').comp_hasFDerivAt u
      ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.add_const 1)
  have hvec := ((equatorialEmbed D).toContinuousLinearMap.hasFDerivAt (x := u)).sub_const
    (northPole D)
  have hmain : HasFDerivAt (stereoInvAmbient D) _ u :=
    (((hinv.const_mul 2).smul hvec).add_const (northPole D)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ stereoInvAmbient_eq_smul_add D x)
  refine hmain.congr_fderiv ?_
  ext v i
  simp only [stereoInvFDeriv_apply, add_apply, smul_apply,
    LinearIsometry.coe_toContinuousLinearMap, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The Fréchet derivative `fderiv ℝ (stereoInvAmbient D) u` equals `stereoInvFDeriv D u`. -/
theorem fderiv_stereoInvAmbient (D : ℕ) (u : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ (stereoInvAmbient D) u = stereoInvFDeriv D u :=
  (hasFDerivAt_stereoInvAmbient D u).fderiv

/-- Action of `fderiv ℝ (stereoInvAmbient D) u` on a vector $v \in \mathbb{R}^D$. -/
theorem fderiv_stereoInvAmbient_apply (D : ℕ) (u v : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ (stereoInvAmbient D) u v =
      (2 / (‖u‖ ^ 2 + 1)) • equatorialEmbed D v -
        (4 * ⟪u, v⟫_ℝ / (‖u‖ ^ 2 + 1) ^ 2) • (equatorialEmbed D u - northPole D) := by
  rw [fderiv_stereoInvAmbient, stereoInvFDeriv_apply]

/-- The Fréchet derivative of `stereoInvAmbient D` at $u$ scales inner products by
$4 / (\|u\|^2 + 1)^2$. -/
theorem inner_fderiv_stereoInvAmbient (D : ℕ) (u v w : EuclideanSpace ℝ (Fin D)) :
    ⟪fderiv ℝ (stereoInvAmbient D) u v, fderiv ℝ (stereoInvAmbient D) u w⟫_ℝ =
      (4 / (‖u‖ ^ 2 + 1) ^ 2) * ⟪v, w⟫_ℝ := by
  have hpos : 0 < ‖u‖ ^ 2 + 1 := by positivity
  rw [fderiv_stereoInvAmbient_apply, fderiv_stereoInvAmbient_apply]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_equatorialEmbed, inner_equatorialEmbed_northPole, inner_northPole_equatorialEmbed,
    inner_northPole_self]
  rw [real_inner_self_eq_norm_sq u, real_inner_comm v u, real_inner_comm w u]
  field_simp; ring

/-- The Fréchet derivative of `stereoInvAmbient D` at $u$ scales norms by $2 / (\|u\|^2 + 1)$. -/
theorem norm_fderiv_stereoInvAmbient (D : ℕ) (u v : EuclideanSpace ℝ (Fin D)) :
    ‖fderiv ℝ (stereoInvAmbient D) u v‖ = (2 / (‖u‖ ^ 2 + 1)) * ‖v‖ := by
  have hpos : 0 < ‖u‖ ^ 2 + 1 := by positivity
  have hnonneg : 0 ≤ (2 / (‖u‖ ^ 2 + 1)) * ‖v‖ := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) hnonneg, ← real_inner_self_eq_norm_sq,
    inner_fderiv_stereoInvAmbient, real_inner_self_eq_norm_sq]
  field_simp; ring

/-- `stereoInvAmbient D` is conformal at every point $u \in \mathbb{R}^D$. -/
theorem conformalAt_stereoInvAmbient (D : ℕ) (u : EuclideanSpace ℝ (Fin D)) :
    ConformalAt (stereoInvAmbient D) u :=
  (conformalAt_iff (hasFDerivAt_stereoInvAmbient D u)).mpr
    ⟨4 / (‖u‖ ^ 2 + 1) ^ 2, by positivity, fun v w ↦ by
      rw [← (hasFDerivAt_stereoInvAmbient D u).fderiv]
      exact inner_fderiv_stereoInvAmbient D u v w⟩

/-- `stereoInvAmbient D` is globally conformal on $\mathbb{R}^D$. -/
theorem conformal_stereoInvAmbient (D : ℕ) : Conformal (stereoInvAmbient D) :=
  conformalAt_stereoInvAmbient D

/-- The explicit continuous linear map representing the Fréchet derivative of
`stereoProjAmbient D` at $\chi \in \mathbb{R}^{D+1}$ away from $\{\chi_{D+1} = 1\}$. -/
@[expose] def stereoProjFDeriv (D : ℕ) (χ : EuclideanSpace ℝ (Fin (D + 1))) :
    EuclideanSpace ℝ (Fin (D + 1)) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
  let projCast : EuclideanSpace ℝ (Fin (D + 1)) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D ↦ ℝ)).symm :
      (Fin D → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin D)).comp
      (ContinuousLinearMap.pi fun i : Fin D ↦ EuclideanSpace.proj (Fin.castSucc i))
  (1 - χ (Fin.last D))⁻¹ • projCast +
    ((1 - χ (Fin.last D))⁻¹ ^ 2 • EuclideanSpace.proj (Fin.last D)).smulRight (projCast χ)

/-- Coordinate evaluation of `stereoProjFDeriv D χ V`. -/
@[simp]
theorem stereoProjFDeriv_apply (D : ℕ) (χ V : EuclideanSpace ℝ (Fin (D + 1))) (i : Fin D) :
    stereoProjFDeriv D χ V i =
      V (Fin.castSucc i) / (1 - χ (Fin.last D)) +
        χ (Fin.castSucc i) * V (Fin.last D) / (1 - χ (Fin.last D)) ^ 2 := by
  unfold stereoProjFDeriv
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, PiLp.proj_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [div_eq_mul_inv, div_eq_mul_inv, inv_pow]; ring

/-- Explicit Fréchet derivative of `stereoProjAmbient D` away from $\{\chi_{D+1} = 1\}$. -/
theorem hasFDerivAt_stereoProjAmbient (D : ℕ) {χ : EuclideanSpace ℝ (Fin (D + 1))}
    (hχ : χ (Fin.last D) ≠ 1) :
    HasFDerivAt (stereoProjAmbient D) (stereoProjFDeriv D χ) χ := by
  let projCast : EuclideanSpace ℝ (Fin (D + 1)) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D ↦ ℝ)).symm :
      (Fin D → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin D)).comp
      (ContinuousLinearMap.pi fun i : Fin D ↦ EuclideanSpace.proj (Fin.castSucc i))
  let coordLast : EuclideanSpace ℝ (Fin (D + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last D)
  have hsub_ne : 1 - coordLast χ ≠ 0 := sub_ne_zero.mpr hχ.symm
  have hinv : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin (D + 1)) ↦ (1 - coordLast η)⁻¹) _ χ :=
    (hasDerivAt_inv hsub_ne).comp_hasFDerivAt χ ((coordLast.hasFDerivAt (x := χ)).const_sub 1)
  have hmain : HasFDerivAt (stereoProjAmbient D) _ χ :=
    (hinv.smul (projCast.hasFDerivAt (x := χ))).congr_of_eventuallyEq
      (Eventually.of_forall fun η ↦ by
        ext i; dsimp [projCast, coordLast]
        simp only [PiLp.continuousLinearEquiv_symm_apply, div_eq_inv_mul])
  refine hmain.congr_fderiv ?_
  ext V i
  dsimp [projCast, coordLast]
  simp only [stereoProjFDeriv_apply, add_apply, smul_apply, neg_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
    ContinuousLinearMap.pi_apply, PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, div_eq_mul_inv]
  ring

private theorem inner_euclideanSpace_eq_sum {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    ⟪a, b⟫_ℝ = ∑ i : Fin n, a i * b i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- On tangent vectors orthogonal to $\chi \in \mathcal{S}^D \setminus \{\mathsf{N}\}$, the
Fréchet derivative of `stereoProjAmbient D` scales inner products by $(1 - \chi_{D+1})^{-2}$. -/
theorem inner_fderiv_stereoProjAmbient (D : ℕ) {χ : EuclideanSpace ℝ (Fin (D + 1))}
    (hχ : χ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)
    (hne : χ ≠ northPole D) {V W : EuclideanSpace ℝ (Fin (D + 1))}
    (hV : ⟪χ, V⟫_ℝ = 0) (hW : ⟪χ, W⟫_ℝ = 0) :
    ⟪fderiv ℝ (stereoProjAmbient D) χ V, fderiv ℝ (stereoProjAmbient D) χ W⟫_ℝ =
      (1 / (1 - χ (Fin.last D)) ^ 2) * ⟪V, W⟫_ℝ := by
  have hlast_ne : χ (Fin.last D) ≠ 1 := (ne_northPole_iff_last_ne_one D hχ).mp hne
  have hsub_ne : 1 - χ (Fin.last D) ≠ 0 := sub_ne_zero.mpr hlast_ne.symm
  rw [(hasFDerivAt_stereoProjAmbient D hlast_ne).fderiv]
  have hnorm_sq : ∑ i : Fin D, χ (Fin.castSucc i) ^ 2 = 1 - χ (Fin.last D) ^ 2 := by
    have h1 : ∑ i : Fin (D + 1), χ i ^ 2 = 1 := by simpa [EuclideanSpace.sphere_zero_eq] using hχ
    rw [Fin.sum_univ_castSucc] at h1; linarith
  have hχV : ∑ i : Fin D, χ (Fin.castSucc i) * V (Fin.castSucc i) =
      -(χ (Fin.last D) * V (Fin.last D)) := by
    rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_castSucc] at hV; linarith
  have hχW : ∑ i : Fin D, χ (Fin.castSucc i) * W (Fin.castSucc i) =
      -(χ (Fin.last D) * W (Fin.last D)) := by
    rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_castSucc] at hW; linarith
  have hVW : ∑ i : Fin D, V (Fin.castSucc i) * W (Fin.castSucc i) =
      ⟪V, W⟫_ℝ - V (Fin.last D) * W (Fin.last D) := by
    rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_castSucc]; linarith
  rw [inner_euclideanSpace_eq_sum]
  set s := 1 - χ (Fin.last D)
  have hterm : ∀ i : Fin D,
      stereoProjFDeriv D χ V i * stereoProjFDeriv D χ W i =
        V (Fin.castSucc i) * W (Fin.castSucc i) / s ^ 2 +
          (V (Fin.last D) / s ^ 3) * (χ (Fin.castSucc i) * W (Fin.castSucc i)) +
          (W (Fin.last D) / s ^ 3) * (χ (Fin.castSucc i) * V (Fin.castSucc i)) +
          (V (Fin.last D) * W (Fin.last D) / s ^ 4) * χ (Fin.castSucc i) ^ 2 := fun i ↦ by
    simp only [stereoProjFDeriv_apply, s]; field_simp; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    hχV, hχW, hnorm_sq, hVW]
  dsimp [s]; field_simp; ring

/-- The restriction of `fderiv ℝ (stereoProjAmbient D) χ` to the tangent hyperplane `(ℝ ∙ χ)ᗮ` is
a conformal linear map. -/
theorem isConformalMap_fderiv_stereoProjAmbient (D : ℕ)
    {χ : EuclideanSpace ℝ (Fin (D + 1))}
    (hχ : χ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)
    (hne : χ ≠ northPole D) :
    IsConformalMap ((fderiv ℝ (stereoProjAmbient D) χ).comp (ℝ ∙ χ)ᗮ.subtypeL) := by
  have hpos : 0 < 1 / (1 - χ (Fin.last D)) ^ 2 :=
    one_div_pos.mpr (sq_pos_of_pos (one_sub_last_pos D hχ hne))
  rw [isConformalMap_iff]
  refine ⟨1 / (1 - χ (Fin.last D)) ^ 2, hpos, fun V W ↦ ?_⟩
  simpa [Submodule.coe_inner] using inner_fderiv_stereoProjAmbient D hχ hne
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp V.2)
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp W.2)

/-- Restricted to the tangent hyperplane `(ℝ ∙ χ)ᗮ` at $\chi \in \mathcal{S}^D \setminus
\{\mathsf{N}\}$, `stereoProjAmbient D` is conformal at the origin. -/
theorem conformalAt_stereoProjAmbient (D : ℕ) {χ : EuclideanSpace ℝ (Fin (D + 1))}
    (hχ : χ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)
    (hne : χ ≠ northPole D) :
    ConformalAt (fun v : (ℝ ∙ χ)ᗮ ↦ stereoProjAmbient D (χ + v)) 0 := by
  have hlast_ne : χ (Fin.last D) ≠ 1 := (ne_northPole_iff_last_ne_one D hχ).mp hne
  have hdiff : HasFDerivAt (stereoProjAmbient D) (fderiv ℝ (stereoProjAmbient D) χ)
      (χ + ((0 : (ℝ ∙ χ)ᗮ) : EuclideanSpace ℝ (Fin (D + 1)))) := by
    rw [ZeroMemClass.coe_zero, add_zero, (hasFDerivAt_stereoProjAmbient D hlast_ne).fderiv]
    exact hasFDerivAt_stereoProjAmbient D hlast_ne
  have hadd := ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (D + 1)))).hasFDerivAt
    (x := ((0 : (ℝ ∙ χ)ᗮ) : EuclideanSpace ℝ (Fin (D + 1))))).const_add χ
  have hcomp := (hdiff.comp _ hadd).comp (0 : (ℝ ∙ χ)ᗮ)
    ((ℝ ∙ χ)ᗮ.subtypeL.hasFDerivAt (x := (0 : (ℝ ∙ χ)ᗮ)))
  rw [ContinuousLinearMap.comp_id] at hcomp
  exact ⟨_, hcomp, isConformalMap_fderiv_stereoProjAmbient D hχ hne⟩

/-- Spherical inversion centered at `northPole D` with radius $\sqrt{2}$ is conformal at every
point $\chi \neq \mathsf{N}$ in $\mathbb{R}^{D+1}$. -/
theorem conformalAt_inversion_northPole (D : ℕ) {χ : EuclideanSpace ℝ (Fin (D + 1))}
    (hne : χ ≠ northPole D) :
    ConformalAt (EuclideanGeometry.inversion (northPole D) (Real.sqrt 2)) χ := by
  refine ⟨_, EuclideanGeometry.hasFDerivAt_inversion (R := Real.sqrt 2) hne, ?_⟩
  have hcoeff_ne : (Real.sqrt 2 / dist χ (northPole D)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (div_ne_zero (Real.sqrt_ne_zero'.mpr zero_lt_two) (dist_ne_zero.mpr hne))
  exact ((ℝ ∙ (χ - northPole D))ᗮ.reflection.toLinearIsometry.isConformalMap).smul hcoeff_ne

/-- Alternative proof of global conformality of `stereoInvAmbient D` via spherical inversion
centered at `northPole D` with radius $\sqrt{2}$. -/
theorem conformal_stereoInvAmbient_of_inversion (D : ℕ) :
    Conformal (stereoInvAmbient D) := by
  intro u
  have hcomp :
      stereoInvAmbient D =
        EuclideanGeometry.inversion (northPole D) (Real.sqrt 2) ∘ equatorialEmbed D :=
    funext fun x ↦ stereoInvAmbient_eq_inversion D x
  have heq : ConformalAt (equatorialEmbed D) u :=
    ⟨(equatorialEmbed D).toContinuousLinearMap,
      (equatorialEmbed D).toContinuousLinearMap.hasFDerivAt,
      (equatorialEmbed D).isConformalMap⟩
  rw [hcomp]
  exact (conformalAt_inversion_northPole D (equatorialEmbed_ne_northPole D u)).comp u heq

/-! ### Target Hyperplane Homothety (Theorem 3, First Method, Step 5) -/

/-- Replacing the equatorial target hyperplane $\{y_{D+1} = 0\}$ by any parallel target hyperplane
$\{y_{D+1} = c\}$ ($c \neq 1$) scales the stereographic projection $\mathcal{P}_D(\chi)$ by the
homothety factor $1 - c$ along the ray from `northPole D` through $\chi$. -/
theorem stereoProj_hyperplane_homothety (D : ℕ) (c : ℝ) (hc : c ≠ 1) (χ : PuncturedSphere D) :
    let y : EuclideanSpace ℝ (Fin (D + 1)) :=
      equatorialEmbed D ((1 - c) • stereoProj D χ) + c • northPole D
    y (Fin.last D) = c ∧
      y - northPole D =
        ((1 - c) / (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D))) •
          ((χ : EuclideanSpace ℝ (Fin (D + 1))) - northPole D) ∧
      y ≠ northPole D := by
  dsimp only
  set y : EuclideanSpace ℝ (Fin (D + 1)) :=
    equatorialEmbed D ((1 - c) • stereoProj D χ) + c • northPole D
  have hy_last : y (Fin.last D) = c := by simp [y]
  refine ⟨hy_last, ?_, ?_⟩
  · have hsub : y - northPole D =
        (1 - c) • (equatorialEmbed D (stereoProj D χ) - northPole D) := by
      dsimp only [y]
      rw [map_smul, smul_sub]
      module
    rw [hsub, stereoProj_lineMap_eq D χ, smul_smul, div_eq_mul_inv]
  · intro hy
    have hlast : y (Fin.last D) = northPole D (Fin.last D) :=
      congrArg (fun v ↦ v (Fin.last D)) hy
    rw [hy_last, northPole_apply_last] at hlast
    exact hc hlast

/-- Any non-degenerate hyperplane homothety $x \mapsto (1 - c) x$ ($c \neq 1$) on $\mathbb{R}^D$ is
globally conformal. -/
theorem conformal_homothety_smul (D : ℕ) {c : ℝ} (hc : c ≠ 1) :
    Conformal (fun x : EuclideanSpace ℝ (Fin D) ↦ (1 - c) • x) :=
  fun x ↦ conformalAt_const_smul (sub_ne_zero.mpr hc.symm) x

/-! ### Angle Preservation for Tangent Vectors and Smooth Curves -/

/-- The differential of `stereoInvAmbient D` preserves unoriented angles between vectors. -/
theorem angle_fderiv_stereoInvAmbient (D : ℕ) (u v w : EuclideanSpace ℝ (Fin D)) :
    InnerProductGeometry.angle (fderiv ℝ (stereoInvAmbient D) u v)
        (fderiv ℝ (stereoInvAmbient D) u w) =
      InnerProductGeometry.angle v w := by
  rw [fderiv_stereoInvAmbient]
  exact InnerProductGeometry.ConformalAt.preserves_angle
    (hasFDerivAt_stereoInvAmbient D u) (conformalAt_stereoInvAmbient D u) v w

/-- `stereoInvAmbient D` preserves intersection angles between differentiable curves in
$\mathbb{R}^D$. -/
theorem angle_deriv_comp_stereoInvAmbient (D : ℕ)
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin D)} {t₀ : ℝ}
    (hγ₁ : DifferentiableAt ℝ γ₁ t₀) (hγ₂ : DifferentiableAt ℝ γ₂ t₀)
    (heq : γ₁ t₀ = γ₂ t₀) :
    InnerProductGeometry.angle (deriv (stereoInvAmbient D ∘ γ₁) t₀)
        (deriv (stereoInvAmbient D ∘ γ₂) t₀) =
      InnerProductGeometry.angle (deriv γ₁ t₀) (deriv γ₂ t₀) := by
  have hd (γ : ℝ → EuclideanSpace ℝ (Fin D)) (hγ : DifferentiableAt ℝ γ t₀) :
      deriv (stereoInvAmbient D ∘ γ) t₀ =
        fderiv ℝ (stereoInvAmbient D) (γ t₀) (deriv γ t₀) := by
    rw [fderiv_stereoInvAmbient]
    exact ((hasFDerivAt_stereoInvAmbient D (γ t₀)).comp_hasDerivAt t₀ hγ.hasDerivAt).deriv
  rw [hd γ₁ hγ₁, hd γ₂ hγ₂, ← heq]
  exact angle_fderiv_stereoInvAmbient D (γ₁ t₀) (deriv γ₁ t₀) (deriv γ₂ t₀)

/-- The differential of `stereoProjAmbient D` at $\chi \in \mathcal{S}^D \setminus \{\mathsf{N}\}$
preserves angles between tangent vectors orthogonal to $\chi$. -/
theorem angle_fderiv_stereoProjAmbient (D : ℕ) {χ : EuclideanSpace ℝ (Fin (D + 1))}
    (hχ : χ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)
    (hne : χ ≠ northPole D) {V W : EuclideanSpace ℝ (Fin (D + 1))}
    (hV : ⟪χ, V⟫_ℝ = 0) (hW : ⟪χ, W⟫_ℝ = 0) :
    InnerProductGeometry.angle (fderiv ℝ (stereoProjAmbient D) χ V)
        (fderiv ℝ (stereoProjAmbient D) χ W) =
      InnerProductGeometry.angle V W := by
  let V' : (ℝ ∙ χ)ᗮ := ⟨V, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hV⟩
  let W' : (ℝ ∙ χ)ᗮ := ⟨W, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hW⟩
  have h := InnerProductGeometry.IsConformalMap.preserves_angle
    (isConformalMap_fderiv_stereoProjAmbient D hχ hne) V' W'
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at h
  rw [h, ← (ℝ ∙ χ)ᗮ.subtypeₗᵢ.angle_map V' W']
  rfl

private theorem inner_deriv_eq_zero_of_mem_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ → E} {t₀ : ℝ}
    (hγ_mem : ∀ t, γ t ∈ Metric.sphere (0 : E) 1) (hγ_diff : DifferentiableAt ℝ γ t₀) :
    ⟪γ t₀, deriv γ t₀⟫_ℝ = 0 := by
  have hconst : (fun t ↦ ⟪γ t, γ t⟫_ℝ) = fun _ ↦ (1 : ℝ) := by
    ext t
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (hγ_mem t), one_pow]
  have hd : HasDerivAt (fun t ↦ ⟪γ t, γ t⟫_ℝ)
      (⟪γ t₀, deriv γ t₀⟫_ℝ + ⟪deriv γ t₀, γ t₀⟫_ℝ) t₀ :=
    HasDerivAt.inner ℝ hγ_diff.hasDerivAt hγ_diff.hasDerivAt
  have hzero : ⟪γ t₀, deriv γ t₀⟫_ℝ + ⟪deriv γ t₀, γ t₀⟫_ℝ = 0 := by
    rw [← hd.deriv, hconst, deriv_const]
  have hcomm : ⟪deriv γ t₀, γ t₀⟫_ℝ = ⟪γ t₀, deriv γ t₀⟫_ℝ := real_inner_comm _ _
  rw [hcomm] at hzero
  linarith

/-- `stereoProjAmbient D` preserves intersection angles between differentiable curves on the
unit hypersphere $\mathcal{S}^D$ meeting away from `northPole D`. -/
theorem angle_deriv_comp_stereoProjAmbient (D : ℕ)
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin (D + 1))} {t₀ : ℝ}
    (hγ₁_mem : ∀ t, γ₁ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)
    (hγ₂_mem : ∀ t, γ₂ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)
    (hγ₁ : DifferentiableAt ℝ γ₁ t₀) (hγ₂ : DifferentiableAt ℝ γ₂ t₀)
    (heq : γ₁ t₀ = γ₂ t₀) (hne : γ₁ t₀ ≠ northPole D) :
    InnerProductGeometry.angle (deriv (stereoProjAmbient D ∘ γ₁) t₀)
        (deriv (stereoProjAmbient D ∘ γ₂) t₀) =
      InnerProductGeometry.angle (deriv γ₁ t₀) (deriv γ₂ t₀) := by
  have hlast_ne : γ₁ t₀ (Fin.last D) ≠ 1 :=
    (ne_northPole_iff_last_ne_one D (hγ₁_mem t₀)).mp hne
  have hd₁ : deriv (stereoProjAmbient D ∘ γ₁) t₀ =
      fderiv ℝ (stereoProjAmbient D) (γ₁ t₀) (deriv γ₁ t₀) := by
    rw [(hasFDerivAt_stereoProjAmbient D hlast_ne).fderiv]
    exact ((hasFDerivAt_stereoProjAmbient D hlast_ne).comp_hasDerivAt t₀ hγ₁.hasDerivAt).deriv
  have hd₂ : deriv (stereoProjAmbient D ∘ γ₂) t₀ =
      fderiv ℝ (stereoProjAmbient D) (γ₁ t₀) (deriv γ₂ t₀) := by
    rw [heq, (hasFDerivAt_stereoProjAmbient D (heq ▸ hlast_ne)).fderiv]
    exact ((hasFDerivAt_stereoProjAmbient D (heq ▸ hlast_ne)).comp_hasDerivAt t₀
      hγ₂.hasDerivAt).deriv
  have hV₁ : ⟪γ₁ t₀, deriv γ₁ t₀⟫_ℝ = 0 := inner_deriv_eq_zero_of_mem_sphere hγ₁_mem hγ₁
  have hV₂ : ⟪γ₁ t₀, deriv γ₂ t₀⟫_ℝ = 0 := by
    rw [heq]
    exact inner_deriv_eq_zero_of_mem_sphere hγ₂_mem hγ₂
  rw [hd₁, hd₂]
  exact angle_fderiv_stereoProjAmbient D (hγ₁_mem t₀) hne hV₁ hV₂

end Papers.arxiv_2512_11916
