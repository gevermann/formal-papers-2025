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
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Images of Affine Subspaces, Hyperspheres, and Circles under Stereographic Projection

Formalization of Section 1 (Theorem 2 items 7–9) of Nicholas J. Daras,
*Conformal dimensionality reduction / increase* (`arXiv:2512.11916v1`): images of affine
subspaces, the hyperplane correspondence `sphereHyperplane` for hyperspheres, and forward/inverse
circle and line correspondences on $\mathcal{S}^D$.
-/

public section

noncomputable section

open Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2512_11916

/-! ### Private Helpers -/

private theorem stereoInvAmbient_eq_lineMap (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    stereoInvAmbient D x =
      AffineMap.lineMap (northPole D) (equatorialEmbed D x) (2 / (‖x‖ ^ 2 + 1)) := by
  have hpos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  rw [AffineMap.lineMap_apply_module]
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [stereoInvAmbient_apply_last, equatorialEmbed_apply_last, northPole_apply_last]
    field_simp; ring
  · simp [stereoInvAmbient_apply_castSucc, equatorialEmbed_apply_castSucc, northPole_apply_castSucc]
    ring

private theorem inner_euclideanSpace_eq_sum {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    ⟪a, b⟫_ℝ = ∑ i : Fin n, a i * b i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private theorem dist_northPole_sq (D : ℕ) (q : EuclideanSpace ℝ (Fin (D + 1))) :
    dist (northPole D) q ^ 2 = 1 - 2 * q (Fin.last D) + ‖q‖ ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real, norm_northPole,
    show ⟪northPole D, q⟫_ℝ = q (Fin.last D) from by
      rw [northPole_def, EuclideanSpace.inner_single_left]; simp]; ring

private theorem inner_puncturedSphere_eq (D : ℕ) (χ : PuncturedSphere D)
    (q : EuclideanSpace ℝ (Fin (D + 1))) :
    ⟪(χ : EuclideanSpace ℝ (Fin (D + 1))), q⟫_ℝ =
      (2 * ∑ i : Fin D, stereoProj D χ i * q (Fin.castSucc i) +
        (‖stereoProj D χ‖ ^ 2 - 1) * q (Fin.last D)) / (‖stereoProj D χ‖ ^ 2 + 1) := by
  set x := stereoProj D χ
  rw [show (χ : EuclideanSpace ℝ (Fin (D + 1))) = stereoInvAmbient D x from by
    rw [← coe_stereoInv, stereoInv_stereoProj], inner_euclideanSpace_eq_sum, Fin.sum_univ_castSucc]
  simp only [stereoInvAmbient_apply_castSucc, stereoInvAmbient_apply_last]
  simp_rw [show ∀ i : Fin D, (2 * x i / (‖x‖ ^ 2 + 1)) * q (Fin.castSucc i) =
    (2 * (x i * q (Fin.castSucc i))) / (‖x‖ ^ 2 + 1) from fun i ↦ by ring,
    ← Finset.sum_div, ← Finset.mul_sum]; ring

private theorem mem_comap_equatorialEmbed_stereoProj (D : ℕ)
    (W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (D + 1))))
    (hNW : northPole D ∈ W) (χ : PuncturedSphere D) :
    stereoProj D χ ∈ W.comap (equatorialEmbed D).toAffineMap ↔
      (χ : EuclideanSpace ℝ (Fin (D + 1))) ∈ W := by
  rw [AffineSubspace.mem_comap]
  have hinv : stereoInvAmbient D (stereoProj D χ) = (χ : EuclideanSpace ℝ (Fin (D + 1))) := by
    rw [← coe_stereoInv, stereoInv_stereoProj]
  constructor
  · intro hExW; rw [← hinv, stereoInvAmbient_eq_lineMap]; exact AffineMap.lineMap_mem _ hNW hExW
  · intro hχW
    set c : ℝ := 2 / (‖stereoProj D χ‖ ^ 2 + 1)
    have hline : AffineMap.lineMap (northPole D) (equatorialEmbed D (stereoProj D χ)) c ∈ W := by
      simpa [c, ← stereoInvAmbient_eq_lineMap, hinv] using hχW
    have h1 : c⁻¹ * c = 1 := inv_mul_cancel₀ (by positivity)
    have hEx : (equatorialEmbed D).toAffineMap (stereoProj D χ) =
        AffineMap.lineMap (northPole D)
          (AffineMap.lineMap (northPole D) (equatorialEmbed D (stereoProj D χ)) c) c⁻¹ := by
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, smul_add, smul_smul,
        smul_smul, h1, one_smul, ← add_assoc, ← add_smul,
        show (1 - c⁻¹) + c⁻¹ * (1 - c) = 0 by rw [mul_sub, mul_one, h1]; ring,
        zero_smul, zero_add]; rfl
    rw [hEx]; exact AffineMap.lineMap_mem _ hNW hline

private theorem comap_equatorialEmbed_nonempty_and_finrank (D : ℕ)
    (W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (D + 1))))
    (hNW : northPole D ∈ W) {p₁ : EuclideanSpace ℝ (Fin (D + 1))}
    (hp₁W : p₁ ∈ W) (hp₁_ne : p₁ (Fin.last D) ≠ 1) :
    (W.comap (equatorialEmbed D).toAffineMap : Set (EuclideanSpace ℝ (Fin D))).Nonempty ∧
      Module.finrank ℝ (W.comap (equatorialEmbed D).toAffineMap).direction + 1 =
        Module.finrank ℝ W.direction := by
  let E := (equatorialEmbed D).toAffineMap
  let Q := W.comap E
  have hsub_ne : 1 - p₁ (Fin.last D) ≠ 0 := sub_ne_zero.mpr hp₁_ne.symm
  have hQ_ne : (Q : Set (EuclideanSpace ℝ (Fin D))).Nonempty := by
    let y₀ := AffineMap.lineMap (northPole D) p₁ (1 - p₁ (Fin.last D))⁻¹
    have hy₀_last : y₀ (Fin.last D) = 0 := by
      simp [y₀, AffineMap.lineMap_apply_module, northPole_apply_last]; field_simp; ring
    let x₀ : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 (fun i : Fin D ↦ y₀ (Fin.castSucc i))
    have hEx₀ : E x₀ = y₀ := by
      ext i; refine Fin.lastCases (by simp [E, hy₀_last]) (fun j ↦ by simp [E, x₀]) i
    exact ⟨x₀, by change E x₀ ∈ W; rw [hEx₀]; exact AffineMap.lineMap_mem _ hNW hp₁W⟩
  have hQ_dir : Q.direction = W.direction.comap E.linear :=
    AffineSubspace.direction_comap ((AffineSubspace.nonempty_iff_ne_bot Q).mp hQ_ne)
  let φ : W.direction →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (Fin.last D)).toLinearMap.comp W.direction.subtype
  have hφ_surj : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']; intro r
    have hv : p₁ -ᵥ northPole D ∈ W.direction := AffineSubspace.vsub_mem_direction hp₁W hNW
    have hv_last : (p₁ -ᵥ northPole D) (Fin.last D) ≠ 0 := by
      simp [vsub_eq_sub, sub_ne_zero.mpr hp₁_ne]
    refine ⟨(r / (p₁ -ᵥ northPole D) (Fin.last D)) • ⟨p₁ -ᵥ northPole D, hv⟩, ?_⟩
    simp only [φ, LinearMap.comp_apply, Submodule.coe_smul_of_tower, Submodule.coe_subtype,
      ContinuousLinearMap.coe_coe, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
    exact div_mul_cancel₀ r hv_last
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) + 1 = Module.finrank ℝ W.direction := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hφ_surj, finrank_top, Module.finrank_self, add_comm] at hrk; exact hrk
  have hQ_dim : Module.finrank ℝ Q.direction = Module.finrank ℝ (LinearMap.ker φ) := by
    let ψ : Q.direction →ₗ[ℝ] LinearMap.ker φ :=
      { toFun := fun v ↦ ⟨⟨E.linear v.1, Submodule.mem_comap.mp (hQ_dir ▸ v.2)⟩, by simp [φ, E]⟩
        map_add' := fun _ _ ↦ by ext; simp [E]
        map_smul' := fun _ _ ↦ by ext; simp [E] }
    have hψ_inj : Function.Injective ψ := fun u v huv ↦ Subtype.ext <|
      (equatorialEmbed D).injective <|
        congrArg (fun z : LinearMap.ker φ ↦ (z.1 : EuclideanSpace ℝ (Fin (D + 1)))) huv
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨⟨w, hwW⟩, hwker⟩
      have hw_last : w (Fin.last D) = 0 := by simpa [φ] using hwker
      let u : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 (fun i : Fin D ↦ w (Fin.castSucc i))
      have hEu : E.linear u = w := by
        ext i; refine Fin.lastCases (by simp [E, hw_last]) (fun j ↦ by simp [E, u]) i
      exact ⟨⟨u, by rw [hQ_dir, Submodule.mem_comap, hEu]; exact hwW⟩, by ext; simp [ψ, hEu]⟩
    exact (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).finrank_eq
  exact ⟨hQ_ne, hQ_dim ▸ hker_dim⟩

private theorem finrank_affineSpan_insert_northPole (D : ℕ)
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin D))) {x₀ : EuclideanSpace ℝ (Fin D)}
    (hx₀ : x₀ ∈ A) :
    Module.finrank ℝ
        (affineSpan ℝ (insert (northPole D)
          (equatorialEmbed D '' (A : Set (EuclideanSpace ℝ (Fin D)))))).direction =
      Module.finrank ℝ A.direction + 1 := by
  let S := A.map (equatorialEmbed D).toAffineMap
  have hS_coe : (S : Set (EuclideanSpace ℝ (Fin (D + 1)))) =
      equatorialEmbed D '' (A : Set (EuclideanSpace ℝ (Fin D))) :=
    AffineSubspace.coe_map (equatorialEmbed D).toAffineMap A
  rw [show affineSpan ℝ (insert (northPole D)
      (equatorialEmbed D '' (A : Set (EuclideanSpace ℝ (Fin D))))) =
      affineSpan ℝ (insert (northPole D) (S : Set (EuclideanSpace ℝ (Fin (D + 1))))) by
    rw [hS_coe], AffineSubspace.direction_affineSpan_insert (AffineSubspace.mem_map_of_mem _ hx₀)]
  have hS_dir : S.direction = A.direction.map (equatorialEmbed D).toLinearMap :=
    AffineSubspace.map_direction (equatorialEmbed D).toAffineMap A
  have hS_dim : Module.finrank ℝ S.direction = Module.finrank ℝ A.direction := by
    rw [hS_dir]; exact (Submodule.equivMapOfInjective (equatorialEmbed D).toLinearMap
      (equatorialEmbed D).injective A.direction).symm.finrank_eq
  have hN_not_dir : northPole D -ᵥ equatorialEmbed D x₀ ∉ S.direction := by
    intro hmem; rw [hS_dir, Submodule.mem_map] at hmem; rcases hmem with ⟨u, _, hu⟩
    have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin (D + 1)) ↦ v (Fin.last D)) hu
    simp [vsub_eq_sub] at hlast
  have hsup :=
    Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ (northPole D -ᵥ equatorialEmbed D x₀)) S.direction
  rw [(Submodule.disjoint_span_singleton_of_notMem hN_not_dir).symm.eq_bot, finrank_bot, add_zero,
    finrank_span_singleton (vsub_ne_zero.mpr (equatorialEmbed_ne_northPole D x₀).symm)] at hsup
  exact hsup.trans (by rw [hS_dim, add_comm])

private theorem exists_unit_mem_of_finrank_eq_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Submodule ℝ E} (hdim : Module.finrank ℝ S = 2) :
    ∃ e ∈ S, ‖e‖ = 1 := by
  have hne : S ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hne
  exact ⟨‖v‖⁻¹ • v, S.smul_mem _ hv,
    by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]⟩

private theorem smul_unit_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {v : E} (hv : ‖v‖ = 1) (h : r • v = 0) : r = 0 :=
  (smul_eq_zero.mp h).elim id fun hv0 ↦ by rw [hv0, norm_zero] at hv; norm_num at hv

private theorem exists_mem_ball_of_two_mem_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : AffineSubspace ℝ E} {y₁ y₂ : E}
    (hy₁P : y₁ ∈ P) (hy₂P : y₂ ∈ P) (hy₁ : y₁ ∈ Metric.sphere (0 : E) 1)
    (hy₂ : y₂ ∈ Metric.sphere (0 : E) 1) (hne : y₁ ≠ y₂) :
    ∃ p ∈ P, ‖p‖ < 1 := by
  refine ⟨AffineMap.lineMap y₂ y₁ (1 / 2 : ℝ), AffineMap.lineMap_mem _ hy₂P hy₁P, ?_⟩
  have hp_eq : AffineMap.lineMap y₂ y₁ (1 / 2 : ℝ) = (1 / 2 : ℝ) • (y₁ + y₂) := by
    rw [AffineMap.lineMap_apply_module]; module
  have hpara : ‖y₁ + y₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 = 4 := by
    rw [norm_add_sq_real, norm_sub_sq_real, mem_sphere_zero_iff_norm.mp hy₁,
      mem_sphere_zero_iff_norm.mp hy₂]; ring
  have hsub_pos : 0 < ‖y₁ - y₂‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hp_sq : ‖AffineMap.lineMap y₂ y₁ (1 / 2 : ℝ)‖ ^ 2 < 1 := by
    rw [hp_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]; nlinarith
  nlinarith [norm_nonneg (AffineMap.lineMap y₂ y₁ (1 / 2 : ℝ))]

/-! ### Images of Affine Subspaces and Hyperspheres -/

/-- The image of an affine subspace $A \subseteq \mathbb{R}^D$ under `stereoInvAmbient D` is the
intersection of the punctured unit hypersphere $\mathcal{S}^D \setminus \{\mathsf{N}\}$ with the
affine span of $\{\mathsf{N}\} \cup \mathrm{equatorialEmbed}_D(A)$. -/
theorem image_stereoInvAmbient_affineSubspace (D : ℕ)
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin D))) :
    stereoInvAmbient D '' (A : Set (EuclideanSpace ℝ (Fin D))) =
      (affineSpan ℝ (insert (northPole D)
        (equatorialEmbed D '' (A : Set (EuclideanSpace ℝ (Fin D))))) :
        Set (EuclideanSpace ℝ (Fin (D + 1)))) ∩
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 \ {northPole D}) := by
  set W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (D + 1))) :=
    affineSpan ℝ (insert (northPole D)
      (equatorialEmbed D '' (A : Set (EuclideanSpace ℝ (Fin D)))))
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, stereoInvAmbient_mem_sphere D x, stereoInvAmbient_ne_northPole D x⟩
    rw [stereoInvAmbient_eq_lineMap]
    exact AffineMap.lineMap_mem _ (subset_affineSpan _ _ (mem_insert _ _))
      (subset_affineSpan _ _ (mem_insert_of_mem _ (mem_image_of_mem _ hx)))
  · rintro ⟨hyW, hy_sph, hy_ne⟩
    rcases Set.eq_empty_or_nonempty (A : Set (EuclideanSpace ℝ (Fin D))) with hA | ⟨x₀, hx₀⟩
    · have hW_eq : W = affineSpan ℝ {northPole D} := by simp [W, hA]
      rw [hW_eq, AffineSubspace.affineSpan_singleton] at hyW
      exact False.elim (hy_ne hyW)
    · let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (D + 1))) :=
        A.map (equatorialEmbed D).toAffineMap
      have hS_coe : (S : Set (EuclideanSpace ℝ (Fin (D + 1)))) =
          equatorialEmbed D '' (A : Set (EuclideanSpace ℝ (Fin D))) :=
        AffineSubspace.coe_map (equatorialEmbed D).toAffineMap A
      have hx₀S : equatorialEmbed D x₀ ∈ S := AffineSubspace.mem_map_of_mem _ hx₀
      have hyW' : y ∈ affineSpan ℝ (insert (northPole D) (S : Set _)) := by
        simpa [W, hS_coe] using hyW
      rcases (AffineSubspace.mem_affineSpan_insert_iff hx₀S (northPole D) y).mp hyW' with
        ⟨r, p₀, hp₀, rfl⟩
      rw [← SetLike.mem_coe, hS_coe] at hp₀
      rcases hp₀ with ⟨x₁, hx₁, rfl⟩
      have h1r : 1 - r ≠ 0 := by
        have hpos := one_sub_last_pos D hy_sph hy_ne
        have hlast : (r • (northPole D -ᵥ equatorialEmbed D x₀) +ᵥ equatorialEmbed D x₁)
            (Fin.last D) = r := by simp [vsub_eq_sub, vadd_eq_add]
        rw [hlast] at hpos; exact hpos.ne'
      let χ : PuncturedSphere D := ⟨⟨_, hy_sph⟩, hy_ne⟩
      let x₂ : EuclideanSpace ℝ (Fin D) := (1 - r)⁻¹ • (x₁ -ᵥ x₀) +ᵥ x₀
      have hproj_eq : stereoProj D χ = x₂ := by
        ext i
        simp only [stereoProj_apply, χ, x₂, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, northPole_apply_castSucc,
          equatorialEmbed_apply_castSucc, zero_sub, northPole_apply_last,
          equatorialEmbed_apply_last, add_zero]
        rw [show 1 - r * (1 - (0 : ℝ)) = 1 - r by ring, div_eq_mul_inv]
        rw [show (r * -x₀ i + x₁ i) * (1 - r)⁻¹ =
          ((1 - r) * (1 - r)⁻¹) * x₀ i + (1 - r)⁻¹ * (x₁ i - x₀ i) by ring,
          mul_inv_cancel₀ h1r, one_mul, add_comm]
      exact ⟨x₂, AffineSubspace.vadd_mem_of_mem_direction
        (A.direction.smul_mem _ (AffineSubspace.vsub_mem_direction hx₁ hx₀)) hx₀,
        by rw [← hproj_eq, ← coe_stereoInv, stereoInv_stereoProj]⟩

private theorem mem_affineSpan_insert_northPole_iff (D : ℕ)
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin D))) (χ : PuncturedSphere D) :
    (χ : EuclideanSpace ℝ (Fin (D + 1))) ∈
      affineSpan ℝ (insert (northPole D)
        (equatorialEmbed D '' (A : Set (EuclideanSpace ℝ (Fin D))))) ↔
      stereoProj D χ ∈ A := by
  have himg := image_stereoInvAmbient_affineSubspace D A
  constructor
  · intro hχW
    have hmem : (χ : EuclideanSpace ℝ (Fin (D + 1))) ∈
        ↑(affineSpan ℝ (insert (northPole D) (equatorialEmbed D '' (A : Set _)))) ∩
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 \ {northPole D}) :=
      ⟨hχW, χ.1.2, χ.2⟩
    rw [← himg] at hmem; rcases hmem with ⟨x, hxA, hx_eq⟩
    have hχx : stereoInv D x = χ := puncturedSphere_ext (by simpa [coe_stereoInv] using hx_eq)
    rw [← hχx, stereoProj_stereoInv]; exact hxA
  · intro hxA
    have hmem : (χ : EuclideanSpace ℝ (Fin (D + 1))) ∈
        stereoInvAmbient D '' (A : Set (EuclideanSpace ℝ (Fin D))) :=
      ⟨stereoProj D χ, hxA, by rw [← coe_stereoInv, stereoInv_stereoProj]⟩
    rw [himg] at hmem; exact hmem.1

private theorem norm_sq_sphereHyperplane_normal (D : ℕ) (c : EuclideanSpace ℝ (Fin D)) (r : ℝ) :
    0 < ‖(2 : ℝ) • equatorialEmbed D c + (‖c‖ ^ 2 - r ^ 2 - 1) • northPole D‖ ^ 2 := by
  have hsq :
      ‖(2 : ℝ) • equatorialEmbed D c + (‖c‖ ^ 2 - r ^ 2 - 1) • northPole D‖ ^ 2 =
        4 * ‖c‖ ^ 2 + (‖c‖ ^ 2 - r ^ 2 - 1) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, norm_equatorialEmbed, norm_northPole,
      real_inner_smul_left, real_inner_smul_right, inner_equatorialEmbed_northPole]; ring
  rw [hsq]; nlinarith [sq_nonneg ‖c‖, sq_nonneg r, sq_nonneg (‖c‖ ^ 2 - r ^ 2 - 1)]

private theorem inner_sphereHyperplane_normal (D : ℕ) (c : EuclideanSpace ℝ (Fin D)) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin (D + 1))) :
    ⟪y, (2 : ℝ) • equatorialEmbed D c + (‖c‖ ^ 2 - r ^ 2 - 1) • northPole D⟫_ℝ =
      2 * ⟪y, equatorialEmbed D c⟫_ℝ + (‖c‖ ^ 2 - r ^ 2 - 1) * y (Fin.last D) := by
  have hinner_N : ⟪y, northPole D⟫_ℝ = y (Fin.last D) := by
    rw [northPole_def, EuclideanSpace.inner_single_right]; simp
  simp only [inner_add_right, real_inner_smul_right, hinner_N]

/-- The affine hyperplane in $\mathbb{R}^{D+1}$ corresponding under inverse stereographic
projection to the hypersphere in $\mathbb{R}^D$ with center $c$ and radius $r$. -/
@[expose] def sphereHyperplane (D : ℕ) (c : EuclideanSpace ℝ (Fin D)) (r : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin (D + 1))) :=
  let n : EuclideanSpace ℝ (Fin (D + 1)) :=
    (2 : ℝ) • equatorialEmbed D c + (‖c‖ ^ 2 - r ^ 2 - 1) • northPole D
  AffineSubspace.mk' (((‖c‖ ^ 2 - r ^ 2 + 1) / ‖n‖ ^ 2) • n) (ℝ ∙ n)ᗮ

/-- Unfolding lemma for `sphereHyperplane`. -/
theorem sphereHyperplane_def (D : ℕ) (c : EuclideanSpace ℝ (Fin D)) (r : ℝ) :
    sphereHyperplane D c r =
      let n : EuclideanSpace ℝ (Fin (D + 1)) :=
        (2 : ℝ) • equatorialEmbed D c + (‖c‖ ^ 2 - r ^ 2 - 1) • northPole D
      AffineSubspace.mk' (((‖c‖ ^ 2 - r ^ 2 + 1) / ‖n‖ ^ 2) • n) (ℝ ∙ n)ᗮ :=
  rfl

/-- Membership in `sphereHyperplane D c r` characterized by a linear inner-product equation. -/
@[simp]
theorem mem_sphereHyperplane_iff (D : ℕ) (c : EuclideanSpace ℝ (Fin D)) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin (D + 1))) :
    y ∈ sphereHyperplane D c r ↔
      2 * ⟪y, equatorialEmbed D c⟫_ℝ + (‖c‖ ^ 2 - r ^ 2 - 1) * y (Fin.last D) =
        ‖c‖ ^ 2 - r ^ 2 + 1 := by
  let n : EuclideanSpace ℝ (Fin (D + 1)) :=
    (2 : ℝ) • equatorialEmbed D c + (‖c‖ ^ 2 - r ^ 2 - 1) • northPole D
  have hn_pos : 0 < ‖n‖ ^ 2 := norm_sq_sphereHyperplane_normal D c r
  have hp₀ : ⟪((‖c‖ ^ 2 - r ^ 2 + 1) / ‖n‖ ^ 2) • n, n⟫_ℝ = ‖c‖ ^ 2 - r ^ 2 + 1 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn_pos.ne']
  rw [sphereHyperplane, AffineSubspace.mem_mk', Submodule.mem_orthogonal_singleton_iff_inner_left,
    vsub_eq_sub, inner_sub_left, hp₀, sub_eq_zero, inner_sphereHyperplane_normal, eq_comm]

/-- Squared Euclidean distance to $c$ equals $r^2$ if and only if `stereoInvAmbient D x` lies in
`sphereHyperplane D c r`. -/
theorem dist_sq_eq_iff_stereoInvAmbient (D : ℕ) (c x : EuclideanSpace ℝ (Fin D)) (r : ℝ) :
    dist x c ^ 2 = r ^ 2 ↔ stereoInvAmbient D x ∈ sphereHyperplane D c r := by
  rw [mem_sphereHyperplane_iff]
  have hpos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have hinner_eq : ⟪stereoInvAmbient D x, equatorialEmbed D c⟫_ℝ =
      2 * ⟪x, c⟫_ℝ / (‖x‖ ^ 2 + 1) := by
    rw [stereoInvAmbient_eq_lineMap, AffineMap.lineMap_apply_module, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, inner_northPole_equatorialEmbed,
      inner_equatorialEmbed]; ring
  rw [dist_eq_norm, norm_sub_sq_real, hinner_eq, stereoInvAmbient_apply_last]
  constructor <;> intro h
  · field_simp; linear_combination (-2 : ℝ) * h
  · have hmul := congrArg (· * (‖x‖ ^ 2 + 1)) h
    have hpoly :
        (2 * (2 * ⟪x, c⟫_ℝ / (‖x‖ ^ 2 + 1)) +
          (‖c‖ ^ 2 - r ^ 2 - 1) * ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1))) * (‖x‖ ^ 2 + 1) =
          4 * ⟪x, c⟫_ℝ + (‖c‖ ^ 2 - r ^ 2 - 1) * (‖x‖ ^ 2 - 1) := by field_simp; ring
    rw [hpoly] at hmul; linarith

/-- For $r \ge 0$, `stereoInvAmbient D x` lies in `sphereHyperplane D c r` if and only if
$x \in \mathrm{Metric.sphere}\ c\ r$. -/
theorem stereoInvAmbient_mem_sphere_iff (D : ℕ) (c x : EuclideanSpace ℝ (Fin D)) {r : ℝ}
    (hr : 0 ≤ r) :
    stereoInvAmbient D x ∈ sphereHyperplane D c r ↔ x ∈ Metric.sphere c r := by
  rw [← dist_sq_eq_iff_stereoInvAmbient, Metric.mem_sphere, sq_eq_sq₀ dist_nonneg hr]

/-- The North Pole never belongs to `sphereHyperplane D c r`. -/
theorem northPole_notMem_sphereHyperplane (D : ℕ) (c : EuclideanSpace ℝ (Fin D)) (r : ℝ) :
    northPole D ∉ sphereHyperplane D c r := by
  rw [mem_sphereHyperplane_iff, inner_northPole_equatorialEmbed, northPole_apply_last]
  linarith

/-- For $r \ge 0$, the image of `Metric.sphere c r` under `stereoInv D` is the hyperplane section
of $\mathcal{S}^D \setminus \{\mathsf{N}\}$ cut out by `sphereHyperplane D c r`. -/
theorem stereoInv_sphere_eq (D : ℕ) (c : EuclideanSpace ℝ (Fin D)) {r : ℝ} (hr : 0 ≤ r) :
    stereoInv D '' Metric.sphere c r =
      {χ : PuncturedSphere D | (χ : EuclideanSpace ℝ (Fin (D + 1))) ∈ sphereHyperplane D c r} := by
  ext χ; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [coe_stereoInv, stereoInvAmbient_mem_sphere_iff D c x hr]
  · intro hχ; refine ⟨stereoProj D χ, ?_, stereoInv_stereoProj D χ⟩
    rwa [← stereoInvAmbient_mem_sphere_iff D c (stereoProj D χ) hr, ← coe_stereoInv,
      stereoInv_stereoProj]

/-- A hypersphere `Metric.sphere q ρ` in $\mathbb{R}^{D+1}$ passing through `northPole D` maps
under `stereoProj D` to an affine hyperplane $\sum_{i=1}^D q_i x_i = q_{D+1}$ in $\mathbb{R}^D$. -/
theorem stereoProj_sphere_through_northPole_iff (D : ℕ)
    (q : EuclideanSpace ℝ (Fin (D + 1))) (ρ : ℝ)
    (hN : northPole D ∈ Metric.sphere q ρ) (χ : PuncturedSphere D) :
    (χ : EuclideanSpace ℝ (Fin (D + 1))) ∈ Metric.sphere q ρ ↔
      ∑ i : Fin D, q (Fin.castSucc i) * stereoProj D χ i = q (Fin.last D) := by
  have hN_sq : ρ ^ 2 = 1 - 2 * q (Fin.last D) + ‖q‖ ^ 2 := by
    rw [← dist_northPole_sq, Metric.mem_sphere.mp hN]
  rw [Metric.mem_sphere, dist_eq_norm,
    ← sq_eq_sq₀ (norm_nonneg _) ((Metric.mem_sphere.mp hN) ▸ dist_nonneg), norm_sub_sq_real,
    mem_sphere_zero_iff_norm.mp χ.1.2, hN_sq, inner_puncturedSphere_eq,
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  have hpos : 0 < ‖stereoProj D χ‖ ^ 2 + 1 := by positivity
  constructor <;> intro h
  · have hmul := congrArg (· * (‖stereoProj D χ‖ ^ 2 + 1)) (by linarith :
      (2 * ∑ i : Fin D, q (Fin.castSucc i) * stereoProj D χ i +
        (‖stereoProj D χ‖ ^ 2 - 1) * q (Fin.last D)) / (‖stereoProj D χ‖ ^ 2 + 1) =
        q (Fin.last D))
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul; linarith
  · rw [h]
    have h1 : (2 * q (Fin.last D) + (‖stereoProj D χ‖ ^ 2 - 1) * q (Fin.last D)) /
        (‖stereoProj D χ‖ ^ 2 + 1) = q (Fin.last D) := by field_simp; ring
    linarith

/-- Center in $\mathbb{R}^D$ of the stereographic image of a hypersphere `Metric.sphere q ρ` in
$\mathbb{R}^{D+1}$ not passing through `northPole D`. -/
@[expose] def stereoProjSphereCenter (D : ℕ) (q : EuclideanSpace ℝ (Fin (D + 1))) (ρ : ℝ) :
    EuclideanSpace ℝ (Fin D) :=
  (2 / (dist (northPole D) q ^ 2 - ρ ^ 2)) •
    WithLp.toLp 2 (fun i : Fin D ↦ q (Fin.castSucc i))

/-- Radius in $\mathbb{R}^D$ of the stereographic image of a hypersphere `Metric.sphere q ρ` in
$\mathbb{R}^{D+1}$ not passing through `northPole D`. -/
@[expose] def stereoProjSphereRadius (D : ℕ) (q : EuclideanSpace ℝ (Fin (D + 1))) (ρ : ℝ) : ℝ :=
  let num : ℝ := 4 * ρ ^ 2 - (‖q‖ ^ 2 - ρ ^ 2 - 1) ^ 2
  if 0 ≤ num then Real.sqrt num / |dist (northPole D) q ^ 2 - ρ ^ 2| else -1

/-- A hypersphere `Metric.sphere q ρ` in $\mathbb{R}^{D+1}$ not passing through `northPole D`
maps under `stereoProj D` to a hypersphere in $\mathbb{R}^D$. -/
theorem stereoProj_sphere_not_through_northPole_iff (D : ℕ)
    (q : EuclideanSpace ℝ (Fin (D + 1))) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hN : northPole D ∉ Metric.sphere q ρ) (χ : PuncturedSphere D) :
    (χ : EuclideanSpace ℝ (Fin (D + 1))) ∈ Metric.sphere q ρ ↔
      stereoProj D χ ∈
        Metric.sphere (stereoProjSphereCenter D q ρ) (stereoProjSphereRadius D q ρ) := by
  set d : ℝ := dist (northPole D) q ^ 2 - ρ ^ 2
  have hd_ne : d ≠ 0 :=
    fun hd ↦ hN (by rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg hρ]; linarith)
  let q' : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 (fun i : Fin D ↦ q (Fin.castSucc i))
  set x : EuclideanSpace ℝ (Fin D) := stereoProj D χ
  set c : EuclideanSpace ℝ (Fin D) := stereoProjSphereCenter D q ρ
  set num : ℝ := 4 * ρ ^ 2 - (‖q‖ ^ 2 - ρ ^ 2 - 1) ^ 2
  have hd_eq : d = 1 - 2 * q (Fin.last D) + ‖q‖ ^ 2 - ρ ^ 2 := by rw [← dist_northPole_sq]
  have hd_ne' : 1 - 2 * q (Fin.last D) + ‖q‖ ^ 2 - ρ ^ 2 ≠ 0 := hd_eq ▸ hd_ne
  have hinner_χq : ⟪(χ : EuclideanSpace ℝ (Fin (D + 1))), q⟫_ℝ =
      (2 * ⟪x, q'⟫_ℝ + (‖x‖ ^ 2 - 1) * q (Fin.last D)) / (‖x‖ ^ 2 + 1) := by
    rw [inner_puncturedSphere_eq, inner_euclideanSpace_eq_sum]
  have hx_pos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have hxc_sq : ‖x - c‖ ^ 2 = ‖x‖ ^ 2 - (4 / d) * ⟪x, q'⟫_ℝ + (4 / d ^ 2) * ‖q'‖ ^ 2 := by
    change ‖x - (2 / d) • q'‖ ^ 2 = _
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      div_pow]; ring
  have hmain_id :
      (‖(χ : EuclideanSpace ℝ (Fin (D + 1))) - q‖ ^ 2 - ρ ^ 2) * (‖x‖ ^ 2 + 1) =
        d * (‖x - c‖ ^ 2 - num / d ^ 2) := by
    rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp χ.1.2, hinner_χq, hxc_sq,
      show ‖q'‖ ^ 2 = ‖q‖ ^ 2 - q (Fin.last D) ^ 2 by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
        linarith]
    dsimp only [num]; rw [hd_eq]; field_simp; ring
  have h_iff_sq : (χ : EuclideanSpace ℝ (Fin (D + 1))) ∈ Metric.sphere q ρ ↔
      ‖x - c‖ ^ 2 = num / d ^ 2 := by
    rw [Metric.mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hρ, ← sub_eq_zero,
      ← mul_eq_zero_iff_right hx_pos.ne', hmain_id, mul_eq_zero, or_iff_right_of_imp]
    · exact sub_eq_zero
    · exact fun hd0 ↦ False.elim (hd_ne hd0)
  rw [h_iff_sq]
  change ‖x - c‖ ^ 2 = num / d ^ 2 ↔ x ∈ Metric.sphere c (stereoProjSphereRadius D q ρ)
  rw [stereoProjSphereRadius]
  split_ifs with hnum
  · rw [Metric.mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), div_pow,
      Real.sq_sqrt hnum, sq_abs]
  · have hneg : num / d ^ 2 < 0 := div_neg_of_neg_of_pos (not_le.mp hnum) (sq_pos_of_ne_zero hd_ne)
    exact ⟨fun h ↦ by linarith [sq_nonneg ‖x - c‖],
      fun h ↦ by rw [Metric.mem_sphere] at h; linarith [dist_nonneg (x := x) (y := c)]⟩

/-! ### Forward and Inverse Circle Correspondences -/

/-- Circles on $\mathcal{S}^D$ passing through `northPole D` (given by intersecting $\mathcal{S}^D$
with a 2-dimensional affine plane through $\mathsf{N}$ not contained in $\{y_{D+1} = 1\}$) map
under `stereoProj D` to straight lines (1-dimensional affine subspaces) in $\mathbb{R}^D$. -/
theorem stereoProj_circle_through_northPole (D : ℕ)
    (P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (D + 1))))
    (hdim : Module.finrank ℝ P.direction = 2)
    (hN : northPole D ∈ P)
    (hnot : ¬ ((P : Set (EuclideanSpace ℝ (Fin (D + 1)))) ⊆ {y | y (Fin.last D) = 1})) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin D)),
      Module.finrank ℝ L.direction = 1 ∧
        stereoProj D '' {χ : PuncturedSphere D | (χ : EuclideanSpace ℝ (Fin (D + 1))) ∈ P} =
          (L : Set (EuclideanSpace ℝ (Fin D))) := by
  obtain ⟨p₁, hp₁P, hp₁_not⟩ := Set.not_subset.mp hnot
  obtain ⟨_, hfin⟩ := comap_equatorialEmbed_nonempty_and_finrank D P hN hp₁P hp₁_not
  let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin D)) := P.comap (equatorialEmbed D).toAffineMap
  have hL_dim : Module.finrank ℝ L.direction = 1 := by
    change Module.finrank ℝ (P.comap (equatorialEmbed D).toAffineMap).direction = 1; omega
  refine ⟨L, hL_dim, ?_⟩
  ext x; rw [Set.mem_image]
  exact ⟨by rintro ⟨χ, hχP, rfl⟩; exact (mem_comap_equatorialEmbed_stereoProj D P hN χ).mpr hχP,
    fun hxL ↦ ⟨stereoInv D x, (mem_comap_equatorialEmbed_stereoProj D P hN (stereoInv D x)).mp
      (by simpa [L] using hxL), stereoProj_stereoInv D x⟩⟩

/-- Circles on $\mathcal{S}^D$ not passing through `northPole D` (given by intersecting
$\mathcal{S}^D$ with a 2-dimensional affine plane avoiding $\mathsf{N}$) map under `stereoProj D`
to circles (intersections of 2-dimensional affine planes $Q$ with spheres centered in $Q$) in
$\mathbb{R}^D$. -/
theorem stereoProj_circle_not_through_northPole (D : ℕ)
    (P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (D + 1))))
    (hdim : Module.finrank ℝ P.direction = 2)
    (hN : northPole D ∉ P)
    (hne : ((P : Set (EuclideanSpace ℝ (Fin (D + 1)))) ∩ Metric.sphere 0 1).Nonempty) :
    ∃ (Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin D)))
      (c : EuclideanSpace ℝ (Fin D)) (R : ℝ),
      0 ≤ R ∧ c ∈ Q ∧ Module.finrank ℝ Q.direction = 2 ∧
        stereoProj D '' {χ : PuncturedSphere D | (χ : EuclideanSpace ℝ (Fin (D + 1))) ∈ P} =
          (Q : Set (EuclideanSpace ℝ (Fin D))) ∩ Metric.sphere c R := by
  obtain ⟨χ₀, hχ₀P, hχ₀_sph⟩ := hne
  have hχ₀_ne : χ₀ ≠ northPole D := fun h ↦ hN (h ▸ hχ₀P)
  have h1_last : 0 < 1 - χ₀ (Fin.last D) := one_sub_last_pos D hχ₀_sph hχ₀_ne
  let W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (D + 1))) :=
    affineSpan ℝ (insert (northPole D) (P : Set (EuclideanSpace ℝ (Fin (D + 1)))))
  have hNW : northPole D ∈ W := subset_affineSpan _ _ (mem_insert _ _)
  have hPW : P ≤ W := fun y hy ↦ subset_affineSpan _ _ (mem_insert_of_mem _ hy)
  have hN_not_dir : northPole D -ᵥ χ₀ ∉ P.direction := fun hmem ↦ hN (by
    simpa [vsub_eq_sub, sub_add_cancel] using AffineSubspace.vadd_mem_of_mem_direction hmem hχ₀P)
  let Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin D)) := W.comap (equatorialEmbed D).toAffineMap
  obtain ⟨hQ_ne, hfin⟩ :=
    comap_equatorialEmbed_nonempty_and_finrank D W hNW (hPW hχ₀P) (by linarith)
  have hQ_dim : Module.finrank ℝ Q.direction = 2 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ (northPole D -ᵥ χ₀)) P.direction
    rw [(Submodule.disjoint_span_singleton_of_notMem hN_not_dir).symm.eq_bot, finrank_bot,
      add_zero, finrank_span_singleton (vsub_ne_zero.mpr hχ₀_ne.symm), hdim] at hsup
    rw [AffineSubspace.direction_affineSpan_insert hχ₀P, hsup] at hfin
    change Module.finrank ℝ (W.comap (equatorialEmbed D).toAffineMap).direction = 2; omega
  let w₀ : EuclideanSpace ℝ (Fin (D + 1)) := northPole D - χ₀
  let a : EuclideanSpace ℝ (Fin (D + 1)) := w₀ - P.direction.starProjection w₀
  have ha_orth : ∀ v ∈ P.direction, ⟪v, a⟫_ℝ = 0 := fun v hv ↦ by
    rw [real_inner_comm]; exact P.direction.starProjection_inner_eq_zero w₀ v hv
  have ha_ne : a ≠ 0 := fun ha0 ↦ hN_not_dir (by
    change w₀ ∈ P.direction; rw [sub_eq_zero.mp ha0]
    exact P.direction.starProjection_apply_mem w₀)
  have hwa : ⟪w₀, a⟫_ℝ = ‖a‖ ^ 2 := by
    conv_lhs => rw [show w₀ = P.direction.starProjection w₀ + a by simp [a]]
    rw [inner_add_left, ha_orth _ (P.direction.starProjection_apply_mem w₀),
      zero_add, real_inner_self_eq_norm_sq]
  let b : ℝ := ⟪χ₀, a⟫_ℝ
  have hWP_iff : ∀ y ∈ W, y ∈ P ↔ ⟪y, a⟫_ℝ = b := by
    rintro y hyW
    rcases (AffineSubspace.mem_affineSpan_insert_iff hχ₀P (northPole D) y).mp hyW with
      ⟨t, p, hpP, rfl⟩
    have hp_inner : ⟪p, a⟫_ℝ = b := sub_eq_zero.mp (by
      rw [← inner_sub_left]; exact ha_orth _ (AffineSubspace.vsub_mem_direction hpP hχ₀P))
    have hy_inner : ⟪t • (northPole D -ᵥ χ₀) +ᵥ p, a⟫_ℝ = b + t * ‖a‖ ^ 2 := by
      simp only [vsub_eq_sub, vadd_eq_add, inner_add_left, real_inner_smul_left, hp_inner]
      rw [show ⟪northPole D - χ₀, a⟫_ℝ = ‖a‖ ^ 2 from hwa]; ring
    have ha_sq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha_ne)
    rw [hy_inner]
    constructor
    · intro hp_mem
      have ht0 : t = 0 := by
        by_contra ht
        have h1 : t⁻¹ • (t • (northPole D -ᵥ χ₀)) = northPole D -ᵥ χ₀ := by
          rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        exact hN_not_dir (h1 ▸ P.direction.smul_mem t⁻¹
          ((AffineSubspace.vadd_mem_iff_mem_direction _ hpP).mp hp_mem))
      simp [ht0]
    · intro hEq; have ht0 : t = 0 := by nlinarith
      rw [ht0, zero_smul, zero_vadd]; exact hpP
  let ρ : ℝ := dist χ₀ a
  have hρ_sq : ρ ^ 2 = 1 - 2 * b + ‖a‖ ^ 2 := by
    dsimp only [ρ, b]
    rw [dist_eq_norm, norm_sub_sq_real, mem_sphere_zero_iff_norm.mp hχ₀_sph]; ring
  have hsphere_iff : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1,
      y ∈ Metric.sphere a ρ ↔ ⟪y, a⟫_ℝ = b := fun y hy_sph ↦ by
    rw [Metric.mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) dist_nonneg,
      norm_sub_sq_real, mem_sphere_zero_iff_norm.mp hy_sph, hρ_sq]
    constructor <;> intro h <;> linarith
  have hN_sph : northPole D ∉ Metric.sphere a ρ := by
    rw [hsphere_iff (northPole D) (northPole_mem_sphere D), ← hWP_iff (northPole D) hNW]; exact hN
  let c₀ : EuclideanSpace ℝ (Fin D) := stereoProjSphereCenter D a ρ
  let R₀ : ℝ := stereoProjSphereRadius D a ρ
  have himage₀ :
      stereoProj D '' {χ : PuncturedSphere D | (χ : EuclideanSpace ℝ (Fin (D + 1))) ∈ P} =
        (Q : Set (EuclideanSpace ℝ (Fin D))) ∩ Metric.sphere c₀ R₀ := by
    ext x; constructor
    · rintro ⟨χ, hχP, rfl⟩
      exact ⟨(mem_comap_equatorialEmbed_stereoProj D W hNW χ).mpr (hPW hχP),
        (stereoProj_sphere_not_through_northPole_iff D a ρ dist_nonneg hN_sph χ).mp
          ((hsphere_iff _ χ.1.2).mpr ((hWP_iff _ (hPW hχP)).mp hχP))⟩
    · rintro ⟨hxQ, hxcR⟩
      refine ⟨stereoInv D x, ?_, stereoProj_stereoInv D x⟩
      have hxW := (mem_comap_equatorialEmbed_stereoProj D W hNW (stereoInv D x)).mp
        (by simpa [Q] using hxQ)
      exact (hWP_iff _ hxW).mpr ((hsphere_iff _ (stereoInv D x).1.2).mp
        ((stereoProj_sphere_not_through_northPole_iff D a ρ dist_nonneg hN_sph (stereoInv D x)).mpr
          (by simpa using hxcR)))
  let χ₀' : PuncturedSphere D := ⟨⟨χ₀, hχ₀_sph⟩, hχ₀_ne⟩
  have hx₀_mem : stereoProj D χ₀' ∈
      (Q : Set (EuclideanSpace ℝ (Fin D))) ∩ Metric.sphere c₀ R₀ := himage₀ ▸ ⟨χ₀', hχ₀P, rfl⟩
  obtain ⟨q₀, hq₀Q⟩ := hQ_ne
  let c : EuclideanSpace ℝ (Fin D) := Q.direction.starProjection (c₀ -ᵥ q₀) +ᵥ q₀
  have hcQ : c ∈ Q := AffineSubspace.vadd_mem_of_mem_direction
    (Q.direction.starProjection_apply_mem (c₀ -ᵥ q₀)) hq₀Q
  have hpyth : ∀ x ∈ Q, dist x c₀ ^ 2 = dist x c ^ 2 + dist c₀ c ^ 2 := fun x hxQ ↦ by
    have hinner : ⟪c₀ - c, x - c⟫_ℝ = 0 := by
      rw [show c₀ - c = (c₀ -ᵥ q₀) - Q.direction.starProjection (c₀ -ᵥ q₀) by
        simp only [c, vsub_eq_sub, vadd_eq_add]; abel]
      exact Q.direction.starProjection_inner_eq_zero (c₀ -ᵥ q₀) (x - c)
        (AffineSubspace.vsub_mem_direction hxQ hcQ)
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show x - c₀ = (x - c) - (c₀ - c) by abel, norm_sub_sq_real, real_inner_comm, hinner]
    ring
  have hsub_nonneg : 0 ≤ R₀ ^ 2 - dist c₀ c ^ 2 := by
    have h0 := hpyth _ hx₀_mem.1; rw [Metric.mem_sphere.mp hx₀_mem.2] at h0
    nlinarith [sq_nonneg (dist (stereoProj D χ₀') c)]
  let R : ℝ := Real.sqrt (R₀ ^ 2 - dist c₀ c ^ 2)
  refine ⟨Q, c, R, Real.sqrt_nonneg _, hcQ, hQ_dim, ?_⟩
  rw [himage₀]; ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe]
  refine and_congr_right fun hxQ ↦ ?_
  have hx := hpyth x hxQ
  rw [Metric.mem_sphere, Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg (hx₀_mem.2 ▸ dist_nonneg),
    ← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hsub_nonneg]
  constructor <;> intro h <;> nlinarith

/-- When a 2-dimensional affine plane $P \subseteq \mathbb{R}^{D+1}$ avoiding `northPole D`
meets the open unit ball ($\exists p \in P,\ \|p\| < 1$), its intersection with $\mathcal{S}^D$
maps under `stereoProj D` to a circle of strictly positive radius $R > 0$ centered in a
2-dimensional affine plane $Q \subseteq \mathbb{R}^D$. -/
theorem stereoProj_circle_not_through_northPole_of_ball (D : ℕ)
    (P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (D + 1))))
    (hdim : Module.finrank ℝ P.direction = 2)
    (hN : northPole D ∉ P)
    (hball : ∃ p ∈ P, ‖p‖ < 1) :
    ∃ (Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin D)))
      (c : EuclideanSpace ℝ (Fin D)) (R : ℝ),
      0 < R ∧ c ∈ Q ∧ Module.finrank ℝ Q.direction = 2 ∧
        stereoProj D '' {χ : PuncturedSphere D | (χ : EuclideanSpace ℝ (Fin (D + 1))) ∈ P} =
          (Q : Set (EuclideanSpace ℝ (Fin D))) ∩ Metric.sphere c R := by
  obtain ⟨p₀, hp₀P, hp₀_lt⟩ := hball
  obtain ⟨v, hvP, hv_norm⟩ := exists_unit_mem_of_finrank_eq_two hdim
  let b : ℝ := ⟪p₀, v⟫_ℝ
  have hdisc_pos : 0 < 1 - ‖p₀‖ ^ 2 + b ^ 2 := by nlinarith [norm_nonneg p₀, sq_nonneg b]
  let s : ℝ := Real.sqrt (1 - ‖p₀‖ ^ 2 + b ^ 2)
  have hyP : ∀ t : ℝ, t • v +ᵥ p₀ ∈ P :=
    fun t ↦ AffineSubspace.vadd_mem_of_mem_direction (P.direction.smul_mem t hvP) hp₀P
  have hy_sph : ∀ t : ℝ, t ^ 2 = 1 - ‖p₀‖ ^ 2 + b ^ 2 →
      (-b + t) • v +ᵥ p₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 := fun t ht ↦ by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    calc ‖(-b + t) • v +ᵥ p₀‖ ^ 2
        = (-b + t) ^ 2 * ‖v‖ ^ 2 + 2 * ((-b + t) * ⟪v, p₀⟫_ℝ) + ‖p₀‖ ^ 2 := by
          change ‖(-b + t) • v + p₀‖ ^ 2 = _
          rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left]
      _ = t ^ 2 + ‖p₀‖ ^ 2 - b ^ 2 := by rw [hv_norm, real_inner_comm]; dsimp [b]; ring
      _ = 1 := by rw [ht]; ring
  have hy₁_sph := hy_sph s (Real.sq_sqrt hdisc_pos.le)
  have hy₂_sph := hy_sph (-s) (by rw [neg_sq, Real.sq_sqrt hdisc_pos.le])
  have hy₁₂ : (-b + s) • v +ᵥ p₀ ≠ (-b + -s) • v +ᵥ p₀ := fun h ↦ by
    simp only [vadd_eq_add] at h
    have h0 := smul_unit_eq_zero hv_norm (by
      rw [show (2 * s) • v = (-b + s) • v - (-b + -s) • v by module, add_right_cancel h, sub_self])
    linarith [Real.sqrt_pos.mpr hdisc_pos]
  obtain ⟨Q, c, R, hR_nonneg, hcQ, hQ_dim, himg⟩ :=
    stereoProj_circle_not_through_northPole D P hdim hN ⟨_, hyP (-b + s), hy₁_sph⟩
  let χ₁ : PuncturedSphere D := ⟨⟨_, hy₁_sph⟩, fun h ↦ hN (h ▸ hyP (-b + s))⟩
  let χ₂ : PuncturedSphere D := ⟨⟨_, hy₂_sph⟩, fun h ↦ hN (h ▸ hyP (-b + -s))⟩
  have hmem_of : ∀ χ : PuncturedSphere D, (χ : EuclideanSpace ℝ (Fin (D + 1))) ∈ P →
      stereoProj D χ ∈ (Q : Set _) ∩ Metric.sphere c R :=
    fun χ hχ ↦ by rw [← himg]; exact ⟨χ, hχ, rfl⟩
  have hR_ne : R ≠ 0 := fun hR0 ↦ by
    have h1 : stereoProj D χ₁ = c :=
      dist_eq_zero.mp ((Metric.mem_sphere.mp (hmem_of χ₁ (hyP (-b + s))).2).trans hR0)
    have h2 : stereoProj D χ₂ = c :=
      dist_eq_zero.mp ((Metric.mem_sphere.mp (hmem_of χ₂ (hyP (-b + -s))).2).trans hR0)
    exact hy₁₂ (congrArg (fun χ : PuncturedSphere D ↦ (χ : EuclideanSpace ℝ (Fin (D + 1))))
      ((bijective_stereoProj D).injective (h1.trans h2.symm)))
  exact ⟨Q, c, R, lt_of_le_of_ne hR_nonneg hR_ne.symm, hcQ, hQ_dim, himg⟩

/-- Any 1-dimensional affine line $L \subseteq \mathbb{R}^D$ maps under `stereoInv D` to the
intersection of $\mathcal{S}^D \setminus \{\mathsf{N}\}$ with a 2-dimensional affine plane
$P \subseteq \mathbb{R}^{D+1}$ passing through `northPole D` and not contained in
$\{y_{D+1} = 1\}$. -/
theorem stereoInv_line_eq_circle_through_northPole (D : ℕ)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin D)))
    (hdim : Module.finrank ℝ L.direction = 1) :
    ∃ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (D + 1))),
      Module.finrank ℝ P.direction = 2 ∧
        northPole D ∈ P ∧
        ¬ ((P : Set (EuclideanSpace ℝ (Fin (D + 1)))) ⊆ {y | y (Fin.last D) = 1}) ∧
        stereoInv D '' (L : Set (EuclideanSpace ℝ (Fin D))) =
          {χ : PuncturedSphere D | (χ : EuclideanSpace ℝ (Fin (D + 1))) ∈ P} := by
  have hL_bot : L ≠ ⊥ := fun h ↦ by rw [h, AffineSubspace.direction_bot, finrank_bot] at hdim; omega
  obtain ⟨x₀, hx₀⟩ := (AffineSubspace.nonempty_iff_ne_bot L).mpr hL_bot
  let P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (D + 1))) :=
    affineSpan ℝ (insert (northPole D) (equatorialEmbed D '' (L : Set (EuclideanSpace ℝ (Fin D)))))
  have hnot : ¬ ((P : Set (EuclideanSpace ℝ (Fin (D + 1)))) ⊆ {y | y (Fin.last D) = 1}) := by
    intro hsub
    have hlast : equatorialEmbed D x₀ (Fin.last D) = 1 :=
      hsub (subset_affineSpan _ _ (mem_insert_of_mem _ (mem_image_of_mem _ hx₀)))
    simp at hlast
  refine ⟨P, by rw [finrank_affineSpan_insert_northPole D L hx₀, hdim],
    subset_affineSpan _ _ (mem_insert _ _), hnot, ?_⟩
  ext χ; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨x, hxL, rfl⟩; exact (mem_affineSpan_insert_northPole_iff D L _).mpr (by simpa),
    fun hχP ↦ ⟨stereoProj D χ, (mem_affineSpan_insert_northPole_iff D L χ).mp hχP,
      stereoInv_stereoProj D χ⟩⟩

/-- Any 2-dimensional circle $(Q \cap \mathrm{Metric.sphere}\ c\ R) \subseteq \mathbb{R}^D$ (with
$\dim Q = 2$, $c \in Q$, and $R > 0$) maps under `stereoInv D` to the intersection of
$\mathcal{S}^D \setminus \{\mathsf{N}\}$ with a 2-dimensional affine plane
$P \subseteq \mathbb{R}^{D+1}$ avoiding `northPole D` and meeting the open unit ball. -/
theorem stereoInv_circle_eq_circle_not_through_northPole (D : ℕ)
    (Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin D)))
    (hdim : Module.finrank ℝ Q.direction = 2)
    (c : EuclideanSpace ℝ (Fin D)) (hc : c ∈ Q) (R : ℝ) (hR : 0 < R) :
    ∃ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (D + 1))),
      Module.finrank ℝ P.direction = 2 ∧
        northPole D ∉ P ∧
        (∃ p ∈ P, ‖p‖ < 1) ∧
        stereoInv D '' ((Q : Set (EuclideanSpace ℝ (Fin D))) ∩ Metric.sphere c R) =
          {χ : PuncturedSphere D | (χ : EuclideanSpace ℝ (Fin (D + 1))) ∈ P} := by
  let W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (D + 1))) :=
    affineSpan ℝ (insert (northPole D) (equatorialEmbed D '' (Q : Set (EuclideanSpace ℝ (Fin D)))))
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (D + 1))) := sphereHyperplane D c R
  let P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (D + 1))) := W ⊓ H
  have hH_iff : ∀ χ : PuncturedSphere D,
      (χ : EuclideanSpace ℝ (Fin (D + 1))) ∈ H ↔ stereoProj D χ ∈ Metric.sphere c R := fun χ ↦ by
    rw [show (χ : EuclideanSpace ℝ (Fin (D + 1))) = stereoInvAmbient D (stereoProj D χ) from by
      rw [← coe_stereoInv, stereoInv_stereoProj]]
    exact stereoInvAmbient_mem_sphere_iff D c (stereoProj D χ) hR.le
  have hyP : ∀ x ∈ Q, x ∈ Metric.sphere c R →
      (stereoInv D x : EuclideanSpace ℝ (Fin (D + 1))) ∈ P := fun x hxQ hxs ↦
    ⟨(mem_affineSpan_insert_northPole_iff D Q (stereoInv D x)).mpr (by simpa using hxQ),
      (hH_iff (stereoInv D x)).mpr (by simpa using hxs)⟩
  have himg :
      stereoInv D '' ((Q : Set (EuclideanSpace ℝ (Fin D))) ∩ Metric.sphere c R) =
        {χ : PuncturedSphere D | (χ : EuclideanSpace ℝ (Fin (D + 1))) ∈ P} := by
    ext χ; simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨x, ⟨hxQ, hxs⟩, rfl⟩; exact hyP x hxQ hxs,
      fun ⟨hχW, hχH⟩ ↦ ⟨stereoProj D χ,
        ⟨(mem_affineSpan_insert_northPole_iff D Q χ).mp hχW, (hH_iff χ).mp hχH⟩,
        stereoInv_stereoProj D χ⟩⟩
  obtain ⟨e, heQ, he_norm⟩ := exists_unit_mem_of_finrank_eq_two hdim
  have hxQ : ∀ r : ℝ, r • e +ᵥ c ∈ Q :=
    fun r ↦ AffineSubspace.vadd_mem_of_mem_direction (Q.direction.smul_mem r heQ) hc
  have hx_sph : ∀ r : ℝ, |r| = R → r • e +ᵥ c ∈ Metric.sphere c R := fun r hr ↦ by
    rw [Metric.mem_sphere, dist_eq_norm]; change ‖(r • e +ᵥ c) - c‖ = R
    rw [vadd_eq_add, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, hr, he_norm, mul_one]
  have hx₁₂ : R • e +ᵥ c ≠ (-R) • e +ᵥ c := fun h ↦ by
    have h0 := smul_unit_eq_zero he_norm (by
      rw [show (2 * R) • e = R • e - (-R) • e by module, add_right_cancel h, sub_self])
    linarith
  let χ₁ : PuncturedSphere D := stereoInv D (R • e +ᵥ c)
  let χ₂ : PuncturedSphere D := stereoInv D ((-R) • e +ᵥ c)
  let y₁ : EuclideanSpace ℝ (Fin (D + 1)) := (χ₁ : EuclideanSpace ℝ (Fin (D + 1)))
  have hy₁P : y₁ ∈ P := hyP _ (hxQ R) (hx_sph R (abs_of_pos hR))
  have hy₂P : (χ₂ : EuclideanSpace ℝ (Fin (D + 1))) ∈ P :=
    hyP _ (hxQ (-R)) (hx_sph (-R) (by rw [abs_neg, abs_of_pos hR]))
  let n : EuclideanSpace ℝ (Fin (D + 1)) :=
    (2 : ℝ) • equatorialEmbed D c + (‖c‖ ^ 2 - R ^ 2 - 1) • northPole D
  let ψ : W.direction →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ⟪(u : EuclideanSpace ℝ (Fin (D + 1))), n⟫_ℝ
      map_add' := fun _ _ ↦ by simp [inner_add_left]
      map_smul' := fun _ _ ↦ by simp [real_inner_smul_left] }
  have hψ_surj : LinearMap.range ψ = ⊤ := by
    rw [Submodule.eq_top_iff']; intro t
    have hwW := AffineSubspace.vsub_mem_direction (subset_affineSpan _ _ (mem_insert _ _)) hy₁P.1
    have hw_val : ψ ⟨northPole D -ᵥ y₁, hwW⟩ = -2 := by
      change ⟪northPole D -ᵥ y₁, n⟫_ℝ = -2
      rw [vsub_eq_sub, inner_sub_left, inner_sphereHyperplane_normal, inner_sphereHyperplane_normal,
        inner_northPole_equatorialEmbed, northPole_apply_last]
      linarith [(mem_sphereHyperplane_iff D c R y₁).mp hy₁P.2]
    exact ⟨(-t / 2) • ⟨northPole D -ᵥ y₁, hwW⟩, by rw [map_smul, smul_eq_mul, hw_val]; ring⟩
  have hP_dim : Module.finrank ℝ P.direction = 2 := by
    have hmem_iff : ∀ v : EuclideanSpace ℝ (Fin (D + 1)),
        v ∈ P.direction ↔ v ∈ W.direction ∧ ⟪v, n⟫_ℝ = 0 := fun v ↦ by
      rw [AffineSubspace.direction_inf_of_mem_inf hy₁P, Submodule.mem_inf,
        show H.direction = (ℝ ∙ n)ᗮ from by
          rw [show H = AffineSubspace.mk' (((‖c‖ ^ 2 - R ^ 2 + 1) / ‖n‖ ^ 2) • n) (ℝ ∙ n)ᗮ from rfl,
            AffineSubspace.direction_mk'],
        Submodule.mem_orthogonal_singleton_iff_inner_left]
    let eKer : P.direction ≃ₗ[ℝ] LinearMap.ker ψ :=
      { toFun := fun u ↦ ⟨⟨u.1, (hmem_iff u.1).mp u.2 |>.1⟩, (hmem_iff u.1).mp u.2 |>.2⟩
        invFun := fun u ↦ ⟨u.1.1, (hmem_iff u.1.1).mpr ⟨u.1.2, u.2⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hrk := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hψ_surj, finrank_top, Module.finrank_self,
      finrank_affineSpan_insert_northPole D Q hc, hdim] at hrk
    exact eKer.finrank_eq.trans (by omega)
  exact ⟨P, hP_dim, fun h ↦ northPole_notMem_sphereHyperplane D c R h.2,
    exists_mem_ball_of_two_mem_sphere hy₁P hy₂P χ₁.1.2 χ₂.1.2
      (fun h ↦ hx₁₂ ((bijective_stereoInv D).injective (puncturedSphere_ext h))), himg⟩

end Papers.arxiv_2512_11916
