module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Plumridge, Cory Hauck, Steffen
   Schotthofer, "Data-Driven Filtering of the Spherical Harmonics Method", arXiv:2510.05452,
   https://arxiv.org/abs/2510.05452. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05452.HarmonicRotation

import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Rotational Invariance of the RTE, $P_N$, and Data-Driven $FP_N$ Equations

This module formalizes the rotational invariance theorems of Section 3.3 and the rotationally
invariant neural-network filter architectures of Sections 3.3 and 4 of Benjamin Plumridge, Cory
Hauck, and Steffen Schotthofer, *Data-Driven Filtering of the Spherical Harmonics Method*
(`arXiv:2510.05452v1`), proved under standard Lean axioms:

* Full $\mathrm{O}(3)$ rotational invariance of the Radiation Transport Equation (`SatisfiesRTE`,
  `SatisfiesRTEIBVP`), orthogonal covariance of the flux matrices $\mathbf{A}^{(k)}$, advection
  operator $\mathbf{A} \cdot \nabla_{\bm{x}}$, scattering matrix $\mathbf{G}$, and transport
  operator $\mathcal{T}$, and rotational invariance of the $P_N$ system (`SatisfiesPN`,
  `SatisfiesPNIVP`) and constant-strength $FP_N$ equations (`SatisfiesFPN`).
* Feature-matrix covariance $\mathbf{Z}_O \bm{\xi}(\mathbf{v})(O\bm{x}) =
  \bm{\xi}(\mathcal{W}_O \mathbf{v})(\bm{x})$ (`\label{eq:Sigf-Z}`), smooth filter rotational
  invariance `SatisfiesFilterRotInvariance` (`\label{eq:filter-invariance-assumption}`) and its
  equivalence with differentiability (`satisfiesFilterRotInvariance_iff_differentiable`), and full
  rotational invariance of the data-driven $FP_N$ system (`\label{theo_rot_invariant_part_reg}`).
* Orthogonal invariance of the degree-norm preprocessor `filterPreprocessor` ($\mathbf{P}$,
  `\label{eq:rot_preprocessor}`) and automatic rotational invariance of `preprocessedAnsatz`,
  explicit column evaluation and isotropic-scattering sparsity of $\mathbf{P}\bm{\xi}(\mathbf{v})$
  (`filterPreprocessorMatrix_featureMatrix_isotropic_col_two_eq_zero`,
  `filterPreprocessorMatrix_featureMatrix_isotropic_col_two_zero`), concrete constant-bias and
  single-hidden-layer ReLU architectures, and intended-domain non-vacuity witnesses.

## Main declarations

* `Papers.«arxiv-2510.05452».satisfiesRTE_forall_rot_iff`,
  `Papers.«arxiv-2510.05452».satisfiesRTEIBVP_forall_rot_iff`,
  `Papers.«arxiv-2510.05452».momentRotOp_advectionOp`,
  `Papers.«arxiv-2510.05452».satisfiesPN_forall_rot_iff`,
  `Papers.«arxiv-2510.05452».satisfiesFPN_const_forall_rot_iff`
* `Papers.«arxiv-2510.05452».harmonicRotMatrix_mul_featureMatrix`,
  `Papers.«arxiv-2510.05452».SatisfiesFilterRotInvariance`,
  `Papers.«arxiv-2510.05452».satisfiesFilterRotInvariance_iff_differentiable`,
  `Papers.«arxiv-2510.05452».satisfiesDataDrivenFPN_forall_rot_iff`,
  `Papers.«arxiv-2510.05452».satisfiesDataDrivenFPNIVP_forall_rot_iff`
* `Papers.«arxiv-2510.05452».filterPreprocessor_harmonicRotMatrix_mulVec`,
  `Papers.«arxiv-2510.05452».filterPreprocessorMatrix_featureMatrix_isotropic_col_two_eq_zero`,
  `Papers.«arxiv-2510.05452».filterPreprocessorMatrix_featureMatrix_isotropic_col_two_zero`
* `Papers.«arxiv-2510.05452».preprocessedAnsatz`,
  `Papers.«arxiv-2510.05452».preprocessedAnsatz_satisfiesFilterRotInvariance`,
  `Papers.«arxiv-2510.05452».satisfiesDataDrivenFPN_preprocessedAnsatz_forall_rot_iff`
* `Papers.«arxiv-2510.05452».constBiasFilter`, `Papers.«arxiv-2510.05452».SingleHiddenReLUParams`,
  `Papers.«arxiv-2510.05452».singleHiddenReLUNet`,
  `Papers.«arxiv-2510.05452».exists_nondegenerate_satisfiesRTE`,
  `Papers.«arxiv-2510.05452».exists_nondegenerate_satisfiesDataDrivenFPN_degOne`

## Source correspondence

* `NN_FPN.tex` (`arXiv:2510.05452v1`), Section 3.3
  (`\label{eq:W-Adotgrad-commute}`, `\label{eq:W-G-commute}`,
  `\label{theo_rot_invariant_part_reg}`, `\label{eq:filter-invariance-assumption}`,
  `\label{eq:Sigf-Z}`, `\label{eq:rot_preprocessor}`) and Section 4 (Eq. (38), constant-bias
  baseline, and Section 4.1.2 single-hidden-layer ReLU architecture).

-/

public section

noncomputable section

namespace Papers.arxiv_2510_05452

open MeasureTheory Metric Set Real
open scoped Matrix RealInnerProductSpace Topology

/-! ### Section 3.3: Rotational invariance of the RTE, $P_N$, and constant-filter $FP_N$ -/

private lemma integral_sum_univ_sphere {ι : Type*} [Fintype ι] {f : ι → Sphere2 → ℝ}
    (hf : ∀ i : ι, Integrable (f i) sphereSurfaceMeasure) :
    (∫ ω : Sphere2, ∑ i : ι, f i ω ∂sphereSurfaceMeasure) =
      ∑ i : ι, ∫ ω : Sphere2, f i ω ∂sphereSurfaceMeasure := by
  classical
  suffices ∀ s : Finset ι, Integrable (fun ω ↦ ∑ i ∈ s, f i ω) sphereSurfaceMeasure ∧
      (∫ ω, ∑ i ∈ s, f i ω ∂sphereSurfaceMeasure) = ∑ i ∈ s, ∫ ω, f i ω ∂sphereSurfaceMeasure from
    (this Finset.univ).2
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfn : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; exact Finset.sum_insert ha
      exact ⟨hfn ▸ (hf a).add ih.1,
        by rw [hfn, integral_add (hf a) ih.1, ih.2, Finset.sum_insert ha]⟩

@[simp]
private lemma rotSpatial_inv_comp {α : Type*} (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (f : Space3 → α) : rotSpatial O⁻¹ (rotSpatial O f) = f := by ext x; simp [rotSpatial_apply]

@[simp]
private lemma rotPhaseSpace_inv_comp {α : Type*} (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (f : Space3 → Sphere2 → α) : rotPhaseSpace O⁻¹ (rotPhaseSpace O f) = f := by
  ext x ω; simp [rotPhaseSpace_apply]

@[simp]
private lemma rotPhaseSpaceTime_inv_comp {α : Type*} (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (ψ : Space3 → Sphere2 → ℝ → α) : rotPhaseSpaceTime O⁻¹ (rotPhaseSpaceTime O ψ) = ψ := by
  ext x ω t; simp [rotPhaseSpaceTime_apply]

@[simp]
private lemma preimage_orthAct_inv_preimage (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (X : Set Space3) : orthAct O⁻¹ ⁻¹' (orthAct O ⁻¹' X) = X := by ext x; simp

/-- Commutation of $\mathcal{R}_O$ with $\mathcal{Q}$ (`NN_FPN.tex` Eqs. (27)). -/
theorem rotPhaseSpace_scatteringOp (O : Matrix.orthogonalGroup (Fin 3) ℝ) (g : ℝ → ℝ)
    (f : Space3 → Sphere2 → ℝ) (x : Space3) (ω : Sphere2) :
    scatteringOp g (rotPhaseSpace O f x) ω =
      rotPhaseSpace O (fun y η ↦ scatteringOp g (f y) η) x ω := by
  simp only [scatteringOp_apply, rotPhaseSpace_apply]
  congr 1
  have hinner (ω' : Sphere2) :
      ⟪(ω : Space3), (ω' : Space3)⟫ =
        ⟪(orthSphere O ω : Space3), (orthSphere O ω' : Space3)⟫ := by
    rw [coe_orthSphere, coe_orthSphere, (orthAct O).inner_map_map]
  simp_rw [hinner]
  exact integral_orthSphere_eq O
    (fun η ↦ g ⟪(orthSphere O ω : Space3), (η : Space3)⟫ * f (orthAct O x) η)

/-- Time-dependent commutation of $\mathcal{R}_O$ with $\mathcal{Q}$ (`NN_FPN.tex` Eqs. (27)). -/
theorem rotPhaseSpaceTime_scatteringOp (O : Matrix.orthogonalGroup (Fin 3) ℝ) (g : ℝ → ℝ)
    (ψ : Space3 → Sphere2 → ℝ → ℝ) (x : Space3) (ω : Sphere2) (t : ℝ) :
    scatteringOp g (fun ω' ↦ rotPhaseSpaceTime O ψ x ω' t) ω =
      rotPhaseSpaceTime O (fun y η τ ↦ scatteringOp g (fun ω' ↦ ψ y ω' τ) η) x ω t := by
  have h := rotPhaseSpace_scatteringOp O g (fun y η ↦ ψ y η t) x ω
  have hl : (fun ω' ↦ rotPhaseSpaceTime O ψ x ω' t) = rotPhaseSpace O (fun y η ↦ ψ y η t) x := by
    ext ω'; simp [rotPhaseSpaceTime_apply, rotPhaseSpace_apply]
  rw [hl, h, rotPhaseSpace_apply, rotPhaseSpaceTime_apply]

/-- Commutation of $\mathcal{R}_O$ with $\bm{\Omega} \cdot \nabla_{\bm{x}}$
(`NN_FPN.tex` Eqs. (26)). -/
theorem rotPhaseSpace_streaming (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (f : Space3 → Sphere2 → ℝ) (x : Space3) (ω : Sphere2)
    (hf : DifferentiableAt ℝ (fun y ↦ f y (orthSphere O ω)) (orthAct O x)) :
    fderiv ℝ (fun y ↦ rotPhaseSpace O f y ω) x (ω : Space3) =
      rotPhaseSpace O (fun y η ↦ fderiv ℝ (fun z ↦ f z η) y (η : Space3)) x ω := by
  let L : Space3 →L[ℝ] Space3 := (orthAct O).toLinearIsometry.toContinuousLinearMap
  have hcomp : (fun y ↦ rotPhaseSpace O f y ω) = (fun z ↦ f z (orthSphere O ω)) ∘ L := by
    ext y; simp [L, rotPhaseSpace_apply]
  rw [hcomp, fderiv_comp x (by simpa [L] using hf) L.differentiableAt,
    ContinuousLinearMap.comp_apply, L.fderiv]
  simp [L, rotPhaseSpace_apply, coe_orthSphere]

/-- Time-dependent commutation of $\mathcal{R}_O$ with $\bm{\Omega} \cdot \nabla_{\bm{x}}$
(`NN_FPN.tex` Eqs. (26)). -/
theorem rotPhaseSpaceTime_streaming (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (ψ : Space3 → Sphere2 → ℝ → ℝ) (x : Space3) (ω : Sphere2) (t : ℝ)
    (hψ : DifferentiableAt ℝ (fun y ↦ ψ y (orthSphere O ω) t) (orthAct O x)) :
    fderiv ℝ (fun y ↦ rotPhaseSpaceTime O ψ y ω t) x (ω : Space3) =
      rotPhaseSpaceTime O
        (fun y η τ ↦ fderiv ℝ (fun z ↦ ψ z η τ) y (η : Space3)) x ω t := by
  have h := rotPhaseSpace_streaming O (fun y η ↦ ψ y η t) x ω hψ
  have hl : (fun y ↦ rotPhaseSpaceTime O ψ y ω t) =
      fun y ↦ rotPhaseSpace O (fun z η ↦ ψ z η t) y ω := by
    ext y; simp [rotPhaseSpaceTime_apply, rotPhaseSpace_apply]
  rw [hl, h, rotPhaseSpace_apply, rotPhaseSpaceTime_apply]

private lemma satisfiesRTE_rot_forward (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    {X : Set Space3} {σ_a σ_s : Space3 → ℝ} {g : ℝ → ℝ} {S ψ : Space3 → Sphere2 → ℝ → ℝ}
    (h : SatisfiesRTE X σ_a σ_s g S ψ) :
    SatisfiesRTE (orthAct O ⁻¹' X) (rotSpatial O σ_a) (rotSpatial O σ_s) g
      (rotPhaseSpaceTime O S) (rotPhaseSpaceTime O ψ) := by
  rw [satisfiesRTE_def] at h ⊢
  intro x hx ω t ht
  obtain ⟨hdt, hdx, hint, hpde⟩ := h (orthAct O x) hx (orthSphere O ω) t ht
  let L : Space3 →L[ℝ] Space3 := (orthAct O).toLinearIsometry.toContinuousLinearMap
  have hτ : (fun τ ↦ rotPhaseSpaceTime O ψ x ω τ) = fun τ ↦ ψ (orthAct O x) (orthSphere O ω) τ :=
    by ext τ; exact rotPhaseSpaceTime_apply O ψ x ω τ
  refine ⟨by rwa [hτ], ?_, ?_, ?_⟩
  · have hcomp : (fun y ↦ rotPhaseSpaceTime O ψ y ω t) =
        (fun z ↦ ψ z (orthSphere O ω) t) ∘ L := by ext y; simp [L, rotPhaseSpaceTime_apply]
    rw [hcomp]; exact (show DifferentiableAt ℝ _ (L x) by simpa [L] using hdx).comp x
      L.differentiableAt
  · have hinner (ω' : Sphere2) : ⟪(ω : Space3), (ω' : Space3)⟫ =
        ⟪(orthSphere O ω : Space3), (orthSphere O ω' : Space3)⟫ := by
      rw [coe_orthSphere, coe_orthSphere, (orthAct O).inner_map_map]
    simp_rw [rotPhaseSpaceTime_apply, hinner]
    exact (integrable_orthSphere_iff O
      (fun η ↦ g ⟪(orthSphere O ω : Space3), (η : Space3)⟫ * ψ (orthAct O x) η t)).mpr hint
  · rw [hτ, rotPhaseSpaceTime_streaming O ψ x ω t hdx, rotPhaseSpaceTime_scatteringOp]
    simpa [rotPhaseSpaceTime_apply, rotSpatial_apply] using hpde

/-- Fixed-$O$ rotational invariance equivalence for the RTE (`NN_FPN.tex` Section 3.3). -/
theorem satisfiesRTE_rot_iff (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (X : Set Space3) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ) (S ψ : Space3 → Sphere2 → ℝ → ℝ) :
    SatisfiesRTE (orthAct O ⁻¹' X) (rotSpatial O σ_a) (rotSpatial O σ_s) g
        (rotPhaseSpaceTime O S) (rotPhaseSpaceTime O ψ) ↔
      SatisfiesRTE X σ_a σ_s g S ψ :=
  ⟨fun h ↦ by simpa using satisfiesRTE_rot_forward O⁻¹ h, satisfiesRTE_rot_forward O⟩

/-- Full universal-$O$ rotational invariance equivalence for the RTE (`NN_FPN.tex` Section 3.3). -/
theorem satisfiesRTE_forall_rot_iff (X : Set Space3) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (S ψ : Space3 → Sphere2 → ℝ → ℝ) :
    SatisfiesRTE X σ_a σ_s g S ψ ↔
      ∀ O : Matrix.orthogonalGroup (Fin 3) ℝ,
        SatisfiesRTE (orthAct O ⁻¹' X) (rotSpatial O σ_a) (rotSpatial O σ_s) g
          (rotPhaseSpaceTime O S) (rotPhaseSpaceTime O ψ) :=
  ⟨fun h O ↦ (satisfiesRTE_rot_iff O X σ_a σ_s g S ψ).mpr h,
    fun h ↦ (satisfiesRTE_rot_iff 1 X σ_a σ_s g S ψ).mp (h 1)⟩

/-- Rotational invariance of the RTE on an $\mathrm{O}(3)$-invariant spatial domain $X$. -/
theorem satisfiesRTE_rot_iff_of_preimage_eq {X : Set Space3}
    (hX : ∀ O : Matrix.orthogonalGroup (Fin 3) ℝ, orthAct O ⁻¹' X = X)
    (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ) (S ψ : Space3 → Sphere2 → ℝ → ℝ) :
    SatisfiesRTE X σ_a σ_s g S ψ ↔
      ∀ O : Matrix.orthogonalGroup (Fin 3) ℝ,
        SatisfiesRTE X (rotSpatial O σ_a) (rotSpatial O σ_s) g
          (rotPhaseSpaceTime O S) (rotPhaseSpaceTime O ψ) := by
  rw [satisfiesRTE_forall_rot_iff]; exact forall_congr' fun O ↦ by rw [hX O]

private lemma satisfiesRTEIBVP_rot_forward (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    {X : Set Space3} {nOut : Space3 → Space3} {σ_a σ_s : Space3 → ℝ} {g : ℝ → ℝ}
    {S : Space3 → Sphere2 → ℝ → ℝ} {ψ₀ ψ_b : Space3 → Sphere2 → ℝ}
    {ψ : Space3 → Sphere2 → ℝ → ℝ}
    (h : SatisfiesRTEIBVP X nOut σ_a σ_s g S ψ₀ ψ_b ψ) :
    SatisfiesRTEIBVP (orthAct O ⁻¹' X) (fun x ↦ orthAct O⁻¹ (nOut (orthAct O x)))
      (rotSpatial O σ_a) (rotSpatial O σ_s) g (rotPhaseSpaceTime O S)
      (rotPhaseSpace O ψ₀) (rotPhaseSpace O ψ_b) (rotPhaseSpaceTime O ψ) := by
  rw [satisfiesRTEIBVP_def] at h ⊢
  rcases h with ⟨hrte, hic, hbc⟩
  refine ⟨satisfiesRTE_rot_forward O hrte, fun x hx ω ↦ ?_, fun x hx ω hinflow t ht ↦ ?_⟩
  · rw [rotPhaseSpaceTime_apply, rotPhaseSpace_apply]
    exact hic (orthAct O x) hx (orthSphere O ω)
  · have hfront : orthAct O x ∈ frontier X := by
      change x ∈ orthAct O ⁻¹' frontier X
      have hpre : orthAct O ⁻¹' frontier X = frontier (orthAct O ⁻¹' X) := by
        simpa using (orthAct O).toHomeomorph.preimage_frontier X
      rwa [hpre]
    have hinflow' : ⟪nOut (orthAct O x), (orthSphere O ω : Space3)⟫ ≤ 0 := by
      rw [coe_orthSphere, ← (orthAct O⁻¹).inner_map_map, orthAct_inv_apply]
      exact hinflow
    rw [rotPhaseSpaceTime_apply, rotPhaseSpace_apply]
    exact hbc (orthAct O x) hfront (orthSphere O ω) hinflow' t ht

/-- Fixed-$O$ rotational invariance equivalence for `SatisfiesRTEIBVP`. -/
theorem satisfiesRTEIBVP_rot_iff (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (X : Set Space3) (nOut : Space3 → Space3) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (S : Space3 → Sphere2 → ℝ → ℝ) (ψ₀ ψ_b : Space3 → Sphere2 → ℝ)
    (ψ : Space3 → Sphere2 → ℝ → ℝ) :
    SatisfiesRTEIBVP (orthAct O ⁻¹' X) (fun x ↦ orthAct O⁻¹ (nOut (orthAct O x)))
        (rotSpatial O σ_a) (rotSpatial O σ_s) g (rotPhaseSpaceTime O S)
        (rotPhaseSpace O ψ₀) (rotPhaseSpace O ψ_b) (rotPhaseSpaceTime O ψ) ↔
      SatisfiesRTEIBVP X nOut σ_a σ_s g S ψ₀ ψ_b ψ :=
  ⟨fun h ↦ by simpa [inv_inv] using satisfiesRTEIBVP_rot_forward O⁻¹ h,
    satisfiesRTEIBVP_rot_forward O⟩

/-- Universal-$O$ rotational invariance equivalence for `SatisfiesRTEIBVP`. -/
theorem satisfiesRTEIBVP_forall_rot_iff (X : Set Space3) (nOut : Space3 → Space3)
    (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ) (S : Space3 → Sphere2 → ℝ → ℝ)
    (ψ₀ ψ_b : Space3 → Sphere2 → ℝ) (ψ : Space3 → Sphere2 → ℝ → ℝ) :
    SatisfiesRTEIBVP X nOut σ_a σ_s g S ψ₀ ψ_b ψ ↔
      ∀ O : Matrix.orthogonalGroup (Fin 3) ℝ,
        SatisfiesRTEIBVP (orthAct O ⁻¹' X) (fun x ↦ orthAct O⁻¹ (nOut (orthAct O x)))
          (rotSpatial O σ_a) (rotSpatial O σ_s) g (rotPhaseSpaceTime O S)
          (rotPhaseSpace O ψ₀) (rotPhaseSpace O ψ_b) (rotPhaseSpaceTime O ψ) :=
  ⟨fun h O ↦ (satisfiesRTEIBVP_rot_iff O X nOut σ_a σ_s g S ψ₀ ψ_b ψ).mpr h,
    fun h ↦ (satisfiesRTEIBVP_rot_iff 1 X nOut σ_a σ_s g S ψ₀ ψ_b ψ).mp (h 1)⟩

/-- Rotational covariance of the directional flux matrices $\mathbf{A}^{(k)}$:
$\mathbf{Z}_O \mathbf{A}^{(k)} \mathbf{Z}_O^\top = \sum_{m=0}^2 O_{k, m} \mathbf{A}^{(m)}$. -/
theorem harmonicRotMatrix_mul_fluxMatrix_mul_transpose (N : ℕ)
    (O : Matrix.orthogonalGroup (Fin 3) ℝ) (k : Fin 3) :
    harmonicRotMatrix N O * fluxMatrix N k * (harmonicRotMatrix N O)ᵀ =
      ∑ m : Fin 3, O.1 k m • fluxMatrix N m := by
  ext i j
  have hlhs : (harmonicRotMatrix N O * fluxMatrix N k * (harmonicRotMatrix N O)ᵀ) i j =
      ∫ ω : Sphere2, (orthSphere O ω : Space3) k * harmonicVec N ω i * harmonicVec N ω j
        ∂sphereSurfaceMeasure := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, fluxMatrix_apply, angularIntegral_apply]
    have hinner (a : HarmonicIndex N) :
        (∑ b : HarmonicIndex N,
          (∫ ω : Sphere2, (ω : Space3) k * harmonicVec N ω a * harmonicVec N ω b
              ∂sphereSurfaceMeasure) * harmonicRotMatrix N O j b) =
        ∫ ω : Sphere2, (orthSphere O ω : Space3) k * harmonicVec N (orthSphere O ω) a *
            harmonicVec N ω j ∂sphereSurfaceMeasure := by
      have hsub (b : HarmonicIndex N) :
          (∫ ω : Sphere2, (ω : Space3) k * harmonicVec N ω a * harmonicVec N ω b
              ∂sphereSurfaceMeasure) * harmonicRotMatrix N O j b =
          ∫ ω : Sphere2, (orthSphere O ω : Space3) k * harmonicVec N (orthSphere O ω) a *
            (harmonicRotMatrix N O j b * harmonicVec N (orthSphere O ω) b)
            ∂sphereSurfaceMeasure := by
        rw [← integral_orthSphere_eq O
          (fun ω ↦ (ω : Space3) k * harmonicVec N ω a * harmonicVec N ω b), ← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
      simp_rw [hsub]
      rw [← integral_sum_univ_sphere fun b ↦ by
        have hc : Continuous (fun ω : Sphere2 ↦ (orthSphere O ω : Space3) k *
            harmonicVec N (orthSphere O ω) a *
              (harmonicRotMatrix N O j b * harmonicVec N (orthSphere O ω) b)) := by
          have hcO := continuous_orthSphere O
          have hck : Continuous (fun ω : Sphere2 ↦ (orthSphere O ω : Space3) k) :=
            (EuclideanSpace.proj k).continuous.comp (continuous_subtype_val.comp hcO)
          simp only [harmonicVec_apply]; fun_prop
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      simp only [← Finset.mul_sum]; congr 1
      simpa [Matrix.mulVec, dotProduct] using
        (congrFun (harmonicVec_eq_harmonicRotMatrix_mulVec N O ω) j).symm
    simp_rw [hinner, ← integral_const_mul]
    rw [← integral_sum_univ_sphere fun a ↦ by
      have hc : Continuous (fun ω : Sphere2 ↦ harmonicRotMatrix N O i a *
          ((orthSphere O ω : Space3) k * harmonicVec N (orthSphere O ω) a *
            harmonicVec N ω j)) := by
        have hcO := continuous_orthSphere O
        have hck : Continuous (fun ω : Sphere2 ↦ (orthSphere O ω : Space3) k) :=
          (EuclideanSpace.proj k).continuous.comp (continuous_subtype_val.comp hcO)
        simp only [harmonicVec_apply]; fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    have hi := congrFun (harmonicVec_eq_harmonicRotMatrix_mulVec N O ω) i
    simp only [Matrix.mulVec, dotProduct] at hi
    rw [hi, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hlhs]
  have hcoord (ω : Sphere2) :
      (orthSphere O ω : Space3) k * harmonicVec N ω i * harmonicVec N ω j =
        ∑ m : Fin 3, O.1 k m * ((ω : Space3) m * harmonicVec N ω i * harmonicVec N ω j) := by
    rw [coe_orthSphere, orthAct_coord]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hcoord]
  rw [integral_sum_univ_sphere fun m ↦ by
    have hc : Continuous (fun ω : Sphere2 ↦
        O.1 k m * ((ω : Space3) m * harmonicVec N ω i * harmonicVec N ω j)) := by
      have hcm : Continuous (fun ω : Sphere2 ↦ (ω : Space3) m) :=
        (EuclideanSpace.proj m).continuous.comp continuous_subtype_val
      simp only [harmonicVec_apply]; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, fluxMatrix_apply,
    angularIntegral_apply, integral_const_mul]

/-- Linear intertwining identity $\mathbf{Z}_O \mathbf{A}^{(k)} =
\sum_{m=0}^2 O_{k, m} \mathbf{A}^{(m)} \mathbf{Z}_O$ for the flux matrices. -/
theorem harmonicRotMatrix_mul_fluxMatrix (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (k : Fin 3) :
    harmonicRotMatrix N O * fluxMatrix N k =
      ∑ m : Fin 3, O.1 k m • (fluxMatrix N m * harmonicRotMatrix N O) := by
  calc harmonicRotMatrix N O * fluxMatrix N k
      = (harmonicRotMatrix N O * fluxMatrix N k) *
          ((harmonicRotMatrix N O)ᵀ * harmonicRotMatrix N O) := by
            rw [harmonicRotMatrix_transpose_mul_self, Matrix.mul_one]
    _ = (harmonicRotMatrix N O * fluxMatrix N k * (harmonicRotMatrix N O)ᵀ) *
          harmonicRotMatrix N O := by
            rw [← Matrix.mul_assoc (harmonicRotMatrix N O * fluxMatrix N k)]
    _ = (∑ m : Fin 3, O.1 k m • fluxMatrix N m) * harmonicRotMatrix N O := by
          rw [harmonicRotMatrix_mul_fluxMatrix_mul_transpose]
    _ = ∑ m : Fin 3, O.1 k m • (fluxMatrix N m * harmonicRotMatrix N O) := by
          rw [Matrix.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Matrix.smul_mul _ _ _

private lemma differentiableAt_momentRotOp_iff (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) :
    DifferentiableAt ℝ (momentRotOp N O v) x ↔ DifferentiableAt ℝ v (orthAct O x) := by
  have forward (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
      (w : Space3 → (HarmonicIndex N → ℝ)) (y : Space3)
      (hw : DifferentiableAt ℝ w (orthAct Q y)) :
      DifferentiableAt ℝ (momentRotOp N Q w) y := by
    let LZ : (HarmonicIndex N → ℝ) →L[ℝ] (HarmonicIndex N → ℝ) :=
      (Matrix.mulVecLin (harmonicRotMatrix N Q)).toContinuousLinearMap
    let LO : Space3 →L[ℝ] Space3 := (orthAct Q).toLinearIsometry.toContinuousLinearMap
    have hcomp : momentRotOp N Q w = LZ ∘ w ∘ LO := by
      ext z idx
      rw [momentRotOp_eq_harmonicRotMatrix_mulVec]
      simp [LZ, LO]
    rw [hcomp]
    exact LZ.differentiableAt.comp y
      ((show DifferentiableAt ℝ w (LO y) by simpa [LO] using hw).comp y LO.differentiableAt)
  exact ⟨fun h ↦ by simpa using forward O⁻¹ (momentRotOp N O v) (orthAct O x) (by simpa using h),
    forward O v x⟩

/-- Commutation of $\mathcal{W}_O$ with the advection operator $\mathbf{A} \cdot \nabla_{\bm{x}}$
(`\label{eq:W-Adotgrad-commute}`, `NN_FPN.tex` Eqs. (28)). -/
theorem momentRotOp_advectionOp (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3)
    (hv : DifferentiableAt ℝ v (orthAct O x)) :
    momentRotOp N O (advectionOp N v) x = advectionOp N (momentRotOp N O v) x := by
  let LZ : (HarmonicIndex N → ℝ) →L[ℝ] (HarmonicIndex N → ℝ) :=
    (Matrix.mulVecLin (harmonicRotMatrix N O)).toContinuousLinearMap
  let LO : Space3 →L[ℝ] Space3 := (orthAct O).toLinearIsometry.toContinuousLinearMap
  have hLOx : LO x = orthAct O x := by simp [LO]
  have hcomp : momentRotOp N O v = LZ ∘ v ∘ LO := by
    ext y idx; rw [momentRotOp_eq_harmonicRotMatrix_mulVec]; simp [LZ, LO]
  have hpart (m : Fin 3) :
      spatialPartial m (momentRotOp N O v) x =
        ∑ k : Fin 3, O.1 k m • (harmonicRotMatrix N O *ᵥ spatialPartial k v (orthAct O x)) := by
    rw [spatialPartial_apply, hcomp]
    have hvLO : DifferentiableAt ℝ (v ∘ LO) x :=
      (by rwa [hLOx] : DifferentiableAt ℝ v (LO x)).comp x LO.differentiableAt
    have hfd : fderiv ℝ (LZ ∘ v ∘ LO) x = LZ.comp ((fderiv ℝ v (orthAct O x)).comp LO) := by
      rw [fderiv_comp x LZ.differentiableAt hvLO, LZ.fderiv,
        fderiv_comp x (by rwa [hLOx]) LO.differentiableAt, LO.fderiv, hLOx]
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hvec : LO (EuclideanSpace.single m 1) =
        ∑ k : Fin 3, O.1 k m • EuclideanSpace.single k 1 := by
      ext k
      have hlhs : (LO (EuclideanSpace.single m 1)) k = O.1 k m := by
        simp [LO, orthAct_coord, Matrix.mulVec, dotProduct]
      rw [hlhs]; simp [Pi.single_apply]
    rw [hvec, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, spatialPartial_apply]; rfl
  rw [momentRotOp_eq_harmonicRotMatrix_mulVec, advectionOp_apply, advectionOp_apply]
  simp_rw [hpart, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hflux := congrArg (fun M ↦ M *ᵥ spatialPartial k v (orthAct O x))
    (harmonicRotMatrix_mul_fluxMatrix N O k).symm
  simpa [Matrix.sum_mulVec, Matrix.smul_mulVec] using hflux

private lemma harmonicRotMatrix_mul_degreeDiag (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (d : Fin (N + 1) → ℝ) (D : Matrix (HarmonicIndex N) (HarmonicIndex N) ℝ)
    (hD : ∀ i j : HarmonicIndex N, D i j = if i = j then d i.1 else 0) :
    harmonicRotMatrix N O * D = D * harmonicRotMatrix N O := by
  ext i j
  simp only [Matrix.mul_apply, hD, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hℓ : i.1 = j.1
  · rw [hℓ, mul_comm]
  · rw [harmonicRotMatrix_apply_of_ne N O hℓ, zero_mul, mul_zero]

/-- Commutation of $\mathbf{Z}_O$ with the diagonal scattering matrix $\mathbf{G}$
(`\label{eq:W-G-commute}`, `NN_FPN.tex` line 568). -/
theorem harmonicRotMatrix_mul_scatteringMatrix (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (g : ℝ → ℝ) :
    harmonicRotMatrix N O * scatteringMatrix N g =
      scatteringMatrix N g * harmonicRotMatrix N O :=
  harmonicRotMatrix_mul_degreeDiag N O (fun ℓ ↦ 1 - scatteringEigenvalue g ℓ.1)
    (scatteringMatrix N g) (scatteringMatrix_apply N g)

/-- Commutation of $\mathcal{W}_O$ with $\mathbf{G}$ (`\label{eq:W-G-commute}`). -/
theorem momentRotOp_scatteringMatrix_mulVec (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (g : ℝ → ℝ) (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) :
    momentRotOp N O (fun y ↦ scatteringMatrix N g *ᵥ v y) x =
      scatteringMatrix N g *ᵥ momentRotOp N O v x := by
  rw [momentRotOp_eq_harmonicRotMatrix_mulVec, momentRotOp_eq_harmonicRotMatrix_mulVec,
    Matrix.mulVec_mulVec, harmonicRotMatrix_mul_scatteringMatrix, ← Matrix.mulVec_mulVec]

/-- Covariance of the full $P_N$ spatial transport operator $\mathcal{T}$ under $\mathcal{W}_O$. -/
theorem momentRotOp_transportOp (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ) (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3)
    (hv : DifferentiableAt ℝ v (orthAct O x)) :
    momentRotOp N O (transportOp N σ_a σ_s g v) x =
      transportOp N (rotSpatial O σ_a) (rotSpatial O σ_s) g (momentRotOp N O v) x := by
  have hadv := momentRotOp_advectionOp N O v x hv
  rw [momentRotOp_eq_harmonicRotMatrix_mulVec] at hadv
  rw [momentRotOp_eq_harmonicRotMatrix_mulVec, transportOp_apply, transportOp_apply,
    Matrix.mulVec_add, Matrix.mulVec_add, hadv, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, harmonicRotMatrix_mul_scatteringMatrix, ← Matrix.mulVec_mulVec,
    ← momentRotOp_eq_harmonicRotMatrix_mulVec]
  simp [rotSpatial_apply]

private lemma deriv_momentRotOpTime (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (u : Space3 → ℝ → (HarmonicIndex N → ℝ)) (x : Space3) (t : ℝ)
    (hdt : ∀ idx : HarmonicIndex N, DifferentiableAt ℝ (fun τ ↦ u (orthAct O x) τ idx) t) :
    (∀ idx : HarmonicIndex N, DifferentiableAt ℝ (fun τ ↦ momentRotOpTime N O u x τ idx) t) ∧
      (fun idx ↦ deriv (fun τ ↦ momentRotOpTime N O u x τ idx) t) =
        harmonicRotMatrix N O *ᵥ fun idx ↦ deriv (fun τ ↦ u (orthAct O x) τ idx) t := by
  have hfun (idx : HarmonicIndex N) : (fun τ ↦ momentRotOpTime N O u x τ idx) =
      fun τ ↦ ∑ j : HarmonicIndex N, harmonicRotMatrix N O idx j * u (orthAct O x) τ j := by
    ext τ; rw [momentRotOpTime_eq_harmonicRotMatrix_mulVec]; simp [Matrix.mulVec, dotProduct]
  have hd (idx : HarmonicIndex N) :
      HasDerivAt (fun τ ↦ momentRotOpTime N O u x τ idx)
        (∑ j : HarmonicIndex N,
          harmonicRotMatrix N O idx j * deriv (fun τ ↦ u (orthAct O x) τ j) t) t := by
    rw [hfun idx]
    exact HasDerivAt.fun_sum fun j _ ↦ (hdt j).hasDerivAt.const_mul (harmonicRotMatrix N O idx j)
  refine ⟨fun idx ↦ (hd idx).differentiableAt, ?_⟩
  ext idx; rw [(hd idx).deriv]; simp [Matrix.mulVec, dotProduct]

private lemma differentiableAt_momentRotOpTime_iff (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (u : Space3 → ℝ → (HarmonicIndex N → ℝ)) (x : Space3) (t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ momentRotOpTime N O u y t) x ↔
      DifferentiableAt ℝ (fun y ↦ u y t) (orthAct O x) := by
  have hfun : (fun y ↦ momentRotOpTime N O u y t) = momentRotOp N O (fun y ↦ u y t) :=
    funext fun y ↦ momentRotOpTime_apply N O u y t
  rw [hfun]
  exact differentiableAt_momentRotOp_iff N O (fun y ↦ u y t) x

private lemma satisfiesPN_rot_forward (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    {X : Set Space3} {σ_a σ_s : Space3 → ℝ} {g : ℝ → ℝ}
    {s u : Space3 → ℝ → (HarmonicIndex N → ℝ)} (h : SatisfiesPN N X σ_a σ_s g s u) :
    SatisfiesPN N (orthAct O ⁻¹' X) (rotSpatial O σ_a) (rotSpatial O σ_s) g
      (momentRotOpTime N O s) (momentRotOpTime N O u) := by
  rw [satisfiesPN_def] at h ⊢
  intro x hx t ht
  obtain ⟨hdt, hdx, hpde⟩ := h (orthAct O x) hx t ht
  obtain ⟨hdt', hderiv_eq⟩ := deriv_momentRotOpTime N O u x t hdt
  refine ⟨hdt', (differentiableAt_momentRotOpTime_iff N O u x t).mpr hdx, ?_⟩
  have htr := momentRotOp_transportOp N O σ_a σ_s g (fun y ↦ u y t) x hdx
  rw [momentRotOp_eq_harmonicRotMatrix_mulVec] at htr
  have hfun : (fun y ↦ momentRotOpTime N O u y t) = momentRotOp N O (fun y ↦ u y t) :=
    funext fun y ↦ momentRotOpTime_apply N O u y t
  have hmul := congrArg (harmonicRotMatrix N O *ᵥ ·) hpde
  rw [Matrix.mulVec_add, ← hderiv_eq, htr, ← momentRotOpTime_eq_harmonicRotMatrix_mulVec] at hmul
  rwa [hfun]

/-- Fixed-$O$ rotational invariance equivalence for the $P_N$ system (`SatisfiesPN`). -/
theorem satisfiesPN_rot_iff (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (X : Set Space3) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (s u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesPN N (orthAct O ⁻¹' X) (rotSpatial O σ_a) (rotSpatial O σ_s) g
        (momentRotOpTime N O s) (momentRotOpTime N O u) ↔
      SatisfiesPN N X σ_a σ_s g s u :=
  ⟨fun h ↦ by simpa using satisfiesPN_rot_forward N O⁻¹ h, satisfiesPN_rot_forward N O⟩

/-- Universal-$O$ rotational invariance equivalence for the $P_N$ equations
(`NN_FPN.tex` Section 3.3). -/
theorem satisfiesPN_forall_rot_iff (N : ℕ) (X : Set Space3) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (s u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesPN N X σ_a σ_s g s u ↔
      ∀ O : Matrix.orthogonalGroup (Fin 3) ℝ,
        SatisfiesPN N (orthAct O ⁻¹' X) (rotSpatial O σ_a) (rotSpatial O σ_s) g
          (momentRotOpTime N O s) (momentRotOpTime N O u) :=
  ⟨fun h O ↦ (satisfiesPN_rot_iff N O X σ_a σ_s g s u).mpr h,
    fun h ↦ (satisfiesPN_rot_iff N 1 X σ_a σ_s g s u).mp (h 1)⟩

/-- Rotational invariance of the $P_N$ equations on an $\mathrm{O}(3)$-invariant domain $X$. -/
theorem satisfiesPN_rot_iff_of_preimage_eq (N : ℕ) {X : Set Space3}
    (hX : ∀ O : Matrix.orthogonalGroup (Fin 3) ℝ, orthAct O ⁻¹' X = X)
    (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ) (s u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesPN N X σ_a σ_s g s u ↔
      ∀ O : Matrix.orthogonalGroup (Fin 3) ℝ,
        SatisfiesPN N X (rotSpatial O σ_a) (rotSpatial O σ_s) g
          (momentRotOpTime N O s) (momentRotOpTime N O u) := by
  rw [satisfiesPN_forall_rot_iff]; exact forall_congr' fun O ↦ by rw [hX O]

private lemma initial_momentVec_rot_iff (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    {X : Set Space3} {ψ₀ : Space3 → Sphere2 → ℝ}
    (hψ₀ : ∀ x ∈ X, Integrable (ψ₀ x) sphereSurfaceMeasure)
    (u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    (∀ x ∈ orthAct O ⁻¹' X, momentRotOpTime N O u x 0 = momentVec N (rotPhaseSpace O ψ₀ x)) ↔
      ∀ x ∈ X, u x 0 = momentVec N (ψ₀ x) := by
  refine ⟨fun hic x hx ↦ ?_, fun hic x hx ↦ ?_⟩
  · have h1 := hic (orthAct O⁻¹ x) (by simpa using hx)
    rw [momentRotOpTime_eq_harmonicRotMatrix_mulVec,
      momentVec_rotPhaseSpace N O ψ₀ (orthAct O⁻¹ x) (by simpa using hψ₀ x hx),
      orthAct_apply_inv] at h1
    have hmul := congrArg (harmonicRotMatrix N O⁻¹ *ᵥ ·) h1
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← harmonicRotMatrix_mul, mul_inv_cancel,
      harmonicRotMatrix_one, Matrix.one_mulVec, Matrix.one_mulVec] at hmul
  · rw [momentRotOpTime_eq_harmonicRotMatrix_mulVec,
      momentVec_rotPhaseSpace N O ψ₀ x (hψ₀ (orthAct O x) hx), hic (orthAct O x) hx]

/-- Fixed-$O$ rotational invariance equivalence for `SatisfiesPNIVP`. -/
theorem satisfiesPNIVP_rot_iff (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (X : Set Space3) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (s : Space3 → ℝ → (HarmonicIndex N → ℝ)) (ψ₀ : Space3 → Sphere2 → ℝ)
    (hψ₀ : ∀ x ∈ X, Integrable (ψ₀ x) sphereSurfaceMeasure)
    (u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesPNIVP N (orthAct O ⁻¹' X) (rotSpatial O σ_a) (rotSpatial O σ_s) g
        (momentRotOpTime N O s) (rotPhaseSpace O ψ₀) (momentRotOpTime N O u) ↔
      SatisfiesPNIVP N X σ_a σ_s g s ψ₀ u := by
  rw [satisfiesPNIVP_def, satisfiesPNIVP_def, satisfiesPN_rot_iff,
    initial_momentVec_rot_iff N O hψ₀ u]

/-- Universal-$O$ rotational invariance equivalence for `SatisfiesPNIVP`. -/
theorem satisfiesPNIVP_forall_rot_iff (N : ℕ) (X : Set Space3) (σ_a σ_s : Space3 → ℝ)
    (g : ℝ → ℝ) (s : Space3 → ℝ → (HarmonicIndex N → ℝ)) (ψ₀ : Space3 → Sphere2 → ℝ)
    (hψ₀ : ∀ x ∈ X, Integrable (ψ₀ x) sphereSurfaceMeasure)
    (u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesPNIVP N X σ_a σ_s g s ψ₀ u ↔
      ∀ O : Matrix.orthogonalGroup (Fin 3) ℝ,
        SatisfiesPNIVP N (orthAct O ⁻¹' X) (rotSpatial O σ_a) (rotSpatial O σ_s) g
          (momentRotOpTime N O s) (rotPhaseSpace O ψ₀) (momentRotOpTime N O u) :=
  ⟨fun h O ↦ (satisfiesPNIVP_rot_iff N O X σ_a σ_s g s ψ₀ hψ₀ u).mpr h,
    fun h ↦ (satisfiesPNIVP_rot_iff N 1 X σ_a σ_s g s ψ₀ hψ₀ u).mp (h 1)⟩

/-- Commutation of $\mathbf{Z}_O$ with the diagonal filter matrix $\mathbf{F}$
(`NN_FPN.tex` Section 3.3, line 596). -/
theorem harmonicRotMatrix_mul_filterMatrix (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (f : ℝ → ℝ) :
    harmonicRotMatrix N O * filterMatrix N f = filterMatrix N f * harmonicRotMatrix N O :=
  harmonicRotMatrix_mul_degreeDiag N O
    (fun ℓ ↦ -Real.log (f ((ℓ.1 : ℝ) / ((N : ℝ) + 1))))
    (filterMatrix N f) (filterMatrix_apply N f)

private lemma satisfiesFPN_rot_forward (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    {X : Set Space3} {σ_a σ_s : Space3 → ℝ} {g f : ℝ → ℝ} {σ_f : Space3 → ℝ → ℝ}
    {s u : Space3 → ℝ → (HarmonicIndex N → ℝ)} (h : SatisfiesFPN N X σ_a σ_s g f σ_f s u) :
    SatisfiesFPN N (orthAct O ⁻¹' X) (rotSpatial O σ_a) (rotSpatial O σ_s) g f
      (fun x t ↦ σ_f (orthAct O x) t) (momentRotOpTime N O s) (momentRotOpTime N O u) := by
  rw [satisfiesFPN_def] at h ⊢
  intro x hx t ht
  obtain ⟨hdt, hdx, hpde⟩ := h (orthAct O x) hx t ht
  obtain ⟨hdt', hderiv_eq⟩ := deriv_momentRotOpTime N O u x t hdt
  refine ⟨hdt', (differentiableAt_momentRotOpTime_iff N O u x t).mpr hdx, ?_⟩
  have htr := momentRotOp_transportOp N O σ_a σ_s g (fun y ↦ u y t) x hdx
  rw [momentRotOp_eq_harmonicRotMatrix_mulVec] at htr
  have hfun : (fun y ↦ momentRotOpTime N O u y t) = momentRotOp N O (fun y ↦ u y t) :=
    funext fun y ↦ momentRotOpTime_apply N O u y t
  have hmul := congrArg (harmonicRotMatrix N O *ᵥ ·) hpde
  rw [Matrix.mulVec_add, Matrix.mulVec_add, ← hderiv_eq, htr, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, harmonicRotMatrix_mul_filterMatrix, ← Matrix.mulVec_mulVec,
    ← momentRotOpTime_eq_harmonicRotMatrix_mulVec,
    ← momentRotOpTime_eq_harmonicRotMatrix_mulVec] at hmul
  rwa [hfun]

/-- Rotational invariance of `SatisfiesFPN` with spatially rotated filter strength
$(x, t) \mapsto \sigma_f(Ox, t)$. -/
theorem satisfiesFPN_rot_iff (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (X : Set Space3) (σ_a σ_s : Space3 → ℝ) (g f : ℝ → ℝ) (σ_f : Space3 → ℝ → ℝ)
    (s u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesFPN N (orthAct O ⁻¹' X) (rotSpatial O σ_a) (rotSpatial O σ_s) g f
        (fun x t ↦ σ_f (orthAct O x) t) (momentRotOpTime N O s) (momentRotOpTime N O u) ↔
      SatisfiesFPN N X σ_a σ_s g f σ_f s u :=
  ⟨fun h ↦ by simpa using satisfiesFPN_rot_forward N O⁻¹ h, satisfiesFPN_rot_forward N O⟩

/-- When the filter strength $\sigma_f$ is constant, the $FP_N$ equations inherit full
rotational invariance (`NN_FPN.tex` line 580). -/
theorem satisfiesFPN_const_forall_rot_iff (N : ℕ) (X : Set Space3) (σ_a σ_s : Space3 → ℝ)
    (g f : ℝ → ℝ) (c : ℝ) (s u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesFPN N X σ_a σ_s g f (fun _ _ ↦ c) s u ↔
      ∀ O : Matrix.orthogonalGroup (Fin 3) ℝ,
        SatisfiesFPN N (orthAct O ⁻¹' X) (rotSpatial O σ_a) (rotSpatial O σ_s) g f
          (fun _ _ ↦ c) (momentRotOpTime N O s) (momentRotOpTime N O u) :=
  ⟨fun h O ↦ (satisfiesFPN_rot_iff N O X σ_a σ_s g f (fun _ _ ↦ c) s u).mpr h,
    fun h ↦ (satisfiesFPN_rot_iff N 1 X σ_a σ_s g f (fun _ _ ↦ c) s u).mp (h 1)⟩

/-! ### Section 3.3: Data-driven $FP_N$ rotational invariance and feature preprocessing -/

/-- Feature-matrix orthogonal covariance
$\mathbf{Z}_O \bm{\xi}(\mathbf{v})(O\bm{x}) = \bm{\xi}(\mathcal{W}_O \mathbf{v})(\bm{x})$
(`\label{eq:Sigf-Z}`, `NN_FPN.tex` Eqs. (34)). -/
theorem harmonicRotMatrix_mul_featureMatrix (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ) (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3)
    (hv : DifferentiableAt ℝ v (orthAct O x)) :
    harmonicRotMatrix N O * featureMatrix N σ_a σ_s g v (orthAct O x) =
      featureMatrix N (rotSpatial O σ_a) (rotSpatial O σ_s) g (momentRotOp N O v) x := by
  ext idx col
  have hmulVec (w : HarmonicIndex N → ℝ) :
      (∑ j : HarmonicIndex N, harmonicRotMatrix N O idx j * w j) =
        (harmonicRotMatrix N O *ᵥ w) idx := by simp [Matrix.mulVec, dotProduct]
  fin_cases col
  · simp only [Matrix.mul_apply, Fin.zero_eta, featureMatrix_col_zero, hmulVec]
    rw [← momentRotOp_eq_harmonicRotMatrix_mulVec, momentRotOp_advectionOp N O v x hv]
  · simp only [Matrix.mul_apply, Fin.mk_one, featureMatrix_col_one, rotSpatial_apply]
    have hpull : (∑ j : HarmonicIndex N, harmonicRotMatrix N O idx j *
        ((σ_a (orthAct O x) + σ_s (orthAct O x)) * v (orthAct O x) j)) =
        (σ_a (orthAct O x) + σ_s (orthAct O x)) *
          (harmonicRotMatrix N O *ᵥ v (orthAct O x)) idx := by
      rw [← hmulVec, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, ← momentRotOp_eq_harmonicRotMatrix_mulVec]
  · simp only [Matrix.mul_apply, Fin.reduceFinMk, featureMatrix_col_two, rotSpatial_apply]
    have hpull : (∑ j : HarmonicIndex N, harmonicRotMatrix N O idx j *
        (σ_s (orthAct O x) * ((scatteringMatrix N g - 1) *ᵥ v (orthAct O x)) j)) =
        σ_s (orthAct O x) *
          (harmonicRotMatrix N O *ᵥ ((scatteringMatrix N g - 1) *ᵥ v (orthAct O x))) idx := by
      rw [← hmulVec, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcomm : harmonicRotMatrix N O * (scatteringMatrix N g - 1) =
        (scatteringMatrix N g - 1) * harmonicRotMatrix N O := by
      rw [Matrix.mul_sub, Matrix.sub_mul, harmonicRotMatrix_mul_scatteringMatrix, Matrix.mul_one,
        Matrix.one_mul]
    rw [hpull, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec,
      ← momentRotOp_eq_harmonicRotMatrix_mulVec]

/-- Rotational invariance condition on a parameterized filter ansatz $\Sigma_f$ over smooth
($C^\infty$) moment fields $\mathbf{v}$ (`\label{eq:filter-invariance-assumption}`,
`NN_FPN.tex` Eq. (31)). -/
def SatisfiesFilterRotInvariance {W : Type*} (N : ℕ) (X : Set Space3)
    (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (filterAnsatz : Matrix (HarmonicIndex N) (Fin 3) ℝ → (HarmonicIndex N → ℝ) → W → ℝ)
    (w : W) : Prop :=
  ∀ (v : Space3 → (HarmonicIndex N → ℝ)), ContDiff ℝ (⊤ : ℕ∞) v →
    ∀ x ∈ X, ∀ (s₀ : HarmonicIndex N → ℝ) (O : Matrix.orthogonalGroup (Fin 3) ℝ),
      filterAnsatz (featureMatrix N σ_a σ_s g v x) s₀ w =
        filterAnsatz (harmonicRotMatrix N O * featureMatrix N σ_a σ_s g v x)
          (harmonicRotMatrix N O *ᵥ s₀) w

lemma satisfiesFilterRotInvariance_def {W : Type*} (N : ℕ) (X : Set Space3)
    (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (filterAnsatz : Matrix (HarmonicIndex N) (Fin 3) ℝ → (HarmonicIndex N → ℝ) → W → ℝ)
    (w : W) :
    SatisfiesFilterRotInvariance N X σ_a σ_s g filterAnsatz w ↔
      ∀ (v : Space3 → (HarmonicIndex N → ℝ)), ContDiff ℝ (⊤ : ℕ∞) v →
        ∀ x ∈ X, ∀ (s₀ : HarmonicIndex N → ℝ) (O : Matrix.orthogonalGroup (Fin 3) ℝ),
          filterAnsatz (featureMatrix N σ_a σ_s g v x) s₀ w =
            filterAnsatz (harmonicRotMatrix N O * featureMatrix N σ_a σ_s g v x)
              (harmonicRotMatrix N O *ᵥ s₀) w := by rfl

@[simp, grind =]
theorem satisfiesFilterRotInvariance_iff {W : Type*} (N : ℕ) (X : Set Space3)
    (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (filterAnsatz : Matrix (HarmonicIndex N) (Fin 3) ℝ → (HarmonicIndex N → ℝ) → W → ℝ)
    (w : W) :
    SatisfiesFilterRotInvariance N X σ_a σ_s g filterAnsatz w ↔
      ∀ (v : Space3 → (HarmonicIndex N → ℝ)), ContDiff ℝ (⊤ : ℕ∞) v →
        ∀ x ∈ X, ∀ (s₀ : HarmonicIndex N → ℝ) (O : Matrix.orthogonalGroup (Fin 3) ℝ),
          filterAnsatz (featureMatrix N σ_a σ_s g v x) s₀ w =
            filterAnsatz (harmonicRotMatrix N O * featureMatrix N σ_a σ_s g v x)
              (harmonicRotMatrix N O *ᵥ s₀) w := by rfl

private lemma featureMatrix_eq_affineApprox (N : ℕ) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) :
    ∃ vAff : Space3 → (HarmonicIndex N → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) vAff ∧
        featureMatrix N σ_a σ_s g vAff x = featureMatrix N σ_a σ_s g v x := by
  let L : Space3 →L[ℝ] (HarmonicIndex N → ℝ) := fderiv ℝ v x
  let vAff : Space3 → (HarmonicIndex N → ℝ) := fun y ↦ v x + L (y - x)
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) vAff :=
    contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have hfderiv : fderiv ℝ vAff x = L := by
    have h1 := (hasFDerivAt_const (v x) x).add
      (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub (hasFDerivAt_const x x)))
    have h2 : HasFDerivAt vAff L x := by
      refine (show HasFDerivAt vAff _ x from h1).congr_fderiv ?_
      ext h idx; simp
    exact h2.fderiv
  have hval : vAff x = v x := by simp [vAff]
  refine ⟨vAff, hsmooth, ?_⟩
  ext idx col
  fin_cases col
  · simp only [Fin.zero_eta, featureMatrix_col_zero, advectionOp_apply, spatialPartial_apply,
      hfderiv, L]
  · simp only [Fin.mk_one, featureMatrix_col_one, hval]
  · simp only [Fin.reduceFinMk, featureMatrix_col_two, hval]

/-- Equivalence between quantifying over smooth ($C^\infty$) moment fields and over all
differentiable moment fields in `SatisfiesFilterRotInvariance`, since every first-jet feature
matrix $\bm{\xi}(\mathbf{v})(\bm{x})$ is realized at $\bm{x}$ by a smooth affine field. -/
theorem satisfiesFilterRotInvariance_iff_differentiable {W : Type*} (N : ℕ) (X : Set Space3)
    (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (filterAnsatz : Matrix (HarmonicIndex N) (Fin 3) ℝ → (HarmonicIndex N → ℝ) → W → ℝ)
    (w : W) :
    SatisfiesFilterRotInvariance N X σ_a σ_s g filterAnsatz w ↔
      ∀ (v : Space3 → (HarmonicIndex N → ℝ)), Differentiable ℝ v →
        ∀ x ∈ X, ∀ (s₀ : HarmonicIndex N → ℝ) (O : Matrix.orthogonalGroup (Fin 3) ℝ),
          filterAnsatz (featureMatrix N σ_a σ_s g v x) s₀ w =
            filterAnsatz (harmonicRotMatrix N O * featureMatrix N σ_a σ_s g v x)
              (harmonicRotMatrix N O *ᵥ s₀) w := by
  rw [satisfiesFilterRotInvariance_iff]
  refine ⟨fun hsmooth v _ x hx s₀ O ↦ ?_, fun hdiff v hv ↦
    hdiff v (hv.differentiable (by simp))⟩
  obtain ⟨vAff, hvAff, hfeat⟩ := featureMatrix_eq_affineApprox N σ_a σ_s g v x
  simpa [hfeat] using hsmooth vAff hvAff x hx s₀ O

/-- Fixed-$O$ rotational invariance of the data-driven $FP_N$ equations under
`SatisfiesFilterRotInvariance` (`\label{theo_rot_invariant_part_reg}`). -/
theorem satisfiesDataDrivenFPN_rot_iff {W : Type*} (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (X : Set Space3) (σ_a σ_s : Space3 → ℝ) (g f : ℝ → ℝ)
    (filterAnsatz : Matrix (HarmonicIndex N) (Fin 3) ℝ → (HarmonicIndex N → ℝ) → W → ℝ)
    (w : W) (hinv : SatisfiesFilterRotInvariance N X σ_a σ_s g filterAnsatz w)
    (s u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesDataDrivenFPN N (orthAct O ⁻¹' X) (rotSpatial O σ_a) (rotSpatial O σ_s) g f
        filterAnsatz w (momentRotOpTime N O s) (momentRotOpTime N O u) ↔
      SatisfiesDataDrivenFPN N X σ_a σ_s g f filterAnsatz w s u := by
  have hinv' := (satisfiesFilterRotInvariance_iff N X σ_a σ_s g filterAnsatz w).mp hinv
  rw [satisfiesDataDrivenFPN_def, satisfiesDataDrivenFPN_def,
    ← satisfiesFPN_rot_iff N O X σ_a σ_s g f
      (fun x t ↦ filterAnsatz (featureMatrix N σ_a σ_s g (fun y ↦ u y t) x) (s x t) w) s u,
    satisfiesFPN_def, satisfiesFPN_def]
  refine forall₂_congr fun x hx ↦ forall₂_congr fun t _ ↦ ?_
  refine and_congr_right fun _ ↦ and_congr_right fun hdx' ↦ ?_
  have hdx : DifferentiableAt ℝ (fun y ↦ u y t) (orthAct O x) :=
    (differentiableAt_momentRotOpTime_iff N O u x t).mp hdx'
  obtain ⟨vAff, hvAff, hfeat_aff⟩ :=
    featureMatrix_eq_affineApprox N σ_a σ_s g (fun y ↦ u y t) (orthAct O x)
  have hcov := harmonicRotMatrix_mul_featureMatrix N O σ_a σ_s g (fun y ↦ u y t) x hdx
  have hstep := hinv' vAff hvAff (orthAct O x) hx (s (orthAct O x) t) O
  rw [hfeat_aff] at hstep
  have hσ : filterAnsatz
      (featureMatrix N (rotSpatial O σ_a) (rotSpatial O σ_s) g
        (fun y ↦ momentRotOpTime N O u y t) x) (momentRotOpTime N O s x t) w =
      filterAnsatz (featureMatrix N σ_a σ_s g (fun y ↦ u y t) (orthAct O x))
        (s (orthAct O x) t) w := by
    have hfun : (fun y ↦ momentRotOpTime N O u y t) = momentRotOp N O (fun y ↦ u y t) :=
      funext fun y ↦ momentRotOpTime_apply N O u y t
    rw [hfun, ← hcov, momentRotOpTime_eq_harmonicRotMatrix_mulVec, ← hstep]
  rw [hσ]

/-- Full universal-$O$ rotational invariance theorem for the data-driven $FP_N$ equations
(`\label{theo_rot_invariant_part_reg}`, `NN_FPN.tex` Section 3.3). -/
theorem satisfiesDataDrivenFPN_forall_rot_iff {W : Type*} (N : ℕ) (X : Set Space3)
    (σ_a σ_s : Space3 → ℝ) (g f : ℝ → ℝ)
    (filterAnsatz : Matrix (HarmonicIndex N) (Fin 3) ℝ → (HarmonicIndex N → ℝ) → W → ℝ)
    (w : W) (hinv : SatisfiesFilterRotInvariance N X σ_a σ_s g filterAnsatz w)
    (s u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesDataDrivenFPN N X σ_a σ_s g f filterAnsatz w s u ↔
      ∀ O : Matrix.orthogonalGroup (Fin 3) ℝ,
        SatisfiesDataDrivenFPN N (orthAct O ⁻¹' X) (rotSpatial O σ_a) (rotSpatial O σ_s) g f
          filterAnsatz w (momentRotOpTime N O s) (momentRotOpTime N O u) :=
  ⟨fun h O ↦ (satisfiesDataDrivenFPN_rot_iff N O X σ_a σ_s g f filterAnsatz w hinv s u).mpr h,
    fun h ↦ (satisfiesDataDrivenFPN_rot_iff N 1 X σ_a σ_s g f filterAnsatz w hinv s u).mp (h 1)⟩

/-- Rotational invariance of the data-driven $FP_N$ equations on an $\mathrm{O}(3)$-invariant
spatial domain $X$. -/
theorem satisfiesDataDrivenFPN_rot_iff_of_preimage_eq {W : Type*} (N : ℕ) {X : Set Space3}
    (hX : ∀ O : Matrix.orthogonalGroup (Fin 3) ℝ, orthAct O ⁻¹' X = X)
    (σ_a σ_s : Space3 → ℝ) (g f : ℝ → ℝ)
    (filterAnsatz : Matrix (HarmonicIndex N) (Fin 3) ℝ → (HarmonicIndex N → ℝ) → W → ℝ)
    (w : W) (hinv : SatisfiesFilterRotInvariance N X σ_a σ_s g filterAnsatz w)
    (s u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesDataDrivenFPN N X σ_a σ_s g f filterAnsatz w s u ↔
      ∀ O : Matrix.orthogonalGroup (Fin 3) ℝ,
        SatisfiesDataDrivenFPN N X (rotSpatial O σ_a) (rotSpatial O σ_s) g f
          filterAnsatz w (momentRotOpTime N O s) (momentRotOpTime N O u) := by
  rw [satisfiesDataDrivenFPN_forall_rot_iff N X σ_a σ_s g f filterAnsatz w hinv]
  exact forall_congr' fun O ↦ by rw [hX O]

/-- Fixed-$O$ rotational invariance of `SatisfiesDataDrivenFPNIVP`. -/
theorem satisfiesDataDrivenFPNIVP_rot_iff {W : Type*} (N : ℕ)
    (O : Matrix.orthogonalGroup (Fin 3) ℝ) (X : Set Space3) (σ_a σ_s : Space3 → ℝ)
    (g f : ℝ → ℝ)
    (filterAnsatz : Matrix (HarmonicIndex N) (Fin 3) ℝ → (HarmonicIndex N → ℝ) → W → ℝ)
    (w : W) (hinv : SatisfiesFilterRotInvariance N X σ_a σ_s g filterAnsatz w)
    (s : Space3 → ℝ → (HarmonicIndex N → ℝ)) (ψ₀ : Space3 → Sphere2 → ℝ)
    (hψ₀ : ∀ x ∈ X, Integrable (ψ₀ x) sphereSurfaceMeasure)
    (u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesDataDrivenFPNIVP N (orthAct O ⁻¹' X) (rotSpatial O σ_a) (rotSpatial O σ_s) g f
        filterAnsatz w (momentRotOpTime N O s) (rotPhaseSpace O ψ₀) (momentRotOpTime N O u) ↔
      SatisfiesDataDrivenFPNIVP N X σ_a σ_s g f filterAnsatz w s ψ₀ u := by
  rw [satisfiesDataDrivenFPNIVP_def, satisfiesDataDrivenFPNIVP_def,
    satisfiesDataDrivenFPN_rot_iff N O X σ_a σ_s g f filterAnsatz w hinv,
    initial_momentVec_rot_iff N O hψ₀ u]

/-- Universal-$O$ rotational invariance of `SatisfiesDataDrivenFPNIVP`. -/
theorem satisfiesDataDrivenFPNIVP_forall_rot_iff {W : Type*} (N : ℕ) (X : Set Space3)
    (σ_a σ_s : Space3 → ℝ) (g f : ℝ → ℝ)
    (filterAnsatz : Matrix (HarmonicIndex N) (Fin 3) ℝ → (HarmonicIndex N → ℝ) → W → ℝ)
    (w : W) (hinv : SatisfiesFilterRotInvariance N X σ_a σ_s g filterAnsatz w)
    (s : Space3 → ℝ → (HarmonicIndex N → ℝ)) (ψ₀ : Space3 → Sphere2 → ℝ)
    (hψ₀ : ∀ x ∈ X, Integrable (ψ₀ x) sphereSurfaceMeasure)
    (u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesDataDrivenFPNIVP N X σ_a σ_s g f filterAnsatz w s ψ₀ u ↔
      ∀ O : Matrix.orthogonalGroup (Fin 3) ℝ,
        SatisfiesDataDrivenFPNIVP N (orthAct O ⁻¹' X) (rotSpatial O σ_a) (rotSpatial O σ_s) g f
          filterAnsatz w (momentRotOpTime N O s) (rotPhaseSpace O ψ₀) (momentRotOpTime N O u) :=
  ⟨fun h O ↦ (satisfiesDataDrivenFPNIVP_rot_iff N O X σ_a σ_s g f filterAnsatz w hinv s ψ₀ hψ₀
      u).mpr h,
    fun h ↦ (satisfiesDataDrivenFPNIVP_rot_iff N 1 X σ_a σ_s g f filterAnsatz w hinv s ψ₀ hψ₀
      u).mp (h 1)⟩

/-- Orthogonal invariance of the degree-norm preprocessor:
$\mathbf{P}(\mathbf{Z}_O \mathbf{u}) = \mathbf{P}\mathbf{u}$ (`NN_FPN.tex` line 654). -/
@[simp, grind =]
theorem filterPreprocessor_harmonicRotMatrix_mulVec (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (u : HarmonicIndex N → ℝ) :
    filterPreprocessor N (harmonicRotMatrix N O *ᵥ u) = filterPreprocessor N u := by
  ext ℓ
  rw [filterPreprocessor_apply, filterPreprocessor_apply]
  congr 1
  simp_rw [harmonicRotMatrix_mulVec_apply]
  let uℓ : HarmonicOrder ℓ.1 → ℝ := fun m' ↦ u ⟨ℓ, m'⟩
  let B := harmonicRotBlock ℓ.1 O
  have hBB : Bᵀ * B = 1 := harmonicRotBlock_transpose_mul_self ℓ.1 O
  have hdot : (B *ᵥ uℓ) ⬝ᵥ (B *ᵥ uℓ) = uℓ ⬝ᵥ uℓ := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hBB, Matrix.vecMul_one]
  simpa [B, uℓ, dotProduct, pow_two] using hdot

/-- Orthogonal invariance of the column-wise matrix preprocessor:
$\mathbf{P}(\mathbf{Z}_O \Xi) = \mathbf{P}\Xi$ (`NN_FPN.tex` line 655). -/
@[simp, grind =]
theorem filterPreprocessorMatrix_harmonicRotMatrix_mul (N : ℕ)
    (O : Matrix.orthogonalGroup (Fin 3) ℝ) (Ξ : Matrix (HarmonicIndex N) (Fin 3) ℝ) :
    filterPreprocessorMatrix N (harmonicRotMatrix N O * Ξ) = filterPreprocessorMatrix N Ξ := by
  ext ℓ col
  rw [filterPreprocessorMatrix_apply, filterPreprocessorMatrix_apply]
  have hcol : (fun idx ↦ (harmonicRotMatrix N O * Ξ) idx col) =
      harmonicRotMatrix N O *ᵥ fun idx ↦ Ξ idx col := by
    ext idx; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, filterPreprocessor_harmonicRotMatrix_mulVec]

/-- Positive homogeneity $\mathbf{P}(c \mathbf{u}) = |c| \mathbf{P}\mathbf{u}$. -/
theorem filterPreprocessor_smul (N : ℕ) (c : ℝ) (u : HarmonicIndex N → ℝ) (ℓ : Fin (N + 1)) :
    filterPreprocessor N (c • u) ℓ = |c| * filterPreprocessor N u ℓ := by
  rw [filterPreprocessor_apply, filterPreprocessor_apply]
  have hsum : (∑ m : HarmonicOrder ℓ.1, ((c • u) ⟨ℓ, m⟩) ^ 2) =
      c ^ 2 * ∑ m : HarmonicOrder ℓ.1, (u ⟨ℓ, m⟩) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.smul_apply, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Non-negative scalar homogeneity $\mathbf{P}(c \mathbf{u}) = c \mathbf{P}\mathbf{u}$ for
$c \ge 0$. -/
theorem filterPreprocessor_smul_of_nonneg (N : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (u : HarmonicIndex N → ℝ) (ℓ : Fin (N + 1)) :
    filterPreprocessor N (c • u) ℓ = c * filterPreprocessor N u ℓ := by
  rw [filterPreprocessor_smul, abs_of_nonneg hc]

/-- Explicit column decomposition of $\mathbf{P}\bm{\xi}(\mathbf{v})$ for $\sigma_t \ge 0$ and
$\sigma_s \ge 0$ (`NN_FPN.tex` Eq. (38), line 673). -/
theorem filterPreprocessorMatrix_featureMatrix_eq (N : ℕ) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3)
    (hσ_t : 0 ≤ σ_a x + σ_s x) (hσ_s : 0 ≤ σ_s x) (ℓ : Fin (N + 1)) :
    filterPreprocessorMatrix N (featureMatrix N σ_a σ_s g v x) ℓ 0 =
        filterPreprocessor N (advectionOp N v x) ℓ ∧
      filterPreprocessorMatrix N (featureMatrix N σ_a σ_s g v x) ℓ 1 =
        (σ_a x + σ_s x) * filterPreprocessor N (v x) ℓ ∧
      filterPreprocessorMatrix N (featureMatrix N σ_a σ_s g v x) ℓ 2 =
        σ_s x * filterPreprocessor N ((scatteringMatrix N g - 1) *ᵥ v x) ℓ := by
  refine ⟨by simp [filterPreprocessorMatrix_apply], ?_, ?_⟩
  · rw [filterPreprocessorMatrix_apply]
    have hcol : (fun idx ↦ featureMatrix N σ_a σ_s g v x idx 1) = (σ_a x + σ_s x) • v x := by
      ext idx; simp
    rw [hcol, filterPreprocessor_smul_of_nonneg N hσ_t]
  · rw [filterPreprocessorMatrix_apply]
    have hcol : (fun idx ↦ featureMatrix N σ_a σ_s g v x idx 2) =
        σ_s x • ((scatteringMatrix N g - 1) *ᵥ v x) := by ext idx; simp
    rw [hcol, filterPreprocessor_smul_of_nonneg N hσ_s]

/-- For isotropic scattering ($g = 1 / (4\pi)$), every degree $\ell \ge 1$ component of
$\mathbf{P}((\mathbf{G} - \mathbf{I})\mathbf{w})$ vanishes (`NN_FPN.tex` Section 4, line 680). -/
theorem filterPreprocessor_isotropic_scattering_eq_zero (N : ℕ) (w : HarmonicIndex N → ℝ)
    {ℓ : Fin (N + 1)} (hℓ : 1 ≤ ℓ.1) :
    filterPreprocessor N ((scatteringMatrix N isotropicKernel - 1) *ᵥ w) ℓ = 0 := by
  rw [filterPreprocessor_apply]
  have hzero (m : HarmonicOrder ℓ.1) :
      (((scatteringMatrix N isotropicKernel - 1) *ᵥ w) ⟨ℓ, m⟩) ^ 2 = 0 := by
    have hval : ((scatteringMatrix N isotropicKernel - 1) *ᵥ w) ⟨ℓ, m⟩ = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single ⟨ℓ, m⟩]
      · simp [scatteringMatrix_apply, scatteringEigenvalue_isotropicKernel,
          show ℓ.1 ≠ 0 by omega]
      · intro j _ hj; simp [scatteringMatrix_apply, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval, sq, mul_zero]
  simp [hzero]

/-- For isotropic scattering, column 2 of $\mathbf{P}\bm{\xi}(\mathbf{v})$ vanishes at every
degree $\ell \ge 1$ (`NN_FPN.tex` Section 4, line 680). -/
theorem filterPreprocessorMatrix_featureMatrix_isotropic_col_two_eq_zero (N : ℕ)
    (σ_a σ_s : Space3 → ℝ) (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3)
    {ℓ : Fin (N + 1)} (hℓ : 1 ≤ ℓ.1) :
    filterPreprocessorMatrix N (featureMatrix N σ_a σ_s isotropicKernel v x) ℓ 2 = 0 := by
  rw [filterPreprocessorMatrix_apply]
  have hcol : (fun idx ↦ featureMatrix N σ_a σ_s isotropicKernel v x idx 2) =
      σ_s x • ((scatteringMatrix N isotropicKernel - 1) *ᵥ v x) := by ext idx; simp
  rw [hcol, filterPreprocessor_smul, filterPreprocessor_isotropic_scattering_eq_zero N (v x) hℓ,
    mul_zero]

private lemma harmonicOrder_zero_eq (m : HarmonicOrder 0) : m = ⟨0, by simp⟩ := by
  have hmem := Finset.mem_Icc.mp m.2
  exact Subtype.ext (show m.1 = 0 by omega)

private lemma univ_harmonicOrder_zero :
    (Finset.univ : Finset (HarmonicOrder 0)) = {⟨0, by simp⟩} := by
  ext m; simp [harmonicOrder_zero_eq m]

private lemma harmonicIndex_zero_zero_eq (N : ℕ) :
    (⟨0, ⟨0, by simp⟩⟩ : HarmonicIndex N) = harmonicIndexZero N := by
  have h1 := harmonicIndexZero_fst N
  have h2 := harmonicIndexZero_snd_coe N
  rcases hidx : harmonicIndexZero N with ⟨ℓ₀, m₀⟩
  rw [hidx] at h1 h2
  dsimp only at h1 h2
  subst h1
  exact congrArg (Sigma.mk 0) (Subtype.ext h2.symm)

/-- For isotropic scattering ($g = 1 / (4\pi)$), the degree $\ell = 0$ entry of column 2 of
$\mathbf{P}\bm{\xi}(\mathbf{v})$ equals $|\sigma_s(\bm{x})|\, |v_0^0(\bm{x})|$
(`NN_FPN.tex` Section 4, line 680). -/
theorem filterPreprocessorMatrix_featureMatrix_isotropic_col_two_zero (N : ℕ)
    (σ_a σ_s : Space3 → ℝ) (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) :
    filterPreprocessorMatrix N (featureMatrix N σ_a σ_s isotropicKernel v x) 0 2 =
      |σ_s x| * |v x (harmonicIndexZero N)| := by
  rw [filterPreprocessorMatrix_apply]
  have hcol : (fun idx ↦ featureMatrix N σ_a σ_s isotropicKernel v x idx 2) =
      σ_s x • ((scatteringMatrix N isotropicKernel - 1) *ᵥ v x) := by ext idx; simp
  rw [hcol, filterPreprocessor_smul, filterPreprocessor_apply]
  have hsub : (Finset.univ : Finset (HarmonicOrder (0 : Fin (N + 1)).1)) = {⟨0, by simp⟩} :=
    univ_harmonicOrder_zero
  rw [hsub, Finset.sum_singleton, harmonicIndex_zero_zero_eq N]
  have hval : ((scatteringMatrix N isotropicKernel - 1) *ᵥ v x) (harmonicIndexZero N) =
      -v x (harmonicIndexZero N) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (harmonicIndexZero N)]
    · simp [scatteringMatrix_apply, scatteringEigenvalue_isotropicKernel]
    · intro j _ hj; simp [scatteringMatrix_apply, Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hval, neg_sq, Real.sqrt_sq_eq_abs]

/-- Degree-norm preprocessed neural-network filter ansatz
$\Sigma_f(\Xi, \mathbf{s}_0; \bm{w}) = \mathcal{N}(\mathbf{P}\Xi, \mathbf{P}\mathbf{s}_0; \bm{w})$
(`NN_FPN.tex` Eq. (36), lines 648–650). -/
def preprocessedAnsatz {W : Type*} (N : ℕ)
    (net : Matrix (Fin (N + 1)) (Fin 3) ℝ → (Fin (N + 1) → ℝ) → W → ℝ)
    (Ξ : Matrix (HarmonicIndex N) (Fin 3) ℝ) (s₀ : HarmonicIndex N → ℝ) (w : W) : ℝ :=
  net (filterPreprocessorMatrix N Ξ) (filterPreprocessor N s₀) w

lemma preprocessedAnsatz_def {W : Type*} (N : ℕ)
    (net : Matrix (Fin (N + 1)) (Fin 3) ℝ → (Fin (N + 1) → ℝ) → W → ℝ)
    (Ξ : Matrix (HarmonicIndex N) (Fin 3) ℝ) (s₀ : HarmonicIndex N → ℝ) (w : W) :
    preprocessedAnsatz N net Ξ s₀ w =
      net (filterPreprocessorMatrix N Ξ) (filterPreprocessor N s₀) w := by rfl

@[simp, grind =]
theorem preprocessedAnsatz_apply {W : Type*} (N : ℕ)
    (net : Matrix (Fin (N + 1)) (Fin 3) ℝ → (Fin (N + 1) → ℝ) → W → ℝ)
    (Ξ : Matrix (HarmonicIndex N) (Fin 3) ℝ) (s₀ : HarmonicIndex N → ℝ) (w : W) :
    preprocessedAnsatz N net Ξ s₀ w =
      net (filterPreprocessorMatrix N Ξ) (filterPreprocessor N s₀) w := by rfl

/-- Exact pointwise orthogonal invariance of `preprocessedAnsatz` for all $\Xi$, $\mathbf{s}_0$,
and $O \in \mathrm{O}(3)$. -/
theorem preprocessedAnsatz_harmonicRotMatrix {W : Type*} (N : ℕ)
    (net : Matrix (Fin (N + 1)) (Fin 3) ℝ → (Fin (N + 1) → ℝ) → W → ℝ)
    (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (Ξ : Matrix (HarmonicIndex N) (Fin 3) ℝ) (s₀ : HarmonicIndex N → ℝ) (w : W) :
    preprocessedAnsatz N net (harmonicRotMatrix N O * Ξ) (harmonicRotMatrix N O *ᵥ s₀) w =
      preprocessedAnsatz N net Ξ s₀ w := by simp [preprocessedAnsatz_apply]

/-- For every neural network $\mathcal{N}$ and parameter $\bm{w}$, `preprocessedAnsatz N net`
satisfies `SatisfiesFilterRotInvariance` (`NN_FPN.tex` Section 3.3, lines 645–663). -/
theorem preprocessedAnsatz_satisfiesFilterRotInvariance {W : Type*} (N : ℕ) (X : Set Space3)
    (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (net : Matrix (Fin (N + 1)) (Fin 3) ℝ → (Fin (N + 1) → ℝ) → W → ℝ) (w : W) :
    SatisfiesFilterRotInvariance N X σ_a σ_s g (preprocessedAnsatz N net) w := by
  rw [satisfiesFilterRotInvariance_iff]
  intro _ _ _ _ s₀ O
  exact (preprocessedAnsatz_harmonicRotMatrix N net O _ s₀ w).symm

/-- Unconditional rotational invariance of the data-driven $FP_N$ equations for any network
$\mathcal{N}$ composed with the degree-norm preprocessor $\mathbf{P}$. -/
theorem satisfiesDataDrivenFPN_preprocessedAnsatz_forall_rot_iff {W : Type*} (N : ℕ)
    (X : Set Space3) (σ_a σ_s : Space3 → ℝ) (g f : ℝ → ℝ)
    (net : Matrix (Fin (N + 1)) (Fin 3) ℝ → (Fin (N + 1) → ℝ) → W → ℝ) (w : W)
    (s u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesDataDrivenFPN N X σ_a σ_s g f (preprocessedAnsatz N net) w s u ↔
      ∀ O : Matrix.orthogonalGroup (Fin 3) ℝ,
        SatisfiesDataDrivenFPN N (orthAct O ⁻¹' X) (rotSpatial O σ_a) (rotSpatial O σ_s) g f
          (preprocessedAnsatz N net) w (momentRotOpTime N O s) (momentRotOpTime N O u) :=
  satisfiesDataDrivenFPN_forall_rot_iff N X σ_a σ_s g f (preprocessedAnsatz N net) w
    (preprocessedAnsatz_satisfiesFilterRotInvariance N X σ_a σ_s g net w) s u

/-! ### Section 4: Concrete neural network architectures and intended-domain non-vacuity -/

/-- Scalar rectified linear unit $\mathrm{ReLU}(z) = \max(z, 0)$. -/
def relu (z : ℝ) : ℝ := max z 0

lemma relu_def (z : ℝ) : relu z = max z 0 := by rfl

@[simp, grind =]
theorem relu_apply (z : ℝ) : relu z = max z 0 := by rfl

/-- Non-negativity of `relu`. -/
theorem relu_nonneg (z : ℝ) : 0 ≤ relu z := le_max_right z 0

/-- Degenerate single-bias scalar filter ansatz $\Sigma_f(\Xi, \mathbf{s}_0; w) = \max(w, 0)$
trained as the constant-strength baseline in `NN_FPN.tex` Section 4, line 683 and Table 1. -/
def constBiasFilter (N : ℕ) (_ : Matrix (HarmonicIndex N) (Fin 3) ℝ)
    (_ : HarmonicIndex N → ℝ) (w : ℝ) : ℝ := relu w

lemma constBiasFilter_def (N : ℕ) (Ξ : Matrix (HarmonicIndex N) (Fin 3) ℝ)
    (s₀ : HarmonicIndex N → ℝ) (w : ℝ) : constBiasFilter N Ξ s₀ w = relu w := by rfl

@[simp, grind =]
theorem constBiasFilter_apply (N : ℕ) (Ξ : Matrix (HarmonicIndex N) (Fin 3) ℝ)
    (s₀ : HarmonicIndex N → ℝ) (w : ℝ) : constBiasFilter N Ξ s₀ w = max w 0 := by rfl

/-- Non-negativity of `constBiasFilter`. -/
theorem constBiasFilter_nonneg (N : ℕ) (Ξ : Matrix (HarmonicIndex N) (Fin 3) ℝ)
    (s₀ : HarmonicIndex N → ℝ) (w : ℝ) : 0 ≤ constBiasFilter N Ξ s₀ w := le_max_right w 0

/-- Rotational invariance of `constBiasFilter`. -/
theorem constBiasFilter_satisfiesFilterRotInvariance (N : ℕ) (X : Set Space3)
    (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ) (w : ℝ) :
    SatisfiesFilterRotInvariance N X σ_a σ_s g (constBiasFilter N) w := by
  rw [satisfiesFilterRotInvariance_iff]; intro _ _ _ _ _ _; rfl

/-- Weights and biases $(\bm{W}^{(1)}, \bm{b}^{(1)}, \bm{W}^{(2)}, b^{(2)})$ of a
single-hidden-layer feed-forward network with hidden width $n_{\mathrm{h}}$ acting on
$\mathbf{P}\Xi \in \mathbb{R}^{(N+1) \times 3}$ and $\mathbf{P}\mathbf{s} \in \mathbb{R}^{N+1}$
(`NN_FPN.tex` Section 4.1.2, lines 807–820). -/
@[ext]
structure SingleHiddenReLUParams (N n_h : ℕ) where
  /-- First-layer weights multiplying the preprocessed operator feature matrix $\mathbf{P}\Xi$. -/
  w1Feat : Fin n_h → Fin (N + 1) → Fin 3 → ℝ
  /-- First-layer weights multiplying the preprocessed source vector $\mathbf{P}\mathbf{s}$. -/
  w1Src : Fin n_h → Fin (N + 1) → ℝ
  /-- Hidden-layer bias vector $\bm{b}^{(1)} \in \mathbb{R}^{n_{\mathrm{h}}}$. -/
  b1 : Fin n_h → ℝ
  /-- Output-layer weight vector $\bm{W}^{(2)} \in \mathbb{R}^{1 \times n_{\mathrm{h}}}$. -/
  w2 : Fin n_h → ℝ
  /-- Output-layer scalar bias $b^{(2)} \in \mathbb{R}$. -/
  b2 : ℝ

/-- Single-hidden-layer feed-forward network with ReLU activations on both the hidden layer and
scalar output (`NN_FPN.tex` Section 4.1.2, lines 807–820). -/
def singleHiddenReLUNet (N n_h : ℕ) (PΞ : Matrix (Fin (N + 1)) (Fin 3) ℝ)
    (Ps : Fin (N + 1) → ℝ) (w : SingleHiddenReLUParams N n_h) : ℝ :=
  relu ((∑ k : Fin n_h, w.w2 k * relu
    ((∑ ℓ : Fin (N + 1), ∑ col : Fin 3, w.w1Feat k ℓ col * PΞ ℓ col) +
      (∑ ℓ : Fin (N + 1), w.w1Src k ℓ * Ps ℓ) + w.b1 k)) + w.b2)

lemma singleHiddenReLUNet_def (N n_h : ℕ) (PΞ : Matrix (Fin (N + 1)) (Fin 3) ℝ)
    (Ps : Fin (N + 1) → ℝ) (w : SingleHiddenReLUParams N n_h) :
    singleHiddenReLUNet N n_h PΞ Ps w = relu ((∑ k : Fin n_h, w.w2 k * relu
      ((∑ ℓ : Fin (N + 1), ∑ col : Fin 3, w.w1Feat k ℓ col * PΞ ℓ col) +
        (∑ ℓ : Fin (N + 1), w.w1Src k ℓ * Ps ℓ) + w.b1 k)) + w.b2) := by rfl

/-- Non-negativity of `singleHiddenReLUNet` (`NN_FPN.tex` lines 682 and 808). -/
theorem singleHiddenReLUNet_nonneg (N n_h : ℕ) (PΞ : Matrix (Fin (N + 1)) (Fin 3) ℝ)
    (Ps : Fin (N + 1) → ℝ) (w : SingleHiddenReLUParams N n_h) :
    0 ≤ singleHiddenReLUNet N n_h PΞ Ps w := relu_nonneg _

/-- Rotational invariance of the preprocessed single-hidden-layer ReLU filter ansatz. -/
theorem singleHiddenReLUNet_satisfiesFilterRotInvariance (N n_h : ℕ) (X : Set Space3)
    (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ) (w : SingleHiddenReLUParams N n_h) :
    SatisfiesFilterRotInvariance N X σ_a σ_s g
      (preprocessedAnsatz N (singleHiddenReLUNet N n_h)) w :=
  preprocessedAnsatz_satisfiesFilterRotInvariance N X σ_a σ_s g (singleHiddenReLUNet N n_h) w

/-- Explicit $90^\circ$ rotation matrix about the $x_2$-axis in $\mathrm{O}(3)$. -/
def rotZ90 : Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of fun i j ↦ match i, j with | 0, 1 => -1 | 1, 0 => 1 | 2, 2 => 1 | _, _ => 0,
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr <| by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Function.swap]⟩

/-- The $90^\circ$ rotation `rotZ90` is not the identity matrix. -/
theorem rotZ90_ne_one : rotZ90 ≠ 1 := fun h ↦ by
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  simp [rotZ90] at h00

private lemma integral_sphere_coord_zero :
    (∫ ω : Sphere2, (ω : Space3) 0 ∂sphereSurfaceMeasure) = 0 := by
  let negO : Matrix.orthogonalGroup (Fin 3) ℝ :=
    ⟨-1, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (by simp)⟩
  have hinv := integral_orthSphere_eq negO (fun ω : Sphere2 ↦ (ω : Space3) 0)
  have hneg (ω : Sphere2) : (orthSphere negO ω : Space3) 0 = -((ω : Space3) 0) := by
    rw [coe_orthSphere, orthAct_coord]
    simp [negO, Matrix.neg_mulVec, Matrix.one_mulVec]
  simp_rw [hneg] at hinv; rw [integral_neg] at hinv; linarith

/-- Non-degenerate intended-domain witness for `SatisfiesRTE` on $\mathbb{R}^3$ with positive
cross-sections and isotropic scattering, featuring $\psi \ne 0$, $\nabla_{\bm{x}} \psi \ne 0$,
and $\mathcal{Q}\psi \ne 0$. -/
theorem exists_nondegenerate_satisfiesRTE :
    ∃ (σ_a σ_s : Space3 → ℝ) (S ψ : Space3 → Sphere2 → ℝ → ℝ) (ω₀ : Sphere2),
      (∀ x : Space3, 0 < σ_a x ∧ 0 < σ_s x) ∧
      SatisfiesRTE Set.univ σ_a σ_s isotropicKernel S ψ ∧
      ψ 0 ω₀ 1 ≠ 0 ∧
      fderiv ℝ (fun y ↦ ψ y ω₀ 1) 0 ≠ 0 ∧
      scatteringOp isotropicKernel (fun ω' ↦ ψ 0 ω' 1) ω₀ ≠ 0 := by
  let e₀ : Sphere2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let pr₀ : Space3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let σ_a : Space3 → ℝ := fun _ ↦ 1
  let σ_s : Space3 → ℝ := fun _ ↦ 1
  let ψ : Space3 → Sphere2 → ℝ → ℝ := fun x ω t ↦ (x 0 + t) * (ω : Space3) 0
  let S : Space3 → Sphere2 → ℝ → ℝ :=
    fun x ω t ↦ (ω : Space3) 0 + ((ω : Space3) 0) ^ 2 + 2 * ((x 0 + t) * (ω : Space3) 0)
  have he₀ : (e₀ : Space3) 0 = 1 := by simp [e₀]
  have hpr₀ (y : Space3) : pr₀ y = y 0 := rfl
  have hQ (x : Space3) (ω : Sphere2) (t : ℝ) :
      scatteringOp isotropicKernel (fun ω' ↦ ψ x ω' t) ω = ψ x ω t := by
    rw [scatteringOp_apply, show (fun ω' : Sphere2 ↦
        isotropicKernel ⟪(ω : Space3), (ω' : Space3)⟫ * ψ x ω' t) =
        fun ω' : Sphere2 ↦ ((1 / (4 * π)) * (x 0 + t)) * (ω' : Space3) 0 by ext ω'; simp [ψ]; ring,
      integral_const_mul, integral_sphere_coord_zero, mul_zero, sub_zero]
  have hfderiv (x : Space3) (ω : Sphere2) (t : ℝ) :
      HasFDerivAt (fun y : Space3 ↦ ψ y ω t) ((ω : Space3) 0 • pr₀) x := by
    have hp : HasFDerivAt (fun y : Space3 ↦ y 0 + t) pr₀ x := by
      have hp0 : HasFDerivAt (fun y : Space3 ↦ pr₀ y + t) (pr₀ + 0) x :=
        (pr₀.hasFDerivAt (x := x)).add (hasFDerivAt_const t x)
      simpa [hpr₀] using hp0
    exact (hp.mul_const ((ω : Space3) 0)).congr_fderiv (by ext h; simp)
  refine ⟨σ_a, σ_s, S, ψ, e₀, fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩, ?_, by simp [ψ, he₀], ?_, ?_⟩
  · rw [satisfiesRTE_def]
    intro x _ ω t _
    have hdt : HasDerivAt (fun τ : ℝ ↦ ψ x ω τ) ((ω : Space3) 0) t := by
      simpa using ((hasDerivAt_const t (x 0)).add (hasDerivAt_id t)).mul_const ((ω : Space3) 0)
    have hint : Integrable (fun ω' : Sphere2 ↦
        isotropicKernel ⟪(ω : Space3), (ω' : Space3)⟫ * ψ x ω' t) sphereSurfaceMeasure := by
      have hc : Continuous (fun ω' : Sphere2 ↦
          isotropicKernel ⟪(ω : Space3), (ω' : Space3)⟫ * ψ x ω' t) := by
        have hc0 : Continuous (fun ω' : Sphere2 ↦ (ω' : Space3) 0) :=
          pr₀.continuous.comp continuous_subtype_val
        simp only [isotropicKernel_apply, ψ]; fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine ⟨hdt.differentiableAt, (hfderiv x ω t).differentiableAt, hint, ?_⟩
    rw [hdt.deriv, (hfderiv x ω t).fderiv, hQ]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hpr₀, σ_a, σ_s, ψ, S]
    ring
  · intro h0
    have happ := congrArg (fun L : Space3 →L[ℝ] ℝ ↦ L (e₀ : Space3)) h0
    rw [(hfderiv 0 e₀ 1).fderiv] at happ
    simp [hpr₀, he₀] at happ
  · rw [hQ]; simp [ψ, he₀]

private lemma harmonicRotBlock_zero_apply (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (m m' : HarmonicOrder 0) : harmonicRotBlock 0 O m m' = 1 := by
  rw [harmonicOrder_zero_eq m, harmonicOrder_zero_eq m', harmonicRotBlock_apply,
    angularIntegral_apply]
  have hconst : (fun ω : Sphere2 ↦
      harmonicVecDeg 0 ω ⟨0, by simp⟩ * harmonicVecDeg 0 (orthSphere O ω) ⟨0, by simp⟩) =
      fun _ ↦ (1 / Real.sqrt (4 * π)) * (1 / Real.sqrt (4 * π)) := by
    ext ω; simp [harmonicVecDeg_apply, realSphereHarmonic_zero_zero]
  rw [hconst, integral_const, smul_eq_mul, MvPolynomial.toSphere_volume_fin_three_real_univ]
  have hpos : (0 : ℝ) < 4 * π := by positivity
  field_simp [(Real.sqrt_pos.mpr hpos).ne']
  rw [Real.sq_sqrt hpos.le]

/-- Non-degenerate intended-domain joint witness for the degree-$N = 1$ ($n = 4$ modes)
data-driven $FP_1$ equations on $\mathbb{R}^3$ with `expFilter 4`, `isotropicKernel`, positive
cross-sections, and `preprocessedAnsatz 1 (singleHiddenReLUNet 1 2)`, exhibiting simultaneously:
(1) `SatisfiesDataDrivenFPN` and its rotated counterpart under `rotZ90`,
(2) an active, non-constant nonlinear neural filter term
$\sigma_f(\bm{x}, t) \mathbf{F} \mathbf{u}(\bm{x}, t) \ne 0$ with
$\sigma_f(0, 1) \ne \sigma_f(\bm{e}_0, 1)$, and
(3) nontrivial moment rotation $\mathcal{W}_{O_{90}} \mathbf{u} \ne \mathbf{u}$. -/
theorem exists_nondegenerate_satisfiesDataDrivenFPN_degOne :
    ∃ (σ_a σ_s : Space3 → ℝ) (w : SingleHiddenReLUParams 1 2)
      (s u : Space3 → ℝ → (HarmonicIndex 1 → ℝ)),
      (∀ x : Space3, 0 < σ_a x ∧ 0 < σ_s x) ∧
      SatisfiesDataDrivenFPN 1 Set.univ σ_a σ_s isotropicKernel (expFilter 4)
        (preprocessedAnsatz 1 (singleHiddenReLUNet 1 2)) w s u ∧
      SatisfiesDataDrivenFPN 1 Set.univ (rotSpatial rotZ90 σ_a) (rotSpatial rotZ90 σ_s)
        isotropicKernel (expFilter 4) (preprocessedAnsatz 1 (singleHiddenReLUNet 1 2)) w
        (momentRotOpTime 1 rotZ90 s) (momentRotOpTime 1 rotZ90 u) ∧
      preprocessedAnsatz 1 (singleHiddenReLUNet 1 2)
        (featureMatrix 1 σ_a σ_s isotropicKernel (fun y ↦ u y 1) 0) (s 0 1) w •
          (filterMatrix 1 (expFilter 4) *ᵥ u 0 1) ≠ 0 ∧
      preprocessedAnsatz 1 (singleHiddenReLUNet 1 2)
        (featureMatrix 1 σ_a σ_s isotropicKernel (fun y ↦ u y 1) 0) (s 0 1) w ≠
        preprocessedAnsatz 1 (singleHiddenReLUNet 1 2)
          (featureMatrix 1 σ_a σ_s isotropicKernel (fun y ↦ u y 1) (EuclideanSpace.single 0 1))
          (s (EuclideanSpace.single 0 1) 1) w ∧
      momentRotOpTime 1 rotZ90 u ≠ u := by
  let idx₀ : HarmonicIndex 1 := harmonicIndexZero 1
  let idx₁ : HarmonicIndex 1 := ⟨1, ⟨0, by simp⟩⟩
  let σ_a : Space3 → ℝ := fun _ ↦ 1
  let σ_s : Space3 → ℝ := fun _ ↦ 1
  let w : SingleHiddenReLUParams 1 2 :=
    { w1Feat := fun k ℓ col ↦
        if k = 0 ∧ ℓ = 1 ∧ col = 1 then 1 else if k = 1 ∧ ℓ = 0 ∧ col = 1 then 1 else 0
      w1Src := fun _ _ ↦ 0, b1 := fun _ ↦ 1, w2 := fun _ ↦ 1, b2 := 1 }
  let u : Space3 → ℝ → (HarmonicIndex 1 → ℝ) := fun x t idx ↦
    if idx = idx₀ then x 0 + t else if idx = idx₁ then x 0 + t + 1 else 0
  let σfVal : Space3 → ℝ → ℝ := fun x t ↦
    preprocessedAnsatz 1 (singleHiddenReLUNet 1 2)
      (featureMatrix 1 σ_a σ_s isotropicKernel (fun y ↦ u y t) x) 0 w
  let s : Space3 → ℝ → (HarmonicIndex 1 → ℝ) := fun x t ↦
    (fun idx ↦ deriv (fun τ ↦ u x τ idx) t) +
      transportOp 1 σ_a σ_s isotropicKernel (fun y ↦ u y t) x +
      σfVal x t • (filterMatrix 1 (expFilter 4) *ᵥ u x t)
  have hz0 : (⟨0, ⟨0, by simp⟩⟩ : HarmonicIndex 1) = idx₀ := harmonicIndex_zero_zero_eq 1
  have hidx_ne : idx₁ ≠ idx₀ := fun h ↦ by
    have := congrArg Sigma.fst h; simp [idx₀, idx₁] at this
  have hnet_indep (Ξ : Matrix (HarmonicIndex 1) (Fin 3) ℝ) (s₁ s₂ : HarmonicIndex 1 → ℝ) :
      preprocessedAnsatz 1 (singleHiddenReLUNet 1 2) Ξ s₁ w =
        preprocessedAnsatz 1 (singleHiddenReLUNet 1 2) Ξ s₂ w := by
    simp [preprocessedAnsatz_apply, singleHiddenReLUNet_def, w]
  have hσf_eval (x : Space3) (t : ℝ) (h0 : 0 ≤ x 0 + t) :
      preprocessedAnsatz 1 (singleHiddenReLUNet 1 2)
        (featureMatrix 1 σ_a σ_s isotropicKernel (fun y ↦ u y t) x) (s x t) w =
      4 * (x 0 + t) + 5 := by
    rw [hnet_indep _ (s x t) 0]
    set PΞ := filterPreprocessorMatrix 1
      (featureMatrix 1 σ_a σ_s isotropicKernel (fun y ↦ u y t) x)
    have hP0 : PΞ 0 1 = 2 * (x 0 + t) := by
      dsimp only [PΞ]
      rw [(filterPreprocessorMatrix_featureMatrix_eq 1 σ_a σ_s isotropicKernel
        (fun y ↦ u y t) x (by norm_num [σ_a, σ_s]) (by norm_num [σ_s]) 0).2.1]
      have hu0 : filterPreprocessor 1 (u x t) 0 = x 0 + t := by
        have hsub : (Finset.univ : Finset (HarmonicOrder (0 : Fin 2).1)) = {⟨0, by simp⟩} :=
          univ_harmonicOrder_zero
        rw [filterPreprocessor_apply, hsub, Finset.sum_singleton, hz0]
        have hval : u x t idx₀ = x 0 + t := by simp [u]
        rw [hval, Real.sqrt_sq h0]
      rw [hu0]; norm_num [σ_a, σ_s]
    have hP1 : PΞ 1 1 = 2 * (x 0 + t + 1) := by
      dsimp only [PΞ]
      rw [(filterPreprocessorMatrix_featureMatrix_eq 1 σ_a σ_s isotropicKernel
        (fun y ↦ u y t) x (by norm_num [σ_a, σ_s]) (by norm_num [σ_s]) 1).2.1]
      have hu1 : filterPreprocessor 1 (u x t) 1 = x 0 + t + 1 := by
        rw [filterPreprocessor_apply, Finset.sum_eq_single ⟨0, by simp⟩]
        · have hval : u x t ⟨1, ⟨0, by simp⟩⟩ = x 0 + t + 1 := by simp [u, idx₁, hidx_ne]
          rw [hval, Real.sqrt_sq (by linarith)]
        · intro m _ hm
          have hne0 : (⟨1, m⟩ : HarmonicIndex 1) ≠ idx₀ := fun he ↦ by
            have := congrArg Sigma.fst he; simp [idx₀] at this
          have hne1 : (⟨1, m⟩ : HarmonicIndex 1) ≠ idx₁ := fun he ↦
            hm (eq_of_heq (Sigma.ext_iff.mp he).2)
          simp [u, hne0, hne1]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      rw [hu1]; norm_num [σ_a, σ_s]
    rw [preprocessedAnsatz_apply, singleHiddenReLUNet_def]
    have hsum_net : (∑ k : Fin 2, w.w2 k * relu
        ((∑ ℓ : Fin 2, ∑ col : Fin 3, w.w1Feat k ℓ col * PΞ ℓ col) +
          (∑ ℓ : Fin 2, w.w1Src k ℓ * filterPreprocessor 1 0 ℓ) + w.b1 k)) + w.b2 =
        relu (PΞ 1 1 + 1) + relu (PΞ 0 1 + 1) + 1 := by
      simp [Fin.sum_univ_two, Fin.sum_univ_three, w]
    have hr1 : relu (PΞ 1 1 + 1) = 2 * (x 0 + t + 1) + 1 := by
      rw [hP1, relu_apply, max_eq_left (by linarith)]
    have hr0 : relu (PΞ 0 1 + 1) = 2 * (x 0 + t) + 1 := by
      rw [hP0, relu_apply, max_eq_left (by linarith)]
    rw [hsum_net, hr1, hr0, relu_apply, max_eq_left (by linarith)]
    ring
  have hfpn : SatisfiesDataDrivenFPN 1 Set.univ σ_a σ_s isotropicKernel (expFilter 4)
      (preprocessedAnsatz 1 (singleHiddenReLUNet 1 2)) w s u := by
    rw [satisfiesDataDrivenFPN_def, satisfiesFPN_def]
    intro x _ t _
    refine ⟨fun idx ↦ ?_, ?_, by rw [hnet_indep _ (s x t) 0]⟩
    · dsimp only [u]; split_ifs <;> fun_prop
    · rw [differentiableAt_pi]; intro idx
      have hp0 : DifferentiableAt ℝ (fun y : Space3 ↦ y 0) x :=
        (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).differentiableAt
      dsimp only [u]; split_ifs <;> fun_prop
  have hrot_fpn : SatisfiesDataDrivenFPN 1 Set.univ (rotSpatial rotZ90 σ_a)
      (rotSpatial rotZ90 σ_s) isotropicKernel (expFilter 4)
      (preprocessedAnsatz 1 (singleHiddenReLUNet 1 2)) w
      (momentRotOpTime 1 rotZ90 s) (momentRotOpTime 1 rotZ90 u) :=
    (satisfiesDataDrivenFPN_preprocessedAnsatz_forall_rot_iff 1 Set.univ σ_a σ_s
      isotropicKernel (expFilter 4) (singleHiddenReLUNet 1 2) w s u).mp hfpn rotZ90
  refine ⟨σ_a, σ_s, w, s, u, fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩, hfpn, hrot_fpn, ?_, ?_, ?_⟩
  · intro hzero
    have happ := congrFun hzero idx₁
    rw [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hσf_eval 0 1 (by simp)] at happ
    have hf1 : (filterMatrix 1 (expFilter 4) *ᵥ u 0 1) idx₁ = 1 / 8 := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single idx₁]
      · rw [filterMatrix_expFilter_apply]; simp [u, idx₁, hidx_ne]; norm_num
      · intro j _ hj; rw [filterMatrix_expFilter_apply]; simp [Ne.symm hj]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    rw [hf1] at happ; norm_num at happ
  · rw [hσf_eval 0 1 (by simp), hσf_eval (EuclideanSpace.single 0 1) 1 (by simp)]; simp
  · intro heq
    let e₀ : Space3 := EuclideanSpace.single 0 1
    have happ := congrFun (congrFun (congrFun heq e₀) 1) idx₀
    rw [momentRotOpTime_eq_harmonicRotMatrix_mulVec, ← hz0, harmonicRotMatrix_mulVec_apply] at happ
    have hsub : (Finset.univ : Finset (HarmonicOrder (0 : Fin 2).1)) = {⟨0, by simp⟩} :=
      univ_harmonicOrder_zero
    simp only [Matrix.mulVec, dotProduct, hsub, Finset.sum_singleton, Fin.val_zero] at happ
    rw [harmonicRotBlock_zero_apply, one_mul, hz0] at happ
    have hx0 : (orthAct rotZ90 e₀) 0 = 0 := by
      rw [orthAct_coord]; simp [rotZ90, e₀, Matrix.mulVec, dotProduct]
    have he0 : e₀ 0 = 1 := by simp [e₀]
    simp [u, idx₀, hx0, he0] at happ

end Papers.arxiv_2510_05452
