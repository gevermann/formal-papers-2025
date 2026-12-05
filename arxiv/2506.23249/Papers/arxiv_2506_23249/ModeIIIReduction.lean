/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "An \textsf{AT1} phase-field framework for quasi-static anti-plane shear fracture: Unifying
   $\xi$-based adaptivity and nonlinear strain energy density function", arXiv:2506.23249 (v1),
   https://arxiv.org/abs/2506.23249. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23249.ConstitutiveLaw

import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Anti-Plane Shear (Mode-III) Reduction and Constitutive Modulus Analysis

Formalization of Section 2.2 (`\eqref{eq:disp_vector}`–`\eqref{pde:mech}`, Remark
`\label{EqLimit}`) of Fernando and Mallikarjunaiah (`arXiv:2506.23249v1`,
`P2-MPF-SMM.tex`), including the weak Mode-III strain-compatibility
PDE derivation and the asymptotic and monotonicity analysis of `\Psi_1`.

## Main declarations

- **Anti-plane shear reduction and constitutive modulus**: `antiplaneDisp`,
  `antiplaneShearStress`, `cylinderOpen`, `isEquilibriumStress_antiplaneShearStress`, `psi1`,
  `psi1_beta_zero_smul_hookeStress`, `mul_psi1_le`, `isStrainLimiting_psi1`,
  `IsModeIIIWeakSolution`, `integrable_modeIII_flux_inner`,
  `integral_rotGrad_inner_eq_zero`, `isModeIIIWeakSolution_of_strain_compatibility`,
  `isModeIIIWeakSolution_beta_zero_iff`, `exists_nonconst_isModeIIIWeakSolution_unitSquareOpen`.
- **Asymptotic and monotonicity analysis**: `tendsto_mul_psi1_atTop_zero`,
  `not_tendsto_mul_psi1_inv_two_mu_beta`, `not_strictMonoOn_mul_psi1_one`,
  `not_strictMonoOn_mul_psi1`, `psi1Repaired`, `strictMonoOn_mul_psi1Repaired`,
  `tendsto_mul_psi1Repaired_atTop`, `mul_psi1Repaired_le`, `isStrainLimiting_psi1Repaired`.

## Source correspondence

Read against `P2-MPF-SMM.tex`:
- `\label{eq:disp_vector}`–`\label{pde:mech}`: `antiplaneDisp`, `antiplaneShearStress`,
  `isEquilibriumStress_antiplaneShearStress`, `psi1`, `psi1_beta_zero_smul_hookeStress`,
  `isStrainLimiting_psi1`, `IsModeIIIWeakSolution`, `integral_rotGrad_inner_eq_zero`,
  `isModeIIIWeakSolution_of_strain_compatibility`, `isModeIIIWeakSolution_beta_zero_iff`.
- `\label{EqLimit}`: `tendsto_mul_psi1_atTop_zero`, `not_tendsto_mul_psi1_inv_two_mu_beta`,
  `not_strictMonoOn_mul_psi1`, `psi1Repaired`, `strictMonoOn_mul_psi1Repaired`,
  `tendsto_mul_psi1Repaired_atTop`.
-/

namespace Papers.arxiv_2506_23249

@[expose] public section

open MeasureTheory Set TopologicalSpace Filter
open scoped Distributions ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### Section 3: Anti-Plane Shear (Mode-III) and Constitutive Modulus -/

section AntiplaneShear

/-- Anti-plane displacement field `(0, 0, u(x₁, x₂))` in `ℝ³`. -/
def antiplaneDisp (u : PlanarE2 → ℝ) (x : PlanarE2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, u x]

/-- Defining formula for `antiplaneDisp`. -/
theorem antiplaneDisp_def (u : PlanarE2 → ℝ) (x : PlanarE2) :
    antiplaneDisp u x = WithLp.toLp 2 ![0, 0, u x] := rfl

@[simp, grind =]
theorem antiplaneDisp_apply_zero (u : PlanarE2 → ℝ) (x : PlanarE2) : antiplaneDisp u x 0 = 0 := rfl

@[simp, grind =]
theorem antiplaneDisp_apply_one (u : PlanarE2 → ℝ) (x : PlanarE2) : antiplaneDisp u x 1 = 0 := rfl

@[simp, grind =]
theorem antiplaneDisp_apply_two (u : PlanarE2 → ℝ) (x : PlanarE2) : antiplaneDisp u x 2 = u x := rfl

/-- Euclidean norm of `antiplaneDisp u x` equals `|u x|`. -/
theorem norm_antiplaneDisp (u : PlanarE2 → ℝ) (x : PlanarE2) : ‖antiplaneDisp u x‖ = |u x| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [Real.sqrt_sq_eq_abs]

/-- Anti-plane shear stress matrix constructed from a planar gradient `g = (g₀, g₁)`:
`T₁₃ = T₃₁ = g₁`, `T₂₃ = T₃₂ = -g₀`, and all other entries `0`. -/
def antiplaneShearStress (g : PlanarE2) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
  match i, j with | 0, 2 => g 1 | 2, 0 => g 1 | 1, 2 => -g 0 | 2, 1 => -g 0 | _, _ => 0

/-- Defining formula for `antiplaneShearStress`. -/
theorem antiplaneShearStress_def (g : PlanarE2) : antiplaneShearStress g = Matrix.of fun i j ↦
    match i, j with | 0, 2 => g 1 | 2, 0 => g 1 | 1, 2 => -g 0 | 2, 1 => -g 0 | _, _ => 0 := rfl

@[simp, grind =]
theorem antiplaneShearStress_zero_two (g : PlanarE2) : antiplaneShearStress g 0 2 = g 1 := rfl
@[simp, grind =]
theorem antiplaneShearStress_two_zero (g : PlanarE2) : antiplaneShearStress g 2 0 = g 1 := rfl
@[simp, grind =]
theorem antiplaneShearStress_one_two (g : PlanarE2) : antiplaneShearStress g 1 2 = -g 0 := rfl
@[simp, grind =]
theorem antiplaneShearStress_two_one (g : PlanarE2) : antiplaneShearStress g 2 1 = -g 0 := rfl

/-- The anti-plane shear stress tensor is symmetric. -/
theorem isSymm_antiplaneShearStress (g : PlanarE2) : (antiplaneShearStress g).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The anti-plane shear stress tensor is traceless. -/
theorem trace_antiplaneShearStress (g : PlanarE2) : (antiplaneShearStress g).trace = 0 := by
  simp [Matrix.trace, antiplaneShearStress_def]

/-- Squared Frobenius norm of `antiplaneShearStress g` is `2 * ‖g‖ ^ 2`. -/
theorem frobInner_antiplaneShearStress_self (g : PlanarE2) :
    frobInner (antiplaneShearStress g) (antiplaneShearStress g) = 2 * ‖g‖ ^ 2 := by
  rw [frobInner_eq_sum_mul, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, antiplaneShearStress_def, Matrix.of_apply]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]; ring

/-- Frobenius norm of `antiplaneShearStress g` is `√2 * ‖g‖`. -/
theorem frobNorm_antiplaneShearStress (g : PlanarE2) :
    frobNorm (antiplaneShearStress g) = Real.sqrt 2 * ‖g‖ := by
  rw [frobNorm_def, frobInner_antiplaneShearStress_self, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (norm_nonneg g)]

/-- Projection from `ℝ³` to the planar coordinates `PlanarE2`. -/
noncomputable def planarProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] PlanarE2 where
  toFun x := WithLp.toLp 2 ![x 0, x 1]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)

/-- Cylinder `Ω × ℝ` inside `ℝ³` over a planar open domain `Ω`. -/
noncomputable def cylinderOpen (Ω : Opens PlanarE2) : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨planarProj ⁻¹' (Ω : Set PlanarE2), Ω.isOpen.preimage planarProj.continuous⟩

/-- Defining formula for `cylinderOpen`. -/
theorem cylinderOpen_def (Ω : Opens PlanarE2) :
    (cylinderOpen Ω : Set (EuclideanSpace ℝ (Fin 3))) = planarProj ⁻¹' (Ω : Set PlanarE2) := rfl

@[simp, grind =]
theorem mem_cylinderOpen_iff {Ω : Opens PlanarE2} (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ cylinderOpen Ω ↔ planarProj x ∈ Ω := Iff.rfl

private lemma integral_antiplaneShear_grad_eq_zero {Ω : Opens PlanarE2} (Φ : H1Space Ω)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set PlanarE2),
      (TauCeti.W1p.gradient Φ x 1 * fderiv ℝ (φ : PlanarE2 → ℝ) x (PiLp.single 2 0 (1 : ℝ)) -
        TauCeti.W1p.gradient Φ x 0 *
          fderiv ℝ (φ : PlanarE2 → ℝ) x (PiLp.single 2 1 (1 : ℝ))) = 0 := by
  let e₀ : PlanarE2 := PiLp.single 2 0 (1 : ℝ)
  let e₁ : PlanarE2 := PiLp.single 2 1 (1 : ℝ)
  have hw := (TauCeti.mem_w1pSubmodule_iff (Φ : TauCeti.Sobolev1JetLp volume Ω 2)).1 Φ.2
  have h1 := hw (TestFunction.lineDerivCLM ℝ e₀ φ : 𝓓(Ω, ℝ)) e₁
  have h2 := hw (TestFunction.lineDerivCLM ℝ e₁ φ : 𝓓(Ω, ℝ)) e₀
  have hcand (x v : PlanarE2) :
      TauCeti.Sobolev1JetLp.candidateWeakFDeriv (Φ : TauCeti.Sobolev1JetLp volume Ω 2) x v =
        ⟪v, TauCeti.W1p.gradient Φ x⟫_ℝ := by
    rw [TauCeti.Sobolev1JetLp.candidateWeakFDeriv_apply, TauCeti.W1p.gradient_coe]
  have hge0 (x : PlanarE2) : ⟪e₀, TauCeti.W1p.gradient Φ x⟫_ℝ = TauCeti.W1p.gradient Φ x 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀]
  have hge1 (x : PlanarE2) : ⟪e₁, TauCeti.W1p.gradient Φ x⟫_ℝ = TauCeti.W1p.gradient Φ x 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁]
  have hcomm (x : PlanarE2) :
      lineDeriv ℝ ((TestFunction.lineDerivCLM ℝ e₀ φ : 𝓓(Ω, ℝ)) : PlanarE2 → ℝ) x e₁ =
        lineDeriv ℝ ((TestFunction.lineDerivCLM ℝ e₁ φ : 𝓓(Ω, ℝ)) : PlanarE2 → ℝ) x e₀ := by
    have hraw := TestFunction.lineDeriv_lineDerivOp_comm φ e₀ e₁ x
    rwa [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
      TestFunction.lineDerivOp_eq_lineDerivCLM ℝ] at hraw
  have he (v x : PlanarE2) : ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) : PlanarE2 → ℝ) x =
      fderiv ℝ (φ : PlanarE2 → ℝ) x v := by
    rw [TestFunction.coe_lineDerivCLM]
    exact (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  have ha (ψ : 𝓓(Ω, ℝ)) (v : PlanarE2) :
      Integrable (fun x ↦ lineDeriv ℝ (ψ : PlanarE2 → ℝ) x v *
        TauCeti.Sobolev1JetLp.value (Φ : TauCeti.Sobolev1JetLp volume Ω 2) x +
        (ψ : PlanarE2 → ℝ) x *
          TauCeti.Sobolev1JetLp.candidateWeakFDeriv (Φ : TauCeti.Sobolev1JetLp volume Ω 2) x v)
        (volume.restrict (Ω : Set PlanarE2)) := by
    have hd : MemLp (fun x ↦ lineDeriv ℝ (ψ : PlanarE2 → ℝ) x v) 2
        (volume.restrict (Ω : Set PlanarE2)) := by
      have hm := TauCeti.memLp_testFunction (mu := volume) (2 : ENNReal)
        (TestFunction.lineDerivCLM ℝ v ψ : 𝓓(Ω, ℝ))
      rwa [show ((TestFunction.lineDerivCLM ℝ v ψ : 𝓓(Ω, ℝ)) : PlanarE2 → ℝ) =
        fun x ↦ lineDeriv ℝ (ψ : PlanarE2 → ℝ) x v from
        funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top] at hm
    have hcd : MemLp (fun x ↦ TauCeti.Sobolev1JetLp.candidateWeakFDeriv
        (Φ : TauCeti.Sobolev1JetLp volume Ω 2) x v) 2
        (volume.restrict (Ω : Set PlanarE2)) := by
      simp_rw [TauCeti.Sobolev1JetLp.candidateWeakFDeriv_apply]; exact (Lp.memLp _).const_inner v
    exact (hd.integrable_mul (Lp.memLp _)).add
      ((TauCeti.memLp_testFunction (mu := volume) (2 : ENNReal) ψ).integrable_mul hcd)
  have hzero : ∫ x in (Ω : Set PlanarE2),
      ((lineDeriv ℝ ((TestFunction.lineDerivCLM ℝ e₀ φ : 𝓓(Ω, ℝ)) : PlanarE2 → ℝ) x e₁ *
          TauCeti.Sobolev1JetLp.value (Φ : TauCeti.Sobolev1JetLp volume Ω 2) x +
        ((TestFunction.lineDerivCLM ℝ e₀ φ : 𝓓(Ω, ℝ)) : PlanarE2 → ℝ) x *
          TauCeti.Sobolev1JetLp.candidateWeakFDeriv (Φ : TauCeti.Sobolev1JetLp volume Ω 2) x e₁) -
      (lineDeriv ℝ ((TestFunction.lineDerivCLM ℝ e₁ φ : 𝓓(Ω, ℝ)) : PlanarE2 → ℝ) x e₀ *
          TauCeti.Sobolev1JetLp.value (Φ : TauCeti.Sobolev1JetLp volume Ω 2) x +
        ((TestFunction.lineDerivCLM ℝ e₁ φ : 𝓓(Ω, ℝ)) : PlanarE2 → ℝ) x *
          TauCeti.Sobolev1JetLp.candidateWeakFDeriv
            (Φ : TauCeti.Sobolev1JetLp volume Ω 2) x e₀)) = 0 := by
    rw [integral_sub (ha _ _) (ha _ _), h1, h2, sub_zero]
  refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).symm.trans hzero
  rw [hcomm x, hcand x e₁, hcand x e₀, hge1 x, hge0 x, he e₀ x, he e₁ x]; ring

private noncomputable def e3LinearIso :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] WithLp 2 (PlanarE2 × ℝ) where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 ![x 0, x 1], x 2)
  invFun p := WithLp.toLp 2 ![(WithLp.ofLp p).1 0, (WithLp.ofLp p).1 1, (WithLp.ofLp p).2]
  map_add' _ _ := by
    apply (WithLp.equiv 2 (PlanarE2 × ℝ)).injective
    apply Prod.ext <;> [ext i; skip] <;> [fin_cases i; skip] <;> simp
  map_smul' _ _ := by
    apply (WithLp.equiv 2 (PlanarE2 × ℝ)).injective
    apply Prod.ext <;> [ext i; skip] <;> [fin_cases i; skip] <;> simp
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := by
    apply (WithLp.equiv 2 (PlanarE2 × ℝ)).injective
    apply Prod.ext <;> [ext i; skip] <;> [fin_cases i; skip] <;> simp
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg x)).1 (by
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs])

private noncomputable def e3MeasEquiv : EuclideanSpace ℝ (Fin 3) ≃ᵐ PlanarE2 × ℝ :=
  e3LinearIso.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (PlanarE2 × ℝ)).symm

private lemma measurePreserving_e3MeasEquiv :
    MeasurePreserving e3MeasEquiv volume (volume : Measure (PlanarE2 × ℝ)) :=
  e3LinearIso.measurePreserving.trans (WithLp.volume_preserving_ofLp PlanarE2 ℝ)

private lemma e3MeasEquiv_symm_apply (x₂ : PlanarE2) (t : ℝ) :
    e3MeasEquiv.symm (x₂, t) = WithLp.toLp 2 ![x₂ 0, x₂ 1, t] := by
  simp [e3MeasEquiv, e3LinearIso]; rfl

private lemma continuous_e3MeasEquiv_symm : Continuous e3MeasEquiv.symm := by
  have heq : (e3MeasEquiv.symm : PlanarE2 × ℝ → EuclideanSpace ℝ (Fin 3)) =
      fun p ↦ WithLp.toLp 2 ![p.1 0, p.1 1, p.2] := by
    ext ⟨x₂, t⟩ i; rw [e3MeasEquiv_symm_apply]
  rw [heq]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_fst
    · exact continuous_snd)

private lemma planarProj_e3MeasEquiv_symm (x₂ : PlanarE2) (t : ℝ) :
    planarProj (e3MeasEquiv.symm (x₂, t)) = x₂ := by
  ext i; fin_cases i <;> simp [planarProj, e3MeasEquiv_symm_apply]

private lemma integrable_planarGrad_mul_testDeriv {Ω : Opens PlanarE2} (Φ : H1Space Ω)
    (ψ : 𝓓(cylinderOpen Ω, EuclideanSpace ℝ (Fin 3))) (k : Fin 2) (i : Fin 3)
    (v : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun x ↦ TauCeti.W1p.gradient Φ (planarProj x) k *
      (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x v).ofLp i)
      volume := by
  let h : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x v).ofLp i
  have hcont : Continuous h := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hsupp : HasCompactSupport h := (ψ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v).comp_left
    (g := fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp i) rfl
  have htsub : tsupport h ⊆ tsupport (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
    (tsupport_comp_subset (g := fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp i) rfl _).trans
      (tsupport_fderiv_apply_subset ℝ v)
  let K₁ := planarProj '' tsupport (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
  let K₂ := (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) ''
    tsupport (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
  have hK₁c : IsCompact K₁ := ψ.hasCompactSupport.isCompact.image planarProj.continuous
  have hK₂c : IsCompact K₂ :=
    ψ.hasCompactSupport.isCompact.image (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous
  have hK₁sub : K₁ ⊆ (Ω : Set PlanarE2) := by rintro _ ⟨x, hx, rfl⟩; exact ψ.tsupport_subset hx
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hsupp
  let g : PlanarE2 → ℝ := (Ω : Set PlanarE2).indicator fun y ↦ TauCeti.W1p.gradient Φ y k
  have hcomp_eq (x : EuclideanSpace ℝ (Fin 3)) :
      TauCeti.W1p.gradient Φ (planarProj x) k * h x = g (planarProj x) * h x := by
    by_cases hx : x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    · have hxΩ : planarProj x ∈ (Ω : Set PlanarE2) := ψ.tsupport_subset hx
      dsimp only [g]; rw [Set.indicator_of_mem hxΩ]
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (htsub hm), mul_zero, mul_zero]
  refine (integrable_congr (ae_of_all _ hcomp_eq)).mpr ?_
  rw [← measurePreserving_e3MeasEquiv.symm.integrable_comp_emb
    e3MeasEquiv.symm.measurableEmbedding (g := fun x ↦ g (planarProj x) * h x)]
  dsimp only [Function.comp_def]
  have hproj_p (p : PlanarE2 × ℝ) : planarProj (e3MeasEquiv.symm p) = p.1 :=
    planarProj_e3MeasEquiv_symm p.1 p.2
  simp_rw [hproj_p]
  have hgm : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).2
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable
        (TauCeti.W1p.locallyIntegrableOn_gradient Φ).aestronglyMeasurable)
  have hprod_meas : AEStronglyMeasurable (fun p : PlanarE2 × ℝ ↦
      g p.1 * h (e3MeasEquiv.symm p)) (volume : Measure (PlanarE2 × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact (hgm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hcont.comp continuous_e3MeasEquiv_symm).aestronglyMeasurable
  have hgK₁ : IntegrableOn g K₁ volume :=
    IntegrableOn.congr_fun
      ((EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp
        ((TauCeti.W1p.locallyIntegrableOn_gradient Φ).integrableOn_compact_subset hK₁sub hK₁c))
      (fun y hy ↦ by simp [g, Set.indicator_of_mem (hK₁sub hy)]) hK₁c.measurableSet
  have hdom : Integrable (fun p : PlanarE2 × ℝ ↦
      K₁.indicator (fun y ↦ ‖g y‖) p.1 * K₂.indicator (fun _ ↦ C) p.2)
      (volume : Measure (PlanarE2 × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact ((integrable_indicator_iff hK₁c.measurableSet).2 hgK₁.norm).mul_prod
      ((integrable_indicator_iff hK₂c.measurableSet).2 (integrableOn_const hK₂c.measure_lt_top.ne))
  refine hdom.mono' hprod_meas (ae_of_all _ fun ⟨x₂, t⟩ ↦ ?_)
  by_cases hp : e3MeasEquiv.symm (x₂, t) ∈
      tsupport (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
  · have hx₂ : x₂ ∈ K₁ := ⟨_, hp, planarProj_e3MeasEquiv_symm x₂ t⟩
    have ht : t ∈ K₂ := ⟨_, hp, by rw [e3MeasEquiv_symm_apply]; rfl⟩
    rw [Set.indicator_of_mem hx₂, Set.indicator_of_mem ht, Real.norm_eq_abs, abs_mul,
      ← Real.norm_eq_abs (g x₂), ← Real.norm_eq_abs (h _)]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (htsub hm), mul_zero, norm_zero]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) x₂)
      (Set.indicator_nonneg (fun _ _ ↦ (norm_nonneg (h 0)).trans (hC 0)) t)

private lemma integral_planarGrad_mul_fderiv_two_eq_zero {Ω : Opens PlanarE2} (Φ : H1Space Ω)
    (ψ : 𝓓(cylinderOpen Ω, EuclideanSpace ℝ (Fin 3))) (k : Fin 2) (i : Fin 3) :
    ∫ x in (cylinderOpen Ω : Set (EuclideanSpace ℝ (Fin 3))),
      TauCeti.W1p.gradient Φ (planarProj x) k *
        (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x
          (PiLp.single 2 2 (1 : ℝ))).ofLp i = 0 := by
  let e₃2 : EuclideanSpace ℝ (Fin 3) := PiLp.single 2 2 (1 : ℝ)
  have hint := integrable_planarGrad_mul_testDeriv Φ ψ k i e₃2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    simp [fderiv_of_notMem_tsupport ℝ fun hm ↦ hx (ψ.tsupport_subset hm)]]
  rw [← measurePreserving_e3MeasEquiv.symm.integral_comp' (g := fun x ↦
    TauCeti.W1p.gradient Φ (planarProj x) k *
      (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x e₃2).ofLp i)]
  have hint_prod : Integrable (fun p : PlanarE2 × ℝ ↦
      TauCeti.W1p.gradient Φ (planarProj (e3MeasEquiv.symm p)) k *
        (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
          (e3MeasEquiv.symm p) e₃2).ofLp i) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (measurePreserving_e3MeasEquiv.symm.integrable_comp_emb
      e3MeasEquiv.symm.measurableEmbedding).2 hint
  rw [Measure.volume_eq_prod, integral_prod _ hint_prod]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x₂ ↦ ?_)
  simp_rw [planarProj_e3MeasEquiv_symm, integral_const_mul]
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ e3MeasEquiv.symm (x₂, s)
  let slice : ℝ → ℝ := fun s ↦ (ψ (γ s)).ofLp i
  have hγ_eq : γ = fun s ↦ WithLp.toLp 2 ![x₂ 0, x₂ 1, 0] + s • e₃2 := by
    ext s j; dsimp only [γ]; rw [e3MeasEquiv_symm_apply]; fin_cases j <;> simp [e₃2]
  have hγ_iso : Isometry γ := Isometry.of_dist_eq fun s₁ s₂ ↦ by
    rw [dist_eq_norm, hγ_eq, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
      Real.dist_eq, show ‖e₃2‖ = 1 by simp [e₃2, PiLp.norm_single], mul_one]
  have hslice_eq (s : ℝ) : fderiv ℝ slice s 1 =
      (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (e3MeasEquiv.symm (x₂, s)) e₃2).ofLp i := by
    have hγ : HasFDerivAt γ ((ContinuousLinearMap.id ℝ ℝ).smulRight e₃2) s := by
      rw [hγ_eq]
      exact ((hasFDerivAt_id s).smul_const e₃2).const_add (WithLp.toLp 2 ![x₂ 0, x₂ 1, 0])
    have hψd := (ψ.contDiff.differentiable (by simp) (γ s)).hasFDerivAt
    have hfd := (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).comp (γ s) hψd).comp s hγ |>.fderiv
    have hcomp_eq : slice = (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ ⇑ψ) ∘ γ := rfl
    rw [hcomp_eq, hfd]; simp [γ]
  have hslice_c1 : ContDiff ℝ 1 slice :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp ((ψ.contDiff.of_le (by simp)).comp
      (by rw [hγ_eq]; exact contDiff_const.add (contDiff_id.smul contDiff_const)))
  have hψi : HasCompactSupport fun x ↦ (ψ x).ofLp i :=
    ψ.hasCompactSupport.comp_left (g := fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp i) rfl
  simp_rw [← hslice_eq]
  rw [TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hslice_c1
    (hψi.comp_isClosedEmbedding hγ_iso.isClosedEmbedding) 1, mul_zero]
  rfl

private lemma toEuclideanCLM_symm_apply {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm L i j =
      (L (PiLp.single 2 j (1 : ℝ))).ofLp i := by
  have hL := congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
    (f (PiLp.single 2 j (1 : ℝ))).ofLp i)
    ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply L)
  rw [Matrix.ofLp_toEuclideanCLM] at hL
  simpa [Matrix.mulVec, dotProduct, PiLp.ofLp_single] using hL

/-- For every `Φ ∈ H¹(Ω)`, the anti-plane shear stress `antiplaneShearStress (∇Φ)` is weakly
divergence-free on the cylinder `cylinderOpen Ω = Ω × ℝ`. -/
theorem isEquilibriumStress_antiplaneShearStress {Ω : Opens PlanarE2} (Φ : H1Space Ω) :
    IsEquilibriumStress (cylinderOpen Ω)
      (fun x ↦ antiplaneShearStress (TauCeti.W1p.gradient Φ (planarProj x))) := by
  intro ψ
  let e₃0 : EuclideanSpace ℝ (Fin 3) := PiLp.single 2 0 (1 : ℝ)
  let e₃1 : EuclideanSpace ℝ (Fin 3) := PiLp.single 2 1 (1 : ℝ)
  let e₃2 : EuclideanSpace ℝ (Fin 3) := PiLp.single 2 2 (1 : ℝ)
  let S : Set (EuclideanSpace ℝ (Fin 3)) := cylinderOpen Ω
  have hexp (x : EuclideanSpace ℝ (Fin 3)) :
      frobInner (antiplaneShearStress (TauCeti.W1p.gradient Φ (planarProj x)))
        ((Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).symm (fderiv ℝ ψ x)) =
        TauCeti.W1p.gradient Φ (planarProj x) 1 * (fderiv ℝ ψ x e₃2).ofLp 0 -
        TauCeti.W1p.gradient Φ (planarProj x) 0 * (fderiv ℝ ψ x e₃2).ofLp 1 +
        (TauCeti.W1p.gradient Φ (planarProj x) 1 * (fderiv ℝ ψ x e₃0).ofLp 2 -
        TauCeti.W1p.gradient Φ (planarProj x) 0 * (fderiv ℝ ψ x e₃1).ofLp 2) := by
    rw [frobInner_eq_sum_mul, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, antiplaneShearStress_def, Matrix.of_apply,
      toEuclideanCLM_symm_apply]; ring
  have h1 := integrable_planarGrad_mul_testDeriv Φ ψ 1 0 e₃2
  have h2 := integrable_planarGrad_mul_testDeriv Φ ψ 1 2 e₃0
  have h3 := integrable_planarGrad_mul_testDeriv Φ ψ 0 1 e₃2
  have h4 := integrable_planarGrad_mul_testDeriv Φ ψ 0 2 e₃1
  have hint : Integrable (fun x ↦
      frobInner (antiplaneShearStress (TauCeti.W1p.gradient Φ (planarProj x)))
        ((Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).symm (fderiv ℝ ψ x))) volume := by
    simp_rw [hexp]; exact (h1.sub h3).add (h2.sub h4)
  refine ⟨hint.integrableOn, ?_⟩
  have hsplit : ∫ x in S, frobInner (antiplaneShearStress (TauCeti.W1p.gradient Φ (planarProj x)))
      ((Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).symm (fderiv ℝ ψ x)) =
      (∫ x in S, TauCeti.W1p.gradient Φ (planarProj x) 1 * (fderiv ℝ ψ x e₃2).ofLp 0) -
      (∫ x in S, TauCeti.W1p.gradient Φ (planarProj x) 0 * (fderiv ℝ ψ x e₃2).ofLp 1) +
      ∫ x in S, (TauCeti.W1p.gradient Φ (planarProj x) 1 * (fderiv ℝ ψ x e₃0).ofLp 2 -
        TauCeti.W1p.gradient Φ (planarProj x) 0 * (fderiv ℝ ψ x e₃1).ofLp 2) := by
    rw [integral_congr_ae (ae_of_all _ hexp),
      ← integral_sub (h1.integrableOn (s := S)) (h3.integrableOn (s := S))]
    exact integral_add ((h1.integrableOn (s := S)).sub (h3.integrableOn (s := S)))
      ((h2.integrableOn (s := S)).sub (h4.integrableOn (s := S)))
  rw [hsplit, integral_planarGrad_mul_fderiv_two_eq_zero Φ ψ 1 0,
    integral_planarGrad_mul_fderiv_two_eq_zero Φ ψ 0 1, sub_self, zero_add,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [fderiv_of_notMem_tsupport ℝ fun hm ↦ hx (ψ.tsupport_subset hm)],
    ← measurePreserving_e3MeasEquiv.symm.integral_comp' (g := fun x ↦
      TauCeti.W1p.gradient Φ (planarProj x) 1 * (fderiv ℝ ψ x e₃0).ofLp 2 -
      TauCeti.W1p.gradient Φ (planarProj x) 0 * (fderiv ℝ ψ x e₃1).ofLp 2)]
  have hint_prod : Integrable (fun p : PlanarE2 × ℝ ↦
      TauCeti.W1p.gradient Φ (planarProj (e3MeasEquiv.symm p)) 1 *
        (fderiv ℝ ψ (e3MeasEquiv.symm p) e₃0).ofLp 2 -
      TauCeti.W1p.gradient Φ (planarProj (e3MeasEquiv.symm p)) 0 *
        (fderiv ℝ ψ (e3MeasEquiv.symm p) e₃1).ofLp 2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (measurePreserving_e3MeasEquiv.symm.integrable_comp_emb
      e3MeasEquiv.symm.measurableEmbedding).2 (h2.sub h4)
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
  simp_rw [planarProj_e3MeasEquiv_symm]
  let ιt : PlanarE2 → EuclideanSpace ℝ (Fin 3) := fun x₂ ↦ e3MeasEquiv.symm (x₂, t)
  let L_pl : PlanarE2 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (e3LinearIso.symm.toContinuousLinearMap).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ PlanarE2 ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ PlanarE2 ℝ))
  have hιt_eq : ιt = fun x₂ ↦ WithLp.toLp 2 ![0, 0, t] + L_pl x₂ := by
    ext x₂ j; simp only [ιt, e3MeasEquiv_symm_apply, L_pl, PiLp.add_apply]
    fin_cases j <;> simp [e3LinearIso]
  have hιt_iso : Isometry ιt := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Fin.sum_univ_three, Fin.sum_univ_two]; simp [ιt, e3MeasEquiv_symm_apply]
  have hιt_cd0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ιt := by
    rw [hιt_eq]; exact contDiff_const.add L_pl.contDiff
  have hιt_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x₂ ↦ (ψ (ιt x₂)).ofLp 2 := by
    change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      ((EuclideanSpace.proj (𝕜 := ℝ) 2 : EuclideanSpace ℝ (Fin 3) → ℝ) ∘ ⇑ψ ∘ ιt)
    exact (EuclideanSpace.proj (𝕜 := ℝ) 2).contDiff.comp (ψ.contDiff.comp hιt_cd0)
  have hψ2 : HasCompactSupport fun x ↦ (ψ x).ofLp 2 :=
    ψ.hasCompactSupport.comp_left (g := fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 2) rfl
  have hιt_tsub : tsupport (fun x₂ ↦ (ψ (ιt x₂)).ofLp 2) ⊆ (Ω : Set PlanarE2) := by
    have hpre : tsupport (fun x₂ ↦ (ψ (ιt x₂)).ofLp 2) ⊆
        ιt ⁻¹' tsupport (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
      closure_minimal (fun x₂ hx ↦ subset_closure fun h0 ↦ hx (by simp [h0]))
        ((isClosed_tsupport _).preimage hιt_iso.continuous)
    intro x₂ hx₂; simpa [ιt, mem_cylinderOpen_iff, planarProj_e3MeasEquiv_symm] using
      ψ.tsupport_subset (hpre hx₂)
  let φt : 𝓓(Ω, ℝ) := ⟨fun x₂ ↦ (ψ (ιt x₂)).ofLp 2, hιt_cd,
    hψ2.comp_isClosedEmbedding hιt_iso.isClosedEmbedding, hιt_tsub⟩
  have hderiv (j : Fin 2) (x₂ : PlanarE2) :
      fderiv ℝ (φt : PlanarE2 → ℝ) x₂ (PiLp.single 2 j (1 : ℝ)) =
        (fderiv ℝ ψ (e3MeasEquiv.symm (x₂, t)) (L_pl (PiLp.single 2 j (1 : ℝ)))).ofLp 2 := by
    have hιtd : HasFDerivAt ιt L_pl x₂ := by rw [hιt_eq]; exact L_pl.hasFDerivAt.const_add _
    have hψd := (ψ.contDiff.differentiable (by simp) (ιt x₂)).hasFDerivAt
    have hcomp := (((EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt).comp (ιt x₂) hψd).comp x₂ hιtd
    have hcomp_eq : (φt : PlanarE2 → ℝ) = (⇑(EuclideanSpace.proj (𝕜 := ℝ) 2) ∘ ⇑ψ) ∘ ιt := rfl
    rw [hcomp_eq, hcomp.fderiv]; rfl
  have hLp0 : L_pl (PiLp.single 2 0 (1 : ℝ)) = e₃0 := by
    ext j; fin_cases j <;> simp [L_pl, e3LinearIso, e₃0]
  have hLp1 : L_pl (PiLp.single 2 1 (1 : ℝ)) = e₃1 := by
    ext j; fin_cases j <;> simp [L_pl, e3LinearIso, e₃1]
  simp_rw [← hLp0, ← hLp1, ← hderiv 0, ← hderiv 1]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x₂ hx₂ ↦ by
    rw [fderiv_of_notMem_tsupport ℝ fun hm ↦ hx₂ (φt.tsupport_subset hm)]; simp]
  exact integral_antiplaneShear_grad_eq_zero Φ φt

/-- Nonlinear strain-limiting modulus `Ψ₁(μ, α, β, r) = (2 μ (1 + β^α r^(2α))^(1/α))⁻¹`. -/
noncomputable def psi1 (μ α β r : ℝ) : ℝ :=
  1 / (2 * μ * (1 + β ^ α * r ^ (2 * α)) ^ (1 / α))

/-- Defining formula for `psi1`. -/
theorem psi1_def (μ α β r : ℝ) :
    psi1 μ α β r = 1 / (2 * μ * (1 + β ^ α * r ^ (2 * α)) ^ (1 / α)) := rfl

/-- Positivity of `psi1` for `μ > 0`, `β ≥ 0`, `r ≥ 0`. -/
theorem psi1_pos {μ α β r : ℝ} (hμ : 0 < μ) (hβ : 0 ≤ β) (hr : 0 ≤ r) : 0 < psi1 μ α β r := by
  rw [psi1_def]
  have h1 : 0 < 1 + β ^ α * r ^ (2 * α) := by
    linarith [mul_nonneg (Real.rpow_nonneg hβ α) (Real.rpow_nonneg hr (2 * α))]
  positivity

/-- Upper bound `psi1 μ α β r ≤ 1 / (2 * μ)` for `μ > 0`, `α > 0`, `β ≥ 0`, `r ≥ 0`. -/
theorem psi1_le_inv_two_mul {μ α β r : ℝ} (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 ≤ β) (hr : 0 ≤ r) :
    psi1 μ α β r ≤ 1 / (2 * μ) := by
  rw [psi1_def]
  have hge1 : 1 ≤ 1 + β ^ α * r ^ (2 * α) := by
    linarith [mul_nonneg (Real.rpow_nonneg hβ α) (Real.rpow_nonneg hr (2 * α))]
  have hrpow : 1 ≤ (1 + β ^ α * r ^ (2 * α)) ^ (1 / α) := Real.one_le_rpow hge1 (by positivity)
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

@[simp, grind =]
theorem psi1_zero (μ : ℝ) {α : ℝ} (hα : α ≠ 0) (β : ℝ) : psi1 μ α β 0 = 1 / (2 * μ) := by
  rw [psi1_def, Real.zero_rpow (mul_ne_zero two_ne_zero hα), mul_zero, add_zero, Real.one_rpow,
    mul_one]

@[simp, grind =]
theorem psi1_beta_zero (μ : ℝ) {α : ℝ} (hα : α ≠ 0) (r : ℝ) : psi1 μ α 0 r = 1 / (2 * μ) := by
  rw [psi1_def, Real.zero_rpow hα, zero_mul, add_zero, Real.one_rpow, mul_one]

/-- As `β → 0⁺`, `psi1 μ α β r` converges to the linear-elastic modulus `1 / (2 * μ)`. -/
theorem tendsto_psi1_beta_zero {μ α : ℝ} (hμ : μ ≠ 0) (hα : 0 < α) (r : ℝ) :
    Tendsto (fun β ↦ psi1 μ α β r) (𝓝[≥] 0) (𝓝 (1 / (2 * μ))) := by
  have hpow : Tendsto (fun β : ℝ ↦ β ^ α) (𝓝[≥] 0) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun β : ℝ ↦ β ^ α) (Ici 0) 0 :=
      (Real.continuous_rpow_const hα.le).continuousWithinAt
    simpa [Real.zero_rpow hα.ne'] using hc.tendsto
  have hbase : Tendsto (fun β : ℝ ↦ 1 + β ^ α * r ^ (2 * α)) (𝓝[≥] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hpow.mul tendsto_const_nhds)
  have houter : Tendsto (fun β : ℝ ↦ (1 + β ^ α * r ^ (2 * α)) ^ (1 / α)) (𝓝[≥] 0) (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)).tendsto.comp hbase
  have hden : Tendsto (fun β : ℝ ↦ 2 * μ * (1 + β ^ α * r ^ (2 * α)) ^ (1 / α))
      (𝓝[≥] 0) (𝓝 (2 * μ)) := by simpa using tendsto_const_nhds.mul houter
  exact ((tendsto_const_nhds (x := (1 : ℝ))).div hden (mul_ne_zero two_ne_zero hμ)).congr
    fun _ ↦ by simp [psi1_def]

/-- `psi1 μ α β` is strictly antitone on `[0, ∞)` for `μ > 0`, `α > 0`, `β > 0`. -/
theorem strictAntiOn_psi1 {μ α β : ℝ} (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) :
    StrictAntiOn (psi1 μ α β) (Ici 0) := fun r₁ hr₁ r₂ _ hlt ↦ by
  rw [psi1_def, psi1_def]
  have hrpow : r₁ ^ (2 * α) < r₂ ^ (2 * α) := Real.rpow_lt_rpow hr₁ hlt (by positivity)
  have hba : 0 < β ^ α := Real.rpow_pos_of_pos hβ α
  have hbase_pos : 0 < 1 + β ^ α * r₁ ^ (2 * α) := by
    linarith [mul_nonneg hba.le (Real.rpow_nonneg hr₁ (2 * α))]
  have houter_lt : (1 + β ^ α * r₁ ^ (2 * α)) ^ (1 / α) <
      (1 + β ^ α * r₂ ^ (2 * α)) ^ (1 / α) :=
    Real.rpow_lt_rpow hbase_pos.le (by nlinarith) (by positivity)
  have houter_pos : 0 < (1 + β ^ α * r₁ ^ (2 * α)) ^ (1 / α) :=
    Real.rpow_pos_of_pos hbase_pos _
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

/-- Nonnegativity of `r * psi1 μ α β r` on `[0, ∞)`. -/
theorem mul_psi1_nonneg {μ α β r : ℝ} (hμ : 0 < μ) (hβ : 0 ≤ β) (hr : 0 ≤ r) :
    0 ≤ r * psi1 μ α β r := mul_nonneg hr (psi1_pos hμ hβ hr).le

/-- Uniform strain-limiting bound: for `μ > 0`, `α > 0`, `β > 0`, and `r ≥ 0`,
`r * psi1 μ α β r ≤ 1 / (2 ^ (1 + 1 / α) * μ * √β)`. -/
theorem mul_psi1_le {μ α β r : ℝ} (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) (hr : 0 ≤ r) :
    r * psi1 μ α β r ≤ 1 / (2 ^ (1 + 1 / α) * μ * Real.sqrt β) := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · rw [zero_mul]; positivity
  rw [psi1_def, mul_one_div]
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hba : 0 < β ^ α := Real.rpow_pos_of_pos hβ α
  have hra : 0 < r ^ (2 * α) := Real.rpow_pos_of_pos hrpos (2 * α)
  have hsq : 2 * Real.sqrt (β ^ α * r ^ (2 * α)) ≤ 1 + β ^ α * r ^ (2 * α) := by
    nlinarith [sq_nonneg (1 - Real.sqrt (β ^ α * r ^ (2 * α))),
      Real.mul_self_sqrt (mul_pos hba hra).le]
  have hsqrt_u : Real.sqrt (β ^ α * r ^ (2 * α)) = (Real.sqrt β * r) ^ α := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.mul_rpow hba.le hra.le,
      Real.mul_rpow (Real.rpow_nonneg hβ.le _) hrpos.le, ← Real.rpow_mul hβ.le,
      ← Real.rpow_mul hrpos.le, ← Real.rpow_mul hβ.le]
    congr 1 <;> [congr 1; congr 1] <;> ring
  rw [hsqrt_u] at hsq
  have hrpow := Real.rpow_le_rpow (by positivity : 0 ≤ 2 * (Real.sqrt β * r) ^ α)
    hsq (by positivity : 0 ≤ 1 / α)
  rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg (mul_pos hsqrt_pos hrpos).le α),
    ← Real.rpow_mul (mul_pos hsqrt_pos hrpos).le, mul_one_div_cancel hα.ne', Real.rpow_one]
    at hrpow
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (1 / α) = (2 : ℝ) ^ (1 + 1 / α) := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_one]
  have hden_le : r * (2 ^ (1 + 1 / α) * μ * Real.sqrt β) ≤
      2 * μ * (1 + β ^ α * r ^ (2 * α)) ^ (1 / α) := by
    calc r * (2 ^ (1 + 1 / α) * μ * Real.sqrt β)
        = 2 * μ * ((2 : ℝ) ^ (1 / α) * (Real.sqrt β * r)) := by rw [← h2pow]; ring
      _ ≤ 2 * μ * (1 + β ^ α * r ^ (2 * α)) ^ (1 / α) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa [one_mul] using hden_le)

/-- The constitutive map `T ↦ psi1 μ α β (frobNorm T) • T` is strain-limiting with uniform bound
`1 / (2 ^ (1 + 1 / α) * μ * √β)` for all `μ > 0`, `α > 0`, `β > 0`. -/
theorem isStrainLimiting_psi1 {d : ℕ} {μ α β : ℝ} (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) :
    IsStrainLimiting (fun T : Matrix (Fin d) (Fin d) ℝ ↦ psi1 μ α β (frobNorm T) • T)
      (1 / (2 ^ (1 + 1 / α) * μ * Real.sqrt β)) := fun T _ ↦ by
  rw [frobNorm_smul, abs_of_pos (psi1_pos hμ hβ.le (frobNorm_nonneg T)), mul_comm]
  exact mul_psi1_le hμ hα hβ (frobNorm_nonneg T)

/-- Weak Mode-III PDE predicate: `Φ ∈ H¹(Ω)` satisfies
`∫_Ω Ψ₁(μ, α, β, ‖∇Φ‖) ⟪∇Φ, ∇ψ⟫ = 0` for all `ψ ∈ H₀¹(Ω)`. -/
def IsModeIIIWeakSolution (Ω : Opens PlanarE2) (μ α β : ℝ) (Φ : H1Space Ω) : Prop :=
  ∀ ψ ∈ H10Submodule Ω, ∫ x in (Ω : Set PlanarE2),
    psi1 μ α β ‖TauCeti.W1p.gradient Φ x‖ *
      ⟪TauCeti.W1p.gradient Φ x, TauCeti.W1p.gradient ψ x⟫_ℝ = 0

/-- Defining formula for `IsModeIIIWeakSolution`. -/
theorem isModeIIIWeakSolution_def (Ω : Opens PlanarE2) (μ α β : ℝ) (Φ : H1Space Ω) :
    IsModeIIIWeakSolution Ω μ α β Φ = ∀ ψ ∈ H10Submodule Ω, ∫ x in (Ω : Set PlanarE2),
      psi1 μ α β ‖TauCeti.W1p.gradient Φ x‖ *
        ⟪TauCeti.W1p.gradient Φ x, TauCeti.W1p.gradient ψ x⟫_ℝ = 0 := rfl

@[simp, grind =]
theorem isModeIIIWeakSolution_iff {Ω : Opens PlanarE2} {μ α β : ℝ} {Φ : H1Space Ω} :
    IsModeIIIWeakSolution Ω μ α β Φ ↔ ∀ ψ ∈ H10Submodule Ω, ∫ x in (Ω : Set PlanarE2),
      psi1 μ α β ‖TauCeti.W1p.gradient Φ x‖ *
        ⟪TauCeti.W1p.gradient Φ x, TauCeti.W1p.gradient ψ x⟫_ℝ = 0 := Iff.rfl

/-- Unconditional integrability of the Mode-III weak-form integrand for all `Φ, ψ ∈ H¹(Ω)`
when `μ > 0`, `α > 0`, `β ≥ 0`. -/
theorem integrable_modeIII_flux_inner {Ω : Opens PlanarE2} {μ α β : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 ≤ β) (Φ ψ : H1Space Ω) :
    Integrable (fun x ↦ psi1 μ α β ‖TauCeti.W1p.gradient Φ x‖ *
      ⟪TauCeti.W1p.gradient Φ x, TauCeti.W1p.gradient ψ x⟫_ℝ)
      (volume.restrict (Ω : Set PlanarE2)) := by
  have hΦ := Lp.memLp (TauCeti.W1p.gradient Φ)
  have hψ := Lp.memLp (TauCeti.W1p.gradient ψ)
  have hmeas_psi : Measurable (fun r : ℝ ↦ psi1 μ α β r) := by
    simp only [psi1_def]; exact measurable_const.div (measurable_const.mul
      ((measurable_const.add (measurable_const.mul (measurable_id.pow_const _))).pow_const _))
  have hmeas : AEStronglyMeasurable (fun x ↦ psi1 μ α β ‖TauCeti.W1p.gradient Φ x‖ *
      ⟪TauCeti.W1p.gradient Φ x, TauCeti.W1p.gradient ψ x⟫_ℝ)
      (volume.restrict (Ω : Set PlanarE2)) :=
    (hmeas_psi.comp_aemeasurable hΦ.aestronglyMeasurable.norm.aemeasurable).aestronglyMeasurable.mul
      (hΦ.aestronglyMeasurable.inner hψ.aestronglyMeasurable)
  refine ((hΦ.norm.integrable_mul hψ.norm).const_mul (1 / (2 * μ))).mono' hmeas
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (psi1_pos hμ hβ (norm_nonneg _))]
  exact mul_le_mul (psi1_le_inv_two_mul hμ hα hβ (norm_nonneg _))
    (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)

/-- At `β = 0`, `IsModeIIIWeakSolution Ω μ α 0 Φ` is equivalent to weak harmonicity of `Φ`. -/
theorem isModeIIIWeakSolution_beta_zero_iff {Ω : Opens PlanarE2} {μ α : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (Φ : H1Space Ω) :
    IsModeIIIWeakSolution Ω μ α 0 Φ ↔ ∀ ψ ∈ H10Submodule Ω,
      ∫ x in (Ω : Set PlanarE2),
        ⟪TauCeti.W1p.gradient Φ x, TauCeti.W1p.gradient ψ x⟫_ℝ = 0 := by
  have hconst : (1 / (2 * μ) : ℝ) ≠ 0 := by positivity
  simp only [isModeIIIWeakSolution_iff, psi1_beta_zero μ hα.ne', integral_const_mul,
    mul_eq_zero, hconst, false_or]

/-- At `β = 0`, the constitutive relation `Ψ₁(‖T‖) • T` inverts linear Hooke's law
`T = hookeStress μ ε = (2 * μ) • ε` whenever `μ ≠ 0` and `α ≠ 0`. -/
theorem psi1_beta_zero_smul_hookeStress {d : ℕ} {μ α : ℝ} (hμ : μ ≠ 0) (hα : α ≠ 0)
    (ε : Matrix (Fin d) (Fin d) ℝ) :
    psi1 μ α 0 (frobNorm (hookeStress μ ε)) • hookeStress μ ε = ε := by
  rw [psi1_beta_zero μ hα, hookeStress_def, smul_smul,
    one_div_mul_cancel (mul_ne_zero two_ne_zero hμ), one_smul]

private noncomputable def planarRotCLM : PlanarE2 →L[ℝ] PlanarE2 where
  toFun x := WithLp.toLp 2 ![-x 1, x 0]
  map_add' x y := by
    ext i; fin_cases i
    · change -(x 1 + y 1) = -x 1 + -y 1; ring
    · rfl
  map_smul' c x := by ext i; fin_cases i <;> simp
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.neg
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)

/-- Weak orthogonality of rotated gradients `(-∂₁u, ∂₀u)` against `∇ψ` for all `u ∈ H¹(Ω)` and
`ψ ∈ H₀¹(Ω)`. -/
theorem integral_rotGrad_inner_eq_zero {Ω : Opens PlanarE2} (u : H1Space Ω)
    {ψ : H1Space Ω} (hψ : ψ ∈ H10Submodule Ω) :
    ∫ x in (Ω : Set PlanarE2),
      (-TauCeti.W1p.gradient u x 1 * TauCeti.W1p.gradient ψ x 0 +
        TauCeti.W1p.gradient u x 0 * TauCeti.W1p.gradient ψ x 1) = 0 := by
  let cL := planarRotCLM.compLp (TauCeti.W1p.gradient u)
  let S : Set (H1Space Ω) :=
    {w | ∫ x in (Ω : Set PlanarE2),
      (-TauCeti.W1p.gradient u x 1 * TauCeti.W1p.gradient w x 0 +
        TauCeti.W1p.gradient u x 0 * TauCeti.W1p.gradient w x 1) = 0}
  have hS_closed : IsClosed S := by
    have hFeq : S = (fun w ↦ ⟪cL, TauCeti.W1p.gradientL w⟫_ℝ) ⁻¹' {0} := by
      ext w; simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      rw [L2.inner_def, TauCeti.W1p.gradientL_apply]
      have hcong : (fun x ↦ ⟪cL x, TauCeti.W1p.gradient w x⟫_ℝ) =ᵐ[volume.restrict
          (Ω : Set PlanarE2)] fun x ↦
          (-TauCeti.W1p.gradient u x 1 * TauCeti.W1p.gradient w x 0 +
            TauCeti.W1p.gradient u x 0 * TauCeti.W1p.gradient w x 1) :=
        (planarRotCLM.coeFn_compLp (TauCeti.W1p.gradient u)).mono fun x hx ↦ by
          dsimp only [cL]; rw [hx, PiLp.inner_apply, Fin.sum_univ_two]
          simp only [planarRotCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
            conj_trivial]
          ring
      rw [integral_congr_ae hcong]
    rw [hFeq]
    exact isClosed_singleton.preimage (continuous_const.inner TauCeti.W1p.gradientL.continuous)
  have hS_test : ∀ φ : 𝓓(Ω, ℝ), TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ ∈ S := fun φ ↦ by
    simp only [S, Set.mem_ofPred_eq]
    have heq_test : (fun x ↦
        -TauCeti.W1p.gradient u x 1 *
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x 0 +
        TauCeti.W1p.gradient u x 0 *
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x 1) =ᵐ[volume.restrict
        (Ω : Set PlanarE2)] fun x ↦
        -(TauCeti.W1p.gradient u x 1 * fderiv ℝ (φ : PlanarE2 → ℝ) x (PiLp.single 2 0 (1 : ℝ)) -
          TauCeti.W1p.gradient u x 0 *
            fderiv ℝ (φ : PlanarE2 → ℝ) x (PiLp.single 2 1 (1 : ℝ))) :=
      (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ).mono fun x hx ↦ by
        dsimp only
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hx]
        have hf0 : gradient (φ : PlanarE2 → ℝ) x 0 =
            fderiv ℝ (φ : PlanarE2 → ℝ) x (PiLp.single 2 0 (1 : ℝ)) := by
          have hi : ⟪PiLp.single 2 (0 : Fin 2) (1 : ℝ), gradient (φ : PlanarE2 → ℝ) x⟫_ℝ =
              fderiv ℝ (φ : PlanarE2 → ℝ) x (PiLp.single 2 0 (1 : ℝ)) := by
            rw [real_inner_comm, inner_gradient_left]
          rw [PiLp.inner_apply, Fin.sum_univ_two] at hi; simpa using hi
        have hf1 : gradient (φ : PlanarE2 → ℝ) x 1 =
            fderiv ℝ (φ : PlanarE2 → ℝ) x (PiLp.single 2 1 (1 : ℝ)) := by
          have hi : ⟪PiLp.single 2 (1 : Fin 2) (1 : ℝ), gradient (φ : PlanarE2 → ℝ) x⟫_ℝ =
              fderiv ℝ (φ : PlanarE2 → ℝ) x (PiLp.single 2 1 (1 : ℝ)) := by
            rw [real_inner_comm, inner_gradient_left]
          rw [PiLp.inner_apply, Fin.sum_univ_two] at hi; simpa using hi
        rw [hf0, hf1]; ring
    rw [integral_congr_ae heq_test, integral_neg, integral_antiplaneShear_grad_eq_zero u φ,
      neg_zero]
  exact TauCeti.w1p0Submodule_subset_of_isClosed hS_closed hS_test hψ

/-- Derivation of the weak Mode-III quasi-linear PDE from anti-plane shear strain compatibility:
if `u ∈ H¹(Ω)` and `Φ ∈ H¹(Ω)` satisfy `(1/2) ∂₀u = Ψ₁(‖∇Φ‖) ∂₁Φ` and
`(1/2) ∂₁u = -Ψ₁(‖∇Φ‖) ∂₀Φ` a.e. on `Ω`, then `Φ` is a weak Mode-III solution. -/
theorem isModeIIIWeakSolution_of_strain_compatibility {Ω : Opens PlanarE2} {μ α β : ℝ}
    {u Φ : H1Space Ω}
    (hcompat : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
      TauCeti.W1p.gradient u x 0 =
        2 * psi1 μ α β ‖TauCeti.W1p.gradient Φ x‖ * TauCeti.W1p.gradient Φ x 1 ∧
      TauCeti.W1p.gradient u x 1 =
        -2 * psi1 μ α β ‖TauCeti.W1p.gradient Φ x‖ * TauCeti.W1p.gradient Φ x 0) :
    IsModeIIIWeakSolution Ω μ α β Φ := by
  intro ψ hψ
  have hae : (fun x ↦ psi1 μ α β ‖TauCeti.W1p.gradient Φ x‖ *
      ⟪TauCeti.W1p.gradient Φ x, TauCeti.W1p.gradient ψ x⟫_ℝ) =ᵐ[volume.restrict
      (Ω : Set PlanarE2)] fun x ↦ (1 / 2 : ℝ) *
      (-TauCeti.W1p.gradient u x 1 * TauCeti.W1p.gradient ψ x 0 +
        TauCeti.W1p.gradient u x 0 * TauCeti.W1p.gradient ψ x 1) :=
    hcompat.mono fun x ⟨h0, h1⟩ ↦ by
      dsimp only; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply,
        conj_trivial, h0, h1]; ring
  rw [integral_congr_ae hae, integral_const_mul, integral_rotGrad_inner_eq_zero u hψ, mul_zero]

/-- Non-vacuity witness on `unitSquareOpen`: there exists a non-constant `Φ ∈ H¹(unitSquareOpen)`
with `∇Φ ≠ 0` that satisfies `IsModeIIIWeakSolution unitSquareOpen μ α β Φ` for all
`μ > 0`, `α > 0`, `β ≥ 0`. -/
theorem exists_nonconst_isModeIIIWeakSolution_unitSquareOpen :
    ∃ Φ : H1Space unitSquareOpen, TauCeti.W1p.gradient Φ ≠ 0 ∧
      ∀ {μ α β : ℝ}, 0 < μ → 0 < α → 0 ≤ β →
        IsModeIIIWeakSolution unitSquareOpen μ α β Φ := by
  let v₀ : PlanarE2 := PiLp.single 2 0 (1 : ℝ)
  let ℓ : StrongDual ℝ PlanarE2 := innerSL ℝ v₀
  obtain ⟨Φ, _, hgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (p := 2) isBounded_unitSquareOpen ℓ
  have hdual : (InnerProductSpace.toDual ℝ PlanarE2).symm ℓ = v₀ :=
    (InnerProductSpace.toDual ℝ PlanarE2).symm_apply_eq.mpr (by ext w; simp [ℓ])
  rw [hdual] at hgrad
  have hne : TauCeti.W1p.gradient Φ ≠ 0 := by
    intro h0
    have h0ae : (TauCeti.W1p.gradient Φ : PlanarE2 → PlanarE2) =ᵐ[volume.restrict
        (unitSquareOpen : Set PlanarE2)] fun _ ↦ 0 := by rw [h0]; exact Lp.coeFn_zero PlanarE2 2 _
    have hv₀ : (0 : PlanarE2) ≠ v₀ := fun h ↦ by
      have h00 := congrArg (fun z : PlanarE2 ↦ z 0) h; norm_num [v₀] at h00
    have hzero_set : (volume.restrict (unitSquareOpen : Set PlanarE2)) Set.univ = 0 := by
      rw [show (Set.univ : Set PlanarE2) = {x : PlanarE2 | (0 : PlanarE2) = v₀}ᶜ by
        ext x; simp [hv₀]]
      exact ae_iff.1 (h0ae.symm.trans hgrad)
    rw [Measure.restrict_apply_univ, volume_unitSquareOpen_eq_one] at hzero_set
    exact one_ne_zero hzero_set
  refine ⟨Φ, hne, fun {μ α β} _ _ _ ψ hψ ↦ ?_⟩
  have hconst_int : ∫ x in (unitSquareOpen : Set PlanarE2),
      ⟪v₀, TauCeti.W1p.gradient ψ x⟫_ℝ = 0 := by
    let _ : IsFiniteMeasure (volume.restrict (unitSquareOpen : Set PlanarE2)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_unitSquareOpen_eq_one]; exact ENNReal.one_lt_top⟩
    let S : Set (H1Space unitSquareOpen) :=
      {w | ∫ x in (unitSquareOpen : Set PlanarE2), ⟪v₀, TauCeti.W1p.gradient w x⟫_ℝ = 0}
    have hS_closed : IsClosed S := by
      let cL := Lp.const 2 (volume.restrict (unitSquareOpen : Set PlanarE2)) v₀
      have hFeq : S = (fun w ↦ ⟪cL, TauCeti.W1p.gradientL w⟫_ℝ) ⁻¹' {0} := by
        ext w; simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
        rw [L2.inner_def, TauCeti.W1p.gradientL_apply]
        have hcong : (fun x ↦ ⟪cL x, TauCeti.W1p.gradient w x⟫_ℝ) =ᵐ[volume.restrict
            (unitSquareOpen : Set PlanarE2)] fun x ↦ ⟪v₀, TauCeti.W1p.gradient w x⟫_ℝ :=
          (Lp.coeFn_const 2 (volume.restrict (unitSquareOpen : Set PlanarE2)) v₀).mono
            fun x hx ↦ by dsimp only [cL]; rw [hx, Function.const_apply]
        rw [integral_congr_ae hcong]
      rw [hFeq]
      exact isClosed_singleton.preimage (continuous_const.inner TauCeti.W1p.gradientL.continuous)
    have hS_test : ∀ φ : 𝓓(unitSquareOpen, ℝ),
        TauCeti.W1p.ofTestFunctionₗ volume unitSquareOpen 2 φ ∈ S := fun φ ↦ by
      simp only [S, Set.mem_ofPred_eq]
      have heq_test : (fun x ↦ ⟪v₀, TauCeti.W1p.gradient
          (TauCeti.W1p.ofTestFunctionₗ volume unitSquareOpen 2 φ) x⟫_ℝ) =ᵐ[volume.restrict
          (unitSquareOpen : Set PlanarE2)] fun x ↦ fderiv ℝ (φ : PlanarE2 → ℝ) x v₀ :=
        (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := unitSquareOpen) 2 φ).mono
          fun x hx ↦ by
            dsimp only
            rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hx, real_inner_comm, inner_gradient_left]
      rw [integral_congr_ae heq_test, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          by simp [fderiv_of_notMem_tsupport ℝ fun hm ↦ hx (φ.tsupport_subset hm)]]
      exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
        (φ.contDiff.of_le (by simp)) φ.hasCompactSupport v₀
    exact TauCeti.w1p0Submodule_subset_of_isClosed hS_closed hS_test hψ
  rw [integral_congr_ae (hgrad.mono fun x hx ↦ by rw [hx]), integral_const_mul, hconst_int,
    mul_zero]

end AntiplaneShear

/-! ### Section 4: Asymptotic and Monotonicity Analysis -/

section Erratum1

/-- For `μ > 0`, `α > 0`, `β > 0`, `r * psi1 μ α β r → 0` as `r → ∞`. -/
theorem tendsto_mul_psi1_atTop_zero {μ α β : ℝ} (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun r ↦ r * psi1 μ α β r) atTop (𝓝 0) := by
  have hupper : Tendsto (fun r : ℝ ↦ (1 / (2 * μ * β)) * r⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 / (2 * μ * β) : ℝ))).mul tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (eventually_ge_atTop (0 : ℝ) |>.mono fun r hr ↦ mul_psi1_nonneg hμ hβ.le hr) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [psi1_def, mul_one_div]
  have hpow_le : β * r ^ 2 ≤ (1 + β ^ α * r ^ (2 * α)) ^ (1 / α) := by
    have h1 : (β ^ α * r ^ (2 * α)) ^ (1 / α) = β * r ^ 2 := by
      rw [Real.mul_rpow (Real.rpow_nonneg hβ.le α) (Real.rpow_nonneg hr.le (2 * α)),
        ← Real.rpow_mul hβ.le, ← Real.rpow_mul hr.le, mul_one_div_cancel hα.ne', Real.rpow_one,
        show 2 * α * (1 / α) = ((2 : ℕ) : ℝ) by field_simp; norm_num, Real.rpow_natCast]
    exact h1 ▸ Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hβ.le _)
      (Real.rpow_nonneg hr.le _)) (by linarith) (by positivity)
  have hden_le : (2 * μ * β) * (r * r) ≤ 2 * μ * (1 + β ^ α * r ^ (2 * α)) ^ (1 / α) := by
    nlinarith [show (2 * μ * β) * (r * r) = 2 * μ * (β * r ^ 2) by ring]
  calc r / (2 * μ * (1 + β ^ α * r ^ (2 * α)) ^ (1 / α))
      ≤ r / ((2 * μ * β) * (r * r)) := div_le_div_of_nonneg_left hr.le (by positivity) hden_le
    _ = (1 / (2 * μ * β)) * r⁻¹ := by field_simp [hr.ne', hμ.ne', hβ.ne']

/-- Refutation of the claimed limit `(2 * μ * β)⁻¹` for `r * psi1 μ α β r` as `r → ∞` for all
`μ > 0`, `α > 0`, `β > 0`. -/
theorem not_tendsto_mul_psi1_inv_two_mu_beta {μ α β : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) :
    ¬ Tendsto (fun r ↦ r * psi1 μ α β r) atTop (𝓝 (1 / (2 * μ * β))) := fun hlim ↦ by
  have heq : (0 : ℝ) = 1 / (2 * μ * β) :=
    tendsto_nhds_unique (tendsto_mul_psi1_atTop_zero hμ hα hβ) hlim
  linarith [show (0 : ℝ) < 1 / (2 * μ * β) by positivity]

/-- Concrete refutation of the claimed limit `1 / 2` at `μ = 1, α = 1, β = 1`. -/
theorem not_tendsto_mul_psi1_one_atTop_half :
    ¬ Tendsto (fun r ↦ r * psi1 1 1 1 r) atTop (𝓝 (1 / 2)) := by
  simpa using not_tendsto_mul_psi1_inv_two_mu_beta zero_lt_one zero_lt_one zero_lt_one

/-- At `μ = 1, α = 1, β = 1`, `r ↦ r * psi1 1 1 1 r` is not strictly increasing on `[0, ∞)`
(witnessed by `1 < 2` with `1 / 4 > 1 / 5`). -/
theorem not_strictMonoOn_mul_psi1_one :
    ¬ StrictMonoOn (fun r ↦ r * psi1 1 1 1 r) (Ici 0) := fun hmono ↦ by
  have hlt := hmono (by norm_num : (1 : ℝ) ∈ Ici 0) (by norm_num : (2 : ℝ) ∈ Ici 0) (by norm_num)
  norm_num [psi1_def] at hlt

/-- For every `μ > 0`, `α > 0`, `β > 0`, `r ↦ r * psi1 μ α β r` fails to be strictly increasing
on `[0, ∞)`. -/
theorem not_strictMonoOn_mul_psi1 {μ α β : ℝ} (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) :
    ¬ StrictMonoOn (fun r ↦ r * psi1 μ α β r) (Ici 0) := fun hmono ↦ by
  have hval_pos : 0 < (1 : ℝ) * psi1 μ α β 1 := mul_pos zero_lt_one (psi1_pos hμ hβ.le zero_le_one)
  obtain ⟨r₂, hr₂_val, hr₂_gt⟩ := (((tendsto_mul_psi1_atTop_zero hμ hα hβ).eventually
    (Iio_mem_nhds hval_pos)).and (eventually_gt_atTop (1 : ℝ))).exists
  have hlt := hmono (by norm_num : (1 : ℝ) ∈ Ici 0) (zero_le_one.trans hr₂_gt.le) hr₂_gt
  linarith [Set.mem_Iio.1 hr₂_val]

/-- Repaired strain-limiting modulus with outer exponent `1 / (2 * α)`:
`psi1Repaired μ α β r = (2 * μ * (1 + (β * r) ^ (2 * α)) ^ (1 / (2 * α)))⁻¹`. -/
noncomputable def psi1Repaired (μ α β r : ℝ) : ℝ :=
  1 / (2 * μ * (1 + (β * r) ^ (2 * α)) ^ (1 / (2 * α)))

/-- Defining formula for `psi1Repaired`. -/
theorem psi1Repaired_def (μ α β r : ℝ) :
    psi1Repaired μ α β r = 1 / (2 * μ * (1 + (β * r) ^ (2 * α)) ^ (1 / (2 * α))) := rfl

/-- Positivity of `psi1Repaired` for `μ > 0`, `β ≥ 0`, `r ≥ 0`. -/
theorem psi1Repaired_pos {μ α β r : ℝ} (hμ : 0 < μ) (hβ : 0 ≤ β) (hr : 0 ≤ r) :
    0 < psi1Repaired μ α β r := by
  rw [psi1Repaired_def]
  have h1 : 0 < 1 + (β * r) ^ (2 * α) := by
    linarith [Real.rpow_nonneg (mul_nonneg hβ hr) (2 * α)]
  positivity

@[simp, grind =]
theorem psi1Repaired_zero (μ : ℝ) {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    psi1Repaired μ α β 0 = 1 / (2 * μ) := by
  rw [psi1Repaired_def, mul_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hα), add_zero,
    Real.one_rpow, mul_one]

@[simp, grind =]
theorem psi1Repaired_beta_zero (μ : ℝ) {α : ℝ} (hα : α ≠ 0) (r : ℝ) :
    psi1Repaired μ α 0 r = 1 / (2 * μ) := by
  rw [psi1Repaired_def, zero_mul, Real.zero_rpow (mul_ne_zero two_ne_zero hα), add_zero,
    Real.one_rpow, mul_one]

private lemma mul_psi1Repaired_eq_of_pos {μ α β r : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hr : 0 < r) :
    r * psi1Repaired μ α β r =
      1 / (2 * μ * (r ^ (-(2 * α)) + β ^ (2 * α)) ^ (1 / (2 * α))) := by
  rw [psi1Repaired_def, mul_one_div]
  have hr_eq : r = (r ^ (2 * α)) ^ (1 / (2 * α)) := by
    rw [← Real.rpow_mul hr.le, mul_one_div_cancel (by positivity), Real.rpow_one]
  have hsum_eq : 1 + (β * r) ^ (2 * α) = r ^ (2 * α) * (r ^ (-(2 * α)) + β ^ (2 * α)) := by
    rw [Real.mul_rpow hβ hr.le, mul_add, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero,
      mul_comm (r ^ (2 * α)) (β ^ (2 * α))]
  have hbase_pos : 0 < r ^ (-(2 * α)) + β ^ (2 * α) := by
    linarith [Real.rpow_pos_of_pos hr (-(2 * α)), Real.rpow_nonneg hβ (2 * α)]
  rw [hsum_eq, Real.mul_rpow (Real.rpow_pos_of_pos hr (2 * α)).le hbase_pos.le, ← hr_eq]
  calc r / (2 * μ * (r * (r ^ (-(2 * α)) + β ^ (2 * α)) ^ (1 / (2 * α))))
      = r / (r * (2 * μ * (r ^ (-(2 * α)) + β ^ (2 * α)) ^ (1 / (2 * α)))) := by ring_nf
    _ = 1 / (2 * μ * (r ^ (-(2 * α)) + β ^ (2 * α)) ^ (1 / (2 * α))) := by
        rw [div_mul_eq_div_div, div_self hr.ne']

/-- For `μ > 0`, `α > 0`, `β ≥ 0`, the repaired constitutive stress-strain map
`r ↦ r * psi1Repaired μ α β r` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_mul_psi1Repaired {μ α β : ℝ} (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 ≤ β) :
    StrictMonoOn (fun r ↦ r * psi1Repaired μ α β r) (Ici 0) := by
  intro r₁ hr₁ r₂ _ hlt; dsimp only
  rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
  · rw [zero_mul]; exact mul_pos hlt (psi1Repaired_pos hμ hβ hlt.le)
  · have hr₂_pos : 0 < r₂ := hr₁_pos.trans hlt
    rw [mul_psi1Repaired_eq_of_pos hα hβ hr₁_pos, mul_psi1Repaired_eq_of_pos hα hβ hr₂_pos]
    have hneg_lt : r₂ ^ (-(2 * α)) < r₁ ^ (-(2 * α)) := by
      rw [Real.rpow_neg hr₂_pos.le, Real.rpow_neg hr₁_pos.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hr₁_pos _)
        (Real.rpow_lt_rpow hr₁_pos.le hlt (by positivity))
    have hbase₂_pos : 0 < r₂ ^ (-(2 * α)) + β ^ (2 * α) := by
      linarith [Real.rpow_pos_of_pos hr₂_pos (-(2 * α)), Real.rpow_nonneg hβ (2 * α)]
    have hpow_lt : (r₂ ^ (-(2 * α)) + β ^ (2 * α)) ^ (1 / (2 * α)) <
        (r₁ ^ (-(2 * α)) + β ^ (2 * α)) ^ (1 / (2 * α)) :=
      Real.rpow_lt_rpow hbase₂_pos.le (by linarith) (by positivity)
    exact one_div_lt_one_div_of_lt (by positivity)
      (by nlinarith [Real.rpow_pos_of_pos hbase₂_pos (1 / (2 * α))])

/-- For `μ > 0`, `α > 0`, `β > 0`, `r * psi1Repaired μ α β r → 1 / (2 * μ * β)` as `r → ∞`. -/
theorem tendsto_mul_psi1Repaired_atTop {μ α β : ℝ} (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun r ↦ r * psi1Repaired μ α β r) atTop (𝓝 (1 / (2 * μ * β))) := by
  have hbase : Tendsto (fun r : ℝ ↦ r ^ (-(2 * α)) + β ^ (2 * α)) atTop (𝓝 (β ^ (2 * α))) := by
    simpa using (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * α)).add tendsto_const_nhds
  have hbp : β ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hβ (2 * α)).ne'
  have houter : Tendsto (fun r : ℝ ↦ (r ^ (-(2 * α)) + β ^ (2 * α)) ^ (1 / (2 * α)))
      atTop (𝓝 β) := by
    have hc := (Real.continuousAt_rpow_const (β ^ (2 * α)) (1 / (2 * α)) (Or.inl hbp)).tendsto
    have heq : (β ^ (2 * α)) ^ (1 / (2 * α)) = β := by
      rw [← Real.rpow_mul hβ.le, mul_one_div_cancel (by positivity), Real.rpow_one]
    have hcomp := hc.comp hbase; rw [heq] at hcomp; exact hcomp
  have hden : Tendsto (fun r : ℝ ↦ 2 * μ * (r ^ (-(2 * α)) + β ^ (2 * α)) ^ (1 / (2 * α)))
      atTop (𝓝 (2 * μ * β)) := (tendsto_const_nhds (x := (2 * μ : ℝ))).mul houter
  refine ((tendsto_const_nhds (x := (1 : ℝ))).div hden (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (mul_psi1Repaired_eq_of_pos hα hβ.le hr).symm

/-- Uniform strain-limiting bound for the repaired constitutive law:
`0 ≤ r * psi1Repaired μ α β r ≤ 1 / (2 * μ * β)`. -/
theorem mul_psi1Repaired_le {μ α β r : ℝ} (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) (hr : 0 ≤ r) :
    r * psi1Repaired μ α β r ≤ 1 / (2 * μ * β) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [zero_mul]; positivity
  rw [mul_psi1Repaired_eq_of_pos hα hβ.le hr_pos]
  have hlt : β ^ (2 * α) ≤ r ^ (-(2 * α)) + β ^ (2 * α) := by
    linarith [Real.rpow_pos_of_pos hr_pos (-(2 * α))]
  have hbe : (β ^ (2 * α)) ^ (1 / (2 * α)) = β := by
    rw [← Real.rpow_mul hβ.le, mul_one_div_cancel (by positivity), Real.rpow_one]
  have hpow : β ≤ (r ^ (-(2 * α)) + β ^ (2 * α)) ^ (1 / (2 * α)) := calc
    β = (β ^ (2 * α)) ^ (1 / (2 * α)) := hbe.symm
    _ ≤ (r ^ (-(2 * α)) + β ^ (2 * α)) ^ (1 / (2 * α)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hβ.le _) hlt (by positivity)
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- The repaired constitutive map `T ↦ psi1Repaired μ α β (frobNorm T) • T` is strain-limiting
with sharp uniform bound `1 / (2 * μ * β)`. -/
theorem isStrainLimiting_psi1Repaired {d : ℕ} {μ α β : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) :
    IsStrainLimiting (fun T : Matrix (Fin d) (Fin d) ℝ ↦ psi1Repaired μ α β (frobNorm T) • T)
      (1 / (2 * μ * β)) := fun T _ ↦ by
  rw [frobNorm_smul, abs_of_pos (psi1Repaired_pos hμ hβ.le (frobNorm_nonneg T)), mul_comm]
  exact mul_psi1Repaired_le hμ hα hβ (frobNorm_nonneg T)

end Erratum1

end

end Papers.arxiv_2506_23249
