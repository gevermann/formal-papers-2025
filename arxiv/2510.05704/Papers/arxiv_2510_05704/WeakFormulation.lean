module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saugata Ghosh, Dambaru Bhatta, S. M.
   Mallikarjunaiah, "A finite element model for thermomechanical stress-strain fields in
   transversely isotropic strain-limiting materials", arXiv:2510.05704 (v1),
   https://arxiv.org/abs/2510.05704. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05704.Constitutive
public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Coupled Variational Weak Forms and Picard Linearization (`eq:wk1`–`eq:wk7`)

Formalizes Sections 5.1 and 5.3 of Ghosh, Bhatta, and Mallikarjunaiah (`arXiv:2510.05704v1`) over
`TauCeti.W1p`, `TauCeti.PDE.SobolevH1Vec`, and `TauCeti.PDE.MixedDirichletH1Vec` using standard Lean
axioms:

- **Thermal weak forms (`eq:wk1`, `eq:wk3`, `eq:wk4`)**: `thermalBilin`, `thermalBilinH10`, and
  `thermalRhs`.
- **Mechanical weak forms (`eq:wk2`, `eq:wk5`–`eq:wk7`)**: `vecValueLpL`, `symmStrainH1LpL`,
  `linearElasticityTIBilin`, `clampedLinearElasticityTIBilin`, `picardWeight`, `picardBilin`,
  `clampedPicardBilin`, `mechanicalSemilinear`, and `mechanicalThermalRhs`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_05704

open MeasureTheory TauCeti TopologicalSpace
open scoped InnerProductSpace Topology

private def realInnerBilinL {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] :
    H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪x, y⟫_ℝ
          map_add' := fun y₁ y₂ ↦ inner_add_right x y₁ y₂
          map_smul' := fun c y ↦ by simp [inner_smul_right] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ inner_add_left x₁ x₂ y
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by simp [inner_smul_left] }
    1 fun x y ↦ by simpa [one_mul] using abs_real_inner_le_norm x y

@[simp] private theorem realInnerBilinL_apply {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) : realInnerBilinL x y = ⟪x, y⟫_ℝ := rfl

private theorem norm_toLp_norm_eq {α E : Type*} [MeasurableSpace α] {m : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 m) :
    ‖(Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)‖ = ‖f‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [MemLp.norm_toLp_sq, ← Lp.integral_norm_sq_eq_norm_sq f]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp))

private theorem lp_add_four_ae {α E : Type*} [MeasurableSpace α] {m : Measure α}
    [NormedAddCommGroup E] (f₁ f₂ f₃ f₄ : Lp E 2 m) :
    ∀ᵐ x ∂m, ((f₁ + f₂) + (f₃ + f₄) : Lp E 2 m) x = (f₁ x + f₂ x) + (f₃ x + f₄ x) := by
  filter_upwards [Lp.coeFn_add (f₁ + f₂) (f₃ + f₄), Lp.coeFn_add f₁ f₂,
    Lp.coeFn_add f₃ f₄] with x h12 h1 h2
  rw [h12, Pi.add_apply, h1, h2, Pi.add_apply, Pi.add_apply]

private theorem integral_norm_mul_norm_le_lp {α E : Type*} [MeasurableSpace α] {m : Measure α}
    [NormedAddCommGroup E] (f g : Lp E 2 m) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂m ≤ ‖f‖ * ‖g‖ := by
  let nf := (Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)
  let ng := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
  have hin : ∫ x, ‖f x‖ * ‖g x‖ ∂m = ⟪nf, ng⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x hxf hxg
    rw [hxf, hxg, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  rw [hin, ← norm_toLp_norm_eq f, ← norm_toLp_norm_eq g]
  exact real_inner_le_norm nf ng

/-! ### Section 1: Thermal Weak Formulation (`eq:wk1`, `eq:wk3`, `eq:wk4`) -/

section ThermalForms

/-- Continuous thermal bilinear form $a_\theta(\theta, q) = \int_\Omega k\,\nabla\theta \cdot
\nabla q\,d\Omega$ on $W^{1,2}(\Omega)$. -/
def thermalBilin (k : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  k • realInnerBilinL.bilinearComp W1p.gradientL W1p.gradientL

@[simp] theorem thermalBilin_apply (k : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (θ q : W1p volume Ω 2) :
    thermalBilin k Ω θ q = k * ⟪W1p.gradient θ, W1p.gradient q⟫_ℝ := by
  simp only [thermalBilin, smul_apply, ContinuousLinearMap.bilinearComp_apply,
    W1p.gradientL_apply, realInnerBilinL_apply, smul_eq_mul]

theorem thermalBilin_integral (k : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (θ q : W1p volume Ω 2) :
    thermalBilin k Ω θ q =
      k * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪W1p.gradient θ x, W1p.gradient q x⟫_ℝ := by
  rw [thermalBilin_apply, L2.inner_def]

theorem thermalBilin_symm (k : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (θ q : W1p volume Ω 2) : thermalBilin k Ω θ q = thermalBilin k Ω q θ := by
  rw [thermalBilin_apply, thermalBilin_apply, real_inner_comm]

/-- Homogeneous Dirichlet restriction of `thermalBilin` to $W^{1,2}_0(\Omega)$. -/
def thermalBilinH10 (k : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2 →L[ℝ] ℝ :=
  (thermalBilin k Ω).bilinearComp
    (w1p0Submodule volume Ω 2).toSubmodule.subtypeL
    (w1p0Submodule volume Ω 2).toSubmodule.subtypeL

@[simp] theorem thermalBilinH10_apply (k : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (θ q : W1p0 volume Ω 2) :
    thermalBilinH10 k Ω θ q =
      k * ⟪W1p.gradient (θ : W1p volume Ω 2), W1p.gradient (q : W1p volume Ω 2)⟫_ℝ :=
  thermalBilin_apply k Ω (θ : W1p volume Ω 2) (q : W1p volume Ω 2)

theorem thermalBilinH10_symm (k : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (θ q : W1p0 volume Ω 2) : thermalBilinH10 k Ω θ q = thermalBilinH10 k Ω q θ := by
  simp only [thermalBilinH10_apply, real_inner_comm]

/-- Thermal load functional $l_\theta(q) = \int_\Omega Q q\,d\Omega$ for $Q \in L^2(\Omega)$. -/
def thermalRhs {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (Q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    StrongDual ℝ (W1p volume Ω 2) :=
  (realInnerBilinL Q).comp W1p.valueL

@[simp] theorem thermalRhs_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (Q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) (q : W1p volume Ω 2) :
    thermalRhs Q q = ⟪Q, W1p.value q⟫_ℝ := by
  simp only [thermalRhs, ContinuousLinearMap.comp_apply, W1p.valueL_apply, realInnerBilinL_apply]

theorem thermalRhs_integral {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (Q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) (q : W1p volume Ω 2) :
    thermalRhs Q q = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), Q x * W1p.value q x := by
  rw [thermalRhs_apply, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

end ThermalForms

/-! ### Section 3: Strain `L²` Embedding and Mechanical Weak Forms (`eq:wk2`, `eq:wk5`–`eq:wk7`) -/

section MechanicalForms

private def vecCoordEmbedL (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (i : Fin 2) :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))).compLpL 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).comp
      ((PiLp.proj 2 (fun _ : Fin 2 ↦
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) i).comp
        TauCeti.PDE.sobolevH1VecValueL)

/-- Continuous linear embedding of `TauCeti.PDE.sobolevH1VecValueL` into the Bochner `L²` space
`Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict Ω)`. -/
def vecValueLpL (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  vecCoordEmbedL Ω 0 + vecCoordEmbedL Ω 1

theorem vecValueLpL_apply_ae (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      vecValueLpL Ω u x = WithLp.toLp 2 (fun i : Fin 2 ↦ W1p.value (u i) x) := by
  have ht (i : Fin 2) : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      vecCoordEmbedL Ω i u x = W1p.value (u i) x • EuclideanSpace.single i (1 : ℝ) := by
    rw [vecCoordEmbedL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, TauCeti.PDE.sobolevH1VecValueL_apply]
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single i (1 : ℝ))).coeFn_compLpL (W1p.value (u i))
  have hsum : vecValueLpL Ω u = vecCoordEmbedL Ω 0 u + vecCoordEmbedL Ω 1 u := rfl
  rw [hsum]
  filter_upwards [Lp.coeFn_add (vecCoordEmbedL Ω 0 u) (vecCoordEmbedL Ω 1 u),
    ht 0, ht 1] with x hadd h0 h1
  rw [hadd, Pi.add_apply, h0, h1]; ext j; fin_cases j <;> simp

theorem norm_vecValueLpL (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ‖vecValueLpL Ω u‖ = ‖TauCeti.PDE.sobolevH1VecValueL u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq (vecValueLpL Ω u),
    TauCeti.PDE.norm_sobolevH1VecValueL_sq_eq]
  have hae : (fun x ↦ ‖vecValueLpL Ω u x‖ ^ 2) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ∑ i : Fin 2, (W1p.value (u i) x) ^ 2 := by
    filter_upwards [vecValueLpL_apply_ae Ω u] with x hx
    rw [hx, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hint (i : Fin 2) : Integrable (fun x ↦ (W1p.value (u i) x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ((Lp.memLp (W1p.value (u i))).norm.integrable_sq).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  exact Finset.sum_congr rfl fun i _ ↦ W1p.integral_value_sq_eq_norm_value_sq (u i)

theorem norm_vecValueLpL_le (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.PDE.SobolevH1Vec Ω) : ‖vecValueLpL Ω u‖ ≤ ‖u‖ := by
  rw [norm_vecValueLpL]; exact TauCeti.PDE.norm_sobolevH1VecValueL_le u

private def symmEntryEmbedL (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (i j : Fin 2) :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ]
      Lp Sym2Mat 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (((ContinuousLinearMap.id ℝ ℝ).smulRight (TauCeti.symmetricEntry i j)).compLpL 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).comp
      ((PiLp.proj 2 (fun _ : Fin 2 ↦
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) j).comp
        ((PiLp.proj 2 (fun _ : Fin 2 ↦ PiLp 2 (fun _ : Fin 2 ↦
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))) i).comp
          TauCeti.PDE.sobolevSymmStrainL))

/-- Continuous linear map sending a displacement field `u ∈ H¹(Ω; ℝ²)` to its symmetric strain
tensor field `ε(u) ∈ L²(Ω; Sym(ℝ^{2×2}))`. -/
def symmStrainH1LpL (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ]
      Lp Sym2Mat 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (symmEntryEmbedL Ω 0 0 + symmEntryEmbedL Ω 0 1) +
    (symmEntryEmbedL Ω 1 0 + symmEntryEmbedL Ω 1 1)

private theorem coe_smul_symmetricEntry_apply (c : ℝ) (i j a b : Fin 2) :
    ((c • TauCeti.symmetricEntry i j : Sym2Mat) : Matrix (Fin 2) (Fin 2) ℝ) a b =
      c * (TauCeti.symmetricEntry i j : Matrix (Fin 2) (Fin 2) ℝ) a b := by rfl

private theorem symmetricEntry_eval (i j a b : Fin 2) :
    (TauCeti.symmetricEntry i j : Matrix (Fin 2) (Fin 2) ℝ) a b =
      (1 / 2 : ℝ) * (if i = a ∧ j = b then 1 else 0) +
        (1 / 2 : ℝ) * (if j = a ∧ i = b then 1 else 0) := by
  rw [TauCeti.coe_symmetricEntry]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp <;> norm_num

private theorem lincomb_symmetricEntry_apply (c00 c01 c10 c11 : ℝ) (h01 : c01 = c10)
    (a b : Fin 2) :
    ((c00 • TauCeti.symmetricEntry 0 0 + c01 • TauCeti.symmetricEntry 0 1 +
      (c10 • TauCeti.symmetricEntry 1 0 + c11 • TauCeti.symmetricEntry 1 1) :
        Sym2Mat) : Matrix (Fin 2) (Fin 2) ℝ) a b =
      if a = 0 ∧ b = 0 then c00
      else if a = 0 ∧ b = 1 then c01
      else if a = 1 ∧ b = 0 then c10
      else c11 := by
  fin_cases a <;> fin_cases b <;>
    simp only [Submodule.coe_add, Matrix.add_apply, coe_smul_symmetricEntry_apply,
      symmetricEntry_eval] <;> norm_num <;> linarith

private theorem symmStrainH1LpL_apply (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    symmStrainH1LpL Ω u =
      (symmEntryEmbedL Ω 0 0 u + symmEntryEmbedL Ω 0 1 u) +
        (symmEntryEmbedL Ω 1 0 u + symmEntryEmbedL Ω 1 1 u) := by
  simp only [symmStrainH1LpL, add_apply]

private theorem symmEntryEmbedL_apply_ae (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (i j : Fin 2)
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      symmEntryEmbedL Ω i j u x =
        TauCeti.PDE.sobolevSymmStrainL u i j x • TauCeti.symmetricEntry i j := by
  rw [symmEntryEmbedL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply, PiLp.proj_apply]
  exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (TauCeti.symmetricEntry i j)).coeFn_compLpL _

theorem symmStrainH1LpL_entry_ae (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ a b : Fin 2,
        (symmStrainH1LpL Ω u x : Matrix (Fin 2) (Fin 2) ℝ) a b =
          TauCeti.PDE.sobolevSymmStrainL u a b x := by
  have hsym01 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.PDE.sobolevSymmStrainL u 0 1 x = TauCeti.PDE.sobolevSymmStrainL u 1 0 x := by
    rw [TauCeti.PDE.sobolevSymmStrainL_symm u 0 1]; exact Filter.Eventually.of_forall fun _ ↦ rfl
  rw [symmStrainH1LpL_apply]
  filter_upwards [lp_add_four_ae (symmEntryEmbedL Ω 0 0 u) (symmEntryEmbedL Ω 0 1 u)
    (symmEntryEmbedL Ω 1 0 u) (symmEntryEmbedL Ω 1 1 u),
    symmEntryEmbedL_apply_ae Ω 0 0 u, symmEntryEmbedL_apply_ae Ω 0 1 u,
    symmEntryEmbedL_apply_ae Ω 1 0 u, symmEntryEmbedL_apply_ae Ω 1 1 u, hsym01]
    with x hadd h00 h01 h10 h11 hsym a b
  have hv : ((symmEntryEmbedL Ω 0 0 u + symmEntryEmbedL Ω 0 1 u) +
      (symmEntryEmbedL Ω 1 0 u + symmEntryEmbedL Ω 1 1 u) :
        Lp Sym2Mat 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) x =
      TauCeti.PDE.sobolevSymmStrainL u 0 0 x • TauCeti.symmetricEntry 0 0 +
      TauCeti.PDE.sobolevSymmStrainL u 0 1 x • TauCeti.symmetricEntry 0 1 +
      (TauCeti.PDE.sobolevSymmStrainL u 1 0 x • TauCeti.symmetricEntry 1 0 +
      TauCeti.PDE.sobolevSymmStrainL u 1 1 x • TauCeti.symmetricEntry 1 1) := by
    simp only [hadd, h00, h01, h10, h11]
  rw [hv, lincomb_symmetricEntry_apply _ _ _ _ hsym a b]
  fin_cases a <;> fin_cases b <;> rfl

theorem norm_symmStrainH1LpL (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ‖symmStrainH1LpL Ω u‖ = ‖TauCeti.PDE.sobolevSymmStrainL u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq (symmStrainH1LpL Ω u), PiLp.norm_sq_eq_of_L2]
  have hae : (fun x ↦ ‖symmStrainH1LpL Ω u x‖ ^ 2) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2, (TauCeti.PDE.sobolevSymmStrainL u i j x) ^ 2 := by
    filter_upwards [symmStrainH1LpL_entry_ae Ω u] with x hx
    rw [← real_inner_self_eq_norm_sq, sym_inner_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hx i j, sq]
  have hint (i j : Fin 2) : Integrable (fun x ↦ (TauCeti.PDE.sobolevSymmStrainL u i j x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ((Lp.memLp (TauCeti.PDE.sobolevSymmStrainL u i j)).norm.integrable_sq).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hs (i : Fin 2) : Integrable
      (fun x ↦ ∑ j : Fin 2, (TauCeti.PDE.sobolevSymmStrainL u i j x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    simp only [Fin.sum_univ_two]; exact (hint i 0).add (hint i 1)
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun i _ ↦ hs i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2, integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.PDE.sobolevSymmStrainL u i j)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])

theorem norm_symmStrainH1LpL_le (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.PDE.SobolevH1Vec Ω) : ‖symmStrainH1LpL Ω u‖ ≤ ‖u‖ := by
  rw [norm_symmStrainH1LpL]
  refine (TauCeti.PDE.norm_sobolevSymmStrainL_le_norm_sobolevGradL u).trans
    (le_of_sq_le_sq ?_ (norm_nonneg u))
  have hu := TauCeti.PDE.norm_sobolevH1Vec_sq_eq u
  linarith [sq_nonneg ‖TauCeti.PDE.sobolevH1VecValueL u‖]

/-- Linear transversely isotropic elasticity bilinear form (`b = 0` Picard step):
$(u, v) \mapsto \int_\Omega \mathbb{E}[\boldsymbol{\epsilon}(u)] :
\boldsymbol{\epsilon}(v)\,d\Omega$. -/
def linearElasticityTIBilin (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ :=
  realInnerBilinL.bilinearComp
    (((elasticityCLM μ lam γ m).compLpL 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).comp (symmStrainH1LpL Ω))
    (symmStrainH1LpL Ω)

@[simp] theorem linearElasticityTIBilin_apply (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    linearElasticityTIBilin μ lam γ m Ω u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v x⟫_ℝ := by
  simp only [linearElasticityTIBilin, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, realInnerBilinL_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(elasticityCLM μ lam γ m).coeFn_compLpL (symmStrainH1LpL Ω u)] with x hx
  rw [hx, elasticityCLM_apply]

theorem linearElasticityTIBilin_symm (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    linearElasticityTIBilin μ lam γ m Ω u v = linearElasticityTIBilin μ lam γ m Ω v u := by
  rw [linearElasticityTIBilin_apply, linearElasticityTIBilin_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [elasticityOp_symm, real_inner_comm])

theorem integrable_elasticityOp_strain_inner {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (u : TauCeti.PDE.SobolevH1Vec Ω) :
    Integrable (fun x ↦ ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x),
      symmStrainH1LpL Ω u x⟫_ℝ) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let L : Lp Sym2Mat 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (elasticityCLM μ lam γ m).compLpL 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (symmStrainH1LpL Ω u)
  have hae : (fun x ↦ ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x),
      symmStrainH1LpL Ω u x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ ⟪symmStrainH1LpL Ω u x, L x⟫_ℝ := by
    filter_upwards [(elasticityCLM μ lam γ m).coeFn_compLpL (symmStrainH1LpL Ω u)] with x hx
    rw [hx, elasticityCLM_apply, real_inner_comm]
  exact (L2.integrable_inner _ _).congr hae.symm

/-- Clamped restriction of `linearElasticityTIBilin` to `MixedDirichletH1Vec`. -/
def clampedLinearElasticityTIBilin {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (ΓD : Set (EuclideanSpace ℝ (Fin 2))) (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.MixedDirichletH1Vec Nat.zero_lt_two hΩ ΓD →L[ℝ]
      TauCeti.PDE.MixedDirichletH1Vec Nat.zero_lt_two hΩ ΓD →L[ℝ] ℝ :=
  (linearElasticityTIBilin μ lam γ m Ω).bilinearComp
    (TauCeti.PDE.mixedDirichletSubmodule Nat.zero_lt_two hΩ ΓD).subtypeL
    (TauCeti.PDE.mixedDirichletSubmodule Nat.zero_lt_two hΩ ΓD).subtypeL

@[simp] theorem clampedLinearElasticityTIBilin_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (ΓD : Set (EuclideanSpace ℝ (Fin 2))) (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (u v : TauCeti.PDE.MixedDirichletH1Vec Nat.zero_lt_two hΩ ΓD) :
    clampedLinearElasticityTIBilin hΩ ΓD μ lam γ m u v =
      linearElasticityTIBilin μ lam γ m Ω (u : TauCeti.PDE.SobolevH1Vec Ω)
        (v : TauCeti.PDE.SobolevH1Vec Ω) := by
  rfl

theorem clampedLinearElasticityTIBilin_symm {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (ΓD : Set (EuclideanSpace ℝ (Fin 2))) (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (u v : TauCeti.PDE.MixedDirichletH1Vec Nat.zero_lt_two hΩ ΓD) :
    clampedLinearElasticityTIBilin hΩ ΓD μ lam γ m u v =
      clampedLinearElasticityTIBilin hΩ ΓD μ lam γ m v u :=
  linearElasticityTIBilin_symm μ lam γ m Ω u v

/-- Pointwise Picard linearization weight
$w_n(\mathbf{x}) = (1 - (b\|\mathbb{E}^{1/2}[\boldsymbol{\epsilon}(\mathbf{u}_n)
(\mathbf{x})]\|)^a)^{-1/a}$. -/
def picardWeight (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u_prev : TauCeti.PDE.SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - (b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖) ^ a) ^ (-(1 / a))

theorem picardWeight_def (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u_prev : TauCeti.PDE.SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin 2)) :
    picardWeight a b μ lam γ m Ω u_prev x =
      (1 - (b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖) ^ a) ^ (-(1 / a)) := by
  rw [picardWeight]

@[simp] theorem picardWeight_zero_b {a : ℝ} (ha : 0 < a) (μ lam γ : ℝ)
    (m : EuclideanSpace ℝ (Fin 2)) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u_prev : TauCeti.PDE.SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin 2)) :
    picardWeight a 0 μ lam γ m Ω u_prev x = 1 := by
  rw [picardWeight_def, zero_mul, Real.zero_rpow ha.ne', sub_zero, Real.one_rpow]

private theorem picardWeight_aestronglyMeasurable (a b μ lam γ : ℝ)
    (m : EuclideanSpace ℝ (Fin 2)) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u_prev : TauCeti.PDE.SobolevH1Vec Ω) :
    AEStronglyMeasurable (picardWeight a b μ lam γ m Ω u_prev)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hm : AEStronglyMeasurable (fun x ↦
      (1 - (b * ‖elasticitySqrtCLM μ lam γ m (symmStrainH1LpL Ω u_prev x)‖) ^ a) ^ (-(1 / a)))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (((measurable_const.sub ((measurable_id.pow_const a).comp
      (measurable_const.mul measurable_norm))).pow_const (-(1 / a))).comp_aemeasurable
      ((elasticitySqrtCLM μ lam γ m).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (symmStrainH1LpL Ω u_prev))).aemeasurable).aestronglyMeasurable
  exact hm.congr (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [elasticitySqrtCLM_apply, ← picardWeight_def])

theorem picardWeight_ae_bounds {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (m : EuclideanSpace ℝ (Fin 2)) {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u_prev : TauCeti.PDE.SobolevH1Vec Ω) {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_lt : δ < 1)
    (hδ_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖ ≤ δ) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      1 ≤ picardWeight a b μ lam γ m Ω u_prev x ∧
      picardWeight a b μ lam γ m Ω u_prev x ≤ (1 - δ ^ a) ^ (-(1 / a)) := by
  have hden : 0 < 1 - δ ^ a := sub_pos.mpr (Real.rpow_lt_one hδ_nn hδ_lt ha)
  have hneg : -(1 / a) ≤ 0 := neg_nonpos.mpr (one_div_nonneg.mpr ha.le)
  filter_upwards [hδ_ae] with x hx
  have hnn : 0 ≤ b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖ :=
    mul_nonneg hb (norm_nonneg _)
  have hpos : 0 < 1 - (b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖) ^ a :=
    sub_pos.mpr (Real.rpow_lt_one hnn (hx.trans_lt hδ_lt) ha)
  rw [picardWeight_def]
  refine ⟨?_, Real.rpow_le_rpow_of_nonpos hden
    (sub_le_sub_left (Real.rpow_le_rpow hnn hx ha.le) 1) hneg⟩
  conv_lhs => rw [← Real.one_rpow (-(1 / a))]
  exact Real.rpow_le_rpow_of_nonpos hpos (sub_le_self 1 (Real.rpow_nonneg hnn a)) hneg

theorem picard_integrand_integrable_and_bound {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u_prev : TauCeti.PDE.SobolevH1Vec Ω)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖ ≤ δ)
    (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    Integrable (fun x ↦ picardWeight a b μ lam γ m Ω u_prev x *
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    ‖∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), picardWeight a b μ lam γ m Ω u_prev x *
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v x⟫_ℝ‖ ≤
      (1 - δ ^ a) ^ (-(1 / a)) * elasticityLamMax μ lam γ * ‖u‖ * ‖v‖ := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  let C : ℝ := (1 - δ ^ a) ^ (-(1 / a)) * elasticityLamMax μ lam γ
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg
    (sub_nonneg.mpr (Real.rpow_lt_one hδ_nn hδ_lt ha).le) _) (elasticityLamMax_pos hSPD).le
  have hmaj : Integrable (fun x ↦ C * (‖symmStrainH1LpL Ω u x‖ * ‖symmStrainH1LpL Ω v x‖)) μΩ :=
    ((Lp.memLp (symmStrainH1LpL Ω u)).norm.integrable_mul
      (Lp.memLp (symmStrainH1LpL Ω v)).norm).const_mul C
  have hpt : ∀ᵐ x ∂μΩ,
      ‖picardWeight a b μ lam γ m Ω u_prev x *
          ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v x⟫_ℝ‖ ≤
        C * (‖symmStrainH1LpL Ω u x‖ * ‖symmStrainH1LpL Ω v x‖) := by
    filter_upwards [picardWeight_ae_bounds ha hb m u_prev hδ_nn hδ_lt hδ_ae] with x ⟨hw1, hw2⟩
    have hw_nn : 0 ≤ picardWeight a b μ lam γ m Ω u_prev x := zero_le_one.trans hw1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
    have h1 : |⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v x⟫_ℝ| ≤
        elasticityLamMax μ lam γ * (‖symmStrainH1LpL Ω u x‖ * ‖symmStrainH1LpL Ω v x‖) :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
        (norm_elasticityOp_le hSPD hm _) (norm_nonneg _)).trans_eq (mul_assoc _ _ _))
    exact (mul_le_mul hw2 h1 (abs_nonneg _) (hw_nn.trans hw2)).trans_eq (mul_assoc _ _ _).symm
  have hinner : AEStronglyMeasurable (fun x ↦
      ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v x⟫_ℝ) μΩ :=
    (((elasticityCLM μ lam γ m).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (symmStrainH1LpL Ω u))).inner (𝕜 := ℝ)
      (Lp.aestronglyMeasurable (symmStrainH1LpL Ω v))).congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [elasticityCLM_apply])
  have hmeas := (picardWeight_aestronglyMeasurable a b μ lam γ m Ω u_prev).mul hinner
  refine ⟨hmaj.mono' hmeas hpt, (norm_integral_le_of_norm_le hmaj hpt).trans ?_⟩
  rw [integral_const_mul, mul_assoc C]
  exact mul_le_mul_of_nonneg_left ((integral_norm_mul_norm_le_lp (symmStrainH1LpL Ω u)
    (symmStrainH1LpL Ω v)).trans (mul_le_mul (norm_symmStrainH1LpL_le Ω u)
      (norm_symmStrainH1LpL_le Ω v) (norm_nonneg _) (norm_nonneg _))) hC

private theorem picard_integral_add_right {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u_prev : TauCeti.PDE.SobolevH1Vec Ω)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖ ≤ δ)
    (u v₁ v₂ : TauCeti.PDE.SobolevH1Vec Ω) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), picardWeight a b μ lam γ m Ω u_prev x *
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω (v₁ + v₂) x⟫_ℝ) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), picardWeight a b μ lam γ m Ω u_prev x *
          ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v₁ x⟫_ℝ) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), picardWeight a b μ lam γ m Ω u_prev x *
          ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v₂ x⟫_ℝ := by
  have hv : symmStrainH1LpL Ω (v₁ + v₂) = symmStrainH1LpL Ω v₁ + symmStrainH1LpL Ω v₂ :=
    map_add _ v₁ v₂
  have hae : (fun x ↦ picardWeight a b μ lam γ m Ω u_prev x *
      ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω (v₁ + v₂) x⟫_ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ picardWeight a b μ lam γ m Ω u_prev x *
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v₁ x⟫_ℝ +
        picardWeight a b μ lam γ m Ω u_prev x *
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v₂ x⟫_ℝ := by
    filter_upwards [Lp.coeFn_add (symmStrainH1LpL Ω v₁) (symmStrainH1LpL Ω v₂)] with x hx
    rw [hv, hx, Pi.add_apply]
    exact (congrArg (picardWeight a b μ lam γ m Ω u_prev x * ·)
      (inner_add_right _ _ _)).trans (mul_add _ _ _)
  exact (integral_congr_ae hae).trans (integral_add
    (picard_integrand_integrable_and_bound ha hb hSPD hm u_prev hδ_lt hδ_nn hδ_ae u v₁).1
    (picard_integrand_integrable_and_bound ha hb hSPD hm u_prev hδ_lt hδ_nn hδ_ae u v₂).1)

private theorem picard_integral_smul_right (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u_prev : TauCeti.PDE.SobolevH1Vec Ω)
    (c : ℝ) (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), picardWeight a b μ lam γ m Ω u_prev x *
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω (c • v) x⟫_ℝ) =
      c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), picardWeight a b μ lam γ m Ω u_prev x *
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v x⟫_ℝ := by
  have hv : symmStrainH1LpL Ω (c • v) = c • symmStrainH1LpL Ω v := map_smul _ c v
  have hae : (fun x ↦ picardWeight a b μ lam γ m Ω u_prev x *
      ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω (c • v) x⟫_ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ c * (picardWeight a b μ lam γ m Ω u_prev x *
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v x⟫_ℝ) := by
    filter_upwards [Lp.coeFn_smul c (symmStrainH1LpL Ω v)] with x hx
    rw [hv, hx, Pi.smul_apply, real_inner_smul_right]
    exact mul_left_comm _ _ _
  exact (integral_congr_ae hae).trans (integral_const_mul c _)

private theorem picard_integral_add_left {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u_prev : TauCeti.PDE.SobolevH1Vec Ω)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖ ≤ δ)
    (u₁ u₂ v : TauCeti.PDE.SobolevH1Vec Ω) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), picardWeight a b μ lam γ m Ω u_prev x *
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω (u₁ + u₂) x), symmStrainH1LpL Ω v x⟫_ℝ) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), picardWeight a b μ lam γ m Ω u_prev x *
          ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u₁ x), symmStrainH1LpL Ω v x⟫_ℝ) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), picardWeight a b μ lam γ m Ω u_prev x *
          ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u₂ x), symmStrainH1LpL Ω v x⟫_ℝ := by
  have hu : symmStrainH1LpL Ω (u₁ + u₂) = symmStrainH1LpL Ω u₁ + symmStrainH1LpL Ω u₂ :=
    map_add _ u₁ u₂
  have hae : (fun x ↦ picardWeight a b μ lam γ m Ω u_prev x *
      ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω (u₁ + u₂) x), symmStrainH1LpL Ω v x⟫_ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ picardWeight a b μ lam γ m Ω u_prev x *
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u₁ x), symmStrainH1LpL Ω v x⟫_ℝ +
        picardWeight a b μ lam γ m Ω u_prev x *
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u₂ x), symmStrainH1LpL Ω v x⟫_ℝ := by
    filter_upwards [Lp.coeFn_add (symmStrainH1LpL Ω u₁) (symmStrainH1LpL Ω u₂)] with x hx
    rw [hu, hx, Pi.add_apply]
    have heq : ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u₁ x + symmStrainH1LpL Ω u₂ x),
        symmStrainH1LpL Ω v x⟫_ℝ =
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u₁ x), symmStrainH1LpL Ω v x⟫_ℝ +
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u₂ x), symmStrainH1LpL Ω v x⟫_ℝ :=
      (congrArg (⟪·, symmStrainH1LpL Ω v x⟫_ℝ) (map_add _ _ _)).trans (inner_add_left _ _ _)
    exact (congrArg (picardWeight a b μ lam γ m Ω u_prev x * ·) heq).trans (mul_add _ _ _)
  exact (integral_congr_ae hae).trans (integral_add
    (picard_integrand_integrable_and_bound ha hb hSPD hm u_prev hδ_lt hδ_nn hδ_ae u₁ v).1
    (picard_integrand_integrable_and_bound ha hb hSPD hm u_prev hδ_lt hδ_nn hδ_ae u₂ v).1)

private theorem picard_integral_smul_left (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u_prev : TauCeti.PDE.SobolevH1Vec Ω)
    (c : ℝ) (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), picardWeight a b μ lam γ m Ω u_prev x *
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω (c • u) x), symmStrainH1LpL Ω v x⟫_ℝ) =
      c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), picardWeight a b μ lam γ m Ω u_prev x *
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v x⟫_ℝ := by
  have hu : symmStrainH1LpL Ω (c • u) = c • symmStrainH1LpL Ω u := map_smul _ c u
  have hae : (fun x ↦ picardWeight a b μ lam γ m Ω u_prev x *
      ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω (c • u) x), symmStrainH1LpL Ω v x⟫_ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ c * (picardWeight a b μ lam γ m Ω u_prev x *
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v x⟫_ℝ) := by
    filter_upwards [Lp.coeFn_smul c (symmStrainH1LpL Ω u)] with x hx
    rw [hu, hx, Pi.smul_apply, map_smul, real_inner_smul_left]
    exact mul_left_comm _ _ _
  exact (integral_congr_ae hae).trans (integral_const_mul c _)

/-- Linearized Picard-step bilinear form (`eq:wk7`):
$(u, v) \mapsto \int_\Omega w_n(\mathbf{x})\,
\mathbb{E}[\boldsymbol{\epsilon}(u)] : \boldsymbol{\epsilon}(v)\,d\Omega$. -/
def picardBilin {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u_prev : TauCeti.PDE.SobolevH1Vec Ω)
    (hδ : ∃ δ : ℝ, δ < 1 ∧ 0 ≤ δ ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖ ≤ δ) :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
            picardWeight a b μ lam γ m Ω u_prev x *
              ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v x⟫_ℝ
          map_add' := fun v₁ v₂ ↦
            picard_integral_add_right ha hb hSPD hm u_prev hδ.choose_spec.1 hδ.choose_spec.2.1
              hδ.choose_spec.2.2 u v₁ v₂
          map_smul' := fun c v ↦
            picard_integral_smul_right a b μ lam γ m u_prev c u v }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦
        picard_integral_add_left ha hb hSPD hm u_prev hδ.choose_spec.1 hδ.choose_spec.2.1
          hδ.choose_spec.2.2 u₁ u₂ v
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦
        picard_integral_smul_left a b μ lam γ m u_prev c u v }
    ((1 - hδ.choose ^ a) ^ (-(1 / a)) * elasticityLamMax μ lam γ)
    fun u v ↦ (picard_integrand_integrable_and_bound ha hb hSPD hm u_prev
      hδ.choose_spec.1 hδ.choose_spec.2.1 hδ.choose_spec.2.2 u v).2

@[simp] theorem picardBilin_apply {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u_prev : TauCeti.PDE.SobolevH1Vec Ω)
    (hδ : ∃ δ : ℝ, δ < 1 ∧ 0 ≤ δ ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖ ≤ δ)
    (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    picardBilin ha hb hSPD hm u_prev hδ u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        picardWeight a b μ lam γ m Ω u_prev x *
          ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v x⟫_ℝ := by
  rfl

theorem picardBilin_symm {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u_prev : TauCeti.PDE.SobolevH1Vec Ω)
    (hδ : ∃ δ : ℝ, δ < 1 ∧ 0 ≤ δ ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖ ≤ δ)
    (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    picardBilin ha hb hSPD hm u_prev hδ u v = picardBilin ha hb hSPD hm u_prev hδ v u := by
  rw [picardBilin_apply, picardBilin_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [elasticityOp_symm, real_inner_comm])

/-- Setting `b = 0` in `picardBilin` recovers `linearElasticityTIBilin`. -/
theorem picardBilin_zero_b_eq_linearElasticityTIBilin {a μ lam γ : ℝ} (ha : 0 < a)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u_prev : TauCeti.PDE.SobolevH1Vec Ω)
    (hδ : ∃ δ : ℝ, δ < 1 ∧ 0 ≤ δ ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (0 : ℝ) * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖ ≤ δ) :
    picardBilin ha (le_refl 0) hSPD hm u_prev hδ = linearElasticityTIBilin μ lam γ m Ω := by
  ext u v; rw [picardBilin_apply, linearElasticityTIBilin_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [picardWeight_zero_b ha, one_mul])

/-- Clamped restriction of `picardBilin` to `MixedDirichletH1Vec`. -/
def clampedPicardBilin {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (ΓD : Set (EuclideanSpace ℝ (Fin 2))) {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (u_prev : TauCeti.PDE.SobolevH1Vec Ω)
    (hδ : ∃ δ : ℝ, δ < 1 ∧ 0 ≤ δ ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖ ≤ δ) :
    TauCeti.PDE.MixedDirichletH1Vec Nat.zero_lt_two hΩ ΓD →L[ℝ]
      TauCeti.PDE.MixedDirichletH1Vec Nat.zero_lt_two hΩ ΓD →L[ℝ] ℝ :=
  (picardBilin ha hb hSPD hm u_prev hδ).bilinearComp
    (TauCeti.PDE.mixedDirichletSubmodule Nat.zero_lt_two hΩ ΓD).subtypeL
    (TauCeti.PDE.mixedDirichletSubmodule Nat.zero_lt_two hΩ ΓD).subtypeL

@[simp] theorem clampedPicardBilin_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (ΓD : Set (EuclideanSpace ℝ (Fin 2))) {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (u_prev : TauCeti.PDE.SobolevH1Vec Ω)
    (hδ : ∃ δ : ℝ, δ < 1 ∧ 0 ≤ δ ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖ ≤ δ)
    (u v : TauCeti.PDE.MixedDirichletH1Vec Nat.zero_lt_two hΩ ΓD) :
    clampedPicardBilin hΩ ΓD ha hb hSPD hm u_prev hδ u v =
      picardBilin ha hb hSPD hm u_prev hδ
        (u : TauCeti.PDE.SobolevH1Vec Ω) (v : TauCeti.PDE.SobolevH1Vec Ω) := by
  rfl

theorem clampedPicardBilin_symm {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (ΓD : Set (EuclideanSpace ℝ (Fin 2))) {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (u_prev : TauCeti.PDE.SobolevH1Vec Ω)
    (hδ : ∃ δ : ℝ, δ < 1 ∧ 0 ≤ δ ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖ ≤ δ)
    (u v : TauCeti.PDE.MixedDirichletH1Vec Nat.zero_lt_two hΩ ΓD) :
    clampedPicardBilin hΩ ΓD ha hb hSPD hm u_prev hδ u v =
      clampedPicardBilin hΩ ΓD ha hb hSPD hm u_prev hδ v u :=
  picardBilin_symm ha hb hSPD hm u_prev hδ u v

/-- Nonlinear mechanical semilinear form (`eq:wk5`):
$a(\mathbf{u}; \mathbf{v}) = \int_\Omega
\boldsymbol{\sigma}(\boldsymbol{\epsilon}(\mathbf{u})) : \boldsymbol{\epsilon}(\mathbf{v})\,
d\Omega$. -/
def mechanicalSemilinear (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u v : TauCeti.PDE.SobolevH1Vec Ω) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
    ⟪stressInverse a b μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v x⟫_ℝ

theorem mechanicalSemilinear_def (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    mechanicalSemilinear a b μ lam γ m Ω u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪stressInverse a b μ lam γ m (symmStrainH1LpL Ω u x), symmStrainH1LpL Ω v x⟫_ℝ := by
  rw [mechanicalSemilinear]

theorem picardBilin_self_eq_mechanicalSemilinear {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u : TauCeti.PDE.SobolevH1Vec Ω)
    (hδ : ∃ δ : ℝ, δ < 1 ∧ 0 ≤ δ ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u x)‖ ≤ δ)
    (v : TauCeti.PDE.SobolevH1Vec Ω) :
    picardBilin ha hb hSPD hm u hδ u v = mechanicalSemilinear a b μ lam γ m Ω u v := by
  rw [picardBilin_apply, mechanicalSemilinear_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [stressInverse_def, real_inner_smul_left, picardWeight_def])

/-- Mechanical thermal load functional (`eq:wk6`):
$l(\theta; \mathbf{v}) = -\int_\Omega (\alpha\nabla\theta)\cdot \mathbf{v}\,d\Omega$. -/
def mechanicalThermalRhs (αT lam μ : ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (θ : W1p volume Ω 2) : StrongDual ℝ (TauCeti.PDE.SobolevH1Vec Ω) :=
  (-(thermalBulkCoeff αT lam μ)) • ((realInnerBilinL (W1p.gradient θ)).comp (vecValueLpL Ω))

@[simp] theorem mechanicalThermalRhs_apply (αT lam μ : ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (θ : W1p volume Ω 2) (v : TauCeti.PDE.SobolevH1Vec Ω) :
    mechanicalThermalRhs αT lam μ θ v =
      -(thermalBulkCoeff αT lam μ) * ⟪W1p.gradient θ, vecValueLpL Ω v⟫_ℝ := by
  simp only [mechanicalThermalRhs, smul_apply, ContinuousLinearMap.comp_apply,
    realInnerBilinL_apply, smul_eq_mul]

theorem mechanicalThermalRhs_integral (αT lam μ : ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (θ : W1p volume Ω 2) (v : TauCeti.PDE.SobolevH1Vec Ω) :
    mechanicalThermalRhs αT lam μ θ v =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪thermalBulkCoeff αT lam μ • W1p.gradient θ x, vecValueLpL Ω v x⟫_ℝ := by
  rw [mechanicalThermalRhs_apply, L2.inner_def, neg_mul, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [real_inner_smul_left])

end MechanicalForms

end Papers.arxiv_2510_05704
