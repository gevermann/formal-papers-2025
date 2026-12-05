module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction
public import Papers.arxiv_2505_22589.GeneralSpheresFlow

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# Target-Space Isometry Reduction and $\mathbb{Z}_2$ Outer Automorphism Symmetry Breaking

This module formalizes the concluding Section 4 remark added in `arXiv:2505.22589v2` of Bychkov
and Litvinov, *On dual regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models*, proved
under standard Lean axioms:

1. **Target-space $\mathrm{U}(1)^{N-1}$ vs $\mathrm{U}(1)^N$ Killing-shift symmetry reduction on
   $\mathbb{S}^{2N-1}$ ($N = m + 1 \ge 2$, $m \ge 1$)**: real metric matrices `ybOddMetricReal` and
   `dualOddMetricReal` on open regular charts `ybOddRegularOpen` and `dualOddRegularOpen`, genuine
   `TauCeti.Manifold.ContMDiffNondegenerateMetric` structures `ybOddNondegenMetric` and
   `dualOddNondegenMetric`, exact characterization of constant coordinate-shift Killing fields
   (`ybOdd_constShift_isKillingField_iff`, `dualOdd_constShift_isKillingField_iff`), cyclic-shift
   local isometries (`ybOdd_shift_isLocalIsometry`, `dualOdd_shift_isLocalIsometry`), shift
   invariance of `(B, V, \omega)`, and the dimension reduction
   `dualOdd_one_fewer_killing_shift` ($m$ vs $m + 1$, with $\mathbb{S}^3$ and $\mathbb{S}^5$
   specializations).
2. **Lie-algebraic $\mathbb{Z}_2$ outer automorphism symmetry breaking on $\mathfrak{so}(2N)$**:
   reflection matrix `soReflectionMat` ($\det = -1$), involutive outer automorphism
   `soOuterReflection`, Lie algebra isomorphism `soOuterFixedEquivSoOdd` from its fixed-point
   subalgebra `soOuterFixedSubalgebra` to $\mathfrak{so}(2N - 1)$, and Cartan torus dimension
   reduction from $N$ to $N - 1$ (`soCartanSubalgebra_one_fewer_fixed`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Bundle Matrix Set TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

/-! ### 0. Open-Chart Nondegenerate Metric and Constant-Shift Killing Bridge -/

/-- Constant coordinate-shift vector field $\sum_r v_r \partial_r$ on an open coordinate chart
`U : Opens (Fin n → ℝ)`. -/
def constShiftVectorField {n : ℕ} (U : Opens (Fin n → ℝ)) (v : Fin n → ℝ) (x : U) :
    TangentSpace 𝓘(ℝ, Fin n → ℝ) x :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x).symm
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Fin n → ℝ)).symm v)

theorem constShiftVectorField_def {n : ℕ} (U : Opens (Fin n → ℝ)) (v : Fin n → ℝ) :
    constShiftVectorField U v = fun x : U ↦ (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x).symm
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Fin n → ℝ)).symm v) := by rfl

@[simp] theorem constShiftVectorField_apply {n : ℕ} (U : Opens (Fin n → ℝ)) (v : Fin n → ℝ)
    (x : U) : constShiftVectorField U v x =
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Fin n → ℝ)).symm v) := by rfl

private def matCLMBilin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, ∑ j, M i j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j))

private lemma matCLMBilin_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    matCLMBilin M u v = ∑ i, ∑ j, M i j * u i * v j := by
  simp only [matCLMBilin, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private def tangentBilinModel {n : ℕ} (G : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
    (y : Fin n → ℝ) :
    TangentSpace 𝓘(ℝ, Fin n → ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℝ) y →L[ℝ] ℝ :=
  let e := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
  e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (G y)

private lemma tangentBilinModel_apply {n : ℕ}
    (G : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (y : Fin n → ℝ)
    (v w : TangentSpace 𝓘(ℝ, Fin n → ℝ) y) : tangentBilinModel G y v w =
      G y (NormedSpace.fromTangentSpace (𝕜 := ℝ) y v)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y w) := by simp [tangentBilinModel]

private def openChartMetricOfMatrix {n : ℕ} (U : Opens (Fin n → ℝ))
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsym : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin n → ℝ)) (M := U) where
  toContMDiffSection :=
    ⟨restrictOpenTangentSpaceBilinear (tangentBilinModel (fun x ↦ matCLMBilin (M x))) U, fun x ↦ by
      refine contMDiffAt_restrictOpenTangentSpaceBilinear ?_
      have hG : ContDiffOn ℝ ∞ (fun y ↦ matCLMBilin (M y)) U := by
        unfold matCLMBilin
        exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hM i j).smul contDiffOn_const
      rw [Bundle.contMDiffAt_section_iff]
      refine (hG.contDiffAt (U.isOpen.mem_nhds x.2)).contMDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ ?_)
      have hyb : y ∈ (trivializationAt (Fin n → ℝ)
          (TangentSpace 𝓘(ℝ, Fin n → ℝ)) (x : Fin n → ℝ)).baseSet := by simp
      ext v w; dsimp only; rw [hom_trivializationAt_apply]; dsimp only
      rw [← tangentBilinFormInCoordinates_def (I := 𝓘(ℝ, Fin n → ℝ)) (x : Fin n → ℝ) y _,
        tangentBilinFormInCoordinates_apply (x : Fin n → ℝ) hyb _ v w,
        ← (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) (x : Fin n → ℝ)).symmL_apply
          (R := ℝ) hyb v,
        ← (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) (x : Fin n → ℝ)).symmL_apply
          (R := ℝ) hyb w,
        TangentBundle.symmL_model_space, tangentBilinModel_apply]; rfl⟩
  symm x := ⟨fun v w ↦ by
    change restrictOpenTangentSpaceBilinear _ U x v w = restrictOpenTangentSpaceBilinear _ U x w v
    simp only [restrictOpenTangentSpaceBilinear_apply, tangentBilinModel_apply, matCLMBilin_apply]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [(hsym x.1 x.2).apply i j]; ring⟩
  nondegenerate x := by
    let eT : TangentSpace 𝓘(ℝ, Fin n → ℝ) x ≃L[ℝ] (Fin n → ℝ) :=
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x).trans
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1)
    have hnd : (matCLMBilin (M x.1)).toBilinForm.Nondegenerate := by
      rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Pi.basisFun ℝ (Fin n))]
      have hmat : LinearMap.BilinForm.toMatrix (Pi.basisFun ℝ (Fin n))
          (matCLMBilin (M x.1)).toBilinForm = M x.1 := by
        ext i j; simp [LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply,
          matCLMBilin_apply, Pi.basisFun_apply, Pi.single_apply]
      rw [hmat]; exact hdet x.1 x.2
    let B := tangentBilinModel (fun z ↦ matCLMBilin (M z))
    have heq : (restrictOpenTangentSpaceBilinear B U x).toBilinForm =
        (matCLMBilin (M x.1)).toBilinForm.congr eT.symm.toLinearEquiv := by
      ext v w; rw [ContinuousLinearMap.toBilinForm_apply, LinearMap.BilinForm.congr_apply,
        restrictOpenTangentSpaceBilinear_apply, tangentBilinModel_apply]; rfl
    change (restrictOpenTangentSpaceBilinear B U x).toBilinForm.Nondegenerate
    rw [heq]; exact hnd.congr _

private lemma openChartMetricOfMatrix_apply {n : ℕ} (U : Opens (Fin n → ℝ))
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U) (hsym : ∀ x ∈ U, (M x).IsSymm)
    (hdet : ∀ x ∈ U, (M x).det ≠ 0) (x : U) (v w : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    openChartMetricOfMatrix U M hM hsym hdet x v w = matCLMBilin (M (x : Fin n → ℝ))
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Fin n → ℝ)
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x v))
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Fin n → ℝ)
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x w)) := by
  change restrictOpenTangentSpaceBilinear _ U x v w = _
  rw [restrictOpenTangentSpaceBilinear_apply, tangentBilinModel_apply]

private lemma openChart_triv_symm {n : ℕ} (U : Opens (Fin n → ℝ)) (x₀ : U) {z : Fin n → ℝ}
    (hz : z ∈ (U : Set (Fin n → ℝ))) (u : Fin n → ℝ) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm z : Fin n → ℝ)
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm z)
          ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).symm
            ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm z) u)) = u := by
  have hz' : z ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target := by rwa [U.extChartAt_opens_target x₀]
  set y : U := (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm z
  have hy : y ∈ (chartAt (Fin n → ℝ) x₀).source := by
    simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).map_target hz'
  rw [NormedSpace.fromTangentSpace_apply, tangentSpaceOpenEquiv_apply]
  change ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).symm y u : Fin n → ℝ) = u
  rw [← (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).symmL_apply (R := ℝ)
    (by simpa [TangentBundle.trivializationAt_baseSet] using hy) u,
    TangentBundle.symmL_trivializationAt_eq_core hy, tangentBundleCore_coordChange_achart]
  have heq : (extChartAt 𝓘(ℝ, Fin n → ℝ) y ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm) =ᶠ[𝓝 z] id := by
    filter_upwards [U.isOpen.mem_nhds hz] with w hw
    have hw' : w ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target := by rwa [U.extChartAt_opens_target x₀]
    have hsym : ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm w : Fin n → ℝ) = w := by
      simpa [extChartAt_model_space_eq_id] using U.coe_extChartAt_symm_apply x₀ hw'
    simp only [Function.comp_apply, id_eq]
    rw [show extChartAt 𝓘(ℝ, Fin n → ℝ) y ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm w) =
        ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm w : Fin n → ℝ) by
      simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def], hsym]
  rw [(extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).right_inv hz', modelWithCornersSelf_coe, Set.range_id,
    fderivWithin_univ, heq.fderiv_eq]
  exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) ↦ L u) fderiv_fun_id

private lemma mlieBracket_finset_sum_left' {n : ℕ} (U : Opens (Fin n → ℝ)) (s : Finset (Fin n))
    (F : Fin n → Π z : U, TangentSpace 𝓘(ℝ, Fin n → ℝ) z)
    (W : Π z : U, TangentSpace 𝓘(ℝ, Fin n → ℝ) z) (y : U)
    (hF : ∀ r ∈ s, MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ).tangent (T% (F r)) y) :
    MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ).tangent (T% (∑ r ∈ s, F r)) y ∧
      mlieBracket 𝓘(ℝ, Fin n → ℝ) (∑ r ∈ s, F r) W y =
        ∑ r ∈ s, mlieBracket 𝓘(ℝ, Fin n → ℝ) (F r) W y := by
  classical
  have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) (minSmoothness ℝ 2) U := IsManifold.of_le (n := ∞) (by simp)
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨(Bundle.mdifferentiableAt_zeroSection ℝ
      (TangentSpace 𝓘(ℝ, Fin n → ℝ))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
        TotalSpace.ext rfl (by simp only [Bundle.zeroSection_snd]; exact HEq.rfl)), by simp⟩
  | @insert a S ha ih =>
    obtain ⟨hS, ihS⟩ := ih fun r hr ↦ hF r (Finset.mem_insert_of_mem hr)
    have haF := hF a (Finset.mem_insert_self a S)
    rw [Finset.sum_insert ha]
    exact ⟨mdifferentiableAt_add_section haF hS,
      by rw [mlieBracket_add_left haF hS, ihS, Finset.sum_insert ha]⟩

private lemma isKillingField_openChartMetricOfMatrix_constShift_iff {n : ℕ}
    (U : Opens (Fin n → ℝ)) (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsym : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0) (v : Fin n → ℝ) :
    (∀ (x : U) (u w : TangentSpace 𝓘(ℝ, Fin n → ℝ) x),
        openChartMetricOfMatrix U M hM hsym hdet x ((openChartMetricOfMatrix U M hM hsym
          hdet).leviCivitaConnection (constShiftVectorField U v) x u) w +
            openChartMetricOfMatrix U M
          hM hsym hdet x u ((openChartMetricOfMatrix U M hM hsym hdet).leviCivitaConnection
          (constShiftVectorField U v) x w) = 0) ↔
      ∀ x ∈ U, ∀ i j : Fin n,
        ∑ r : Fin n, v r * fderiv ℝ (fun z ↦ M z i j) x (Pi.single r 1) = 0 := by
  let g := openChartMetricOfMatrix U M hM hsym hdet
  change (∀ (x : U) (u w : _), g x (g.leviCivitaConnection (constShiftVectorField U v) x u) w +
      g x u (g.leviCivitaConnection (constShiftVectorField U v) x w) = 0) ↔ _
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) 2 U := IsManifold.of_le (n := ∞) (by simp)
  have hkill_lie (x : U) {V X Y : Π z : U, TangentSpace 𝓘(ℝ, Fin n → ℝ) z}
      (hV : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ).tangent (T% V) x)
      (hX : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ).tangent (T% X) x)
      (hY : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ).tangent (T% Y) x) :
      g x (g.leviCivitaConnection V x (X x)) (Y x) +
          g x (X x) (g.leviCivitaConnection V x (Y x)) =
        mvfderiv 𝓘(ℝ, Fin n → ℝ) (fun z : U ↦ g z (X z) (Y z)) x (V x) -
          g x (mlieBracket 𝓘(ℝ, Fin n → ℝ) V X x) (Y x) -
          g x (X x) (mlieBracket 𝓘(ℝ, Fin n → ℝ) V Y x) := by
    have hVX : g.leviCivitaConnection V x (X x) =
        g.leviCivitaConnection X x (V x) - mlieBracket 𝓘(ℝ, Fin n → ℝ) V X x := by
      rw [← (CovariantDerivative.torsion_eq_zero_iff _).1 hcov.torsion hV hX, sub_sub_cancel]
    have hVY : g.leviCivitaConnection V x (Y x) =
        g.leviCivitaConnection Y x (V x) - mlieBracket 𝓘(ℝ, Fin n → ℝ) V Y x := by
      rw [← (CovariantDerivative.torsion_eq_zero_iff _).1 hcov.torsion hV hY, sub_sub_cancel]
    rw [hVX, hVY, map_sub, sub_apply, map_sub,
      hcov.isMetricCompatible.mvfderiv_eq hX hY (V x)]; ring
  let b := Pi.basisFun ℝ (Fin n)
  have hlie (x : U) (i j : Fin n) :
      g x (g.leviCivitaConnection (constShiftVectorField U v) x
          ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame b i x))
          ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame b j x) +
        g x ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame b i x)
          (g.leviCivitaConnection (constShiftVectorField U v) x
            ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame b j x)) =
        ∑ r : Fin n, v r * fderiv ℝ (fun z ↦ M z i j) (x : Fin n → ℝ) (Pi.single r 1) := by
    let e := trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x
    have hy : x ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x).source := mem_extChartAt_source x
    have hxb : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ x
    have hF (a : Fin n) :
        MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ).tangent (T% (e.localFrame b a)) x :=
      ((e.contMDiffOn_localFrame_baseSet ∞ b a).contMDiffAt
        (e.open_baseSet.mem_nhds hxb)).mdifferentiableAt (by simp)
    have hfr (z : U) (a : Fin n) : NormedSpace.fromTangentSpace (𝕜 := ℝ) (z : Fin n → ℝ)
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) z (e.localFrame b a z)) = b a := by
      have hz_tgt : (z : Fin n → ℝ) ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x).target := by
        rw [U.extChartAt_opens_target x]; exact z.2
      have hz_inv : (extChartAt 𝓘(ℝ, Fin n → ℝ) x).symm (z : Fin n → ℝ) = z := Subtype.ext <| by
        simpa [extChartAt_model_space_eq_id] using U.coe_extChartAt_symm_apply x hz_tgt
      have hzb : z ∈ e.baseSet := by
        have hsrc := (extChartAt 𝓘(ℝ, Fin n → ℝ) x).map_target hz_tgt
        rw [hz_inv, extChartAt_source] at hsrc
        simpa only [e, TangentBundle.trivializationAt_baseSet] using hsrc
      have hsymm := openChart_triv_symm U x z.2 (b a)
      rw [← symmL_basis_eq_localFrame b hzb a, Bundle.Trivialization.symmL_apply _ hzb]
      rwa [hz_inv] at hsymm
    let F : Fin n → Π z : U, TangentSpace 𝓘(ℝ, Fin n → ℝ) z :=
      fun r ↦ (fun _ : U ↦ v r) • e.localFrame b r
    have hFsmul (r : Fin n) :
        MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ).tangent (T% (F r)) x :=
      (mdifferentiableAt_const (I := 𝓘(ℝ, Fin n → ℝ)) (I' := 𝓘(ℝ)) (c := v r)).smul_section (hF r)
    have hVsum_eq : constShiftVectorField U v = ∑ r : Fin n, F r := by
      ext z; apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) z).injective
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z : Fin n → ℝ)).injective
      rw [Finset.sum_apply, map_sum, map_sum, constShiftVectorField_apply,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      dsimp only [F]; simp_rw [Pi.smul_apply', map_smul, hfr]
      ext r; simp [b, Finset.sum_apply, Pi.single_apply]
    have hbr (a : Fin n) :
        mlieBracket 𝓘(ℝ, Fin n → ℝ) (constShiftVectorField U v) (e.localFrame b a) x = 0 := by
      have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) (minSmoothness ℝ 2) U :=
        IsManifold.of_le (n := ∞) (by simp)
      rw [hVsum_eq, (mlieBracket_finset_sum_left' U Finset.univ F (e.localFrame b a) x
        (fun r _ ↦ hFsmul r)).2]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [mlieBracket_smul_left
          (mdifferentiableAt_const (I := 𝓘(ℝ, Fin n → ℝ)) (I' := 𝓘(ℝ)) (c := v r)) (hF r),
        mlieBracket_localFrame_trivializationAt b x hy r a, smul_zero, add_zero,
        mvfderiv_const, zero_apply, neg_zero, zero_smul]
    have hV_m : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ).tangent
        (T% (constShiftVectorField U v)) x := by
      rw [hVsum_eq]
      exact (mlieBracket_finset_sum_left' U Finset.univ F (e.localFrame b i) x
        (fun r _ ↦ hFsmul r)).1
    have hfun : (fun z : U ↦ g z (e.localFrame b i z) (e.localFrame b j z)) =
        fun z : U ↦ M (z : Fin n → ℝ) i j := by
      ext z; rw [openChartMetricOfMatrix_apply, hfr z i, hfr z j, matCLMBilin_apply]
      simp [b, Pi.basisFun_apply, Pi.single_apply]
    have hMdiff : DifferentiableAt ℝ (fun z ↦ M z i j) (x : Fin n → ℝ) :=
      ((hM i j).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
    have hderiv :
        mvfderiv 𝓘(ℝ, Fin n → ℝ) (fun z : U ↦ g z (e.localFrame b i z) (e.localFrame b j z)) x
            (constShiftVectorField U v x) =
          ∑ r : Fin n, v r * fderiv ℝ (fun z ↦ M z i j) (x : Fin n → ℝ) (Pi.single r 1) := by
      rw [hfun]
      change mvfderiv 𝓘(ℝ, Fin n → ℝ) ((fun z ↦ M z i j) ∘ (Subtype.val : U → Fin n → ℝ)) x
        (constShiftVectorField U v x) = _
      rw [mvfderiv_comp_apply x hMdiff.mdifferentiableAt
        ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin n → ℝ)) (U := U) (n := ∞)).mdifferentiableAt
          (by simp)) (constShiftVectorField U v x),
        TauCeti.mvfderiv_eq_fderiv_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        show (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x (constShiftVectorField U v x) :
          Fin n → ℝ) = v from by
            rw [constShiftVectorField_apply, ContinuousLinearEquiv.apply_symm_apply,
              NormedSpace.fromTangentSpace_symm_apply]]
      conv_lhs => rw [show v = ∑ r : Fin n, v r • Pi.single r (1 : ℝ) from by
        ext r; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hkill_lie x hV_m (hF i) (hF j), hbr i, hbr j, hderiv]
    simp only [map_zero, zero_apply, sub_zero]
  constructor
  · intro hK x hx i j; let y : U := ⟨x, hx⟩
    have h0 := hK y
      ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) y).localFrame b i y)
      ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) y).localFrame b j y)
    rwa [hlie y i j] at h0
  · intro hjet x u w
    let e := trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x
    have hxb : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ x
    let B := e.basisAt b hxb
    rw [← B.sum_repr u, ← B.sum_repr w]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
    rw [← mul_add, (e.localFrame_apply_of_mem_baseSet b hxb).symm,
      (e.localFrame_apply_of_mem_baseSet b hxb).symm, hlie x j i, hjet x.1 x.2 j i, mul_zero]

private lemma isLocalIsometry_openChartMetricOfMatrix_shift {n : ℕ} (U : Opens (Fin n → ℝ))
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U) (hsym : ∀ x ∈ U, (M x).IsSymm)
    (hdet : ∀ x ∈ U, (M x).det ≠ 0) (v : Fin n → ℝ) (hU : ∀ x ∈ U, x + v ∈ U)
    (hMinv : ∀ x ∈ U, M (x + v) = M x) : let g := openChartMetricOfMatrix U M hM hsym hdet
    g.IsLocalIsometry g fun x : U ↦ ⟨x.1 + v, hU x.1 x.2⟩ := by
  intro g
  let f : U → U := fun x ↦ ⟨x.1 + v, hU x.1 x.2⟩
  have hcmd : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ f :=
    (ContMDiff.subtypeVal_comp_iff U f).mp
      ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_subtype_val)
  let eT (y : U) : TangentSpace 𝓘(ℝ, Fin n → ℝ) y ≃L[ℝ] (Fin n → ℝ) :=
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) y).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1)
  have hmf (x : U) (u : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
      eT (f x) (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) f x u) = eT x u := by
    have hcomp : (Subtype.val : U → Fin n → ℝ) ∘ f = (fun y ↦ y + v) ∘ Subtype.val := rfl
    dsimp only [eT, ContinuousLinearEquiv.trans_apply]
    rw [tangentSpaceOpenEquiv_mfderiv_apply (I := 𝓘(ℝ, Fin n → ℝ)) (I' := 𝓘(ℝ, Fin n → ℝ)) hcomp u,
      ← mvfderiv_apply_eq_mfderiv_apply (fun y : Fin n → ℝ ↦ y + v) (x : Fin n → ℝ),
      TauCeti.mvfderiv_eq_fderiv_apply, fderiv_add_const, fderiv_fun_id]; rfl
  refine ⟨hcmd, fun x ↦ ⟨(eT x).trans (eT (f x)).symm, ?_⟩, fun x u w ↦ ?_⟩
  · ext u
    exact (eT (f x)).injective (by simpa [ContinuousLinearEquiv.coe_coe] using (hmf x u).symm)
  · change g (f x) (mfderiv _ _ f x u) (mfderiv _ _ f x w) = g x u w
    rw [openChartMetricOfMatrix_apply, openChartMetricOfMatrix_apply]
    exact show matCLMBilin (M (x.1 + v)) (eT (f x) _) (eT (f x) _) =
        matCLMBilin (M x.1) (eT x u) (eT x w) by rw [hmf x u, hmf x w, hMinv x.1 x.2]

/-! ### 1. Real Metric Matrices, Open Regular Charts, and Nondegenerate Metrics -/

/-- Real target-space metric matrix of the Yang-Baxter deformed odd sphere $\mathbb{S}^{2m+1}$. -/
def ybOddMetricReal (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
  let κ := kappaRG (2 * m) 1 t; let θ : Fin m → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
  Matrix.diagonal fun i ↦ if _ : i.1 < 2 * m then
    if i.1 % 2 = 0 then sphereS m κ θ ⟨i.1 / 2, by omega⟩
    else sphereS m κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2
  else sphereS0 m κ θ

theorem ybOddMetricReal_def (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) :
    ybOddMetricReal m t x = Matrix.diagonal fun i ↦ if _ : i.1 < 2 * m then
      if i.1 % 2 = 0 then sphereS m (kappaRG (2 * m) 1 t) (fun k ↦ x ⟨2 * k.1, by omega⟩)
        ⟨i.1 / 2, by omega⟩
      else sphereS m (kappaRG (2 * m) 1 t) (fun k ↦ x ⟨2 * k.1, by omega⟩) ⟨i.1 / 2, by omega⟩ *
        Real.cos (x ⟨2 * (i.1 / 2), by omega⟩) ^ 2
    else sphereS0 m (kappaRG (2 * m) 1 t) (fun k ↦ x ⟨2 * k.1, by omega⟩) := by rfl

@[simp] theorem ybOddMetricReal_apply (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ)
    (i j : Fin (2 * m + 1)) : ybOddMetricReal m t x i j = if i = j then
      if _ : i.1 < 2 * m then
        if i.1 % 2 = 0 then sphereS m (kappaRG (2 * m) 1 t) (fun k ↦ x ⟨2 * k.1, by omega⟩)
          ⟨i.1 / 2, by omega⟩
        else sphereS m (kappaRG (2 * m) 1 t) (fun k ↦ x ⟨2 * k.1, by omega⟩) ⟨i.1 / 2, by omega⟩ *
          Real.cos (x ⟨2 * (i.1 / 2), by omega⟩) ^ 2
      else sphereS0 m (kappaRG (2 * m) 1 t) (fun k ↦ x ⟨2 * k.1, by omega⟩)
    else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [ybOddMetricReal_def, Matrix.diagonal_apply_eq, ↓reduceIte]
  · simp only [ybOddMetricReal_def, Matrix.diagonal_apply_ne _ hij, hij, ↓reduceIte]

/-- Complexifying `ybOddMetricReal` recovers `ybOddMetric`. -/
theorem ybOddMetricReal_map_ofReal (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) :
    (ybOddMetricReal m t x).map Complex.ofReal = ybOddMetric m t x := by
  ext i j; simp only [Matrix.map_apply, ybOddMetricReal_apply, ybOddMetric_apply]
  split_ifs <;> simp

/-- Real target-space metric matrix of $\mathrm{dual}\text{-}\mathbb{S}^{2m+1}$ ($N = m + 1$). -/
def dualOddMetricReal (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
  let κ := kappaRG (2 * m) 1 t; let θ := dualTheta x
  Matrix.diagonal fun i ↦ if i.1 = 0 then sphereS (m + 1) κ θ ⟨0, Nat.succ_pos m⟩
  else if i.1 % 2 = 1 then sphereS (m + 1) κ θ ⟨(i.1 + 1) / 2, by omega⟩
  else sphereS (m + 1) κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2

theorem dualOddMetricReal_def (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) :
    dualOddMetricReal m t x = Matrix.diagonal fun i ↦
      if i.1 = 0 then sphereS (m + 1) (kappaRG (2 * m) 1 t) (dualTheta x) ⟨0, Nat.succ_pos m⟩
      else if i.1 % 2 = 1 then
        sphereS (m + 1) (kappaRG (2 * m) 1 t) (dualTheta x) ⟨(i.1 + 1) / 2, by omega⟩
      else sphereS (m + 1) (kappaRG (2 * m) 1 t) (dualTheta x) ⟨i.1 / 2, by omega⟩ *
        Real.cos (dualTheta x ⟨i.1 / 2, by omega⟩) ^ 2 := by rfl

@[simp] theorem dualOddMetricReal_apply (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ)
    (i j : Fin (2 * m + 1)) : dualOddMetricReal m t x i j = if i = j then
      if i.1 = 0 then sphereS (m + 1) (kappaRG (2 * m) 1 t) (dualTheta x) ⟨0, Nat.succ_pos m⟩
      else if i.1 % 2 = 1 then
        sphereS (m + 1) (kappaRG (2 * m) 1 t) (dualTheta x) ⟨(i.1 + 1) / 2, by omega⟩
      else sphereS (m + 1) (kappaRG (2 * m) 1 t) (dualTheta x) ⟨i.1 / 2, by omega⟩ *
        Real.cos (dualTheta x ⟨i.1 / 2, by omega⟩) ^ 2
    else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [dualOddMetricReal_def, Matrix.diagonal_apply_eq, ↓reduceIte]
  · simp only [dualOddMetricReal_def, Matrix.diagonal_apply_ne _ hij, hij, ↓reduceIte]

/-- Complexifying `dualOddMetricReal` recovers `dualOddMetric`. -/
theorem dualOddMetricReal_map_ofReal (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) :
    (dualOddMetricReal m t x).map Complex.ofReal = dualOddMetric m t x := by
  ext i j; simp only [Matrix.map_apply, dualOddMetricReal_apply, dualOddMetric_apply]
  split_ifs <;> simp

private theorem isOpen_angleReg {n N : ℕ} (idx : Fin N → Fin n) : IsOpen
    {x : Fin n → ℝ | ∀ k : Fin N, Real.sin (x (idx k)) ≠ 0 ∧ Real.cos (x (idx k)) ≠ 0} := by
  rw [show {x : Fin n → ℝ | ∀ k : Fin N, Real.sin (x (idx k)) ≠ 0 ∧ Real.cos (x (idx k)) ≠ 0} =
      ⋂ k : Fin N, ((fun x : Fin n → ℝ ↦ Real.sin (x (idx k))) ⁻¹' ({0}ᶜ) ∩
        (fun x : Fin n → ℝ ↦ Real.cos (x (idx k))) ⁻¹' ({0}ᶜ)) from by ext x; simp]
  exact isOpen_iInter_of_finite fun k ↦
    (isOpen_compl_singleton.preimage (Real.continuous_sin.comp (continuous_apply (idx k)))).inter
      (isOpen_compl_singleton.preimage (Real.continuous_cos.comp (continuous_apply (idx k))))

theorem isOpen_ybOddRegularSet (m : ℕ) : IsOpen (ybOddRegularSet m) := by
  let idx : Fin m → Fin (2 * m + 1) := fun k ↦ ⟨2 * k.1, by omega⟩
  rw [show ybOddRegularSet m = {x | ∀ k, Real.sin (x (idx k)) ≠ 0 ∧ Real.cos (x (idx k)) ≠ 0}
    from by ext x; rw [mem_ybOddRegularSet_iff]; rfl]
  exact isOpen_angleReg idx

/-- Open regular coordinate chart for the Yang-Baxter deformed odd sphere $\mathbb{S}^{2m+1}$. -/
def ybOddRegularOpen (m : ℕ) : Opens (Fin (2 * m + 1) → ℝ) :=
  ⟨ybOddRegularSet m, isOpen_ybOddRegularSet m⟩

theorem ybOddRegularOpen_def (m : ℕ) : ybOddRegularOpen m =
    ⟨ybOddRegularSet m, isOpen_ybOddRegularSet m⟩ := by rfl

@[simp] theorem coe_ybOddRegularOpen (m : ℕ) :
    (ybOddRegularOpen m : Set (Fin (2 * m + 1) → ℝ)) = ybOddRegularSet m := by rfl

theorem isOpen_dualOddRegularSet (m : ℕ) : IsOpen (dualOddRegularSet m) := by
  let idx : Fin (m + 1) → Fin (2 * m + 1) :=
    fun k ↦ if k.1 = 0 then ⟨0, by omega⟩ else ⟨2 * k.1 - 1, by omega⟩
  rw [show dualOddRegularSet m = {x | ∀ k, Real.sin (x (idx k)) ≠ 0 ∧ Real.cos (x (idx k)) ≠ 0}
    from by
      ext x; rw [mem_dualOddRegularSet_iff]
      exact forall_congr' fun k ↦ by simp only [dualTheta_apply, idx]; split_ifs <;> rfl]
  exact isOpen_angleReg idx

/-- Open regular coordinate chart for $\mathrm{dual}\text{-}\mathbb{S}^{2m+1}$. -/
def dualOddRegularOpen (m : ℕ) : Opens (Fin (2 * m + 1) → ℝ) :=
  ⟨dualOddRegularSet m, isOpen_dualOddRegularSet m⟩

theorem dualOddRegularOpen_def (m : ℕ) : dualOddRegularOpen m =
    ⟨dualOddRegularSet m, isOpen_dualOddRegularSet m⟩ := by rfl

@[simp] theorem coe_dualOddRegularOpen (m : ℕ) :
    (dualOddRegularOpen m : Set (Fin (2 * m + 1) → ℝ)) = dualOddRegularSet m := by rfl

private theorem kappaRG_ne_zero_of_pos_neg {C t : ℝ} (hC : 0 < C) (ht : t < 0) :
    kappaRG C 1 t ≠ 0 := by
  rw [kappaRG_apply, Real.tanh_eq_sinh_div_cosh]
  exact neg_ne_zero.mpr (div_ne_zero (Real.sinh_ne_zero.mpr (by nlinarith)) (Real.cosh_pos _).ne')

private theorem contDiff_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp_rw [Finset.prod_empty]; exact contDiff_const
  | @insert a S ha ih => simp_rw [Finset.prod_insert ha]; exact (hf a
      (Finset.mem_insert_self a S)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem contDiff_sinProdSq_comp {n N : ℕ} (idx : Fin N → Fin n) (k : Fin N) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ sinProdSq N (fun j ↦ x (idx j)) k) := by
  simp_rw [sinProdSq_apply]
  exact contDiff_finset_prod _ fun j _ ↦
    (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ ↦ ℝ) (idx j))).pow 2

private theorem contDiff_sphereS_comp {n N : ℕ} {κ : ℝ} (hκ : |κ| < 1)
    (idx : Fin N → Fin n) (k : Fin N) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ sphereS N κ (fun j ↦ x (idx j)) k) := by
  simp_rw [sphereS_apply, sphereF_apply]
  exact (contDiff_const.mul (contDiff_sinProdSq_comp idx k)).mul
    ((contDiff_const.sub ((contDiff_const.mul ((contDiff_sinProdSq_comp idx k).pow 2)).mul
      ((Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ ↦ ℝ) (idx k))).pow 2))).inv fun x ↦
        (one_sub_sphereDenom_pos hκ (fun j ↦ x (idx j)) k).ne')

private theorem contDiff_sphereS0_comp {n N : ℕ} (κ : ℝ) (idx : Fin N → Fin n) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ sphereS0 N κ (fun j ↦ x (idx j))) := by
  simp_rw [sphereS0_apply]
  exact contDiff_const.mul (contDiff_finset_prod _ fun j _ ↦
    (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ ↦ ℝ) (idx j))).pow 2)

/-- Smoothness of `ybOddMetricReal` on `ybOddRegularOpen m`. -/
theorem contDiffOn_ybOddMetricReal (m : ℕ) (t : ℝ) (i j : Fin (2 * m + 1)) :
    ContDiffOn ℝ ∞ (fun x ↦ ybOddMetricReal m t x i j) (ybOddRegularOpen m) := by
  have hκ := (sqrt_one_sub_kappaRG_sq (2 * m) 1 t).1
  let idx : Fin m → Fin (2 * m + 1) := fun k ↦ ⟨2 * k.1, by omega⟩
  by_cases hij : i = j
  · subst hij; by_cases hi : i.1 < 2 * m
    · by_cases hi2 : i.1 % 2 = 0
      · rw [show (fun x ↦ ybOddMetricReal m t x i i) = fun x ↦ sphereS m (kappaRG (2 * m) 1 t)
            (fun k ↦ x (idx k)) ⟨i.1 / 2, by omega⟩ from funext fun x ↦ by
          simp only [ybOddMetricReal_apply, ↓reduceIte, hi, ↓reduceDIte, hi2, idx]]
        exact (contDiff_sphereS_comp hκ idx _).contDiffOn
      · rw [show (fun x ↦ ybOddMetricReal m t x i i) = fun x ↦ sphereS m (kappaRG (2 * m) 1 t)
            (fun k ↦ x (idx k)) ⟨i.1 / 2, by omega⟩ * Real.cos (x (idx ⟨i.1 / 2, by omega⟩)) ^ 2
          from funext fun x ↦ by
            simp only [ybOddMetricReal_apply, ↓reduceIte, hi, ↓reduceDIte, hi2, idx]]
        exact ((contDiff_sphereS_comp hκ idx _).mul ((Real.contDiff_cos.comp
          (contDiff_apply ℝ (fun _ ↦ ℝ) (idx ⟨i.1 / 2, by omega⟩))).pow 2)).contDiffOn
    · rw [show (fun x ↦ ybOddMetricReal m t x i i) =
          fun x ↦ sphereS0 m (kappaRG (2 * m) 1 t) (fun k ↦ x (idx k)) from funext fun x ↦ by
        simp only [ybOddMetricReal_apply, ↓reduceIte, hi, ↓reduceDIte, idx]]
      exact (contDiff_sphereS0_comp _ idx).contDiffOn
  · rw [show (fun x ↦ ybOddMetricReal m t x i j) = fun _ ↦ 0 from funext fun x ↦ by
      simp only [ybOddMetricReal_apply, hij, ↓reduceIte]]; exact contDiffOn_const

theorem isSymm_ybOddMetricReal (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) :
    (ybOddMetricReal m t x).IsSymm := Matrix.isSymm_diagonal _

theorem det_ybOddMetricReal_ne_zero {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0)
    {x : Fin (2 * m + 1) → ℝ} (hx : x ∈ ybOddRegularOpen m) :
    (ybOddMetricReal m t x).det ≠ 0 := by
  have hκ0 := kappaRG_ne_zero_of_pos_neg (by positivity : (0 : ℝ) < 2 * (m : ℝ)) ht
  have hκ1 := (sqrt_one_sub_kappaRG_sq (2 * m) 1 t).1
  rw [ybOddMetricReal_def, Matrix.det_diagonal, Finset.prod_ne_zero_iff]; intro i _
  have hreg : ∀ k : Fin m, Real.sin (x ⟨2 * k.1, by omega⟩) ≠ 0 ∧
      Real.cos (x ⟨2 * k.1, by omega⟩) ≠ 0 := (mem_ybOddRegularSet_iff m x).mp hx
  by_cases hi : i.1 < 2 * m
  · simp only [hi, ↓reduceDIte]
    have hS : sphereS m (kappaRG (2 * m) 1 t) (fun k ↦ x ⟨2 * k.1, by omega⟩)
        ⟨i.1 / 2, by omega⟩ ≠ 0 := by
      rw [sphereS_apply]; exact mul_ne_zero
        (mul_ne_zero hκ0 (sinProdSq_pos _ fun j _ ↦ (hreg j).1).ne') (sphereF_pos hκ1 _ _).ne'
    by_cases hi2 : i.1 % 2 = 0
    · simp only [hi2, ↓reduceIte]; exact hS
    · simp only [hi2, ↓reduceIte]; exact mul_ne_zero hS (pow_ne_zero 2 (hreg ⟨i.1 / 2, by omega⟩).2)
  · simp only [hi, ↓reduceDIte, sphereS0_apply]
    exact mul_ne_zero hκ0 (Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero 2 (hreg k).1)

/-- Smoothness of `dualOddMetricReal` on `dualOddRegularOpen m`. -/
theorem contDiffOn_dualOddMetricReal (m : ℕ) (t : ℝ) (i j : Fin (2 * m + 1)) :
    ContDiffOn ℝ ∞ (fun x ↦ dualOddMetricReal m t x i j) (dualOddRegularOpen m) := by
  have hκ := (sqrt_one_sub_kappaRG_sq (2 * m) 1 t).1
  let idx : Fin (m + 1) → Fin (2 * m + 1) :=
    fun k ↦ if k.1 = 0 then ⟨0, by omega⟩ else ⟨2 * k.1 - 1, by omega⟩
  have hθ (x : Fin (2 * m + 1) → ℝ) : dualTheta x = fun k ↦ x (idx k) := by
    ext k; simp only [dualTheta_apply, idx]; split_ifs <;> rfl
  by_cases hij : i = j
  · subst hij; by_cases hi0 : i.1 = 0
    · rw [show (fun x ↦ dualOddMetricReal m t x i i) = fun x ↦ sphereS (m + 1) (kappaRG (2 * m) 1 t)
          (fun k ↦ x (idx k)) ⟨0, Nat.succ_pos m⟩ from funext fun x ↦ by
        simp only [dualOddMetricReal_apply, ↓reduceIte, hi0, hθ]]
      exact (contDiff_sphereS_comp hκ idx _).contDiffOn
    · by_cases hi1 : i.1 % 2 = 1
      · rw [show (fun x ↦ dualOddMetricReal m t x i i) = fun x ↦
            sphereS (m + 1) (kappaRG (2 * m) 1 t) (fun k ↦ x (idx k)) ⟨(i.1 + 1) / 2, by omega⟩
          from funext fun x ↦ by simp only [dualOddMetricReal_apply, ↓reduceIte, hi0, hi1, hθ]]
        exact (contDiff_sphereS_comp hκ idx _).contDiffOn
      · rw [show (fun x ↦ dualOddMetricReal m t x i i) = fun x ↦
            sphereS (m + 1) (kappaRG (2 * m) 1 t) (fun k ↦ x (idx k)) ⟨i.1 / 2, by omega⟩ *
              Real.cos (x (idx ⟨i.1 / 2, by omega⟩)) ^ 2
          from funext fun x ↦ by simp only [dualOddMetricReal_apply, ↓reduceIte, hi0, hi1, hθ]]
        exact ((contDiff_sphereS_comp hκ idx _).mul ((Real.contDiff_cos.comp
          (contDiff_apply ℝ (fun _ ↦ ℝ) (idx ⟨i.1 / 2, by omega⟩))).pow 2)).contDiffOn
  · rw [show (fun x ↦ dualOddMetricReal m t x i j) = fun _ ↦ 0 from funext fun x ↦ by
      simp only [dualOddMetricReal_apply, hij, ↓reduceIte]]; exact contDiffOn_const

theorem isSymm_dualOddMetricReal (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) :
    (dualOddMetricReal m t x).IsSymm := Matrix.isSymm_diagonal _

theorem det_dualOddMetricReal_ne_zero {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0)
    {x : Fin (2 * m + 1) → ℝ} (hx : x ∈ dualOddRegularOpen m) :
    (dualOddMetricReal m t x).det ≠ 0 := by
  have hκ0 := kappaRG_ne_zero_of_pos_neg (by positivity : (0 : ℝ) < 2 * (m : ℝ)) ht
  have hκ1 := (sqrt_one_sub_kappaRG_sq (2 * m) 1 t).1
  have hreg : ∀ k : Fin (m + 1), Real.sin (dualTheta x k) ≠ 0 ∧ Real.cos (dualTheta x k) ≠ 0 :=
    (mem_dualOddRegularSet_iff m x).mp hx
  have hS (k : Fin (m + 1)) : sphereS (m + 1) (kappaRG (2 * m) 1 t) (dualTheta x) k ≠ 0 := by
    rw [sphereS_apply]; exact mul_ne_zero
      (mul_ne_zero hκ0 (sinProdSq_pos _ fun j _ ↦ (hreg j).1).ne') (sphereF_pos hκ1 _ _).ne'
  rw [dualOddMetricReal_def, Matrix.det_diagonal, Finset.prod_ne_zero_iff]; intro i _
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte]; exact hS _
  · by_cases hi1 : i.1 % 2 = 1
    · simp only [hi0, hi1, ↓reduceIte]; exact hS _
    · simp only [hi0, hi1, ↓reduceIte]; exact mul_ne_zero (hS _) (pow_ne_zero 2 (hreg _).2)

/-- Smooth nondegenerate metric on `ybOddRegularOpen m` induced by `ybOddMetricReal m t`. -/
def ybOddNondegenMetric {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin (2 * m + 1) → ℝ)) (M := ybOddRegularOpen m) :=
  openChartMetricOfMatrix (ybOddRegularOpen m) (ybOddMetricReal m t)
    (contDiffOn_ybOddMetricReal m t) (fun x _ ↦ isSymm_ybOddMetricReal m t x)
    (fun _ hx ↦ det_ybOddMetricReal_ne_zero hm ht hx)

theorem ybOddNondegenMetric_apply {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0)
    (x : ybOddRegularOpen m) (v w : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    ybOddNondegenMetric hm ht x v w = ∑ i, ∑ j, ybOddMetricReal m t (x : Fin (2 * m + 1) → ℝ) i j *
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Fin (2 * m + 1) → ℝ)
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin (2 * m + 1) → ℝ)) x v) i *
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Fin (2 * m + 1) → ℝ)
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin (2 * m + 1) → ℝ)) x w) j := by
  rw [ybOddNondegenMetric, openChartMetricOfMatrix_apply, matCLMBilin_apply]

/-- Smooth nondegenerate metric on `dualOddRegularOpen m` induced by `dualOddMetricReal m t`. -/
def dualOddNondegenMetric {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin (2 * m + 1) → ℝ)) (M := dualOddRegularOpen m) :=
  openChartMetricOfMatrix (dualOddRegularOpen m) (dualOddMetricReal m t)
    (contDiffOn_dualOddMetricReal m t) (fun x _ ↦ isSymm_dualOddMetricReal m t x)
    (fun _ hx ↦ det_dualOddMetricReal_ne_zero hm ht hx)

theorem dualOddNondegenMetric_apply {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0)
    (x : dualOddRegularOpen m) (v w : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x) :
    dualOddNondegenMetric hm ht x v w =
      ∑ i, ∑ j, dualOddMetricReal m t (x : Fin (2 * m + 1) → ℝ) i j *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Fin (2 * m + 1) → ℝ)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin (2 * m + 1) → ℝ)) x v) i *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Fin (2 * m + 1) → ℝ)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin (2 * m + 1) → ℝ)) x w) j := by
  rw [dualOddNondegenMetric, openChartMetricOfMatrix_apply, matCLMBilin_apply]

/-! ### 2. Killing-Shift Characterization, Background Invariance, and Dimension Reduction -/

private lemma pi_div_four_reg : Real.sin (Real.pi / 4) ≠ 0 ∧ Real.cos (Real.pi / 4) ≠ 0 := by
  rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  exact ⟨div_ne_zero hsq (by norm_num), div_ne_zero hsq (by norm_num)⟩

private theorem deriv_sphereS_self_ne_zero {N : ℕ} {κ : ℝ} (hκ0 : κ ≠ 0) (hκ1 : |κ| < 1)
    (k : Fin N) : deriv (fun s : ℝ ↦ sphereS N κ (Function.update (fun _ ↦ Real.pi / 4) k s) k)
      (Real.pi / 4) ≠ 0 := by
  let θ0 : Fin N → ℝ := fun _ ↦ Real.pi / 4
  have hpi := pi_div_four_reg
  set P := sinProdSq N θ0 k
  have hP : P ≠ 0 := (sinProdSq_pos k fun _ _ ↦ hpi.1).ne'
  have hden : 1 - κ ^ 2 * P ^ 2 * Real.sin (Real.pi / 4) ^ 2 ≠ 0 :=
    (one_sub_sphereDenom_pos hκ1 θ0 k).ne'
  have hd_sin2 : HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 2)
      (2 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) (Real.pi / 4) := by
    convert (Real.hasDerivAt_sin (Real.pi / 4)).mul (Real.hasDerivAt_sin (Real.pi / 4)) using 1
    · ext s; simp [sq]
    · ring
  have hd_den : HasDerivAt (fun s : ℝ ↦ 1 - κ ^ 2 * P ^ 2 * Real.sin s ^ 2)
      (-(κ ^ 2 * P ^ 2 * (2 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)))) (Real.pi / 4) :=
    by simpa using (hd_sin2.const_mul (κ ^ 2 * P ^ 2)).const_sub 1
  have hfun : (fun s : ℝ ↦ sphereS N κ (Function.update θ0 k s) k) =
      fun s : ℝ ↦ κ * P * (1 - κ ^ 2 * P ^ 2 * Real.sin s ^ 2)⁻¹ :=
    funext fun s ↦ by simp only [sphereS_apply, sphereF_apply, sinProdSq_update_of_ge θ0 le_rfl s,
      Function.update_self, P]
  have hd_S : HasDerivAt (fun s : ℝ ↦ sphereS N κ (Function.update θ0 k s) k)
      (κ * P * (κ ^ 2 * P ^ 2 * (2 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) /
        (1 - κ ^ 2 * P ^ 2 * Real.sin (Real.pi / 4) ^ 2) ^ 2)) (Real.pi / 4) := by
    rw [hfun]; simpa [neg_div, div_eq_mul_inv] using (hd_den.inv hden).const_mul (κ * P)
  rw [hd_S.deriv]; exact mul_ne_zero (mul_ne_zero hκ0 hP) (div_ne_zero (mul_ne_zero
    (mul_ne_zero (pow_ne_zero 2 hκ0) (pow_ne_zero 2 hP)) (mul_ne_zero (mul_ne_zero two_ne_zero
      hpi.1) hpi.2)) (pow_ne_zero 2 hden))

private theorem eq_zero_of_sphereS_triangular {n N : ℕ} {κ : ℝ} (hκ0 : κ ≠ 0) (hκ1 : |κ| < 1)
    {idx : Fin N → Fin n} (hidx : Function.Injective idx) (v : Fin n → ℝ)
    (hsum : ∀ k : Fin N, ∑ r : Fin n, v r * fderiv ℝ (fun z ↦ sphereS N κ (fun j ↦ z (idx j)) k)
      (fun _ ↦ Real.pi / 4) (Pi.single r 1) = 0) : ∀ k : Fin N, v (idx k) = 0 := by
  let x0 : Fin n → ℝ := fun _ ↦ Real.pi / 4
  have haux : ∀ m : ℕ, ∀ (hm : m < N), v (idx ⟨m, hm⟩) = 0 := fun m ↦ by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm; let k : Fin N := ⟨m, hm⟩
      have hdiff : DifferentiableAt ℝ (fun z : Fin n → ℝ ↦ sphereS N κ (fun j ↦ z (idx j)) k) x0 :=
        (contDiff_sphereS_comp hκ1 idx k).differentiable (by simp) x0
      have h0 := hsum k
      have hsingle : ∑ r : Fin n, v r * fderiv ℝ (fun z ↦ sphereS N κ (fun j ↦ z (idx j)) k) x0
            (Pi.single r 1) = v (idx k) * fderiv ℝ (fun z ↦ sphereS N κ (fun j ↦ z (idx j)) k) x0
              (Pi.single (idx k) 1) := by
        refine Finset.sum_eq_single (idx k) (fun r _ hr ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
        by_cases hmem : ∃ a : Fin N, idx a = r
        · obtain ⟨a, rfl⟩ := hmem
          rcases lt_or_gt_of_ne (fun h ↦ hr (congrArg idx h)) with hlt | hgt
          · rw [ih a.1 hlt a.2, zero_mul]
          · rw [← coordDeriv_eq_fderiv hdiff (idx a),
              coordDeriv_of_indep _ _ _ fun s ↦ ?_, mul_zero]
            have hupd : (fun j : Fin N ↦ Function.update x0 (idx a) s (idx j)) =
                Function.update (fun j : Fin N ↦ x0 (idx j)) a s := funext fun j ↦ by
              by_cases hja : j = a
              · subst hja; simp
              · simp [Function.update_of_ne hja, Function.update_of_ne (hidx.ne hja)]
            rw [hupd, sphereS_apply, sphereS_apply, sphereF_apply, sphereF_apply,
              sinProdSq_update_of_ge _ (le_of_lt hgt), Function.update_of_ne (ne_of_lt hgt)]
        · rw [← coordDeriv_eq_fderiv hdiff r, coordDeriv_of_indep _ _ _ fun s ↦ ?_, mul_zero]
          rw [show (fun j : Fin N ↦ Function.update x0 r s (idx j)) = fun j ↦ x0 (idx j) from
            funext fun j ↦ Function.update_of_ne (fun h ↦ hmem ⟨j, h⟩) _ _]
      rw [hsingle, ← coordDeriv_eq_fderiv hdiff (idx k), coordDeriv_apply] at h0
      rw [show (fun s : ℝ ↦ sphereS N κ (fun j ↦ Function.update x0 (idx k) s (idx j)) k) =
          fun s : ℝ ↦ sphereS N κ (Function.update (fun _ ↦ Real.pi / 4) k s) k from
        funext fun s ↦ congrArg (fun f ↦ sphereS N κ f k) <| funext fun j ↦ by
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [Function.update_of_ne hjk, Function.update_of_ne (hidx.ne hjk), x0]] at h0
      exact (mul_eq_zero.mp h0).resolve_right (deriv_sphereS_self_ne_zero hκ0 hκ1 k)
  exact fun k ↦ haux k.1 k.2

private theorem ybOdd_constShift_jet_iff {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0)
    (v : Fin (2 * m + 1) → ℝ) : (∀ x ∈ ybOddRegularOpen m, ∀ i j : Fin (2 * m + 1),
      ∑ r : Fin (2 * m + 1), v r * fderiv ℝ (fun z ↦ ybOddMetricReal m t z i j) x (Pi.single r 1) =
        0) ↔ ∀ k : Fin m, v ⟨2 * k.1, by omega⟩ = 0 := by
  have hκ0 := kappaRG_ne_zero_of_pos_neg (by positivity : (0 : ℝ) < 2 * (m : ℝ)) ht
  have hκ1 := (sqrt_one_sub_kappaRG_sq (2 * m) 1 t).1
  let idx : Fin m → Fin (2 * m + 1) := fun k ↦ ⟨2 * k.1, by omega⟩
  have hidx : Function.Injective idx := fun a b h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [idx] at this; omega)
  constructor
  · intro hK
    have hx0 : (fun _ : Fin (2 * m + 1) ↦ Real.pi / 4) ∈ ybOddRegularOpen m :=
      (mem_ybOddRegularSet_iff m _).mpr fun _ ↦ pi_div_four_reg
    refine eq_zero_of_sphereS_triangular hκ0 hκ1 hidx v fun k ↦ ?_
    have hk := hK _ hx0 (idx k) (idx k)
    rwa [show (fun z ↦ ybOddMetricReal m t z (idx k) (idx k)) =
        fun z ↦ sphereS m (kappaRG (2 * m) 1 t) (fun j ↦ z (idx j)) k from funext fun z ↦ by
      have hlt : (idx k).1 < 2 * m := by dsimp [idx]; omega
      have hmod : (idx k).1 % 2 = 0 := by dsimp [idx]; omega
      have hdiv : (⟨(idx k).1 / 2, by omega⟩ : Fin m) = k := Fin.ext (by dsimp [idx]; omega)
      simp only [ybOddMetricReal_apply, ↓reduceIte, hlt, ↓reduceDIte, hmod, hdiv]; rfl] at hk
  · intro hv x hx i j; refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : r.1 < 2 * m ∧ r.1 % 2 = 0
    · rw [show r = ⟨2 * (r.1 / 2), by omega⟩ from Fin.ext (by dsimp; omega),
        hv ⟨r.1 / 2, by omega⟩, zero_mul]
    · have hdiff : DifferentiableAt ℝ (fun z ↦ ybOddMetricReal m t z i j) x :=
        ((contDiffOn_ybOddMetricReal m t i j).contDiffAt
          ((ybOddRegularOpen m).isOpen.mem_nhds hx)).differentiableAt (by simp)
      rw [← coordDeriv_eq_fderiv hdiff r, coordDeriv_of_indep _ _ _ fun s ↦ ?_, mul_zero]
      have hθ : (fun k : Fin m ↦ Function.update x r s ⟨2 * k.1, by omega⟩) =
          fun k : Fin m ↦ x ⟨2 * k.1, by omega⟩ := funext fun k ↦
        Function.update_of_ne
          (fun h ↦ hr (by have h' := congrArg Fin.val h; dsimp at h'; omega)) _ _
      by_cases hij : i = j
      · subst hij; by_cases hi : i.1 < 2 * m
        · have hcos : Function.update x r s ⟨2 * (i.1 / 2), by omega⟩ =
              x ⟨2 * (i.1 / 2), by omega⟩ :=
            Function.update_of_ne
              (fun h ↦ hr (by have h' := congrArg Fin.val h; dsimp at h'; omega)) _ _
          simp only [ybOddMetricReal_apply, ↓reduceIte, hi, ↓reduceDIte, hθ, hcos]
        · simp only [ybOddMetricReal_apply, ↓reduceIte, hi, ↓reduceDIte, hθ]
      · simp only [ybOddMetricReal_apply, hij, ↓reduceIte]

/-- Exact characterization of constant coordinate-shift Killing fields on $\mathbb{S}^{2m+1}$:
precisely the $m + 1$ cyclic shift directions $(\phi_1, \dots, \phi_m, \chi)$. -/
theorem ybOdd_constShift_isKillingField_iff {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0)
    (v : Fin (2 * m + 1) → ℝ) :
    (∀ (x : ybOddRegularOpen m) (u w : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x),
        ybOddNondegenMetric hm ht x ((ybOddNondegenMetric hm ht).leviCivitaConnection
            (constShiftVectorField (ybOddRegularOpen m) v) x u) w +
          ybOddNondegenMetric hm ht x u ((ybOddNondegenMetric hm ht).leviCivitaConnection
            (constShiftVectorField (ybOddRegularOpen m) v) x w) = 0) ↔
      ∀ k : Fin m, v ⟨2 * k.1, by omega⟩ = 0 := by
  rw [ybOddNondegenMetric, isKillingField_openChartMetricOfMatrix_constShift_iff
    (ybOddRegularOpen m) (ybOddMetricReal m t) (contDiffOn_ybOddMetricReal m t)
    (fun x _ ↦ isSymm_ybOddMetricReal m t x) (fun _ hx ↦ det_ybOddMetricReal_ne_zero hm ht hx) v]
  exact ybOdd_constShift_jet_iff hm ht v

private theorem dualOdd_constShift_jet_iff {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0)
    (v : Fin (2 * m + 1) → ℝ) : (∀ x ∈ dualOddRegularOpen m, ∀ i j : Fin (2 * m + 1),
      ∑ r : Fin (2 * m + 1), v r * fderiv ℝ (fun z ↦ dualOddMetricReal m t z i j) x
        (Pi.single r 1) = 0) ↔ v 0 = 0 ∧ ∀ k : Fin m, v ⟨2 * k.1 + 1, by omega⟩ = 0 := by
  have hκ0 := kappaRG_ne_zero_of_pos_neg (by positivity : (0 : ℝ) < 2 * (m : ℝ)) ht
  have hκ1 := (sqrt_one_sub_kappaRG_sq (2 * m) 1 t).1
  let idx : Fin (m + 1) → Fin (2 * m + 1) :=
    fun k ↦ if k.1 = 0 then ⟨0, by omega⟩ else ⟨2 * k.1 - 1, by omega⟩
  have hidx : Function.Injective idx := fun a b h ↦ by
    have h' := congrArg Fin.val h; by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (by omega)
    · exfalso; simp only [idx, ha, hb, ↓reduceIte] at h'; omega
    · exfalso; simp only [idx, ha, hb, ↓reduceIte] at h'; omega
    · simp only [idx, ha, hb, ↓reduceIte] at h'; exact Fin.ext (by omega)
  have hθ (z : Fin (2 * m + 1) → ℝ) : dualTheta z = fun j ↦ z (idx j) := by
    ext j; simp only [dualTheta_apply, idx]; split_ifs <;> rfl
  constructor
  · intro hK
    have hx0 : (fun _ : Fin (2 * m + 1) ↦ Real.pi / 4) ∈ dualOddRegularOpen m :=
      (mem_dualOddRegularSet_iff m _).mpr fun _ ↦ by rw [hθ]; exact pi_div_four_reg
    have hall := eq_zero_of_sphereS_triangular hκ0 hκ1 hidx v fun k ↦ ?_
    · refine ⟨by simpa [idx] using hall ⟨0, Nat.succ_pos m⟩, fun k ↦ ?_⟩
      have hidx_k : idx ⟨k.1 + 1, by omega⟩ = ⟨2 * k.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp [idx]; omega)
      simpa [hidx_k] using hall ⟨k.1 + 1, by omega⟩
    · have hk := hK _ hx0 (idx k) (idx k)
      rwa [show (fun z ↦ dualOddMetricReal m t z (idx k) (idx k)) =
          fun z ↦ sphereS (m + 1) (kappaRG (2 * m) 1 t) (fun j ↦ z (idx j)) k from funext fun z ↦ by
        by_cases hk0 : k.1 = 0
        · obtain rfl : k = ⟨0, Nat.succ_pos m⟩ := Fin.ext hk0
          simp only [dualOddMetricReal_apply, ↓reduceIte, idx, hθ]
        · have hne0 : (idx k).1 ≠ 0 := by dsimp [idx]; simp only [hk0, ↓reduceIte]; omega
          have hmod1 : (idx k).1 % 2 = 1 := by dsimp [idx]; simp only [hk0, ↓reduceIte]; omega
          have hdiv : (⟨((idx k).1 + 1) / 2, by omega⟩ : Fin (m + 1)) = k :=
            Fin.ext (by dsimp [idx]; simp only [hk0, ↓reduceIte]; omega)
          simp only [dualOddMetricReal_apply, ↓reduceIte, hne0, hmod1, hdiv, hθ]] at hk
  · rintro ⟨hv0, hvodd⟩ x hx i j; refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr0 : r.1 = 0
    · rw [show r = 0 from Fin.ext hr0, hv0, zero_mul]
    · by_cases hr1 : r.1 % 2 = 1
      · rw [show r = ⟨2 * (r.1 / 2) + 1, by omega⟩ from Fin.ext (by dsimp; omega),
          hvodd ⟨r.1 / 2, by omega⟩, zero_mul]
      · have hdiff : DifferentiableAt ℝ (fun z ↦ dualOddMetricReal m t z i j) x :=
          ((contDiffOn_dualOddMetricReal m t i j).contDiffAt
            ((dualOddRegularOpen m).isOpen.mem_nhds hx)).differentiableAt (by simp)
        rw [← coordDeriv_eq_fderiv hdiff r, coordDeriv_of_indep _ _ _ fun s ↦ ?_, mul_zero]
        have hdu : dualTheta (Function.update x r s) = dualTheta x := funext fun k ↦ by
          simp only [dualTheta_apply]; by_cases hk0 : k.1 = 0
          · simp only [hk0, ↓reduceIte]
            exact Function.update_of_ne (fun h ↦ hr0 (congrArg Fin.val h).symm) _ _
          · simp only [hk0, ↓reduceIte]
            exact Function.update_of_ne
              (fun h ↦ hr1 (by have h' := congrArg Fin.val h; dsimp at h'; omega)) _ _
        simp only [dualOddMetricReal_apply, hdu]

/-- Exact characterization of constant coordinate-shift Killing fields on
$\mathrm{dual}\text{-}\mathbb{S}^{2m+1}$: precisely the $m$ cyclic shifts
$(\phi_2, \dots, \phi_{m+1})$. -/
theorem dualOdd_constShift_isKillingField_iff {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0)
    (v : Fin (2 * m + 1) → ℝ) :
    (∀ (x : dualOddRegularOpen m) (u w : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x),
        dualOddNondegenMetric hm ht x ((dualOddNondegenMetric hm ht).leviCivitaConnection
            (constShiftVectorField (dualOddRegularOpen m) v) x u) w +
          dualOddNondegenMetric hm ht x u ((dualOddNondegenMetric hm ht).leviCivitaConnection
            (constShiftVectorField (dualOddRegularOpen m) v) x w) = 0) ↔
      v 0 = 0 ∧ ∀ k : Fin m, v ⟨2 * k.1 + 1, by omega⟩ = 0 := by
  rw [dualOddNondegenMetric, isKillingField_openChartMetricOfMatrix_constShift_iff
    (dualOddRegularOpen m) (dualOddMetricReal m t) (contDiffOn_dualOddMetricReal m t)
    (fun x _ ↦ isSymm_dualOddMetricReal m t x)
    (fun _ hx ↦ det_dualOddMetricReal_ne_zero hm ht hx) v]
  exact dualOdd_constShift_jet_iff hm ht v

/-- Shift invariance of `(ybOddBField, ybOddV, ybOddOmega)` along all $m + 1$ cyclic directions. -/
theorem ybOdd_background_coordDeriv_eq_zero {m : ℕ} (t : ℝ) (x : Fin (2 * m + 1) → ℝ)
    {r : Fin (2 * m + 1)} (hr : ∀ k : Fin m, r ≠ ⟨2 * k.1, by omega⟩) (i j : Fin (2 * m + 1)) :
    coordDeriv r (fun y ↦ ybOddBField m t y i j) x = 0 ∧
      coordDeriv r (fun y ↦ ybOddV m t y i) x = 0 ∧
      coordDeriv r (fun y ↦ ybOddOmega m t y i) x = 0 := by
  have hθ (s : ℝ) : (fun k : Fin m ↦ Function.update x r s ⟨2 * k.1, by omega⟩) =
      fun k : Fin m ↦ x ⟨2 * k.1, by omega⟩ := funext fun k ↦ Function.update_of_ne (hr k).symm _ _
  by_cases hi : i.1 < 2 * m
  · have hcos (s : ℝ) : Function.update x r s ⟨2 * (i.1 / 2), by omega⟩ =
        x ⟨2 * (i.1 / 2), by omega⟩ :=
      Function.update_of_ne (hr ⟨i.1 / 2, by omega⟩).symm _ _
    exact ⟨coordDeriv_of_indep _ _ _ fun s ↦ by simp only [ybOddBField_apply, hθ],
      coordDeriv_of_indep _ _ _ fun s ↦ by simp only [ybOddV_apply, hθ, hcos],
      coordDeriv_of_indep _ _ _ fun s ↦ by simp only [ybOddOmega_apply, hθ, hcos]⟩
  · exact ⟨coordDeriv_of_indep _ _ _ fun s ↦ by simp only [ybOddBField_apply, hθ],
      coordDeriv_of_indep _ _ _ fun s ↦ by simp only [ybOddV_apply, hi, false_and, ↓reduceDIte],
      coordDeriv_of_indep _ _ _ fun s ↦ by
        simp only [ybOddOmega_apply, hi, false_and, ↓reduceDIte]⟩

/-- Shift invariance of `(dualOddBField, dualOddV, dualOddOmega)` along all $m$ cyclic shifts. -/
theorem dualOdd_background_coordDeriv_eq_zero {m : ℕ} (t : ℝ) (x : Fin (2 * m + 1) → ℝ)
    {r : Fin (2 * m + 1)} (hr : r ≠ 0 ∧ ∀ k : Fin m, r ≠ ⟨2 * k.1 + 1, by omega⟩)
    (i j : Fin (2 * m + 1)) :
    coordDeriv r (fun y ↦ dualOddBField m t y i j) x = 0 ∧
      coordDeriv r (fun y ↦ dualOddV m t y i) x = 0 ∧
      coordDeriv r (fun y ↦ dualOddOmega m t y i) x = 0 := by
  have hdu (s : ℝ) : dualTheta (Function.update x r s) = dualTheta x := funext fun k ↦ by
    simp only [dualTheta_apply]; by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte]; exact Function.update_of_ne (fun h ↦ hr.1 h.symm) _ _
    · simp only [hk0, ↓reduceIte]
      rw [show (⟨2 * k.1 - 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * (k.1 - 1) + 1, by omega⟩ from
        Fin.ext (by dsimp; omega)]
      exact Function.update_of_ne (hr.2 ⟨k.1 - 1, by omega⟩).symm _ _
  exact ⟨coordDeriv_of_indep _ _ _ fun s ↦ by simp only [dualOddBField_apply, hdu],
    coordDeriv_of_indep _ _ _ fun s ↦ by simp only [dualOddV_apply, hdu],
    coordDeriv_of_indep _ _ _ fun s ↦ by simp only [dualOddOmega_apply, hdu]⟩

/-- Linear subspace of constant coordinate-shift Killing vectors on $\mathbb{S}^{2m+1}$. -/
def ybOddKillingShiftSubmodule (m : ℕ) (t : ℝ) : Submodule ℝ (Fin (2 * m + 1) → ℝ) where
  carrier := {v | ∀ x ∈ ybOddRegularOpen m, ∀ i j : Fin (2 * m + 1),
    ∑ r : Fin (2 * m + 1), v r * fderiv ℝ (fun z ↦ ybOddMetricReal m t z i j) x (Pi.single r 1) = 0}
  zero_mem' _ _ _ _ := by simp
  add_mem' hu hv x hx i j := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu x hx i j, hv x hx i j, add_zero]
  smul_mem' _ _ hv x hx i j := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hv x hx i j, mul_zero]

theorem ybOddKillingShiftSubmodule_def (m : ℕ) (t : ℝ) :
    (ybOddKillingShiftSubmodule m t : Set (Fin (2 * m + 1) → ℝ)) =
      {v | ∀ x ∈ ybOddRegularOpen m, ∀ i j : Fin (2 * m + 1), ∑ r : Fin (2 * m + 1),
        v r * fderiv ℝ (fun z ↦ ybOddMetricReal m t z i j) x (Pi.single r 1) = 0} := by rfl

theorem mem_ybOddKillingShiftSubmodule_iff_isKillingField {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t < 0) (v : Fin (2 * m + 1) → ℝ) : v ∈ ybOddKillingShiftSubmodule m t ↔
      ∀ (x : ybOddRegularOpen m) (u w : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x),
        ybOddNondegenMetric hm ht x ((ybOddNondegenMetric hm ht).leviCivitaConnection
            (constShiftVectorField (ybOddRegularOpen m) v) x u) w +
          ybOddNondegenMetric hm ht x u ((ybOddNondegenMetric hm ht).leviCivitaConnection
            (constShiftVectorField (ybOddRegularOpen m) v) x w) = 0 := by
  rw [ybOdd_constShift_isKillingField_iff hm ht v]; exact ybOdd_constShift_jet_iff hm ht v

/-- Linear subspace of constant coordinate-shift Killing vectors on
$\mathrm{dual}\text{-}\mathbb{S}^{2m+1}$. -/
def dualOddKillingShiftSubmodule (m : ℕ) (t : ℝ) : Submodule ℝ (Fin (2 * m + 1) → ℝ) where
  carrier := {v | ∀ x ∈ dualOddRegularOpen m, ∀ i j : Fin (2 * m + 1), ∑ r : Fin (2 * m + 1),
    v r * fderiv ℝ (fun z ↦ dualOddMetricReal m t z i j) x (Pi.single r 1) = 0}
  zero_mem' _ _ _ _ := by simp
  add_mem' hu hv x hx i j := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu x hx i j, hv x hx i j, add_zero]
  smul_mem' _ _ hv x hx i j := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hv x hx i j, mul_zero]

theorem dualOddKillingShiftSubmodule_def (m : ℕ) (t : ℝ) :
    (dualOddKillingShiftSubmodule m t : Set (Fin (2 * m + 1) → ℝ)) =
      {v | ∀ x ∈ dualOddRegularOpen m, ∀ i j : Fin (2 * m + 1), ∑ r : Fin (2 * m + 1),
        v r * fderiv ℝ (fun z ↦ dualOddMetricReal m t z i j) x (Pi.single r 1) = 0} := by rfl

theorem mem_dualOddKillingShiftSubmodule_iff_isKillingField {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t < 0) (v : Fin (2 * m + 1) → ℝ) : v ∈ dualOddKillingShiftSubmodule m t ↔
      ∀ (x : dualOddRegularOpen m) (u w : TangentSpace 𝓘(ℝ, Fin (2 * m + 1) → ℝ) x),
        dualOddNondegenMetric hm ht x ((dualOddNondegenMetric hm ht).leviCivitaConnection
            (constShiftVectorField (dualOddRegularOpen m) v) x u) w +
          dualOddNondegenMetric hm ht x u ((dualOddNondegenMetric hm ht).leviCivitaConnection
            (constShiftVectorField (dualOddRegularOpen m) v) x w) = 0 := by
  rw [dualOdd_constShift_isKillingField_iff hm ht v]; exact dualOdd_constShift_jet_iff hm ht v

/-- `ybOddRegularOpen m` is invariant under constant shifts in `ybOddKillingShiftSubmodule m t`. -/
theorem ybOddRegularOpen_add_mem {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0)
    {v : Fin (2 * m + 1) → ℝ} (hv : v ∈ ybOddKillingShiftSubmodule m t)
    {x : Fin (2 * m + 1) → ℝ} (hx : x ∈ ybOddRegularOpen m) : x + v ∈ ybOddRegularOpen m :=
  (mem_ybOddRegularSet_iff m _).mpr fun k ↦ by
    rw [Pi.add_apply, (ybOdd_constShift_jet_iff hm ht v).mp hv k, add_zero]
    exact (mem_ybOddRegularSet_iff m x).mp hx k

/-- Every constant shift in `ybOddKillingShiftSubmodule m t` acts as a genuine
`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry` on `ybOddRegularOpen m`. -/
theorem ybOdd_shift_isLocalIsometry {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0)
    {v : Fin (2 * m + 1) → ℝ} (hv : v ∈ ybOddKillingShiftSubmodule m t) :
    (ybOddNondegenMetric hm ht).IsLocalIsometry (ybOddNondegenMetric hm ht)
      fun x : ybOddRegularOpen m ↦ ⟨x.1 + v, ybOddRegularOpen_add_mem hm ht hv x.2⟩ := by
  have hv0 := (ybOdd_constShift_jet_iff hm ht v).mp hv
  rw [ybOddNondegenMetric]
  refine isLocalIsometry_openChartMetricOfMatrix_shift (ybOddRegularOpen m) (ybOddMetricReal m t)
    (contDiffOn_ybOddMetricReal m t) (fun x _ ↦ isSymm_ybOddMetricReal m t x)
    (fun _ hx ↦ det_ybOddMetricReal_ne_zero hm ht hx) v
    (fun _ hx ↦ ybOddRegularOpen_add_mem hm ht hv hx) fun x _ ↦ ?_
  have hθ : (fun k : Fin m ↦ (x + v) ⟨2 * k.1, by omega⟩) =
      fun k : Fin m ↦ x ⟨2 * k.1, by omega⟩ := funext fun k ↦ by rw [Pi.add_apply, hv0 k, add_zero]
  rw [ybOddMetricReal_def, ybOddMetricReal_def]; congr 1; ext i
  by_cases hi : i.1 < 2 * m
  · by_cases hi2 : i.1 % 2 = 0 <;> simp only [hi, ↓reduceDIte, hi2, ↓reduceIte, hθ]
    rw [show (x + v) ⟨2 * (i.1 / 2), by omega⟩ = x ⟨2 * (i.1 / 2), by omega⟩ from
      by rw [Pi.add_apply, hv0 ⟨i.1 / 2, by omega⟩, add_zero]]
  · simp only [hi, ↓reduceDIte, hθ]

private theorem dualTheta_add_eq_of_mem {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0)
    {v : Fin (2 * m + 1) → ℝ} (hv : v ∈ dualOddKillingShiftSubmodule m t)
    (x : Fin (2 * m + 1) → ℝ) : dualTheta (x + v) = dualTheta x := by
  obtain ⟨hv0, hvodd⟩ := (dualOdd_constShift_jet_iff hm ht v).mp hv
  ext k; simp only [dualTheta_apply, Pi.add_apply]; by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceIte]
    rw [show (⟨0, by omega⟩ : Fin (2 * m + 1)) = 0 from rfl, hv0, add_zero]
  · simp only [hk0, ↓reduceIte]
    rw [show (⟨2 * k.1 - 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * (k.1 - 1) + 1, by omega⟩ from
      Fin.ext (by dsimp; omega), hvodd ⟨k.1 - 1, by omega⟩, add_zero]

/-- `dualOddRegularOpen m` is invariant under constant shifts in
`dualOddKillingShiftSubmodule m t`. -/
theorem dualOddRegularOpen_add_mem {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0)
    {v : Fin (2 * m + 1) → ℝ} (hv : v ∈ dualOddKillingShiftSubmodule m t)
    {x : Fin (2 * m + 1) → ℝ} (hx : x ∈ dualOddRegularOpen m) : x + v ∈ dualOddRegularOpen m :=
  (mem_dualOddRegularSet_iff m _).mpr fun k ↦ by
    rw [dualTheta_add_eq_of_mem hm ht hv x]; exact (mem_dualOddRegularSet_iff m x).mp hx k

/-- Every constant shift in `dualOddKillingShiftSubmodule m t` acts as a genuine
`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry` on `dualOddRegularOpen m`. -/
theorem dualOdd_shift_isLocalIsometry {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0)
    {v : Fin (2 * m + 1) → ℝ} (hv : v ∈ dualOddKillingShiftSubmodule m t) :
    (dualOddNondegenMetric hm ht).IsLocalIsometry (dualOddNondegenMetric hm ht)
      fun x : dualOddRegularOpen m ↦ ⟨x.1 + v, dualOddRegularOpen_add_mem hm ht hv x.2⟩ := by
  rw [dualOddNondegenMetric]
  refine isLocalIsometry_openChartMetricOfMatrix_shift (dualOddRegularOpen m)
    (dualOddMetricReal m t) (contDiffOn_dualOddMetricReal m t)
    (fun x _ ↦ isSymm_dualOddMetricReal m t x)
    (fun _ hx ↦ det_dualOddMetricReal_ne_zero hm ht hx) v
    (fun _ hx ↦ dualOddRegularOpen_add_mem hm ht hv hx) fun x _ ↦ ?_
  rw [dualOddMetricReal_def, dualOddMetricReal_def, dualTheta_add_eq_of_mem hm ht hv x]

private theorem finrank_submodule_of_coordSupport {n : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (S : Finset (Fin n)) (hW : ∀ v, v ∈ W ↔ ∀ i, i ∉ S → v i = 0) :
    Module.finrank ℝ W = S.card := by
  let e : W ≃ₗ[ℝ] (S → ℝ) :=
    { toFun := fun v j ↦ v.1 j.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun w ↦ ⟨fun i ↦ if hi : i ∈ S then w ⟨i, hi⟩ else 0,
        (hW _).mpr fun i hi ↦ by simp [hi]⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hi : i ∈ S <;> simp [hi, (hW v.1).mp v.2 i]
      right_inv := fun w ↦ funext fun j ↦ by simp [j.2] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- $\mathbb{S}^{2m+1}$ ($N = m + 1$) has an $(m + 1)$-dim ($\mathrm{U}(1)^N$) space of shifts. -/
theorem finrank_ybOddKillingShiftSubmodule {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0) :
    Module.finrank ℝ (ybOddKillingShiftSubmodule m t) = m + 1 := by
  let g : Fin (m + 1) → Fin (2 * m + 1) :=
    fun j ↦ if _ : j.1 < m then ⟨2 * j.1 + 1, by omega⟩ else ⟨2 * m, by omega⟩
  have hg : Function.Injective g := fun a b h ↦ by
    have h' := congrArg Fin.val h; dsimp [g] at h'
    by_cases ha : a.1 < m <;> by_cases hb : b.1 < m <;>
      simp only [ha, hb, ↓reduceDIte] at h' <;> exact Fin.ext (by omega)
  let S : Finset (Fin (2 * m + 1)) := Finset.univ.map ⟨g, hg⟩
  have hmem (i : Fin (2 * m + 1)) : i ∈ S ↔ ¬(i.1 < 2 * m ∧ i.1 % 2 = 0) := by
    rw [Finset.mem_map]; constructor
    · rintro ⟨j, _, rfl⟩; change ¬((g j).1 < 2 * m ∧ (g j).1 % 2 = 0); dsimp [g]
      by_cases hj : j.1 < m <;> simp only [hj, ↓reduceDIte] <;> omega
    · intro hi; by_cases hlt : i.1 < 2 * m
      · by_cases hj : i.1 / 2 < m
        · exact ⟨⟨i.1 / 2, by omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp [g]; simp only [hj, ↓reduceDIte]; omega)⟩
        · exfalso; omega
      · exact ⟨⟨m, by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp [g]; simp only [lt_irrefl, ↓reduceDIte]; omega)⟩
  rw [finrank_submodule_of_coordSupport (ybOddKillingShiftSubmodule m t) S fun v ↦ ?_]
  · simp [S]
  · rw [← SetLike.mem_coe, ybOddKillingShiftSubmodule_def, Set.mem_ofPred_eq,
      ybOdd_constShift_jet_iff hm ht v]
    exact ⟨fun hv i hi ↦ by
        rw [hmem, not_not] at hi
        rw [show i = ⟨2 * (i.1 / 2), by omega⟩ from Fin.ext (by dsimp; omega)]
        exact hv ⟨i.1 / 2, by omega⟩,
      fun hv k ↦ hv ⟨2 * k.1, by omega⟩
        (by rw [hmem, not_not]; dsimp; exact ⟨by omega, by omega⟩)⟩

/-- $\mathrm{dual}\text{-}\mathbb{S}^{2m+1}$ ($N = m + 1$) has an $m$-dim ($\mathrm{U}(1)^{N-1}$)
space of constant Killing shifts. -/
theorem finrank_dualOddKillingShiftSubmodule {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0) :
    Module.finrank ℝ (dualOddKillingShiftSubmodule m t) = m := by
  let g : Fin m → Fin (2 * m + 1) := fun k ↦ ⟨2 * k.1 + 2, by omega⟩
  have hg : Function.Injective g := fun a b h ↦
    Fin.ext (by have h' := congrArg Fin.val h; dsimp [g] at h'; omega)
  let S : Finset (Fin (2 * m + 1)) := Finset.univ.map ⟨g, hg⟩
  have hmem (i : Fin (2 * m + 1)) : i ∈ S ↔ i.1 ≠ 0 ∧ i.1 % 2 = 0 := by
    rw [Finset.mem_map]; constructor
    · rintro ⟨k, _, rfl⟩; change (g k).1 ≠ 0 ∧ (g k).1 % 2 = 0; dsimp [g]; omega
    · rintro ⟨h0, h2⟩
      exact ⟨⟨(i.1 - 2) / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [g]; omega)⟩
  rw [finrank_submodule_of_coordSupport (dualOddKillingShiftSubmodule m t) S fun v ↦ ?_]
  · simp [S]
  · rw [← SetLike.mem_coe, dualOddKillingShiftSubmodule_def, Set.mem_ofPred_eq,
      dualOdd_constShift_jet_iff hm ht v]
    exact ⟨fun ⟨hv0, hvodd⟩ i hi ↦ by
        rw [hmem] at hi; by_cases hi0 : i.1 = 0
        · rw [show i = 0 from Fin.ext hi0, hv0]
        · rw [show i = ⟨2 * (i.1 / 2) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
          exact hvodd ⟨i.1 / 2, by omega⟩,
      fun hv ↦ ⟨hv 0 (by rw [hmem]; simp),
        fun k ↦ hv ⟨2 * k.1 + 1, by omega⟩ (by rw [hmem]; dsimp; omega)⟩⟩

/-- **One fewer Killing isometry in the dual regime**: $m + 1$ vs $m$ for every $m \ge 1, t < 0$. -/
theorem dualOdd_one_fewer_killing_shift {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t < 0) :
    Module.finrank ℝ (dualOddKillingShiftSubmodule m t) + 1 =
      Module.finrank ℝ (ybOddKillingShiftSubmodule m t) := by
  rw [finrank_dualOddKillingShiftSubmodule hm ht, finrank_ybOddKillingShiftSubmodule hm ht]

/-- Specialization to $\mathbb{S}^3$ ($m = 1$, $N = 2$): 1 vs 2 Killing shifts. -/
theorem dualS3_one_fewer_killing_shift {t : ℝ} (ht : t < 0) :
    Module.finrank ℝ (dualOddKillingShiftSubmodule 1 t) = 1 ∧
      Module.finrank ℝ (ybOddKillingShiftSubmodule 1 t) = 2 :=
  ⟨finrank_dualOddKillingShiftSubmodule le_rfl ht, finrank_ybOddKillingShiftSubmodule le_rfl ht⟩

/-- Specialization to $\mathbb{S}^5$ ($m = 2$, $N = 3$): 2 vs 3 Killing shifts. -/
theorem dualS5_one_fewer_killing_shift {t : ℝ} (ht : t < 0) :
    Module.finrank ℝ (dualOddKillingShiftSubmodule 2 t) = 2 ∧
      Module.finrank ℝ (ybOddKillingShiftSubmodule 2 t) = 3 :=
  ⟨finrank_dualOddKillingShiftSubmodule (by omega) ht,
    finrank_ybOddKillingShiftSubmodule (by omega) ht⟩

/-! ### 3. $\mathbb{Z}_2$ Outer Automorphism Symmetry Breaking on $\mathfrak{so}(2N)$ -/

/-- Improper orthogonal reflection $J = \mathrm{diag}(1, \dots, 1, -1)$ of size $2N \times 2N$. -/
def soReflectionMat (N : ℕ) (𝕜 : Type*) [Ring 𝕜] : Matrix (Fin (2 * N)) (Fin (2 * N)) 𝕜 :=
  Matrix.diagonal fun i ↦ if i.1 + 1 = 2 * N then (-1 : 𝕜) else 1

theorem soReflectionMat_def (N : ℕ) (𝕜 : Type*) [Ring 𝕜] : soReflectionMat N 𝕜 =
    Matrix.diagonal fun i ↦ if i.1 + 1 = 2 * N then (-1 : 𝕜) else 1 := by rfl

@[simp] theorem soReflectionMat_apply (N : ℕ) (𝕜 : Type*) [Ring 𝕜] (i j : Fin (2 * N)) :
    soReflectionMat N 𝕜 i j = if i = j then (if i.1 + 1 = 2 * N then (-1 : 𝕜) else 1) else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [soReflectionMat_def, Matrix.diagonal_apply_eq, ↓reduceIte]
  · simp only [soReflectionMat_def, Matrix.diagonal_apply_ne _ hij, hij, ↓reduceIte]

theorem soReflectionMat_mul_self (N : ℕ) (𝕜 : Type*) [Ring 𝕜] :
    soReflectionMat N 𝕜 * soReflectionMat N 𝕜 = 1 := by
  rw [soReflectionMat_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; split_ifs <;> simp

theorem soReflectionMat_transpose (N : ℕ) (𝕜 : Type*) [Ring 𝕜] :
    (soReflectionMat N 𝕜)ᵀ = soReflectionMat N 𝕜 := Matrix.diagonal_transpose _

/-- For $N \ge 1$, the reflection matrix `soReflectionMat N 𝕜` has determinant $-1$. -/
theorem det_soReflectionMat {N : ℕ} (hN : 1 ≤ N) (𝕜 : Type*) [CommRing 𝕜] :
    (soReflectionMat N 𝕜).det = -1 := by
  rw [soReflectionMat_def, Matrix.det_diagonal, Finset.prod_eq_single (⟨2 * N - 1, by omega⟩ :
      Fin (2 * N)) (fun i _ hi ↦ by
        simp [show i.1 + 1 ≠ 2 * N from fun h ↦ hi (Fin.ext (by dsimp; omega))])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [show (⟨2 * N - 1, by omega⟩ : Fin (2 * N)).1 + 1 = 2 * N by dsimp; omega]

private theorem soReflectionMat_conj_mem_so (N : ℕ) (𝕜 : Type*) [CommRing 𝕜]
    (A : LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜) :
    soReflectionMat N 𝕜 * A.1 * soReflectionMat N 𝕜 ∈ LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜 := by
  rw [LieAlgebra.Orthogonal.mem_so, Matrix.transpose_mul, Matrix.transpose_mul,
    soReflectionMat_transpose, (LieAlgebra.Orthogonal.mem_so (Fin (2 * N)) 𝕜 A.1).mp A.2,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

private lemma soReflectionMat_conj_self (N : ℕ) (𝕜 : Type*) [Ring 𝕜]
    (M : Matrix (Fin (2 * N)) (Fin (2 * N)) 𝕜) :
    soReflectionMat N 𝕜 * (soReflectionMat N 𝕜 * M * soReflectionMat N 𝕜) *
      soReflectionMat N 𝕜 = M := by
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (soReflectionMat N 𝕜),
    soReflectionMat_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- The $\mathbb{Z}_2$ outer automorphism $A \mapsto J A J$ of $\mathfrak{so}(2N)$. -/
def soOuterReflection (N : ℕ) (𝕜 : Type*) [CommRing 𝕜] :
    LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜 ≃ₗ⁅𝕜⁆ LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜 where
  toFun A := ⟨soReflectionMat N 𝕜 * A.1 * soReflectionMat N 𝕜, soReflectionMat_conj_mem_so N 𝕜 A⟩
  map_add' A B := Subtype.ext <| by
    change soReflectionMat N 𝕜 * (A.1 + B.1) * _ = _; rw [Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' c A := Subtype.ext <| by
    simp only [SetLike.val_smul, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
  map_lie' {A B} := Subtype.ext <| by
    change soReflectionMat N 𝕜 * (A.1 * B.1 - B.1 * A.1) * soReflectionMat N 𝕜 =
      (soReflectionMat N 𝕜 * A.1 * soReflectionMat N 𝕜) * (soReflectionMat N 𝕜 * B.1 *
        soReflectionMat N 𝕜) - (soReflectionMat N 𝕜 * B.1 * soReflectionMat N 𝕜) *
        (soReflectionMat N 𝕜 * A.1 * soReflectionMat N 𝕜)
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    congr 1 <;> rw [← Matrix.mul_assoc (soReflectionMat N 𝕜) (soReflectionMat N 𝕜),
      soReflectionMat_mul_self, Matrix.one_mul]
  invFun A := ⟨soReflectionMat N 𝕜 * A.1 * soReflectionMat N 𝕜, soReflectionMat_conj_mem_so N 𝕜 A⟩
  left_inv A := Subtype.ext (soReflectionMat_conj_self N 𝕜 A.1)
  right_inv A := Subtype.ext (soReflectionMat_conj_self N 𝕜 A.1)

theorem soOuterReflection_def (N : ℕ) (𝕜 : Type*) [CommRing 𝕜]
    (A : LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜) :
    (soOuterReflection N 𝕜 A).1 = soReflectionMat N 𝕜 * A.1 * soReflectionMat N 𝕜 := by rfl

@[simp] theorem soOuterReflection_apply (N : ℕ) (𝕜 : Type*) [CommRing 𝕜]
    (A : LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜) :
    (soOuterReflection N 𝕜 A).1 = soReflectionMat N 𝕜 * A.1 * soReflectionMat N 𝕜 := by rfl

theorem soOuterReflection_involutive (N : ℕ) (𝕜 : Type*) [CommRing 𝕜]
    (A : LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜) :
    soOuterReflection N 𝕜 (soOuterReflection N 𝕜 A) = A := (soOuterReflection N 𝕜).left_inv A

theorem soOuterReflection_symm (N : ℕ) (𝕜 : Type*) [CommRing 𝕜] :
    (soOuterReflection N 𝕜).symm = soOuterReflection N 𝕜 := by rfl

/-- Fixed-point Lie subalgebra $\mathfrak{so}(2N)^{\mathbb{Z}_2}$ of `soOuterReflection N 𝕜`. -/
def soOuterFixedSubalgebra (N : ℕ) (𝕜 : Type*) [CommRing 𝕜] :
    LieSubalgebra 𝕜 (LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜) where
  carrier := {A | soOuterReflection N 𝕜 A = A}
  zero_mem' := map_zero _
  add_mem' hA hB := by change soOuterReflection N 𝕜 (_ + _) = _; rw [map_add, hA, hB]
  smul_mem' c {A} hA := by change soOuterReflection N 𝕜 (c • A) = _; rw [map_smul, hA]
  lie_mem' hA hB := by change soOuterReflection N 𝕜 ⁅_, _⁆ = _; rw [LieEquiv.map_lie, hA, hB]

theorem soOuterFixedSubalgebra_def (N : ℕ) (𝕜 : Type*) [CommRing 𝕜] :
    (soOuterFixedSubalgebra N 𝕜 : Set (LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜)) =
      {A | soOuterReflection N 𝕜 A = A} := by rfl

@[simp] theorem mem_soOuterFixedSubalgebra_iff (N : ℕ) (𝕜 : Type*) [CommRing 𝕜]
    (A : LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜) :
    A ∈ soOuterFixedSubalgebra N 𝕜 ↔ soOuterReflection N 𝕜 A = A := by rfl

private theorem soReflectionMat_conj_apply (N : ℕ) (𝕜 : Type*) [Ring 𝕜]
    (M : Matrix (Fin (2 * N)) (Fin (2 * N)) 𝕜) (i j : Fin (2 * N)) :
    (soReflectionMat N 𝕜 * M * soReflectionMat N 𝕜) i j =
      (if i.1 + 1 = 2 * N then (-1 : 𝕜) else 1) * M i j *
        (if j.1 + 1 = 2 * N then (-1 : 𝕜) else 1) := by
  simp only [soReflectionMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Over a characteristic-zero field, $A \in \mathfrak{so}(2N)$ is fixed by `soOuterReflection`
iff its last row and last column vanish. -/
theorem mem_soOuterFixedSubalgebra_iff_last_zero {N : ℕ} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (A : LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜) :
    A ∈ soOuterFixedSubalgebra N 𝕜 ↔
      ∀ i j : Fin (2 * N), (i.1 + 1 = 2 * N ∨ j.1 + 1 = 2 * N) → A.1 i j = 0 := by
  have hA := (LieAlgebra.Orthogonal.mem_so (Fin (2 * N)) 𝕜 A.1).mp A.2
  have hneg : ∀ x : 𝕜, -x = x → x = 0 := fun x hx ↦
    (mul_eq_zero.mp (by linear_combination -hx : (2 : 𝕜) * x = 0)).resolve_left (by norm_num)
  constructor
  · intro hfix i j hij
    have hdiag (k : Fin (2 * N)) : A.1 k k = 0 :=
      hneg _ (by simpa [Matrix.transpose_apply] using (congrFun (congrFun hA k) k).symm)
    have hEntry := congrFun (congrFun (congrArg Subtype.val hfix) i) j
    rw [soOuterReflection_apply, soReflectionMat_conj_apply] at hEntry
    rcases hij with hi | hj <;> [by_cases h' : j.1 + 1 = 2 * N; by_cases h' : i.1 + 1 = 2 * N]
    · exact (Fin.ext (by omega) : i = j) ▸ hdiag i
    · simp only [hi, h', ↓reduceIte, neg_one_mul, mul_one] at hEntry; exact hneg _ hEntry
    · exact (Fin.ext (by omega) : i = j) ▸ hdiag i
    · simp only [h', hj, ↓reduceIte, one_mul, mul_neg_one] at hEntry; exact hneg _ hEntry
  · intro hzero; refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    rw [soOuterReflection_apply, soReflectionMat_conj_apply]
    by_cases hi : i.1 + 1 = 2 * N
    · simp [hi, hzero i j (Or.inl hi)]
    · by_cases hj : j.1 + 1 = 2 * N <;> simp [hi, hj, fun h ↦ hzero i j (Or.inr h)]

private lemma sum_fin_split_last {n : ℕ} (hn : 1 ≤ n) {α : Type*} [AddCommMonoid α]
    (f : Fin n → α) :
    ∑ i : Fin n, f i = (∑ j : Fin (n - 1), f ⟨j.1, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  let g : Fin (n - 1) ↪ Fin n :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hnot : (⟨n - 1, by omega⟩ : Fin n) ∉ Finset.univ.map g := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, g]
    rintro ⟨j, hj⟩; have := j.2; have hval : j.1 = n - 1 := congrArg Fin.val hj; omega
  have huniv : (Finset.univ : Finset (Fin n)) = insert ⟨n - 1, by omega⟩ (Finset.univ.map g) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, g, true_iff]
    exact if hk : k.1 = n - 1 then Or.inl (Fin.ext hk) else Or.inr ⟨⟨k.1, by omega⟩, Fin.ext rfl⟩
  rw [huniv, Finset.sum_insert hnot, Finset.sum_map, add_comm]; rfl

/-- Lie algebra isomorphism $\mathfrak{so}(2N)^{\mathbb{Z}_2} \cong \mathfrak{so}(2N - 1)$. -/
def soOuterFixedEquivSoOdd {N : ℕ} (hN : 1 ≤ N) (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    soOuterFixedSubalgebra N 𝕜 ≃ₗ⁅𝕜⁆ LieAlgebra.Orthogonal.so (Fin (2 * N - 1)) 𝕜 where
  toFun A := ⟨Matrix.of fun i j ↦ A.1.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩, by
    rw [LieAlgebra.Orthogonal.mem_so]; have hA := (LieAlgebra.Orthogonal.mem_so _ _ A.1.1).mp A.1.2
    ext i j; simpa [Matrix.transpose_apply] using congrFun (congrFun hA ⟨i.1, by omega⟩) _⟩
  map_add' _ _ := Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
  map_lie' {A B} := Subtype.ext (Matrix.ext fun i j ↦ by
    have hmul (X Y : soOuterFixedSubalgebra N 𝕜) : (X.1.1 * Y.1.1) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ =
        ∑ k : Fin (2 * N - 1), X.1.1 ⟨i.1, by omega⟩ ⟨k.1, by omega⟩ *
          Y.1.1 ⟨k.1, by omega⟩ ⟨j.1, by omega⟩ := by
      have hX0 := (mem_soOuterFixedSubalgebra_iff_last_zero X.1).mp X.2
      rw [Matrix.mul_apply, sum_fin_split_last (by omega : 1 ≤ 2 * N),
        hX0 _ _ (Or.inr (by change (2 * N - 1) + 1 = 2 * N; omega)), zero_mul, add_zero]
    let sub (X : soOuterFixedSubalgebra N 𝕜) :=
      Matrix.of fun p q : Fin (2 * N - 1) ↦ X.1.1 ⟨p.1, by omega⟩ ⟨q.1, by omega⟩
    change (A.1.1 * B.1.1 - B.1.1 * A.1.1) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ =
      (sub A * sub B - sub B * sub A) i j
    simp only [Matrix.sub_apply, hmul A B, hmul B A, Matrix.mul_apply, sub, Matrix.of_apply])
  invFun B := ⟨⟨Matrix.of fun i j ↦ if hi : i.1 < 2 * N - 1 then
      if hj : j.1 < 2 * N - 1 then B.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0, by
    rw [LieAlgebra.Orthogonal.mem_so]; have hB := (LieAlgebra.Orthogonal.mem_so _ _ B.1).mp B.2
    ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    by_cases hi : i.1 < 2 * N - 1 <;> by_cases hj : j.1 < 2 * N - 1 <;>
      simp only [hi, hj, ↓reduceDIte, neg_zero]
    simpa [Matrix.transpose_apply] using congrFun (congrFun hB ⟨i.1, hi⟩) ⟨j.1, hj⟩⟩, by
    rw [mem_soOuterFixedSubalgebra_iff_last_zero]; intro i j hij; simp only [Matrix.of_apply]
    rcases hij with hi | hj
    · simp [show ¬(i.1 < 2 * N - 1) by omega]
    · by_cases hi' : i.1 < 2 * N - 1 <;> simp [hi', show ¬(j.1 < 2 * N - 1) by omega]⟩
  left_inv A := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    have hA0 := (mem_soOuterFixedSubalgebra_iff_last_zero A.1).mp A.2; simp only [Matrix.of_apply]
    by_cases hi : i.1 < 2 * N - 1
    · by_cases hj : j.1 < 2 * N - 1
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceDIte]; exact (hA0 i j (Or.inr (by omega))).symm
    · simp only [hi, ↓reduceDIte]; exact (hA0 i j (Or.inl (by omega))).symm
  right_inv B := Subtype.ext <| Matrix.ext fun i j ↦ by simp

theorem soOuterFixedEquivSoOdd_def {N : ℕ} (hN : 1 ≤ N) (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    (A : soOuterFixedSubalgebra N 𝕜) (i j : Fin (2 * N - 1)) :
    (soOuterFixedEquivSoOdd hN 𝕜 A).1 i j = A.1.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by rfl

@[simp] theorem soOuterFixedEquivSoOdd_apply {N : ℕ} (hN : 1 ≤ N) (𝕜 : Type*) [Field 𝕜]
    [CharZero 𝕜] (A : soOuterFixedSubalgebra N 𝕜) (i j : Fin (2 * N - 1)) :
    (soOuterFixedEquivSoOdd hN 𝕜 A).1 i j = A.1.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by rfl

/-- Standard $k$-th Cartan generator $H_k = E_{2k, 2k+1} - E_{2k+1, 2k} \in \mathfrak{so}(2N)$. -/
def soCartanGen (N : ℕ) (𝕜 : Type*) [CommRing 𝕜] (k : Fin N) :
    LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜 :=
  ⟨Matrix.single ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ (1 : 𝕜) -
      Matrix.single ⟨2 * k.1 + 1, by omega⟩ ⟨2 * k.1, by omega⟩ (1 : 𝕜), by
    rw [LieAlgebra.Orthogonal.mem_so]; ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.single_apply,
      and_comm, neg_sub]⟩

theorem soCartanGen_def (N : ℕ) (𝕜 : Type*) [CommRing 𝕜] (k : Fin N) :
    (soCartanGen N 𝕜 k).1 = Matrix.single ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ (1 : 𝕜) -
      Matrix.single ⟨2 * k.1 + 1, by omega⟩ ⟨2 * k.1, by omega⟩ (1 : 𝕜) := by rfl

@[simp] theorem soCartanGen_apply (N : ℕ) (𝕜 : Type*) [CommRing 𝕜] (k : Fin N)
    (i j : Fin (2 * N)) : (soCartanGen N 𝕜 k).1 i j =
      (if i = ⟨2 * k.1, by omega⟩ ∧ j = ⟨2 * k.1 + 1, by omega⟩ then (1 : 𝕜) else 0) -
        (if i = ⟨2 * k.1 + 1, by omega⟩ ∧ j = ⟨2 * k.1, by omega⟩ then (1 : 𝕜) else 0) := by
  simp only [soCartanGen_def, Matrix.sub_apply, Matrix.single_apply, eq_comm]

theorem soCartanGen_lie_eq_zero (N : ℕ) (𝕜 : Type*) [CommRing 𝕜] (k l : Fin N) :
    ⁅soCartanGen N 𝕜 k, soCartanGen N 𝕜 l⁆ = 0 := by
  by_cases hkl : k = l
  · subst hkl; exact lie_self _
  · refine Subtype.ext ?_
    change (soCartanGen N 𝕜 k).1 * (soCartanGen N 𝕜 l).1 - _ = 0
    have hmul : ∀ a b : Fin N, a ≠ b → (soCartanGen N 𝕜 a).1 * (soCartanGen N 𝕜 b).1 = 0 := by
      intro a b hab; ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_; simp only [soCartanGen_apply]
      have hne : ∀ (p : Fin (2 * N)) (hp : p.1 / 2 = a.1),
          p ≠ ⟨2 * b.1, by omega⟩ ∧ p ≠ ⟨2 * b.1 + 1, by omega⟩ := fun p hp ↦
        ⟨fun h ↦ hab <| Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega),
         fun h ↦ hab <| Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      by_cases h1 : i = ⟨2 * a.1, by omega⟩ ∧ r = ⟨2 * a.1 + 1, by omega⟩
      · obtain ⟨ha, hb⟩ := hne r (by rw [h1.2]; dsimp; omega); simp [ha, hb]
      · by_cases h2 : i = ⟨2 * a.1 + 1, by omega⟩ ∧ r = ⟨2 * a.1, by omega⟩
        · obtain ⟨ha, hb⟩ := hne r (by rw [h2.2]; dsimp; omega); simp [ha, hb]
        · simp [h1, h2]
    rw [hmul k l hkl, hmul l k (Ne.symm hkl), sub_self]

theorem soCartanGen_linearIndependent (N : ℕ) (𝕜 : Type*) [Field 𝕜] :
    LinearIndependent 𝕜 (soCartanGen N 𝕜) := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hEntry := congrFun (congrFun (congrArg Subtype.val hc)
    ⟨2 * k.1, by omega⟩) ⟨2 * k.1 + 1, by omega⟩
  have hsum : (∑ j : Fin N, c j • soCartanGen N 𝕜 j).1 ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ =
      ∑ j : Fin N, c j * (soCartanGen N 𝕜 j).1 ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ := by
    simp [Matrix.sum_apply, smul_eq_mul]
  rw [hsum, ZeroMemClass.coe_zero, Matrix.zero_apply, Finset.sum_eq_single k (fun j _ hjk ↦ by
    have h1 : (⟨2 * k.1, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * j.1, by omega⟩ :=
      fun h ↦ hjk (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)).symm
    have h2 : (⟨2 * k.1, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * j.1 + 1, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    simp [soCartanGen_apply, h1, h2]) (fun h ↦ absurd (Finset.mem_univ k) h)] at hEntry
  simpa [soCartanGen_apply, show (⟨2 * k.1, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * k.1 + 1, by omega⟩ from
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega] using hEntry

/-- Standard $N$-dimensional abelian Cartan torus Lie subalgebra of $\mathfrak{so}(2N)$. -/
def soCartanSubalgebra (N : ℕ) (𝕜 : Type*) [CommRing 𝕜] :
    LieSubalgebra 𝕜 (LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜) :=
  LieSubalgebra.lieSpan 𝕜 (LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜) (Set.range (soCartanGen N 𝕜))

theorem soCartanSubalgebra_def (N : ℕ) (𝕜 : Type*) [CommRing 𝕜] :
    soCartanSubalgebra N 𝕜 = LieSubalgebra.lieSpan 𝕜 (LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜)
      (Set.range (soCartanGen N 𝕜)) := by rfl

theorem isLieAbelian_soCartanSubalgebra (N : ℕ) (𝕜 : Type*) [CommRing 𝕜] :
    IsLieAbelian (soCartanSubalgebra N 𝕜) := by
  rw [soCartanSubalgebra_def, LieSubalgebra.isLieAbelian_lieSpan_iff]
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩; exact soCartanGen_lie_eq_zero N 𝕜 k l

private theorem soCartanSubalgebra_toSubmodule (N : ℕ) (𝕜 : Type*) [CommRing 𝕜] :
    (soCartanSubalgebra N 𝕜 : Submodule 𝕜 (LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜)) =
      Submodule.span 𝕜 (Set.range (soCartanGen N 𝕜)) := by
  let S : LieSubalgebra 𝕜 (LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜) :=
    { Submodule.span 𝕜 (Set.range (soCartanGen N 𝕜)) with
      lie_mem' := fun {x y} hx hy ↦ by
        have hzero : ⁅x, y⁆ = 0 := by
          refine Submodule.span_induction (p := fun u _ ↦ ⁅u, y⁆ = 0) ?_ (zero_lie y)
            (fun _ _ _ _ hu hv ↦ by rw [add_lie, hu, hv, add_zero])
            (fun _ _ _ hu ↦ by rw [smul_lie, hu, smul_zero]) hx
          rintro _ ⟨k, rfl⟩
          refine Submodule.span_induction (p := fun w _ ↦ ⁅soCartanGen N 𝕜 k, w⁆ = 0) ?_
            (lie_zero _) (fun _ _ _ _ hu hv ↦ by rw [lie_add, hu, hv, add_zero])
            (fun _ _ _ hu ↦ by rw [lie_smul, hu, smul_zero]) hy
          rintro _ ⟨l, rfl⟩; exact soCartanGen_lie_eq_zero N 𝕜 k l
        rw [hzero]; exact Submodule.zero_mem _ }
  refine congrArg LieSubalgebra.toSubmodule (le_antisymm (a := soCartanSubalgebra N 𝕜) (b := S)
    (by rw [soCartanSubalgebra_def]; exact LieSubalgebra.lieSpan_le.mpr Submodule.subset_span)
    (Submodule.span_le.mpr (by rw [soCartanSubalgebra_def]; exact LieSubalgebra.subset_lieSpan)))

/-- The Cartan torus subalgebra of $\mathfrak{so}(2N)$ has dimension $N$. -/
theorem finrank_soCartanSubalgebra (N : ℕ) (𝕜 : Type*) [Field 𝕜] :
    Module.finrank 𝕜 (soCartanSubalgebra N 𝕜) = N := by
  rw [show Module.finrank 𝕜 (soCartanSubalgebra N 𝕜) = Module.finrank 𝕜 (Submodule.span 𝕜
      (Set.range (soCartanGen N 𝕜))) from by rw [← soCartanSubalgebra_toSubmodule]; rfl,
    finrank_span_eq_card (soCartanGen_linearIndependent N 𝕜), Fintype.card_fin]

theorem soOuterReflection_soCartanGen_of_lt {N : ℕ} (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    {k : Fin N} (hk : k.1 + 1 < N) :
    soOuterReflection N 𝕜 (soCartanGen N 𝕜 k) = soCartanGen N 𝕜 k := by
  rw [← mem_soOuterFixedSubalgebra_iff, mem_soOuterFixedSubalgebra_iff_last_zero]
  intro i j hij; simp only [soCartanGen_apply]
  have hne : ∀ p : Fin (2 * N), p.1 + 1 = 2 * N →
      p ≠ ⟨2 * k.1, by omega⟩ ∧ p ≠ ⟨2 * k.1 + 1, by omega⟩ := fun p hp ↦
    ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
     fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
  rcases hij with h | h <;> obtain ⟨h1, h2⟩ := hne _ h <;> simp [h1, h2]

theorem soOuterReflection_soCartanGen_last {N : ℕ} (hN : 1 ≤ N) (𝕜 : Type*) [CommRing 𝕜] :
    soOuterReflection N 𝕜 (soCartanGen N 𝕜 ⟨N - 1, by omega⟩) =
      -soCartanGen N 𝕜 ⟨N - 1, by omega⟩ := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  rw [soOuterReflection_apply, soReflectionMat_conj_apply, NegMemClass.coe_neg, Matrix.neg_apply,
    soCartanGen_apply]
  have h1 : (⟨2 * (N - 1), by omega⟩ : Fin (2 * N)).1 + 1 ≠ 2 * N := by dsimp; omega
  have h2 : (⟨2 * (N - 1) + 1, by omega⟩ : Fin (2 * N)).1 + 1 = 2 * N := by dsimp; omega
  by_cases hi1 : i = ⟨2 * (N - 1), by omega⟩
  · subst hi1; by_cases hj2 : j = ⟨2 * (N - 1) + 1, by omega⟩ <;> simp [h1, h2, hj2]
  · by_cases hi2 : i = ⟨2 * (N - 1) + 1, by omega⟩
    · subst hi2; by_cases hj1 : j = ⟨2 * (N - 1), by omega⟩ <;> simp [h1, h2, hj1]
    · simp [hi1, hi2]

/-- The intersection $\mathfrak{t}_N \cap \mathfrak{so}(2N)^{\mathbb{Z}_2}$ has dimension
$N - 1$. -/
theorem finrank_soCartanSubalgebra_inf_soOuterFixedSubalgebra {N : ℕ} (hN : 1 ≤ N) (𝕜 : Type*)
    [Field 𝕜] [CharZero 𝕜] :
    Module.finrank 𝕜 ↥(soCartanSubalgebra N 𝕜 ⊓ soOuterFixedSubalgebra N 𝕜) = N - 1 := by
  let g : Fin (N - 1) → LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜 :=
    fun j ↦ soCartanGen N 𝕜 ⟨j.1, by omega⟩
  have hg_li : LinearIndependent 𝕜 g := (soCartanGen_linearIndependent N 𝕜).comp
    (fun j : Fin (N - 1) ↦ ⟨j.1, by omega⟩) fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  have hsub : ((soCartanSubalgebra N 𝕜 ⊓ soOuterFixedSubalgebra N 𝕜 : LieSubalgebra 𝕜 _) :
      Submodule 𝕜 (LieAlgebra.Orthogonal.so (Fin (2 * N)) 𝕜)) =
      Submodule.span 𝕜 (Set.range g) := by
    apply le_antisymm
    · intro A hA
      have hAC : A ∈ Submodule.span 𝕜 (Set.range (soCartanGen N 𝕜)) := by
        rw [← soCartanSubalgebra_toSubmodule]; exact hA.1
      rw [Submodule.mem_span_range_iff_exists_fun] at hAC ⊢; obtain ⟨c, rfl⟩ := hAC
      have hlast0 : c ⟨N - 1, by omega⟩ = 0 := by
        have hEntry := (mem_soOuterFixedSubalgebra_iff_last_zero _).mp hA.2
          ⟨2 * (N - 1), by omega⟩ ⟨2 * (N - 1) + 1, by omega⟩ (Or.inr (by dsimp; omega))
        have hsum : (∑ k : Fin N, c k • soCartanGen N 𝕜 k).1 ⟨2 * (N - 1), by omega⟩
            ⟨2 * (N - 1) + 1, by omega⟩ = ∑ k : Fin N, c k * (soCartanGen N 𝕜 k).1
              ⟨2 * (N - 1), by omega⟩ ⟨2 * (N - 1) + 1, by omega⟩ := by
          simp [Matrix.sum_apply, smul_eq_mul]
        rw [hsum, Finset.sum_eq_single (⟨N - 1, by omega⟩ : Fin N) (fun k _ hk ↦ by
          have hne1 : (⟨2 * (N - 1), by omega⟩ : Fin (2 * N)) ≠ ⟨2 * k.1, by omega⟩ :=
            fun h ↦ hk (Fin.ext (by have h' := congrArg Fin.val h; dsimp at h' ⊢; omega)).symm
          have hne2 : (⟨2 * (N - 1), by omega⟩ : Fin (2 * N)) ≠ ⟨2 * k.1 + 1, by omega⟩ :=
            fun h ↦ by have h' := congrArg Fin.val h; dsimp at h'; omega
          simp [soCartanGen_apply, hne1, hne2]) (fun h ↦ absurd (Finset.mem_univ _) h)] at hEntry
        have hne : (⟨2 * (N - 1), by omega⟩ : Fin (2 * N)) ≠ ⟨2 * (N - 1) + 1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        simpa [soCartanGen_apply, hne] using hEntry
      exact ⟨fun j ↦ c ⟨j.1, by omega⟩, by rw [sum_fin_split_last hN, hlast0, zero_smul, add_zero]⟩
    · refine Submodule.span_le.mpr ?_; rintro _ ⟨j, rfl⟩; refine ⟨?_, ?_⟩
      · change g j ∈ soCartanSubalgebra N 𝕜; rw [soCartanSubalgebra_def]
        exact LieSubalgebra.subset_lieSpan ⟨⟨j.1, by omega⟩, rfl⟩
      · change g j ∈ soOuterFixedSubalgebra N 𝕜; rw [mem_soOuterFixedSubalgebra_iff]
        exact soOuterReflection_soCartanGen_of_lt 𝕜 (by dsimp; omega)
  rw [show Module.finrank 𝕜 ↥(soCartanSubalgebra N 𝕜 ⊓ soOuterFixedSubalgebra N 𝕜) =
      Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range g)) from by rw [← hsub]; rfl,
    finrank_span_eq_card hg_li, Fintype.card_fin]

/-- **Cartan torus symmetry breaking under the $\mathbb{Z}_2$ outer automorphism**:
$\dim(\mathfrak{t}_N \cap \mathfrak{so}(2N)^{\mathbb{Z}_2}) + 1 = \dim \mathfrak{t}_N$. -/
theorem soCartanSubalgebra_one_fewer_fixed {N : ℕ} (hN : 1 ≤ N) (𝕜 : Type*)
    [Field 𝕜] [CharZero 𝕜] :
    Module.finrank 𝕜 ↥(soCartanSubalgebra N 𝕜 ⊓ soOuterFixedSubalgebra N 𝕜) + 1 =
      Module.finrank 𝕜 (soCartanSubalgebra N 𝕜) := by
  rw [finrank_soCartanSubalgebra_inf_soOuterFixedSubalgebra hN 𝕜, finrank_soCartanSubalgebra N 𝕜]
  omega

end Papers.arxiv_2505_22589
