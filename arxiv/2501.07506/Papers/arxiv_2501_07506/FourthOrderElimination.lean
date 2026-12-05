module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Manzoni, "On the solution of the
   harmonic-divgrad PDEs system", arXiv:2501.07506 (v2), https://arxiv.org/abs/2501.07506, DOI:
   https://doi.org/10.1007/s10958-026-08676-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07506.HarmonicDivGradSystem
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import PaperLib.Geometry.Riemannian.BonnetMyers
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature Commutation and Fourth-Order PDE Elimination for the Harmonic–Divgrad System

This module formalizes Proposition 3.1 (`\label{Prop1}`, `main.tex:156–234`) and the
post-identification energy argument in Theorem 3.1 (`main.tex:294–393`) of Federico Manzoni,
*"On the solution of the harmonic-divgrad PDEs system"* (`arXiv:2501.07506v2`), under standard
Lean axioms:

1. **Constant-sectional-curvature Ricci identity**: `Ric(u, v) = (finrank ℝ E - 1) * K * ⟪u, v⟫`.
2. **Commutation of `divergence` and `roughLaplacian`**: `-div(∇*∇ X) = Δ(div X) + div(Ric♯(X))`,
   specializing under constant curvature `K` to
   `-div(∇*∇ X) = Δ(div X) + K * (finrank ℝ E - 1) * div X`.
3. **Fourth-order scalar operator `L` and Proposition 3.1**: shifted parameter
   `\bar{k}_2 = K (dim M - 1) - k₂` (`shiftedParam`), operator
   `fourthOrderOp I K k₁ k₂ u = Δ² u + (\bar{k}_2 - k₁ + 4) Δ u - k₁ \bar{k}_2 u`,
   decoupled equations `L (div X) = 0`, `L f = 0`, and `L (f - div X) = 0`
   (`fourthOrder_sub_divergence_eq`).
4. **Post-identification energy vanishing (`eq_zero_of_scalar_eq_divergence`)**: on closed
   boundaryless manifolds with `0 ≤ k₁`, `0 < k₂` (or `0 ≤ k₂` and `K > 0` in dimension `≥ 2`),
   `f = div X` yields `(-k₁ - 2 + Δ) f = 0`, hence `f = 0`, and integration by parts yields
   `∫ |∇ X|² + k₂ ∫ |X|² = 0`, hence `X = 0` (`main.tex:294–393`).

## Source correspondence

- `main.tex` (`arXiv:2501.07506v2`):
  - Proposition 3.1 (`main.tex:156–234`, `\label{Prop1}`, `\label{C2}`, `\label{soldf}`,
    `\label{eqf}`, `\label{solf}`): `shiftedParam`, `fourthOrderOp`, `divergence_vec_eq`,
    `ricciEndVec`, `ricciTensor_eq_of_hasConstantSectionalCurvature`,
    `divergence_roughLaplacian_eq`, `divergence_roughLaplacian_of_hasConstantSectionalCurvature`,
    `laplaceBeltrami_scalar_eq`, `coupled_divergence_eq`, `scalar_eq_of_k₁_ne_zero`,
    `divergence_eq_scalar`, `fourthOrder_divergence_eq`, `fourthOrder_scalar_eq`,
    `fourthOrder_sub_divergence_eq`.
  - Theorem 3.1 post-`f = div X` energy step (`main.tex:294–393`):
    `scalar_helmholtz_of_scalar_eq_divergence`, `eq_zero_of_scalar_eq_divergence`.
-/

public section
noncomputable section
namespace Papers.arxiv_2501_07506

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module Set
  TauCeti TauCeti.Manifold VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

/-- **Shifted parameter** `\bar{k}_2 := K * (dim - 1) - k₂` (`K(D - 3) - k_2` for `dim = D - 2`). -/
def shiftedParam (K : ℝ) (dim : ℕ) (k₂ : ℝ) : ℝ := K * ((dim : ℝ) - 1) - k₂
theorem shiftedParam_def :
    shiftedParam = fun (K : ℝ) (dim : ℕ) (k₂ : ℝ) ↦ K * ((dim : ℝ) - 1) - k₂ := by rfl
@[grind =] theorem shiftedParam_eq (K : ℝ) (dim : ℕ) (k₂ : ℝ) :
    shiftedParam K dim k₂ = K * ((dim : ℝ) - 1) - k₂ := by rfl
/-- Specialization `\bar{k}_2 = K * (dim - 1)` when `k₂ = 0`. -/
@[simp] theorem shiftedParam_zero_right (K : ℝ) (dim : ℕ) :
    shiftedParam K dim 0 = K * ((dim : ℝ) - 1) := by simp [shiftedParam_eq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### 1. Ricci Tensor on Constant-Sectional-Curvature Manifolds -/

/-- Diagonal Ricci identity `Ric_x(v, v) = (finrank ℝ E - 1) * K * ‖v‖ ^ 2` under constant `K`. -/
theorem ricciTensor_self_of_hasConstantSectionalCurvature {K : ℝ}
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K) (x : M) (v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x v v = ((Module.finrank ℝ E : ℝ) - 1) * K * ‖v‖ ^ 2 :=
  le_antisymm
    ((leviCivitaConnection I M).ricciTensor_le_of_sectionalCurvature_le_fixed
      (isMetricCompatible_leviCivitaConnection I) fun u huv ↦
      ((hK.hasSectionalCurvatureAt x).sectionalCurvature_eq u v huv).le)
    ((leviCivitaConnection I M).le_ricciTensor_of_le_sectionalCurvature_fixed
      (isMetricCompatible_leviCivitaConnection I) fun u huv ↦
      ((hK.hasSectionalCurvatureAt x).sectionalCurvature_eq u v huv).ge)

/-- Einstein form `Ric_x(u, v) = (finrank ℝ E - 1) * K * ⟪u, v⟫_ℝ` under constant `K`. -/
theorem ricciTensor_eq_of_hasConstantSectionalCurvature {K : ℝ}
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      ((Module.finrank ℝ E : ℝ) - 1) * K * ⟪u, v⟫_ℝ := by
  have hsymm := IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x v u
  have hsum := ricciTensor_self_of_hasConstantSectionalCurvature hK x (u + v)
  have hu := ricciTensor_self_of_hasConstantSectionalCurvature hK x u
  have hv := ricciTensor_self_of_hasConstantSectionalCurvature hK x v
  simp only [map_add, LinearMap.add_apply, hsymm, norm_add_sq_real] at hsum; linarith

/-! ### 2. Ricci Endomorphism Vector Field and Commutation of `divergence` and `roughLaplacian` -/

variable (I) in
/-- **Ricci endomorphism vector field** `Ric♯(X)` with `⟪ricciEndVec I X x, v⟫ = Ric(X x, v)`. -/
def ricciEndVec (X : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
    (((leviCivitaConnection I M).ricciTensor x (X x)).toContinuousLinearMap)
variable (I) in
theorem ricciEndVec_def (X : Π x : M, TangentSpace I x) (x : M) :
    ricciEndVec I X x = (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (((leviCivitaConnection I M).ricciTensor x (X x)).toContinuousLinearMap) := by rfl

@[simp, grind =] theorem inner_ricciEndVec (X : Π x : M, TangentSpace I x) (x : M)
    (v : TangentSpace I x) :
    ⟪ricciEndVec I X x, v⟫_ℝ = (leviCivitaConnection I M).ricciTensor x (X x) v := by
  rw [ricciEndVec_def, InnerProductSpace.toDual_symm_apply]; rfl

@[simp] theorem inner_ricciEndVec_right (X : Π x : M, TangentSpace I x) (x : M)
    (v : TangentSpace I x) :
    ⟪v, ricciEndVec I X x⟫_ℝ = (leviCivitaConnection I M).ricciTensor x (X x) v := by
  rw [real_inner_comm, inner_ricciEndVec]

@[simp] theorem ricciEndVec_zero (x : M) :
    ricciEndVec I (0 : Π y : M, TangentSpace I y) x = 0 := ext_inner_right ℝ fun _ ↦ by simp

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiff_inner_tangent {S T : Π x : M, TangentSpace I x}
    (hS : CMDiff ∞ (T% S)) (hT : CMDiff ∞ (T% T)) : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ⟪S x, T x⟫_ℝ) :=
  ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id) hS hT

omit [T2Space M] in
private theorem contMDiff_div {Z : Π x : M, TangentSpace I x} (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I 𝓘(ℝ) ∞ (divergence I Z) :=
  contMDiff_divergence (I := I) (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hZ

omit [T2Space M] in
private theorem contMDiff_lap {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I u) :=
  contMDiff_laplaceBeltrami (I := I) (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hu

private theorem exists_smooth_localOrthonormalFrame (x₀ : M) :
    ∃ (V : Set M) (F : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y),
      V ∈ 𝓝 x₀ ∧ (∀ i, CMDiff ∞ (T% (F i))) ∧
      ∀ y ∈ V, ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y),
        ∀ i, b i = F i y := by
  obtain ⟨U, hU, hx₀, e, he_frame, he_ortho⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x₀
  obtain ⟨ρ, -, hρ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp (hU.mem_nhds hx₀)
  let F : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y := fun i ↦ (ρ : M → ℝ) • e i
  have hF (i : Fin (Module.finrank ℝ E)) : CMDiff ∞ (T% (F i)) :=
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hU hρ (he_frame.contMDiffOn i)
  refine ⟨U ∩ {y | (ρ : M → ℝ) y = 1}, F, Filter.inter_mem (hU.mem_nhds hx₀) ρ.eventuallyEq_one,
    hF, fun y ⟨hyU, hρy⟩ ↦ ?_⟩
  change (ρ : M → ℝ) y = 1 at hρy
  refine ⟨OrthonormalBasis.mk (he_ortho y hyU)
    ((he_ortho y hyU).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp only [Fintype.card_fin, TauCeti.finrank_tangentSpace])).ge,
    fun i ↦ by simp [OrthonormalBasis.coe_mk, F, hρy]⟩

private theorem contMDiff_toDual_symm (α : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (hα : ∀ F : Π x : M, TangentSpace I x, CMDiff ∞ (T% F) →
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ α y (F y))) :
    CMDiff ∞ (T% (fun x ↦ (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm (α x))) := by
  intro x₀
  obtain ⟨V, F, hV, hF, hb⟩ := exists_smooth_localOrthonormalFrame (I := I) x₀
  have hsum : CMDiffAt ∞ (T% (fun y ↦ ∑ i, α y (F i y) • F i y)) x₀ :=
    (ContMDiff.sum_section fun i _ ↦ (hα (F i) (hF i)).smul_section (hF i)) x₀
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hV] with y hy
  obtain ⟨b, hbF⟩ := hb y hy
  have hsum_eq : (InnerProductSpace.toDual ℝ (TangentSpace I y)).symm (α y) =
      ∑ i, α y (b i) • b i := by
    apply ext_inner_right ℝ; intro v
    rw [InnerProductSpace.toDual_symm_apply, sum_inner]
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, real_inner_smul_left]; ring
  simp only [hsum_eq, hbF]

/-- Smoothness of `ricciEndVec I X` for a smooth vector field `X`. -/
theorem contMDiff_ricciEndVec {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% (ricciEndVec I X)) :=
  contMDiff_toDual_symm _ fun _ hF y ↦
    (leviCivitaConnection I M).contMDiffAt_ricciTensor_apply (hX y) (hF y)

/-- Under constant sectional curvature `K`, `ricciEndVec I X` is `((finrank ℝ E - 1) * K) • X`. -/
theorem ricciEndVec_eq_smul_of_hasConstantSectionalCurvature {K : ℝ}
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K)
    (X : Π x : M, TangentSpace I x) (x : M) :
    ricciEndVec I X x = (((Module.finrank ℝ E : ℝ) - 1) * K) • X x :=
  ext_inner_right ℝ fun v ↦ by
    rw [inner_ricciEndVec, ricciTensor_eq_of_hasConstantSectionalCurvature hK,
      real_inner_smul_left]

private def covInnerVec (A B : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
    ((innerSL ℝ (B x)).comp ((leviCivitaConnection I M) A x))

omit [T2Space M] in
@[simp] private theorem inner_covInnerVec (A B : Π x : M, TangentSpace I x) (x : M)
    (v : TangentSpace I x) :
    ⟪covInnerVec A B x, v⟫_ℝ = ⟪(leviCivitaConnection I M) A x v, B x⟫_ℝ := by
  simp only [covInnerVec, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]; exact real_inner_comm _ (B x)

private theorem contMDiff_covInnerVec {A B : Π x : M, TangentSpace I x}
    (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) : CMDiff ∞ (T% (covInnerVec A B)) :=
  contMDiff_toDual_symm _ fun _ hF ↦
    contMDiff_inner_tangent hB ((leviCivitaConnection I M).contMDiff_apply (n := ∞) hF hA)

omit [T2Space M] in
private theorem leviCivita_eq_zero_of_notMem_tsupport {A : Π x : M, TangentSpace I x}
    (hA : CMDiff ∞ (T% A)) {z : M} (hz : z ∉ tsupport (α := E) A) :
    (leviCivitaConnection I M) A z = 0 := by
  have hz0 : A =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  have h0 : CMDiff ∞ (T% (0 : Π w : M, TangentSpace I w)) :=
    contMDiff_zeroSection ℝ (TangentSpace I)
  rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hA z).mdifferentiableAt (by simp)) ((h0 z).mdifferentiableAt (by simp)) univ_mem hz0,
    (leviCivitaConnection I M).zero]; rfl

omit [T2Space M] in
private theorem hasCompactSupport_covInnerVec_right {A B : Π x : M, TangentSpace I x}
    (hBc : HasCompactSupport (β := E) B) : HasCompactSupport (β := E) (covInnerVec A B) :=
  hBc.mono' fun y hy ↦ subset_tsupport _ fun hBy ↦ hy <| by
    have hBy' : B y = (0 : TangentSpace I y) := hBy
    change covInnerVec A B y = (0 : TangentSpace I y)
    exact ext_inner_right ℝ fun v ↦ by
      rw [inner_covInnerVec, hBy', inner_zero_right, inner_zero_left]

omit [T2Space M] in
private theorem hasCompactSupport_covInnerVec_left {A B : Π x : M, TangentSpace I x}
    (hA : CMDiff ∞ (T% A)) (hAc : HasCompactSupport (β := E) A) :
    HasCompactSupport (β := E) (covInnerVec A B) :=
  hAc.of_isClosed_subset (isClosed_tsupport _) fun y hy ↦ by
    by_contra hnot; refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with z hz
    change covInnerVec A B z = (0 : TangentSpace I z)
    exact ext_inner_right ℝ fun v ↦ by
      rw [inner_covInnerVec, leviCivita_eq_zero_of_notMem_tsupport hA hz, zero_apply,
        inner_zero_left, inner_zero_left]

private theorem exists_orthonormalBasis_divergence_covInnerVec_eq (x₀ : M) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x₀),
      ∀ {A B : Π x : M, TangentSpace I x}, CMDiff ∞ (T% A) → CMDiff ∞ (T% B) →
        divergence I (covInnerVec A B) x₀ =
          -⟪(leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) A x₀, B x₀⟫_ℝ +
            ∑ i, ⟪(leviCivitaConnection I M) A x₀ (b i),
              (leviCivitaConnection I M) B x₀ (b i)⟫_ℝ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  obtain ⟨V, F, hV, hF, hb⟩ := exists_smooth_localOrthonormalFrame (I := I) x₀
  obtain ⟨bf, hbf⟩ := hb x₀ (mem_of_mem_nhds hV)
  refine ⟨bf, fun {A B} hA hB ↦ ?_⟩; have hW := contMDiff_covInnerVec hA hB
  have hterm (j : Fin (Module.finrank ℝ E)) : ⟪cov (covInnerVec A B) x₀ (bf j), bf j⟫_ℝ =
      ⟪cov.secondCovariantDerivative cov A x₀ (bf j) (bf j), B x₀⟫_ℝ +
        ⟪cov A x₀ (bf j), cov B x₀ (bf j)⟫_ℝ := by
    rw [hbf j]
    have hm1 := hcov.mvfderiv_inner_eq (F j)
      ((hW x₀).mdifferentiableAt (by simp)) ((hF j x₀).mdifferentiableAt (by simp))
    have hAFj : CMDiff ∞ (T% (fun z ↦ cov A z (F j z))) := cov.contMDiff_apply (n := ∞) (hF j) hA
    have hm2 := hcov.mvfderiv_inner_eq (F j)
      ((hAFj x₀).mdifferentiableAt (by simp)) ((hB x₀).mdifferentiableAt (by simp))
    rw [show (fun y ↦ ⟪covInnerVec A B y, F j y⟫_ℝ) = fun y ↦ ⟪cov A y (F j y), B y⟫_ℝ from
      funext fun y ↦ inner_covInnerVec A B y (F j y)] at hm1
    have hsec : ⟪cov.secondCovariantDerivative cov A x₀ (F j x₀) (F j x₀), B x₀⟫_ℝ =
        ⟪cov (fun z ↦ cov A z (F j z)) x₀ (F j x₀), B x₀⟫_ℝ -
          ⟪cov A x₀ (cov (F j) x₀ (F j x₀)), B x₀⟫_ℝ := by
      rw [cov.secondCovariantDerivative_apply cov hA x₀ (hF j) (F j x₀), inner_sub_left]
    have hFF := inner_covInnerVec A B x₀ (cov (F j) x₀ (F j x₀))
    dsimp only at hm1 hm2; linarith
  rw [divergence_eq_sum_inner I (covInnerVec A B) x₀ bf,
    Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib,
    cov.roughLaplacian_eq_sum cov A x₀ bf, inner_neg_left, neg_neg, sum_inner]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem vanishing_of_integral_bump_mul_eq_zero [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {G : M → ℝ} (hG : Continuous G)
    (hint : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      ∫ y, φ y * G y ∂TauCeti.riemannianVolume I M = 0) (x₀ : M) : G x₀ = 0 := by
  have hnonpos : ∀ {H_fn : M → ℝ}, Continuous H_fn →
      (∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        ∫ y, φ y * H_fn y ∂TauCeti.riemannianVolume I M = 0) → H_fn x₀ ≤ 0 := by
    intro H_fn hHc hHi; by_contra hpos; push Not at hpos
    obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp
      ((isOpen_lt continuous_const hHc).mem_nhds hpos)
    have hnonneg : ∀ y : M, 0 ≤ (ρ : M → ℝ) y * H_fn y := fun y ↦ by
      by_cases hy : (ρ : M → ℝ) y = 0
      · simp [hy]
      · exact mul_nonneg ρ.nonneg (le_of_lt (hρ (subset_tsupport _ hy)))
    have hcont : Continuous (fun y : M ↦ (ρ : M → ℝ) y * H_fn y) := ρ.continuous.mul hHc
    have hae := (integral_eq_zero_iff_of_nonneg hnonneg
      (hcont.integrable_of_hasCompactSupport ρ.hasCompactSupport.mul_right)).mp
      (hHi ρ ρ.contMDiff ρ.hasCompactSupport)
    have hval := congrFun ((hcont.ae_eq_iff_eq _ continuous_zero).mp hae) x₀
    have hρ1 : (ρ : M → ℝ) x₀ = 1 :=
      ρ.one_of_dist_le (mem_chart_source H x₀) (by simp [ρ.rIn_pos.le])
    simp only [Pi.zero_apply, hρ1, one_mul] at hval; linarith
  refine le_antisymm (hnonpos hG hint) ?_
  have hneg := hnonpos hG.neg fun φ hφ hφc ↦ by
    simpa [mul_neg, integral_neg] using congrArg Neg.neg (hint φ hφ hφc)
  simp only [Pi.neg_apply] at hneg; linarith

omit [T2Space M] in
private theorem integrable_inner_of_hasCompactSupport_left [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {U V : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    (hUc : HasCompactSupport (β := E) U) :
    Integrable (fun y ↦ ⟪U y, V y⟫_ℝ) (riemannianVolume I M) :=
  (contMDiff_inner_tangent hU hV).continuous.integrable_of_hasCompactSupport <|
    hUc.mono' fun y hy ↦ subset_tsupport _ fun h0 ↦ hy <| by
      have h0' : U y = (0 : TangentSpace I y) := h0; dsimp only; rw [h0', inner_zero_left]

private theorem integral_inner_roughLaplacian_eq [I.Boundaryless] [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hYc : HasCompactSupport (β := E) Y)
    (hint_rhs : Integrable
      (fun y ↦ ⟪(leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) Y y, X y⟫_ℝ)
      (riemannianVolume I M)) :
    ∫ y, ⟪Y y, (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X y⟫_ℝ
        ∂TauCeti.riemannianVolume I M =
      ∫ y, ⟪(leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) Y y, X y⟫_ℝ
        ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let cov := leviCivitaConnection I M; let W₁ := covInnerVec X Y; let W₂ := covInnerVec Y X
  have hW₁ : CMDiff ∞ (T% W₁) := contMDiff_covInnerVec hX hY
  have hW₂ : CMDiff ∞ (T% W₂) := contMDiff_covInnerVec hY hX
  have hW₁c : HasCompactSupport (β := E) W₁ := hasCompactSupport_covInnerVec_right hYc
  have hW₂c : HasCompactSupport (β := E) W₂ := hasCompactSupport_covInnerVec_left hY hYc
  have hpt (y : M) : divergence I W₁ y - divergence I W₂ y =
      ⟪cov.roughLaplacian cov Y y, X y⟫_ℝ - ⟪Y y, cov.roughLaplacian cov X y⟫_ℝ := by
    obtain ⟨b, hb⟩ := exists_orthonormalBasis_divergence_covInnerVec_eq (I := I) y
    have hsym : ∑ i, ⟪cov Y y (b i), cov X y (b i)⟫_ℝ = ∑ i, ⟪cov X y (b i), cov Y y (b i)⟫_ℝ :=
      Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
    rw [hb hX hY, hb hY hX, hsym, real_inner_comm (Y y)]; ring
  have hint_lhs := integrable_inner_of_hasCompactSupport_left hY (contMDiff_roughLaplacian hX) hYc
  have hsub : ∫ y, (divergence I W₁ y - divergence I W₂ y) ∂riemannianVolume I M = 0 := by
    rw [integral_sub (integrable_divergence (hW₁.of_le (by simp)) hW₁c)
      (integrable_divergence (hW₂.of_le (by simp)) hW₂c),
      integral_divergence_eq_zero (hW₁.of_le (by simp)) hW₁c,
      integral_divergence_eq_zero (hW₂.of_le (by simp)) hW₂c, sub_self]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub hint_rhs hint_lhs] at hsub
  linarith

private theorem divergence_roughLaplacian_eq_of_sigmaCompact [I.Boundaryless]
    [SigmaCompactSpace M] {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    -divergence I ((leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X) x =
      laplaceBeltrami I (divergence I X) x + divergence I (ricciEndVec I X) x := by
  let _ : MeasurableSpace M := borel M; have : BorelSpace M := ⟨rfl⟩
  have : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let cov := leviCivitaConnection I M
  have hRLX := contMDiff_roughLaplacian hX; have hdivX := contMDiff_div hX
  have hLapDivX := contMDiff_lap hdivX; have hRicX := contMDiff_ricciEndVec hX
  have hdivRLX := contMDiff_div hRLX; have hdivRicX := contMDiff_div hRicX
  let G : M → ℝ := fun y ↦ divergence I (cov.roughLaplacian cov X) y +
    laplaceBeltrami I (divergence I X) y + divergence I (ricciEndVec I X) y
  have hGcont : Continuous G :=
    (hdivRLX.continuous.add hLapDivX.continuous).add hdivRicX.continuous
  have hGx : G x = 0 := by
    refine vanishing_of_integral_bump_mul_eq_zero (E := E) (I := I) hGcont (fun φ hφ hφc ↦ ?_) x
    have hgradφ := contMDiff_mgradient (n := ∞) hφ
    have hboch (y : M) : ⟪cov.roughLaplacian cov (mgradient I φ) y, X y⟫_ℝ =
        -(mvfderiv I (laplaceBeltrami I φ) y (X y) + mvfderiv I φ y (ricciEndVec I X y)) := by
      let b := stdOrthonormalBasis ℝ (TangentSpace I y)
      rw [cov.roughLaplacian_eq_sum cov (mgradient I φ) y b, inner_neg_left, sum_inner,
        sum_inner_secondCovariantDerivative_mgradient_self hφ y b (X y),
        ← inner_ricciEndVec_right X y (mgradient I φ y), inner_mgradient]
    have hLapφ := contMDiff_lap hφ; have hLapφc : HasCompactSupport _ := hφc.laplaceBeltrami I
    have hint1 : Integrable (fun y ↦ mvfderiv I (laplaceBeltrami I φ) y (X y))
        (riemannianVolume I M) := by
      simpa only [inner_mgradient] using integrable_inner_of_hasCompactSupport_left
        (contMDiff_mgradient (n := ∞) hLapφ) hX (hLapφc.mgradient I)
    have hint2 : Integrable (fun y ↦ mvfderiv I φ y (ricciEndVec I X y))
        (riemannianVolume I M) := by
      simpa only [inner_mgradient] using integrable_inner_of_hasCompactSupport_left
        hgradφ hRicX (hφc.mgradient I)
    have hsa := integral_inner_roughLaplacian_eq hX hgradφ (hφc.mgradient I)
      ((hint1.add hint2).neg.congr (Filter.Eventually.of_forall fun y ↦ (hboch y).symm))
    have hlhs : ∫ y, ⟪mgradient I φ y, cov.roughLaplacian cov X y⟫_ℝ ∂riemannianVolume I M =
        -∫ y, φ y * divergence I (cov.roughLaplacian cov X) y ∂riemannianVolume I M := by
      simp_rw [inner_mgradient]
      linarith [integral_mul_divergence (hφ.of_le (by simp)) hφc (hRLX.of_le (by simp))]
    have hi1 : ∫ y, mvfderiv I (laplaceBeltrami I φ) y (X y) ∂riemannianVolume I M =
        -∫ y, φ y * laplaceBeltrami I (divergence I X) y ∂riemannianVolume I M := by
      linarith [integral_mul_divergence (hLapφ.of_le (by simp)) hLapφc (hX.of_le (by simp)),
        integral_mul_laplaceBeltrami_right_eq_left (hφ.of_le (by simp)) hφc
          (hdivX.of_le (by simp))]
    have hi2 : ∫ y, mvfderiv I φ y (ricciEndVec I X y) ∂riemannianVolume I M =
        -∫ y, φ y * divergence I (ricciEndVec I X) y ∂riemannianVolume I M := by
      linarith [integral_mul_divergence (hφ.of_le (by simp)) hφc (hRicX.of_le (by simp))]
    have hrhs : ∫ y, ⟪cov.roughLaplacian cov (mgradient I φ) y, X y⟫_ℝ ∂riemannianVolume I M =
        ∫ y, φ y * laplaceBeltrami I (divergence I X) y ∂riemannianVolume I M +
          ∫ y, φ y * divergence I (ricciEndVec I X) y ∂riemannianVolume I M := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hboch), integral_neg,
        integral_add hint1 hint2, hi1, hi2]; ring
    have hintG (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
        Integrable (fun y ↦ φ y * u y) (riemannianVolume I M) :=
      (hφ.continuous.mul hu.continuous).integrable_of_hasCompactSupport hφc.mul_right
    have hintG12 : Integrable (fun y ↦ φ y * divergence I (cov.roughLaplacian cov X) y +
        φ y * laplaceBeltrami I (divergence I X) y) (riemannianVolume I M) :=
      (hintG _ hdivRLX).add (hintG _ hLapDivX)
    rw [show (fun y ↦ φ y * G y) = fun y ↦ (φ y * divergence I (cov.roughLaplacian cov X) y +
        φ y * laplaceBeltrami I (divergence I X) y) + φ y * divergence I (ricciEndVec I X) y from
        funext fun y ↦ by dsimp [G]; ring,
      integral_add hintG12 (hintG _ hdivRicX), integral_add (hintG _ hdivRLX) (hintG _ hLapDivX)]
    linarith [hsa, hlhs, hrhs]
  dsimp [G] at hGx; linarith

variable (I) in
/-- **Commutation of divergence and rough Laplacian**: `-div(∇*∇ X) = Δ(div X) + div(Ric♯(X))`. -/
theorem divergence_roughLaplacian_eq [I.Boundaryless]
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    -divergence I ((leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X) x =
      laplaceBeltrami I (divergence I X) x + divergence I (ricciEndVec I X) x := by
  let hΩ : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  let Ω := {z : E // z ∈ (extChartAt I x).target}; let z₀ : Ω := ⟨_, mem_extChartAt_target x⟩
  have : Nonempty Ω := ⟨z₀⟩; have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let _ : ChartedSpace E Ω := hΩ.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let _ : IsManifold 𝓘(ℝ, E) ∞ Ω := hΩ.isOpenEmbedding_subtypeVal.isManifold_singleton
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) Ω := hΩ.isOpenEmbedding_subtypeVal.isManifold_singleton
  have hval : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) (∞ + 1) (Subtype.val : Ω → E) :=
    contMDiff_isOpenEmbedding hΩ.isOpenEmbedding_subtypeVal
  let j : Ω → M := fun z ↦ (extChartAt I x).symm z.1
  have hj_smooth : ContMDiff 𝓘(ℝ, E) I (∞ + 1) j := fun z ↦ by
    let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    exact ((contMDiffOn_extChartAt_symm x).contMDiffAt (hΩ.mem_nhds z.2)).comp z (hval z)
  have hj_inv (z : Ω) : (mfderiv 𝓘(ℝ, E) I j z).IsInvertible := by
    have hjz : j z ∈ (chartAt H x).source := by
      rw [← extChartAt_source (I := I)]; exact (extChartAt I x).map_target z.2
    have hmf_comp : (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (j z)).comp (mfderiv 𝓘(ℝ, E) I j z) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Ω → E) z := by
      rw [← mfderiv_comp z (mdifferentiableAt_extChartAt hjz)
        ((hj_smooth z).mdifferentiableAt (by simp)),
        show (extChartAt I x) ∘ j = (Subtype.val : Ω → E) from
          funext fun w ↦ (extChartAt I x).right_inv w.2]
    have hval_inj : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Ω → E) z) :=
      (mdifferentiable_chart (I := 𝓘(ℝ, E)) z).mfderiv_injective (mem_chart_source E z)
    let L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I j z
    have hinj : Function.Injective L := fun u v huv ↦ hval_inj <| by
      have hcu := DFunLike.congr_fun hmf_comp u; have hcv := DFunLike.congr_fun hmf_comp v
      change (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (j z)) (L u) = _ at hcu
      change (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (j z)) (L v) = _ at hcv
      exact (huv ▸ hcu).symm.trans hcv
    let eL : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr
        ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj))
    exact ContinuousLinearMap.IsInvertible.of_inverse (f := L) (g := (eL.symm : E →L[ℝ] E))
      (ContinuousLinearMap.ext eL.apply_symm_apply) (ContinuousLinearMap.ext eL.symm_apply_apply)
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun y : M ↦ TangentSpace I y)
  let gΩ := gM.pullback j hj_smooth (fun z ↦ (hj_inv z).injective)
  let _ : RiemannianBundle (fun z : Ω ↦ TangentSpace 𝓘(ℝ, E) z) := ⟨gΩ.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun z : Ω ↦ TangentSpace 𝓘(ℝ, E) z) :=
    ⟨gΩ.inner, gΩ.contMDiff, fun _ _ _ ↦ rfl⟩
  have hj_iso : IsLocalRiemannianIsometry 𝓘(ℝ, E) I j :=
    { contMDiff := hj_smooth.of_le le_self_add, isInvertible_mfderiv := hj_inv
      inner_mfderiv := fun z v w ↦
        ((gM.pullback_inner j hj_smooth (fun z ↦ (hj_inv z).injective) z v w).trans
          (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
            (IB := I) (n := ∞) (F := E) (V := fun y : M ↦ TangentSpace I y) (j z) _ _)).symm }
  have hjz₀ : j z₀ = x := (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hsig := divergence_roughLaplacian_eq_of_sigmaCompact
    (I := 𝓘(ℝ, E)) (M := Ω) (hj_iso.contMDiff_mpullback hX) z₀
  have hRL_eq : (leviCivitaConnection 𝓘(ℝ, E) Ω).roughLaplacian
      (leviCivitaConnection 𝓘(ℝ, E) Ω) (mpullback 𝓘(ℝ, E) I j X) =
      mpullback 𝓘(ℝ, E) I j
        ((leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X) :=
    funext (roughLaplacian_mpullback hj_iso hX)
  have hdiv_eq : divergence 𝓘(ℝ, E) (mpullback 𝓘(ℝ, E) I j X) = divergence I X ∘ j :=
    funext fun z ↦ hj_iso.divergence_mpullback ((hX (j z)).mdifferentiableAt (by simp))
  have hric_eq : ricciEndVec 𝓘(ℝ, E) (mpullback 𝓘(ℝ, E) I j X) =
      mpullback 𝓘(ℝ, E) I j (ricciEndVec I X) :=
    funext fun z ↦ ext_inner_right ℝ fun v ↦ by
      rw [inner_ricciEndVec, ← hj_iso.ricciTensor_mfderiv z, hj_iso.mfderiv_apply_mpullback,
        ← inner_ricciEndVec X (j z), ← hj_iso.mfderiv_apply_mpullback (ricciEndVec I X) z,
        hj_iso.inner_mfderiv]
  have hRLX := contMDiff_roughLaplacian hX; have hdivX := contMDiff_div hX
  have hRicX := contMDiff_ricciEndVec hX
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℝ, E) 2 Ω := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun z : Ω ↦ TangentSpace 𝓘(ℝ, E) z) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [hRL_eq, hdiv_eq, hric_eq,
    hj_iso.divergence_mpullback ((hRLX (j z₀)).mdifferentiableAt (by simp)),
    hj_iso.laplaceBeltrami_comp ((hdivX (j z₀)).of_le (by simp)),
    hj_iso.divergence_mpullback ((hRicX (j z₀)).mdifferentiableAt (by simp)), hjz₀] at hsig
  exact hsig

variable (I) in
/-- **Constant-curvature commutation**: `-div(∇*∇ X) = Δ(div X) + K * (finrank ℝ E - 1) * div X`. -/
theorem divergence_roughLaplacian_of_hasConstantSectionalCurvature [I.Boundaryless] {K : ℝ}
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    -divergence I ((leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X) x =
      laplaceBeltrami I (divergence I X) x +
        K * ((Module.finrank ℝ E : ℝ) - 1) * divergence I X x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hric : ricciEndVec I X = (K * ((Module.finrank ℝ E : ℝ) - 1)) • X := funext fun y ↦ by
    rw [ricciEndVec_eq_smul_of_hasConstantSectionalCurvature hK X y, mul_comm]; rfl
  rw [divergence_roughLaplacian_eq I hX x, hric,
    divergence_smul I _ X x ((hX x).mdifferentiableAt (by simp))]

/-! ### 3. Fourth-Order Eliminated Scalar PDEs -/

/-- Divergence of the vector harmonic–divgrad equation: `2 Δf - k₂ div X - div(∇*∇ X) = 0`. -/
theorem IsRiemannianHarmonicDivGradSolution.divergence_vec_eq
    {k₁ k₂ : ℝ} {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X) (x : M) :
    2 * laplaceBeltrami I f x - k₂ * divergence I X x -
      divergence I ((leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X) x =
      0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hRLX := contMDiff_roughLaplacian hsol.contMDiff_vec
  have hgradf := contMDiff_mgradient (n := ∞) hsol.contMDiff_scalar
  have hs1 : CMDiff ∞ (T% ((-k₂) • X)) := contMDiff_const.smul_section hsol.contMDiff_vec
  have hs2 : CMDiff ∞ (T% ((-1 : ℝ) • (leviCivitaConnection I M).roughLaplacian
      (leviCivitaConnection I M) X)) := contMDiff_const.smul_section hRLX
  have hs3 : CMDiff ∞ (T% ((2 : ℝ) • mgradient I f)) := contMDiff_const.smul_section hgradf
  have hzero : ((-k₂) • X + (-1 : ℝ) • (leviCivitaConnection I M).roughLaplacian
      (leviCivitaConnection I M) X) + (2 : ℝ) • mgradient I f = 0 :=
    funext fun y ↦ by simpa [sub_eq_add_neg] using hsol.vec_eq y
  have hdiv0 := congrArg (fun Z ↦ divergence I Z x) hzero
  rw [divergence_zero, divergence_add I _ _ x ((hs1.add_section hs2 x).mdifferentiableAt (by simp))
      ((hs3 x).mdifferentiableAt (by simp)),
    divergence_add I _ _ x ((hs1 x).mdifferentiableAt (by simp))
      ((hs2 x).mdifferentiableAt (by simp)),
    divergence_smul I (-k₂) X x ((hsol.contMDiff_vec x).mdifferentiableAt (by simp)),
    divergence_smul I (-1 : ℝ) _ x ((hRLX x).mdifferentiableAt (by simp)),
    divergence_smul I (2 : ℝ) _ x ((hgradf x).mdifferentiableAt (by simp)),
    ← laplaceBeltrami_def] at hdiv0
  linarith

/-- Eliminated expression `Δf = -(1/2) * (Δ(div X) + shiftedParam K (finrank ℝ E) k₂ * div X)`. -/
theorem IsRiemannianHarmonicDivGradSolution.laplaceBeltrami_scalar_eq [I.Boundaryless]
    {K k₁ k₂ : ℝ} {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K) (x : M) :
    laplaceBeltrami I f x = -(1 / 2 : ℝ) * (laplaceBeltrami I (divergence I X) x +
      shiftedParam K (Module.finrank ℝ E) k₂ * divergence I X x) := by
  rw [shiftedParam_eq]
  linarith [hsol.divergence_vec_eq x,
    divergence_roughLaplacian_of_hasConstantSectionalCurvature I hK hsol.contMDiff_vec x]

/-- Coupled identity `-(1/2) * (Δ(div X) + \bar{k}_2 * div X) = 2 * div X + k₁ * f`. -/
theorem IsRiemannianHarmonicDivGradSolution.coupled_divergence_eq [I.Boundaryless]
    {K k₁ k₂ : ℝ} {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K) (x : M) :
    -(1 / 2 : ℝ) * (laplaceBeltrami I (divergence I X) x +
        shiftedParam K (Module.finrank ℝ E) k₂ * divergence I X x) =
      2 * divergence I X x + k₁ * f x := by
  linarith [hsol.laplaceBeltrami_scalar_eq hK x, hsol.scalar_eq x]

/-- Explicit recovery `f = -(Δ(div X) + (\bar{k}_2 + 4) * div X) / (2 * k₁)` when `k₁ ≠ 0`. -/
theorem IsRiemannianHarmonicDivGradSolution.scalar_eq_of_k₁_ne_zero [I.Boundaryless]
    {K k₁ k₂ : ℝ} {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K) (hk₁ : k₁ ≠ 0) (x : M) :
    f x = -(laplaceBeltrami I (divergence I X) x +
      (shiftedParam K (Module.finrank ℝ E) k₂ + 4) * divergence I X x) / (2 * k₁) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hk₁)]; linarith [hsol.coupled_divergence_eq hK x]

/-- Expression of `div X` in terms of `f`: `div X = (1/2) * (-k₁ * f + Δf)`. -/
theorem IsRiemannianHarmonicDivGradSolution.divergence_eq_scalar
    {k₁ k₂ : ℝ} {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X) (x : M) :
    divergence I X x = (1 / 2 : ℝ) * (-k₁ * f x + laplaceBeltrami I f x) := by
  linarith [hsol.scalar_eq x]

/-- Decoupled fourth-order PDE `[Δ² + (\bar{k}_2 - k₁ + 4) Δ - k₁ \bar{k}_2] (div X) = 0`. -/
theorem IsRiemannianHarmonicDivGradSolution.fourthOrder_divergence_eq [I.Boundaryless]
    {K k₁ k₂ : ℝ} {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K) (x : M) :
    laplaceBeltrami I (laplaceBeltrami I (divergence I X)) x +
      (shiftedParam K (Module.finrank ℝ E) k₂ - k₁ + 4) * laplaceBeltrami I (divergence I X) x -
        k₁ * shiftedParam K (Module.finrank ℝ E) k₂ * divergence I X x = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let d := divergence I X; let kb := shiftedParam K (Module.finrank ℝ E) k₂
  have hd := contMDiff_div hsol.contMDiff_vec; have hd2 : ContMDiff I 𝓘(ℝ) 2 d := hd.of_le (by simp)
  have hΔd2 : ContMDiff I 𝓘(ℝ) 2 (laplaceBeltrami I d) := (contMDiff_lap hd).of_le (by simp)
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hsol.contMDiff_scalar.of_le (by simp)
  have hkbd : ContMDiff I 𝓘(ℝ) 2 (kb • d) := contMDiff_const.mul hd2
  have h2d : ContMDiff I 𝓘(ℝ) 2 ((2 : ℝ) • d) := contMDiff_const.mul hd2
  have hk₁f : ContMDiff I 𝓘(ℝ) 2 (k₁ • f) := contMDiff_const.mul hf2
  have hlap := congrArg (fun g : M → ℝ ↦ laplaceBeltrami I g x)
    (show (-(1 / 2 : ℝ)) • (laplaceBeltrami I d + kb • d) = (2 : ℝ) • d + k₁ • f from
      funext fun y ↦ hsol.coupled_divergence_eq hK y)
  rw [laplaceBeltrami_smul I (-(1 / 2 : ℝ)) (hΔd2.add hkbd) x,
    laplaceBeltrami_add I hΔd2 hkbd x, laplaceBeltrami_smul I kb hd2 x,
    laplaceBeltrami_add I h2d hk₁f x, laplaceBeltrami_smul I 2 hd2 x,
    laplaceBeltrami_smul I k₁ hf2 x] at hlap
  dsimp only [d, kb] at hlap ⊢; rw [hsol.laplaceBeltrami_scalar_eq hK x] at hlap; linarith

/-- Decoupled fourth-order PDE `[Δ² + (\bar{k}_2 - k₁ + 4) Δ - k₁ \bar{k}_2] f = 0`. -/
theorem IsRiemannianHarmonicDivGradSolution.fourthOrder_scalar_eq [I.Boundaryless]
    {K k₁ k₂ : ℝ} {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K) (x : M) :
    laplaceBeltrami I (laplaceBeltrami I f) x +
      (shiftedParam K (Module.finrank ℝ E) k₂ - k₁ + 4) * laplaceBeltrami I f x -
        k₁ * shiftedParam K (Module.finrank ℝ E) k₂ * f x = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hsol.contMDiff_scalar.of_le (by simp)
  have hnk₁f : ContMDiff I 𝓘(ℝ) 2 ((-k₁) • f) := contMDiff_const.mul hf2
  have hΔf2 : ContMDiff I 𝓘(ℝ) 2 (laplaceBeltrami I f) :=
    (contMDiff_lap hsol.contMDiff_scalar).of_le (by simp)
  have hlap_div := congrArg (fun g : M → ℝ ↦ laplaceBeltrami I g x)
    (show divergence I X = (1 / 2 : ℝ) • ((-k₁) • f + laplaceBeltrami I f) from
      funext fun y ↦ by simpa [neg_mul] using hsol.divergence_eq_scalar y)
  rw [laplaceBeltrami_smul I (1 / 2 : ℝ) (hnk₁f.add hΔf2) x,
    laplaceBeltrami_add I hnk₁f hΔf2 x, laplaceBeltrami_smul I (-k₁) hf2 x] at hlap_div
  have hsoldf := hsol.laplaceBeltrami_scalar_eq hK x
  rw [hlap_div, hsol.divergence_eq_scalar x] at hsoldf; nlinarith

/-- Fourth-order PDE for `f` when `k₁ = 0`: `[Δ² + (\bar{k}_2 + 4) Δ] f = 0`. -/
theorem IsRiemannianHarmonicDivGradSolution.fourthOrder_scalar_eq_of_k₁_zero [I.Boundaryless]
    {K k₁ k₂ : ℝ} {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K) (hk₁ : k₁ = 0) (x : M) :
    laplaceBeltrami I (laplaceBeltrami I f) x +
      (shiftedParam K (Module.finrank ℝ E) k₂ + 4) * laplaceBeltrami I f x = 0 := by
  subst hk₁; simpa using hsol.fourthOrder_scalar_eq hK x

/-- Fourth-order PDE for `div X` when `k₁ = 0`: `[Δ² + (\bar{k}_2 + 4) Δ] (div X) = 0`. -/
theorem IsRiemannianHarmonicDivGradSolution.fourthOrder_divergence_eq_of_k₁_zero [I.Boundaryless]
    {K k₁ k₂ : ℝ} {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K) (hk₁ : k₁ = 0) (x : M) :
    laplaceBeltrami I (laplaceBeltrami I (divergence I X)) x +
      (shiftedParam K (Module.finrank ℝ E) k₂ + 4) * laplaceBeltrami I (divergence I X) x = 0 := by
  subst hk₁; simpa using hsol.fourthOrder_divergence_eq hK x

omit [T2Space M] in
variable (I) in
/-- **Fourth-order scalar differential operator `L`** from Proposition 3.1 and Lemma 3.1 of
`arXiv:2501.07506v2`:
`L u := Δ² u + (\bar{k}_2 - k₁ + 4) Δ u - k₁ \bar{k}_2 u`, where
`\bar{k}_2 = shiftedParam K (Module.finrank ℝ E) k₂ = K * (dim M - 1) - k₂`. -/
def fourthOrderOp (K k₁ k₂ : ℝ) (u : M → ℝ) (x : M) : ℝ :=
  laplaceBeltrami I (laplaceBeltrami I u) x +
    (shiftedParam K (Module.finrank ℝ E) k₂ - k₁ + 4) * laplaceBeltrami I u x -
      k₁ * shiftedParam K (Module.finrank ℝ E) k₂ * u x

omit [T2Space M] in
variable (I) in
/-- Definitional unfolding of `fourthOrderOp`. -/
theorem fourthOrderOp_def (K k₁ k₂ : ℝ) (u : M → ℝ) (x : M) :
    fourthOrderOp I K k₁ k₂ u x =
      laplaceBeltrami I (laplaceBeltrami I u) x +
        (shiftedParam K (Module.finrank ℝ E) k₂ - k₁ + 4) * laplaceBeltrami I u x -
          k₁ * shiftedParam K (Module.finrank ℝ E) k₂ * u x := by
  rfl

/-- **Proposition 3.1 (`L(f - div X) = 0`)**:
For any smooth solution `(f, X)` of the harmonic–divgrad system on a boundaryless constant-curvature
Riemannian manifold `(M, g)` of sectional curvature `K`, the difference `f - div X` satisfies
`fourthOrderOp I K k₁ k₂ (fun y ↦ f y - divergence I X y) x = 0` everywhere on `M`. -/
theorem IsRiemannianHarmonicDivGradSolution.fourthOrder_sub_divergence_eq [I.Boundaryless]
    {K k₁ k₂ : ℝ} {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K) (x : M) :
    fourthOrderOp I K k₁ k₂ (fun y ↦ f y - divergence I X y) x = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hsol.contMDiff_scalar.of_le (by simp)
  have hd : ContMDiff I 𝓘(ℝ) ∞ (divergence I X) := contMDiff_div hsol.contMDiff_vec
  have hd2 : ContMDiff I 𝓘(ℝ) 2 (divergence I X) := hd.of_le (by simp)
  have hΔf2 : ContMDiff I 𝓘(ℝ) 2 (laplaceBeltrami I f) :=
    (contMDiff_lap hsol.contMDiff_scalar).of_le (by simp)
  have hΔd2 : ContMDiff I 𝓘(ℝ) 2 (laplaceBeltrami I (divergence I X)) :=
    (contMDiff_lap hd).of_le (by simp)
  have hlap1 : laplaceBeltrami I (fun y ↦ f y - divergence I X y) =
      fun y ↦ laplaceBeltrami I f y - laplaceBeltrami I (divergence I X) y :=
    funext fun y ↦ laplaceBeltrami_sub I hf2 hd2 y
  have hlap2 : laplaceBeltrami I (laplaceBeltrami I (fun y ↦ f y - divergence I X y)) x =
      laplaceBeltrami I (laplaceBeltrami I f) x -
        laplaceBeltrami I (laplaceBeltrami I (divergence I X)) x := by
    rw [hlap1]
    exact laplaceBeltrami_sub I hΔf2 hΔd2 x
  rw [fourthOrderOp_def, hlap2, congrFun hlap1 x]
  linarith [hsol.fourthOrder_scalar_eq hK x, hsol.fourthOrder_divergence_eq hK x]

/-! ### 4. Conditional Vanishing Deduction Given `f = div X` -/

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem eq_zero_of_integral_eq_zero_of_nonneg [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {g : M → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int0 : ∫ x, g x ∂riemannianVolume I M = 0) (x : M) : g x = 0 := by
  have hint : Integrable g (riemannianVolume I M) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  exact congrFun ((hg_cont.ae_eq_iff_eq (riemannianVolume I M) continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg hg_nn hint).mp hg_int0)) x

/-- Scalar Helmholtz reduction given `f = div X`: `(-k₁ - 2) * f + Δf = 0`. -/
theorem IsRiemannianHarmonicDivGradSolution.scalar_helmholtz_of_scalar_eq_divergence
    {k₁ k₂ : ℝ} {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X)
    (heq : ∀ x : M, f x = divergence I X x) (x : M) :
    (-k₁ - 2) * f x + laplaceBeltrami I f x = 0 := by
  have hs := hsol.scalar_eq x; rw [← heq x] at hs; linarith

/-- **Conditional post-`f = div X` trivialization**: on a closed boundaryless smooth Riemannian
manifold with `0 ≤ k₁, k₂` and `0 < k₂` or `(2 ≤ finrank ℝ E ∧ 0 < K)` constant curvature, any
solution satisfying `f = div X` vanishes identically (`f = 0 ∧ X = 0`). -/
theorem IsRiemannianHarmonicDivGradSolution.eq_zero_of_scalar_eq_divergence
    [I.Boundaryless] [CompactSpace M] {K k₁ k₂ : ℝ} {f : M → ℝ} {X : Π x : M, TangentSpace I x}
    (hsol : IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hpos : 0 < k₂ ∨ (2 ≤ Module.finrank ℝ E ∧ 0 < K ∧
      (leviCivitaConnection I M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) K))
    (heq : ∀ x : M, f x = divergence I X x) : f = 0 ∧ X = 0 := by
  let _ : MeasurableSpace M := borel M; have : BorelSpace M := ⟨rfl⟩
  have : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf_zero : f = 0 := by
    have hhelm (x : M) : laplaceBeltrami I f x = (k₁ + 2) * f x := by
      linarith [hsol.scalar_helmholtz_of_scalar_eq_divergence heq x]
    have hgreen := integral_mul_laplaceBeltrami (hsol.contMDiff_scalar.of_le (by simp))
      (HasCompactSupport.of_compactSpace f) (hsol.contMDiff_scalar.of_le (by simp))
    simp only [hhelm, real_inner_self_eq_norm_sq] at hgreen
    rw [show (fun x : M ↦ f x * ((k₁ + 2) * f x)) = fun x : M ↦ (k₁ + 2) * f x ^ 2 from
      funext fun x ↦ by ring, integral_const_mul] at hgreen
    have hfsq_nn : 0 ≤ ∫ x : M, f x ^ 2 ∂riemannianVolume I M := integral_nonneg fun _ ↦ sq_nonneg _
    have hgrad_nn : 0 ≤ ∫ x : M, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hfsq_cont : Continuous (fun x : M ↦ f x ^ 2) := hsol.contMDiff_scalar.continuous.pow 2
    funext x; exact sq_eq_zero_iff.mp (eq_zero_of_integral_eq_zero_of_nonneg (E := E) (I := I)
      hfsq_cont (fun y ↦ sq_nonneg (f y)) (by nlinarith) x)
  refine ⟨hf_zero, ?_⟩
  let cov := leviCivitaConnection I M
  have hRL_eq (x : M) : cov.roughLaplacian cov X x = (-k₂) • X x := by
    have hv := hsol.vec_eq x
    have hm0 : mgradient I (0 : M → ℝ) x = 0 := congrFun (mgradient_const (I := I) (0 : ℝ)) x
    rw [hf_zero, hm0, smul_zero, add_zero, sub_eq_zero] at hv; rw [← hv, neg_smul]
  let W := covInnerVec X X
  have hW : CMDiff ∞ (T% W) := contMDiff_covInnerVec hsol.contMDiff_vec hsol.contMDiff_vec
  have hdivW := integral_divergence_eq_zero (hW.of_le (by simp))
    (HasCompactSupport.of_compactSpace W)
  choose b hb using exists_orthonormalBasis_divergence_covInnerVec_eq (I := I) (M := M)
  have hcov_sq_eq (x : M) : ∑ i, ‖cov X x (b x i)‖ ^ 2 = divergence I W x + (-k₂) * ‖X x‖ ^ 2 := by
    have hd := hb x hsol.contMDiff_vec hsol.contMDiff_vec
    rw [hRL_eq x, real_inner_smul_left, real_inner_self_eq_norm_sq] at hd
    simp only [real_inner_self_eq_norm_sq] at hd
    change ∑ i, ‖cov X x (b x i)‖ ^ 2 = divergence I (covInnerVec X X) x + (-k₂) * ‖X x‖ ^ 2
    linarith
  have hXnorm_cont : Continuous (fun x : M ↦ ‖X x‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using
      (contMDiff_inner_tangent hsol.contMDiff_vec hsol.contMDiff_vec).continuous
  have hdivW_cont : Continuous (divergence I W) := (contMDiff_div hW).continuous
  have hcov_cont : Continuous (fun x : M ↦ ∑ i, ‖cov X x (b x i)‖ ^ 2) :=
    Continuous.congr (hdivW_cont.add (continuous_const.mul hXnorm_cont)) fun x ↦ (hcov_sq_eq x).symm
  have hXnorm_int : Integrable (fun x : M ↦ ‖X x‖ ^ 2) (riemannianVolume I M) :=
    hXnorm_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdivW_int : Integrable (divergence I W) (riemannianVolume I M) :=
    hdivW_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_energy : ∫ x : M, (∑ i, ‖cov X x (b x i)‖ ^ 2) ∂riemannianVolume I M =
      (-k₂) * ∫ x : M, ‖X x‖ ^ 2 ∂riemannianVolume I M := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hcov_sq_eq),
      integral_add hdivW_int (hXnorm_int.const_mul (-k₂)), hdivW, zero_add, integral_const_mul]
  have hcov_nn : 0 ≤ ∫ x : M, (∑ i, ‖cov X x (b x i)‖ ^ 2) ∂riemannianVolume I M :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hX_nn : 0 ≤ ∫ x : M, ‖X x‖ ^ 2 ∂riemannianVolume I M := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hpos with hk₂_pos | ⟨hdim, hKpos, hK⟩
  · funext x; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (eq_zero_of_integral_eq_zero_of_nonneg
      (E := E) (I := I) hXnorm_cont (fun y ↦ sq_nonneg ‖X y‖) (by nlinarith) x))
  · have hpar (y : M) (v : TangentSpace I y) : cov X y v = 0 := by
      have hsum0 := eq_zero_of_integral_eq_zero_of_nonneg (E := E) (I := I) hcov_cont
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by nlinarith) y
      have hbi (i : Fin (Module.finrank ℝ E)) : cov X y (b y i) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖cov X y (b y j)‖).mp
            hsum0 i (Finset.mem_univ i)))
      rw [← (b y).sum_repr' v, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hbi i, smul_zero]
    have hsec0 (y : M) (u v : TangentSpace I y) :
        cov.secondCovariantDerivative cov X y u v = 0 := by
      obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq (I := I) (F := E) ∞ v
      rw [cov.secondCovariantDerivative_apply cov hsol.contMDiff_vec y hV u, hpar,
        show (fun z ↦ cov X z (V z)) = 0 from funext fun z ↦ hpar z (V z), cov.zero]; simp
    have ht : cov.IsTorsionFree := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
      (torsion_leviCivitaConnection_eq_zero I)
    funext x
    have hR0 (i : Fin (Module.finrank ℝ E)) : cov.curvatureTensor x (b x i) (X x) (X x) = 0 := by
      rw [← cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht hsol.contMDiff_vec x,
        hsec0, hsec0, sub_self]
    have hric0 : cov.ricciTensor x (X x) (X x) = 0 := by
      rw [cov.ricciTensor_eq_sum_inner x (b x)]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hR0 i, inner_zero_right]
    have hricK := ricciTensor_self_of_hasConstantSectionalCurvature hK x (X x); rw [hric0] at hricK
    have hdim_cast : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    have hcoeff_pos : 0 < ((Module.finrank ℝ E : ℝ) - 1) * K := mul_pos (by linarith) hKpos
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))

end Papers.arxiv_2501_07506
end
