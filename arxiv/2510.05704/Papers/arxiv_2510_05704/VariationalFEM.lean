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

public import Papers.arxiv_2510_05704.QuadrilateralFEM
public import Papers.arxiv_2510_05704.StrongFormPDEs
public import Papers.arxiv_2510_05704.WeakFormulation
public import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Lax–Milgram Well-Posedness, Picard Convergence, and Edge-Cracked Plate Setup

Formalizes the continuous and finite-element well-posedness theory of Sections 5.1–5.3 and the
numerical benchmark setups of Section 6 of Ghosh, Bhatta, and Mallikarjunaiah (`arXiv:2510.05704v1`)
under standard Lean axioms:

- **Thermal Lax–Milgram theory (`eq:wk1`, `eq:wk3`, `eq:wk4`)**: pure-Dirichlet (`W^{1,2}_0(Ω)`) and
  mixed-Dirichlet (`scalarMixedDirichletSubmodule`) coercivity and unique continuous/Galerkin/FE
  solvability (`isCoercive_thermalBilin_H10`, `isCoercive_mixedThermalBilin`,
  `existsUnique_mixedThermalSolution`, `existsUnique_mixedThermalFESolution`) with affine lifting
  for inhomogeneous Dirichlet data $\theta - \theta_I \in V_0^\theta$.
- **Mechanical Picard Lax–Milgram theory (`eq:wk2`, `eq:wk7`)**: coercivity of the `b = 0` linear
  elasticity step and admissible `(n + 1)`-th Picard iterates on `MixedDirichletH1Vec` and
  `vecConformingTestSpace` (homogeneous and inhomogeneous affine lifts), fixed-point equivalence to
  `mechanicalSemilinear` (`eq:wk5`), and the `L²` convergence criterion `picardConverged`.
- **Section 6 edge-cracked plate setup & non-vacuity**: `slitPlateDomain` (proven open, bounded,
  and connected without claiming Lipschitz regularity across the slit), boundary segments
  `gamma1Bottom`–`gammaCrack`, `IsSec6PlateBC`, fiber orientations `fiberParallelVec` /
  `fiberOrthogVec`, thermal loads `uniformTempLoad` / `parabolicTempLoad`, and a joint
  non-vacuity witness on the 2D unit disk.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_05704

open MeasureTheory TauCeti TopologicalSpace
open scoped InnerProductSpace Topology

/-! ### Section 1: Abstract Subspace and Affine-Lift Lax–Milgram Helpers -/

section AbstractLaxMilgram

private theorem existsUnique_subspace_of_le_coercive {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {D W : Submodule ℝ V} (hWfin : FiniteDimensional ℝ W)
    (hWD : W ≤ D)
    (hD : ∃ α : ℝ, 0 < α ∧ ∀ v ∈ D, α * ‖v‖ * ‖v‖ ≤ B v v)
    (ℓ : StrongDual ℝ V) :
    ∃! u : V, u ∈ W ∧ ∀ v ∈ W, B u v = ℓ v := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  obtain ⟨α, hα, hcoer⟩ := hD
  have hcoerW : IsCoercive (B.bilinearComp W.subtypeL W.subtypeL) :=
    ⟨α, hα, fun v ↦ hcoer v.1 (hWD v.2)⟩
  obtain ⟨u₀, hu₀, hu₀_uniq⟩ := hcoerW.existsUnique_forall_eq (ℓ.comp W.subtypeL)
  refine ⟨u₀.1, ⟨u₀.2, fun v hv ↦ hu₀ ⟨v, hv⟩⟩, ?_⟩
  rintro u ⟨huW, hu_eq⟩
  exact congrArg Subtype.val (hu₀_uniq ⟨u, huW⟩ fun v ↦ hu_eq v.1 v.2)

private theorem existsUnique_affine_of_coercive {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} {W : Submodule ℝ E} [CompleteSpace W]
    (hB : ∃ α : ℝ, 0 < α ∧ ∀ v ∈ W, α * ‖v‖ * ‖v‖ ≤ B v v)
    (uI : E) (ℓ : StrongDual ℝ E) :
    ∃! u : E, u - uI ∈ W ∧ ∀ v ∈ W, B u v = ℓ v := by
  obtain ⟨α, hα, hcoer⟩ := hB
  have hB' : IsCoercive (B.bilinearComp W.subtypeL W.subtypeL) :=
    ⟨α, hα, fun v ↦ hcoer v.1 v.2⟩
  let ℓ_lift : StrongDual ℝ W := (ℓ - B uI).comp W.subtypeL
  obtain ⟨w, hw_eq, hw_uniq⟩ := hB'.existsUnique_forall_eq ℓ_lift
  refine ⟨w.1 + uI, ⟨by simp, fun v hv ↦ ?_⟩, ?_⟩
  · have h := hw_eq ⟨v, hv⟩
    simp only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
      ContinuousLinearMap.comp_apply, sub_apply, ℓ_lift] at h
    rw [map_add, add_apply]; linarith
  · rintro u ⟨huW, hu_eq⟩
    have hw' : (⟨u - uI, huW⟩ : W) = w := hw_uniq ⟨u - uI, huW⟩ fun v ↦ by
      simp only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
        ContinuousLinearMap.comp_apply, sub_apply, ℓ_lift]
      rw [map_sub, sub_apply, hu_eq v.1 v.2]
    exact eq_add_of_sub_eq (congrArg Subtype.val hw')

private theorem existsUnique_affine_subspace_of_le_coercive {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} {D S W : Submodule ℝ E}
    (hW_eq : W = S ⊓ D) (hWfin : FiniteDimensional ℝ W)
    (hD : ∃ α : ℝ, 0 < α ∧ ∀ v ∈ D, α * ‖v‖ * ‖v‖ ≤ B v v)
    {uI : E} (huI : uI ∈ S) (ℓ : StrongDual ℝ E) :
    ∃! u : E, u ∈ S ∧ u - uI ∈ D ∧ ∀ v ∈ W, B u v = ℓ v := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  obtain ⟨α, hα, hcoer⟩ := hD
  have hWD : W ≤ D := hW_eq ▸ inf_le_right
  have hWS : W ≤ S := hW_eq ▸ inf_le_left
  have hcoerW : ∃ α' : ℝ, 0 < α' ∧ ∀ v ∈ W, α' * ‖v‖ * ‖v‖ ≤ B v v :=
    ⟨α, hα, fun v hv ↦ hcoer v (hWD hv)⟩
  obtain ⟨u, ⟨huW, hu_eq⟩, hu_uniq⟩ := existsUnique_affine_of_coercive hcoerW uI ℓ
  refine ⟨u, ⟨?_, hWD huW, hu_eq⟩, ?_⟩
  · have hsub : u - uI ∈ S := hWS huW
    simpa only [sub_add_cancel] using S.add_mem hsub huI
  · rintro u' ⟨hu'S, hu'D, hu'_eq⟩
    have hu'W : u' - uI ∈ W := by
      rw [hW_eq, Submodule.mem_inf]
      exact ⟨S.sub_mem hu'S huI, hu'D⟩
    exact hu_uniq u' ⟨hu'W, hu'_eq⟩

end AbstractLaxMilgram

/-! ### Section 2: Thermal Weak Problem Coercivity & Well-Posedness (`eq:wk1`) -/

section ThermalLaxMilgram

/-- Mixed-Dirichlet restriction of `thermalBilin` to $V_0^\theta = H^1(\Omega, \Gamma_D^\theta)$. -/
def mixedThermalBilin {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (ΓDθ : Set (EuclideanSpace ℝ (Fin 2))) (k : ℝ) :
    TauCeti.PDE.scalarMixedDirichletSubmodule Nat.zero_lt_two hΩ ΓDθ →L[ℝ]
      TauCeti.PDE.scalarMixedDirichletSubmodule Nat.zero_lt_two hΩ ΓDθ →L[ℝ] ℝ :=
  (thermalBilin k Ω).bilinearComp
    (TauCeti.PDE.scalarMixedDirichletSubmodule Nat.zero_lt_two hΩ ΓDθ).subtypeL
    (TauCeti.PDE.scalarMixedDirichletSubmodule Nat.zero_lt_two hΩ ΓDθ).subtypeL

@[simp] theorem mixedThermalBilin_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (ΓDθ : Set (EuclideanSpace ℝ (Fin 2))) (k : ℝ)
    (θ q : TauCeti.PDE.scalarMixedDirichletSubmodule Nat.zero_lt_two hΩ ΓDθ) :
    mixedThermalBilin hΩ ΓDθ k θ q =
      k * ⟪W1p.gradient (θ : W1p volume Ω 2), W1p.gradient (q : W1p volume Ω 2)⟫_ℝ := by
  simp only [mixedThermalBilin, ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
    thermalBilin_apply]

/-- Coercivity of `thermalBilinH10 k Ω` on $W^{1,2}_0(\Omega)$ for $k > 0$ and bounded $\Omega$. -/
theorem isCoercive_thermalBilin_H10 {k : ℝ} (hk : 0 < k)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball c R) :
    IsCoercive (thermalBilinH10 k Ω) := by
  let C : ℝ := max (2 * R) 0
  have hC : 0 ≤ C := le_max_right (2 * R) 0
  refine ⟨k / (C ^ 2 + 1), by positivity, fun θ ↦ ?_⟩
  have hval_le : ‖W1p.value (θ : W1p volume Ω 2)‖ ≤ C * ‖W1p.gradient (θ : W1p volume Ω 2)‖ :=
    (TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hΩ θ.property).trans
      (mul_le_mul_of_nonneg_right (le_max_left (2 * R) 0) (norm_nonneg _))
  have hval_sq : ‖W1p.value (θ : W1p volume Ω 2)‖ ^ 2 ≤
      C ^ 2 * ‖W1p.gradient (θ : W1p volume Ω 2)‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hval_le 2
  have hnorm_sq : ‖(θ : W1p volume Ω 2)‖ ^ 2 ≤
      (C ^ 2 + 1) * ‖W1p.gradient (θ : W1p volume Ω 2)‖ ^ 2 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; linarith
  have hθ : ‖θ‖ = ‖(θ : W1p volume Ω 2)‖ := rfl
  rw [thermalBilinH10_apply, real_inner_self_eq_norm_sq, hθ]
  calc k / (C ^ 2 + 1) * ‖(θ : W1p volume Ω 2)‖ * ‖(θ : W1p volume Ω 2)‖
      = (k / (C ^ 2 + 1)) * ‖(θ : W1p volume Ω 2)‖ ^ 2 := by ring
    _ ≤ (k / (C ^ 2 + 1)) * ((C ^ 2 + 1) * ‖W1p.gradient (θ : W1p volume Ω 2)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
    _ = k * ‖W1p.gradient (θ : W1p volume Ω 2)‖ ^ 2 := by
        rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]

/-- Coercivity of `mixedThermalBilin` on $V_0^\theta = H^1(\Omega, \Gamma_D^\theta)$ for $k > 0$,
connected bounded Lipschitz $\Omega$, and $\sigma_\partial(\Gamma_D^\theta) > 0$. -/
theorem isCoercive_mixedThermalBilin {k : ℝ} (hk : 0 < k)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ΓDθ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓDθ : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ΓDθ) :
    IsCoercive (mixedThermalBilin hΩ ΓDθ k) := by
  obtain ⟨C, hC, hpoinc⟩ := TauCeti.PDE.exists_poincare_scalarMixedDirichlet Nat.zero_lt_two
    hΩ hconn.isPreconnected hΓDθ
  refine ⟨k * C, mul_pos hk hC, fun θ ↦ ?_⟩
  rw [mixedThermalBilin_apply, real_inner_self_eq_norm_sq, ← Submodule.norm_coe θ]
  calc k * C * ‖(θ : W1p volume Ω 2)‖ * ‖(θ : W1p volume Ω 2)‖
      = k * (C * ‖(θ : W1p volume Ω 2)‖ ^ 2) := by ring
    _ ≤ k * ‖W1p.gradient (θ : W1p volume Ω 2)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hpoinc θ.1 θ.2) hk.le

section ThermalGalerkin

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Continuous Lax–Milgram existence and uniqueness for the thermal weak problem in
$W^{1,2}_0(\Omega)$. -/
theorem existsUnique_thermalSolution_H10 {k : ℝ} (hk : 0 < k)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball c R)
    (ℓ : StrongDual ℝ (W1p volume Ω 2)) :
    ∃! θ : W1p0 volume Ω 2, ∀ q : W1p0 volume Ω 2,
      thermalBilinH10 k Ω θ q = ℓ (q : W1p volume Ω 2) :=
  (isCoercive_thermalBilin_H10 hk hΩ).existsUnique_forall_eq
    (ℓ.comp (w1p0Submodule volume Ω 2).toSubmodule.subtypeL)

/-- Discrete Galerkin existence and uniqueness for the thermal problem on any complete subspace
$W \le W^{1,2}_0(\Omega)$. -/
theorem existsUnique_thermalGalerkinSolution {k : ℝ} (hk : 0 < k)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball c R)
    (W : Submodule ℝ (W1p0 volume Ω 2)) [CompleteSpace W]
    (ℓ : StrongDual ℝ (W1p volume Ω 2)) :
    ∃! θ : W1p0 volume Ω 2, θ ∈ W ∧ ∀ q ∈ W,
      thermalBilinH10 k Ω θ q = ℓ (q : W1p volume Ω 2) :=
  (isCoercive_thermalBilin_H10 hk hΩ).existsUnique_mem_forall_eq W
    (ℓ.comp (w1p0Submodule volume Ω 2).toSubmodule.subtypeL)

end ThermalGalerkin

/-- Finite-element existence and uniqueness for the pure-Dirichlet thermal problem on
$S_h^\theta \cap W^{1,2}_0(\Omega)$. -/
theorem existsUnique_thermalFESolution {k : ℝ} (hk : 0 < k)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball c R)
    {mesh : Finset QuadCell2D} {deg : ℕ} (hmesh : IsConformingQuadMesh Ω mesh)
    (ℓ : StrongDual ℝ (W1p volume Ω 2)) :
    ∃! θ : W1p volume Ω 2, θ ∈ scalarConformingTestSpace Ω mesh deg ∧
      ∀ q ∈ scalarConformingTestSpace Ω mesh deg, thermalBilin k Ω θ q = ℓ q := by
  have hle : scalarConformingTestSpace Ω mesh deg ≤ (w1p0Submodule volume Ω 2).toSubmodule :=
    fun u hu ↦ (mem_scalarConformingTestSpace_iff.mp hu).2
  have hcoer : ∃ α : ℝ, 0 < α ∧ ∀ q ∈ (w1p0Submodule volume Ω 2).toSubmodule,
      α * ‖q‖ * ‖q‖ ≤ thermalBilin k Ω q q := by
    obtain ⟨α, hα, h⟩ := isCoercive_thermalBilin_H10 hk hΩ
    exact ⟨α, hα, fun q hq ↦ by
      have hq' := h ⟨q, hq⟩
      have hn : ‖(⟨q, hq⟩ : W1p0 volume Ω 2)‖ = ‖q‖ := rfl
      simpa only [thermalBilinH10_apply, thermalBilin_apply, hn] using hq'⟩
  exact existsUnique_subspace_of_le_coercive
    (finiteDimensional_scalarConformingTestSpace hmesh :
      FiniteDimensional ℝ (scalarConformingTestSpace Ω mesh deg))
    hle hcoer ℓ

/-- Continuous Lax–Milgram existence and uniqueness for the mixed-Dirichlet thermal weak problem
(`eq:wk1`) with inhomogeneous Dirichlet lift $\theta_I \in H^1(\Omega)$:
there exists a unique $\theta \in V^\theta = \{\theta : \theta - \theta_I \in V_0^\theta\}$ such
that $a_\theta(\theta, q) = \ell(q)$ for all $q \in V_0^\theta$. -/
theorem existsUnique_mixedThermalSolution {k : ℝ} (hk : 0 < k)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ΓDθ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓDθ : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ΓDθ)
    (θI : W1p volume Ω 2) (ℓ : StrongDual ℝ (W1p volume Ω 2)) :
    ∃! θ : W1p volume Ω 2,
      θ - θI ∈ TauCeti.PDE.scalarMixedDirichletSubmodule Nat.zero_lt_two hΩ ΓDθ ∧
      ∀ q ∈ TauCeti.PDE.scalarMixedDirichletSubmodule Nat.zero_lt_two hΩ ΓDθ,
        thermalBilin k Ω θ q = ℓ q := by
  obtain ⟨α, hα, h⟩ := isCoercive_mixedThermalBilin hk hΩ hconn hΓDθ
  refine existsUnique_affine_of_coercive ⟨α, hα, fun q hq ↦ ?_⟩ θI ℓ
  simpa only [mixedThermalBilin_apply, thermalBilin_apply, ← Submodule.norm_coe] using h ⟨q, hq⟩

/-- Discrete conforming $Q_{\mathrm{deg}}$ finite-element existence and uniqueness for the
mixed-Dirichlet thermal problem (`eq:wk1`) in $V_h^\theta = S_h^\theta \cap V^\theta$ when
$\theta_I \in S_h^\theta$. -/
theorem existsUnique_mixedThermalFESolution {k : ℝ} (hk : 0 < k)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ΓDθ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓDθ : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ΓDθ)
    {mesh : Finset QuadCell2D} {deg : ℕ} (hmesh : IsConformingQuadMesh Ω mesh)
    {θI : W1p volume Ω 2} (hθI : θI ∈ scalarConformingFESpace Ω mesh deg)
    (ℓ : StrongDual ℝ (W1p volume Ω 2)) :
    ∃! θ : W1p volume Ω 2,
      θ ∈ scalarConformingFESpace Ω mesh deg ∧
      θ - θI ∈ TauCeti.PDE.scalarMixedDirichletSubmodule Nat.zero_lt_two hΩ ΓDθ ∧
      ∀ q ∈ scalarMixedConformingTestSpace hΩ ΓDθ mesh deg, thermalBilin k Ω θ q = ℓ q := by
  have heq : scalarMixedConformingTestSpace hΩ ΓDθ mesh deg =
      scalarConformingFESpace Ω mesh deg ⊓
        TauCeti.PDE.scalarMixedDirichletSubmodule Nat.zero_lt_two hΩ ΓDθ :=
    Submodule.ext fun u ↦ by
      simp only [mem_scalarMixedConformingTestSpace_iff, Submodule.mem_inf]
  obtain ⟨α, hα, h⟩ := isCoercive_mixedThermalBilin hk hΩ hconn hΓDθ
  exact existsUnique_affine_subspace_of_le_coercive heq
    (finiteDimensional_scalarMixedConformingTestSpace hΩ ΓDθ hmesh)
    ⟨α, hα, fun q hq ↦ by
      simpa only [mixedThermalBilin_apply, thermalBilin_apply, ← Submodule.norm_coe] using
        h ⟨q, hq⟩⟩
    hθI ℓ

end ThermalLaxMilgram

/-! ### Section 3: Mechanical Picard Step Coercivity, Well-Posedness, and Convergence (`eq:wk7`) -/

section MechanicalPicardLaxMilgram

/-- Coercivity of the clamped linear elasticity (`b = 0`) bilinear form on
`MixedDirichletH1Vec` via the clamped first Korn inequality. -/
theorem isCoercive_linearElasticityTIBilin_clamped
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ΓD : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΓD_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) ΓD)
    {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) :
    IsCoercive (clampedLinearElasticityTIBilin hΩ ΓD μ lam γ m) := by
  obtain ⟨C_K, hCK, hKorn⟩ :=
    TauCeti.PDE.korn_first_clamped_inequality Nat.zero_lt_two hΩ hconn hΓD_meas hΓD_sub hΓD_pos
  have hlmin := elasticityLamMin_pos hSPD
  refine ⟨elasticityLamMin μ lam γ * C_K, mul_pos hlmin hCK, fun u ↦ ?_⟩
  rw [clampedLinearElasticityTIBilin_apply, linearElasticityTIBilin_apply]
  have hint_nn : Integrable (fun x ↦ elasticityLamMin μ lam γ *
      ‖symmStrainH1LpL Ω (u : TauCeti.PDE.SobolevH1Vec Ω) x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ((Lp.memLp (symmStrainH1LpL Ω (u : TauCeti.PDE.SobolevH1Vec Ω))).norm.integrable_sq).const_mul _
  have hpoint := integral_mono hint_nn
    (integrable_elasticityOp_strain_inner μ lam γ m (u : TauCeti.PDE.SobolevH1Vec Ω))
    fun x ↦ le_inner_elasticityOp μ lam γ hm _
  have h1 : elasticityLamMin μ lam γ * (C_K * ‖u‖ ^ 2) ≤
      elasticityLamMin μ lam γ * ‖symmStrainH1LpL Ω (u : TauCeti.PDE.SobolevH1Vec Ω)‖ ^ 2 := by
    rw [norm_symmStrainH1LpL]
    exact mul_le_mul_of_nonneg_left (hKorn u) hlmin.le
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul] at h1
  calc elasticityLamMin μ lam γ * C_K * ‖u‖ * ‖u‖
      = elasticityLamMin μ lam γ * (C_K * ‖u‖ ^ 2) := by ring
    _ ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), elasticityLamMin μ lam γ *
          ‖symmStrainH1LpL Ω (u : TauCeti.PDE.SobolevH1Vec Ω) x‖ ^ 2 := h1
    _ ≤ _ := hpoint

/-- Continuous & Galerkin existence and uniqueness for the `b = 0` initial Picard step on any
complete subspace $W \le H^1_{\Gamma_D}(\Omega; \mathbb{R}^2)$. -/
theorem existsUnique_picardInitGalerkinSolution
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ΓD : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΓD_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) ΓD)
    {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (W : Submodule ℝ (TauCeti.PDE.MixedDirichletH1Vec Nat.zero_lt_two hΩ ΓD))
    [CompleteSpace W] (ℓ : StrongDual ℝ (TauCeti.PDE.SobolevH1Vec Ω)) :
    ∃! u : TauCeti.PDE.MixedDirichletH1Vec Nat.zero_lt_two hΩ ΓD,
      u ∈ W ∧ ∀ v ∈ W, clampedLinearElasticityTIBilin hΩ ΓD μ lam γ m u v =
        ℓ (v : TauCeti.PDE.SobolevH1Vec Ω) :=
  (isCoercive_linearElasticityTIBilin_clamped hΩ hconn hΓD_meas hΓD_sub hΓD_pos hSPD
    hm).existsUnique_mem_forall_eq W
      (ℓ.comp (TauCeti.PDE.mixedDirichletSubmodule Nat.zero_lt_two hΩ ΓD).subtypeL)

/-- Conforming finite-element existence and uniqueness for the `b = 0` initial Picard iterate on
$\mathbf{V}_h = \mathbf{S}_h \cap \mathbf{V}$ with inhomogeneous Dirichlet lift
$\mathbf{u}_I \in \mathbf{S}_h$. -/
theorem existsUnique_picardInitFESolution
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ΓD : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΓD_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) ΓD)
    {μ lam γ : ℝ} (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    {mesh : Finset QuadCell2D} {deg : ℕ} (hmesh : IsConformingQuadMesh Ω mesh)
    {uI : TauCeti.PDE.SobolevH1Vec Ω} (huI : uI ∈ vecConformingFESpace Ω mesh deg)
    (ℓ : StrongDual ℝ (TauCeti.PDE.SobolevH1Vec Ω)) :
    ∃! u : TauCeti.PDE.SobolevH1Vec Ω,
      u ∈ vecConformingFESpace Ω mesh deg ∧
      u - uI ∈ TauCeti.PDE.mixedDirichletSubmodule Nat.zero_lt_two hΩ ΓD ∧
      ∀ v ∈ vecConformingTestSpace hΩ ΓD mesh deg,
        linearElasticityTIBilin μ lam γ m Ω u v = ℓ v := by
  have heq : vecConformingTestSpace hΩ ΓD mesh deg =
      vecConformingFESpace Ω mesh deg ⊓
        TauCeti.PDE.mixedDirichletSubmodule Nat.zero_lt_two hΩ ΓD :=
    Submodule.ext fun u ↦ by simp only [mem_vecConformingTestSpace_iff, Submodule.mem_inf]
  obtain ⟨α, hα, h⟩ := isCoercive_linearElasticityTIBilin_clamped
    hΩ hconn hΓD_meas hΓD_sub hΓD_pos hSPD hm
  exact existsUnique_affine_subspace_of_le_coercive heq
    (finiteDimensional_vecConformingTestSpace hΩ ΓD hmesh)
    ⟨α, hα, fun v hv ↦ by
      simpa only [clampedLinearElasticityTIBilin_apply, ← Submodule.norm_coe] using h ⟨v, hv⟩⟩
    huI ℓ

/-- Coercivity of `clampedPicardBilin` on `MixedDirichletH1Vec` whenever `u_prev` obeys the
uniform strict strain bound $b\|\mathbb{E}^{1/2}[\boldsymbol{\epsilon}(\mathbf{u}_n)]\| \le
\delta < 1$ a.e. on $\Omega$. -/
theorem isCoercive_picardBilin_of_admissible
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ΓD : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΓD_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) ΓD)
    {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (u_prev : TauCeti.PDE.SobolevH1Vec Ω)
    (hδ : ∃ δ : ℝ, δ < 1 ∧ 0 ≤ δ ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖ ≤ δ) :
    IsCoercive (clampedPicardBilin hΩ ΓD ha hb hSPD hm u_prev hδ) := by
  obtain ⟨α, hα, hcoer⟩ := isCoercive_linearElasticityTIBilin_clamped
    hΩ hconn hΓD_meas hΓD_sub hΓD_pos hSPD hm
  have ⟨δ, hδ_lt, hδ_nn, hδ_ae⟩ := hδ
  refine ⟨α, hα, fun u ↦ (hcoer u).trans ?_⟩
  have hL : clampedLinearElasticityTIBilin hΩ ΓD μ lam γ m u u =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω (u : TauCeti.PDE.SobolevH1Vec Ω) x),
          symmStrainH1LpL Ω (u : TauCeti.PDE.SobolevH1Vec Ω) x⟫_ℝ := by
    rw [clampedLinearElasticityTIBilin_apply, linearElasticityTIBilin_apply]
  have hR : clampedPicardBilin hΩ ΓD ha hb hSPD hm u_prev hδ u u =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        picardWeight a b μ lam γ m Ω u_prev x *
          ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω (u : TauCeti.PDE.SobolevH1Vec Ω) x),
            symmStrainH1LpL Ω (u : TauCeti.PDE.SobolevH1Vec Ω) x⟫_ℝ :=
    (clampedPicardBilin_apply hΩ ΓD ha hb hSPD hm u_prev hδ u u).trans
      (picardBilin_apply ha hb hSPD hm u_prev hδ u u)
  have hint :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω (u : TauCeti.PDE.SobolevH1Vec Ω) x),
          symmStrainH1LpL Ω (u : TauCeti.PDE.SobolevH1Vec Ω) x⟫_ℝ) ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        picardWeight a b μ lam γ m Ω u_prev x *
          ⟪elasticityOp μ lam γ m (symmStrainH1LpL Ω (u : TauCeti.PDE.SobolevH1Vec Ω) x),
            symmStrainH1LpL Ω (u : TauCeti.PDE.SobolevH1Vec Ω) x⟫_ℝ := by
    refine integral_mono_ae
      (integrable_elasticityOp_strain_inner μ lam γ m (u : TauCeti.PDE.SobolevH1Vec Ω))
      (picard_integrand_integrable_and_bound ha hb hSPD hm u_prev hδ_lt hδ_nn hδ_ae
        (u : TauCeti.PDE.SobolevH1Vec Ω) (u : TauCeti.PDE.SobolevH1Vec Ω)).1 ?_
    filter_upwards [picardWeight_ae_bounds ha hb m u_prev hδ_nn hδ_lt hδ_ae] with x ⟨hw1, _⟩
    exact le_mul_of_one_le_left ((mul_nonneg (elasticityLamMin_pos hSPD).le (sq_nonneg _)).trans
      (le_inner_elasticityOp μ lam γ hm _)) hw1
  exact le_trans (le_of_eq hL) (hint.trans (le_of_eq hR.symm))

/-- Continuous inhomogeneous Lax–Milgram existence and uniqueness for the `(n + 1)`-th Picard
step on $\mathbf{V} = \{\mathbf{u} : \mathbf{u} - \mathbf{u}_I \in \mathbf{V}_0\}$. -/
theorem existsUnique_picardStepSolution
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ΓD : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΓD_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) ΓD)
    {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (u_prev : TauCeti.PDE.SobolevH1Vec Ω)
    (hδ : ∃ δ : ℝ, δ < 1 ∧ 0 ≤ δ ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖ ≤ δ)
    (uI : TauCeti.PDE.SobolevH1Vec Ω) (ℓ : StrongDual ℝ (TauCeti.PDE.SobolevH1Vec Ω)) :
    ∃! u : TauCeti.PDE.SobolevH1Vec Ω,
      u - uI ∈ TauCeti.PDE.mixedDirichletSubmodule Nat.zero_lt_two hΩ ΓD ∧
      ∀ v ∈ TauCeti.PDE.mixedDirichletSubmodule Nat.zero_lt_two hΩ ΓD,
        picardBilin ha hb hSPD hm u_prev hδ u v = ℓ v := by
  obtain ⟨α, hα, h⟩ := isCoercive_picardBilin_of_admissible
    hΩ hconn hΓD_meas hΓD_sub hΓD_pos ha hb hSPD hm u_prev hδ
  refine existsUnique_affine_of_coercive ⟨α, hα, fun v hv ↦ ?_⟩ uI ℓ
  simpa only [clampedPicardBilin_apply, ← Submodule.norm_coe] using h ⟨v, hv⟩

/-- Conforming finite-element existence and uniqueness for the `(n + 1)`-th Picard iterate
(`eq:wk7`) on $\mathbf{V}_h = \mathbf{S}_h \cap \mathbf{V}$ with inhomogeneous Dirichlet lift
$\mathbf{u}_I \in \mathbf{S}_h$ and thermal load $\ell(\theta_h; \cdot)$. -/
theorem existsUnique_picardStepFESolution
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ΓD : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΓD_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) ΓD)
    {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (u_prev : TauCeti.PDE.SobolevH1Vec Ω)
    (hδ : ∃ δ : ℝ, δ < 1 ∧ 0 ≤ δ ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u_prev x)‖ ≤ δ)
    {mesh : Finset QuadCell2D} {deg : ℕ} (hmesh : IsConformingQuadMesh Ω mesh)
    {uI : TauCeti.PDE.SobolevH1Vec Ω} (huI : uI ∈ vecConformingFESpace Ω mesh deg)
    (ℓ : StrongDual ℝ (TauCeti.PDE.SobolevH1Vec Ω)) :
    ∃! u : TauCeti.PDE.SobolevH1Vec Ω,
      u ∈ vecConformingFESpace Ω mesh deg ∧
      u - uI ∈ TauCeti.PDE.mixedDirichletSubmodule Nat.zero_lt_two hΩ ΓD ∧
      ∀ v ∈ vecConformingTestSpace hΩ ΓD mesh deg,
        picardBilin ha hb hSPD hm u_prev hδ u v = ℓ v := by
  have heq : vecConformingTestSpace hΩ ΓD mesh deg =
      vecConformingFESpace Ω mesh deg ⊓
        TauCeti.PDE.mixedDirichletSubmodule Nat.zero_lt_two hΩ ΓD :=
    Submodule.ext fun u ↦ by simp only [mem_vecConformingTestSpace_iff, Submodule.mem_inf]
  obtain ⟨α, hα, h⟩ := isCoercive_picardBilin_of_admissible
    hΩ hconn hΓD_meas hΓD_sub hΓD_pos ha hb hSPD hm u_prev hδ
  exact existsUnique_affine_subspace_of_le_coercive heq
    (finiteDimensional_vecConformingTestSpace hΩ ΓD hmesh)
    ⟨α, hα, fun v hv ↦ by
      simpa only [clampedPicardBilin_apply, ← Submodule.norm_coe] using h ⟨v, hv⟩⟩
    huI ℓ

/-- Any fixed point of an admissible Picard step (`eq:wk7`) solves the nonlinear mechanical weak
problem (`eq:wk2`, `eq:wk5`). -/
theorem picard_fixedPoint_solves_mechanicalSemilinear {a b μ lam γ αT : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hSPD : IsElasticitySPD μ lam γ)
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u : TauCeti.PDE.SobolevH1Vec Ω)
    (hδ : ∃ δ : ℝ, δ < 1 ∧ 0 ≤ δ ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        b * ‖elasticitySqrt μ lam γ m (symmStrainH1LpL Ω u x)‖ ≤ δ)
    (θ : W1p volume Ω 2) (V₀ : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω))
    (hfp : ∀ v ∈ V₀, picardBilin ha hb hSPD hm u hδ u v = mechanicalThermalRhs αT lam μ θ v) :
    ∀ v ∈ V₀, mechanicalSemilinear a b μ lam γ m Ω u v = mechanicalThermalRhs αT lam μ θ v :=
  fun v hv ↦ (picardBilin_self_eq_mechanicalSemilinear ha hb hSPD hm u hδ v).symm.trans (hfp v hv)

/-- Picard iteration $L^2$ convergence criterion (Sec 5.3 Step 3, Sec 6):
$\|\mathbf{u}_h^{n+1} - \mathbf{u}_h^n\|_{L^2(\Omega)} < \mathrm{tol}$. -/
def picardConverged {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (tol : ℝ)
    (u_next u_prev : TauCeti.PDE.SobolevH1Vec Ω) : Prop :=
  ‖vecValueLpL Ω u_next - vecValueLpL Ω u_prev‖ < tol

theorem picardConverged_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (tol : ℝ)
    (u_next u_prev : TauCeti.PDE.SobolevH1Vec Ω) :
    picardConverged tol u_next u_prev ↔ ‖vecValueLpL Ω u_next - vecValueLpL Ω u_prev‖ < tol := by
  rw [picardConverged]

/-- Default relative tolerance stopping threshold `TOL = 10⁻⁸` from Section 6.1. -/
def picardDefaultTol : ℝ := 1e-8
/-- Default maximum Picard iteration count `N_max = 100` from Section 6.1. -/
def picardDefaultMaxIter : ℕ := 100

end MechanicalPicardLaxMilgram

/-! ### Section 4: Section 6 Edge-Cracked Plate Geometry, Fibers, and Thermal Loads -/

section NumericalSetups

/-- Slit rectangular domain $\Omega = (0, 1)^2 \setminus \Gamma_c$ with crack
$\Gamma_c = \{(x, y) : 0.5 \le x \le 1, y = 0.5\}$ (Figure 1, Section 6.1). Note that a slit domain
is open, bounded, and connected, though not Lipschitz along the two-sided interior crack. -/
def slitPlateSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} \ {x | (1 / 2 : ℝ) ≤ x 0 ∧ x 1 = 1 / 2}

theorem isOpen_slitPlateSet : IsOpen slitPlateSet := by
  have hc (i : Fin 2) : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hbox : IsOpen {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} :=
    (isOpen_lt continuous_const (hc 0)).inter
      ((isOpen_lt (hc 0) continuous_const).inter
        ((isOpen_lt continuous_const (hc 1)).inter (isOpen_lt (hc 1) continuous_const)))
  have hcrack : IsClosed {x : EuclideanSpace ℝ (Fin 2) | (1 / 2 : ℝ) ≤ x 0 ∧ x 1 = 1 / 2} :=
    (isClosed_le continuous_const (hc 0)).inter (isClosed_eq (hc 1) continuous_const)
  exact hbox.sdiff hcrack

/-- Open set carrier for the Section 6.1 single-edge-cracked unit square domain $\Omega$. -/
def slitPlateDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨slitPlateSet, isOpen_slitPlateSet⟩

theorem mem_slitPlateDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ slitPlateDomain ↔
      (0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1) ∧ ¬ ((1 / 2 : ℝ) ≤ x 0 ∧ x 1 = 1 / 2) :=
  Iff.rfl

theorem isBounded_slitPlateDomain :
    Bornology.IsBounded (slitPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  (FiniteElement.isBounded_openBox (0 : Fin 2 → ℝ) 1).subset fun _ hx ↦
    FiniteElement.mem_openBox_iff.mpr fun i ↦ by
      fin_cases i <;> [exact ⟨hx.1.1, hx.1.2.1⟩; exact ⟨hx.1.2.2.1, hx.1.2.2.2⟩]

theorem isConnected_slitPlateDomain :
    IsConnected (slitPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  let uL := (FiniteElement.openBox ![0, 0] ![1 / 2, 1] : Set (EuclideanSpace ℝ (Fin 2)))
  let uB := (FiniteElement.openBox ![0, 0] ![1, 1 / 2] : Set (EuclideanSpace ℝ (Fin 2)))
  let uT := (FiniteElement.openBox ![0, 1 / 2] ![1, 1] : Set (EuclideanSpace ℝ (Fin 2)))
  have hunion : (slitPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) = (uL ∪ uB) ∪ uT := by
    ext x; rw [SetLike.mem_coe, mem_slitPlateDomain_iff]
    dsimp only [uL, uB, uT]
    simp only [Set.mem_union, SetLike.mem_coe, FiniteElement.mem_openBox_iff, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · rintro ⟨⟨hx0, hx01, hx1, hx11⟩, hnc⟩
      rcases lt_trichotomy (x 1) (1 / 2) with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨⟨hx0, hx01⟩, ⟨hx1, hlt⟩⟩)
      · exact Or.inl (Or.inl ⟨⟨hx0, not_le.mp fun hle ↦ hnc ⟨hle, heq⟩⟩, ⟨hx1, hx11⟩⟩)
      · exact Or.inr ⟨⟨hx0, hx01⟩, ⟨hgt, hx11⟩⟩
    · rintro ((⟨⟨h0, h0h⟩, ⟨h1, h11⟩⟩ | ⟨⟨h0, h01⟩, ⟨h1, h1h⟩⟩) | ⟨⟨h0, h01⟩, ⟨h1h, h11⟩⟩)
      · exact ⟨⟨h0, by linarith, h1, h11⟩, fun hc ↦ by linarith [hc.1]⟩
      · exact ⟨⟨h0, h01, h1, by linarith⟩, fun hc ↦ by linarith [hc.2]⟩
      · exact ⟨⟨h0, h01, by linarith, h11⟩, fun hc ↦ by linarith [hc.2]⟩
  have hL : IsPreconnected uL := (FiniteElement.convex_openBox _ _).isPreconnected
  have hB : IsPreconnected uB := (FiniteElement.convex_openBox _ _).isPreconnected
  have hT : IsPreconnected uT := (FiniteElement.convex_openBox _ _).isPreconnected
  have hpB : (!₂[1 / 4, 1 / 4] : EuclideanSpace ℝ (Fin 2)) ∈ uL ∩ uB := by
    dsimp only [uL, uB]
    simp only [Set.mem_inter_iff, SetLike.mem_coe, FiniteElement.mem_openBox_iff,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hpT : (!₂[1 / 4, 3 / 4] : EuclideanSpace ℝ (Fin 2)) ∈ (uL ∪ uB) ∩ uT := by
    dsimp only [uL, uB, uT]
    simp only [Set.mem_inter_iff, Set.mem_union, SetLike.mem_coe, FiniteElement.mem_openBox_iff,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  rw [hunion]
  exact ⟨⟨!₂[1 / 4, 1 / 4], Or.inl (Or.inl hpB.1)⟩,
    (hL.union' ⟨_, hpB⟩ hB).union' ⟨_, hpT⟩ hT⟩

/-- Bottom boundary $\Gamma_1 = [0,1] \times \{0\}$ (`u_y = 0`, `θ = θ₀`). -/
def gamma1Bottom : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0}

/-- Right boundary $\Gamma_2 = \{1\} \times [0,1]$ (traction-free, insulated). -/
def gamma2Right : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}

/-- Top boundary $\Gamma_3 = [0,1] \times \{1\}$ (`u = (0, d)`, insulated). -/
def gamma3Top : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 1}

/-- Left boundary $\Gamma_4 = \{0\} \times [0,1]$ (traction-free, insulated). -/
def gamma4Left : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}

/-- Horizontal edge crack $\Gamma_c = [0.5, 1] \times \{0.5\}$ (traction-free). -/
def gammaCrack : Set (EuclideanSpace ℝ (Fin 2)) := {x | (1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 1 / 2}

theorem closure_slitPlateDomain :
    closure (slitPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
  have hc (i : Fin 2) : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hBcl : IsClosed B :=
    (isClosed_le continuous_const (hc 0)).inter
      ((isClosed_le (hc 0) continuous_const).inter
        ((isClosed_le continuous_const (hc 1)).inter (isClosed_le (hc 1) continuous_const)))
  refine le_antisymm (hBcl.closure_subset_iff.mpr fun x hx ↦
    ⟨hx.1.1.le, hx.1.2.1.le, hx.1.2.2.1.le, hx.1.2.2.2.le⟩) ?_
  intro x ⟨hx0_ge, hx0_le, hx1_ge, hx1_le⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := min (1 / 8) (ε / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le : t ≤ 1 / 8 := min_le_left _ _
  have ht_eps : t ≤ ε / 4 := min_le_right _ _
  let y0 : ℝ := if x 0 ≤ 1 / 2 then x 0 + t else x 0 - t
  let y1 : ℝ :=
    if x 1 < 1 / 2 then (x 1 + min (1 / 2) (x 1 + t)) / 2
    else if x 1 = 1 / 2 then 1 / 2 + t
    else (max (1 / 2) (x 1 - t) + x 1) / 2
  let y : EuclideanSpace ℝ (Fin 2) := !₂[y0, y1]
  have hy0_mem : 0 < y 0 ∧ y 0 < 1 ∧ |x 0 - y 0| ≤ t := by
    change 0 < y0 ∧ y0 < 1 ∧ |x 0 - y0| ≤ t
    dsimp only [y0]; split_ifs with h
    · exact ⟨by linarith, by linarith, by rw [show x 0 - (x 0 + t) = -t by ring, abs_neg,
        abs_of_pos ht_pos]⟩
    · exact ⟨by linarith, by linarith, by rw [show x 0 - (x 0 - t) = t by ring,
        abs_of_pos ht_pos]⟩
  have hy1_mem : 0 < y 1 ∧ y 1 < 1 ∧ y 1 ≠ 1 / 2 ∧ |x 1 - y 1| ≤ t := by
    change 0 < y1 ∧ y1 < 1 ∧ y1 ≠ 1 / 2 ∧ |x 1 - y1| ≤ t
    dsimp only [y1]; split_ifs with h1 h2
    · have hs1 : x 1 < min (1 / 2) (x 1 + t) := lt_min h1 (by linarith)
      have hs2 : min (1 / 2) (x 1 + t) ≤ 1 / 2 := min_le_left _ _
      have hs3 : min (1 / 2) (x 1 + t) ≤ x 1 + t := min_le_right _ _
      refine ⟨by linarith, by linarith, by linarith, ?_⟩
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    · refine ⟨by linarith, by linarith, by linarith, ?_⟩
      rw [show x 1 - (1 / 2 + t) = -t by linarith, abs_neg, abs_of_pos ht_pos]
    · have hgt : 1 / 2 < x 1 := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      have hs1 : 1 / 2 ≤ max (1 / 2) (x 1 - t) := le_max_left _ _
      have hs2 : max (1 / 2) (x 1 - t) < x 1 := max_lt hgt (by linarith)
      have hs3 : x 1 - t ≤ max (1 / 2) (x 1 - t) := le_max_right _ _
      refine ⟨by linarith, by linarith, by linarith, ?_⟩
      rw [abs_of_pos (by linarith)]; linarith
  refine ⟨y, ?_, ?_⟩
  · exact ⟨⟨hy0_mem.1, hy0_mem.2.1, hy1_mem.1, hy1_mem.2.1⟩, fun hc ↦ hy1_mem.2.2.1 hc.2⟩
  · rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ‖(x - y) 0‖ ^ 2 ≤ t ^ 2 := by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      exact sq_le_sq' (abs_le.mp hy0_mem.2.2).1 (abs_le.mp hy0_mem.2.2).2
    have h1 : ‖(x - y) 1‖ ^ 2 ≤ t ^ 2 := by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      exact sq_le_sq' (abs_le.mp hy1_mem.2.2.2).1 (abs_le.mp hy1_mem.2.2.2).2
    have hsq : ‖(x - y) 0‖ ^ 2 + ‖(x - y) 1‖ ^ 2 < ε ^ 2 := by nlinarith
    calc √(‖(x - y) 0‖ ^ 2 + ‖(x - y) 1‖ ^ 2) < √(ε ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
      _ = ε := Real.sqrt_sq hε.le

theorem frontier_slitPlateDomain :
    frontier (slitPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) =
      gamma1Bottom ∪ gamma2Right ∪ gamma3Top ∪ gamma4Left ∪ gammaCrack := by
  rw [frontier, slitPlateDomain.isOpen.interior_eq, closure_slitPlateDomain]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, SetLike.mem_coe, mem_slitPlateDomain_iff,
    Set.mem_union, gamma1Bottom, gamma2Right, gamma3Top, gamma4Left, gammaCrack]
  constructor
  · rintro ⟨⟨hx0, hx01, hx1, hx11⟩, hnot⟩
    by_cases hA : 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1
    · have hc : (1 / 2 : ℝ) ≤ x 0 ∧ x 1 = 1 / 2 := by by_contra hnc; exact hnot ⟨hA, hnc⟩
      exact Or.inr ⟨hc.1, hx01, hc.2⟩
    · rcases le_iff_eq_or_lt.mp hx0 with h0e | h0p
      · exact Or.inl (Or.inr ⟨h0e.symm, hx1, hx11⟩)
      · rcases le_iff_eq_or_lt.mp hx01 with h0m | h0m
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h0m, hx1, hx11⟩)))
        · rcases le_iff_eq_or_lt.mp hx1 with h1e | h1p
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hx0, hx01, h1e.symm⟩)))
          · rcases le_iff_eq_or_lt.mp hx11 with h1m | h1m
            · exact Or.inl (Or.inl (Or.inr ⟨hx0, hx01, h1m⟩))
            · exact absurd ⟨h0p, h0m, h1p, h1m⟩ hA
  · rintro ((((⟨h0, h01, h1⟩ | ⟨h0, h1, h11⟩) | ⟨h0, h01, h1⟩) | ⟨h0, h1, h11⟩) | ⟨hc, h01, h1⟩)
    · exact ⟨⟨h0, h01, by linarith, by linarith⟩, fun h ↦ by linarith [h.1.2.2.1]⟩
    · exact ⟨⟨by linarith, by linarith, h1, h11⟩, fun h ↦ by linarith [h.1.2.1]⟩
    · exact ⟨⟨h0, h01, by linarith, by linarith⟩, fun h ↦ by linarith [h.1.2.2.2]⟩
    · exact ⟨⟨by linarith, by linarith, h1, h11⟩, fun h ↦ by linarith [h.1.1]⟩
    · exact ⟨⟨by linarith, h01, by linarith, by linarith⟩, fun h ↦ h.2 ⟨hc, h1⟩⟩

/-- Boundary conditions and pointwise regularity/admissibility of the Section 6.1 edge-cracked
benchmark plate: positive $k, a$, $b \ge 0$, SPD $\mathbb{E}$, unit $\mathbf{m}$; domain-within
continuity and Dirichlet values on $\Gamma_3$ ($\mathbf{u} = (0, d)$) and $\Gamma_1$ ($u_y = 0$,
$\theta = \theta_0$); differentiability, sub-critical strain
$b\|\mathbb{E}^{1/2}[\boldsymbol{\epsilon}(\mathbf{u})]\| < 1$, and zero traction on
$\Gamma_c \cup \Gamma_2 \cup \Gamma_4$; and differentiability with insulated thermal flux on
$\Gamma_2 \cup \Gamma_3 \cup \Gamma_4$. -/
def IsSec6PlateBC (d θ₀ k a b lam μ γ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (0 < k ∧ 0 < a ∧ 0 ≤ b ∧ IsElasticitySPD μ lam γ ∧ ‖m‖ = 1) ∧
  (∀ x ∈ gamma3Top,
    ContinuousWithinAt u (slitPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) x ∧
    u x = !₂[0, d]) ∧
  (∀ x ∈ gamma1Bottom,
    ContinuousWithinAt u (slitPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) x ∧
    u x 1 = 0 ∧
    ContinuousWithinAt θ (slitPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) x ∧
    θ x = θ₀) ∧
  (∀ x ∈ gammaCrack ∪ gamma2Right ∪ gamma4Left,
    DifferentiableAt ℝ u x ∧
    b * ‖elasticitySqrt μ lam γ m (infinitesimalStrainTensor (fderivMatrix u x))‖ < 1 ∧
    WithLp.toLp 2 (Matrix.mulVec (stressInverse a b μ lam γ m
      (infinitesimalStrainTensor (fderivMatrix u x)) : Matrix (Fin 2) (Fin 2) ℝ)
      (n x).ofLp) = 0) ∧
  (∀ x ∈ gamma2Right ∪ gamma3Top ∪ gamma4Left,
    DifferentiableAt ℝ θ x ∧ ⟪n x, k • classicalGrad θ x⟫_ℝ = 0)

/-- Unit fiber direction parallel to the crack (along the $x$-axis): $\mathbf{e}_1 = (1, 0)^T$. -/
def fiberParallelVec : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

/-- Unit fiber direction orthogonal to the crack (along the $y$-axis): $\mathbf{e}_2 = (0, 1)^T$. -/
def fiberOrthogVec : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]

theorem norm_fiberParallelVec : ‖fiberParallelVec‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [fiberParallelVec]

theorem norm_fiberOrthogVec : ‖fiberOrthogVec‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [fiberOrthogVec]

@[simp] theorem inner_fiberParallelVec_fiberOrthogVec :
    ⟪fiberParallelVec, fiberOrthogVec⟫_ℝ = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    fiberParallelVec, fiberOrthogVec]

/-- Structural tensor $\mathbf{M} = \mathbf{e}_1 \otimes \mathbf{e}_1$ for fibers parallel to the
crack (Sec 6.2). -/
def fiberParallelStruct : Sym2Mat := structTensor fiberParallelVec

/-- Structural tensor $\mathbf{M} = \mathbf{e}_2 \otimes \mathbf{e}_2$ for fibers orthogonal to
the crack (Sec 6.3). -/
def fiberOrthogStruct : Sym2Mat := structTensor fiberOrthogVec

theorem fiberParallelStruct_add_fiberOrthogStruct :
    fiberParallelStruct + fiberOrthogStruct = symEye := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fiberParallelStruct, fiberOrthogStruct, fiberParallelVec, fiberOrthogVec,
      Submodule.coe_add, coe_symEye]

/-- Constant bottom-boundary thermal load $\theta = 100$ (Sec 6.2.1, Sec 6.3.1). -/
def uniformTempLoad : ℝ := 100

/-- Parabolic bottom-boundary thermal gradient $\theta(x) = 400 x (1 - x)$ (Sec 6.2.2). -/
def parabolicTempLoad (x : ℝ) : ℝ := 400 * x * (1 - x)

theorem parabolicTempLoad_def (x : ℝ) : parabolicTempLoad x = 400 * x * (1 - x) := by
  rw [parabolicTempLoad]

theorem parabolicTempLoad_endpoints_and_max :
    parabolicTempLoad 0 = 0 ∧ parabolicTempLoad 1 = 0 ∧ parabolicTempLoad (1 / 2) = 100 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ parabolicTempLoad x ∧ parabolicTempLoad x ≤ 100 := by
  refine ⟨by norm_num [parabolicTempLoad_def], by norm_num [parabolicTempLoad_def],
    by norm_num [parabolicTempLoad_def], fun x hx ↦ ?_⟩
  rw [parabolicTempLoad_def]
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) hx.1) (sub_nonneg.mpr hx.2),
    by nlinarith [sq_nonneg (x - 1 / 2)]⟩

/-- Non-vacuity witness: on the 2D unit disk $\Omega = B(0, 1)$ with full Dirichlet boundary
$\Gamma_D = \partial\Omega$, transversely isotropic parameters $\mu = 1, \lambda = 1, \gamma = 1$,
and fiber direction `fiberParallelVec`, all hypotheses of `isCoercive_mixedThermalBilin` and
`isCoercive_picardBilin_of_admissible` (at the admissible zero iterate `u₀ = 0`) hold jointly. -/
theorem exists_coercive_thermal_and_picard_unitDisk :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (TauCeti.PDE.isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl
        zero_le_one one_pos 0).isBoundedLipschitzDomain
    let ΓD : Set (EuclideanSpace ℝ (Fin 2)) := frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    have hSPD : IsElasticitySPD 1 1 1 :=
      (isElasticitySPD_def 1 1 1).mpr ⟨one_pos, by norm_num, by norm_num⟩
    have hδ : ∃ δ : ℝ, δ < 1 ∧ 0 ≤ δ ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (1 : ℝ) * ‖elasticitySqrt 1 1 1 fiberParallelVec
            (symmStrainH1LpL Ω 0 x)‖ ≤ δ := by
      refine ⟨0, one_pos, le_rfl, ?_⟩
      rw [map_zero]
      have h0 : (0 : Lp Sym2Mat 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] 0 :=
        Lp.coeFn_zero Sym2Mat 2 _
      filter_upwards [h0] with x hx
      simp only [hx, Pi.zero_apply, map_zero, norm_zero, mul_zero, le_rfl]
    IsCoercive (mixedThermalBilin hLip ΓD 1) ∧
      IsCoercive (clampedPicardBilin hLip ΓD one_pos zero_le_one hSPD
        norm_fiberParallelVec 0 hδ) := by
  intro Ω hLip ΓD hSPD hδ
  have hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩
  have hΓpos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ΓD :=
    TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hLip
      ⟨0, Metric.mem_ball_self one_pos⟩
  exact ⟨isCoercive_mixedThermalBilin one_pos hLip hconn hΓpos,
    isCoercive_picardBilin_of_admissible hLip hconn isClosed_frontier.measurableSet
      Set.Subset.rfl hΓpos one_pos zero_le_one hSPD norm_fiberParallelVec 0 hδ⟩

private def sec6Phi (y : ℝ) : ℝ := -6 * y ^ 4 + 16 * y ^ 3 - 15 * y ^ 2 + 6 * y

private def sec6PhiDeriv (y : ℝ) : ℝ := 6 * (2 * y - 1) ^ 2 * (1 - y)

private def sec6PhiDeriv2 (y : ℝ) : ℝ := -6 * (2 * y - 1) * (6 * y - 5)

private def sec6G (d x₀ : ℝ) : ℝ := -(d / 4) * x₀ * (1 - x₀) * (1 - 2 * x₀)

private def sec6GDeriv (d x₀ : ℝ) : ℝ := -(d / 4) * (1 - 6 * x₀ + 6 * x₀ ^ 2)

private def sec6Disp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[sec6G (1 / 10) (x 0) * sec6PhiDeriv (x 1), (1 / 10 : ℝ) * sec6Phi (x 1)]

private def sec6Temp (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  100 * (1 - x 1 ^ 2 * (3 - 2 * x 1))

private def sec6Normal (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 then !₂[1, 0]
  else if x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 then !₂[-1, 0]
  else if 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 then !₂[0, -1]
  else !₂[0, 1]

private theorem sec6Normal_norm (x : EuclideanSpace ℝ (Fin 2)) : ‖sec6Normal x‖ = 1 := by
  dsimp only [sec6Normal]
  split_ifs <;>
    · rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [Real.norm_eq_abs]

private theorem sec6Phi_hasDerivAt (y : ℝ) : HasDerivAt sec6Phi (sec6PhiDeriv y) y := by
  have h4 : HasDerivAt (fun t : ℝ ↦ -6 * t ^ 4) (-6 * (4 * y ^ 3)) y := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 4 y).const_mul (-6 : ℝ)
  have h3 : HasDerivAt (fun t : ℝ ↦ 16 * t ^ 3) (16 * (3 * y ^ 2)) y := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 3 y).const_mul (16 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ 15 * t ^ 2) (15 * (2 * y)) y := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 2 y).const_mul (15 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ ↦ 6 * t) (6 * 1) y := (hasDerivAt_id y).const_mul 6
  refine (((h4.add h3).sub h2).add h1).congr_deriv ?_
  dsimp only [sec6PhiDeriv]; ring

private theorem sec6PhiDeriv_hasDerivAt (y : ℝ) :
    HasDerivAt sec6PhiDeriv (sec6PhiDeriv2 y) y := by
  have heq : sec6PhiDeriv = fun t : ℝ ↦ -24 * t ^ 3 + 48 * t ^ 2 - 30 * t + 6 :=
    funext fun t ↦ by dsimp [sec6PhiDeriv]; ring
  rw [heq]
  have h3 := (hasDerivAt_pow 3 y).const_mul (-24 : ℝ)
  have h2 := (hasDerivAt_pow 2 y).const_mul (48 : ℝ)
  have h1 := (hasDerivAt_id y).const_mul (30 : ℝ)
  refine (((h3.add h2).sub h1).add (hasDerivAt_const y 6)).congr_deriv ?_
  dsimp only [sec6PhiDeriv2]; ring

private theorem sec6G_hasDerivAt (d x₀ : ℝ) :
    HasDerivAt (sec6G d) (sec6GDeriv d x₀) x₀ := by
  have heq : sec6G d = fun t : ℝ ↦ -(d / 4) * (t - 3 * t ^ 2 + 2 * t ^ 3) :=
    funext fun t ↦ by dsimp [sec6G]; ring
  rw [heq]
  have h1 := hasDerivAt_id x₀
  have h2 := (hasDerivAt_pow 2 x₀).const_mul (3 : ℝ)
  have h3 := (hasDerivAt_pow 3 x₀).const_mul (2 : ℝ)
  refine (((h1.sub h2).add h3).const_mul (-(d / 4))).congr_deriv ?_
  dsimp only [sec6GDeriv]; ring

private theorem sec6Disp_eq_add_smul (x : EuclideanSpace ℝ (Fin 2)) :
    sec6Disp x =
      (sec6G (1 / 10) (x 0) * sec6PhiDeriv (x 1)) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        ((1 / 10 : ℝ) * sec6Phi (x 1)) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
  ext i; fin_cases i <;> simp [sec6Disp]

private theorem sec6Disp_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt sec6Disp
      (((sec6GDeriv (1 / 10) (x 0) * sec6PhiDeriv (x 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (sec6G (1 / 10) (x 0) * sec6PhiDeriv2 (x 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (((1 / 10 : ℝ) * sec6PhiDeriv (x 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))
      x := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hg : HasFDerivAt (fun y ↦ sec6G (1 / 10) (y 0))
      (sec6GDeriv (1 / 10) (x 0) • p₀) x := by
    simpa only [Function.comp_def, p₀, PiLp.proj_apply] using
      (sec6G_hasDerivAt (1 / 10) (x 0)).comp_hasFDerivAt x (p₀.hasFDerivAt (x := x))
  have hphi' : HasFDerivAt (fun y ↦ sec6PhiDeriv (y 1)) (sec6PhiDeriv2 (x 1) • p₁) x := by
    simpa only [Function.comp_def, p₁, PiLp.proj_apply] using
      (sec6PhiDeriv_hasDerivAt (x 1)).comp_hasFDerivAt x (p₁.hasFDerivAt (x := x))
  have hu0 : HasFDerivAt (fun y ↦ sec6G (1 / 10) (y 0) * sec6PhiDeriv (y 1))
      ((sec6GDeriv (1 / 10) (x 0) * sec6PhiDeriv (x 1)) • p₀ +
        (sec6G (1 / 10) (x 0) * sec6PhiDeriv2 (x 1)) • p₁) x := by
    refine (hg.mul hphi').congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hphi : HasFDerivAt (fun y ↦ (1 / 10 : ℝ) * sec6Phi (y 1))
      (((1 / 10 : ℝ) * sec6PhiDeriv (x 1)) • p₁) x := by
    have hbase : HasFDerivAt (fun y ↦ sec6Phi (y 1)) (sec6PhiDeriv (x 1) • p₁) x := by
      simpa only [Function.comp_def, p₁, PiLp.proj_apply] using
        (sec6Phi_hasDerivAt (x 1)).comp_hasFDerivAt x (p₁.hasFDerivAt (x := x))
    simpa only [smul_smul] using hbase.const_mul (1 / 10 : ℝ)
  have heq : sec6Disp = fun y ↦
      (sec6G (1 / 10) (y 0) * sec6PhiDeriv (y 1)) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        ((1 / 10 : ℝ) * sec6Phi (y 1)) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) :=
    funext sec6Disp_eq_add_smul
  rw [heq]
  exact (hu0.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add
    (hphi.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))

private theorem sec6Disp_fderivMatrix_apply (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    fderivMatrix sec6Disp x i j =
      if i = 0 then
        if j = 0 then sec6GDeriv (1 / 10) (x 0) * sec6PhiDeriv (x 1)
        else sec6G (1 / 10) (x 0) * sec6PhiDeriv2 (x 1)
      else
        if j = 0 then 0 else (1 / 10 : ℝ) * sec6PhiDeriv (x 1) := by
  rw [fderivMatrix_apply, (sec6Disp_hasFDerivAt x).fderiv]
  fin_cases i <;> fin_cases j <;>
    simp [ContinuousLinearMap.smulRight_apply, EuclideanSpace.single]

private theorem sec6Temp_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt sec6Temp
      ((-600 * x 1 * (1 - x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hd : HasDerivAt (fun y : ℝ ↦ 100 * (1 - y ^ 2 * (3 - 2 * y)))
      (-600 * x 1 * (1 - x 1)) (x 1) := by
    have heq : (fun y : ℝ ↦ 100 * (1 - y ^ 2 * (3 - 2 * y))) =
        fun y : ℝ ↦ 100 - 300 * y ^ 2 + 200 * y ^ 3 :=
      funext fun y ↦ by ring
    rw [heq]
    have h2 := (hasDerivAt_pow 2 (x 1)).const_mul (300 : ℝ)
    have h3 := (hasDerivAt_pow 3 (x 1)).const_mul (200 : ℝ)
    refine (((hasDerivAt_const (x 1) (100 : ℝ)).sub h2).add h3).congr_deriv ?_
    ring
  have hcomp : HasFDerivAt ((fun y : ℝ ↦ 100 * (1 - y ^ 2 * (3 - 2 * y))) ∘ ⇑p₁)
      ((-600 * x 1 * (1 - x 1)) • p₁) x :=
    hd.comp_hasFDerivAt x (p₁.hasFDerivAt (x := x))
  exact hcomp

private theorem sec6Temp_classicalGrad (x : EuclideanSpace ℝ (Fin 2)) :
    classicalGrad sec6Temp x = !₂[0, -600 * x 1 * (1 - x 1)] := by
  ext i
  rw [classicalGrad_apply, (sec6Temp_hasFDerivAt x).fderiv]
  fin_cases i <;> simp [EuclideanSpace.single]

private theorem sec6PhiDeriv_bounds {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ sec6PhiDeriv y ∧ sec6PhiDeriv y ≤ 6 := by
  dsimp only [sec6PhiDeriv]
  have hsq : (2 * y - 1) ^ 2 ≤ 1 := by nlinarith
  have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy1
  have h1y1 : 1 - y ≤ 1 := by linarith
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h1y,
    by nlinarith [sq_nonneg (2 * y - 1)]⟩

private theorem sec6Disp_crack_strain {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ gammaCrack) :
    infinitesimalStrainTensor (fderivMatrix sec6Disp x) = 0 := by
  have hx1 : x 1 = 1 / 2 := hx.2.2
  have hp1 : sec6PhiDeriv (x 1) = 0 := by dsimp [sec6PhiDeriv]; rw [hx1]; norm_num
  have hp2 : sec6PhiDeriv2 (x 1) = 0 := by dsimp [sec6PhiDeriv2]; rw [hx1]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [coe_infinitesimalStrainTensor, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul, ZeroMemClass.coe_zero, Matrix.zero_apply,
      sec6Disp_fderivMatrix_apply, hp1, hp2] <;>
    norm_num

private theorem sec6Disp_side_strain {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ gamma2Right ∪ gamma4Left) :
    infinitesimalStrainTensor (fderivMatrix sec6Disp x) =
      (-(1 / 40 : ℝ) * sec6PhiDeriv (x 1)) • tiBasis1 fiberParallelVec +
        ((1 / 10 : ℝ) * sec6PhiDeriv (x 1)) • tiBasis2 fiberParallelVec := by
  have hg : sec6G (1 / 10) (x 0) = 0 := by
    rcases hx with hx | hx <;> simp [sec6G, hx.1]
  have hg' : sec6GDeriv (1 / 10) (x 0) = -(1 / 40 : ℝ) := by
    rcases hx with hx | hx
    · norm_num [sec6GDeriv, hx.1]
    · norm_num [sec6GDeriv, hx.1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [coe_infinitesimalStrainTensor, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul, Submodule.coe_add, SetLike.val_smul,
      sec6Disp_fderivMatrix_apply, hg, hg', tiBasis1_def, tiBasis2_def,
      coe_structTensor_apply, fiberParallelVec] <;>
    norm_num <;> ring

private theorem sec6Disp_side_elasticityOp {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ gamma2Right ∪ gamma4Left) :
    elasticityOp 1 1 1 fiberParallelVec
        (infinitesimalStrainTensor (fderivMatrix sec6Disp x)) =
      ((11 / 40 : ℝ) * sec6PhiDeriv (x 1)) • tiBasis2 fiberParallelVec := by
  rw [sec6Disp_side_strain hx, map_add, map_smul, map_smul,
    elasticityOp_tiBasis1 1 1 1 norm_fiberParallelVec,
    elasticityOp_tiBasis2 1 1 1 norm_fiberParallelVec]
  norm_num
  module

private theorem sec6Disp_side_subcritical {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ gamma2Right ∪ gamma4Left) :
    (1 / 4 : ℝ) * ‖elasticitySqrt 1 1 1 fiberParallelVec
        (infinitesimalStrainTensor (fderivMatrix sec6Disp x))‖ < 1 := by
  have hspd : IsElasticitySPD 1 1 1 :=
    (isElasticitySPD_def 1 1 1).mpr ⟨one_pos, by norm_num, by norm_num⟩
  have hy : 0 ≤ x 1 ∧ x 1 ≤ 1 := by
    rcases hx with hx | hx
    · exact ⟨hx.2.1, hx.2.2⟩
    · exact ⟨hx.2.1, hx.2.2⟩
  have hbd := sec6PhiDeriv_bounds hy.1 hy.2
  have hsq : ((1 / 4 : ℝ) * ‖elasticitySqrt 1 1 1 fiberParallelVec
      (infinitesimalStrainTensor (fderivMatrix sec6Disp x))‖) ^ 2 =
      (11 / 6400 : ℝ) * sec6PhiDeriv (x 1) ^ 2 := by
    rw [mul_pow, norm_elasticitySqrt_sq hspd norm_fiberParallelVec,
      sec6Disp_side_elasticityOp hx, sec6Disp_side_strain hx,
      real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_tiBasis2_tiBasis1, inner_tiBasis2_tiBasis2 norm_fiberParallelVec]
    ring
  have hnn : 0 ≤ (1 / 4 : ℝ) * ‖elasticitySqrt 1 1 1 fiberParallelVec
      (infinitesimalStrainTensor (fderivMatrix sec6Disp x))‖ := by positivity
  have hsq_lt : ((1 / 4 : ℝ) * ‖elasticitySqrt 1 1 1 fiberParallelVec
      (infinitesimalStrainTensor (fderivMatrix sec6Disp x))‖) ^ 2 < 1 := by
    rw [hsq]
    nlinarith [hbd.1, hbd.2]
  nlinarith

private theorem sec6Disp_side_traction {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ gamma2Right ∪ gamma4Left) :
    WithLp.toLp 2 (Matrix.mulVec (stressInverse 2 (1 / 4) 1 1 1 fiberParallelVec
      (infinitesimalStrainTensor (fderivMatrix sec6Disp x)) : Matrix (Fin 2) (Fin 2) ℝ)
      (sec6Normal x).ofLp) = 0 := by
  rw [stressInverse_def, sec6Disp_side_elasticityOp hx, smul_smul]
  have hn1 : (sec6Normal x) 1 = 0 := by
    dsimp only [sec6Normal]
    rcases hx with hx | hx
    · have hc : x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := hx
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]; rfl
    · have hnot : ¬ (x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) := fun h2 ↦ by
        have h0 : (0 : ℝ) = 1 := hx.1.symm.trans h2.1
        norm_num at h0
      have hc : x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := hx
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
        ite_eq_left_iff.mpr fun h ↦ absurd hc h]; rfl
  have h00 : (tiBasis2 fiberParallelVec : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by
    simp [tiBasis2_def, fiberParallelVec]
  have h10 : (tiBasis2 fiberParallelVec : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
    simp [tiBasis2_def, fiberParallelVec]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hn1, h00, h10]

/-- Non-vacuity and nontriviality witness for `IsSec6PlateBC` on `slitPlateDomain`: smooth
polynomial displacement $\mathbf{u}$ and non-constant polynomial temperature $\theta$ with unit
outward normal $\mathbf{n}$ and genuinely nonzero Section 6.1 parameters ($d = 1/10$,
$\theta_0 = 100$, $k = 1$, $a = 2$, $b = 1/4$, $\lambda = \mu = \gamma = 1$,
$\mathbf{m} = \mathbf{e}_1$). -/
theorem exists_nontrivial_sec6PlateBC_slitPlateDomain :
    let n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      if x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 then !₂[1, 0]
      else if x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 then !₂[-1, 0]
      else if 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 then !₂[0, -1]
      else !₂[0, 1]
    let sec6PolyPhi : ℝ → ℝ := fun y ↦ -6 * y ^ 4 + 16 * y ^ 3 - 15 * y ^ 2 + 6 * y
    let sec6PolyPhiDeriv : ℝ → ℝ := fun y ↦ 6 * (2 * y - 1) ^ 2 * (1 - y)
    let sec6PolyG : ℝ → ℝ → ℝ := fun d x₀ ↦ -(d / 4) * x₀ * (1 - x₀) * (1 - 2 * x₀)
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      !₂[sec6PolyG (1 / 10) (x 0) * sec6PolyPhiDeriv (x 1), (1 / 10 : ℝ) * sec6PolyPhi (x 1)]
    let θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      100 * (1 - x 1 ^ 2 * (3 - 2 * x 1))
    IsSec6PlateBC (1 / 10) 100 1 2 (1 / 4) 1 1 1 fiberParallelVec u θ n ∧
      (∀ x, ‖n x‖ = 1) ∧
      (!₂[1 / 2, 1] : EuclideanSpace ℝ (Fin 2)) ∈ gamma3Top ∧
      u !₂[1 / 2, 1] ≠ 0 ∧
      (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ gamma1Bottom ∧
      θ !₂[1 / 2, 0] = 100 ∧
      θ !₂[1 / 2, 0] ≠ θ !₂[1 / 2, 1] := by
  intro n sec6PolyPhi sec6PolyPhiDeriv sec6PolyG u θ
  have hn_eq : n = sec6Normal := rfl
  have hu_eq : u = sec6Disp := rfl
  have hθ_eq : θ = sec6Temp := rfl
  rw [hn_eq, hu_eq, hθ_eq]
  have hSPD : IsElasticitySPD 1 1 1 :=
    (isElasticitySPD_def 1 1 1).mpr ⟨one_pos, by norm_num, by norm_num⟩
  refine ⟨⟨⟨one_pos, by norm_num, by norm_num, hSPD, norm_fiberParallelVec⟩,
      fun x hx ↦ ⟨(sec6Disp_hasFDerivAt x).continuousAt.continuousWithinAt, ?_⟩,
      fun x hx ↦ ⟨(sec6Disp_hasFDerivAt x).continuousAt.continuousWithinAt, ?_,
        (sec6Temp_hasFDerivAt x).continuousAt.continuousWithinAt, ?_⟩,
      fun x hx ↦ ⟨(sec6Disp_hasFDerivAt x).differentiableAt, ?_, ?_⟩,
      fun x hx ↦ ⟨(sec6Temp_hasFDerivAt x).differentiableAt, ?_⟩⟩,
    sec6Normal_norm, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · dsimp only [sec6Disp, sec6PhiDeriv]
      simp [hx.2.2]
    · dsimp only [sec6Disp, sec6Phi]
      simp [hx.2.2]; norm_num
  · dsimp only [sec6Disp, sec6Phi]
    simp [hx.2.2]
  · dsimp only [sec6Temp]
    simp [hx.2.2]
  · rcases hx with (hx | hx) | hx
    · rw [sec6Disp_crack_strain hx]; norm_num [map_zero]
    · exact sec6Disp_side_subcritical (Or.inl hx)
    · exact sec6Disp_side_subcritical (Or.inr hx)
  · rcases hx with (hx | hx) | hx
    · simp [sec6Disp_crack_strain hx, stressInverse_zero]
    · exact sec6Disp_side_traction (Or.inl hx)
    · exact sec6Disp_side_traction (Or.inr hx)
  · rw [sec6Temp_classicalGrad]
    rcases hx with (hx | hx) | hx
    · have hc : x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := hx
      have hn0 : sec6Normal x = !₂[1, 0] := by
        dsimp only [sec6Normal]; exact ite_eq_left_iff.mpr fun h ↦ absurd hc h
      rw [hn0]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    · simp [hx.2.2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    · have hnot : ¬ (x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) := fun h2 ↦ by
        have h0 : (0 : ℝ) = 1 := hx.1.symm.trans h2.1
        norm_num at h0
      have hc : x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := hx
      have hn0 : sec6Normal x = !₂[-1, 0] := by
        dsimp only [sec6Normal]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
          ite_eq_left_iff.mpr fun h ↦ absurd hc h]
      rw [hn0]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  · refine ⟨by norm_num, by norm_num, rfl⟩
  · intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    dsimp only [sec6Disp, sec6Phi] at h1
    norm_num at h1
  · refine ⟨by norm_num, by norm_num, rfl⟩
  · dsimp only [sec6Temp]; norm_num
  · dsimp only [sec6Temp]; norm_num

end NumericalSetups

end Papers.arxiv_2510_05704
