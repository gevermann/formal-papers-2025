module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Katić, Darko Milinković,
   "Shadowing property on hyperspace of continua induced by Morse gradient system",
   arXiv:2503.09745v3, https://arxiv.org/abs/2503.09745v3, DOI:
   https://doi.org/10.1016/j.topol.2025.109693. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Papers.arxiv_2503_09745.MorseFlow
public import Papers.arxiv_2503_09745.SubcontinuumMetric
public import TauCeti.Geometry.Manifold.Morse.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import Papers.arxiv_2503_09745.DimOneNonShadowing
import Papers.arxiv_2503_09745.HigherDimTrajectories
import Papers.arxiv_2503_09745.TwoTrajectoryNonShadowing
import TauCeti.Geometry.Sphere.Connected

/-!
# Main Non-Shadowing Theorem for Morse Gradient Systems

This module combines the dimension-one case (`DimOneNonShadowing`), the higher-dimensional
connecting-trajectory existence lemma (`HigherDimTrajectories`), and the abstract two-trajectory
non-shadowing criterion (`TwoTrajectoryNonShadowing`) to establish the main theorem of
Jelena Katić and Darko Milinković, *"Shadowing property on hyperspace of continua induced by
Morse gradient system"* (`arXiv:2503.09745`, 2026).

Notice that the formalization proves the main theorem unconditionally on every closed connected
smooth Riemannian manifold `M` of dimension `≥ 1` and every Morse function `F : M → ℝ`, without
invoking the Morse–Smale condition `IsRiemannianMorseSmale` (strictly generalizing the paper's
theorem statement). The joint non-vacuity theorems at the bottom verify on the round unit
spheres `Sⁿ` (`n ≥ 1`, and specifically `S¹` and `S²`) with the height function
`TauCeti.sphereHeight` that all hypotheses of the paper—including `IsRiemannianMorseSmale`—are
jointly satisfied alongside the non-shadowing conclusion.

## Main declarations

- `Papers.arxiv_2503_09745.not_hasTwoSidedShadowing_negGradientFlow_timeOne`: Theorem 1
  (restated as Theorem 5, `arXiv:2503.09745`), showing that `C(φ¹)` does not have the two-sided
  shadowing property on `TopologicalSpace.Subcontinuum M`.
- `Papers.arxiv_2503_09745.sphere_sphereHeight_morseSmale_and_not_hasTwoSidedShadowing`,
  `Papers.arxiv_2503_09745.sphereOne_sphereHeight_witness`,
  `Papers.arxiv_2503_09745.sphereTwo_sphereHeight_witness`: joint non-vacuity witnesses on the
  round spheres `Sⁿ` (`n ≥ 1`), `S¹`, and `S²`.

## Source correspondence

Corresponds to `katic-milinkovic-2nd-revision.tex`:
- Section 1 (Theorem 1) and Section 3 (Theorem 5):
  `not_hasTwoSidedShadowing_negGradientFlow_timeOne`.
-/

public section

namespace Papers.arxiv_2503_09745

open Bundle Metric Set Topology
open scoped ContDiff Manifold

section MainResult

/-- On any closed connected boundaryless smooth manifold `M` of positive dimension
(`1 ≤ Module.finrank ℝ E`) equipped with a compatible metric and a `C¹` Riemannian metric, for
every smooth Morse function `F : M → ℝ`, the induced homeomorphism `C(φ¹)` of the time-one map
of the negative gradient flow on `TopologicalSpace.Subcontinuum M` does not have the two-sided
shadowing property. -/
theorem not_hasTwoSidedShadowing_negGradientFlow_timeOne
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hE : 1 ≤ Module.finrank ℝ E) {F : M → ℝ} (hF : TauCeti.IsMorse I F) :
    ¬ Dynamics.HasTwoSidedShadowing
      (TopologicalSpace.Subcontinuum.mapHomeomorph
        (negGradientFlow_timeOne I (hF.contMDiff.of_le (by norm_cast)))) := by
  rcases eq_or_lt_of_le hE with hE1 | hE2
  · exact not_hasTwoSidedShadowing_negGradientFlow_timeOne_of_finrank_eq_one I hE1.symm hF
  · have hF2 : ContMDiff I 𝓘(ℝ) 2 F := hF.contMDiff.of_le (by norm_cast)
    obtain ⟨p, q, γ₁, γ₂, hp, hq, _, _, _, hγ₁, hγ₂, hstep₁, hstep₂, hbot₁, htop₁, hbot₂, htop₂,
      hanti₁, hanti₂, hdisj⟩ := exists_two_connecting_trajectories_of_isMorse I hE2 hF
    refine not_hasTwoSidedShadowing_of_two_connecting_trajectories
      (negGradientFlow_timeOne I hF2) hF2.continuous
      (negGradientFlow_timeOne_fixed_of_mem_criticalPoints hF2 hp)
      (negGradientFlow_timeOne_fixed_of_mem_criticalPoints hF2 hq)
      (fun x ↦ ?_) hγ₁ hγ₂ hstep₁ hstep₂ hbot₁ htop₁ hbot₂ htop₂ hanti₁ hanti₂ hdisj
    rw [negGradientFlow_timeOne_apply]
    simpa only [Flow.map_zero_apply] using antitone_comp_negGradientFlow hF2 x zero_le_one

end MainResult

section SphereWitnesses

local instance sphereCompactSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : CompactSpace (Metric.sphere (0 : E) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)

local instance sphereIsContMDiffRiemannianBundle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] :
    IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun x : Metric.sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
  IsContMDiffRiemannianBundle.of_le le_top

/-- On the round unit sphere `Sⁿ` (`n ≥ 1`) with the height function `TauCeti.sphereHeight v`,
`TauCeti.IsMorse`, the Riemannian Morse–Smale condition `IsRiemannianMorseSmale`, and failure of
two-sided shadowing for `C(φ¹)` hold jointly. -/
theorem sphere_sphereHeight_morseSmale_and_not_hasTwoSidedShadowing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] (hn : 1 ≤ n)
    (v : Metric.sphere (0 : E) 1) :
    ∃ hF2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (TauCeti.sphereHeight v),
      TauCeti.IsMorse (𝓡 n) (TauCeti.sphereHeight v) ∧
        IsRiemannianMorseSmale (𝓡 n) hF2 ∧
        ¬ Dynamics.HasTwoSidedShadowing
          (TopologicalSpace.Subcontinuum.mapHomeomorph (negGradientFlow_timeOne (𝓡 n) hF2)) := by
  let _ : ConnectedSpace (Metric.sphere (0 : E) 1) :=
    Subtype.connectedSpace (TauCeti.isConnected_sphere_of_one_le hn)
  have hF := TauCeti.isMorse_sphereHeight (n := n) v
  refine ⟨hF.contMDiff.of_le (by norm_cast), hF,
    isRiemannianMorseSmale_of_extremal_indices hF fun x hx ↦ ?_,
    not_hasTwoSidedShadowing_negGradientFlow_timeOne (𝓡 n) (by simpa) hF⟩
  rw [TauCeti.criticalPoints_sphereHeight] at hx
  rcases hx with rfl | rfl
  · right
    rw [TauCeti.manifoldMorseIndex_sphereHeight_self, finrank_euclideanSpace_fin]
  · left
    exact TauCeti.manifoldMorseIndex_sphereHeight_neg v

/-- Base point `(1, 0)` on the unit circle `S¹`. -/
def sphereOneBasePoint : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![1, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp⟩

local instance finrank_euclideanSpace_two_fact :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 1

/-- Concrete dimension-1 non-vacuity witness on the round circle `S¹` with the height function. -/
theorem sphereOne_sphereHeight_witness :
    ∃ hF2 : ContMDiff (𝓡 1) 𝓘(ℝ) 2 (TauCeti.sphereHeight sphereOneBasePoint),
      TauCeti.IsMorse (𝓡 1) (TauCeti.sphereHeight sphereOneBasePoint) ∧
        IsRiemannianMorseSmale (𝓡 1) hF2 ∧
        ¬ Dynamics.HasTwoSidedShadowing
          (TopologicalSpace.Subcontinuum.mapHomeomorph (negGradientFlow_timeOne (𝓡 1) hF2)) :=
  sphere_sphereHeight_morseSmale_and_not_hasTwoSidedShadowing (n := 1) le_rfl sphereOneBasePoint

/-- Base point `(1, 0, 0)` on the unit 2-sphere `S²`. -/
def sphereTwoBasePoint : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![1, 0, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]⟩

local instance finrank_euclideanSpace_three_fact :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2

/-- Concrete dimension-2 non-vacuity witness on the round 2-sphere `S²` with the height
function. -/
theorem sphereTwo_sphereHeight_witness :
    ∃ hF2 : ContMDiff (𝓡 2) 𝓘(ℝ) 2 (TauCeti.sphereHeight sphereTwoBasePoint),
      TauCeti.IsMorse (𝓡 2) (TauCeti.sphereHeight sphereTwoBasePoint) ∧
        IsRiemannianMorseSmale (𝓡 2) hF2 ∧
        ¬ Dynamics.HasTwoSidedShadowing
          (TopologicalSpace.Subcontinuum.mapHomeomorph (negGradientFlow_timeOne (𝓡 2) hF2)) :=
  sphere_sphereHeight_morseSmale_and_not_hasTwoSidedShadowing (n := 2) (by decide)
    sphereTwoBasePoint

end SphereWitnesses

end Papers.arxiv_2503_09745
