module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.AsymptoticFluxConstraint
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Boundary-Flux Decay Limits

Formalization of the asymptotic decay rate corollaries (`SciPostversion2__1_.tex:411-413, 419,
510`) derived from `abs_sphereBoundaryWedgePairing_le`:

* `tendsto_sphereBoundaryWedgePairing_of_rpow_neg_two`,
* `tendsto_sphereBoundaryWedgePairing_of_rpow_neg_three_halves_eps`,
* `tendsto_sphereBoundaryWedgePairing_of_rpow_neg_two_eps_of_bounded`.
-/

public section

noncomputable section

open Bundle Manifold Metric Module Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2502_16151

section AsymptoticBoundaryFluxLimits

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]

private theorem cocompact_space3_eventually_norm_gt {P : Space3 → Prop}
    (hP : ∀ᶠ x in Filter.cocompact Space3, P x) : ∃ R₁ : ℝ, ∀ x : Space3, R₁ < ‖x‖ → P x :=
  let ⟨R₁, hR₁⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hP (0 : Space3)
  ⟨R₁, fun x hx ↦ hR₁ fun h ↦
    hx.not_ge ((dist_zero_right x).symm.trans_le (Metric.mem_closedBall.mp h))⟩

section
variable (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
  (E : TauCeti.SmoothForm 𝓘(ℝ, Space3) Space3 (AdjointLieFiber IG G) 2)
  (ξ : C^∞⟮𝓘(ℝ, Space3), Space3; 𝓘(ℝ, AdjointLieFiber IG G), AdjointLieFiber IG G⟯)

/-- **Strong `O(r⁻²)` electric decay**: if `‖E(x)‖ = O(‖x‖⁻²)` and `ξ(x) → 0` at infinity, then
`∫_{R S²} κ(E ∧ ξ) → 0` as `R → ∞` (`SciPostversion2__1_.tex:411-413`). -/
theorem tendsto_sphereBoundaryWedgePairing_of_rpow_neg_two
    (hE : ∃ C_E R₀ : ℝ, 0 < R₀ ∧ ∀ x : Space3, R₀ ≤ ‖x‖ → ‖E.1 x‖ ≤ C_E * ‖x‖ ^ (-2 : ℝ))
    (hξ : Filter.Tendsto ξ (Filter.cocompact Space3) (𝓝 0)) :
    Filter.Tendsto (sphereBoundaryWedgePairing κ E ξ) Filter.atTop (𝓝 0) := by
  obtain ⟨C_E, R₀, _, hE_b⟩ := hE; let C' := max C_E 1; rw [Metric.tendsto_atTop]; intro δ hδ
  have hC' : 0 < C' := zero_lt_one.trans_le (le_max_right _ _)
  let η := δ / (2 * (4 * Real.pi * (‖κ‖ + 1) * C')); have hη : 0 < η := by positivity
  obtain ⟨R₁, hR₁⟩ := cocompact_space3_eventually_norm_gt
    (hξ.eventually (Metric.ball_mem_nhds 0 hη))
  refine ⟨max R₀ (max (R₁ + 1) 1), fun R hR ↦ ?_⟩
  have hR' := (le_max_right R₀ _).trans hR; have hR₀ := (le_max_left R₀ _).trans hR
  have hR₁' : R₁ < R := by linarith [le_max_left (R₁ + 1) 1]
  have hRp : 0 < R := by linarith [le_max_right (R₁ + 1) 1]
  have hle := abs_sphereBoundaryWedgePairing_le κ E ξ hRp.le (B_E := C' * R ^ (-2 : ℝ))
    (by positivity) hη.le fun p ↦ by
      have hn := norm_smul_unitSphere R hRp.le p
      exact ⟨(hE_b _ (by rw [hn]; exact hR₀)).trans (by rw [hn]; gcongr; exact le_max_left _ _),
        (dist_zero_right (ξ (R • (p : Space3))) ▸ hR₁ _ (by rw [hn]; exact hR₁')).le⟩
  rw [Real.dist_eq, sub_zero]; refine hle.trans_lt (lt_of_le_of_lt ?_ (half_lt_self hδ))
  calc 4 * Real.pi * ‖κ‖ * (C' * R ^ (-2 : ℝ)) * η * R ^ 2
      = 4 * Real.pi * ‖κ‖ * C' * η * (R ^ (-2 : ℝ) * R ^ 2) := by ring
    _ ≤ 4 * Real.pi * (‖κ‖ + 1) * C' * η * 1 := by
        rw [Real.rpow_neg hRp.le, Real.rpow_two, inv_mul_cancel₀ (pow_ne_zero 2 hRp.ne')]
        gcongr; linarith
    _ = δ / 2 := by rw [mul_one]; dsimp [η]; field_simp [hC'.ne']

private theorem tendsto_sphereBoundaryWedgePairing_of_decay_bounds
    {α β ε C_E C_ξ R₀ R₁ : ℝ} (hε : 0 < ε) (hαβ : α + β + 2 = -ε)
    (hE : ∀ x : Space3, R₀ ≤ ‖x‖ → ‖E.1 x‖ ≤ C_E * ‖x‖ ^ α)
    (hξ : ∀ x : Space3, R₁ < ‖x‖ → ‖ξ x‖ ≤ C_ξ * ‖x‖ ^ β) :
    Filter.Tendsto (sphereBoundaryWedgePairing κ E ξ) Filter.atTop (𝓝 0) := by
  let C_E' := max C_E 0; let C_ξ' := max C_ξ 0; let K := 4 * Real.pi * ‖κ‖ * C_E' * C_ξ'
  refine squeeze_zero_norm' (Filter.eventually_ge_atTop (max R₀ (max (R₁ + 1) 1)) |>.mono
    fun R hR ↦ ?_) (by simpa only [mul_zero] using (tendsto_rpow_neg_atTop hε).const_mul K)
  have hR' := (le_max_right R₀ _).trans hR; have hR₀ := (le_max_left R₀ _).trans hR
  have hR₁ : R₁ < R := by linarith [le_max_left (R₁ + 1) 1]
  have hRp : 0 < R := by linarith [le_max_right (R₁ + 1) 1]
  refine (abs_sphereBoundaryWedgePairing_le κ E ξ hRp.le (B_E := C_E' * R ^ α)
    (B_ξ := C_ξ' * R ^ β) (by positivity) (by positivity) fun p ↦ by
      have hn := norm_smul_unitSphere R hRp.le p
      exact ⟨(hE _ (by rw [hn]; exact hR₀)).trans (by rw [hn]; gcongr; exact le_max_left _ _),
        (hξ _ (by rw [hn]; exact hR₁)).trans (by
          rw [hn]; gcongr; exact le_max_left _ _)⟩).trans_eq ?_
  rw [show 4 * Real.pi * ‖κ‖ * (C_E' * R ^ α) * (C_ξ' * R ^ β) * R ^ 2 =
      K * (R ^ α * R ^ β * R ^ 2) by dsimp [K]; ring,
    ← Real.rpow_natCast R 2, ← Real.rpow_add hRp, ← Real.rpow_add hRp,
    show α + β + ((2 : ℕ) : ℝ) = -ε by push_cast; linarith]

/-- **Square-integrable `O(r^{-3/2-ε})` electric decay with `O(r^{-1/2})` gauge decay**:
`∫_{R S²} κ(E ∧ ξ) → 0` as `R → ∞` (`SciPostversion2__1_.tex:411-413`). -/
theorem tendsto_sphereBoundaryWedgePairing_of_rpow_neg_three_halves_eps {ε : ℝ} (hε : 0 < ε)
    (hE : ∃ C_E R₀ : ℝ, 0 < R₀ ∧ ∀ x : Space3, R₀ ≤ ‖x‖ → ‖E.1 x‖ ≤ C_E * ‖x‖ ^ (-(3 : ℝ) / 2 - ε))
    (hξ : ∃ C_ξ R₁ : ℝ, 0 < R₁ ∧ ∀ x : Space3, R₁ ≤ ‖x‖ → ‖ξ x‖ ≤ C_ξ * ‖x‖ ^ (-(1 : ℝ) / 2)) :
    Filter.Tendsto (sphereBoundaryWedgePairing κ E ξ) Filter.atTop (𝓝 0) := by
  obtain ⟨C_E, R₀, _, hE'⟩ := hE; obtain ⟨C_ξ, R₁, _, hξ'⟩ := hξ
  exact tendsto_sphereBoundaryWedgePairing_of_decay_bounds κ E ξ
    (α := -(3 : ℝ) / 2 - ε) (β := -(1 : ℝ) / 2) hε (by ring) hE' fun x hx ↦ hξ' x hx.le

/-- **Stronger `O(r^{-2-ε})` decay with bounded gauge parameters**: `∫_{R S²} κ(E ∧ ξ) → 0`
as `R → ∞` without requiring `ξ → 0` (`SciPostversion2__1_.tex:419, 510`). -/
theorem tendsto_sphereBoundaryWedgePairing_of_rpow_neg_two_eps_of_bounded {ε : ℝ} (hε : 0 < ε)
    (hE : ∃ C_E R₀ : ℝ, 0 < R₀ ∧ ∀ x : Space3, R₀ ≤ ‖x‖ → ‖E.1 x‖ ≤ C_E * ‖x‖ ^ (-2 - ε))
    (hξ : ∃ B : ℝ, ∀ᶠ x in Filter.cocompact Space3, ‖ξ x‖ ≤ B) :
    Filter.Tendsto (sphereBoundaryWedgePairing κ E ξ) Filter.atTop (𝓝 0) := by
  obtain ⟨C_E, R₀, _, hE'⟩ := hE; obtain ⟨B, hB⟩ := hξ
  obtain ⟨R₁, hR₁⟩ := cocompact_space3_eventually_norm_gt hB
  exact tendsto_sphereBoundaryWedgePairing_of_decay_bounds κ E ξ (α := -2 - ε) (β := 0)
    hε (by ring) hE' fun x hx ↦ by simpa only [Real.rpow_zero, mul_one] using hR₁ x hx
end

end AsymptoticBoundaryFluxLimits

end Papers.arxiv_2502_16151
