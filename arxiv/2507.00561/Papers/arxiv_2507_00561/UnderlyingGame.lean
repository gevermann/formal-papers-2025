module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00561.Prelims
public import Papers.arxiv_2507_00561.CutOperatorNorm

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.AEMeasurableSequence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Underlying Network and Graphon Games: Existence, Continuity, and Convergence

This module formalizes Section 2 (`sec:underlying-game`, excluding the sampled-graph convergence
Theorem 2.20) and its Section 5 proofs (`sec:underlying-game-proofs`) from Neuman and Tuschmann,
*Stochastic Graphon Games with Interventions* (`arXiv:2507.00561`), entirely under standard Lean
axioms without `sorry`:

1. **Finite-to-continuum correspondence and Hilbert variational sensitivity (`prop:correspondence`,
   `lemma:VI`)**: `prop_correspondence` and `lemma_vi`.
2. **Pointwise best response, measurable action sets, and best-response operator
   (`lemma:B_theta`)**: `pointwiseBestResp`, `norm_pointwiseBestResp_sub_le`,
   `MeasurableActionSets`, `aestronglyMeasurable_pointwiseBestResp_const`,
   `aestronglyMeasurable_pointwiseBestResp_step`,
   `aestronglyMeasurable_pointwiseBestResp_of_measurableActionSets`, `bestResponseOp`,
   `lemma_B_theta`, and `counterexample_nonmeasurable_heterogeneous_actionSets`.
3. **Nash equilibrium existence and uniqueness (`thm:NE`, `cor:NE-network`)**:
   `thm_ne_kernel_homogeneous`, `thm_ne_homogeneous`, `thm_ne_of_bestRespMeasurable`, `thm_ne`,
   `cor_ne_network_of_nonneg`, `cor_ne_network`, `witness_thm_ne`, and
   `witness_thm_ne_heterogeneous`.
4. **Equilibrium continuity and cut-norm convergence (`prop:continuity`, `thm:convergence`)**:
   `prop_continuity_kernel`, `prop_continuity`, `thm_convergence`, and `witness_thm_convergence`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open Filter MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits TauCeti.unitInterval
open InnerProductSpace Set
open scoped ENNReal NNReal InnerProductSpace Topology unitInterval

/-! ### 1. Recalls of Proposition 2.6 (`prop:correspondence`) and Lemma 5.1 (`lemma:VI`) -/

section Recalls

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Proposition 2.6 (`prop:correspondence`)**: an $N$-player profile `a` is a Nash equilibrium of
the network game with symmetric adjacency matrix `G` if and only if `stepProfile a` is a Nash
equilibrium of the corresponding step-kernel graphon game. -/
theorem prop_correspondence {N : ℕ} [NeZero N] (S : Fin N → Set H) (U : H → H → H → ℝ)
    (θ : Fin N → H) (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) (a : Fin N → H) :
    IsNetworkNashEquilibrium S U θ G a ↔
      IsGraphonNashEquilibrium (fun x ↦ S (cellFin N x)) U (stepProfile θ)
        (stepKernel G hG) (stepProfile a) := by
  rw [stepKernel_def]
  exact isNetworkNashEquilibrium_iff_stepProfile S U θ G hG a

/-- **Lemma 5.1 (`lemma:VI`)**: existence, uniqueness, and `(1 / α)`-Lipschitz sensitivity of
solutions to coercive bounded bilinear variational inequalities on a nonempty closed convex subset
`V` of a real Hilbert space. -/
theorem lemma_vi {F : H →L[ℝ] H →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : H, α * ‖v‖ ^ 2 ≤ F v v)
    {V : Set H} (hVne : V.Nonempty) (hVcl : IsClosed V) (hVconv : Convex ℝ V) (r₁ r₂ : H) :
    (∃! u₁ : H, u₁ ∈ V ∧ ∀ v ∈ V, ⟪r₁, v - u₁⟫_ℝ ≤ F u₁ (v - u₁)) ∧
    (∃! u₂ : H, u₂ ∈ V ∧ ∀ v ∈ V, ⟪r₂, v - u₂⟫_ℝ ≤ F u₂ (v - u₂)) ∧
    ∀ u₁ u₂ : H,
      (u₁ ∈ V ∧ ∀ v ∈ V, ⟪r₁, v - u₁⟫_ℝ ≤ F u₁ (v - u₁)) →
      (u₂ ∈ V ∧ ∀ v ∈ V, ⟪r₂, v - u₂⟫_ℝ ≤ F u₂ (v - u₂)) →
      ‖u₁ - u₂‖ ≤ (1 / α) * ‖r₁ - r₂‖ := by
  refine ⟨GameTheory.existsUnique_coercive_bilin_vi_sol hα hcoerc hVne hVcl hVconv r₁,
    GameTheory.existsUnique_coercive_bilin_vi_sol hα hcoerc hVne hVcl hVconv r₂, ?_⟩
  intro u₁ u₂ h₁ h₂
  let Fₗ : H →ₗ[ℝ] H →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ (F u).toLinearMap
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  exact GameTheory.norm_sub_le_of_coercive_bilin_vi_sol (F := Fₗ) hα hcoerc h₁.1 h₂.1 h₁.2 h₂.2

end Recalls

/-! ### 2. Pointwise best response, measurable action sets, and Lemma 5.2 (`lemma:B_theta`) -/

/-- Measurability condition (Castaing representation) for a heterogeneous family of action sets
`S : unitInterval → Set H`. -/
def MeasurableActionSets {H : Type*} [NormedAddCommGroup H]
    (S : unitInterval → Set H) : Prop :=
  ∃ d : ℕ → unitInterval → H,
    (∀ n, AEStronglyMeasurable (d n) (volume : Measure unitInterval)) ∧
    ∀ᵐ x ∂(volume : Measure unitInterval),
      (∀ n, d n x ∈ S x) ∧ S x ⊆ closure (Set.range (fun n ↦ d n x))

/-- Unapplied definitional formula for `MeasurableActionSets`. -/
theorem measurableActionSets_def {H : Type*} [NormedAddCommGroup H] :
    MeasurableActionSets (H := H) = fun S ↦
      ∃ d : ℕ → unitInterval → H,
        (∀ n, AEStronglyMeasurable (d n) (volume : Measure unitInterval)) ∧
        ∀ᵐ x ∂(volume : Measure unitInterval),
          (∀ n, d n x ∈ S x) ∧ S x ⊆ closure (Set.range (fun n ↦ d n x)) := by rfl

/-- Characterization of `MeasurableActionSets`. -/
@[simp]
theorem measurableActionSets_iff {H : Type*} [NormedAddCommGroup H]
    (S : unitInterval → Set H) :
    MeasurableActionSets S ↔
      ∃ d : ℕ → unitInterval → H,
        (∀ n, AEStronglyMeasurable (d n) (volume : Measure unitInterval)) ∧
        ∀ᵐ x ∂(volume : Measure unitInterval),
          (∀ n, d n x ∈ S x) ∧ S x ⊆ closure (Set.range (fun n ↦ d n x)) := by rfl

section BestResponse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem existsUnique_pointwiseBestResp [CompleteSpace H]
    {S : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ : ℝ}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hSconv : Convex ℝ S)
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (z θ : H) :
    ∃! a : H, a ∈ S ∧ IsMaxOn (fun b ↦ U b z θ) S a := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨hα, _, _, gradA, hconc, hder, hcont, _, _⟩
  exact GameTheory.existsUnique_isMaxOn_of_strongConcaveOn_gateaux
    hSne hScl hSconv hα (hconc z θ) (fun a ↦ hder a z θ) (hcont z θ)

/-- Unique pointwise best-response action $\arg\max_{b \in S} U(b, z, \theta)$ on a nonempty closed
convex action set `S` under `AssumptionU`. -/
def pointwiseBestResp [CompleteSpace H] {S : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ : ℝ}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hSconv : Convex ℝ S)
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (z θ : H) : H :=
  (existsUnique_pointwiseBestResp hSne hScl hSconv hU z θ).choose

/-- `pointwiseBestResp` belongs to `S` and maximizes `b ↦ U b z θ` over `S`. -/
theorem pointwiseBestResp_spec [CompleteSpace H] {S : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ : ℝ}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hSconv : Convex ℝ S)
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (z θ : H) :
    pointwiseBestResp hSne hScl hSconv hU z θ ∈ S ∧
      IsMaxOn (fun b ↦ U b z θ) S (pointwiseBestResp hSne hScl hSconv hU z θ) :=
  (existsUnique_pointwiseBestResp hSne hScl hSconv hU z θ).choose_spec.1

/-- Uniqueness characterization of `pointwiseBestResp`. -/
theorem eq_pointwiseBestResp_of_isMaxOn [CompleteSpace H] {S : Set H} {U : H → H → H → ℝ}
    {α_U ℓ_U ℓ_θ : ℝ} (hSne : S.Nonempty) (hScl : IsClosed S) (hSconv : Convex ℝ S)
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) {z θ a : H}
    (ha : a ∈ S) (hmax : IsMaxOn (fun b ↦ U b z θ) S a) :
    a = pointwiseBestResp hSne hScl hSconv hU z θ :=
  (existsUnique_pointwiseBestResp hSne hScl hSconv hU z θ).choose_spec.2 a ⟨ha, hmax⟩

private theorem norm_sub_le_of_isMaxOn_assumptionU {S : Set H} {U : H → H → H → ℝ}
    {α_U ℓ_U ℓ_θ : ℝ} (hSconv : Convex ℝ S) (hU : AssumptionU U α_U ℓ_U ℓ_θ)
    {z₁ z₂ θ₁ θ₂ a₁ a₂ : H} (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S)
    (hmax₁ : IsMaxOn (fun b ↦ U b z₁ θ₁) S a₁) (hmax₂ : IsMaxOn (fun b ↦ U b z₂ θ₂) S a₂) :
    ‖a₁ - a₂‖ ≤ α_U⁻¹ * (ℓ_U * ‖z₁ - z₂‖ + ℓ_θ * ‖θ₁ - θ₂‖) := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨hα, _, _, gradA, hconc, hder, _, hlipz, hlipθ⟩
  have hconcS : StrongConcaveOn S α_U (fun b ↦ U b z₁ θ₁) :=
    strongConcaveOn_iff_convex.mpr
      ((strongConcaveOn_iff_convex.mp (hconc z₁ θ₁)).subset (subset_univ S) hSconv)
  have hsens := GameTheory.norm_sub_le_of_isMaxOn_strongConcaveOn_gateaux
    (g₁ := fun b ↦ gradA b z₁ θ₁) (g₂ := fun b ↦ gradA b z₂ θ₂)
    hSconv hα hconcS (fun b _ ↦ hder b z₁ θ₁) (hder a₂ z₂ θ₂) ha₁ ha₂ hmax₁ hmax₂
  rw [one_div] at hsens
  have hgrad : ‖gradA a₂ z₁ θ₁ - gradA a₂ z₂ θ₂‖ ≤ ℓ_U * ‖z₁ - z₂‖ + ℓ_θ * ‖θ₁ - θ₂‖ := by
    calc ‖gradA a₂ z₁ θ₁ - gradA a₂ z₂ θ₂‖
        = ‖(gradA a₂ z₁ θ₁ - gradA a₂ z₂ θ₁) + (gradA a₂ z₂ θ₁ - gradA a₂ z₂ θ₂)‖ := by
          congr 1; abel
      _ ≤ ‖gradA a₂ z₁ θ₁ - gradA a₂ z₂ θ₁‖ + ‖gradA a₂ z₂ θ₁ - gradA a₂ z₂ θ₂‖ := norm_add_le _ _
      _ ≤ ℓ_U * ‖z₁ - z₂‖ + ℓ_θ * ‖θ₁ - θ₂‖ :=
          add_le_add (hlipz a₂ z₁ z₂ θ₁) (hlipθ a₂ z₂ θ₁ θ₂)
  exact hsens.trans (mul_le_mul_of_nonneg_left hgrad (inv_nonneg.mpr hα.le))

/-- Pointwise joint Lipschitz sensitivity of `pointwiseBestResp` in `(z, θ)`. -/
theorem norm_pointwiseBestResp_sub_le [CompleteSpace H] {S : Set H} {U : H → H → H → ℝ}
    {α_U ℓ_U ℓ_θ : ℝ} (hSne : S.Nonempty) (hScl : IsClosed S) (hSconv : Convex ℝ S)
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (z₁ z₂ θ₁ θ₂ : H) :
    ‖pointwiseBestResp hSne hScl hSconv hU z₁ θ₁ -
        pointwiseBestResp hSne hScl hSconv hU z₂ θ₂‖ ≤
      α_U⁻¹ * (ℓ_U * ‖z₁ - z₂‖ + ℓ_θ * ‖θ₁ - θ₂‖) :=
  norm_sub_le_of_isMaxOn_assumptionU hSconv hU
    (pointwiseBestResp_spec hSne hScl hSconv hU z₁ θ₁).1
    (pointwiseBestResp_spec hSne hScl hSconv hU z₂ θ₂).1
    (pointwiseBestResp_spec hSne hScl hSconv hU z₁ θ₁).2
    (pointwiseBestResp_spec hSne hScl hSconv hU z₂ θ₂).2

/-- Pointwise best responses against a constant action set `S₀` are automatically
`AEStronglyMeasurable` with no extra hypotheses on `H` or `S₀`. -/
theorem aestronglyMeasurable_pointwiseBestResp_const [CompleteSpace H]
    {S₀ : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ : ℝ}
    (hSne : S₀.Nonempty) (hScl : IsClosed S₀) (hSconv : Convex ℝ S₀)
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) {z θ : unitInterval → H}
    (hz : AEStronglyMeasurable z (volume : Measure unitInterval))
    (hθ : AEStronglyMeasurable θ (volume : Measure unitInterval)) :
    AEStronglyMeasurable (fun x ↦ pointwiseBestResp hSne hScl hSconv hU (z x) (θ x))
      (volume : Measure unitInterval) := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨hα, hℓU, hℓθ, _⟩
  let Φ : H × H → H := fun p ↦ pointwiseBestResp hSne hScl hSconv hU p.1 p.2
  have hΦ : Continuous Φ := by
    rw [Metric.continuous_iff]
    intro p ε hε
    set K : ℝ := α_U⁻¹ * (ℓ_U + ℓ_θ) + 1
    have hKpos : 0 < K := by positivity
    refine ⟨ε / K, div_pos hε hKpos, fun q hq ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖q.1 - p.1‖ ≤ dist q p := (dist_eq_norm q.1 p.1).symm ▸ le_max_left _ _
    have h2 : ‖q.2 - p.2‖ ≤ dist q p := (dist_eq_norm q.2 p.2).symm ▸ le_max_right _ _
    calc ‖Φ q - Φ p‖
        ≤ α_U⁻¹ * (ℓ_U * ‖q.1 - p.1‖ + ℓ_θ * ‖q.2 - p.2‖) :=
          norm_pointwiseBestResp_sub_le hSne hScl hSconv hU q.1 p.1 q.2 p.2
      _ ≤ α_U⁻¹ * (ℓ_U * dist q p + ℓ_θ * dist q p) := by gcongr
      _ = α_U⁻¹ * (ℓ_U + ℓ_θ) * dist q p := by ring
      _ ≤ K * dist q p := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hq hKpos
      _ = ε := mul_div_cancel₀ ε hKpos.ne'
  exact hΦ.comp_aestronglyMeasurable (hz.prodMk hθ)

/-- Pointwise best responses against a step family of action sets `x ↦ S (cellFin N x)` are
automatically `AEStronglyMeasurable` with no extra hypotheses on `H` or `S`. -/
theorem aestronglyMeasurable_pointwiseBestResp_step [CompleteSpace H] {N : ℕ} [NeZero N]
    {S : Fin N → Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ : ℝ}
    (hS : AssumptionNetwork S) (hU : AssumptionU U α_U ℓ_U ℓ_θ) {z θ : unitInterval → H}
    (hz : AEStronglyMeasurable z (volume : Measure unitInterval))
    (hθ : AEStronglyMeasurable θ (volume : Measure unitInterval)) :
    AEStronglyMeasurable
      (fun x ↦ pointwiseBestResp ((assumptionNetwork_iff S).mp hS (cellFin N x)).1
        ((assumptionNetwork_iff S).mp hS (cellFin N x)).2.2
        ((assumptionNetwork_iff S).mp hS (cellFin N x)).2.1 hU (z x) (θ x))
      (volume : Measure unitInterval) := by
  have hS' := (assumptionNetwork_iff S).mp hS
  have heq : (fun x ↦ pointwiseBestResp (hS' (cellFin N x)).1 (hS' (cellFin N x)).2.2
        (hS' (cellFin N x)).2.1 hU (z x) (θ x)) =
      fun x ↦ ∑ i : Fin N, (uniformPartitionCell N i).indicator
        (fun y ↦ pointwiseBestResp (hS' i).1 (hS' i).2.2 (hS' i).2.1 hU (z y) (θ y)) x := by
    ext x
    rw [Finset.sum_eq_single (cellFin N x)]
    · have hmem : x ∈ uniformPartitionCell N (cellFin N x) := by
        rw [uniformPartitionCell_def]; exact Set.mem_singleton _
      rw [Set.indicator_of_mem hmem]
    · intro i _ hi
      have hnot : x ∉ uniformPartitionCell N i := by
        rw [uniformPartitionCell_def]; exact fun hx ↦ hi (Set.mem_singleton_iff.mp hx).symm
      rw [Set.indicator_of_notMem hnot]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [heq]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (aestronglyMeasurable_pointwiseBestResp_const (hS' i).1 (hS' i).2.2 (hS' i).2.1
      hU hz hθ).indicator (measurableSet_uniformPartitionCell N i)

omit [InnerProductSpace ℝ H] in
private theorem continuous_gradA_joint {gradA : H → H → H → H} {ℓ_U ℓ_θ : ℝ}
    (hℓU : 0 ≤ ℓ_U) (hℓθ : 0 ≤ ℓ_θ)
    (hcont : ∀ z θ, Continuous (fun a ↦ gradA a z θ))
    (hlipz : ∀ a z₁ z₂ θ, ‖gradA a z₁ θ - gradA a z₂ θ‖ ≤ ℓ_U * ‖z₁ - z₂‖)
    (hlipθ : ∀ a z θ₁ θ₂, ‖gradA a z θ₁ - gradA a z θ₂‖ ≤ ℓ_θ * ‖θ₁ - θ₂‖) :
    Continuous (fun p : H × H × H ↦ gradA p.1 p.2.1 p.2.2) := by
  rw [Metric.continuous_iff]; intro p ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
    (Metric.continuous_iff.mp (hcont p.2.1 p.2.2)) p.1 (ε / 3) (by linarith)
  set δ₂ : ℝ := ε / (3 * (ℓ_U + 1))
  set δ₃ : ℝ := ε / (3 * (ℓ_θ + 1))
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min (div_pos hε (by positivity))
    (div_pos hε (by positivity))), fun q hq ↦ ?_⟩
  have hq1 : dist q.1 p.1 < δ₁ :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hq (min_le_left _ _))
  have hq2 : ‖q.2.1 - p.2.1‖ < δ₂ := (dist_eq_norm q.2.1 p.2.1).symm ▸
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _))
      (lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _)))
  have hq3 : ‖q.2.2 - p.2.2‖ < δ₃ := (dist_eq_norm q.2.2 p.2.2).symm ▸
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _))
      (lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_right _ _)))
  have h1 : ‖gradA q.1 q.2.1 q.2.2 - gradA q.1 p.2.1 q.2.2‖ < ε / 3 := calc
    _ ≤ ℓ_U * ‖q.2.1 - p.2.1‖ := hlipz q.1 q.2.1 p.2.1 q.2.2
    _ ≤ (ℓ_U + 1) * ‖q.2.1 - p.2.1‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (ℓ_U + 1) * δ₂ := mul_lt_mul_of_pos_left hq2 (by linarith)
    _ = ε / 3 := by dsimp only [δ₂]; field_simp [show ℓ_U + 1 ≠ 0 by linarith]
  have h2 : ‖gradA q.1 p.2.1 q.2.2 - gradA q.1 p.2.1 p.2.2‖ < ε / 3 := calc
    _ ≤ ℓ_θ * ‖q.2.2 - p.2.2‖ := hlipθ q.1 p.2.1 q.2.2 p.2.2
    _ ≤ (ℓ_θ + 1) * ‖q.2.2 - p.2.2‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (ℓ_θ + 1) * δ₃ := mul_lt_mul_of_pos_left hq3 (by linarith)
    _ = ε / 3 := by dsimp only [δ₃]; field_simp [show ℓ_θ + 1 ≠ 0 by linarith]
  have h3 : ‖gradA q.1 p.2.1 p.2.2 - gradA p.1 p.2.1 p.2.2‖ < ε / 3 :=
    (dist_eq_norm (gradA q.1 p.2.1 p.2.2) (gradA p.1 p.2.1 p.2.2)).symm ▸ hδ₁_spec q.1 hq1
  set v₁ : H := gradA q.1 q.2.1 q.2.2 - gradA q.1 p.2.1 q.2.2
  set v₂ : H := gradA q.1 p.2.1 q.2.2 - gradA q.1 p.2.1 p.2.2
  set v₃ : H := gradA q.1 p.2.1 p.2.2 - gradA p.1 p.2.1 p.2.2
  rw [dist_eq_norm, show gradA q.1 q.2.1 q.2.2 - gradA p.1 p.2.1 p.2.2 = v₁ + v₂ + v₃ by
    dsimp only [v₁, v₂, v₃]; abel]
  have htri : ‖v₁ + v₂ + v₃‖ ≤ ‖v₁‖ + ‖v₂‖ + ‖v₃‖ :=
    (norm_add_le (v₁ + v₂) v₃).trans (by gcongr; exact norm_add_le v₁ v₂)
  linarith

private theorem continuous_utility_sub_zero {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ : ℝ}
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) :
    Continuous (fun p : H × H × H ↦ U p.1 p.2.1 p.2.2 - U 0 p.2.1 p.2.2) := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with
    ⟨_, hℓU, hℓθ, gradA, _, hder, hcont, hlipz, hlipθ⟩
  have hfun : (fun p : H × H × H ↦ U p.1 p.2.1 p.2.2 - U 0 p.2.1 p.2.2) =
      fun p : H × H × H ↦ ∫ t in (0 : ℝ)..1, ⟪gradA (t • p.1) p.2.1 p.2.2, p.1⟫_ℝ := by
    ext ⟨a, z, θ⟩
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ U (s • a) z θ) ⟪gradA (t • a) z θ, a⟫_ℝ t := fun t _ ↦ by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      simpa [innerSL_apply_apply, add_smul] using
        hasLineDerivAt_iff_tendsto_slope_zero.mp ((hasGateauxDerivAt_iff.mp (hder (t • a) z θ)) a)
    have hint : IntervalIntegrable (fun t : ℝ ↦ ⟪gradA (t • a) z θ, a⟫_ℝ) volume 0 1 :=
      (((hcont z θ).comp (continuous_id.smul continuous_const)).inner
        continuous_const).intervalIntegrable 0 1
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  rw [hfun]
  have hgrad_cont : Continuous (fun q : (H × H × H) × ℝ ↦
      ⟪gradA (q.2 • q.1.1) q.1.2.1 q.1.2.2, q.1.1⟫_ℝ) :=
    ((continuous_gradA_joint hℓU hℓθ hcont hlipz hlipθ).comp
      ((continuous_snd.smul (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_fst))))).inner
      (continuous_fst.comp continuous_fst)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgrad_cont 0 1

private theorem quadratic_growth_of_isMaxOn_assumptionU {S : Set H} {U : H → H → H → ℝ}
    {α_U ℓ_U ℓ_θ : ℝ} (hSconv : Convex ℝ S) (hU : AssumptionU U α_U ℓ_U ℓ_θ)
    {z θ aStar v : H} (haStar : aStar ∈ S) (hv : v ∈ S)
    (hmax : IsMaxOn (fun b ↦ U b z θ) S aStar) :
    (α_U / 2) * ‖v - aStar‖ ^ 2 ≤ U aStar z θ - U v z θ := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨_, _, _, gradA, hconc, hder, _, _, _⟩
  let g : H → ℝ := fun b ↦ U b z θ + (α_U / 2) * ‖b‖ ^ 2
  have hg_conc : ConcaveOn ℝ Set.univ g := strongConcaveOn_iff_convex.mp (hconc z θ)
  have hsq_der : HasGateauxDerivAt (fun b : H ↦ (α_U / 2) * ‖b‖ ^ 2)
      (innerSL ℝ (α_U • aStar)) aStar := by
    rw [hasGateauxDerivAt_iff]; intro w; rw [hasLineDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun t : ℝ ↦ t⁻¹ • ((α_U / 2) * ‖aStar + t • w‖ ^ 2 -
        (α_U / 2) * ‖aStar‖ ^ 2)) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun t : ℝ ↦ α_U * ⟪aStar, w⟫_ℝ + t * ((α_U / 2) * ‖w‖ ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        smul_eq_mul]
      field_simp [ht']; ring
    have h0 : Tendsto (fun t : ℝ ↦ t * ((α_U / 2) * ‖w‖ ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa [zero_mul] using tendsto_nhdsWithin_of_tendsto_nhds
        ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const ((α_U / 2) * ‖w‖ ^ 2))
    have htend : Tendsto (fun t : ℝ ↦ α_U * ⟪aStar, w⟫_ℝ + t * ((α_U / 2) * ‖w‖ ^ 2))
        (𝓝[≠] (0 : ℝ)) (𝓝 (α_U * ⟪aStar, w⟫_ℝ)) := by
      simpa [add_zero] using (tendsto_const_nhds (x := α_U * ⟪aStar, w⟫_ℝ)).add h0
    simpa [innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real] using
      htend.congr' hslope.symm
  have hg_der : HasGateauxDerivAt g (innerSL ℝ (gradA aStar z θ + α_U • aStar)) aStar := by
    convert (hder aStar z θ).add hsq_der using 1
    ext w; simp only [add_apply, innerSL_apply_apply, inner_add_left]
  have hvi : ⟪gradA aStar z θ, v - aStar⟫_ℝ ≤ 0 :=
    GameTheory.inner_sub_nonpos_of_isMaxOn_gateaux hSconv haStar hmax (hder aStar z θ) v hv
  have hline : HasLineDerivAt ℝ g ⟪gradA aStar z θ +
      α_U • aStar, v - aStar⟫_ℝ aStar (v - aStar) := by
    simpa only [innerSL_apply_apply] using (hasGateauxDerivAt_iff.mp hg_der) (v - aStar)
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (aStar + t • (v - aStar)) - g aStar))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradA aStar z θ + α_U • aStar, v - aStar⟫_ℝ) :=
    (hasLineDerivAt_iff_tendsto_slope_zero.mp hline).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      g v - g aStar ≤ t⁻¹ • (g (aStar + t • (v - aStar)) - g aStar) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hcomb : (1 - t) • aStar + t • v = aStar + t • (v - aStar) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hcc := hg_conc.2 (mem_univ aStar) (mem_univ v)
      (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hcc
    rw [smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ ht.1]; linarith
  have hdiff : g v - g aStar ≤ ⟪gradA aStar z θ + α_U • aStar, v - aStar⟫_ℝ :=
    ge_of_tendsto htend hev
  have hnorm_id : ‖v - aStar‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪aStar, v⟫_ℝ + ‖aStar‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hinner_id : ⟪gradA aStar z θ + α_U • aStar, v - aStar⟫_ℝ =
      ⟪gradA aStar z θ, v - aStar⟫_ℝ + α_U * (⟪aStar, v⟫_ℝ - ‖aStar‖ ^ 2) := by
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    congr 2; rw [inner_sub_right, real_inner_self_eq_norm_sq]
  dsimp only [g] at hdiff; rw [hinner_id] at hdiff; rw [hnorm_id]; linarith

/-- Pointwise best responses against a general heterogeneous family of action sets `S` satisfying
`MeasurableActionSets S` are `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_pointwiseBestResp_of_measurableActionSets [CompleteSpace H]
    {S : unitInterval → Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ : ℝ}
    (hS : ∀ x, (S x).Nonempty ∧ Convex ℝ (S x) ∧ IsClosed (S x))
    (hMeas : MeasurableActionSets S) (hU : AssumptionU U α_U ℓ_U ℓ_θ)
    {z θ : unitInterval → H}
    (hz : AEStronglyMeasurable z (volume : Measure unitInterval))
    (hθ : AEStronglyMeasurable θ (volume : Measure unitInterval)) :
    AEStronglyMeasurable
      (fun x ↦ pointwiseBestResp (hS x).1 (hS x).2.2 (hS x).2.1 hU (z x) (θ x))
      (volume : Measure unitInterval) := by
  classical
  rcases (measurableActionSets_iff S).mp hMeas with ⟨d, hd_meas, hd_dense⟩
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨hα, _, _, _⟩
  let Utilde : H → H → H → ℝ := fun a z' θ' ↦ U a z' θ' - U 0 z' θ'
  have hUtilde_cont : Continuous (fun p : H × H × H ↦ Utilde p.1 p.2.1 p.2.2) :=
    continuous_utility_sub_zero hU
  let b : ℕ → unitInterval → H := Nat.rec (d 0) fun n bn x ↦
    if Utilde (bn x) (z x) (θ x) < Utilde (d (n + 1) x) (z x) (θ x) then d (n + 1) x else bn x
  have hb_meas : ∀ n, AEStronglyMeasurable (b n) (volume : Measure unitInterval) := fun n ↦ by
    induction n with
    | zero => exact hd_meas 0
    | succ n ih =>
      let diff : unitInterval → ℝ := fun x ↦
        Utilde (d (n + 1) x) (z x) (θ x) - Utilde (b n x) (z x) (θ x)
      have hdiff_meas : AEStronglyMeasurable diff (volume : Measure unitInterval) :=
        (hUtilde_cont.comp_aestronglyMeasurable ((hd_meas (n + 1)).prodMk (hz.prodMk hθ))).sub
          (hUtilde_cont.comp_aestronglyMeasurable (ih.prodMk (hz.prodMk hθ)))
      have hpiece : b (n + 1) = Set.piecewise (diff ⁻¹' Set.Ioi (0 : ℝ)) (d (n + 1)) (b n) := by
        ext x; simp only [b, Set.piecewise, diff, Set.mem_preimage, Set.mem_Ioi, sub_pos]
      rw [hpiece]
      exact (hd_meas (n + 1)).restrict.piecewise
        (hdiff_meas.aemeasurable.nullMeasurable measurableSet_Ioi) ih.restrict
  have hb_prop : ∀ x, (∀ k, d k x ∈ S x) →
      ∀ n, b n x ∈ S x ∧ ∀ k ≤ n, U (d k x) (z x) (θ x) ≤ U (b n x) (z x) (θ x) := fun x hdx n ↦ by
    induction n with
    | zero => exact ⟨hdx 0, fun k hk ↦ by rw [Nat.le_zero.mp hk]; rfl⟩
    | succ n ih =>
      simp only [b]; split_ifs with hlt
      · have hltU : U (b n x) (z x) (θ x) < U (d (n + 1) x) (z x) (θ x) := by
          dsimp only [Utilde] at hlt; linarith
        exact ⟨hdx (n + 1), fun k hk ↦ (Nat.of_le_succ hk).elim
          (fun hkn ↦ (ih.2 k hkn).trans hltU.le) (fun h ↦ h ▸ le_rfl)⟩
      · have hgeU : U (d (n + 1) x) (z x) (θ x) ≤ U (b n x) (z x) (θ x) := by
          dsimp only [Utilde] at hlt; linarith
        exact ⟨ih.1, fun k hk ↦ (Nat.of_le_succ hk).elim (ih.2 k) (fun h ↦ h ▸ hgeU)⟩
  have htend : ∀ᵐ x ∂(volume : Measure unitInterval),
      Tendsto (fun n ↦ b n x) atTop
        (𝓝 (pointwiseBestResp (hS x).1 (hS x).2.2 (hS x).2.1 hU (z x) (θ x))) := by
    filter_upwards [hd_dense] with x ⟨hdx, hcl⟩
    set aStar := pointwiseBestResp (hS x).1 (hS x).2.2 (hS x).2.1 hU (z x) (θ x)
    have haStar_spec := pointwiseBestResp_spec (hS x).1 (hS x).2.2 (hS x).2.1 hU (z x) (θ x)
    have hcont_a : Continuous (fun a : H ↦ Utilde a (z x) (θ x)) :=
      hUtilde_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ :=
      (Metric.continuous_iff.mp hcont_a) aStar ((α_U / 2) * ε ^ 2) (by positivity)
    obtain ⟨v, ⟨N, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp (hcl haStar_spec.1) δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hbn := hb_prop x hdx n
    have hgrow := quadratic_growth_of_isMaxOn_assumptionU (hS x).2.1 hU
      haStar_spec.1 hbn.1 haStar_spec.2
    have hdist : U aStar (z x) (θ x) - U (d N x) (z x) (θ x) < (α_U / 2) * ε ^ 2 := by
      have h1 := hδ_spec (d N x) (by simpa [dist_comm] using hv)
      rw [Real.dist_eq, abs_sub_comm, show Utilde aStar (z x) (θ x) - Utilde (d N x) (z x) (θ x) =
        U aStar (z x) (θ x) - U (d N x) (z x) (θ x) by dsimp only [Utilde]; ring] at h1
      exact lt_of_le_of_lt (le_abs_self _) h1
    have hsq : ‖b n x - aStar‖ ^ 2 < ε ^ 2 :=
      lt_of_mul_lt_mul_left (lt_of_le_of_lt (hgrow.trans (by linarith [hbn.2 N hn])) hdist)
        (by positivity)
    rw [dist_eq_norm]; nlinarith [norm_nonneg (b n x - aStar)]
  exact aestronglyMeasurable_of_tendsto_ae atTop hb_meas htend

end BestResponse

/-! #### Counterexample showing measurability of heterogeneous action sets is indispensable -/

private def ratDiffSetoid : Setoid ℝ where
  r x y := ∃ q : ℚ, (q : ℝ) = x - y
  iseqv :=
    ⟨fun _ ↦ ⟨0, by simp⟩,
     fun ⟨q, hq⟩ ↦ ⟨-q, by push_cast; linarith⟩,
     fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ↦ ⟨q₁ + q₂, by push_cast; linarith⟩⟩

private theorem exists_not_nullMeasurableSet_unitInterval :
    ∃ V : Set unitInterval, ¬ NullMeasurableSet V (volume : Measure unitInterval) := by
  have hrep : ∀ c : Quotient ratDiffSetoid, ∃ r : ℝ, r ∈ Set.Ico (0 : ℝ) 1 ∧ ⟦r⟧ = c := by
    intro c; obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact ⟨Int.fract x, ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩,
      Quotient.sound ⟨-(⌊x⌋ : ℚ), by rw [Int.fract]; push_cast; ring⟩⟩
  let rep : Quotient ratDiffSetoid → ℝ := fun c ↦ (hrep c).choose
  have hrep_Ico : ∀ c, rep c ∈ Set.Ico (0 : ℝ) 1 := fun c ↦ (hrep c).choose_spec.1
  have hrep_eq : ∀ c, ⟦rep c⟧ = c := fun c ↦ (hrep c).choose_spec.2
  let Vreal : Set ℝ := Set.range rep
  have hVreal_Ico : Vreal ⊆ Set.Ico (0 : ℝ) 1 := by rintro _ ⟨c, rfl⟩; exact hrep_Ico c
  let V : Set unitInterval := Subtype.val ⁻¹' Vreal
  refine ⟨V, fun hV ↦ ?_⟩
  have hVreal_nm : NullMeasurableSet Vreal (volume : Measure ℝ) := by
    rcases hV with ⟨B, hB, hVB⟩
    have hVimg : Subtype.val '' V = Vreal := by
      ext y; simp only [V, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx,
        fun hy ↦ ⟨⟨y, Set.Ico_subset_Icc_self (hVreal_Ico hy)⟩, hy, rfl⟩⟩
    refine ⟨Subtype.val '' B, unitInterval.measurableEmbedding_coe.measurableSet_image.mpr hB, ?_⟩
    rw [ae_eq_set] at hVB ⊢
    have hnull : (volume : Measure ℝ) (symmDiff Vreal (Subtype.val '' B)) = 0 := by
      rw [← hVimg, ← Set.image_symmDiff Subtype.val_injective, ← unitInterval.volume_apply,
        symmDiff_def, measure_union_null_iff]; exact hVB
    rwa [symmDiff_def, measure_union_null_iff] at hnull
  have hdisj : ∀ q₁ q₂ : ℚ, q₁ ≠ q₂ →
      Disjoint ((fun x : ℝ ↦ (q₁ : ℝ) + x) '' Vreal) ((fun x : ℝ ↦ (q₂ : ℝ) + x) '' Vreal) := by
    intro q₁ q₂ hne; rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨c₁, rfl⟩, rfl⟩ ⟨_, ⟨c₂, rfl⟩, heq⟩
    have hc : c₁ = c₂ := by
      rw [← hrep_eq c₁, ← hrep_eq c₂]; exact Quotient.sound ⟨q₂ - q₁, by push_cast; linarith⟩
    subst hc; exact hne (Rat.cast_injective (by linarith : (q₁ : ℝ) = (q₂ : ℝ)))
  have hpre_add : ∀ q : ℚ,
      (fun x : ℝ ↦ (q : ℝ) + x) '' Vreal = (fun x : ℝ ↦ -(q : ℝ) + x) ⁻¹' Vreal := fun q ↦ by
    ext y; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, h⟩ ↦ by simpa [← h] using hx, fun hy ↦ ⟨-(q : ℝ) + y, hy, by ring⟩⟩
  have htrans_vol : ∀ q : ℚ,
      (volume : Measure ℝ) ((fun x : ℝ ↦ (q : ℝ) + x) '' Vreal) = volume Vreal := fun q ↦ by
    rw [hpre_add q, measure_preimage_add]
  have hvol0 : volume Vreal = 0 := by
    let qseq : ℕ → ℚ := fun n ↦ (1 : ℚ) / (n + 2 : ℚ)
    have hqseq_inj : Function.Injective qseq := fun m n hmn ↦ by
      dsimp only [qseq] at hmn
      have hm : (m : ℚ) + 2 ≠ 0 := by positivity
      have hn : (n : ℚ) + 2 ≠ 0 := by positivity
      field_simp [hm, hn] at hmn; exact Nat.cast_injective (by linarith : (m : ℚ) = (n : ℚ))
    have hA_nm : ∀ n, NullMeasurableSet ((fun x : ℝ ↦ (qseq n : ℝ) + x) '' Vreal) volume :=
      fun n ↦ hpre_add (qseq n) ▸ hVreal_nm.preimage
        (measurePreserving_add_left volume (-(qseq n : ℝ))).quasiMeasurePreserving
    have hsub : (⋃ n : ℕ, (fun x : ℝ ↦ (qseq n : ℝ) + x) '' Vreal) ⊆ Set.Ico (0 : ℝ) 2 := by
      rintro _ ⟨_, ⟨n, rfl⟩, ⟨v, hv, rfl⟩⟩; have hv' := hVreal_Ico hv
      have hqnn : (0 : ℝ) ≤ (qseq n : ℝ) := by dsimp only [qseq]; push_cast; positivity
      have hqle : (qseq n : ℝ) ≤ 1 := by
        dsimp only [qseq]; push_cast; rw [div_le_one (by positivity)]; linarith
      exact ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
    have hsum_le : ∑' _ : ℕ, volume Vreal ≤ 2 := calc
      ∑' _ : ℕ, volume Vreal
          = ∑' n : ℕ, volume ((fun x : ℝ ↦ (qseq n : ℝ) + x) '' Vreal) := by simp_rw [htrans_vol]
      _ = volume (⋃ n : ℕ, (fun x : ℝ ↦ (qseq n : ℝ) + x) '' Vreal) := by
          rw [measure_iUnion₀ (fun i j hij ↦ (hdisj _ _ (hqseq_inj.ne hij)).aedisjoint) hA_nm]
      _ ≤ volume (Set.Ico (0 : ℝ) 2) := measure_mono hsub
      _ = 2 := by rw [Real.volume_Ico]; norm_num
    by_contra hne; rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at hsum_le
    exact absurd (top_le_iff.mp hsum_le) (by norm_num)
  have hcover : Set.Ico (0 : ℝ) 1 ⊆ ⋃ q : ℚ, (fun x : ℝ ↦ (q : ℝ) + x) '' Vreal := fun y _ ↦ by
    obtain ⟨q, hq⟩ : ratDiffSetoid.r y (rep ⟦y⟧) := Quotient.exact (hrep_eq ⟦y⟧).symm
    exact Set.mem_iUnion.mpr ⟨q, rep ⟦y⟧, ⟨⟦y⟧, rfl⟩, by linarith⟩
  have h1 : (1 : ℝ≥0∞) ≤ 0 := calc
    (1 : ℝ≥0∞) = volume (Set.Ico (0 : ℝ) 1) := by rw [Real.volume_Ico]; norm_num
    _ ≤ volume (⋃ q : ℚ, (fun x : ℝ ↦ (q : ℝ) + x) '' Vreal) := measure_mono hcover
    _ ≤ ∑' q : ℚ, volume ((fun x : ℝ ↦ (q : ℝ) + x) '' Vreal) := measure_iUnion_le _
    _ = 0 := by simp_rw [htrans_vol, hvol0]; simp
  exact absurd h1 (by norm_num)

/-! #### Best-response operator `bestResponseOp` and Lemma 5.2 (`lemma:B_theta`) -/

private theorem norm_lp_le_of_ae_norm_le_linear {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure unitInterval}
    {f : Lp E 2 μ} {g₁ g₂ : Lp F 2 μ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hae : ∀ᵐ x ∂μ, ‖f x‖ ≤ c₁ * ‖g₁ x‖ + c₂ * ‖g₂ x‖) : ‖f‖ ≤ c₁ * ‖g₁‖ + c₂ * ‖g₂‖ := by
  have h1 : eLpNorm (f : unitInterval → E) 2 μ ≤
      eLpNorm (fun x ↦ c₁ * ‖g₁ x‖ + c₂ * ‖g₂ x‖) 2 μ := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable f) ?_
    filter_upwards [hae] with x hx; rwa [Real.norm_of_nonneg (by positivity)]
  have h2 : eLpNorm (fun x ↦ c₁ * ‖g₁ x‖ + c₂ * ‖g₂ x‖) 2 μ ≤
      eLpNorm (fun x ↦ c₁ * ‖g₁ x‖) 2 μ + eLpNorm (fun x ↦ c₂ * ‖g₂ x‖) 2 μ :=
    eLpNorm_add_le (f := fun x ↦ c₁ * ‖g₁ x‖) (g := fun x ↦ c₂ * ‖g₂ x‖) (by norm_num)
  have h3 : eLpNorm (fun x ↦ c₁ * ‖g₁ x‖) 2 μ = ENNReal.ofReal c₁ * eLpNorm g₁ 2 μ := by
    change eLpNorm (c₁ • fun x ↦ ‖g₁ x‖) 2 μ = _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc₁,
      eLpNorm_norm (g₁ : unitInterval → F) (Lp.aestronglyMeasurable g₁)]
  have h4 : eLpNorm (fun x ↦ c₂ * ‖g₂ x‖) 2 μ = ENNReal.ofReal c₂ * eLpNorm g₂ 2 μ := by
    change eLpNorm (c₂ • fun x ↦ ‖g₂ x‖) 2 μ = _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc₂,
      eLpNorm_norm (g₂ : unitInterval → F) (Lp.aestronglyMeasurable g₂)]
  have hne1 : ENNReal.ofReal c₁ * eLpNorm g₁ 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g₁)
  have hne2 : ENNReal.ofReal c₂ * eLpNorm g₂ 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g₂)
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def]
  calc (eLpNorm f 2 μ).toReal
      ≤ (ENNReal.ofReal c₁ * eLpNorm g₁ 2 μ + ENNReal.ofReal c₂ * eLpNorm g₂ 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩)
          (h1.trans (h2.trans_eq (by rw [h3, h4])))
    _ = c₁ * (eLpNorm g₁ 2 μ).toReal + c₂ * (eLpNorm g₂ 2 μ).toReal := by
        rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hc₁, ENNReal.toReal_ofReal hc₂]

private theorem norm_lp_le_of_ae_norm_le_const {E : Type*} [NormedAddCommGroup E]
    {f : Lp E 2 (volume : Measure unitInterval)} {M : ℝ} (hM : 0 ≤ M)
    (hae : ∀ᵐ x ∂(volume : Measure unitInterval), ‖f x‖ ≤ M) :
    ‖f‖ ≤ M := by
  have hle : eLpNorm (f : unitInterval → E) 2 (volume : Measure unitInterval) ≤
      eLpNorm (fun _ : unitInterval ↦ M) 2 (volume : Measure unitInterval) := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable f) ?_
    filter_upwards [hae] with x hx; rwa [Real.norm_of_nonneg hM]
  have hconst : eLpNorm (fun _ : unitInterval ↦ M) 2 (volume : Measure unitInterval) =
      ENNReal.ofReal M := by
    rw [eLpNorm_const M (by norm_num) (IsProbabilityMeasure.ne_zero _)]
    simp [Real.eNorm_eq_ofReal hM]
  rw [Lp.norm_def]
  calc (eLpNorm f 2 (volume : Measure unitInterval)).toReal
      ≤ (ENNReal.ofReal M).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hconst ▸ hle)
    _ = M := ENNReal.toReal_ofReal hM

section BestResponseOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem memLp_pointwiseBestResp {S : unitInterval → Set H} {U : H → H → H → ℝ}
    {α_U ℓ_U ℓ_θ : ℝ} (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon S U)
    {z θ : Lp H 2 (volume : Measure unitInterval)}
    (hmeas : AEStronglyMeasurable (fun x ↦ pointwiseBestResp
        (((assumptionGraphon_iff S U).mp hG).1 x).1 (((assumptionGraphon_iff S U).mp hG).1 x).2.2
        (((assumptionGraphon_iff S U).mp hG).1 x).2.1 hU (z x) (θ x)) volume) :
    MemLp (fun x ↦ pointwiseBestResp (((assumptionGraphon_iff S U).mp hG).1 x).1
      (((assumptionGraphon_iff S U).mp hG).1 x).2.2
      (((assumptionGraphon_iff S U).mp hG).1 x).2.1 hU (z x) (θ x)) 2 volume := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨hα, hℓU, hℓθ, _⟩
  rcases (assumptionGraphon_iff S U).mp hG with ⟨hS, z₀, θ₀, a₀, ha₀⟩
  let z₀L : Lp H 2 (volume : Measure unitInterval) := Lp.const 2 volume z₀
  let θ₀L : Lp H 2 (volume : Measure unitInterval) := Lp.const 2 volume θ₀
  have hdom : MemLp (fun x ↦ (α_U⁻¹ * ℓ_U) * ‖(z - z₀L) x‖ +
      (α_U⁻¹ * ℓ_θ) * ‖(θ - θ₀L) x‖ + ‖a₀ x‖) 2 (volume : Measure unitInterval) :=
    (((Lp.memLp (z - z₀L)).norm.const_mul _).add
      ((Lp.memLp (θ - θ₀L)).norm.const_mul _)).add (Lp.memLp a₀).norm
  refine hdom.mono' hmeas ?_
  filter_upwards [ha₀, Lp.coeFn_sub z z₀L, Lp.coeFn_sub θ θ₀L,
    Lp.coeFn_const 2 (volume : Measure unitInterval) z₀,
    Lp.coeFn_const 2 (volume : Measure unitInterval) θ₀] with x hax hzx hθx hz₀x hθ₀x
  have ha₀_eq := eq_pointwiseBestResp_of_isMaxOn (hS x).1 (hS x).2.2 (hS x).2.1 hU hax.1 hax.2
  have hsens := norm_pointwiseBestResp_sub_le (hS x).1 (hS x).2.2 (hS x).2.1 hU (z x) z₀ (θ x) θ₀
  rw [← ha₀_eq, show z x - z₀ = (z - z₀L) x by rw [hzx, Pi.sub_apply, hz₀x]; rfl,
    show θ x - θ₀ = (θ - θ₀L) x by rw [hθx, Pi.sub_apply, hθ₀x]; rfl] at hsens
  have htri := norm_add_le
    (pointwiseBestResp (hS x).1 (hS x).2.2 (hS x).2.1 hU (z x) (θ x) - a₀ x) (a₀ x)
  rw [sub_add_cancel] at htri; linarith

/-- Automatic `AssumptionGraphon` for a constant nonempty closed convex action set `S₀`. -/
theorem assumptionGraphon_const {S₀ : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ : ℝ}
    (hSne : S₀.Nonempty) (hScl : IsClosed S₀) (hSconv : Convex ℝ S₀)
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) : AssumptionGraphon (fun _ : unitInterval ↦ S₀) U := by
  rw [assumptionGraphon_iff]
  refine ⟨fun _ ↦ ⟨hSne, hSconv, hScl⟩, 0, 0,
    Lp.const 2 (volume : Measure unitInterval) (pointwiseBestResp hSne hScl hSconv hU 0 0), ?_⟩
  filter_upwards [Lp.coeFn_const 2 (volume : Measure unitInterval)
    (pointwiseBestResp hSne hScl hSconv hU 0 0)] with x hx
  rw [hx]; exact pointwiseBestResp_spec hSne hScl hSconv hU 0 0

/-- Automatic `AssumptionGraphon` for step action sets `x ↦ S (cellFin N x)`. -/
theorem assumptionGraphon_step {N : ℕ} [NeZero N] {S : Fin N → Set H} {U : H → H → H → ℝ}
    {α_U ℓ_U ℓ_θ : ℝ} (hS : AssumptionNetwork S) (hU : AssumptionU U α_U ℓ_U ℓ_θ) :
    AssumptionGraphon (fun x ↦ S (cellFin N x)) U := by
  have hS' := (assumptionNetwork_iff S).mp hS
  rw [assumptionGraphon_iff]
  refine ⟨fun x ↦ hS' (cellFin N x), 0, 0,
    stepProfile (fun i ↦ pointwiseBestResp (hS' i).1 (hS' i).2.2 (hS' i).2.1 hU 0 0), ?_⟩
  filter_upwards [coeFn_stepProfile
    (fun i ↦ pointwiseBestResp (hS' i).1 (hS' i).2.2 (hS' i).2.1 hU 0 0)] with x hx
  rw [hx]
  exact pointwiseBestResp_spec (hS' (cellFin N x)).1 (hS' (cellFin N x)).2.2
    (hS' (cellFin N x)).2.1 hU 0 0

/-- Measurability hypothesis ensuring `x ↦ pointwiseBestResp ... (z x) (θ x)` is
`AEStronglyMeasurable` for all `z, θ ∈ L^2([0, 1]; H)`. -/
abbrev BestRespMeasurable {S : unitInterval → Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ : ℝ}
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon S U) : Prop :=
  ∀ z θ : Lp H 2 (volume : Measure unitInterval),
    AEStronglyMeasurable
      (fun x ↦ pointwiseBestResp (((assumptionGraphon_iff S U).mp hG).1 x).1
        (((assumptionGraphon_iff S U).mp hG).1 x).2.2
        (((assumptionGraphon_iff S U).mp hG).1 x).2.1 hU (z x) (θ x))
      (volume : Measure unitInterval)

/-- The continuum best-response operator $\boldsymbol{B}_\theta : \mathcal{A}^\infty \to
\mathcal{A}^\infty$. -/
def bestResponseOp {S : unitInterval → Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ : ℝ}
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon S U)
    (hmeas : BestRespMeasurable hU hG)
    (θ z : Lp H 2 (volume : Measure unitInterval)) : Lp H 2 (volume : Measure unitInterval) :=
  (memLp_pointwiseBestResp hU hG (hmeas z θ)).toLp _

/-- Almost-everywhere evaluation formula for `bestResponseOp`. -/
theorem coeFn_bestResponseOp {S : unitInterval → Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ : ℝ}
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon S U)
    (hmeas : BestRespMeasurable hU hG) (θ z : Lp H 2 (volume : Measure unitInterval)) :
    (bestResponseOp hU hG hmeas θ z : unitInterval → H) =ᵐ[volume]
      fun x ↦ pointwiseBestResp (((assumptionGraphon_iff S U).mp hG).1 x).1
        (((assumptionGraphon_iff S U).mp hG).1 x).2.2
        (((assumptionGraphon_iff S U).mp hG).1 x).2.1 hU (z x) (θ x) :=
  MemLp.coeFn_toLp (memLp_pointwiseBestResp hU hG (hmeas z θ))

/-- Fixed-point characterization of graphon Nash equilibria via `bestResponseOp`. -/
theorem isGraphonNashEquilibrium_iff_eq_bestResponseOp {S : unitInterval → Set H}
    {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ : ℝ}
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon S U)
    (hmeas : BestRespMeasurable hU hG) (θ : Lp H 2 (volume : Measure unitInterval))
    (K : KernelSpace) (a : Lp H 2 (volume : Measure unitInterval)) :
    IsGraphonNashEquilibrium S U θ K a ↔
      a = bestResponseOp hU hG hmeas θ (kernelVectorL2CLM H K a) := by
  have hS := ((assumptionGraphon_iff S U).mp hG).1
  rw [isGraphonNashEquilibrium_iff]
  constructor
  · rintro ⟨hmem, hmax⟩; rw [Lp.ext_iff]
    filter_upwards [hmem, hmax,
      coeFn_bestResponseOp hU hG hmeas θ (kernelVectorL2CLM H K a)] with x hx hx_max hB
    rw [hB]; exact eq_pointwiseBestResp_of_isMaxOn (hS x).1 (hS x).2.2 (hS x).2.1 hU hx hx_max
  · intro heq; rw [heq]
    have hcoe := coeFn_bestResponseOp hU hG hmeas θ (kernelVectorL2CLM H K a)
    exact ⟨by filter_upwards [hcoe] with x hx; rw [hx]
              exact (pointwiseBestResp_spec (hS x).1 (hS x).2.2 (hS x).2.1 hU _ _).1,
           by filter_upwards [hcoe] with x hx; rw [hx, ← heq]
              exact (pointwiseBestResp_spec (hS x).1 (hS x).2.2 (hS x).2.1 hU _ _).2⟩

/-- **Lemma 5.2 (`lemma:B_theta`)**: joint Lipschitz continuity, almost-everywhere optimality in
$L^2([0, 1]; H)$, and uniform $L^2$-norm bound under `AssumptionAx S M` for `bestResponseOp`. -/
theorem lemma_B_theta {S : unitInterval → Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ : ℝ}
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon S U)
    (hmeas : BestRespMeasurable hU hG) :
    (∀ z₁ z₂ θ₁ θ₂ : Lp H 2 (volume : Measure unitInterval),
      ‖bestResponseOp hU hG hmeas θ₁ z₁ - bestResponseOp hU hG hmeas θ₂ z₂‖ ≤
        α_U⁻¹ * (ℓ_U * ‖z₁ - z₂‖ + ℓ_θ * ‖θ₁ - θ₂‖)) ∧
    (∀ z θ : Lp H 2 (volume : Measure unitInterval),
      ∀ᵐ x ∂(volume : Measure unitInterval),
        bestResponseOp hU hG hmeas θ z x ∈ S x ∧
        IsMaxOn (fun b ↦ U b (z x) (θ x)) (S x) (bestResponseOp hU hG hmeas θ z x)) ∧
    (∀ {M : ℝ}, AssumptionAx S M → ∀ z θ : Lp H 2 (volume : Measure unitInterval),
      ‖bestResponseOp hU hG hmeas θ z‖ ≤ M) := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨hα, hℓU, hℓθ, _⟩
  have hS := ((assumptionGraphon_iff S U).mp hG).1
  refine ⟨fun z₁ z₂ θ₁ θ₂ ↦ ?_, fun z θ ↦ ?_, fun {M} hAx z θ ↦ ?_⟩
  · have hbound := norm_lp_le_of_ae_norm_le_linear
      (f := bestResponseOp hU hG hmeas θ₁ z₁ - bestResponseOp hU hG hmeas θ₂ z₂)
      (g₁ := z₁ - z₂) (g₂ := θ₁ - θ₂) (c₁ := α_U⁻¹ * ℓ_U) (c₂ := α_U⁻¹ * ℓ_θ)
      (by positivity) (by positivity) (by
        filter_upwards [Lp.coeFn_sub (bestResponseOp hU hG hmeas θ₁ z₁)
          (bestResponseOp hU hG hmeas θ₂ z₂), coeFn_bestResponseOp hU hG hmeas θ₁ z₁,
          coeFn_bestResponseOp hU hG hmeas θ₂ z₂, Lp.coeFn_sub z₁ z₂,
          Lp.coeFn_sub θ₁ θ₂] with x hsub hB₁ hB₂ hz hθ
        rw [hsub, Pi.sub_apply, hB₁, hB₂, hz, hθ, Pi.sub_apply, Pi.sub_apply]
        have hpt := norm_pointwiseBestResp_sub_le (hS x).1 (hS x).2.2 (hS x).2.1 hU
          (z₁ x) (z₂ x) (θ₁ x) (θ₂ x)
        linarith)
    linarith
  · filter_upwards [coeFn_bestResponseOp hU hG hmeas θ z] with x hx
    rw [hx]; exact pointwiseBestResp_spec (hS x).1 (hS x).2.2 (hS x).2.1 hU (z x) (θ x)
  · have hAx' := (assumptionAx_iff S M).mp hAx
    have hM : 0 ≤ M := by
      obtain ⟨v, hv⟩ := (hS 0).1
      exact (norm_nonneg v).trans (mem_boundedActionBall_iff.mp (hAx' 0 hv))
    refine norm_lp_le_of_ae_norm_le_const hM ?_
    filter_upwards [coeFn_bestResponseOp hU hG hmeas θ z] with x hx
    rw [hx]
    exact mem_boundedActionBall_iff.mp
      (hAx' x (pointwiseBestResp_spec (hS x).1 (hS x).2.2 (hS x).2.1 hU (z x) (θ x)).1)

/-- **Counterexample to unguarded heterogeneous `lemma:B_theta`(ii) and `thm:NE`**: in any
nontrivial real Hilbert space `H` (in particular `ActionSpace boolConstFiltration
boolUniformMeasure 1`), without measurability of `x ↦ S x`, `AssumptionU`, `AssumptionGraphon`,
and `AssumptionAx S 1` hold for `U a z θ = -(1/2) ‖a‖^2 + ⟪a, θ⟫`, yet `BestRespMeasurable` fails
and the graphon game with `W = 0` admits **no** `L^2([0, 1]; H)` Nash equilibrium. -/
theorem counterexample_nonmeasurable_heterogeneous_actionSets [Nontrivial H] :
    ∃ (S : unitInterval → Set H) (U : H → H → H → ℝ)
      (W : GraphonSpace) (θ : Lp H 2 (volume : Measure unitInterval))
      (hU : AssumptionU U 1 0 1) (hG : AssumptionGraphon S U),
      AssumptionAx S 1 ∧
      (0 : ℝ) * graphonLargestEigenvalue W.toSymmKernel < 1 ∧
      ¬ BestRespMeasurable hU hG ∧
      ¬ ∃ aBar : Lp H 2 (volume : Measure unitInterval),
        IsGraphonNashEquilibrium S U θ W.toSymmKernel aBar := by
  classical
  obtain ⟨V, hV⟩ := exists_not_nullMeasurableSet_unitInterval
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
  let e : H := ‖u₀‖⁻¹ • u₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]
  have he_ne : e ≠ 0 := fun h ↦ by rw [h, norm_zero] at he_norm; norm_num at he_norm
  let S : unitInterval → Set H := fun x ↦ if x ∈ V then {0} else boundedActionBall (H := H) 1
  let U : H → H → H → ℝ := lqUtility (H := H) (0 : ℝ) (fun _ _ ↦ 0)
  let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 0
  let θ : Lp H 2 (volume : Measure unitInterval) := Lp.const 2 volume e
  have hU : AssumptionU U 1 0 1 := by
    simpa only [abs_zero] using assumptionU_lqUtility (H := H) (0 : ℝ) (fun _ _ ↦ 0)
  have hG : AssumptionGraphon S U := by
    rw [assumptionGraphon_iff]; refine ⟨fun x ↦ ?_, 0, 0, 0, ?_⟩
    · dsimp only [S]; split_ifs
      · exact ⟨⟨0, rfl⟩, convex_singleton 0, isClosed_singleton⟩
      · exact ⟨nonempty_boundedActionBall zero_le_one, convex_boundedActionBall 1,
          isClosed_boundedActionBall 1⟩
    · filter_upwards [Lp.coeFn_zero H 2 (volume : Measure unitInterval)] with x hx
      rw [hx, Pi.zero_apply]
      refine ⟨by dsimp only [S]; split_ifs <;> simp [zero_mem_boundedActionBall zero_le_one],
        fun b _ ↦ ?_⟩
      simp only [U, lqUtility_apply, smul_zero, add_zero, inner_zero_right,
        norm_zero, zero_pow two_ne_zero, mul_zero, sub_self, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg (by norm_num) (sq_nonneg ‖b‖))
  have hAx : AssumptionAx S 1 := by
    rw [assumptionAx_iff]; intro x; dsimp only [S]; split_ifs
    · intro b hb; rw [Set.mem_singleton_iff.mp hb]; exact zero_mem_boundedActionBall zero_le_one
    · exact Subset.rfl
  have hmax_eq : ∀ (x : unitInterval) (z a : H),
      a ∈ S x → IsMaxOn (fun b ↦ U b z e) (S x) a → a = if x ∈ V then (0 : H) else e := by
    intro x z a hmem hmax; dsimp only [S] at hmem hmax; split_ifs with hxV
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hxV hn)] at hmem
      exact Set.mem_singleton_iff.mp hmem
    · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hxV)] at hmax
      have hle : U e z e ≤ U a z e :=
        hmax (mem_boundedActionBall_iff.mpr he_norm.le)
      simp only [U, lqUtility_apply, zero_smul, add_zero, real_inner_self_eq_norm_sq,
        he_norm] at hle
      have hsq : ‖a - e‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, he_norm]; linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
        (by nlinarith [norm_nonneg (a - e)]) (norm_nonneg (a - e))))
  have hnot_meas : ¬ AEStronglyMeasurable
      (fun x : unitInterval ↦ if x ∈ V then (0 : H) else e) (volume : Measure unitInterval) := by
    intro hm
    have hmR : AEStronglyMeasurable
        (fun x : unitInterval ↦ ⟪e, if x ∈ V then (0 : H) else e⟫_ℝ)
        (volume : Measure unitInterval) :=
      (innerSL ℝ e).continuous.comp_aestronglyMeasurable hm
    have hpre : (fun x : unitInterval ↦ ⟪e, if x ∈ V then (0 : H) else e⟫_ℝ) ⁻¹'
        ({0} : Set ℝ) = V := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      split_ifs with hxV
      · simp [hxV]
      · simp [hxV, he_norm]
    exact hV (hpre ▸ hmR.aemeasurable.nullMeasurable (measurableSet_singleton (0 : ℝ)))
  refine ⟨S, U, W, θ, hU, hG, hAx, by norm_num, ?_, ?_⟩
  · intro hmeas
    refine hnot_meas ((hmeas 0 θ).congr ?_)
    filter_upwards [Lp.coeFn_const 2 (volume : Measure unitInterval) e] with x hθx
    have hθx' : θ x = e := hθx
    have hsp := pointwiseBestResp_spec (((assumptionGraphon_iff S U).mp hG).1 x).1
      (((assumptionGraphon_iff S U).mp hG).1 x).2.2
      (((assumptionGraphon_iff S U).mp hG).1 x).2.1 hU ((0 : Lp H 2 volume) x) (θ x)
    exact hmax_eq x ((0 : Lp H 2 volume) x) _ hsp.1 (by rw [← hθx']; exact hsp.2)
  · rintro ⟨aBar, haBar⟩
    rw [isGraphonNashEquilibrium_iff] at haBar
    refine hnot_meas ((Lp.aestronglyMeasurable aBar).congr ?_)
    filter_upwards [haBar.1, haBar.2,
      Lp.coeFn_const 2 (volume : Measure unitInterval) e] with x hmem hmax hθx
    rw [hθx] at hmax
    exact hmax_eq x (kernelVectorL2CLM H W.toSymmKernel aBar x) (aBar x) hmem hmax

/-! ### 4. Theorem 2.9 (`thm:NE`) and Corollary 2.11 (`cor:NE-network`) -/

private theorem existsUnique_graphonNE_of_opNorm {S : unitInterval → Set H} {U : H → H → H → ℝ}
    {α_U ℓ_U ℓ_θ : ℝ} (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon S U)
    (hmeas : BestRespMeasurable hU hG) (θ : Lp H 2 (volume : Measure unitInterval))
    (K : KernelSpace) (hcontr : ℓ_U * ‖kernelIntegralCLM K‖ < α_U) :
    ∃! aBar : Lp H 2 (volume : Measure unitInterval),
      IsGraphonNashEquilibrium S U θ K aBar := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨hα, hℓU, _, _⟩
  let Φ : Lp H 2 (volume : Measure unitInterval) → Lp H 2 (volume : Measure unitInterval) :=
    fun a ↦ bestResponseOp hU hG hmeas θ (kernelVectorL2CLM H K a)
  let q : ℝ≥0 := Real.toNNReal (α_U⁻¹ * (ℓ_U * ‖kernelIntegralCLM K‖))
  have hq_nn : 0 ≤ α_U⁻¹ * (ℓ_U * ‖kernelIntegralCLM K‖) := by positivity
  have hq_lt : q < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ hq_nn, inv_mul_lt_iff₀ hα, mul_one]
    exact hcontr
  have hΦ_lip : LipschitzWith q Φ := by
    rw [lipschitzWith_iff_dist_le_mul]; intro a₁ a₂
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hq_nn]
    have h1 := (lemma_B_theta hU hG hmeas).1
      (kernelVectorL2CLM H K a₁) (kernelVectorL2CLM H K a₂) θ θ
    rw [sub_self, norm_zero, mul_zero, add_zero, ← map_sub] at h1
    calc ‖Φ a₁ - Φ a₂‖ ≤ α_U⁻¹ * (ℓ_U * ‖kernelVectorL2CLM H K (a₁ - a₂)‖) := h1
      _ ≤ α_U⁻¹ * (ℓ_U * (‖kernelIntegralCLM K‖ * ‖a₁ - a₂‖)) := by
          gcongr; exact norm_kernelVectorL2CLM_apply_le K (a₁ - a₂)
      _ = α_U⁻¹ * (ℓ_U * ‖kernelIntegralCLM K‖) * ‖a₁ - a₂‖ := by ring
  have hcw : ContractingWith q Φ := ⟨hq_lt, hΦ_lip⟩
  refine ⟨ContractingWith.fixedPoint Φ hcw, ?_, fun a ha ↦ ?_⟩
  · dsimp only; rw [isGraphonNashEquilibrium_iff_eq_bestResponseOp hU hG hmeas θ K]
    exact (ContractingWith.fixedPoint_isFixedPt hcw).eq.symm
  · dsimp only at ha; rw [isGraphonNashEquilibrium_iff_eq_bestResponseOp hU hG hmeas θ K] at ha
    exact ContractingWith.fixedPoint_unique hcw ha.symm

/-- **Theorem 2.9 for general symmetric kernels and homogeneous action sets**. -/
theorem thm_ne_kernel_homogeneous {S₀ : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ : ℝ}
    (hSne : S₀.Nonempty) (hScl : IsClosed S₀) (hSconv : Convex ℝ S₀)
    (hU : AssumptionU U α_U ℓ_U ℓ_θ)
    (θ : Lp H 2 (volume : Measure unitInterval)) (K : KernelSpace)
    (hcontr : ℓ_U * ‖kernelIntegralCLM K‖ < α_U) :
    ∃! aBar : Lp H 2 (volume : Measure unitInterval),
      IsGraphonNashEquilibrium (fun _ ↦ S₀) U θ K aBar :=
  existsUnique_graphonNE_of_opNorm hU (assumptionGraphon_const hSne hScl hSconv hU)
    (fun z θ' ↦ aestronglyMeasurable_pointwiseBestResp_const hSne hScl hSconv hU
      (Lp.aestronglyMeasurable z) (Lp.aestronglyMeasurable θ')) θ K hcontr

/-- **Theorem 2.9 (`thm:NE`) for homogeneous action sets** (parts (i) and (ii), requiring no
auxiliary measurability assumption). -/
theorem thm_ne_homogeneous {S₀ : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ : ℝ}
    (hSne : S₀.Nonempty) (hScl : IsClosed S₀) (hSconv : Convex ℝ S₀)
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (θ : Lp H 2 (volume : Measure unitInterval)) :
    (∀ W : GraphonSpace, ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U →
      ∃! aBar : Lp H 2 (volume : Measure unitInterval),
        IsGraphonNashEquilibrium (fun _ ↦ S₀) U θ W.toSymmKernel aBar) ∧
    (ℓ_U < α_U → ∀ W : GraphonSpace,
      ∃! aBar : Lp H 2 (volume : Measure unitInterval),
        IsGraphonNashEquilibrium (fun _ ↦ S₀) U θ W.toSymmKernel aBar) := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨_, hℓU, _, _⟩
  refine ⟨fun W hW ↦ ?_, fun hlt W ↦ ?_⟩
  · rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm] at hW
    exact thm_ne_kernel_homogeneous hSne hScl hSconv hU θ W.toSymmKernel hW
  · have hle : ℓ_U * ‖kernelIntegralCLM W.toSymmKernel‖ ≤ ℓ_U * 1 :=
      mul_le_mul_of_nonneg_left (norm_kernelIntegralCLM_graphon_le_one W) hℓU
    exact thm_ne_kernel_homogeneous hSne hScl hSconv hU θ W.toSymmKernel (by linarith)

/-- **Theorem 2.9 (`thm:NE`) for general heterogeneous action sets** (parts (i) and (ii)) under
the sharp measurability hypothesis `BestRespMeasurable hU hG`, without requiring separability of
the action sets. -/
theorem thm_ne_of_bestRespMeasurable {S : unitInterval → Set H} {U : H → H → H → ℝ}
    {α_U ℓ_U ℓ_θ : ℝ} (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon S U)
    (hmeas : BestRespMeasurable hU hG) (θ : Lp H 2 (volume : Measure unitInterval)) :
    (∀ W : GraphonSpace, ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U →
      ∃! aBar : Lp H 2 (volume : Measure unitInterval),
        IsGraphonNashEquilibrium S U θ W.toSymmKernel aBar) ∧
    (ℓ_U < α_U → ∀ W : GraphonSpace,
      ∃! aBar : Lp H 2 (volume : Measure unitInterval),
        IsGraphonNashEquilibrium S U θ W.toSymmKernel aBar) := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨_, hℓU, _, _⟩
  refine ⟨fun W hW ↦ ?_, fun hlt W ↦ ?_⟩
  · rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm] at hW
    exact existsUnique_graphonNE_of_opNorm hU hG hmeas θ W.toSymmKernel hW
  · have hle : ℓ_U * ‖kernelIntegralCLM W.toSymmKernel‖ ≤ ℓ_U * 1 :=
      mul_le_mul_of_nonneg_left (norm_kernelIntegralCLM_graphon_le_one W) hℓU
    exact existsUnique_graphonNE_of_opNorm hU hG hmeas θ W.toSymmKernel (by linarith)

/-- **Theorem 2.9 (`thm:NE`) for general heterogeneous action sets** (parts (i) and (ii), under
`MeasurableActionSets S`). -/
theorem thm_ne {S : unitInterval → Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ : ℝ}
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon S U)
    (hMeas : MeasurableActionSets S) (θ : Lp H 2 (volume : Measure unitInterval)) :
    (∀ W : GraphonSpace, ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U →
      ∃! aBar : Lp H 2 (volume : Measure unitInterval),
        IsGraphonNashEquilibrium S U θ W.toSymmKernel aBar) ∧
    (ℓ_U < α_U → ∀ W : GraphonSpace,
      ∃! aBar : Lp H 2 (volume : Measure unitInterval),
        IsGraphonNashEquilibrium S U θ W.toSymmKernel aBar) :=
  thm_ne_of_bestRespMeasurable hU hG (fun z θ' ↦
    aestronglyMeasurable_pointwiseBestResp_of_measurableActionSets
      ((assumptionGraphon_iff S U).mp hG).1 hMeas hU
      (Lp.aestronglyMeasurable z) (Lp.aestronglyMeasurable θ')) θ

/-- **Corollary 2.11 for entrywise nonnegative symmetric matrices**. -/
theorem cor_ne_network_of_nonneg {N : ℕ} [NeZero N]
    {S : Fin N → Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ : ℝ}
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hS : AssumptionNetwork S)
    (θ : Fin N → H) (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm)
    (hG_nn : ∀ i j, 0 ≤ G i j)
    (hcond : ℓ_U * (Matrix.isHermitian_iff_isSymm.mpr hG).eigenvalues₀ ⟨0, Fintype.card_pos⟩ <
      α_U * (N : ℝ)) :
    ∃! aBar : Fin N → H, IsNetworkNashEquilibrium S U θ G aBar := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨hα, hℓU, _, _⟩
  have hS' := (assumptionNetwork_iff S).mp hS
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set K := symmKernelOfSymmMatrix G hG
  have hop : ‖kernelIntegralCLM K‖ =
      (N : ℝ)⁻¹ * (Matrix.isHermitian_iff_isSymm.mpr hG).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [← kernelLargestEigenvalue_eq_norm_of_nonneg _ (fun x y ↦ by
      rw [symmKernelOfSymmMatrix_apply]; exact hG_nn _ _),
      kernelLargestEigenvalue_symmKernelOfSymmMatrix_of_nonneg G hG hG_nn]
  have hcontr : ℓ_U * ‖kernelIntegralCLM K‖ < α_U := by
    rw [hop, ← mul_assoc, mul_comm ℓ_U (N : ℝ)⁻¹, mul_assoc, inv_mul_lt_iff₀ hNpos]; linarith
  let Φ : PiLp 2 (fun _ : Fin N ↦ H) → PiLp 2 (fun _ : Fin N ↦ H) := fun a ↦
    WithLp.toLp 2 fun i ↦
      pointwiseBestResp (hS' i).1 (hS' i).2.2 (hS' i).2.1 hU (networkAggregate G a.ofLp i) (θ i)
  have hstep_norm : ∀ a : PiLp 2 (fun _ : Fin N ↦ H),
      ‖stepProfile a.ofLp‖ = Real.sqrt (N : ℝ)⁻¹ * ‖a‖ := fun a ↦
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hNpos.le), PiLp.norm_sq_eq_of_L2,
        norm_stepProfile_sq])
  have hGstep := assumptionGraphon_step hS hU
  have hmeas_step : BestRespMeasurable hU hGstep := fun z θ' ↦
    aestronglyMeasurable_pointwiseBestResp_step hS hU
      (Lp.aestronglyMeasurable z) (Lp.aestronglyMeasurable θ')
  have hstep_Φ : ∀ a : PiLp 2 (fun _ : Fin N ↦ H),
      stepProfile (Φ a).ofLp = bestResponseOp hU hGstep hmeas_step (stepProfile θ)
        (kernelVectorL2CLM H K (stepProfile a.ofLp)) := fun a ↦ by
    rw [kernelVectorL2CLM_symmKernelOfSymmMatrix_stepProfile, Lp.ext_iff]
    filter_upwards [coeFn_stepProfile (Φ a).ofLp,
      coeFn_bestResponseOp hU hGstep hmeas_step (stepProfile θ)
        (stepProfile (networkAggregate G a.ofLp)),
      coeFn_stepProfile (networkAggregate G a.ofLp), coeFn_stepProfile θ] with x hx hB hz hθx
    rw [hx, hB, hz, hθx]
  let q : ℝ≥0 := Real.toNNReal (α_U⁻¹ * (ℓ_U * ‖kernelIntegralCLM K‖))
  have hq_nn : 0 ≤ α_U⁻¹ * (ℓ_U * ‖kernelIntegralCLM K‖) := by positivity
  have hq_lt : q < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ hq_nn, inv_mul_lt_iff₀ hα, mul_one]
    exact hcontr
  have hΦ_lip : LipschitzWith q Φ := by
    rw [lipschitzWith_iff_dist_le_mul]; intro a₁ a₂
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hq_nn]
    have h1 : Real.sqrt (N : ℝ)⁻¹ * ‖Φ a₁ - Φ a₂‖ =
        ‖stepProfile (Φ a₁).ofLp - stepProfile (Φ a₂).ofLp‖ := by
      rw [← stepProfile_sub, ← hstep_norm (Φ a₁ - Φ a₂)]; rfl
    have hB := (lemma_B_theta hU hGstep hmeas_step).1
      (kernelVectorL2CLM H K (stepProfile a₁.ofLp))
      (kernelVectorL2CLM H K (stepProfile a₂.ofLp)) (stepProfile θ) (stepProfile θ)
    rw [sub_self, norm_zero, mul_zero, add_zero, ← map_sub, ← stepProfile_sub,
      ← hstep_Φ a₁, ← hstep_Φ a₂] at hB
    have hop_le := norm_kernelVectorL2CLM_apply_le K (stepProfile (a₁.ofLp - a₂.ofLp))
    rw [show ‖stepProfile (a₁.ofLp - a₂.ofLp)‖ = Real.sqrt (N : ℝ)⁻¹ * ‖a₁ - a₂‖ by
      simpa using hstep_norm (a₁ - a₂)] at hop_le
    have h2 : ‖stepProfile (Φ a₁).ofLp - stepProfile (Φ a₂).ofLp‖ ≤
        α_U⁻¹ * (ℓ_U * (‖kernelIntegralCLM K‖ * (Real.sqrt (N : ℝ)⁻¹ * ‖a₁ - a₂‖))) :=
      hB.trans (by gcongr)
    exact le_of_mul_le_mul_left (by linarith) (Real.sqrt_pos.mpr (inv_pos.mpr hNpos))
  have hcw : ContractingWith q Φ := ⟨hq_lt, hΦ_lip⟩
  have hne_iff : ∀ a : Fin N → H,
      IsNetworkNashEquilibrium S U θ G a ↔ Φ (WithLp.toLp 2 a) = WithLp.toLp 2 a := fun a ↦ by
    rw [isNetworkNashEquilibrium_iff]
    constructor
    · rintro ⟨hmem, hmax⟩; ext i
      exact (eq_pointwiseBestResp_of_isMaxOn (hS' i).1 (hS' i).2.2 (hS' i).2.1 hU
        (hmem i) (hmax i)).symm
    · intro hfix
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [show a i = (Φ (WithLp.toLp 2 a)).ofLp i by rw [hfix]]
        exact (pointwiseBestResp_spec (hS' i).1 (hS' i).2.2 (hS' i).2.1 hU _ _).1
      · rw [show a i = (Φ (WithLp.toLp 2 a)).ofLp i by rw [hfix]]
        exact (pointwiseBestResp_spec (hS' i).1 (hS' i).2.2 (hS' i).2.1 hU _ _).2
  exact ⟨(ContractingWith.fixedPoint Φ hcw).ofLp,
    (hne_iff _).mpr (ContractingWith.fixedPoint_isFixedPt hcw).eq, fun a ha ↦
    congrArg WithLp.ofLp (ContractingWith.fixedPoint_unique hcw ((hne_iff a).mp ha))⟩

/-- **Corollary 2.11 (`cor:NE-network`)** (parts (i) and (ii)). -/
theorem cor_ne_network {N : ℕ} [NeZero N] {S : Fin N → Set H} {U : H → H → H → ℝ}
    {α_U ℓ_U ℓ_θ : ℝ} (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hS : AssumptionNetwork S)
    (θ : Fin N → H) :
    (∀ (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm),
      (∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1) →
      ℓ_U * (Matrix.isHermitian_iff_isSymm.mpr hG).eigenvalues₀ ⟨0, Fintype.card_pos⟩ <
        α_U * (N : ℝ) →
      ∃! aBar : Fin N → H, IsNetworkNashEquilibrium S U θ G aBar) ∧
    (ℓ_U < α_U →
      ∀ (G : Matrix (Fin N) (Fin N) ℝ), G.IsSymm →
        (∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1) →
        ∃! aBar : Fin N → H, IsNetworkNashEquilibrium S U θ G aBar) := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨_, hℓU, _, _⟩
  refine ⟨fun G hG h01 hcond ↦
    cor_ne_network_of_nonneg hU hS θ G hG (fun i j ↦ (h01 i j).1) hcond,
    fun hlt G hG h01 ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlamN : (Matrix.isHermitian_iff_isSymm.mpr hG).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ N := by
    have hle : (N : ℝ)⁻¹ *
        (Matrix.isHermitian_iff_isSymm.mpr hG).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 1 := by
      rw [← kernelLargestEigenvalue_graphonOfSymmMatrix G hG h01]
      exact kernelLargestEigenvalue_graphon_le_one (graphonOfSymmMatrix G hG h01)
    rwa [inv_mul_le_iff₀ hNpos, mul_one] at hle
  exact cor_ne_network_of_nonneg hU hS θ G hG (fun i j ↦ (h01 i j).1)
    ((mul_le_mul_of_nonneg_left hlamN hℓU).trans_lt (mul_lt_mul_of_pos_right hlt hNpos))

/-! ### 5. Proposition 5.3 (`prop:continuity`) and Theorem 2.14 (`thm:convergence`) -/

/-- **Proposition 5.3 (`prop:continuity`) for general symmetric kernels**: sensitivity of graphon
Nash equilibria with respect to kernel operator-norm and heterogeneity perturbations. -/
theorem prop_continuity_kernel {S : unitInterval → Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ M : ℝ}
    (hSconv : ∀ x, Convex ℝ (S x)) (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hAx : AssumptionAx S M)
    {K K' : KernelSpace} {θ θ' aBar aBar' : Lp H 2 (volume : Measure unitInterval)}
    (hcontr : ℓ_U * ‖kernelIntegralCLM K‖ < α_U)
    (haBar : IsGraphonNashEquilibrium S U θ K aBar)
    (haBar' : IsGraphonNashEquilibrium S U θ' K' aBar') :
    ‖aBar - aBar'‖ ≤
      (α_U - ℓ_U * ‖kernelIntegralCLM K‖)⁻¹ *
        (ℓ_U * M * ‖kernelIntegralCLM (K - K')‖ + ℓ_θ * ‖θ - θ'‖) := by
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨hα, hℓU, hℓθ, _⟩
  rw [isGraphonNashEquilibrium_iff] at haBar haBar'
  have hAx' := (assumptionAx_iff S M).mp hAx
  have hM : 0 ≤ M := by
    obtain ⟨x, hx⟩ := Filter.Eventually.exists haBar'.1
    exact (norm_nonneg (aBar' x)).trans (mem_boundedActionBall_iff.mp (hAx' x hx))
  have haBar'_norm : ‖aBar'‖ ≤ M := norm_lp_le_of_ae_norm_le_const hM (by
    filter_upwards [haBar'.1] with x hx; exact mem_boundedActionBall_iff.mp (hAx' x hx))
  have hstep1 : ‖aBar - aBar'‖ ≤
      (α_U⁻¹ * ℓ_U) * ‖kernelVectorL2CLM H K aBar - kernelVectorL2CLM H K' aBar'‖ +
      (α_U⁻¹ * ℓ_θ) * ‖θ - θ'‖ := by
    refine norm_lp_le_of_ae_norm_le_linear (by positivity) (by positivity) ?_
    filter_upwards [haBar.1, haBar.2, haBar'.1, haBar'.2, Lp.coeFn_sub aBar aBar',
      Lp.coeFn_sub (kernelVectorL2CLM H K aBar) (kernelVectorL2CLM H K' aBar'),
      Lp.coeFn_sub θ θ'] with x hm1 hmax1 hm2 hmax2 ha hz hθ
    rw [ha, hz, hθ, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
    have hpt := norm_sub_le_of_isMaxOn_assumptionU (hSconv x) hU hm1 hm2 hmax1 hmax2
    linarith
  have hagg : ‖kernelVectorL2CLM H K aBar - kernelVectorL2CLM H K' aBar'‖ ≤
      ‖kernelIntegralCLM K‖ * ‖aBar - aBar'‖ + ‖kernelIntegralCLM (K - K')‖ * M := by
    rw [show kernelVectorL2CLM H K aBar - kernelVectorL2CLM H K' aBar' =
        kernelVectorL2CLM H K (aBar - aBar') + kernelVectorL2CLM H (K - K') aBar' by
      rw [map_sub, kernelVectorL2CLM_sub, FunLike.coe_sub, Pi.sub_apply]; abel]
    calc ‖kernelVectorL2CLM H K (aBar - aBar') + kernelVectorL2CLM H (K - K') aBar'‖
        ≤ ‖kernelVectorL2CLM H K (aBar - aBar')‖ + ‖kernelVectorL2CLM H (K - K') aBar'‖ :=
          norm_add_le _ _
      _ ≤ ‖kernelIntegralCLM K‖ * ‖aBar - aBar'‖ + ‖kernelIntegralCLM (K - K')‖ * ‖aBar'‖ :=
          add_le_add (norm_kernelVectorL2CLM_apply_le K (aBar - aBar'))
            (norm_kernelVectorL2CLM_apply_le (K - K') aBar')
      _ ≤ ‖kernelIntegralCLM K‖ * ‖aBar - aBar'‖ + ‖kernelIntegralCLM (K - K')‖ * M := by gcongr
  have hcomb : ‖aBar - aBar'‖ ≤ (α_U⁻¹ * ℓ_U) *
      (‖kernelIntegralCLM K‖ * ‖aBar - aBar'‖ + ‖kernelIntegralCLM (K - K')‖ * M) +
      (α_U⁻¹ * ℓ_θ) * ‖θ - θ'‖ := hstep1.trans (by gcongr)
  have hmul : α_U * ‖aBar - aBar'‖ ≤
      ℓ_U * (‖kernelIntegralCLM K‖ * ‖aBar - aBar'‖ + ‖kernelIntegralCLM (K - K')‖ * M) +
      ℓ_θ * ‖θ - θ'‖ := by
    have h := mul_le_mul_of_nonneg_left hcomb hα.le
    have hsimp : α_U * ((α_U⁻¹ * ℓ_U) * (‖kernelIntegralCLM K‖ * ‖aBar - aBar'‖ +
          ‖kernelIntegralCLM (K - K')‖ * M) + (α_U⁻¹ * ℓ_θ) * ‖θ - θ'‖) =
        ℓ_U * (‖kernelIntegralCLM K‖ * ‖aBar - aBar'‖ + ‖kernelIntegralCLM (K - K')‖ * M) +
          ℓ_θ * ‖θ - θ'‖ := by field_simp [hα.ne']
    linarith
  rw [inv_mul_eq_div, le_div_iff₀' (sub_pos.mpr hcontr)]; linarith

/-- **Proposition 5.3 (`prop:continuity`)**: continuity of graphon Nash equilibria with respect to
the graphon operator norm and the heterogeneity profile. -/
theorem prop_continuity {S : unitInterval → Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ M : ℝ}
    (hSconv : ∀ x, Convex ℝ (S x)) (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hAx : AssumptionAx S M)
    {W W' : GraphonSpace} {θ θ' aBar aBar' : Lp H 2 (volume : Measure unitInterval)}
    (hcontr : ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U)
    (haBar : IsGraphonNashEquilibrium S U θ W.toSymmKernel aBar)
    (haBar' : IsGraphonNashEquilibrium S U θ' W'.toSymmKernel aBar') :
    ‖aBar - aBar'‖ ≤
      (α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel)⁻¹ *
        (ℓ_U * M * ‖kernelIntegralCLM (W.toSymmKernel - W'.toSymmKernel)‖ + ℓ_θ * ‖θ - θ'‖) := by
  rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_graphon_eq_norm] at hcontr ⊢
  exact prop_continuity_kernel hSconv hU hAx hcontr haBar haBar'

/-- **Theorem 2.14 (`thm:convergence`)**: convergence of finite-network Nash equilibria to the
unique graphon Nash equilibrium under cut-norm convergence of the step graphons and $L^2$
convergence of the step heterogeneity profiles. -/
theorem thm_convergence {S₀ : Set H} {U : H → H → H → ℝ} {α_U ℓ_U ℓ_θ M : ℝ}
    (hU : AssumptionU U α_U ℓ_U ℓ_θ) (hG : AssumptionGraphon (fun _ ↦ S₀) U)
    (hAx : AssumptionAx (fun _ ↦ S₀) M)
    (W : GraphonSpace) (θ : Lp H 2 (volume : Measure unitInterval))
    (hcontr : ℓ_U * graphonLargestEigenvalue W.toSymmKernel < α_U)
    (aBar : Lp H 2 (volume : Measure unitInterval))
    (haBar : IsGraphonNashEquilibrium (fun _ ↦ S₀) U θ W.toSymmKernel aBar)
    (G : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    (hG_symm : ∀ N, (G N).IsSymm) (hG_01 : ∀ N i j, G N i j ∈ Set.Icc (0 : ℝ) 1)
    (θN : (N : ℕ) → Fin N → H)
    (hG_conv : Tendsto (fun N : ℕ ↦ graphonCutNorm (W.toSymmKernel -
        (stepGraphon (G (N + 1)) (hG_symm (N + 1)) (hG_01 (N + 1))).toSymmKernel)) atTop (𝓝 0))
    (hθ_conv : Tendsto (fun N : ℕ ↦ ‖θ - stepProfile (θN (N + 1))‖) atTop (𝓝 0)) :
    let C_W : ℝ := Real.sqrt 8 * ℓ_U * M / (α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel)
    let C_θ : ℝ := ℓ_θ / (α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel)
    (∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      (∃! aBarN : Fin N → H, IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N) (G N) aBarN) ∧
      ∀ aBarN : Fin N → H, IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N) (G N) aBarN →
        ‖aBar - stepProfile aBarN‖ ≤
          C_W * Real.sqrt (graphonCutNorm (W.toSymmKernel -
            (stepGraphon (G N) (hG_symm N) (hG_01 N)).toSymmKernel)) +
          C_θ * ‖θ - stepProfile (θN N)‖) ∧
    Tendsto (fun N : ℕ ↦ C_W * Real.sqrt (graphonCutNorm (W.toSymmKernel -
        (stepGraphon (G (N + 1)) (hG_symm (N + 1)) (hG_01 (N + 1))).toSymmKernel)) +
      C_θ * ‖θ - stepProfile (θN (N + 1))‖) atTop (𝓝 0) ∧
    (∀ aBarSeq : (N : ℕ) → Fin (N + 1) → H,
      (∀ᶠ N in atTop,
        IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN (N + 1)) (G (N + 1)) (aBarSeq N)) →
      Tendsto (fun N : ℕ ↦ ‖aBar - stepProfile (aBarSeq N)‖) atTop (𝓝 0)) := by
  dsimp only
  rcases (assumptionU_iff U α_U ℓ_U ℓ_θ).mp hU with ⟨hα, hℓU, hℓθ, _⟩
  have hS0 := ((assumptionGraphon_iff (fun _ ↦ S₀) U).mp hG).1 0
  have hM : 0 ≤ M := by
    obtain ⟨v, hv⟩ := hS0.1
    exact (norm_nonneg v).trans
      (mem_boundedActionBall_iff.mp (((assumptionAx_iff (fun _ ↦ S₀) M).mp hAx) 0 hv))
  set C_W : ℝ := Real.sqrt 8 * ℓ_U * M / (α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel)
  set C_θ : ℝ := ℓ_θ / (α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel)
  let Wn : ℕ → GraphonSpace := fun k ↦ stepGraphon (G (k + 1)) (hG_symm (k + 1)) (hG_01 (k + 1))
  have hlam_tend : Tendsto (fun k : ℕ ↦ graphonLargestEigenvalue (Wn k).toSymmKernel)
      atTop (𝓝 (graphonLargestEigenvalue W.toSymmKernel)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt8 : Tendsto (fun k : ℕ ↦ Real.sqrt (8 * graphonCutNorm
        (W.toSymmKernel - (Wn k).toSymmKernel))) atTop (𝓝 0) := by
      simpa only [mul_zero, Real.sqrt_zero] using (hG_conv.const_mul (8 : ℝ)).sqrt
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsqrt8
    rw [Real.norm_eq_abs, abs_sub_comm, graphonLargestEigenvalue_def,
      graphonLargestEigenvalue_def, graphonCutNorm_def]
    exact abs_kernelLargestEigenvalue_graphon_sub_le_sqrt_eight_mul_cutNorm W (Wn k)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    ((hlam_tend.const_mul ℓ_U).eventually (gt_mem_nhds hcontr))
  have hrhs_tend : Tendsto (fun k : ℕ ↦
        C_W * Real.sqrt (graphonCutNorm (W.toSymmKernel - (Wn k).toSymmKernel)) +
        C_θ * ‖θ - stepProfile (θN (k + 1))‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, add_zero] using
      ((hG_conv.sqrt).const_mul C_W).add (hθ_conv.const_mul C_θ)
  have hmain : ∀ (N : ℕ) [NeZero N], M₀ + 1 ≤ N →
      (∃! aBarN : Fin N → H, IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N) (G N) aBarN) ∧
      ∀ aBarN : Fin N → H, IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N) (G N) aBarN →
        ‖aBar - stepProfile aBarN‖ ≤
          C_W * Real.sqrt (graphonCutNorm
            (W.toSymmKernel - (stepGraphon (G N) (hG_symm N) (hG_01 N)).toSymmKernel)) +
          C_θ * ‖θ - stepProfile (θN N)‖ := by
    intro N _ hN
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = k + 1 := ⟨N - 1, by omega⟩
    have hlt_k := hM₀ k (by omega)
    have hNpos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hcond_k : ℓ_U * (Matrix.isHermitian_iff_isSymm.mpr (hG_symm (k + 1))).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ < α_U * ((k + 1 : ℕ) : ℝ) := by
      dsimp only [Wn] at hlt_k
      rw [graphonLargestEigenvalue_def, stepGraphon_def,
        kernelLargestEigenvalue_graphonOfSymmMatrix] at hlt_k
      rw [← mul_assoc, mul_comm ℓ_U ((k + 1 : ℕ) : ℝ)⁻¹, mul_assoc, inv_mul_lt_iff₀ hNpos] at hlt_k
      linarith
    have hSnet : AssumptionNetwork (fun _ : Fin (k + 1) ↦ S₀) :=
      (assumptionNetwork_iff _).mpr fun _ ↦ hS0
    refine ⟨(cor_ne_network hU hSnet (θN (k + 1))).1 (G (k + 1)) (hG_symm (k + 1))
      (hG_01 (k + 1)) hcond_k, fun aBarN haBarN ↦ ?_⟩
    have haBarN_g : IsGraphonNashEquilibrium (fun _ ↦ S₀) U (stepProfile (θN (k + 1)))
        (Wn k).toSymmKernel (stepProfile aBarN) := by
      dsimp only [Wn]
      rw [stepGraphon_def, toSymmKernel_graphonOfSymmMatrix, ← stepKernel_def]
      exact (prop_correspondence (fun _ ↦ S₀) U (θN (k + 1)) (G (k + 1)) (hG_symm (k + 1))
        aBarN).mp haBarN
    have hcont := prop_continuity (fun _ ↦ hS0.2.1) hU hAx hcontr haBar haBarN_g
    have hcut := norm_kernelIntegralCLM_sub_graphon_le W (Wn k)
    have hden : 0 < α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel := sub_pos.mpr hcontr
    have hstep : ‖aBar - stepProfile aBarN‖ ≤
        (α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel)⁻¹ *
          (ℓ_U * M * Real.sqrt (8 * graphonCutNorm (W.toSymmKernel - (Wn k).toSymmKernel)) +
          ℓ_θ * ‖θ - stepProfile (θN (k + 1))‖) :=
      hcont.trans (by rw [graphonCutNorm_def]; gcongr)
    rw [Real.sqrt_mul (by norm_num)] at hstep
    have heq : (α_U - ℓ_U * graphonLargestEigenvalue W.toSymmKernel)⁻¹ *
          (ℓ_U * M * (Real.sqrt 8 * Real.sqrt (graphonCutNorm
            (W.toSymmKernel - (Wn k).toSymmKernel))) +
          ℓ_θ * ‖θ - stepProfile (θN (k + 1))‖) =
        C_W * Real.sqrt (graphonCutNorm (W.toSymmKernel - (Wn k).toSymmKernel)) +
        C_θ * ‖θ - stepProfile (θN (k + 1))‖ := by dsimp only [C_W, C_θ]; ring
    linarith
  refine ⟨⟨M₀ + 1, by omega, hmain⟩, hrhs_tend, fun aBarSeq hseq ↦ ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs_tend
  filter_upwards [hseq, Filter.eventually_ge_atTop M₀] with N hN_eq hN_ge
  exact (hmain (N + 1) (by omega)).2 (aBarSeq N) hN_eq

end BestResponseOp

/-! ### 6. Concrete non-vacuity witnesses -/

/-- Non-vacuity witness for `thm_ne_homogeneous` on `ActionSpace boolConstFiltration
boolUniformMeasure 1`. -/
theorem witness_thm_ne :
    let H := ActionSpace boolConstFiltration boolUniformMeasure 1
    let S₀ : Set H := boundedActionBall 2
    let U : H → H → H → ℝ := lqUtility (1 / 2) (fun _ _ ↦ 0)
    let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
    let θ : ActionProfileSpace boolConstFiltration boolUniformMeasure 1 :=
      Lp.const 2 (volume : Measure unitInterval)
        (Lp.const 2 (progDomainMeasure boolConstFiltration boolUniformMeasure 1) (1 : ℝ))
    Nontrivial H ∧ AssumptionU U 1 (1 / 2) 1 ∧ AssumptionGraphon (fun _ ↦ S₀) U ∧
    (1 / 2 : ℝ) * graphonLargestEigenvalue W.toSymmKernel < 1 ∧
    ∃! aBar, IsGraphonNashEquilibrium (fun _ ↦ S₀) U θ W.toSymmKernel aBar := by
  dsimp only
  have hw := witness_assumptionU_graphon_ax
    (H := ActionSpace boolConstFiltration boolUniformMeasure 1)
  have hcond : (1 / 2 : ℝ) * graphonLargestEigenvalue
      (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel < 1 := by
    rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_const_one_unitInterval]; norm_num
  exact ⟨nontrivial_actionSpace_bool, hw.1, hw.2.1, hcond,
    (thm_ne_homogeneous (nonempty_boundedActionBall (by norm_num))
      (isClosed_boundedActionBall 2) (convex_boundedActionBall 2) hw.1 _).1 _ hcond⟩

/-- Heterogeneous non-vacuity witness for `thm_ne_of_bestRespMeasurable` on
`ActionSpace boolConstFiltration boolUniformMeasure 1`, using two genuinely distinct action sets
`boundedActionBall 1 ≠ boundedActionBall 2` on the two halves of `[0, 1]`. -/
theorem witness_thm_ne_heterogeneous :
    let H := ActionSpace boolConstFiltration boolUniformMeasure 1
    let S_block : Fin 2 → Set H := fun i ↦
      if i = 0 then boundedActionBall 1 else boundedActionBall 2
    let S : unitInterval → Set H := fun x ↦ S_block (cellFin 2 x)
    let U : H → H → H → ℝ := lqUtility (1 / 2) (fun _ _ ↦ 0)
    let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
    let θ : ActionProfileSpace boolConstFiltration boolUniformMeasure 1 :=
      Lp.const 2 (volume : Measure unitInterval)
        (Lp.const 2 (progDomainMeasure boolConstFiltration boolUniformMeasure 1) (1 : ℝ))
    ∃ (hU : AssumptionU U 1 (1 / 2) 1) (hG : AssumptionGraphon S U),
      Nontrivial H ∧ S_block 0 ≠ S_block 1 ∧
      BestRespMeasurable hU hG ∧
      (1 / 2 : ℝ) * graphonLargestEigenvalue W.toSymmKernel < 1 ∧
      ∃! aBar, IsGraphonNashEquilibrium S U θ W.toSymmKernel aBar := by
  dsimp only
  let H := ActionSpace boolConstFiltration boolUniformMeasure 1
  let S_block : Fin 2 → Set H := fun i ↦
    if i = 0 then boundedActionBall 1 else boundedActionBall 2
  let S : unitInterval → Set H := fun x ↦ S_block (cellFin 2 x)
  let U : H → H → H → ℝ := lqUtility (1 / 2) (fun _ _ ↦ 0)
  let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
  let u₁ : H := Lp.const 2 (progDomainMeasure boolConstFiltration boolUniformMeasure 1) (1 : ℝ)
  let θ : ActionProfileSpace boolConstFiltration boolUniformMeasure 1 :=
    Lp.const 2 (volume : Measure unitInterval) u₁
  have hU : AssumptionU U 1 (1 / 2) 1 := (witness_assumptionU_graphon_ax (H := H)).1
  have hS_net : AssumptionNetwork S_block := by
    rw [assumptionNetwork_iff]; intro i; fin_cases i
    · exact ⟨nonempty_boundedActionBall zero_le_one, convex_boundedActionBall 1,
        isClosed_boundedActionBall 1⟩
    · exact ⟨nonempty_boundedActionBall (by norm_num), convex_boundedActionBall 2,
        isClosed_boundedActionBall 2⟩
  have hG : AssumptionGraphon S U := by
    rw [assumptionGraphon_iff]
    refine ⟨fun x ↦ (assumptionNetwork_iff S_block).mp hS_net (cellFin 2 x), 0, 0, 0, ?_⟩
    filter_upwards [Lp.coeFn_zero H 2 (volume : Measure unitInterval)] with x hx
    rw [hx, Pi.zero_apply]
    refine ⟨?_, fun b _ ↦ ?_⟩
    · dsimp only [S, S_block]; split_ifs <;>
        exact zero_mem_boundedActionBall (by norm_num)
    · simp only [U, lqUtility_apply, smul_zero, add_zero, inner_zero_right,
        norm_zero, zero_pow two_ne_zero, mul_zero, sub_self, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg (by norm_num) (sq_nonneg ‖b‖))
  have hmeas : BestRespMeasurable hU hG := fun z θ' ↦
    aestronglyMeasurable_pointwiseBestResp_step hS_net hU
      (Lp.aestronglyMeasurable z) (Lp.aestronglyMeasurable θ')
  have hneq : S_block 0 ≠ S_block 1 := by
    intro h
    have : Nontrivial H := nontrivial_actionSpace_bool
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    let w : H := ((3 / 2 : ℝ) / ‖v‖) • v
    have hw_norm : ‖w‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) (norm_nonneg v)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
    have hw1 : w ∈ S_block 1 := by
      simp only [S_block, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
        mem_boundedActionBall_iff, hw_norm]
      norm_num
    rw [← h] at hw1
    simp only [S_block, ↓reduceIte, mem_boundedActionBall_iff, hw_norm] at hw1
    norm_num at hw1
  have hcond : (1 / 2 : ℝ) * graphonLargestEigenvalue W.toSymmKernel < 1 := by
    rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_const_one_unitInterval]; norm_num
  exact ⟨hU, hG, nontrivial_actionSpace_bool, hneq, hmeas, hcond,
    (thm_ne_of_bestRespMeasurable hU hG hmeas θ).1 W hcond⟩

/-- Non-vacuity witness for `thm_convergence` on `ActionSpace boolConstFiltration
boolUniformMeasure 1`. -/
theorem witness_thm_convergence :
    let H := ActionSpace boolConstFiltration boolUniformMeasure 1
    let S₀ : Set H := boundedActionBall 2
    let U : H → H → H → ℝ := lqUtility (1 / 2) (fun _ _ ↦ 0)
    let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
    let u : H := Lp.const 2 (progDomainMeasure boolConstFiltration boolUniformMeasure 1) (1 : ℝ)
    let θ : ActionProfileSpace boolConstFiltration boolUniformMeasure 1 :=
      Lp.const 2 (volume : Measure unitInterval) u
    let G : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ)
    let θN : (N : ℕ) → Fin N → H := fun _ _ ↦ u
    Nontrivial H ∧ AssumptionU U 1 (1 / 2) 1 ∧ AssumptionGraphon (fun _ ↦ S₀) U ∧
    AssumptionAx (fun _ ↦ S₀) 2 ∧ (1 / 2 : ℝ) * graphonLargestEigenvalue W.toSymmKernel < 1 ∧
    ∃ (aBar : ActionProfileSpace boolConstFiltration boolUniformMeasure 1),
      IsGraphonNashEquilibrium (fun _ ↦ S₀) U θ W.toSymmKernel aBar ∧
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∃! aBarN : Fin N → H, IsNetworkNashEquilibrium (fun _ ↦ S₀) U (θN N) (G N) aBarN := by
  dsimp only
  let H := ActionSpace boolConstFiltration boolUniformMeasure 1
  let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
  let u : H := Lp.const 2 (progDomainMeasure boolConstFiltration boolUniformMeasure 1) (1 : ℝ)
  let θ : ActionProfileSpace boolConstFiltration boolUniformMeasure 1 :=
    Lp.const 2 (volume : Measure unitInterval) u
  let G : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ)
  let θN : (N : ℕ) → Fin N → H := fun _ _ ↦ u
  have hw := witness_assumptionU_graphon_ax (H := H)
  have hcontr : (1 / 2 : ℝ) * graphonLargestEigenvalue W.toSymmKernel < 1 := by
    rw [graphonLargestEigenvalue_def, kernelLargestEigenvalue_const_one_unitInterval]; norm_num
  have hG_symm : ∀ N, (G N).IsSymm := fun _ ↦ by ext i j; rfl
  have hG_01 : ∀ N i j, G N i j ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩
  have hG_eq : ∀ N : ℕ,
      (stepGraphon (G (N + 1)) (hG_symm (N + 1)) (hG_01 (N + 1))).toSymmKernel =
        W.toSymmKernel := fun N ↦ by
    ext x y
    rw [stepGraphon_def, toSymmKernel_graphonOfSymmMatrix, symmKernelOfSymmMatrix_apply]
    simp [G, W]
  have hG_conv : Tendsto (fun N : ℕ ↦ graphonCutNorm (W.toSymmKernel -
      (stepGraphon (G (N + 1)) (hG_symm (N + 1)) (hG_01 (N + 1))).toSymmKernel)) atTop (𝓝 0) := by
    have h0 : ∀ N : ℕ, graphonCutNorm (W.toSymmKernel -
        (stepGraphon (G (N + 1)) (hG_symm (N + 1)) (hG_01 (N + 1))).toSymmKernel) = 0 := fun N ↦ by
      rw [hG_eq N, sub_self, graphonCutNorm_def]
      refine le_antisymm ?_ (cutNorm_nonneg _ _)
      have h := cutNorm_le_norm_kernelIntegralCLM (0 : KernelSpace)
      rwa [kernelIntegralCLM_zero, norm_zero] at h
    simp_rw [h0]; exact tendsto_const_nhds
  have hθ_eq : ∀ N : ℕ, stepProfile (θN (N + 1)) = θ := fun N ↦ by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_stepProfile (θN (N + 1)),
      Lp.coeFn_const 2 (volume : Measure unitInterval) u] with x hx1 hx2
    rw [hx1, hx2]; rfl
  have hθ_conv : Tendsto (fun N : ℕ ↦ ‖θ - stepProfile (θN (N + 1))‖) atTop (𝓝 0) := by
    simp_rw [hθ_eq, sub_self, norm_zero]; exact tendsto_const_nhds
  obtain ⟨aBar, haBar, _⟩ := (thm_ne_homogeneous (nonempty_boundedActionBall (by norm_num))
    (isClosed_boundedActionBall 2) (convex_boundedActionBall 2) hw.1 θ).1 W hcontr
  rcases (thm_convergence hw.1 hw.2.1 hw.2.2 W θ hcontr aBar haBar
    G hG_symm hG_01 θN hG_conv hθ_conv).1 with ⟨N₀, hN₀, hN₀_spec⟩
  exact ⟨nontrivial_actionSpace_bool, hw.1, hw.2.1, hw.2.2, hcontr, aBar, haBar, N₀, hN₀,
    fun N _ hN ↦ (hN₀_spec N hN).1⟩

end Papers.arxiv_2507_00561
