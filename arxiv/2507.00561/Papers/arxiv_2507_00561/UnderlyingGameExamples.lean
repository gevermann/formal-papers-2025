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

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Example 2.2 (`example:U`): Running-Cost, Volterra LQ, and Linear State Dynamics

This module formalizes Example 2.2 (`example:U`, `eq:Xi-Zi`, `eq:Xi-Zi-resolved`, `eq:J^{i,N}`)
from Section 2 of Neuman and Tuschmann, *Stochastic Graphon Games with Interventions*
(`arXiv:2507.00561`), entirely under standard Lean axioms without `sorry`:

1. `runningCostUtility`: running-cost utility functional on `ActionSpace ℱ P T`.
2. `volterraLQUtility` and `assumptionU_volterraLQUtility`: Volterra linear-quadratic utility
   satisfying `AssumptionU` whenever `-A₁` is coercive (without requiring symmetry of `A₁`).
3. `volterraState_eq_iff`, `volterraNetworkState_resolved`, and
   `volterraNetworkState_resolved_commonNoise`: explicit resolvent solution of the $N$-player
   Volterra linear state dynamics and reduction to the universal utility formulation.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open Filter MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### Example 2.2 (`example:U`): Running-cost, Volterra LQ, and linear state dynamics -/

/-- **Example 2.2(i)**: running-cost utility functional
$U(a, z, \theta) = \mathbb{E}\!\left[\int_0^T f_U(a_t, z_t, \theta_t)\,dt\right]$ on
`ActionSpace ℱ P T`. -/
def runningCostUtility {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (f_U : ℝ → ℝ → ℝ → ℝ) (a z θ : ActionSpace ℱ P T) : ℝ :=
  ∫ p, f_U (a p) (z p) (θ p) ∂progDomainMeasure ℱ P T

/-- Unapplied definitional formula for `runningCostUtility`. -/
theorem runningCostUtility_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (f_U : ℝ → ℝ → ℝ → ℝ) :
    runningCostUtility ℱ P T f_U =
      fun a z θ ↦ ∫ p, f_U (a p) (z p) (θ p) ∂progDomainMeasure ℱ P T := by rfl

/-- Evaluation formula for `runningCostUtility`. -/
@[simp]
theorem runningCostUtility_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (f_U : ℝ → ℝ → ℝ → ℝ)
    (a z θ : ActionSpace ℱ P T) :
    runningCostUtility ℱ P T f_U a z θ =
      ∫ p, f_U (a p) (z p) (θ p) ∂progDomainMeasure ℱ P T := by rfl

/-- **Example 2.2(ii)**: Volterra linear-quadratic utility functional
$\langle a, A_1 a \rangle + \langle a, A_2 z \rangle + \langle z, A_2 a \rangle +
\langle z, A_3 z \rangle + \langle a, \theta \rangle + \langle z, \eta^* \rangle$. -/
def volterraLQUtility {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A₁ A₂ A₃ : H →L[ℝ] H) (ηStar : H) (a z θ : H) : ℝ :=
  ⟪a, A₁ a⟫_ℝ + ⟪a, A₂ z⟫_ℝ + ⟪z, A₂ a⟫_ℝ + ⟪z, A₃ z⟫_ℝ + ⟪a, θ⟫_ℝ + ⟪z, ηStar⟫_ℝ

/-- Unapplied definitional formula for `volterraLQUtility`. -/
theorem volterraLQUtility_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A₁ A₂ A₃ : H →L[ℝ] H) (ηStar : H) :
    volterraLQUtility A₁ A₂ A₃ ηStar = fun a z θ ↦
      ⟪a, A₁ a⟫_ℝ + ⟪a, A₂ z⟫_ℝ + ⟪z, A₂ a⟫_ℝ + ⟪z, A₃ z⟫_ℝ + ⟪a, θ⟫_ℝ + ⟪z, ηStar⟫_ℝ := by rfl

/-- Evaluation formula for `volterraLQUtility`. -/
@[simp]
theorem volterraLQUtility_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A₁ A₂ A₃ : H →L[ℝ] H) (ηStar : H) (a z θ : H) :
    volterraLQUtility A₁ A₂ A₃ ηStar a z θ =
      ⟪a, A₁ a⟫_ℝ + ⟪a, A₂ z⟫_ℝ + ⟪z, A₂ a⟫_ℝ + ⟪z, A₃ z⟫_ℝ + ⟪a, θ⟫_ℝ + ⟪z, ηStar⟫_ℝ := by rfl

private theorem hasGateauxDerivAt_volterraLQUtility {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A₁ A₂ A₃ : H →L[ℝ] H) (ηStar : H)
    (a z θ : H) :
    HasGateauxDerivAt (fun a' ↦ volterraLQUtility A₁ A₂ A₃ ηStar a' z θ)
      (innerSL ℝ ((A₁ + A₁.adjoint) a + A₂ z + A₂.adjoint z + θ)) a := by
  rw [hasGateauxDerivAt_iff]
  intro v
  rw [hasLineDerivAt_iff_tendsto_slope_zero]
  have hslope : (fun t : ℝ ↦ t⁻¹ • (volterraLQUtility A₁ A₂ A₃ ηStar (a + t • v) z θ -
      volterraLQUtility A₁ A₂ A₃ ηStar a z θ)) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun t : ℝ ↦ ⟪(A₁ + A₁.adjoint) a + A₂ z + A₂.adjoint z + θ, v⟫_ℝ + t * ⟪v, A₁ v⟫_ℝ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp only [volterraLQUtility_apply, add_apply, map_add, map_smul,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      smul_eq_mul]
    rw [real_inner_comm v (A₁ a), ← ContinuousLinearMap.adjoint_inner_left A₁ v a,
      real_inner_comm v (A₂ z), ← ContinuousLinearMap.adjoint_inner_left A₂ v z,
      real_inner_comm v θ]
    field_simp [ht']
    ring
  have htend : Tendsto
      (fun t : ℝ ↦ ⟪(A₁ + A₁.adjoint) a + A₂ z + A₂.adjoint z + θ, v⟫_ℝ + t * ⟪v, A₁ v⟫_ℝ)
      (𝓝[≠] (0 : ℝ)) (𝓝 ⟪(A₁ + A₁.adjoint) a + A₂ z + A₂.adjoint z + θ, v⟫_ℝ) := by
    have h0 : Tendsto (fun t : ℝ ↦ t * ⟪v, A₁ v⟫_ℝ) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa [zero_mul] using tendsto_nhdsWithin_of_tendsto_nhds
        ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const ⟪v, A₁ v⟫_ℝ)
    simpa [add_zero] using (tendsto_const_nhds (x := ⟪(A₁ + A₁.adjoint) a + A₂ z +
      A₂.adjoint z + θ, v⟫_ℝ)).add h0
  simpa only [innerSL_apply_apply] using htend.congr' hslope.symm

/-- **Example 2.2(ii)**: the Volterra linear-quadratic utility `volterraLQUtility A₁ A₂ A₃ ηStar`
satisfies `AssumptionU` with constants `(α, ‖A₂‖ + ‖A₂.adjoint‖, 1)` whenever `-A₁` is
`(α / 2)`-coercive (`0 < α`), without requiring symmetry of `A₁`. -/
theorem assumptionU_volterraLQUtility {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A₁ A₂ A₃ : H →L[ℝ] H) (ηStar : H)
    {α : ℝ} (hα : 0 < α)
    (hA₁_coerc : ∀ v : H, (α / 2) * ‖v‖ ^ 2 ≤ -⟪v, A₁ v⟫_ℝ) :
    AssumptionU (volterraLQUtility A₁ A₂ A₃ ηStar) α (‖A₂‖ + ‖A₂.adjoint‖) 1 := by
  rw [assumptionU_iff]
  refine ⟨hα, add_nonneg (norm_nonneg _) (norm_nonneg _), zero_le_one,
    fun a z θ ↦ (A₁ + A₁.adjoint) a + A₂ z + A₂.adjoint z + θ, ?_, ?_, ?_, ?_, ?_⟩
  · intro z θ
    rw [GameTheory.strongConcaveOn_iff_isStronglyMonotone_neg_gateauxGrad convex_univ
      (fun a _ ↦ hasGateauxDerivAt_volterraLQUtility A₁ A₂ A₃ ηStar a z θ),
      GameTheory.isStronglyMonotoneOperatorOn_iff]
    intro x _ y _
    have hsub : -((A₁ + A₁.adjoint) x + A₂ z + A₂.adjoint z + θ) -
        -((A₁ + A₁.adjoint) y + A₂ z + A₂.adjoint z + θ) = -((A₁ + A₁.adjoint) (x - y)) := by
      rw [map_sub]; abel
    rw [hsub, inner_neg_left, add_apply, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left A₁ (x - y) (x - y)]
    have h1 := hA₁_coerc (x - y)
    rw [real_inner_comm] at h1
    linarith [hA₁_coerc (x - y), h1]
  · intro a z θ; exact hasGateauxDerivAt_volterraLQUtility A₁ A₂ A₃ ηStar a z θ
  · intro _ _
    exact ((((A₁ + A₁.adjoint).continuous).add continuous_const).add continuous_const).add
      continuous_const
  · intro a z₁ z₂ θ
    have hsub : ((A₁ + A₁.adjoint) a + A₂ z₁ + A₂.adjoint z₁ + θ) -
        ((A₁ + A₁.adjoint) a + A₂ z₂ + A₂.adjoint z₂ + θ) =
          A₂ (z₁ - z₂) + A₂.adjoint (z₁ - z₂) := by
      rw [map_sub, map_sub]; abel
    rw [hsub, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (A₂.le_opNorm _) (A₂.adjoint.le_opNorm _))
  · intro a z θ₁ θ₂
    have hsub : ((A₁ + A₁.adjoint) a + A₂ z + A₂.adjoint z + θ₁) -
        ((A₁ + A₁.adjoint) a + A₂ z + A₂.adjoint z + θ₂) = θ₁ - θ₂ := by abel
    rw [hsub, one_mul]

/-- **Example 2.2(iii)** (`eq:Xi-Zi` / `eq:Xi-Zi-resolved` for a single state): if `R` is the
resolvent of `-K` (`R + K = R.comp K = K.comp R`), then `X = K X + L a + η` is equivalent to
`X = (L - R ∘ L) a + (η - R η)`. -/
theorem volterraState_eq_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K L R : H →L[ℝ] H) (hR_left : R + K = R.comp K) (hR_right : R + K = K.comp R)
    (X a η : H) :
    X = K X + L a + η ↔ X = (L - R.comp L) a + (η - R η) := by
  constructor
  · intro hX
    have hLa : L a + η = X - K X := eq_sub_of_add_eq' (by simpa [add_assoc] using hX.symm)
    have hRK : R X + K X = R (K X) := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hR_left X
    calc X = X - (R X + K X) + R (K X) := by rw [hRK]; abel
      _ = (X - K X) - R (X - K X) := by rw [map_sub]; abel
      _ = (L a + η) - R (L a + η) := by rw [hLa]
      _ = (L - R.comp L) a + (η - R η) := by
          simp only [ContinuousLinearMap.comp_apply, map_add, FunLike.coe_sub, Pi.sub_apply]; abel
  · intro hX
    have hKR : R (L a + η) + K (L a + η) = K (R (L a + η)) := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hR_right (L a + η)
    have hX' : X = (L a + η) - R (L a + η) := by
      rw [hX]
      simp only [ContinuousLinearMap.comp_apply, map_add, FunLike.coe_sub, Pi.sub_apply]; abel
    rw [hX', map_sub]
    calc (L a + η) - R (L a + η)
        = (K (L a + η) - (R (L a + η) + K (L a + η))) + L a + η := by abel
      _ = (K (L a + η) - K (R (L a + η))) + L a + η := by rw [hKR]

/-- **Example 2.2(iii)** (`eq:Xi-Zi`, `eq:Xi-Zi-resolved`, `eq:J^{i,N}`): explicit resolution of
the $N$-player Volterra linear state dynamics and universal factorization of state-dependent goal
functionals. For general heterogeneous noise `η : Fin N → H`, `X i` depends on `η i - R (η i)`
while `Z i` depends on the network aggregate `-networkAggregate G (fun j ↦ R (η j) - η j) i`, so
an arbitrary nonlinear `J` factors through the pair `(η i - R (η i), -z_i(R η - η)) ∈ H × H`;
see `volterraNetworkState_resolved_commonNoise` for the single-`H` reduction. -/
theorem volterraNetworkState_resolved {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (K L R : H →L[ℝ] H) (hR_left : R + K = R.comp K) (hR_right : R + K = K.comp R)
    (X Z a η : Fin N → H) (hX : ∀ i, X i = K (X i) + L (a i) + η i)
    (hZ : Z = networkAggregate G X) :
    (∀ i, X i = (L - R.comp L) (a i) + (η i - R (η i))) ∧
    (∀ i, Z i = (L - R.comp L) (networkAggregate G a i) -
      networkAggregate G (fun j ↦ R (η j) - η j) i) ∧
    (∀ J : H → H → H → ℝ,
      ∃ (U : H → H → H × H → ℝ) (θ : Fin N → H × H),
        (∀ a' z' p, U a' z' p =
          J ((L - R.comp L) a' + p.1) ((L - R.comp L) z' + p.2) a') ∧
        ∀ i, J (X i) (Z i) (a i) = U (a i) (networkAggregate G a i) (θ i)) := by
  have hXsol : ∀ i, X i = (L - R.comp L) (a i) + (η i - R (η i)) := fun i ↦
    (volterraState_eq_iff K L R hR_left hR_right (X i) (a i) (η i)).mp (hX i)
  have hZsol : ∀ i, Z i = (L - R.comp L) (networkAggregate G a i) -
      networkAggregate G (fun j ↦ R (η j) - η j) i := by
    intro i
    rw [hZ, networkAggregate_apply, networkAggregate_apply, networkAggregate_apply,
      map_smul, map_sum]
    have hsum : ∑ j : Fin N, G i j • X j =
        (∑ j : Fin N, G i j • (L - R.comp L) (a j)) -
        (∑ j : Fin N, G i j • (R (η j) - η j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hXsol j, smul_add, show η j - R (η j) = -(R (η j) - η j) by abel, smul_neg]
      abel
    simp_rw [map_smul]
    rw [hsum, smul_sub]
  refine ⟨hXsol, hZsol, fun J ↦ ?_⟩
  refine ⟨fun a' z' p ↦ J ((L - R.comp L) a' + p.1) ((L - R.comp L) z' + p.2) a',
    fun i ↦ (η i - R (η i), -networkAggregate G (fun j ↦ R (η j) - η j) i),
    fun _ _ _ ↦ rfl, fun i ↦ ?_⟩
  simp only [hXsol i, hZsol i, sub_eq_add_neg]

/-- **Example 2.2(iii)** (single-`H` common-noise reduction): when all players share a common noise
`η₀ : H` and `G` has constant normalized row sum `c`, both `X i` and `Z i` depend only on the
single heterogeneity process `θ i = η₀ - R η₀ ∈ H`, yielding a universal functional
`U : H → H → H → ℝ` matching equations (2.4)–(2.5). -/
theorem volterraNetworkState_resolved_commonNoise {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) {c : ℝ}
    (hG_reg : ∀ i : Fin N, (N : ℝ)⁻¹ * ∑ j : Fin N, G i j = c)
    (K L R : H →L[ℝ] H) (hR_left : R + K = R.comp K) (hR_right : R + K = K.comp R)
    (X Z a : Fin N → H) (η₀ : H) (hX : ∀ i, X i = K (X i) + L (a i) + η₀)
    (hZ : Z = networkAggregate G X) :
    ∀ J : H → H → H → ℝ,
      ∃ (U : H → H → H → ℝ) (θ : Fin N → H),
        (∀ a' z' θ', U a' z' θ' =
          J ((L - R.comp L) a' + θ') ((L - R.comp L) z' + c • θ') a') ∧
        ∀ i, J (X i) (Z i) (a i) = U (a i) (networkAggregate G a i) (θ i) := by
  obtain ⟨hXsol, hZsol, _⟩ :=
    volterraNetworkState_resolved G K L R hR_left hR_right X Z a (fun _ ↦ η₀) hX hZ
  intro J
  refine ⟨fun a' z' θ' ↦ J ((L - R.comp L) a' + θ') ((L - R.comp L) z' + c • θ') a',
    fun _ ↦ η₀ - R η₀, fun _ _ _ ↦ rfl, fun i ↦ ?_⟩
  have hagg : networkAggregate G (fun _ ↦ R η₀ - η₀) i = c • (R η₀ - η₀) := by
    rw [networkAggregate_apply, ← Finset.sum_smul, smul_smul, hG_reg i]
  rw [hXsol i, hZsol i, hagg,
    show (L - R.comp L) (networkAggregate G a i) - c • (R η₀ - η₀) =
      (L - R.comp L) (networkAggregate G a i) + c • (η₀ - R η₀) by
      rw [sub_eq_add_neg, ← smul_neg, neg_sub]]

end Papers.arxiv_2507_00561

end
