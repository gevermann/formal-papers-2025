module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-driven Learning of Interaction Laws in Multispecies Particle Systems with Gaussian
   Processes: Convergence Theory and Applications", arXiv:2511.02053 (v1),
   https://arxiv.org/abs/2511.02053. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02053.ModelSetup

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Population Interaction Operators, Adjoint Operator, and Normal Operator Bounds

Formalizes Appendix A Part 1 (`\label{appendix:operator}`, lines 1284–1388) of Jinchao Feng,
Charles Kulick, and Sui Tang (`arXiv:2511.02053v1`):
* Assumption A.1: `HasL2DispVec`,
  `hasL2DispVec_of_ae_pairDist_mem_Icc`.
* Lemma A.2: `stateL2NormSq_speciesComponentForce_le`.
* Proposition A.3 (`\label{propertyA}`, eqs. `\eqref{adjoint}`, `\eqref{positive}`,
  `\eqref{opinequality}`): forward boundedness (`stateL2NormSq_interactionForce_le_sum`,
  `stateL2NormSq_interactionForce_le`), adjoint operator $A^*$ (`popAdjointOp`,
  `popAdjointOp_apply`, `stateL2Inner_interactionForce_eq_inner_popAdjointOp`), and normal
  operator $B = A^* A$ (`popNormalOp`, `popNormalOp_apply`,
  `popNormalOp_eq_popAdjointOp_interactionForce`, `inner_popNormalOp_right`,
  `inner_popNormalOp_self`, `popNormalOp_isSymmetric`, `popNormalOp_isPositive`,
  `norm_popNormalOp_le`).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_02053

/-! ### Assumption A.1: square-integrability of pairwise displacements -/

/-- **Assumption A.1**: for all $i, i' \in \{1, \dots, N\}$, the
pairwise displacement vector $\mathbf{r}_{ii'}$ belongs to
$L^2(\mathbb{R}^{dN}; \rho_{\mathbf{X}}; \mathbb{R}^d)$. -/
def HasL2DispVec {d N₁ N₂ : ℕ} (ρ : Measure (StateVec d N₁ N₂)) : Prop :=
  ∀ i i' : AgentIdx N₁ N₂, Integrable (fun X ↦ ‖dispVec X i i'‖ ^ 2) ρ

/-- Unfolding characterization of `HasL2DispVec`. -/
theorem hasL2DispVec_def {d N₁ N₂ : ℕ} (ρ : Measure (StateVec d N₁ N₂)) :
    HasL2DispVec ρ ↔
      ∀ i i' : AgentIdx N₁ N₂, Integrable (fun X ↦ ‖dispVec X i i'‖ ^ 2) ρ := by
  unfold HasL2DispVec; rfl

/-- Bounded pairwise distances $r_{ii'}(\mathbf{X}) \in [0, R]$ $\rho$-almost everywhere on a
finite measure space imply `HasL2DispVec ρ` (`main_file.tex:1290`). -/
theorem hasL2DispVec_of_ae_pairDist_mem_Icc {d N₁ N₂ : ℕ} {R : ℝ}
    {ρ : Measure (StateVec d N₁ N₂)} [IsFiniteMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R) :
    HasL2DispVec ρ := by
  rw [hasL2DispVec_def]; intro i i'
  refine Integrable.of_bound
    (((measurable_dispVec i i').norm).pow_const 2).aestronglyMeasurable (R ^ 2) ?_
  filter_upwards [hsupp] with X hX
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← pairDist_def]
  exact pow_le_pow_left₀ (hX i i').1 (hX i i').2 2

/-! ### Pairwise-distance force bounds and Lemma A.2 -/

private lemma integrable_sum {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {ι : Type*} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {ι : Type*} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private def speciesCount (N₁ N₂ : ℕ) (p : Fin 2) : ℕ := if p = 0 then N₁ else N₂

private def pairInnerCount (N₁ N₂ : ℕ) (pq : SpeciesPair) : ℕ :=
  if pq.1 = pq.2 then speciesCount N₁ N₂ pq.1 - 1 else speciesCount N₁ N₂ pq.2

private lemma speciesCount_mul_pairInnerCount (N₁ N₂ : ℕ) (pq : SpeciesPair) :
    speciesCount N₁ N₂ pq.1 * pairInnerCount N₁ N₂ pq = pairNormConst N₁ N₂ pq := by
  rw [pairNormConst_eq]; fin_cases pq <;> simp [speciesCount, pairInnerCount]

private lemma speciesCount_mul_pairInnerCount_sq_le (N₁ N₂ : ℕ) (pq : SpeciesPair) :
    speciesCount N₁ N₂ pq.1 * pairInnerCount N₁ N₂ pq ^ 2 ≤
      speciesCount N₁ N₂ pq.1 * totalAgents N₁ N₂ ^ 2 := by
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)
  fin_cases pq <;> simp [speciesCount, pairInnerCount, totalAgents_def] <;> omega

private lemma speciesCount_le_totalAgents_sub_one {N₁ N₂ : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (p : Fin 2) :
    speciesCount N₁ N₂ p ≤ totalAgents N₁ N₂ - 1 := by
  fin_cases p <;> simp [speciesCount, totalAgents_def] <;> omega

private lemma card_innerNeighbors_eq {N₁ N₂ : ℕ} (pq : SpeciesPair)
    {i : AgentIdx N₁ N₂} (hi : agentSpecies i = pq.1) :
    (Finset.univ.filter fun i' : AgentIdx N₁ N₂ ↦ agentSpecies i' = pq.2 ∧ i' ≠ i).card =
      pairInnerCount N₁ N₂ pq := by
  fin_cases pq <;> rcases i with i | i <;>
    simp only [pairInnerCount, speciesCount, agentSpecies_inl, agentSpecies_inr,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte] at hi ⊢
  · have hset : (Finset.univ.filter fun i' : AgentIdx N₁ N₂ ↦
        agentSpecies i' = 0 ∧ i' ≠ Sum.inl i) =
        (Finset.univ.erase i).image (Sum.inl : Fin N₁ → AgentIdx N₁ N₂) := by
      ext x; rcases x with x | x <;> simp [ne_comm]
    rw [hset, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  · have hset : (Finset.univ.filter fun i' : AgentIdx N₁ N₂ ↦
        agentSpecies i' = 1 ∧ i' ≠ Sum.inl i) =
        Finset.univ.image (Sum.inr : Fin N₂ → AgentIdx N₁ N₂) := by
      ext x; rcases x with x | x <;> simp
    rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
  · have hset : (Finset.univ.filter fun i' : AgentIdx N₁ N₂ ↦
        agentSpecies i' = 0 ∧ i' ≠ Sum.inr i) =
        Finset.univ.image (Sum.inl : Fin N₁ → AgentIdx N₁ N₂) := by
      ext x; rcases x with x | x <;> simp
    rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
  · have hset : (Finset.univ.filter fun i' : AgentIdx N₁ N₂ ↦
        agentSpecies i' = 1 ∧ i' ≠ Sum.inr i) =
        (Finset.univ.erase i).image (Sum.inr : Fin N₂ → AgentIdx N₁ N₂) := by
      ext x; rcases x with x | x <;> simp [ne_comm]
    rw [hset, Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

private lemma norm_sq_speciesComponentForce_le {d N₁ N₂ : ℕ} (pq : SpeciesPair)
    (ψ : ℝ → ℝ) (X : StateVec d N₁ N₂) :
    ((totalAgents N₁ N₂ : ℝ)⁻¹) *
        ∑ i : AgentIdx N₁ N₂, ‖speciesComponentForce pq ψ X i‖ ^ 2 ≤
      ((pairInnerCount N₁ N₂ pq : ℝ) / (totalAgents N₁ N₂ : ℝ) ^ 3) *
        ∑ p ∈ activePairs N₁ N₂ pq, ψ (pairDist X p.1 p.2) ^ 2 * pairDist X p.1 p.2 ^ 2 := by
  set N : ℝ := (totalAgents N₁ N₂ : ℝ)
  have hpoint (i : AgentIdx N₁ N₂) :
      ‖speciesComponentForce pq ψ X i‖ ^ 2 ≤
        (N⁻¹) ^ 2 * (pairInnerCount N₁ N₂ pq : ℝ) *
          ∑ i' : AgentIdx N₁ N₂,
            if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 ∧ i' ≠ i then
              ψ (pairDist X i i') ^ 2 * pairDist X i i' ^ 2 else 0 := by
    by_cases hi : agentSpecies i = pq.1
    · set S := Finset.univ.filter fun i' : AgentIdx N₁ N₂ ↦ agentSpecies i' = pq.2 ∧ i' ≠ i
      have hsum_eq :
          (∑ i' : AgentIdx N₁ N₂,
            if agentSpecies i' = pq.2 then ψ (pairDist X i i') • dispVec X i i' else 0) =
          ∑ i' ∈ S, ψ (pairDist X i i') • dispVec X i i' := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
        by_cases hne : i' = i
        · subst hne; simp
        · simp [hne]
      have hcs : ‖∑ i' ∈ S, ψ (pairDist X i i') • dispVec X i i'‖ ^ 2 ≤
          (S.card : ℝ) * ∑ i' ∈ S, ‖ψ (pairDist X i i') • dispVec X i i'‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S _) 2).trans sq_sum_le_card_mul_sum_sq
      have hsum_S : (∑ i' ∈ S, ‖ψ (pairDist X i i') • dispVec X i i'‖ ^ 2) =
          ∑ i' : AgentIdx N₁ N₂,
            if agentSpecies i' = pq.2 ∧ i' ≠ i then
              ψ (pairDist X i i') ^ 2 * pairDist X i i' ^ 2 else 0 := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
        by_cases h2 : agentSpecies i' = pq.2 ∧ i' ≠ i
        · simp [h2, norm_smul, Real.norm_eq_abs, ← pairDist_def, mul_pow, sq_abs]
        · simp [h2]
      simp only [speciesComponentForce_apply, hi, ↓reduceIte, true_and, norm_smul, Real.norm_eq_abs,
        abs_inv, Nat.abs_cast, mul_pow]
      rw [hsum_eq, ← card_innerNeighbors_eq pq hi]
      change (N⁻¹) ^ 2 * ‖∑ i' ∈ S, ψ (pairDist X i i') • dispVec X i i'‖ ^ 2 ≤
        (N⁻¹) ^ 2 * (S.card : ℝ) * _
      rw [mul_assoc, ← hsum_S]
      exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    · simp [speciesComponentForce_apply, hi]
  calc N⁻¹ * ∑ i : AgentIdx N₁ N₂, ‖speciesComponentForce pq ψ X i‖ ^ 2
      ≤ N⁻¹ * ∑ i : AgentIdx N₁ N₂,
          ((N⁻¹) ^ 2 * (pairInnerCount N₁ N₂ pq : ℝ) *
            ∑ i' : AgentIdx N₁ N₂,
              if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 ∧ i' ≠ i then
                ψ (pairDist X i i') ^ 2 * pairDist X i i' ^ 2 else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpoint i)
          (inv_nonneg.2 (Nat.cast_nonneg _))
    _ = ((pairInnerCount N₁ N₂ pq : ℝ) / N ^ 3) *
          ∑ p ∈ activePairs N₁ N₂ pq, ψ (pairDist X p.1 p.2) ^ 2 * pairDist X p.1 p.2 ^ 2 := by
        rw [← Finset.mul_sum, ← mul_assoc, activePairs_def, Finset.sum_filter,
          Fintype.sum_prod_type]
        congr 1; ring

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ p ∈ s, μ p) A = ∑ p ∈ s, μ p A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma integrable_finset_sum_measure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) (μ : ι → Measure α)
    {f : α → E} (hf : ∀ p ∈ s, Integrable f (μ p)) :
    Integrable f (∑ p ∈ s, μ p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp))

private lemma integral_finset_sum_measure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) (μ : ι → Measure α)
    {f : α → E} (hf : ∀ p ∈ s, Integrable f (μ p)) :
    ∫ x, f x ∂(∑ p ∈ s, μ p) = ∑ p ∈ s, ∫ x, f x ∂(μ p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, integral_add_measure (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_measure s μ fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)),
      Finset.sum_insert ha, ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)]

private lemma map_pairDist_univ {d N₁ N₂ : ℕ}
    (ρ : Measure (StateVec d N₁ N₂)) [IsProbabilityMeasure ρ]
    (p : AgentIdx N₁ N₂ × AgentIdx N₁ N₂) :
    (ρ.map (fun X ↦ pairDist X p.1 p.2)) Set.univ = 1 := by
  rw [Measure.map_apply (measurable_pairDist p.1 p.2) MeasurableSet.univ]
  simp

private lemma isFiniteMeasure_pairDistMeasure {d N₁ N₂ : ℕ}
    (ρ : Measure (StateVec d N₁ N₂)) [IsProbabilityMeasure ρ] (pq : SpeciesPair) :
    IsFiniteMeasure (pairDistMeasure ρ pq) := by
  by_cases hZ : pairNormConst N₁ N₂ pq = 0
  · have hemp : activePairs N₁ N₂ pq = ∅ := Finset.card_eq_zero.mp (by rwa [← pairNormConst_def])
    have hzero : pairDistMeasure ρ pq = 0 := by simp [pairDistMeasure_def, hemp]
    rw [hzero]; infer_instance
  · have hZ_pos : 0 < pairNormConst N₁ N₂ pq := Nat.pos_of_ne_zero hZ
    refine ⟨?_⟩
    rw [pairDistMeasure_def, smul_apply, smul_eq_mul, measure_finset_sum_apply]
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by exact_mod_cast hZ_pos))
      (ENNReal.sum_lt_top.mpr fun p _ ↦ ?_)
    rw [map_pairDist_univ]; exact ENNReal.one_lt_top

/-- Almost-everywhere support of `pairDistMeasure ρ pq` inside $[0, R]$ when pairwise distances lie
in $[0, R]$ $\rho$-almost everywhere. -/
theorem ae_mem_Icc_pairDistMeasure {d N₁ N₂ : ℕ} {R : ℝ}
    {ρ : Measure (StateVec d N₁ N₂)}
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (pq : SpeciesPair) :
    ∀ᵐ r ∂(pairDistMeasure ρ pq), r ∈ Set.Icc (0 : ℝ) R := by
  rw [ae_iff, pairDistMeasure_def, smul_apply, smul_eq_mul, measure_finset_sum_apply]
  have hnull : ∀ p ∈ activePairs N₁ N₂ pq,
      (ρ.map (fun X ↦ pairDist X p.1 p.2)) {r | r ∉ Set.Icc (0 : ℝ) R} = 0 := by
    intro p _
    rw [← Set.compl_def, Measure.map_apply (measurable_pairDist p.1 p.2) measurableSet_Icc.compl]
    exact ae_iff.mp (hsupp.mono fun X hX ↦ hX p.1 p.2)
  rw [Finset.sum_eq_zero hnull, mul_zero]

private lemma le_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} (μ : ι → Measure α) {p : ι} (hp : p ∈ s) :
    μ p ≤ ∑ q ∈ s, μ q := by
  refine Measure.le_iff.2 fun A _ ↦ ?_
  rw [measure_finset_sum_apply]
  exact Finset.single_le_sum (f := fun q ↦ μ q A) (fun _ _ ↦ zero_le) hp

private lemma integrable_map_pairDist_of_weighted {d N₁ N₂ : ℕ}
    {ρ : Measure (StateVec d N₁ N₂)} {pq : SpeciesPair} {ψ : ℝ → ℝ}
    (hψ_int : Integrable (fun r ↦ ψ r ^ 2) (weightedPairDistMeasure ρ pq))
    {p : AgentIdx N₁ N₂ × AgentIdx N₁ N₂} (hp : p ∈ activePairs N₁ N₂ pq) :
    Integrable (fun r : ℝ ↦ r ^ 2 * ψ r ^ 2) (ρ.map (fun X ↦ pairDist X p.1 p.2)) := by
  have hZ : pairNormConst N₁ N₂ pq ≠ 0 := by
    rw [pairNormConst_def]; exact Finset.card_ne_zero.2 ⟨p, hp⟩
  have hdens_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)
  have hdens_lt : ∀ᵐ r ∂(pairDistMeasure ρ pq), ENNReal.ofReal (r ^ 2) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [weightedPairDistMeasure_def, integrable_withDensity_iff hdens_meas hdens_lt] at hψ_int
  have hmul : Integrable (fun r : ℝ ↦ r ^ 2 * ψ r ^ 2) (pairDistMeasure ρ pq) := by
    refine hψ_int.congr (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (sq_nonneg r), mul_comm]
  rw [pairDistMeasure_def,
    integrable_smul_measure (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hZ))] at hmul
  exact hmul.mono_measure (le_finset_sum_measure (fun q ↦ ρ.map (fun X ↦ pairDist X q.1 q.2)) hp)

private lemma integrable_pair_sq_of_weighted {d N₁ N₂ : ℕ}
    {ρ : Measure (StateVec d N₁ N₂)} {pq : SpeciesPair} {ψ : ℝ → ℝ}
    (hψ_meas : Measurable ψ)
    (hψ_int : Integrable (fun r ↦ ψ r ^ 2) (weightedPairDistMeasure ρ pq))
    {p : AgentIdx N₁ N₂ × AgentIdx N₁ N₂} (hp : p ∈ activePairs N₁ N₂ pq) :
    Integrable (fun X : StateVec d N₁ N₂ ↦
      ψ (pairDist X p.1 p.2) ^ 2 * pairDist X p.1 p.2 ^ 2) ρ := by
  have hint_map := integrable_map_pairDist_of_weighted hψ_int hp
  have haesm : AEStronglyMeasurable (fun r : ℝ ↦ r ^ 2 * ψ r ^ 2)
      (ρ.map (fun X ↦ pairDist X p.1 p.2)) :=
    ((measurable_id.pow_const 2).mul (hψ_meas.pow_const 2)).aestronglyMeasurable
  have hcomp := (integrable_map_measure haesm (measurable_pairDist p.1 p.2).aemeasurable).1 hint_map
  exact hcomp.congr (Filter.Eventually.of_forall fun X ↦ mul_comm _ _)

private lemma integral_weightedPairDistMeasure_eq {d N₁ N₂ : ℕ}
    {ρ : Measure (StateVec d N₁ N₂)} (pq : SpeciesPair) {ψ : ℝ → ℝ}
    (hψ_meas : Measurable ψ)
    (hψ_int : Integrable (fun r ↦ ψ r ^ 2) (weightedPairDistMeasure ρ pq)) :
    ∫ r, ψ r ^ 2 ∂(weightedPairDistMeasure ρ pq) =
      if pairNormConst N₁ N₂ pq = 0 then 0
      else ((pairNormConst N₁ N₂ pq : ℝ)⁻¹) *
        ∑ p ∈ activePairs N₁ N₂ pq,
          ∫ X, ψ (pairDist X p.1 p.2) ^ 2 * pairDist X p.1 p.2 ^ 2 ∂ρ := by
  split_ifs with hZ
  · have hemp : activePairs N₁ N₂ pq = ∅ := Finset.card_eq_zero.mp (by rwa [← pairNormConst_def])
    simp [weightedPairDistMeasure_def, pairDistMeasure_def, hemp]
  · have hdens_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)
    have hdens_lt : ∀ᵐ r ∂(pairDistMeasure ρ pq), ENNReal.ofReal (r ^ 2) < ⊤ :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [weightedPairDistMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt (fun r : ℝ ↦ ψ r ^ 2)]
    simp_rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    rw [pairDistMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul,
      integral_finset_sum_measure _ _ (fun p hp ↦ integrable_map_pairDist_of_weighted hψ_int hp)]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have haesm : AEStronglyMeasurable (fun r : ℝ ↦ r ^ 2 * ψ r ^ 2)
        (ρ.map (fun X ↦ pairDist X p.1 p.2)) :=
      ((measurable_id.pow_const 2).mul (hψ_meas.pow_const 2)).aestronglyMeasurable
    rw [integral_map (measurable_pairDist p.1 p.2).aemeasurable haesm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun X ↦ mul_comm _ _)

/-- Integrability of `ψ^2` with respect to `weightedPairDistMeasure ρ pq` for measurable bounded
`ψ`. -/
theorem integrable_sq_weightedPairDistMeasure {d N₁ N₂ : ℕ} {R : ℝ}
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (pq : SpeciesPair) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    {C : ℝ} (hψ_bdd : ∀ r, |ψ r| ≤ C) :
    Integrable (fun r : ℝ ↦ ψ r ^ 2) (weightedPairDistMeasure ρ pq) := by
  have := isFiniteMeasure_pairDistMeasure ρ pq
  have hdens_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)
  have hdens_lt : ∀ᵐ r ∂(pairDistMeasure ρ pq), ENNReal.ofReal (r ^ 2) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [weightedPairDistMeasure_def, integrable_withDensity_iff hdens_meas hdens_lt]
  refine Integrable.of_bound
    ((hψ_meas.pow_const 2).mul (ENNReal.measurable_toReal.comp
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)))).aestronglyMeasurable
    (C ^ 2 * R ^ 2) ?_
  filter_upwards [ae_mem_Icc_pairDistMeasure hsupp pq] with r hr
  rw [ENNReal.toReal_ofReal (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bdd r) 2)
    (pow_le_pow_left₀ hr.1 hr.2 2) (sq_nonneg _) (sq_nonneg C)

/-- Upper bound $\int \psi(r)^2 \, d\tilde\rho_T^{pq,L}(r) \le C^2 R^2$ for measurable `ψ` bounded
by `C`. -/
theorem integral_weightedPairDistMeasure_sq_le {d N₁ N₂ : ℕ} {R : ℝ}
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (pq : SpeciesPair) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    {C : ℝ} (hψ_bdd : ∀ r, |ψ r| ≤ C) :
    ∫ r, ψ r ^ 2 ∂(weightedPairDistMeasure ρ pq) ≤ C ^ 2 * R ^ 2 := by
  have hψ_int := integrable_sq_weightedPairDistMeasure hsupp pq hψ_meas hψ_bdd
  rw [integral_weightedPairDistMeasure_eq pq hψ_meas hψ_int]
  split_ifs with hZ
  · positivity
  · have hterm (p : AgentIdx N₁ N₂ × AgentIdx N₁ N₂) (hp : p ∈ activePairs N₁ N₂ pq) :
        ∫ X, ψ (pairDist X p.1 p.2) ^ 2 * pairDist X p.1 p.2 ^ 2 ∂ρ ≤ C ^ 2 * R ^ 2 :=
      (integral_mono_ae (integrable_pair_sq_of_weighted hψ_meas hψ_int hp) (integrable_const _)
        (by
          filter_upwards [hsupp] with X hX
          exact mul_le_mul (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bdd _) 2)
            (pow_le_pow_left₀ (hX p.1 p.2).1 (hX p.1 p.2).2 2)
            (sq_nonneg _) (sq_nonneg C))).trans_eq (by simp)
    have hZ_pos : (0 : ℝ) < pairNormConst N₁ N₂ pq := Nat.cast_pos.2 (Nat.pos_of_ne_zero hZ)
    calc ((pairNormConst N₁ N₂ pq : ℝ)⁻¹) *
          ∑ p ∈ activePairs N₁ N₂ pq,
            ∫ X, ψ (pairDist X p.1 p.2) ^ 2 * pairDist X p.1 p.2 ^ 2 ∂ρ
        ≤ ((pairNormConst N₁ N₂ pq : ℝ)⁻¹) * ∑ _p ∈ activePairs N₁ N₂ pq, (C ^ 2 * R ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.2 hZ_pos.le)
      _ = C ^ 2 * R ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← pairNormConst_def, ← mul_assoc,
            inv_mul_cancel₀ hZ_pos.ne', one_mul]

/-- Square-integrability of `speciesComponentForce pq ψ · i` under `ρ` for any measurable
function `ψ ∈ L^2(\tilde\rho_T^{pq,L})`. -/
theorem integrable_norm_sq_speciesComponentForce {d N₁ N₂ : ℕ}
    {ρ : Measure (StateVec d N₁ N₂)}
    (pq : SpeciesPair) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_int : Integrable (fun r ↦ ψ r ^ 2) (weightedPairDistMeasure ρ pq))
    (i : AgentIdx N₁ N₂) :
    Integrable (fun X : StateVec d N₁ N₂ ↦ ‖speciesComponentForce pq ψ X i‖ ^ 2) ρ := by
  by_cases hZ : pairNormConst N₁ N₂ pq = 0
  · have hemp : activePairs N₁ N₂ pq = ∅ := Finset.card_eq_zero.mp (by rwa [← pairNormConst_def])
    have hzero : (fun X : StateVec d N₁ N₂ ↦ ‖speciesComponentForce pq ψ X i‖ ^ 2) = 0 := by
      ext X
      simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, speciesComponentForce_apply]
      split_ifs with hi
      · rw [Finset.sum_eq_zero, smul_zero]
        intro i' _
        split_ifs with hi'
        · by_cases hne : i' = i
          · subst hne; simp
          · exfalso
            have hmem : (i, i') ∈ activePairs N₁ N₂ pq :=
              mem_activePairs_iff.2 ⟨hi, hi', hne⟩
            simp [hemp] at hmem
        · rfl
      · rfl
    rw [hzero]; exact integrable_zero _ _ _
  · have hne_pairs : (activePairs N₁ N₂ pq).Nonempty :=
      Finset.card_pos.1 (Nat.pos_of_ne_zero (by rwa [← pairNormConst_def]))
    obtain ⟨p₀, _⟩ := hne_pairs
    have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := by
      have hcard : Fintype.card (AgentIdx N₁ N₂) = totalAgents N₁ N₂ := by
        simp [totalAgents_def, Fintype.card_sum]
      have : 0 < totalAgents N₁ N₂ := hcard ▸ Fintype.card_pos_iff.2 ⟨p₀.1⟩
      exact_mod_cast this
    have hterm_meas : ∀ i' ∈ (Finset.univ : Finset (AgentIdx N₁ N₂)),
        Measurable (fun X : StateVec d N₁ N₂ ↦
          if agentSpecies i' = pq.2 then ψ (pairDist X i i') • dispVec X i i' else 0) := by
      intro i' _; split_ifs
      · exact (hψ_meas.comp (measurable_pairDist i i')).smul (measurable_dispVec i i')
      · exact measurable_const
    have hmeas : Measurable (fun X : StateVec d N₁ N₂ ↦ speciesComponentForce pq ψ X i) := by
      simp_rw [speciesComponentForce_apply]; split_ifs
      · exact (Finset.measurable_sum _ hterm_meas).const_smul ((totalAgents N₁ N₂ : ℝ)⁻¹)
      · exact measurable_const
    have hdom : Integrable (fun X : StateVec d N₁ N₂ ↦
        (totalAgents N₁ N₂ : ℝ) * (((pairInnerCount N₁ N₂ pq : ℝ) / (totalAgents N₁ N₂ : ℝ) ^ 3) *
          ∑ p ∈ activePairs N₁ N₂ pq,
            ψ (pairDist X p.1 p.2) ^ 2 * pairDist X p.1 p.2 ^ 2)) ρ :=
      ((integrable_sum (activePairs N₁ N₂ pq)
        fun p hp ↦ integrable_pair_sq_of_weighted hψ_meas hψ_int hp).const_mul _).const_mul _
    refine hdom.mono' (hmeas.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc ‖speciesComponentForce pq ψ X i‖ ^ 2
        ≤ ∑ j : AgentIdx N₁ N₂, ‖speciesComponentForce pq ψ X j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j ↦ ‖speciesComponentForce pq ψ X j‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      _ = (totalAgents N₁ N₂ : ℝ) * (((totalAgents N₁ N₂ : ℝ)⁻¹) *
            ∑ j : AgentIdx N₁ N₂, ‖speciesComponentForce pq ψ X j‖ ^ 2) := by
          rw [mul_inv_cancel_left₀ hN_pos.ne']
      _ ≤ (totalAgents N₁ N₂ : ℝ) *
            (((pairInnerCount N₁ N₂ pq : ℝ) / (totalAgents N₁ N₂ : ℝ) ^ 3) *
              ∑ p ∈ activePairs N₁ N₂ pq,
                ψ (pairDist X p.1 p.2) ^ 2 * pairDist X p.1 p.2 ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_sq_speciesComponentForce_le pq ψ X) hN_pos.le

private theorem stateL2NormSq_speciesComponentForce_le_speciesCount {d N₁ N₂ : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {ρ : Measure (StateVec d N₁ N₂)}
    (pq : SpeciesPair) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_int : Integrable (fun r ↦ ψ r ^ 2) (weightedPairDistMeasure ρ pq)) :
    stateL2NormSq ρ (speciesComponentForce pq ψ) ≤
      ((speciesCount N₁ N₂ pq.1 : ℝ) / (totalAgents N₁ N₂ : ℝ)) *
        ∫ r, ψ r ^ 2 ∂(weightedPairDistMeasure ρ pq) := by
  have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := by
    simp only [totalAgents_def, Nat.cast_add]; positivity
  have hint_comp := integrable_norm_sq_speciesComponentForce pq hψ_meas hψ_int
  have hint_pair (p : AgentIdx N₁ N₂ × AgentIdx N₁ N₂) (hp : p ∈ activePairs N₁ N₂ pq) :=
    integrable_pair_sq_of_weighted hψ_meas hψ_int hp
  have hlhs_eq :
      stateL2NormSq ρ (speciesComponentForce pq ψ) =
        ∫ X, ((totalAgents N₁ N₂ : ℝ)⁻¹) *
          ∑ i : AgentIdx N₁ N₂, ‖speciesComponentForce pq ψ X i‖ ^ 2 ∂ρ := by
    simp only [stateL2NormSq_def, stateL2Inner_def, real_inner_self_eq_norm_sq]
    rw [← integral_sum _ (fun i _ ↦ hint_comp i), integral_const_mul]
  have hstep1 :
      stateL2NormSq ρ (speciesComponentForce pq ψ) ≤
        ((pairInnerCount N₁ N₂ pq : ℝ) / (totalAgents N₁ N₂ : ℝ) ^ 3) *
          ∑ p ∈ activePairs N₁ N₂ pq,
            ∫ X, ψ (pairDist X p.1 p.2) ^ 2 * pairDist X p.1 p.2 ^ 2 ∂ρ := by
    rw [hlhs_eq, ← integral_sum _ hint_pair, ← integral_const_mul]
    exact integral_mono_ae ((integrable_sum _ fun i _ ↦ hint_comp i).const_mul _)
      ((integrable_sum _ hint_pair).const_mul _)
      (Filter.Eventually.of_forall fun X ↦ norm_sq_speciesComponentForce_le pq ψ X)
  rw [integral_weightedPairDistMeasure_eq pq hψ_meas hψ_int]
  split_ifs with hZ
  · have hemp : activePairs N₁ N₂ pq = ∅ := Finset.card_eq_zero.mp (by rwa [← pairNormConst_def])
    simpa [hemp] using hstep1
  · refine hstep1.trans ?_
    have hsum_nonneg : 0 ≤ ∑ p ∈ activePairs N₁ N₂ pq,
        ∫ X, ψ (pairDist X p.1 p.2) ^ 2 * pairDist X p.1 p.2 ^ 2 ∂ρ :=
      Finset.sum_nonneg fun p _ ↦ integral_nonneg fun X ↦ by positivity
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hsum_nonneg
    have hZ_eq : (pairNormConst N₁ N₂ pq : ℝ) =
        (speciesCount N₁ N₂ pq.1 : ℝ) * (pairInnerCount N₁ N₂ pq : ℝ) := by
      exact_mod_cast (speciesCount_mul_pairInnerCount N₁ N₂ pq).symm
    have hZ_pos : (0 : ℝ) < pairNormConst N₁ N₂ pq := Nat.cast_pos.2 (Nat.pos_of_ne_zero hZ)
    have hcard_ineq : (speciesCount N₁ N₂ pq.1 : ℝ) * (pairInnerCount N₁ N₂ pq : ℝ) ^ 2 ≤
        (speciesCount N₁ N₂ pq.1 : ℝ) * (totalAgents N₁ N₂ : ℝ) ^ 2 := by
      exact_mod_cast speciesCount_mul_pairInnerCount_sq_le N₁ N₂ pq
    have h1 : (pairInnerCount N₁ N₂ pq : ℝ) / (totalAgents N₁ N₂ : ℝ) ^ 3 ≤
        (speciesCount N₁ N₂ pq.1 : ℝ) /
          ((totalAgents N₁ N₂ : ℝ) * (pairNormConst N₁ N₂ pq : ℝ)) := by
      rw [div_le_div_iff₀ (pow_pos hN_pos 3) (mul_pos hN_pos hZ_pos)]
      calc (pairInnerCount N₁ N₂ pq : ℝ) * ((totalAgents N₁ N₂ : ℝ) *
            (pairNormConst N₁ N₂ pq : ℝ))
          = (totalAgents N₁ N₂ : ℝ) *
              ((speciesCount N₁ N₂ pq.1 : ℝ) * (pairInnerCount N₁ N₂ pq : ℝ) ^ 2) := by
            rw [hZ_eq]; ring
        _ ≤ (totalAgents N₁ N₂ : ℝ) *
              ((speciesCount N₁ N₂ pq.1 : ℝ) * (totalAgents N₁ N₂ : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hcard_ineq hN_pos.le
        _ = (speciesCount N₁ N₂ pq.1 : ℝ) * (totalAgents N₁ N₂ : ℝ) ^ 3 := by ring
    exact h1.trans_eq (by rw [div_mul_eq_div_div, div_eq_mul_inv])

/-- **Lemma A.2**: for `1 ≤ N₁`, `1 ≤ N₂`, and any measurable function
`ψ ∈ L^2(\tilde\rho_T^{pq,L})`, the squared $L^2(\rho_{\mathbf{X}})$ norm of the `(p, q)`
interaction force component is bounded by
$\frac{N - 1}{N} \|\psi\|_{L^2(\tilde\rho_T^{pq,L})}^2$. -/
theorem stateL2NormSq_speciesComponentForce_le {d N₁ N₂ : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {ρ : Measure (StateVec d N₁ N₂)}
    (pq : SpeciesPair) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_int : Integrable (fun r ↦ ψ r ^ 2) (weightedPairDistMeasure ρ pq)) :
    stateL2NormSq ρ (speciesComponentForce pq ψ) ≤
      ((totalAgents N₁ N₂ - 1 : ℝ) / (totalAgents N₁ N₂ : ℝ)) *
        ∫ r, ψ r ^ 2 ∂(weightedPairDistMeasure ρ pq) := by
  refine (stateL2NormSq_speciesComponentForce_le_speciesCount hN₁ hN₂ pq hψ_meas hψ_int).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun r ↦ sq_nonneg _)
  have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := by
    simp only [totalAgents_def, Nat.cast_add]; positivity
  refine div_le_div_of_nonneg_right ?_ hN_pos.le
  have hle : speciesCount N₁ N₂ pq.1 ≤ totalAgents N₁ N₂ - 1 :=
    speciesCount_le_totalAgents_sub_one hN₁ hN₂ pq.1
  have hge1 : 1 ≤ totalAgents N₁ N₂ := by simp only [totalAgents_def]; omega
  exact_mod_cast hle

/-! ### Zero-extended RKHS kernels and Proposition A.3 boundedness -/

section RKHSBounds

variable {R : ℝ} {H : SpeciesPair → Type*}
  [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]

variable (H) in
/-- Zero-extended reproducing kernel vector $K_r^{pq} \in \mathcal{H}_{K^{pq}}$ for
$r \in \mathbb{R}$, equal to `rkhsKer H pq ⟨r, hr⟩` on $[0, R]$ and `0` outside $[0, R]$. -/
noncomputable def extendZeroKer (pq : SpeciesPair) (r : ℝ) : H pq :=
  if hr : r ∈ Set.Icc (0 : ℝ) R then rkhsKer H pq ⟨r, hr⟩ else 0

variable (H) in
/-- Unfolding equation for `extendZeroKer`. -/
theorem extendZeroKer_def (pq : SpeciesPair) (r : ℝ) :
    extendZeroKer H pq r =
      if hr : r ∈ Set.Icc (0 : ℝ) R then rkhsKer H pq ⟨r, hr⟩ else 0 := by
  unfold extendZeroKer; rfl

variable (H) in
/-- Evaluation of `extendZeroKer` inside $[0, R]$. -/
@[simp]
theorem extendZeroKer_of_mem (pq : SpeciesPair) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) R) :
    extendZeroKer H pq r = rkhsKer H pq ⟨r, hr⟩ := by simp [extendZeroKer, hr]

variable (H) in
/-- Evaluation of `extendZeroKer` outside $[0, R]$. -/
@[simp]
theorem extendZeroKer_of_notMem (pq : SpeciesPair) {r : ℝ} (hr : r ∉ Set.Icc (0 : ℝ) R) :
    extendZeroKer H pq r = 0 := by simp [extendZeroKer, hr]

/-- Reproducing identity $\langle f, K_r^{pq} \rangle_{\mathcal{H}_{K^{pq}}} = f(r)$ for
zero-extended kernel vectors on $\mathbb{R}$. -/
@[simp]
theorem inner_extendZeroKer_right (pq : SpeciesPair) (f : H pq) (r : ℝ) :
    ⟪f, extendZeroKer H pq r⟫_ℝ = extendZero f r := by
  by_cases hr : r ∈ Set.Icc (0 : ℝ) R <;> simp [hr]

variable (H) in
/-- Zero-extended scalar Mercer kernel $K^{pq}(r', r)$ on $\mathbb{R} \times \mathbb{R}$,
vanishing when either argument lies outside $[0, R]$. -/
noncomputable def extendZeroKernel (pq : SpeciesPair) (r' r : ℝ) : ℝ :=
  if hr' : r' ∈ Set.Icc (0 : ℝ) R then
    if hr : r ∈ Set.Icc (0 : ℝ) R then rkhsKernel H pq ⟨r', hr'⟩ ⟨r, hr⟩ else 0
  else 0

variable (H) in
/-- Unfolding equation for `extendZeroKernel`. -/
theorem extendZeroKernel_def (pq : SpeciesPair) (r' r : ℝ) :
    extendZeroKernel H pq r' r =
      if hr' : r' ∈ Set.Icc (0 : ℝ) R then
        if hr : r ∈ Set.Icc (0 : ℝ) R then rkhsKernel H pq ⟨r', hr'⟩ ⟨r, hr⟩ else 0
      else 0 := by
  unfold extendZeroKernel; rfl

variable (H) in
/-- Inner-product representation of `extendZeroKernel` via `extendZeroKer`. -/
theorem extendZeroKernel_eq_inner (pq : SpeciesPair) (r' r : ℝ) :
    extendZeroKernel H pq r' r = ⟪extendZeroKer H pq r', extendZeroKer H pq r⟫_ℝ := by
  by_cases hr' : r' ∈ Set.Icc (0 : ℝ) R <;> by_cases hr : r ∈ Set.Icc (0 : ℝ) R <;>
    simp [extendZeroKernel, rkhsKernel_def, hr', hr]

/-- Continuity of RKHS functions on $[0, R]$ when the kernel map $r \mapsto K_r^{pq}$ is
continuous. -/
theorem continuous_rkhs_apply
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq)) (pq : SpeciesPair) (f : H pq) :
    Continuous (f : Set.Icc (0 : ℝ) R → ℝ) := by
  have heq : (f : Set.Icc (0 : ℝ) R → ℝ) = fun r ↦ ⟪rkhsKer H pq r, f⟫_ℝ :=
    funext fun r ↦ (inner_rkhsKer_left pq r f).symm
  rw [heq]; exact (hker_cont pq).inner continuous_const

/-- Measurability of `extendZero f` on $\mathbb{R}$ for $f \in \mathcal{H}_{K^{pq}}$. -/
theorem measurable_extendZero (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq)) (pq : SpeciesPair) (f : H pq) :
    Measurable (extendZero f) := by
  have heq : extendZero f =
      (Set.Icc (0 : ℝ) R).indicator (fun r ↦ f (Set.projIcc 0 R hR r)) := by
    ext r; by_cases hr : r ∈ Set.Icc (0 : ℝ) R <;> simp [hr, Set.projIcc_of_mem]
  rw [heq]
  exact ((continuous_rkhs_apply hker_cont pq f).comp continuous_projIcc).measurable.indicator
    measurableSet_Icc

/-- Strong measurability of `extendZeroKer H pq` on $\mathbb{R}$. -/
theorem stronglyMeasurable_extendZeroKer (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq)) (pq : SpeciesPair) :
    StronglyMeasurable (extendZeroKer H pq) := by
  have heq : extendZeroKer H pq =
      (Set.Icc (0 : ℝ) R).indicator (fun r ↦ rkhsKer H pq (Set.projIcc 0 R hR r)) := by
    ext r; by_cases hr : r ∈ Set.Icc (0 : ℝ) R <;> simp [hr, Set.projIcc_of_mem]
  rw [heq]
  exact ((hker_cont pq).comp continuous_projIcc).stronglyMeasurable.indicator measurableSet_Icc

private lemma kappa_nonneg (hR : 0 ≤ R) {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    (pq : SpeciesPair) : 0 ≤ κ pq :=
  ((hasBoundedKernel_def H κ).1 hκ pq ⟨0, le_rfl, hR⟩).1

/-- Uniform norm bound $\|K_r^{pq}\|_{\mathcal{H}_{K^{pq}}} \le \kappa_{pq}$ for zero-extended
kernel sections on $\mathbb{R}$. -/
theorem norm_extendZeroKer_le (hR : 0 ≤ R)
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ) (pq : SpeciesPair) (r : ℝ) :
    ‖extendZeroKer H pq r‖ ≤ κ pq := by
  by_cases hr : r ∈ Set.Icc (0 : ℝ) R
  · simp [hr, norm_rkhsKer_le hκ pq ⟨r, hr⟩]
  · simp [hr, kappa_nonneg hR hκ pq]

/-- Pointwise bound $|\tilde f(r)| \le \kappa_{pq} \|f\|_{\mathcal{H}_{K^{pq}}}$ for zero-extended
RKHS functions on $\mathbb{R}$. -/
theorem abs_extendZero_le (hR : 0 ≤ R)
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ) (pq : SpeciesPair) (f : H pq) (r : ℝ) :
    |extendZero f r| ≤ κ pq * ‖f‖ := by
  by_cases hr : r ∈ Set.Icc (0 : ℝ) R
  · simp [hr, abs_apply_le_kappa_mul_norm hκ pq f ⟨r, hr⟩]
  · simp [hr, mul_nonneg (kappa_nonneg hR hκ pq) (norm_nonneg f)]

end RKHSBounds

private lemma norm_sq_interactionForce_le_two_mul_sum {d N₁ N₂ : ℕ}
    (φ : SpeciesPair → ℝ → ℝ) (X : StateVec d N₁ N₂) (i : AgentIdx N₁ N₂) :
    ‖interactionForce φ X i‖ ^ 2 ≤
      2 * ∑ pq : SpeciesPair, ‖speciesComponentForce pq (φ pq) X i‖ ^ 2 := by
  have hsplit : interactionForce φ X i =
      speciesComponentForce (agentSpecies i, 0) (φ (agentSpecies i, 0)) X i +
        speciesComponentForce (agentSpecies i, 1) (φ (agentSpecies i, 1)) X i := by
    rw [interactionForce_eq_sum_speciesComponentForce, Finset.sum_apply, Fintype.sum_prod_type]
    rcases i with i | i <;> simp [speciesComponentForce_apply]
  have htwo : ‖interactionForce φ X i‖ ^ 2 ≤
      2 * (‖speciesComponentForce (agentSpecies i, 0) (φ (agentSpecies i, 0)) X i‖ ^ 2 +
        ‖speciesComponentForce (agentSpecies i, 1) (φ (agentSpecies i, 1)) X i‖ ^ 2) := by
    rw [hsplit]
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (speciesComponentForce (agentSpecies i, 0) (φ (agentSpecies i, 0)) X i)
        (speciesComponentForce (agentSpecies i, 1) (φ (agentSpecies i, 1)) X i)) 2
    nlinarith [sq_nonneg
      (‖speciesComponentForce (agentSpecies i, 0) (φ (agentSpecies i, 0)) X i‖ -
       ‖speciesComponentForce (agentSpecies i, 1) (φ (agentSpecies i, 1)) X i‖)]
  refine htwo.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rcases i with i | i <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, speciesComponentForce_apply]

section InteractionBounds

variable {d N₁ N₂ : ℕ} {R : ℝ} {H : SpeciesPair → Type*}
  [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]

private lemma measurable_prodRKHSExtendZero (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq)) (φ : ProdRKHS H) (pq : SpeciesPair) :
    Measurable (prodRKHSExtendZero φ pq) := by
  simpa [prodRKHSExtendZero_def] using measurable_extendZero hR hker_cont pq (φ pq)

private lemma abs_prodRKHSExtendZero_apply_le (hR : 0 ≤ R)
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    (φ : ProdRKHS H) (pq : SpeciesPair) (r : ℝ) :
    |prodRKHSExtendZero φ pq r| ≤ κ pq * ‖φ pq‖ := by
  rw [prodRKHSExtendZero_apply]
  exact abs_extendZero_le hR hκ pq (φ pq) r

private lemma abs_prodRKHSExtendZero_le (hR : 0 ≤ R)
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    (φ : ProdRKHS H) (pq : SpeciesPair) (r : ℝ) :
    |prodRKHSExtendZero φ pq r| ≤ maxKappa κ * ‖φ‖ :=
  (abs_prodRKHSExtendZero_apply_le hR hκ φ pq r).trans
    (mul_le_mul (le_maxKappa κ pq) (PiLp.norm_apply_le φ pq)
      (norm_nonneg _) (maxKappa_nonneg hR hκ))

private lemma abs_inner_dispVec_le (hR : 0 ≤ R)
    {X : StateVec d N₁ N₂} (hX : ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (i i' i'' : AgentIdx N₁ N₂) :
    |inner ℝ (dispVec X i i') (dispVec X i i'')| ≤ R ^ 2 := by
  calc _ ≤ ‖dispVec X i i'‖ * ‖dispVec X i i''‖ := abs_real_inner_le_norm _ _
    _ = pairDist X i i' * pairDist X i i'' := by rw [pairDist_def, pairDist_def]
    _ ≤ R * R := mul_le_mul (hX i i').2 (hX i i'').2 (hX i i'').1 hR
    _ = R ^ 2 := (sq R).symm

/-- Measurability of the agent-`i` interaction force generated by `φ : ProdRKHS H`. -/
theorem measurable_interactionForce (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    (φ : ProdRKHS H) (i : AgentIdx N₁ N₂) :
    Measurable (fun X : StateVec d N₁ N₂ ↦ interactionForce (prodRKHSExtendZero φ) X i) := by
  simp_rw [interactionForce_apply]
  have hterm : ∀ i' ∈ (Finset.univ : Finset (AgentIdx N₁ N₂)),
      Measurable (fun X : StateVec d N₁ N₂ ↦
        prodRKHSExtendZero φ (agentSpecies i, agentSpecies i') (pairDist X i i') •
          dispVec X i i') := fun i' _ ↦
    ((measurable_prodRKHSExtendZero hR hker_cont φ _).comp (measurable_pairDist i i')).smul
      (measurable_dispVec i i')
  exact (Finset.measurable_sum _ hterm).const_smul ((totalAgents N₁ N₂ : ℝ)⁻¹)

/-- Square-integrability of the agent-`i` interaction force generated by `φ : ProdRKHS H`. -/
theorem integrable_norm_sq_interactionForce (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (φ : ProdRKHS H) (i : AgentIdx N₁ N₂) :
    Integrable
      (fun X : StateVec d N₁ N₂ ↦ ‖interactionForce (prodRKHSExtendZero φ) X i‖ ^ 2) ρ := by
  by_cases hN0 : totalAgents N₁ N₂ = 0
  · have hzero : (fun X : StateVec d N₁ N₂ ↦
        ‖interactionForce (prodRKHSExtendZero φ) X i‖ ^ 2) = 0 := by
      ext X; simp [interactionForce_apply, hN0]
    rw [hzero]; exact integrable_zero _ _ _
  · have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
    refine Integrable.of_bound
      ((measurable_interactionForce hR hker_cont φ i).norm.pow_const 2).aestronglyMeasurable
      ((maxKappa κ * ‖φ‖ * R) ^ 2) ?_
    filter_upwards [hsupp] with X hX
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsum :
        ‖∑ i' : AgentIdx N₁ N₂,
          prodRKHSExtendZero φ (agentSpecies i, agentSpecies i') (pairDist X i i') •
            dispVec X i i'‖ ≤
          (totalAgents N₁ N₂ : ℝ) * (maxKappa κ * ‖φ‖ * R) := by
      calc _ ≤ ∑ i' : AgentIdx N₁ N₂,
            ‖prodRKHSExtendZero φ (agentSpecies i, agentSpecies i') (pairDist X i i') •
              dispVec X i i'‖ := norm_sum_le _ _
        _ ≤ ∑ _i' : AgentIdx N₁ N₂, maxKappa κ * ‖φ‖ * R := by
            refine Finset.sum_le_sum fun i' _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, ← pairDist_def]
            exact mul_le_mul (abs_prodRKHSExtendZero_le hR hκ φ _ _) (hX i i').2
              (pairDist_nonneg X i i') (mul_nonneg (maxKappa_nonneg hR hκ) (norm_nonneg φ))
        _ = (totalAgents N₁ N₂ : ℝ) * (maxKappa κ * ‖φ‖ * R) := by
            simp [totalAgents_def, Fintype.card_sum]
    simp only [interactionForce_apply, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, mul_pow]
    calc ((totalAgents N₁ N₂ : ℝ)⁻¹) ^ 2 * _ ^ 2
        ≤ ((totalAgents N₁ N₂ : ℝ)⁻¹) ^ 2 *
            ((totalAgents N₁ N₂ : ℝ) * (maxKappa κ * ‖φ‖ * R)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsum 2) (sq_nonneg _)
      _ = maxKappa κ ^ 2 * ‖φ‖ ^ 2 * R ^ 2 := by
          rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hN_pos.ne', one_pow, one_mul]; ring

private theorem stateL2NormSq_interactionForce_le_two_sum_speciesCount
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (φ : ProdRKHS H) :
    stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) ≤
      2 * ∑ pq : SpeciesPair,
        ((speciesCount N₁ N₂ pq.1 : ℝ) / (totalAgents N₁ N₂ : ℝ)) *
          ∫ r, (prodRKHSExtendZero φ pq r) ^ 2 ∂(weightedPairDistMeasure ρ pq) := by
  have hφ_int (pq : SpeciesPair) := integrable_sq_weightedPairDistMeasure hsupp pq
    (measurable_prodRKHSExtendZero hR hker_cont φ pq)
    (abs_prodRKHSExtendZero_apply_le hR hκ φ pq)
  have hint_sp (pq : SpeciesPair) := integrable_norm_sq_speciesComponentForce pq
    (measurable_prodRKHSExtendZero hR hker_cont φ pq) (hφ_int pq)
  have hint_i (i : AgentIdx N₁ N₂) :
      ∫ X, ∑ pq : SpeciesPair,
        ‖speciesComponentForce pq (prodRKHSExtendZero φ pq) X i‖ ^ 2 ∂ρ =
      ∑ pq : SpeciesPair,
        ∫ X, ‖speciesComponentForce pq (prodRKHSExtendZero φ pq) X i‖ ^ 2 ∂ρ :=
    integral_sum _ fun pq _ ↦ hint_sp pq i
  have h1 : stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) ≤
      2 * ∑ pq : SpeciesPair,
        stateL2NormSq ρ (speciesComponentForce pq (prodRKHSExtendZero φ pq)) := by
    simp only [stateL2NormSq_def, stateL2Inner_def, real_inner_self_eq_norm_sq]
    have hsum_int :
        (∑ i : AgentIdx N₁ N₂, ∫ X, ‖interactionForce (prodRKHSExtendZero φ) X i‖ ^ 2 ∂ρ) ≤
          ∑ i : AgentIdx N₁ N₂, ∫ X,
            2 * ∑ pq : SpeciesPair,
              ‖speciesComponentForce pq (prodRKHSExtendZero φ pq) X i‖ ^ 2 ∂ρ :=
      Finset.sum_le_sum fun i _ ↦ integral_mono
        (integrable_norm_sq_interactionForce hR hker_cont hκ hsupp φ i)
        ((integrable_sum (Finset.univ : Finset SpeciesPair) fun pq _ ↦ hint_sp pq i).const_mul 2)
        fun X ↦ norm_sq_interactionForce_le_two_mul_sum (prodRKHSExtendZero φ) X i
    calc ((totalAgents N₁ N₂ : ℝ)⁻¹) * _
        ≤ ((totalAgents N₁ N₂ : ℝ)⁻¹) *
            ∑ i : AgentIdx N₁ N₂, ∫ X,
              2 * ∑ pq : SpeciesPair,
                ‖speciesComponentForce pq (prodRKHSExtendZero φ pq) X i‖ ^ 2 ∂ρ :=
          mul_le_mul_of_nonneg_left hsum_int (inv_nonneg.2 (Nat.cast_nonneg _))
      _ = 2 * ∑ pq : SpeciesPair,
            ((totalAgents N₁ N₂ : ℝ)⁻¹) *
              ∑ i : AgentIdx N₁ N₂,
                ∫ X, ‖speciesComponentForce pq (prodRKHSExtendZero φ pq) X i‖ ^ 2 ∂ρ := by
          simp_rw [integral_const_mul, hint_i, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          ring
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact Finset.sum_le_sum fun pq _ ↦
    stateL2NormSq_speciesComponentForce_le_speciesCount hN₁ hN₂ pq
      (measurable_prodRKHSExtendZero hR hker_cont φ pq) (hφ_int pq)

/-- Bound $\|\mathcal{F}_{\boldsymbol{\varphi}}\|_{L^2(\rho_{\mathbf{X}})}^2 \le
2 \|\boldsymbol{\varphi}\|_{L^2(\tilde\rho_T^L)}^2$ from `\eqref{opinequality}`. -/
theorem stateL2NormSq_interactionForce_le_two_weighted
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (φ : ProdRKHS H) :
    stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) ≤
      2 * weightedL2NormSq ρ (prodRKHSExtendZero φ) := by
  refine (stateL2NormSq_interactionForce_le_two_sum_speciesCount hN₁ hN₂ hR hker_cont hκ hsupp
    φ).trans ?_
  rw [weightedL2NormSq_def, Finset.mul_sum]
  have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := by
    simp only [totalAgents_def, Nat.cast_add]; positivity
  have hterm (pq : SpeciesPair) :
      2 * (((speciesCount N₁ N₂ pq.1 : ℝ) / (totalAgents N₁ N₂ : ℝ)) *
        ∫ r, (prodRKHSExtendZero φ pq r) ^ 2 ∂(weightedPairDistMeasure ρ pq)) ≤
      2 * ∫ r, (prodRKHSExtendZero φ pq r) ^ 2 ∂(weightedPairDistMeasure ρ pq) := by
    have hratio : (speciesCount N₁ N₂ pq.1 : ℝ) / (totalAgents N₁ N₂ : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]
      have hle : speciesCount N₁ N₂ pq.1 ≤ totalAgents N₁ N₂ :=
        (speciesCount_le_totalAgents_sub_one hN₁ hN₂ pq.1).trans (Nat.sub_le _ 1)
      exact_mod_cast hle
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (integral_nonneg fun _ ↦ sq_nonneg _) hratio) zero_le_two
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun pq _ ↦ hterm pq

/-- **Proposition A.3 (componentwise boundedness, `\eqref{opinequality}`)**:
$\|\mathcal{F}_{\boldsymbol{\varphi}}\|_{L^2(\rho_{\mathbf{X}})}^2 \le
\sum_{p,q} 2 \kappa_{pq}^2 R^2 \|\varphi^{pq}\|_{\mathcal{H}_{K^{pq}}}^2$. -/
theorem stateL2NormSq_interactionForce_le_sum
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (φ : ProdRKHS H) :
    stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) ≤
      ∑ pq : SpeciesPair, 2 * κ pq ^ 2 * R ^ 2 * ‖φ pq‖ ^ 2 := by
  refine (stateL2NormSq_interactionForce_le_two_weighted hN₁ hN₂ hR hker_cont hκ hsupp φ).trans ?_
  rw [weightedL2NormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum (s := (Finset.univ : Finset SpeciesPair)) fun pq _ ↦ ?_
  have hint_le := integral_weightedPairDistMeasure_sq_le hsupp pq
    (measurable_prodRKHSExtendZero hR hker_cont φ pq)
    (abs_prodRKHSExtendZero_apply_le hR hκ φ pq)
  calc 2 * ∫ r, (prodRKHSExtendZero φ pq r) ^ 2 ∂(weightedPairDistMeasure ρ pq)
      ≤ 2 * ((κ pq * ‖φ pq‖) ^ 2 * R ^ 2) := mul_le_mul_of_nonneg_left hint_le zero_le_two
    _ = 2 * κ pq ^ 2 * R ^ 2 * ‖φ pq‖ ^ 2 := by ring

/-- **Proposition A.3 (product-norm boundedness, `\eqref{opinequality}`)**:
$\|\mathcal{F}_{\boldsymbol{\varphi}}\|_{L^2(\rho_{\mathbf{X}})}^2 \le
2 R^2 \kappa_{\max}^2 \|\boldsymbol{\varphi}\|_{\prod_{p,q}\mathcal{H}_{K^{pq}}}^2$. -/
theorem stateL2NormSq_interactionForce_le
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (φ : ProdRKHS H) :
    stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) ≤
      2 * R ^ 2 * maxKappa κ ^ 2 * ‖φ‖ ^ 2 := by
  refine (stateL2NormSq_interactionForce_le_sum hN₁ hN₂ hR hker_cont hκ hsupp φ).trans ?_
  calc ∑ pq : SpeciesPair, 2 * κ pq ^ 2 * R ^ 2 * ‖φ pq‖ ^ 2
      ≤ ∑ pq : SpeciesPair, 2 * R ^ 2 * maxKappa κ ^ 2 * ‖φ pq‖ ^ 2 := by
        refine Finset.sum_le_sum (s := (Finset.univ : Finset SpeciesPair)) fun pq _ ↦ ?_
        have hκ_sq : κ pq ^ 2 ≤ maxKappa κ ^ 2 :=
          pow_le_pow_left₀ (kappa_nonneg hR hκ pq) (le_maxKappa κ pq) 2
        have hmul : 2 * κ pq ^ 2 * R ^ 2 ≤ 2 * R ^ 2 * maxKappa κ ^ 2 := by nlinarith [sq_nonneg R]
        exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    _ = 2 * R ^ 2 * maxKappa κ ^ 2 * ∑ pq : SpeciesPair, ‖φ pq‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = 2 * R ^ 2 * maxKappa κ ^ 2 * ‖φ‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]

/-! ### Adjoint operator $A^*$ (`\eqref{adjoint}`) and population normal operator $B = A^* A$ -/

/-- **Proposition A.3 (adjoint operator $A^*$, `\eqref{adjoint}`)**: maps a vector field
$g : \mathbb{R}^{dN} \to \mathbb{R}^{dN}$ to the Bochner-integral tuple in
$\prod_{p,q} \mathcal{H}_{K^{pq}}$ with $(p, q)$-component
$\frac{1}{N^2} \int \sum_{i \in I_p} \sum_{i' \in I_q} \langle \mathbf{r}_{ii'}, g_i(\mathbf{X})
\rangle K_{r_{ii'}}^{pq} \, d\rho_{\mathbf{X}}$. -/
noncomputable def popAdjointOp
    (ρ : Measure (StateVec d N₁ N₂))
    (g : StateVec d N₁ N₂ → StateVec d N₁ N₂) : ProdRKHS H :=
  WithLp.toLp 2 fun pq ↦
    ((totalAgents N₁ N₂ : ℝ) ^ 2)⁻¹ •
      ∫ X, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
        (if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
          inner ℝ (dispVec X i i') (g X i) • extendZeroKer H pq (pairDist X i i')
        else 0) ∂ρ

/-- Unfolding equation for `popAdjointOp`. -/
theorem popAdjointOp_def
    (ρ : Measure (StateVec d N₁ N₂))
    (g : StateVec d N₁ N₂ → StateVec d N₁ N₂) :
    popAdjointOp (H := H) ρ g =
      WithLp.toLp 2 fun pq ↦
        ((totalAgents N₁ N₂ : ℝ) ^ 2)⁻¹ •
          ∫ X, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
            (if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
              inner ℝ (dispVec X i i') (g X i) • extendZeroKer H pq (pairDist X i i')
            else 0) ∂ρ := by
  unfold popAdjointOp; rfl

/-- Componentwise evaluation of `popAdjointOp` (`\eqref{adjoint}`). -/
@[simp]
theorem popAdjointOp_apply
    (ρ : Measure (StateVec d N₁ N₂))
    (g : StateVec d N₁ N₂ → StateVec d N₁ N₂) (pq : SpeciesPair) :
    popAdjointOp (H := H) ρ g pq =
      ((totalAgents N₁ N₂ : ℝ) ^ 2)⁻¹ •
        ∫ X, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
          (if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
            inner ℝ (dispVec X i i') (g X i) • extendZeroKer H pq (pairDist X i i')
          else 0) ∂ρ := by
  unfold popAdjointOp; rfl

/-- **Proposition A.3 (adjoint duality identity, `\eqref{adjoint}`)**: under Assumption A.1
(`HasL2DispVec ρ`) and $g \in L^2(\mathbb{R}^{dN}; \rho_{\mathbf{X}}; \mathbb{R}^{dN})$,
$\langle \mathcal{F}_{\boldsymbol{\psi}}, g \rangle_{L^2(\rho_{\mathbf{X}})} =
\langle \boldsymbol{\psi}, A^* g \rangle_{\prod_{p,q} \mathcal{H}_{K^{pq}}}$. -/
theorem stateL2Inner_interactionForce_eq_inner_popAdjointOp (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} (hr_int : HasL2DispVec ρ)
    {g : StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (hg_aesm : ∀ i, AEStronglyMeasurable (fun X ↦ g X i) ρ)
    (hg_int : ∀ i, Integrable (fun X ↦ ‖g X i‖ ^ 2) ρ)
    (ψ : ProdRKHS H) :
    stateL2Inner ρ (fun X ↦ interactionForce (prodRKHSExtendZero ψ) X) g =
      ⟪ψ, popAdjointOp (H := H) ρ g⟫_ℝ := by
  rw [hasL2DispVec_def] at hr_int
  have hint_inner (i i' : AgentIdx N₁ N₂) :
      Integrable (fun X ↦ inner ℝ (dispVec X i i') (g X i)) ρ := by
    refine ((hr_int i i').add (hg_int i)).mono'
      ((Continuous.inner continuous_fst continuous_snd).comp_aestronglyMeasurable
        ((measurable_dispVec i i').aestronglyMeasurable.prodMk (hg_aesm i))) ?_
    filter_upwards with X
    rw [Real.norm_eq_abs]
    calc |inner ℝ (dispVec X i i') (g X i)|
        ≤ ‖dispVec X i i'‖ * ‖g X i‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖dispVec X i i'‖ ^ 2 + ‖g X i‖ ^ 2 := by
          nlinarith [sq_nonneg (‖dispVec X i i'‖ - ‖g X i‖)]
  have hint_vec (pq : SpeciesPair) (i i' : AgentIdx N₁ N₂) :
      Integrable (fun X : StateVec d N₁ N₂ ↦
        if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
          inner ℝ (dispVec X i i') (g X i) • extendZeroKer H pq (pairDist X i i')
        else 0) ρ := by
    split_ifs
    · have haesm_ker : AEStronglyMeasurable
          (fun X : StateVec d N₁ N₂ ↦ extendZeroKer H pq (pairDist X i i')) ρ :=
        ((stronglyMeasurable_extendZeroKer hR hker_cont pq).comp_measurable
          (measurable_pairDist i i')).aestronglyMeasurable
      refine ((hint_inner i i').norm.mul_const (κ pq)).mono'
        ((hint_inner i i').aestronglyMeasurable.smul haesm_ker) ?_
      filter_upwards with X
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_extendZeroKer_le hR hκ pq _) (norm_nonneg _)
    · exact integrable_zero _ _ _
  have hint_sum_vec (pq : SpeciesPair) :
      Integrable (fun X : StateVec d N₁ N₂ ↦
        ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
          if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
            inner ℝ (dispVec X i i') (g X i) • extendZeroKer H pq (pairDist X i i')
          else 0) ρ :=
    integrable_sum _ fun i _ ↦ integrable_sum _ fun i' _ ↦ hint_vec pq i i'
  have hint_prod (i i' : AgentIdx N₁ N₂) :
      Integrable (fun X : StateVec d N₁ N₂ ↦
        prodRKHSExtendZero ψ (agentSpecies i, agentSpecies i') (pairDist X i i') *
          inner ℝ (dispVec X i i') (g X i)) ρ := by
    have hmeas_ψ : Measurable (fun X : StateVec d N₁ N₂ ↦
        prodRKHSExtendZero ψ (agentSpecies i, agentSpecies i') (pairDist X i i')) :=
      (measurable_prodRKHSExtendZero hR hker_cont ψ _).comp (measurable_pairDist i i')
    refine ((hint_inner i i').norm.const_mul (maxKappa κ * ‖ψ‖)).mono'
      (hmeas_ψ.aestronglyMeasurable.mul (hint_inner i i').aestronglyMeasurable) ?_
    filter_upwards with X
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_prodRKHSExtendZero_le hR hκ ψ _ _) (abs_nonneg _)
  have hrhs :
      ⟪ψ, popAdjointOp (H := H) ρ g⟫_ℝ =
        ((totalAgents N₁ N₂ : ℝ) ^ 2)⁻¹ *
          ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
            ∫ X, prodRKHSExtendZero ψ (agentSpecies i, agentSpecies i') (pairDist X i i') *
              inner ℝ (dispVec X i i') (g X i) ∂ρ := by
    rw [PiLp.inner_apply]
    have hcomm (pq : SpeciesPair) :
        ⟪ψ pq, popAdjointOp (H := H) ρ g pq⟫_ℝ =
          ((totalAgents N₁ N₂ : ℝ) ^ 2)⁻¹ *
            ∫ X, ⟪ψ pq, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
              if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
                inner ℝ (dispVec X i i') (g X i) • extendZeroKer H pq (pairDist X i i')
              else 0⟫_ℝ ∂ρ := by
      rw [popAdjointOp_apply, inner_smul_right]
      congr 1
      exact ((innerSL ℝ (ψ pq)).integral_comp_comm (hint_sum_vec pq)).symm
    have hint_fn (pq : SpeciesPair) :
        Integrable (fun X ↦ ⟪ψ pq, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
          if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
            inner ℝ (dispVec X i i') (g X i) • extendZeroKer H pq (pairDist X i i')
          else 0⟫_ℝ) ρ := (innerSL ℝ (ψ pq)).integrable_comp (hint_sum_vec pq)
    simp_rw [hcomm, ← Finset.mul_sum]
    rw [← integral_sum (Finset.univ : Finset SpeciesPair) (fun pq _ ↦ hint_fn pq)]
    congr 1
    have hpt (X : StateVec d N₁ N₂) :
        (∑ pq : SpeciesPair,
          ⟪ψ pq, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
            if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
              inner ℝ (dispVec X i i') (g X i) • extendZeroKer H pq (pairDist X i i')
            else 0⟫_ℝ) =
          ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
            prodRKHSExtendZero ψ (agentSpecies i, agentSpecies i') (pairDist X i i') *
              inner ℝ (dispVec X i i') (g X i) := by
      simp_rw [inner_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.sum_eq_single (agentSpecies i, agentSpecies i')]
      · simp [inner_smul_right, mul_comm]
      · intro pq _ hpq
        have hnot : ¬ (agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2) := fun h ↦
          hpq (Prod.ext h.1.symm h.2.symm)
        simp [hnot]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [hpt]
    rw [integral_sum _ fun i _ ↦ integrable_sum _ fun i' _ ↦ hint_prod i i']
    exact Finset.sum_congr rfl fun i _ ↦ integral_sum _ fun i' _ ↦ hint_prod i i'
  rw [hrhs, stateL2Inner_def]
  have hlhs_i (i : AgentIdx N₁ N₂) :
      (∫ X, inner ℝ (interactionForce (prodRKHSExtendZero ψ) X i) (g X i) ∂ρ) =
        ((totalAgents N₁ N₂ : ℝ)⁻¹) *
          ∑ i' : AgentIdx N₁ N₂,
            ∫ X, prodRKHSExtendZero ψ (agentSpecies i, agentSpecies i') (pairDist X i i') *
              inner ℝ (dispVec X i i') (g X i) ∂ρ := by
    have hpt (X : StateVec d N₁ N₂) :
        inner ℝ (interactionForce (prodRKHSExtendZero ψ) X i) (g X i) =
          ((totalAgents N₁ N₂ : ℝ)⁻¹) *
            ∑ i' : AgentIdx N₁ N₂,
              prodRKHSExtendZero ψ (agentSpecies i, agentSpecies i') (pairDist X i i') *
                inner ℝ (dispVec X i i') (g X i) := by
      simp only [interactionForce_apply, inner_smul_left, sum_inner, RCLike.conj_to_real]
    simp_rw [hpt, integral_const_mul]
    congr 1
    exact integral_sum _ fun i' _ ↦ hint_prod i i'
  simp_rw [hlhs_i, ← Finset.mul_sum, ← mul_assoc, sq, mul_inv]

private noncomputable def popNormalIntegrand
    (φ : ProdRKHS H) (pq : SpeciesPair) (X : StateVec d N₁ N₂) : H pq :=
  ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
    if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
      (∑ i'' : AgentIdx N₁ N₂,
        prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
          inner ℝ (dispVec X i i') (dispVec X i i'')) •
        extendZeroKer H pq (pairDist X i i')
    else 0

private lemma stronglyMeasurable_popNormalIntegrand (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    (φ : ProdRKHS H) (pq : SpeciesPair) :
    StronglyMeasurable (popNormalIntegrand (d := d) (N₁ := N₁) (N₂ := N₂) φ pq) := by
  unfold popNormalIntegrand
  have hterm_inner (i i' : AgentIdx N₁ N₂) :
      ∀ i'' ∈ (Finset.univ : Finset (AgentIdx N₁ N₂)),
        Measurable (fun X : StateVec d N₁ N₂ ↦
          prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
            inner ℝ (dispVec X i i') (dispVec X i i'')) := fun i'' _ ↦
    ((measurable_prodRKHSExtendZero hR hker_cont φ _).comp (measurable_pairDist i i'')).mul
      ((Continuous.inner continuous_fst continuous_snd).measurable.comp
        ((measurable_dispVec i i').prodMk (measurable_dispVec i i'')))
  have hterm2 (i : AgentIdx N₁ N₂) :
      ∀ i' ∈ (Finset.univ : Finset (AgentIdx N₁ N₂)),
        StronglyMeasurable (fun X : StateVec d N₁ N₂ ↦
          if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
            (∑ i'' : AgentIdx N₁ N₂,
              prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
                inner ℝ (dispVec X i i') (dispVec X i i'')) •
              extendZeroKer H pq (pairDist X i i')
          else 0) := fun i' _ ↦ by
    split_ifs
    · exact (Finset.measurable_sum _ (hterm_inner i i')).stronglyMeasurable.smul
        ((stronglyMeasurable_extendZeroKer hR hker_cont pq).comp_measurable
          (measurable_pairDist i i'))
    · exact stronglyMeasurable_const
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.stronglyMeasurable_fun_sum Finset.univ (hterm2 i)

private lemma norm_popNormalIntegrand_le (hR : 0 ≤ R)
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {X : StateVec d N₁ N₂} (hX : ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (φ : ProdRKHS H) (pq : SpeciesPair) :
    ‖popNormalIntegrand φ pq X‖ ≤
      (totalAgents N₁ N₂ : ℝ) ^ 3 * (maxKappa κ * ‖φ‖ * R ^ 2 * κ pq) := by
  have hκpq : 0 ≤ κ pq := kappa_nonneg hR hκ pq
  have hkmax : 0 ≤ maxKappa κ := maxKappa_nonneg hR hκ
  have hterm (i i' : AgentIdx N₁ N₂) :
      ‖if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
        (∑ i'' : AgentIdx N₁ N₂,
          prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
            inner ℝ (dispVec X i i') (dispVec X i i'')) •
          extendZeroKer H pq (pairDist X i i')
      else 0‖ ≤ (totalAgents N₁ N₂ : ℝ) * (maxKappa κ * ‖φ‖ * R ^ 2 * κ pq) := by
    split_ifs
    · rw [norm_smul, Real.norm_eq_abs]
      have hsum_le :
          |∑ i'' : AgentIdx N₁ N₂,
            prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
              inner ℝ (dispVec X i i') (dispVec X i i'')| ≤
            (totalAgents N₁ N₂ : ℝ) * (maxKappa κ * ‖φ‖ * R ^ 2) := by
        calc _ ≤ ∑ i'' : AgentIdx N₁ N₂,
              |prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
                inner ℝ (dispVec X i i') (dispVec X i i'')| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i'' : AgentIdx N₁ N₂, maxKappa κ * ‖φ‖ * R ^ 2 :=
              Finset.sum_le_sum fun i'' _ ↦ by
                rw [abs_mul]
                exact mul_le_mul (abs_prodRKHSExtendZero_le hR hκ φ _ _)
                  (abs_inner_dispVec_le hR hX i i' i'') (abs_nonneg _)
                  (mul_nonneg hkmax (norm_nonneg φ))
          _ = (totalAgents N₁ N₂ : ℝ) * (maxKappa κ * ‖φ‖ * R ^ 2) := by
              simp [totalAgents_def, Fintype.card_sum]
      calc _ * ‖extendZeroKer H pq (pairDist X i i')‖
          ≤ ((totalAgents N₁ N₂ : ℝ) * (maxKappa κ * ‖φ‖ * R ^ 2)) * κ pq :=
            mul_le_mul hsum_le (norm_extendZeroKer_le hR hκ pq _) (norm_nonneg _) (by positivity)
        _ = (totalAgents N₁ N₂ : ℝ) * (maxKappa κ * ‖φ‖ * R ^ 2 * κ pq) := by ring
    · rw [norm_zero]; positivity
  calc ‖popNormalIntegrand φ pq X‖
      ≤ ∑ i : AgentIdx N₁ N₂, ‖∑ i' : AgentIdx N₁ N₂,
          if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
            (∑ i'' : AgentIdx N₁ N₂,
              prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
                inner ℝ (dispVec X i i') (dispVec X i i'')) •
              extendZeroKer H pq (pairDist X i i')
          else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _i : AgentIdx N₁ N₂, ∑ _i' : AgentIdx N₁ N₂,
          (totalAgents N₁ N₂ : ℝ) * (maxKappa κ * ‖φ‖ * R ^ 2 * κ pq) :=
        Finset.sum_le_sum fun i _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' _ ↦ hterm i i')
    _ = (totalAgents N₁ N₂ : ℝ) ^ 3 * (maxKappa κ * ‖φ‖ * R ^ 2 * κ pq) := by
        simp [totalAgents_def, Fintype.card_sum]; ring

private lemma integrable_popNormalIntegrand (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (φ : ProdRKHS H) (pq : SpeciesPair) :
    Integrable (popNormalIntegrand φ pq) ρ :=
  Integrable.of_bound
    (stronglyMeasurable_popNormalIntegrand hR hker_cont φ pq).aestronglyMeasurable
    ((totalAgents N₁ N₂ : ℝ) ^ 3 * (maxKappa κ * ‖φ‖ * R ^ 2 * κ pq))
    (by filter_upwards [hsupp] with X hX; exact norm_popNormalIntegrand_le hR hκ hX φ pq)

/-- Population normal operator $B = A^* A : \prod_{p,q} \mathcal{H}_{K^{pq}} \toL[\mathbb{R}]
\prod_{p,q} \mathcal{H}_{K^{pq}}$ defined by Bochner integration (`\eqref{positive}`). -/
noncomputable def popNormalOp (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R) :
    ProdRKHS H →L[ℝ] ProdRKHS H :=
  let B_lin : ProdRKHS H →ₗ[ℝ] ProdRKHS H :=
    { toFun := fun φ ↦ WithLp.toLp 2 fun pq ↦
        ((totalAgents N₁ N₂ : ℝ) ^ 3)⁻¹ • ∫ X, popNormalIntegrand φ pq X ∂ρ
      map_add' := fun φ₁ φ₂ ↦ WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun pq ↦ by
        have hadd :
            popNormalIntegrand (d := d) (N₁ := N₁) (N₂ := N₂) (φ₁ + φ₂) pq =
              popNormalIntegrand (d := d) (N₁ := N₁) (N₂ := N₂) φ₁ pq +
                popNormalIntegrand (d := d) (N₁ := N₁) (N₂ := N₂) φ₂ pq := by
          funext X; simp only [popNormalIntegrand, Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
          split_ifs
          · rw [← add_smul]; congr 1; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i'' _ ↦ ?_
            have hlin : prodRKHSExtendZero (φ₁ + φ₂) (agentSpecies i, agentSpecies i'')
                (pairDist X i i'') =
                prodRKHSExtendZero φ₁ (agentSpecies i, agentSpecies i'') (pairDist X i i'') +
                prodRKHSExtendZero φ₂ (agentSpecies i, agentSpecies i'') (pairDist X i i'') := by
              by_cases hr : pairDist X i i'' ∈ Set.Icc (0 : ℝ) R <;> simp [hr]
            rw [hlin, add_mul]
          · simp
        simp only [WithLp.ofLp_add, Pi.add_apply, hadd]
        rw [integral_add (integrable_popNormalIntegrand hR hker_cont hκ hsupp φ₁ pq)
          (integrable_popNormalIntegrand hR hker_cont hκ hsupp φ₂ pq), smul_add])
      map_smul' := fun c φ ↦ WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun pq ↦ by
        have hsmul :
            popNormalIntegrand (d := d) (N₁ := N₁) (N₂ := N₂) (c • φ) pq =
              c • popNormalIntegrand (d := d) (N₁ := N₁) (N₂ := N₂) φ pq := by
          funext X; simp only [popNormalIntegrand, Pi.smul_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
          split_ifs
          · rw [smul_smul]; congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i'' _ ↦ ?_
            have hlin : prodRKHSExtendZero (c • φ) (agentSpecies i, agentSpecies i'')
                (pairDist X i i'') =
                c * prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') := by
              by_cases hr : pairDist X i i'' ∈ Set.Icc (0 : ℝ) R <;> simp [hr]
            rw [hlin, mul_assoc]
          · simp
        simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, hsmul]
        rw [integral_smul, smul_comm]) }
  LinearMap.mkContinuous B_lin (2 * maxKappa κ ^ 2 * R ^ 2)
    (fun φ ↦ by
      have hkmax : 0 ≤ maxKappa κ := maxKappa_nonneg hR hκ
      rw [PiLp.norm_eq_of_L2]
      have hcomp (pq : SpeciesPair) :
          ‖B_lin φ pq‖ ≤ maxKappa κ ^ 2 * R ^ 2 * ‖φ‖ := by
        have heq : B_lin φ pq =
            ((totalAgents N₁ N₂ : ℝ) ^ 3)⁻¹ • ∫ X, popNormalIntegrand φ pq X ∂ρ := rfl
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hint_le : ‖∫ X, popNormalIntegrand φ pq X ∂ρ‖ ≤
            (totalAgents N₁ N₂ : ℝ) ^ 3 * (maxKappa κ * ‖φ‖ * R ^ 2 * κ pq) :=
          (norm_integral_le_integral_norm _).trans <|
            (integral_mono_ae (integrable_popNormalIntegrand hR hker_cont hκ hsupp φ pq).norm
              (integrable_const _)
              (by filter_upwards [hsupp] with X hX; exact norm_popNormalIntegrand_le hR hκ hX φ pq)
            ).trans_eq (by simp)
        by_cases hN0 : totalAgents N₁ N₂ = 0
        · simp only [hN0, CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, inv_zero, zero_mul]; positivity
        · have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
          calc ((totalAgents N₁ N₂ : ℝ) ^ 3)⁻¹ * ‖∫ X, popNormalIntegrand φ pq X ∂ρ‖
              ≤ ((totalAgents N₁ N₂ : ℝ) ^ 3)⁻¹ *
                  ((totalAgents N₁ N₂ : ℝ) ^ 3 * (maxKappa κ * ‖φ‖ * R ^ 2 * κ pq)) :=
                mul_le_mul_of_nonneg_left hint_le (by positivity)
            _ = maxKappa κ * ‖φ‖ * R ^ 2 * κ pq := by
                rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hN_pos.ne'), one_mul]
            _ ≤ maxKappa κ * ‖φ‖ * R ^ 2 * maxKappa κ :=
                mul_le_mul_of_nonneg_left (le_maxKappa κ pq) (by positivity)
            _ = maxKappa κ ^ 2 * R ^ 2 * ‖φ‖ := by ring
      have hcard : (∑ _pq : SpeciesPair, (maxKappa κ ^ 2 * R ^ 2 * ‖φ‖) ^ 2) =
          (2 * maxKappa κ ^ 2 * R ^ 2 * ‖φ‖) ^ 2 := by simp [Fintype.card_prod]; ring
      calc Real.sqrt (∑ pq : SpeciesPair, ‖B_lin φ pq‖ ^ 2)
          ≤ Real.sqrt (∑ _pq : SpeciesPair, (maxKappa κ ^ 2 * R ^ 2 * ‖φ‖) ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum (s := (Finset.univ : Finset SpeciesPair))
              fun pq _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcomp pq) 2)
        _ = 2 * maxKappa κ ^ 2 * R ^ 2 * ‖φ‖ := by rw [hcard, Real.sqrt_sq (by positivity)])

/-- Componentwise evaluation of `popNormalOp` (`\eqref{positive}`). -/
theorem popNormalOp_apply (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (φ : ProdRKHS H) (pq : SpeciesPair) :
    popNormalOp hR hker_cont hκ hsupp φ pq =
      ((totalAgents N₁ N₂ : ℝ) ^ 3)⁻¹ •
        ∫ X, (∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
          if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
            (∑ i'' : AgentIdx N₁ N₂,
              prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
                inner ℝ (dispVec X i i') (dispVec X i i'')) •
              extendZeroKer H pq (pairDist X i i')
          else 0) ∂ρ := by
  unfold popNormalOp popNormalIntegrand; rfl

/-- **Proposition A.3 ($B = A^* A$ factorization, `\eqref{positive}`)**:
$B \boldsymbol{\varphi} = A^*(\mathcal{F}_{\boldsymbol{\varphi}})$. -/
theorem popNormalOp_eq_popAdjointOp_interactionForce (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (φ : ProdRKHS H) :
    popNormalOp hR hker_cont hκ hsupp φ =
      popAdjointOp (H := H) ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) := by
  refine WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun pq ↦ ?_)
  change popNormalOp hR hker_cont hκ hsupp φ pq =
    popAdjointOp (H := H) ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) pq
  rw [popNormalOp_apply, popAdjointOp_apply]
  have hint :
      (fun X : StateVec d N₁ N₂ ↦
        ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
          if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
            inner ℝ (dispVec X i i') (interactionForce (prodRKHSExtendZero φ) X i) •
              extendZeroKer H pq (pairDist X i i')
          else 0) =
      fun X ↦ ((totalAgents N₁ N₂ : ℝ)⁻¹) • popNormalIntegrand φ pq X := by
    funext X
    simp only [popNormalIntegrand, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    split_ifs
    · simp only [interactionForce_apply, inner_smul_right, inner_sum, mul_smul]
    · simp
  rw [hint, integral_smul, smul_smul, pow_succ (totalAgents N₁ N₂ : ℝ) 2, mul_inv]
  rfl

/-- **Fundamental inner-product identity for `popNormalOp`**:
$\langle \boldsymbol{\psi}, B \boldsymbol{\varphi} \rangle_{\prod_{p,q} \mathcal{H}_{K^{pq}}} =
\langle \mathcal{F}_{\boldsymbol{\psi}}, \mathcal{F}_{\boldsymbol{\varphi}}
\rangle_{L^2(\rho_{\mathbf{X}})}$. -/
theorem inner_popNormalOp_right (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (ψ φ : ProdRKHS H) :
    ⟪ψ, popNormalOp hR hker_cont hκ hsupp φ⟫_ℝ =
      stateL2Inner ρ (fun X ↦ interactionForce (prodRKHSExtendZero ψ) X)
        (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) := by
  rw [popNormalOp_eq_popAdjointOp_interactionForce,
    ← stateL2Inner_interactionForce_eq_inner_popAdjointOp hR hker_cont hκ
      (hasL2DispVec_of_ae_pairDist_mem_Icc hsupp)
      (fun i ↦ (measurable_interactionForce hR hker_cont φ i).aestronglyMeasurable)
      (integrable_norm_sq_interactionForce hR hker_cont hκ hsupp φ) ψ]

/-- Quadratic form identity
$\langle \boldsymbol{\varphi}, B \boldsymbol{\varphi} \rangle =
\|\mathcal{F}_{\boldsymbol{\varphi}}\|_{L^2(\rho_{\mathbf{X}})}^2$. -/
theorem inner_popNormalOp_self (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (φ : ProdRKHS H) :
    ⟪φ, popNormalOp hR hker_cont hκ hsupp φ⟫_ℝ =
      stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) := by
  rw [stateL2NormSq_def]
  exact inner_popNormalOp_right hR hker_cont hκ hsupp φ φ

/-- **Proposition A.3 (self-adjointness)**: `popNormalOp` is self-adjoint on `ProdRKHS H`. -/
theorem popNormalOp_isSymmetric (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R) :
    IsSelfAdjoint (popNormalOp hR hker_cont hκ hsupp) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  change ⟪popNormalOp hR hker_cont hκ hsupp ψ, φ⟫_ℝ = ⟪ψ, popNormalOp hR hker_cont hκ hsupp φ⟫_ℝ
  rw [real_inner_comm,
    inner_popNormalOp_right hR hker_cont hκ hsupp φ ψ,
    inner_popNormalOp_right hR hker_cont hκ hsupp ψ φ]
  simp only [stateL2Inner_def, real_inner_comm]

/-- **Proposition A.3 (positivity)**: `popNormalOp` is a positive operator on `ProdRKHS H`. -/
theorem popNormalOp_isPositive (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R) :
    (popNormalOp hR hker_cont hκ hsupp).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp
    (popNormalOp_isSymmetric hR hker_cont hκ hsupp), fun φ ↦ ?_⟩
  change 0 ≤ ⟪popNormalOp hR hker_cont hκ hsupp φ, φ⟫_ℝ
  rw [real_inner_comm, inner_popNormalOp_self]
  simp only [stateL2NormSq_def, stateL2Inner_def, real_inner_self_eq_norm_sq]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun X ↦ sq_nonneg _)

/-- Cauchy–Schwarz inequality for `stateL2Inner`. -/
theorem stateL2Inner_sq_le {ρ : Measure (StateVec d N₁ N₂)}
    {f g : StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (hf_meas : ∀ i, AEStronglyMeasurable (fun X ↦ f X i) ρ)
    (hg_meas : ∀ i, AEStronglyMeasurable (fun X ↦ g X i) ρ)
    (hf : ∀ i, Integrable (fun X ↦ ‖f X i‖ ^ 2) ρ)
    (hg : ∀ i, Integrable (fun X ↦ ‖g X i‖ ^ 2) ρ) :
    stateL2Inner ρ f g ^ 2 ≤ stateL2NormSq ρ f * stateL2NormSq ρ g := by
  have hint_fg (i : AgentIdx N₁ N₂) : Integrable (fun X ↦ inner ℝ (f X i) (g X i)) ρ := by
    refine ((hf i).add (hg i)).mono'
      ((Continuous.inner continuous_fst continuous_snd).comp_aestronglyMeasurable
        ((hf_meas i).prodMk (hg_meas i))) ?_
    filter_upwards with X
    rw [Real.norm_eq_abs]
    calc |inner ℝ (f X i) (g X i)| ≤ ‖f X i‖ * ‖g X i‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖f X i‖ ^ 2 + ‖g X i‖ ^ 2 := by nlinarith [sq_nonneg (‖f X i‖ - ‖g X i‖)]
  set A : ℝ := ∑ i : AgentIdx N₁ N₂, ∫ X, ‖f X i‖ ^ 2 ∂ρ
  set B : ℝ := ∑ i : AgentIdx N₁ N₂, ∫ X, inner ℝ (f X i) (g X i) ∂ρ
  set C : ℝ := ∑ i : AgentIdx N₁ N₂, ∫ X, ‖g X i‖ ^ 2 ∂ρ
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    have hint_comb (i : AgentIdx N₁ N₂) :
        ∫ X, ‖f X i + t • g X i‖ ^ 2 ∂ρ =
          ∫ X, ‖f X i‖ ^ 2 ∂ρ + (2 * t) * ∫ X, inner ℝ (f X i) (g X i) ∂ρ +
            t ^ 2 * ∫ X, ‖g X i‖ ^ 2 ∂ρ := by
      have hint1 : Integrable (fun X ↦ ‖f X i‖ ^ 2 + (2 * t) * inner ℝ (f X i) (g X i)) ρ :=
        (hf i).add ((hint_fg i).const_mul (2 * t))
      have heq : (fun X ↦ ‖f X i + t • g X i‖ ^ 2) =
          fun X ↦ (‖f X i‖ ^ 2 + (2 * t) * inner ℝ (f X i) (g X i)) + t ^ 2 * ‖g X i‖ ^ 2 := by
        ext X
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [heq, integral_add hint1 ((hg i).const_mul (t ^ 2)),
        integral_add (hf i) ((hint_fg i).const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    have hnonneg : 0 ≤ ∑ i : AgentIdx N₁ N₂, ∫ X, ‖f X i + t • g X i‖ ^ 2 ∂ρ :=
      Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    simp_rw [hint_comb, Finset.sum_add_distrib, ← Finset.mul_sum] at hnonneg; linarith
  have hB_sq : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hC with hC0 | hCpos
    · by_cases hB0 : B = 0
      · simp [hB0, ← hC0]
      · have h1 := hquad (-A / B)
        rw [← hC0, mul_zero, add_zero, show 2 * (-A / B) * B = -2 * A by field_simp] at h1
        have h2 := hquad (-B)
        rw [← hC0, show A = 0 by linarith] at h2; nlinarith
    · have hid : C * (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) = A * C - B ^ 2 := by
        field_simp; ring
      linarith [mul_nonneg hCpos.le (hquad (-B / C))]
  simp only [stateL2Inner_def, stateL2NormSq_def, real_inner_self_eq_norm_sq]
  calc (((totalAgents N₁ N₂ : ℝ)⁻¹) * B) ^ 2
      = (((totalAgents N₁ N₂ : ℝ)⁻¹) ^ 2) * B ^ 2 := by ring
    _ ≤ (((totalAgents N₁ N₂ : ℝ)⁻¹) ^ 2) * (A * C) := mul_le_mul_of_nonneg_left hB_sq (sq_nonneg _)
    _ = (((totalAgents N₁ N₂ : ℝ)⁻¹) * A) * (((totalAgents N₁ N₂ : ℝ)⁻¹) * C) := by ring

/-- **Proposition A.3 (operator norm bound)**:
$\|B\| \le 2 R^2 \kappa_{\max}^2$. -/
theorem norm_popNormalOp_le (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R) :
    ‖popNormalOp hR hker_cont hκ hsupp‖ ≤ 2 * R ^ 2 * maxKappa κ ^ 2 := by
  set B := popNormalOp hR hker_cont hκ hsupp
  set C := 2 * R ^ 2 * maxKappa κ ^ 2
  have hC : 0 ≤ C := by positivity [maxKappa_nonneg hR hκ]
  refine ContinuousLinearMap.opNorm_le_bound B hC fun φ ↦ ?_
  by_cases hBφ : B φ = 0
  · simp [hBφ, mul_nonneg hC (norm_nonneg φ)]
  · have hpos : 0 < ‖B φ‖ := norm_pos_iff.2 hBφ
    have hcs := stateL2Inner_sq_le
      (fun i ↦ (measurable_interactionForce hR hker_cont (B φ) i).aestronglyMeasurable)
      (fun i ↦ (measurable_interactionForce hR hker_cont φ i).aestronglyMeasurable)
      (integrable_norm_sq_interactionForce hR hker_cont hκ hsupp (B φ))
      (integrable_norm_sq_interactionForce hR hker_cont hκ hsupp φ)
    rw [← inner_popNormalOp_right hR hker_cont hκ hsupp (B φ) φ, real_inner_self_eq_norm_sq] at hcs
    have hb1 := stateL2NormSq_interactionForce_le hN₁ hN₂ hR hker_cont hκ hsupp (B φ)
    have hb2 := stateL2NormSq_interactionForce_le hN₁ hN₂ hR hker_cont hκ hsupp φ
    have hnn2 : 0 ≤ stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) := by
      rw [← inner_popNormalOp_self hR hker_cont hκ hsupp φ, real_inner_comm]
      exact (popNormalOp_isPositive hR hker_cont hκ hsupp).inner_nonneg_left φ
    have hsq : (‖B φ‖ ^ 2) ^ 2 ≤ (C * ‖B φ‖ * ‖φ‖) ^ 2 := by
      calc (‖B φ‖ ^ 2) ^ 2 ≤ _ := hcs
        _ ≤ (C * ‖B φ‖ ^ 2) * (C * ‖φ‖ ^ 2) :=
            mul_le_mul hb1 hb2 hnn2 (mul_nonneg hC (sq_nonneg _))
        _ = (C * ‖B φ‖ * ‖φ‖) ^ 2 := by ring
    have hle : ‖B φ‖ ^ 2 ≤ C * ‖B φ‖ * ‖φ‖ := by
      nlinarith [sq_nonneg (‖B φ‖ ^ 2 - C * ‖B φ‖ * ‖φ‖),
        mul_nonneg (mul_nonneg hC hpos.le) (norm_nonneg φ)]
    nlinarith

end InteractionBounds

end Papers.arxiv_2511_02053
