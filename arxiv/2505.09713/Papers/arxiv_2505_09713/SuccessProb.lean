module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. M. Markovich, D. V. Osipov, "Information
   Spreading in Random Graphs Evoving by Norros-Reittu Model", arXiv:2505.09713,
   https://arxiv.org/abs/2505.09713. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09713.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Conditional Transmission Probability, Trajectory Equivalence, and Non-Propagation

Formalization of the single-step conditional message transmission probability, independence of
message propagation from old-edge deletion and self-loops (including the random initial self-loop
graph), and exact complete non-propagation probability for the Norros–Reittu preferential
attachment graph model.

## Main declarations

* `norrosReittuStepPMF_infected_eq`, `norrosReittuStepPMF_infected_eq_singleton`: single-step
  infection-set transition of the full Norros–Reittu multigraph chain agrees with
  `infectedSpreadStepPMF`.
* `conditional_success_prob_eq`, `conditional_success_prob_eq_exp_sum`,
  `expected_infected_increment_eq`: conditional transmission probability
  $p_{k+1}(S_k, \Lambda) = 1 - \prod_{w \in S_k} \exp(-\Lambda_w \Lambda_{k+1} / L_{k+1})$ and
  expected increment $\mathbb{E}[\#S_{k+1} - \#S_k \mid S_k, \Lambda]$.
* `norrosReittuPathPMF_infected_eq`, `initialNorrosReittuRandomState_pathPMF_infected_eq`: full
  $K$-step infected-set trajectory law agrees with `infectedSpreadPathPMF` for both deterministic
  and random initial self-loop states.
* `nonPropagation_prob_exact`, `nonPropagation_prob_exact_measure`,
  `nonPropagation_prob_randomInit`, `nonPropagation_prob_poissonBinomial`: exact probability
  $\mathbb{P}(\#S_K = 1 \mid \Lambda) = \exp(-\Lambda_0 \sum_{k=1}^K \Lambda_k / L_k)$ of
  complete non-propagation after $K$ evolution steps.

## Source correspondence

* `main__3_.tex`, Section 2 (`\label{Sec2}`, Step 1), and
  Section 3 (`\label{Sec3}`, Remark 1, `\label{lemma2,eq:e2}`, Remark 2, and
  `\label{corol1,eq:corol1}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Nat NNReal Topology unitInterval

namespace Papers.arxiv_2505_09713

noncomputable section

/-- Discrete measurable space on `NorrosReittuState`. -/
instance instMeasurableSpaceNorrosReittuState : MeasurableSpace NorrosReittuState := ⊤

/-- Every singleton of `NorrosReittuState` is measurable under the discrete measurable space. -/
instance instMeasurableSingletonClassNorrosReittuState :
    MeasurableSingletonClass NorrosReittuState :=
  ⟨fun _ ↦ trivial⟩

/-! ### Finite product `PMF` coordinate-vanishing probability -/

/-- Under a finite product `PMF` on `Fin m → ℕ`, the probability that every coordinate in `S`
vanishes equals the product of the individual probabilities at `0`. -/
private lemma pi_apply_forall_eq_zero :
    ∀ {m : ℕ} (f : Fin m → PMF ℕ) (S : Finset (Fin m)),
      (PMF.pi f).toOuterMeasure {v | ∀ i ∈ S, v i = 0} = ∏ i ∈ S, f i 0
  | 0, f, S => by
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    have huniv : ({v : Fin 0 → ℕ | ∀ i ∈ (∅ : Finset (Fin 0)), v i = 0} : Set (Fin 0 → ℕ)) =
        Set.univ := by
      ext v; simp
    rw [huniv, PMF.toOuterMeasure_apply, Finset.prod_empty, tsum_fintype]
    simp [PMF.pi_apply]
  | m + 1, f, S => by
    classical
    let g : PMF (Fin m → ℕ) := PMF.pi fun i : Fin m ↦ f i.succ
    let S' : Finset (Fin m) := S.preimage Fin.succ (Fin.succ_injective (n := m)).injOn
    let E : Set (Fin (m + 1) → ℕ) := {v | ∀ i ∈ S, v i = 0}
    let E' : Set (Fin m → ℕ) := {xs | ∀ j ∈ S', xs j = 0}
    have hmem : ∀ (x : ℕ) (xs : Fin m → ℕ),
        Fin.cons x xs ∈ E ↔ (0 ∈ S → x = 0) ∧ xs ∈ E' := by
      intro x xs
      simp only [E, E', S', Set.mem_ofPred_eq, Finset.mem_preimage, Fin.forall_fin_succ,
        Fin.cons_zero, Fin.cons_succ]
    have hstep : (PMF.pi f).toOuterMeasure E =
        (∑' x : ℕ, f 0 x * (if 0 ∈ S → x = 0 then 1 else 0)) * g.toOuterMeasure E' := by
      rw [PMF.toOuterMeasure_apply, ← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ ℕ)).tsum_eq,
        _root_.tsum_prod']
      have hterm : ∀ (x : ℕ) (xs : Fin m → ℕ),
          E.indicator (fun w ↦ PMF.pi f w) ((Fin.consEquiv fun _ ↦ ℕ) (x, xs)) =
            (f 0 x * (if 0 ∈ S → x = 0 then 1 else 0)) * E'.indicator (fun w ↦ g w) xs := by
        intro x xs
        change E.indicator (fun w ↦ PMF.pi f w) (Fin.cons x xs) = _
        have hpi : PMF.pi f (Fin.cons x xs) = f 0 x * g xs := by
          simp [g, PMF.pi_apply, Fin.prod_univ_succ]
        by_cases hE : Fin.cons x xs ∈ E
        · rcases (hmem x xs).mp hE with ⟨hx, hxs⟩
          rw [Set.indicator_of_mem hE, Set.indicator_of_mem hxs, hpi]
          by_cases h0S : 0 ∈ S <;> simp [h0S, hx]
        · rw [Set.indicator_of_notMem hE]
          by_cases hx : 0 ∈ S → x = 0 <;> by_cases hxs : xs ∈ E'
          · exact absurd ((hmem x xs).mpr ⟨hx, hxs⟩) hE
          · simp [Set.indicator_of_notMem hxs]
          · simp [hx]
          · simp [Set.indicator_of_notMem hxs]
      simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.toOuterMeasure_apply]
    rw [hstep, pi_apply_forall_eq_zero (fun i : Fin m ↦ f i.succ) S']
    have hprod_erase : ∏ i ∈ S.erase 0, f i 0 = ∏ j ∈ S', f j.succ 0 := by
      refine (Finset.prod_bij (fun (j : Fin m) (_ : j ∈ S') ↦ j.succ) ?_ ?_ ?_ ?_).symm
      · intro j hj
        exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_preimage.mp hj⟩
      · intro j₁ _ j₂ _ h
        exact Fin.succ_injective _ h
      · intro i hi
        rcases Finset.mem_erase.mp hi with ⟨hne, hiS⟩
        revert hne hiS
        refine Fin.cases ?_ ?_ i
        · intro hne _
          exact False.elim (hne rfl)
        · intro j _ hiS
          exact ⟨j, Finset.mem_preimage.mpr hiS, rfl⟩
      · intro _ _
        rfl
    by_cases h0 : 0 ∈ S
    · have hsum0 : (∑' x : ℕ, f 0 x * (if 0 ∈ S → x = 0 then 1 else 0)) = f 0 0 := by
        rw [tsum_eq_single 0]
        · simp [h0]
        · intro x hx
          simp [h0, hx]
      rw [hsum0, ← Finset.mul_prod_erase S (fun i ↦ f i 0) h0, hprod_erase]
    · have hsum0 : (∑' x : ℕ, f 0 x * (if 0 ∈ S → x = 0 then 1 else 0)) = 1 := by
        simp [h0, PMF.tsum_coe]
      have herase : S.erase 0 = S := Finset.erase_eq_of_notMem h0
      rw [hsum0, one_mul, ← hprod_erase, herase]

/-! ### Single-step marginal infection law and conditional transmission probability -/

/-- Auxiliary characterization of the law of `updateInfected S k` under `newEdgesPMF Λ k`. -/
private lemma newEdgesPMF_map_updateInfected_eq {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (k : ℕ)
    {S : Finset ℕ} (hS : S ⊆ Finset.range (k + 1)) :
    (newEdgesPMF Λ k).map (updateInfected S k) = infectedSpreadStepPMF Λ k S := by
  classical
  have hk_notMem : k + 1 ∉ S := fun hk ↦ by
    have := Finset.mem_range.mp (hS hk)
    omega
  have hne : insert (k + 1) S ≠ S := fun h ↦ hk_notMem (h ▸ Finset.mem_insert_self (k + 1) S)
  let P : (Fin (k + 2) → ℕ) → Prop :=
    fun v ↦ ∃ w ∈ S, ∃ hw : w < k + 2, 0 < v ⟨w, hw⟩
  let Sfin : Finset (Fin (k + 2)) := Finset.univ.filter fun i : Fin (k + 2) ↦ i.1 ∈ S
  have hnotP : ({v : Fin (k + 2) → ℕ | ¬ P v} : Set (Fin (k + 2) → ℕ)) =
      {v | ∀ i ∈ Sfin, v i = 0} := by
    ext v
    simp only [P, Sfin, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      not_exists]
    exact ⟨fun h i hi ↦ Nat.eq_zero_of_not_pos (fun hpos ↦ h i.1 ⟨hi, i.2, hpos⟩),
      fun h w ⟨hw, hwlt, hpos⟩ ↦ by simp [h ⟨w, hwlt⟩ hw] at hpos⟩
  have hprob_fail :
      (newEdgesPMF Λ k).toOuterMeasure {v | ¬ P v} =
        unitInterval.toNNReal (σ (transmissionProb Λ S k)) := by
    rw [hnotP, newEdgesPMF_def, pi_apply_forall_eq_zero]
    have hprod_bij :
        (∏ i ∈ Sfin, poissonPMF (Real.toNNReal (edgeIntensity Λ i.1 (k + 1))) 0) =
          ∏ w ∈ S, ENNReal.ofReal (Real.exp (-edgeIntensity Λ w (k + 1))) := by
      refine Finset.prod_bij (fun (i : Fin (k + 2)) (_ : i ∈ Sfin) ↦ i.1) ?_ ?_ ?_ ?_
      · intro i hi
        exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro w hw
        have hwlt : w < k + 2 := Nat.lt_succ_of_lt (Finset.mem_range.mp (hS hw))
        exact ⟨⟨w, hwlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
      · intro i _
        rw [poissonPMF_apply_zero, Real.coe_toNNReal _ (edgeIntensity_nonneg hΛ i.1 (k + 1))]
    rw [hprod_bij, ← ENNReal.ofReal_prod_of_nonneg (fun w _ ↦ Real.exp_nonneg _),
      ← ENNReal.ofReal_coe_nnreal]
    congr 1
    simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
      coe_transmissionProb_of_nonneg hΛ, edgeIntensity_def]
    ring
  have hprob_succ :
      (newEdgesPMF Λ k).toOuterMeasure {v | P v} =
        unitInterval.toNNReal (transmissionProb Λ S k) := by
    have hcompl : ({v : Fin (k + 2) → ℕ | P v} : Set (Fin (k + 2) → ℕ)) =
        {v | ¬ P v}ᶜ := by
      ext v
      simp
    have hmeas : MeasurableSet ({v : Fin (k + 2) → ℕ | ¬ P v}) := by
      have heq_biInter : ({v : Fin (k + 2) → ℕ | ¬ P v} : Set (Fin (k + 2) → ℕ)) =
          ⋂ i ∈ (Sfin : Set (Fin (k + 2))), {v | v i = 0} := by
        rw [hnotP]
        ext v
        simp
      rw [heq_biInter]
      refine MeasurableSet.biInter (Finset.countable_toSet Sfin) fun i _ ↦ ?_
      exact measurableSet_eq_fun (measurable_pi_apply i) measurable_const
    have hsum1 :
        (newEdgesPMF Λ k).toOuterMeasure {v | P v} +
          (newEdgesPMF Λ k).toOuterMeasure {v | ¬ P v} = 1 := by
      rw [hcompl, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hmeas.compl,
        ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hmeas,
        prob_compl_eq_one_sub hmeas, tsub_add_cancel_of_le prob_le_one]
    have hunit1 :
        (unitInterval.toNNReal (transmissionProb Λ S k) : ℝ≥0∞) +
          (unitInterval.toNNReal (σ (transmissionProb Λ S k)) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_add, ← ENNReal.coe_one]
      congr 1
      ext
      simp
    have hfin : (newEdgesPMF Λ k).toOuterMeasure {v | ¬ P v} ≠ ⊤ := by
      rw [hprob_fail]
      exact ENNReal.coe_ne_top
    rw [hprob_fail] at hsum1 hfin
    exact (ENNReal.add_left_inj hfin).mp (by simpa only [add_comm] using hsum1.trans hunit1.symm)
  ext T
  rw [infectedSpreadStepPMF_def, PMF.map_apply, PMF.map_apply]
  simp only [tsum_fintype, Fintype.sum_bool, bernoulliBoolPMF_apply_true,
    bernoulliBoolPMF_apply_false, ↓reduceIte, Bool.false_eq_true, updateInfected_def]
  by_cases hT1 : T = insert (k + 1) S
  · subst T
    have h1 : (∑' v : Fin (k + 2) → ℕ,
        if insert (k + 1) S = if P v then insert (k + 1) S else S then
          newEdgesPMF Λ k v
        else 0) = (newEdgesPMF Λ k).toOuterMeasure {v | P v} := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_congr fun v ↦ ?_
      by_cases hPv : P v <;> simp [hPv, hne, Set.indicator]
    rw [h1, hprob_succ]
    simp [hne]
  · by_cases hT2 : T = S
    · subst T
      have h2 : (∑' v : Fin (k + 2) → ℕ,
          if S = if P v then insert (k + 1) S else S then
            newEdgesPMF Λ k v
          else 0) = (newEdgesPMF Λ k).toOuterMeasure {v | ¬ P v} := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_congr fun v ↦ ?_
        by_cases hPv : P v <;> simp [hPv, hne.symm, Set.indicator]
      rw [h2, hprob_fail]
      simp [hne.symm]
    · have h0 : (∑' v : Fin (k + 2) → ℕ,
          if T = if P v then insert (k + 1) S else S then
            newEdgesPMF Λ k v
          else 0) = 0 := by
        refine tsum_eq_zero_iff.mpr fun v ↦ ?_
        by_cases hPv : P v <;> simp [hPv, hT1, hT2]
      rw [h0]
      simp [hT1, hT2]

/-- For any current state whose infected set satisfies $S_k \subseteq \{0, \dots, k\}$, the
single-step transition of `state.infected` under `norrosReittuStepPMF` equals
`infectedSpreadStepPMF Λ k state.infected`, independent of old-edge thinning and self-loops. -/
theorem norrosReittuStepPMF_infected_eq {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (k : ℕ)
    (state : NorrosReittuState) (hS : state.infected ⊆ Finset.range (k + 1)) :
    (norrosReittuStepPMF Λ k state).map NorrosReittuState.infected =
      infectedSpreadStepPMF Λ k state.infected := by
  rw [norrosReittuStepPMF_def, PMF.map_bind]
  have hmap : ∀ thinned : ℕ → ℕ → ℕ,
      (((newEdgesPMF Λ k).map fun newEdges ↦
        ({ edges := addNewEdges k thinned newEdges
           infected := updateInfected state.infected k newEdges } : NorrosReittuState)).map
        NorrosReittuState.infected) =
      (newEdgesPMF Λ k).map (updateInfected state.infected k) := fun _ ↦ by
    rw [PMF.map_comp]
    rfl
  simp_rw [hmap]
  rw [PMF.bind_const, newEdgesPMF_map_updateInfected_eq hΛ k hS]

/-- Specialization of `norrosReittuStepPMF_infected_eq` to a single infected vertex
$S_k = \{w\}$ with $w \le k$. -/
theorem norrosReittuStepPMF_infected_eq_singleton {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (k : ℕ)
    (state : NorrosReittuState) {w : ℕ} (hw : w ≤ k) (hstate : state.infected = {w}) :
    (norrosReittuStepPMF Λ k state).map NorrosReittuState.infected =
      infectedSpreadStepPMF Λ k {w} := by
  have hS : state.infected ⊆ Finset.range (k + 1) := by
    rw [hstate]
    exact Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hw))
  rw [norrosReittuStepPMF_infected_eq hΛ k state hS, hstate]

/-- Conditional on $\Lambda$ and $S_k \subseteq \{0, \dots, k\}$, the single-step probability that
vertex $k + 1$ receives the message equals
$p_{k+1}(S_k, \Lambda) = 1 - \prod_{w \in S_k} \exp(-\Lambda_w \Lambda_{k+1} / L_{k+1})$. -/
theorem conditional_success_prob_eq {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (k : ℕ)
    (state : NorrosReittuState) (hS : state.infected ⊆ Finset.range (k + 1)) :
    ((norrosReittuStepPMF Λ k state).map NorrosReittuState.infected).toMeasure.real
        {insert (k + 1) state.infected} =
      1 - ∏ w ∈ state.infected, Real.exp (-(Λ w * Λ (k + 1) / totalCapacity Λ (k + 1))) := by
  have hk_notMem : k + 1 ∉ state.infected := fun hk ↦ by
    have := Finset.mem_range.mp (hS hk)
    omega
  have hne : insert (k + 1) state.infected ≠ state.infected :=
    fun h ↦ hk_notMem (h ▸ Finset.mem_insert_self (k + 1) state.infected)
  rw [norrosReittuStepPMF_infected_eq hΛ k state hS, Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    infectedSpreadStepPMF_def, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
    bernoulliBoolPMF_apply_true, bernoulliBoolPMF_apply_false]
  simp only [hne, ↓reduceIte, Bool.false_eq_true, add_zero, ENNReal.coe_toReal,
    unitInterval.coe_toNNReal]
  exact coe_transmissionProb_of_nonneg hΛ state.infected k

/-- Exponential-sum form of `conditional_success_prob_eq`:
$p_{k+1}(S_k, \Lambda) = 1 - \exp(-(\Lambda_{k+1} / L_{k+1}) \sum_{w \in S_k} \Lambda_w)$. -/
theorem conditional_success_prob_eq_exp_sum {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (k : ℕ)
    (state : NorrosReittuState) (hS : state.infected ⊆ Finset.range (k + 1)) :
    ((norrosReittuStepPMF Λ k state).map NorrosReittuState.infected).toMeasure.real
        {insert (k + 1) state.infected} =
      1 - Real.exp (-(Λ (k + 1) / totalCapacity Λ (k + 1) * ∑ w ∈ state.infected, Λ w)) := by
  rw [conditional_success_prob_eq hΛ k state hS, ← coe_transmissionProb_of_nonneg hΛ,
    coe_transmissionProb_eq_one_sub_exp_sum hΛ]

/-- Conditional on $\Lambda$ and $S_k \subseteq \{0, \dots, k\}$, the expected single-step
increment $\mathbb{E}[\#S_{k+1} - \#S_k \mid S_k, \Lambda]$ equals
$1 - \prod_{w \in S_k} \exp(-\Lambda_w \Lambda_{k+1} / L_{k+1})$. -/
theorem expected_infected_increment_eq {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (k : ℕ)
    (state : NorrosReittuState) (hS : state.infected ⊆ Finset.range (k + 1)) :
    (∑' s' : NorrosReittuState,
        (norrosReittuStepPMF Λ k state s').toReal *
          ((s'.infected.card : ℝ) - state.infected.card)) =
      1 - ∏ w ∈ state.infected, Real.exp (-(Λ w * Λ (k + 1) / totalCapacity Λ (k + 1))) := by
  have hk_notMem : k + 1 ∉ state.infected := fun hk ↦ by
    have := Finset.mem_range.mp (hS hk)
    omega
  have hne : insert (k + 1) state.infected ≠ state.infected :=
    fun h ↦ hk_notMem (h ▸ Finset.mem_insert_self (k + 1) state.infected)
  have hsupp : ∀ s' : NorrosReittuState, norrosReittuStepPMF Λ k state s' ≠ 0 →
      s'.infected = insert (k + 1) state.infected ∨ s'.infected = state.infected := by
    intro s' hs'
    by_contra hnot
    push Not at hnot
    have hmap0 :
        ((norrosReittuStepPMF Λ k state).map NorrosReittuState.infected) s'.infected = 0 := by
      rw [norrosReittuStepPMF_infected_eq hΛ k state hS, infectedSpreadStepPMF_def, PMF.map_apply,
        tsum_fintype, Fintype.sum_bool]
      simp [hnot.1, hnot.2]
    rw [PMF.map_apply, tsum_eq_zero_iff] at hmap0
    have hterm := hmap0 s'
    simp only [↓reduceIte] at hterm
    exact hs' hterm
  have hterm_eq : ∀ s' : NorrosReittuState,
      (norrosReittuStepPMF Λ k state s').toReal * ((s'.infected.card : ℝ) - state.infected.card) =
        if insert (k + 1) state.infected = s'.infected then
          (norrosReittuStepPMF Λ k state s').toReal
        else 0 := by
    intro s'
    by_cases hs' : norrosReittuStepPMF Λ k state s' = 0
    · simp [hs']
    · rcases hsupp s' hs' with h1 | h2
      · rw [h1, Finset.card_insert_of_notMem hk_notMem, Nat.cast_add, Nat.cast_one]
        simp
      · rw [h2]
        simp [hne]
  simp_rw [hterm_eq]
  have hsum_toReal :
      (∑' s' : NorrosReittuState,
          if insert (k + 1) state.infected = s'.infected then
            (norrosReittuStepPMF Λ k state s').toReal
          else 0) =
        (((norrosReittuStepPMF Λ k state).map NorrosReittuState.infected)
          (insert (k + 1) state.infected)).toReal := by
    rw [PMF.map_apply, ENNReal.tsum_toReal_eq]
    · refine tsum_congr fun s' ↦ ?_
      split_ifs <;> simp
    · intro s'
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top
  rw [hsum_toReal, ← conditional_success_prob_eq hΛ k state hS, Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]

/-! ### Full $K$-step trajectory equivalence -/

/-- Every trajectory in the support of `norrosReittuPathPMF Λ init K` maintains the bound
`(path i).infected ⊆ {0, ..., i}` whenever `init.infected ⊆ Finset.range 1`. -/
lemma norrosReittuPathPMF_support_infected_subset {Λ : ℕ → ℝ} {init : NorrosReittuState}
    (hinit : init.infected ⊆ Finset.range 1) :
    ∀ (K : ℕ) {path : Fin (K + 1) → NorrosReittuState},
      path ∈ (norrosReittuPathPMF Λ init K).support →
      ∀ i : Fin (K + 1), (path i).infected ⊆ Finset.range (i.1 + 1)
  | 0, path, hpath, i => by
    rw [norrosReittuPathPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hpath
    subst hpath
    have hi0 : i.1 = 0 := Nat.lt_one_iff.mp i.2
    rw [hi0]
    exact hinit
  | K + 1, path, hpath, i => by
    rw [norrosReittuPathPMF_succ, PMF.mem_support_bind_iff] at hpath
    rcases hpath with ⟨prev, hprev, hnext⟩
    rw [PMF.mem_support_map_iff] at hnext
    rcases hnext with ⟨next, hnext_supp, rfl⟩
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last, Fin.val_last]
      rw [norrosReittuStepPMF_def, PMF.mem_support_bind_iff] at hnext_supp
      rcases hnext_supp with ⟨_, _, hnew⟩
      rw [PMF.mem_support_map_iff] at hnew
      rcases hnew with ⟨newEdges, _, rfl⟩
      have hprev_last : (prev (Fin.last K)).infected ⊆ Finset.range (K + 1) := by
        simpa using norrosReittuPathPMF_support_infected_subset hinit K hprev (Fin.last K)
      simp only [updateInfected_def]
      split_ifs
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_range.mpr (Nat.lt_succ_self (K + 1))
        · exact Finset.mem_range.mpr
            (Nat.lt_succ_of_lt (Finset.mem_range.mp (hprev_last hx')))
      · exact hprev_last.trans (Finset.range_mono (Nat.le_succ (K + 1)))
    · intro j
      rw [Fin.snoc_castSucc, Fin.val_castSucc]
      exact norrosReittuPathPMF_support_infected_subset hinit K hprev j

/-- For any initial state with $S_0 \subseteq \{0\}$ and any $K \ge 0$, pushing forward the full
$K$-step Norros–Reittu path law `norrosReittuPathPMF Λ init K` to the infected-set trajectory
equals `infectedSpreadPathPMF Λ init.infected K`. -/
theorem norrosReittuPathPMF_infected_eq {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i)
    {init : NorrosReittuState} (hinit : init.infected ⊆ Finset.range 1) :
    ∀ K : ℕ,
      (norrosReittuPathPMF Λ init K).map (fun path i ↦ (path i).infected) =
        infectedSpreadPathPMF Λ init.infected K
  | 0 => by
    rw [norrosReittuPathPMF_zero, PMF.pure_map, infectedSpreadPathPMF_zero]
  | K + 1 => by
    rw [norrosReittuPathPMF_succ, PMF.map_bind, infectedSpreadPathPMF_succ,
      ← norrosReittuPathPMF_infected_eq hΛ hinit K, PMF.bind_map]
    ext spath
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun path ↦ ?_
    by_cases hpath : path ∈ (norrosReittuPathPMF Λ init K).support
    · have hcomp :
          (((norrosReittuStepPMF Λ K (path (Fin.last K))).map fun next ↦
              Fin.snoc path next).map fun (path' : Fin (K + 2) → NorrosReittuState) i ↦
              (path' i).infected) =
            ((norrosReittuStepPMF Λ K (path (Fin.last K))).map NorrosReittuState.infected).map
              (fun S : Finset ℕ ↦ Fin.snoc (fun i ↦ (path i).infected) S) := by
        rw [PMF.map_comp, PMF.map_comp]
        congr 1
        ext next i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j
          simp
      have hlast : (path (Fin.last K)).infected ⊆ Finset.range (K + 1) := by
        simpa using norrosReittuPathPMF_support_infected_subset hinit K hpath (Fin.last K)
      rw [hcomp, norrosReittuStepPMF_infected_eq hΛ K (path (Fin.last K)) hlast]
      simp only [Function.comp_apply]
    · rw [PMF.mem_support_iff, not_not] at hpath
      simp [hpath]

/-- Starting from the random initial state `initialNorrosReittuRandomState Λ` with
$\mathrm{Poisson}(\Lambda_0)$ self-loops on vertex $0$ and $S_0 = \{0\}$, the $K$-step
infected-set trajectory law agrees with `infectedSpreadPathPMF Λ {0} K`. -/
theorem initialNorrosReittuRandomState_pathPMF_infected_eq {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i)
    (K : ℕ) :
    ((initialNorrosReittuRandomState Λ).bind fun init ↦
        norrosReittuPathPMF Λ init K).map (fun path i ↦ (path i).infected) =
      infectedSpreadPathPMF Λ {0} K := by
  rw [PMF.map_bind]
  ext spath
  rw [PMF.bind_apply]
  have hterm : ∀ init : NorrosReittuState,
      initialNorrosReittuRandomState Λ init *
        ((norrosReittuPathPMF Λ init K).map (fun path i ↦ (path i).infected)) spath =
      initialNorrosReittuRandomState Λ init * infectedSpreadPathPMF Λ {0} K spath := by
    intro init
    by_cases hsupp : init ∈ (initialNorrosReittuRandomState Λ).support
    · have hinf : init.infected = {0} :=
        mem_support_initialNorrosReittuRandomState_infected hsupp
      have hsub : init.infected ⊆ Finset.range 1 := by simp [hinf]
      rw [norrosReittuPathPMF_infected_eq hΛ hsub K, hinf]
    · rw [PMF.mem_support_iff, not_not] at hsupp
      simp [hsupp]
  simp_rw [hterm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ### Complete non-propagation probability -/

/-- Monotonicity of infected sets along trajectories in the support of
`infectedSpreadPathPMF Λ {0} K`. -/
private lemma infectedSpreadPathPMF_support_zero_mem (Λ : ℕ → ℝ) :
    ∀ (K : ℕ) {spath : Fin (K + 1) → Finset ℕ},
      spath ∈ (infectedSpreadPathPMF Λ {0} K).support → 0 ∈ spath (Fin.last K)
  | 0, spath, hspath => by
    rw [infectedSpreadPathPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hspath
    subst hspath
    simp
  | K + 1, spath, hspath => by
    rw [infectedSpreadPathPMF_succ, PMF.mem_support_bind_iff] at hspath
    rcases hspath with ⟨prev, hprev, hnext⟩
    rw [PMF.mem_support_map_iff] at hnext
    rcases hnext with ⟨next, hnext_supp, rfl⟩
    rw [Fin.snoc_last]
    have h0 : 0 ∈ prev (Fin.last K) := infectedSpreadPathPMF_support_zero_mem Λ K hprev
    rw [infectedSpreadStepPMF_def, PMF.mem_support_map_iff] at hnext_supp
    rcases hnext_supp with ⟨b, _, rfl⟩
    by_cases hb : b
    · simp [hb, h0]
    · simp [hb, h0]

/-- Exact probability that `#S_K = 1` under `infectedSpreadPathPMF Λ {0} K`. -/
private lemma infectedSpreadPathPMF_card_last_eq_one (Λ : ℕ → ℝ) :
    ∀ K : ℕ,
      ((infectedSpreadPathPMF Λ {0} K).map (fun spath ↦ (spath (Fin.last K)).card)) 1 =
        ∏ j : Fin K, unitInterval.toNNReal (σ (transmissionProb Λ {0} j.1))
  | 0 => by
    rw [infectedSpreadPathPMF_zero, PMF.pure_map]
    simp
  | K + 1 => by
    rw [infectedSpreadPathPMF_succ, PMF.map_bind, PMF.bind_apply]
    have hterm : ∀ prev : Fin (K + 1) → Finset ℕ,
        infectedSpreadPathPMF Λ {0} K prev *
            (((infectedSpreadStepPMF Λ K (prev (Fin.last K))).map fun next ↦
                Fin.snoc prev next).map fun (spath : Fin (K + 2) → Finset ℕ) ↦
                (spath (Fin.last (K + 1))).card) 1 =
          (if 1 = (prev (Fin.last K)).card then infectedSpreadPathPMF Λ {0} K prev else 0) *
            unitInterval.toNNReal (σ (transmissionProb Λ {0} K)) := by
      intro prev
      by_cases hprev : prev ∈ (infectedSpreadPathPMF Λ {0} K).support
      · have h0 : 0 ∈ prev (Fin.last K) := infectedSpreadPathPMF_support_zero_mem Λ K hprev
        have hpos : 1 ≤ (prev (Fin.last K)).card := Finset.card_pos.mpr ⟨0, h0⟩
        have hins_ne : 1 ≠ (insert (K + 1) (prev (Fin.last K))).card := by
          by_cases hk : K + 1 ∈ prev (Fin.last K)
          · have h2 : 2 ≤ (prev (Fin.last K)).card :=
              Finset.one_lt_card.mpr ⟨0, h0, K + 1, hk, by omega⟩
            rw [Finset.insert_eq_of_mem hk]
            omega
          · rw [Finset.card_insert_of_notMem hk]
            omega
        have hstep : (((infectedSpreadStepPMF Λ K (prev (Fin.last K))).map fun next ↦
            Fin.snoc prev next).map fun (spath : Fin (K + 2) → Finset ℕ) ↦
            (spath (Fin.last (K + 1))).card) 1 =
            if 1 = (prev (Fin.last K)).card then
              (unitInterval.toNNReal (σ (transmissionProb Λ {0} K)) : ℝ≥0∞)
            else 0 := by
          rw [PMF.map_comp, infectedSpreadStepPMF_def, PMF.map_comp, PMF.map_apply,
            tsum_fintype, Fintype.sum_bool, bernoulliBoolPMF_apply_true,
            bernoulliBoolPMF_apply_false]
          simp only [Function.comp_apply, Fin.snoc_last, hins_ne, ↓reduceIte, zero_add]
          by_cases hcard1 : 1 = (prev (Fin.last K)).card
          · have heq0 : prev (Fin.last K) = {0} :=
              (Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, fun x hx ↦ by
                by_contra hx0
                have h2 : 2 ≤ (prev (Fin.last K)).card :=
                  Finset.one_lt_card.mpr ⟨0, h0, x, hx, Ne.symm hx0⟩
                omega⟩)
            rw [← hcard1, heq0]
            simp
          · simp [hcard1]
        rw [hstep]
        by_cases hcard1 : 1 = (prev (Fin.last K)).card <;> simp [hcard1]
      · rw [PMF.mem_support_iff, not_not] at hprev
        simp [hprev]
    simp_rw [hterm]
    have hmap1 :
        ((infectedSpreadPathPMF Λ {0} K).map (fun spath ↦ (spath (Fin.last K)).card)) 1 =
          ∑' i : Fin (K + 1) → Finset ℕ,
            if 1 = (i (Fin.last K)).card then infectedSpreadPathPMF Λ {0} K i else 0 := by
      convert PMF.map_apply (fun spath : Fin (K + 1) → Finset ℕ ↦ (spath (Fin.last K)).card)
        (infectedSpreadPathPMF Λ {0} K) 1
    rw [ENNReal.tsum_mul_right, ← hmap1, infectedSpreadPathPMF_card_last_eq_one Λ K,
      Fin.prod_univ_castSucc]
    rfl

/-- Product of `1 - p_k({0}, Λ)` over `k = 1, ..., K` equals
$\exp(-\Lambda_0 \sum_{k=1}^K \Lambda_k / L_k)$. -/
private lemma prod_one_sub_transmissionProb_singleton_zero {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i)
    (K : ℕ) :
    (∏ j : Fin K, (1 - (transmissionProb Λ {0} j.1 : ℝ))) =
      Real.exp (-(Λ 0 * ∑ k ∈ Finset.Icc 1 K, Λ k / totalCapacity Λ k)) := by
  simp_rw [coe_transmissionProb_singleton_zero hΛ, sub_sub_cancel, ← Real.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, neg_inj, Finset.mul_sum]
  have hsum_bij :
      (∑ j : Fin K, Λ 0 * Λ (j.1 + 1) / totalCapacity Λ (j.1 + 1)) =
        ∑ k ∈ Finset.Icc 1 K, Λ 0 * (Λ k / totalCapacity Λ k) := by
    refine Finset.sum_bij (fun (j : Fin K) _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 j.1, Nat.succ_le_of_lt j.2⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (Nat.succ.inj h)
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkK⟩
      refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      exact Nat.sub_add_cancel hk1
    · intro j _
      ring
  exact hsum_bij

/-- Starting from the canonical single-infected-node state $S_0 = \{0\}$, the probability of
complete non-propagation at evolution step $K$ is
$\mathbb{P}(\#S_K = 1 \mid \Lambda) = \exp(-\Lambda_0 \sum_{k=1}^K \Lambda_k / L_k)$. -/
theorem nonPropagation_prob_exact {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (K : ℕ) :
    ((norrosReittuPathPMF Λ initialNorrosReittuState K).map
        (fun path ↦ (path (Fin.last K)).infected.card)).toMeasure.real {1} =
      Real.exp (-(Λ 0 * ∑ k ∈ Finset.Icc 1 K, Λ k / totalCapacity Λ k)) := by
  have hinit : initialNorrosReittuState.infected ⊆ Finset.range 1 := by
    simp
  have hmap :
      ((norrosReittuPathPMF Λ initialNorrosReittuState K).map
          (fun path ↦ (path (Fin.last K)).infected.card)) =
        (infectedSpreadPathPMF Λ {0} K).map (fun spath ↦ (spath (Fin.last K)).card) := by
    have hcomp :
        (fun path : Fin (K + 1) → NorrosReittuState ↦ (path (Fin.last K)).infected.card) =
          (fun spath : Fin (K + 1) → Finset ℕ ↦ (spath (Fin.last K)).card) ∘
            (fun path i ↦ (path i).infected) := rfl
    rw [hcomp, ← PMF.map_comp, norrosReittuPathPMF_infected_eq hΛ hinit K,
      initialNorrosReittuState_infected]
  rw [hmap, Measure.real_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    infectedSpreadPathPMF_card_last_eq_one, ENNReal.coe_toReal, NNReal.coe_prod]
  simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  exact prod_one_sub_transmissionProb_singleton_zero hΛ K

/-- Path-measure event form of `nonPropagation_prob_exact`: the probability of
`{path | (path (Fin.last K)).infected.card = 1}` equals
$\exp(-\Lambda_0 \sum_{k=1}^K \Lambda_k / L_k)$. -/
theorem nonPropagation_prob_exact_measure {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (K : ℕ) :
    (norrosReittuPathPMF Λ initialNorrosReittuState K).toMeasure.real
        {path | (path (Fin.last K)).infected.card = 1} =
      Real.exp (-(Λ 0 * ∑ k ∈ Finset.Icc 1 K, Λ k / totalCapacity Λ k)) := by
  have hmeas : Measurable (fun path : Fin (K + 1) → NorrosReittuState ↦
      (path (Fin.last K)).infected.card) :=
    (Measurable.of_discrete : Measurable fun s : NorrosReittuState ↦ s.infected.card).comp
      (measurable_pi_apply (Fin.last K))
  have hevent : ({path : Fin (K + 1) → NorrosReittuState |
      (path (Fin.last K)).infected.card = 1} : Set (Fin (K + 1) → NorrosReittuState)) =
      (fun path ↦ (path (Fin.last K)).infected.card) ⁻¹' {1} := rfl
  rw [hevent, ← nonPropagation_prob_exact hΛ K, Measure.real_def, Measure.real_def,
    ← PMF.toMeasure_map _ _ hmeas, Measure.map_apply hmeas (MeasurableSet.singleton 1)]

/-- Starting from the random initial self-loop state `initialNorrosReittuRandomState Λ`, the
complete non-propagation probability at evolution step $K$ equals
$\exp(-\Lambda_0 \sum_{k=1}^K \Lambda_k / L_k)$. -/
theorem nonPropagation_prob_randomInit {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (K : ℕ) :
    (((initialNorrosReittuRandomState Λ).bind fun init ↦
        norrosReittuPathPMF Λ init K).map
        (fun path ↦ (path (Fin.last K)).infected.card)).toMeasure.real {1} =
      Real.exp (-(Λ 0 * ∑ k ∈ Finset.Icc 1 K, Λ k / totalCapacity Λ k)) := by
  have hmap :
      (((initialNorrosReittuRandomState Λ).bind fun init ↦
          norrosReittuPathPMF Λ init K).map
          (fun path ↦ (path (Fin.last K)).infected.card)) =
        (infectedSpreadPathPMF Λ {0} K).map (fun spath ↦ (spath (Fin.last K)).card) := by
    have hcomp :
        (fun path : Fin (K + 1) → NorrosReittuState ↦ (path (Fin.last K)).infected.card) =
          (fun spath : Fin (K + 1) → Finset ℕ ↦ (spath (Fin.last K)).card) ∘
            (fun path i ↦ (path i).infected) := rfl
    rw [hcomp, ← PMF.map_comp, initialNorrosReittuRandomState_pathPMF_infected_eq hΛ K]
  rw [hmap, Measure.real_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    infectedSpreadPathPMF_card_last_eq_one, ENNReal.coe_toReal, NNReal.coe_prod]
  simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  exact prod_one_sub_transmissionProb_singleton_zero hΛ K

/-- Under the Poisson-binomial count PMF
`poissonBinomialCountPMF 1 (fun k ↦ transmissionProb Λ {0} (k - 1)) K`, the probability of
complete non-propagation at step $K$ equals
$\exp(-\Lambda_0 \sum_{k=1}^K \Lambda_k / L_k)$. -/
theorem nonPropagation_prob_poissonBinomial {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (K : ℕ) :
    poissonBinomialCountPMF 1 (fun k ↦ transmissionProb Λ {0} (k - 1)) K =
      Real.exp (-(Λ 0 * ∑ k ∈ Finset.Icc 1 K, Λ k / totalCapacity Λ k)) := by
  rw [poissonBinomialCountPMF_of_mem le_rfl (by omega),
    TauCeti.Probability.poissonBinomialMeasure_real_singleton,
    Finset.powersetCard_zero, Finset.sum_singleton,
    TauCeti.Probability.poissonBinomialWeight_def]
  simp only [Finset.prod_empty, one_mul, Finset.compl_empty, NNReal.coe_prod]
  have hidx :
      (∏ x : Fin K,
        (unitInterval.toNNReal (σ (transmissionProb Λ {0} (x.1 + 1 - 1))) : ℝ)) =
      ∏ j : Fin K, (1 - (transmissionProb Λ {0} j.1 : ℝ)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [unitInterval.coe_symm_eq]
  rw [hidx]
  exact prod_one_sub_transmissionProb_singleton_zero hΛ K

end

end Papers.arxiv_2505_09713
