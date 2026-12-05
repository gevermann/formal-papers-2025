module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Dufour, Tomas Prieto-Rumeau,
   "Absorbing Markov Decision Processes: Geometric Properties and Sufficiency of Finite Mixtures
   of Deterministic Policies", arXiv:2512.17511, https://arxiv.org/abs/2512.17511. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17511.ConvexFace
public import Papers.arxiv_2512_17511.Model

/-!
# Characteristic Equations and Convex-Analytic Properties of Occupancy Measures

This module establishes the foundational properties of occupancy measures `occupancyMeasure M π`
and the characteristic equation set `characteristicSet M` used in Sections 2.2, 3, and 4 of
`arXiv:2512.17511`:
- marginal projections of the Ionescu–Tulcea trajectory measure `strategicMeasure M π` at time `0`
  and at transitions `(H_n, (X_{n+1}, A_{n+1}))`;
- feasibility concentration `μ_π(K^c) = 0` and characteristic equation satisfaction
  `μ_π ∈ characteristicSet M` (`occupancyMeasure_mem_characteristicSet`);
- convexity (`characteristicSet_convex`) and linear closedness
  (`isLinearlyClosed_characteristicSet`) of `characteristicSet M`;
- uniform total-mass bound and linear boundedness `isLinearlyBounded_signedOccupancySet` under
  `IsUniformlyAbsorbing M` (Dufour–Prieto-Rumeau 2025, Proposition 3.2).

## Main declarations

- `Papers.arxiv_2512_17511.occupancyMeasure_mem_characteristicSet`: every occupancy measure
  solves the characteristic equations (`μ_π ∈ 𝒞`).
- `Papers.arxiv_2512_17511.characteristicSet_convex`: convexity of `characteristicSet M`.
- `Papers.arxiv_2512_17511.isLinearlyClosed_characteristicSet`: linear closedness of
  `characteristicSet M`.
- `Papers.arxiv_2512_17511.isLinearlyBounded_signedOccupancySet`: linear boundedness of
  `signedOccupancySet` for uniformly `Δ`-absorbing control models.

## Source correspondence

- Section 2.2: `occupancyMeasure_mem_characteristicSet`,
  `characteristicSet_convex`, `isLinearlyClosed_characteristicSet`.
- Section 4 (`\label{finite-face-equivalence}`, Proposition 3.2 of `arXiv:2510.04808`):
  `isLinearlyBounded_signedOccupancySet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2512_17511

section StrategicMarginals

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [CompactSpace A] {d : ℕ}

/-- The marginal of `strategicMeasure M π` at time `0` is `initStateAction M π`. -/
lemma strategicMeasure_map_zero (M : AbsorbingMDP X A d) (π : Policy M) :
    (strategicMeasure M π).map (fun ω : ℕ → X × A ↦ ω 0) = initStateAction M π := by
  let eval0 : ((i : Finset.Iic 0) → X × A) → X × A := fun w ↦ w ⟨0, Finset.mem_Iic.mpr le_rfl⟩
  have heval0 : Measurable eval0 := measurable_pi_apply _
  have h0 : (fun ω : ℕ → X × A ↦ ω 0) = eval0 ∘ (frestrictLe 0) := rfl
  rw [h0, ← Measure.map_map heval0 (measurable_frestrictLe 0),
    strategicMeasure_def, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
    Measure.map_map heval0 (MeasurableEquiv.measurable _)]
  have hid : eval0 ∘ (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ X × A)).symm = id := by
    ext p : 1; simp [eval0]
  rw [hid, Measure.map_id]

/-- The joint distribution of `(frestrictLe n ω, ω (n + 1))` under `strategicMeasure M π` is
`(strategicMeasure M π).map (frestrictLe n) ⊗ₘ stepKernel M π n`. -/
lemma strategicMeasure_map_frestrictLe_succ (M : AbsorbingMDP X A d) (π : Policy M) (n : ℕ) :
    (strategicMeasure M π).map (fun ω : ℕ → X × A ↦ (frestrictLe n ω, ω (n + 1))) =
      (strategicMeasure M π).map (frestrictLe n) ⊗ₘ stepKernel M π n :=
  Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm

/-- At time `0`, `(X_0, A_0) ∈ K` with probability `1` under `strategicMeasure M π`. -/
lemma strategicMeasure_notMem_admissible_zero (M : AbsorbingMDP X A d) (π : Policy M) :
    strategicMeasure M π {ω : ℕ → X × A | ω 0 ∉ M.admissible} = 0 := by
  have hpre : {ω : ℕ → X × A | ω 0 ∉ M.admissible} = (fun ω ↦ ω 0) ⁻¹' M.admissibleᶜ := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) M.measurableSet_admissible.compl,
    strategicMeasure_map_zero, initStateAction_def,
    Measure.compProd_apply M.measurableSet_admissible.compl]
  have hzero : ∀ x : X,
      ((π.kernel 0).comap stateToHistoryZero measurable_stateToHistoryZero x)
        (Prod.mk x ⁻¹' M.admissibleᶜ) = 0 := by
    intro x
    rw [Kernel.comap_apply]
    have hpre_x : Prod.mk x ⁻¹' M.admissibleᶜ = (M.admissibleAt x)ᶜ := rfl
    rw [hpre_x, prob_compl_eq_zero_iff (M.measurableSet_admissibleAt x)]
    exact π.admissible 0 (stateToHistoryZero x)
  simp_rw [hzero]
  simp

/-- At every time `t : ℕ`, `(X_t, A_t) ∈ K` with probability `1` under `strategicMeasure M π`. -/
lemma strategicMeasure_notMem_admissible (M : AbsorbingMDP X A d) (π : Policy M) (t : ℕ) :
    strategicMeasure M π {ω : ℕ → X × A | ω t ∉ M.admissible} = 0 := by
  induction t with
  | zero => exact strategicMeasure_notMem_admissible_zero M π
  | succ n _ =>
    have hpre : {ω : ℕ → X × A | ω (n + 1) ∉ M.admissible} =
        (fun ω : ℕ → X × A ↦ (frestrictLe n ω, ω (n + 1))) ⁻¹'
          (Set.univ ×ˢ M.admissibleᶜ) := by
      ext ω; simp
    rw [hpre, ← Measure.map_apply (by fun_prop)
          (MeasurableSet.univ.prod M.measurableSet_admissible.compl),
      strategicMeasure_map_frestrictLe_succ,
      Measure.compProd_apply (MeasurableSet.univ.prod M.measurableSet_admissible.compl)]
    have hstep : ∀ w : (i : Finset.Iic n) → X × A,
        stepKernel M π n w (Prod.mk w ⁻¹' (Set.univ ×ˢ M.admissibleᶜ)) = 0 := by
      intro w
      have hpre_w : Prod.mk w ⁻¹' (Set.univ ×ˢ M.admissibleᶜ) = M.admissibleᶜ := by
        ext p; simp
      rw [hpre_w, stepKernel_def, Kernel.compProd_apply M.measurableSet_admissible.compl]
      have hinner : ∀ x' : X,
          ((π.kernel (n + 1)).comap
            (fun p : ((i : Finset.Iic n) → X × A) × X ↦ prefixToHistory n p.1 p.2)
            (measurable_prefixToHistory n) (w, x'))
            (Prod.mk x' ⁻¹' M.admissibleᶜ) = 0 := by
        intro x'
        rw [Kernel.comap_apply]
        have hpre_x : Prod.mk x' ⁻¹' M.admissibleᶜ = (M.admissibleAt x')ᶜ := rfl
        rw [hpre_x, prob_compl_eq_zero_iff (M.measurableSet_admissibleAt x')]
        simpa [History.currentState_def, prefixToHistory_def] using
          π.admissible (n + 1) (prefixToHistory n w x')
      simp_rw [hinner]
      simp
    simp_rw [hstep]
    simp

/-- For every policy `π`, `occupancyMeasure M π M.admissibleᶜ = 0`. -/
lemma occupancyMeasure_admissible_compl (M : AbsorbingMDP X A d) (π : Policy M) :
    occupancyMeasure M π M.admissibleᶜ = 0 := by
  rw [occupancyMeasure_apply M π M.measurableSet_admissible.compl]
  refine tsum_eq_zero_iff.mpr fun t ↦ ?_
  refine measure_mono_null inter_subset_right ?_
  exact strategicMeasure_notMem_admissible M π t

end StrategicMarginals

section CharacteristicEquations

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [CompactSpace A] {d : ℕ}

private lemma lintegral_stepKernel_fst (M : AbsorbingMDP X A d) (π : Policy M) (n : ℕ)
    (w : (i : Finset.Iic n) → X × A) {B : Set X} (hB : MeasurableSet B) :
    stepKernel M π n w (B ×ˢ (Set.univ : Set A)) =
      M.transition (w ⟨n, Finset.mem_Iic.mpr le_rfl⟩) B := by
  classical
  rw [stepKernel_def, Kernel.compProd_apply (hB.prod MeasurableSet.univ)]
  have hpre : ∀ x' : X,
      Prod.mk x' ⁻¹' (B ×ˢ (Set.univ : Set A)) = if x' ∈ B then Set.univ else ∅ := by
    intro x'; ext a; by_cases hx : x' ∈ B <;> simp [hx]
  have hinner : ∀ x' : X,
      ((π.kernel (n + 1)).comap
        (fun p : ((i : Finset.Iic n) → X × A) × X ↦ prefixToHistory n p.1 p.2)
        (measurable_prefixToHistory n) (w, x'))
        (Prod.mk x' ⁻¹' (B ×ˢ (Set.univ : Set A))) = B.indicator 1 x' := by
    intro x'
    rw [hpre x']
    by_cases hx : x' ∈ B
    · simp [hx, measure_univ]
    · simp [hx]
  simp_rw [hinner]
  rw [lintegral_indicator_one hB, Kernel.comap_apply]

private lemma measure_lt_absorbingTime_zero_fst (M : AbsorbingMDP X A d) (π : Policy M)
    {B : Set X} (hB : MeasurableSet B) :
    strategicMeasure M π
        ({ω : ℕ → X × A | (0 : ℕ∞) < absorbingTime M ω} ∩
          (fun ω ↦ ω 0) ⁻¹' (B ×ˢ (Set.univ : Set A))) =
      M.initial (B ∩ M.absorbingSetᶜ) := by
  classical
  have hev : {ω : ℕ → X × A | (0 : ℕ∞) < absorbingTime M ω} ∩
        (fun ω ↦ ω 0) ⁻¹' (B ×ˢ (Set.univ : Set A)) =
      (fun ω : ℕ → X × A ↦ ω 0) ⁻¹' ((B ∩ M.absorbingSetᶜ) ×ˢ (Set.univ : Set A)) := by
    ext ω
    have h0 : ((0 : ℕ∞) < absorbingTime M ω) ↔ (ω 0).1 ∉ M.absorbingSet := by
      rw [← Nat.cast_zero, natCast_lt_absorbingTime_iff]
      simp
    simp only [mem_inter_iff, mem_ofPred_eq, h0, mem_preimage, mem_prod, mem_univ, and_true]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  rw [hev, ← Measure.map_apply (μ := strategicMeasure M π) (measurable_pi_apply 0)
        ((hB.inter M.measurableSet_absorbingSet.compl).prod MeasurableSet.univ),
    strategicMeasure_map_zero, initStateAction_def,
    Measure.compProd_apply ((hB.inter M.measurableSet_absorbingSet.compl).prod MeasurableSet.univ)]
  have hpre : ∀ x : X,
      Prod.mk x ⁻¹' ((B ∩ M.absorbingSetᶜ) ×ˢ (Set.univ : Set A)) =
        if x ∈ B ∩ M.absorbingSetᶜ then Set.univ else ∅ := by
    intro x; ext a; by_cases hx : x ∈ B ∩ M.absorbingSetᶜ <;> simp [hx]
  have hinner : ∀ x : X,
      ((π.kernel 0).comap stateToHistoryZero measurable_stateToHistoryZero x)
        (Prod.mk x ⁻¹' ((B ∩ M.absorbingSetᶜ) ×ˢ (Set.univ : Set A))) =
        (B ∩ M.absorbingSetᶜ).indicator 1 x := by
    intro x
    rw [hpre x]
    by_cases hx : x ∈ B ∩ M.absorbingSetᶜ
    · simp [hx, measure_univ]
    · simp [hx]
  simp_rw [hinner]
  rw [lintegral_indicator_one (hB.inter M.measurableSet_absorbingSet.compl)]

private lemma measure_lt_absorbingTime_succ_fst (M : AbsorbingMDP X A d) (π : Policy M) (n : ℕ)
    {B : Set X} (hB : MeasurableSet B) :
    strategicMeasure M π
        ({ω : ℕ → X × A | ((n + 1 : ℕ) : ℕ∞) < absorbingTime M ω} ∩
          (fun ω ↦ ω (n + 1)) ⁻¹' ((B ∩ M.absorbingSetᶜ) ×ˢ (Set.univ : Set A))) =
      ∫⁻ p : X × A, M.transition p (B ∩ M.absorbingSetᶜ)
        ∂(((strategicMeasure M π).restrict {ω | (n : ℕ∞) < absorbingTime M ω}).map
          (fun ω ↦ ω n)) := by
  classical
  let B' := B ∩ M.absorbingSetᶜ
  have hB' : MeasurableSet B' := hB.inter M.measurableSet_absorbingSet.compl
  let E_n : Set ((i : Finset.Iic n) → X × A) :=
    {w | ∀ k : Finset.Iic n, (w k).1 ∉ M.absorbingSet}
  have hE_n : MeasurableSet E_n := by
    have heq : E_n =
        ⋂ k : Finset.Iic n, {w : (i : Finset.Iic n) → X × A | (w k).1 ∉ M.absorbingSet} := by
      ext w; simp [E_n]
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ ?_
    exact M.measurableSet_absorbingSet.compl.preimage (measurable_fst.comp (measurable_pi_apply k))
  have hev : {ω : ℕ → X × A | ((n + 1 : ℕ) : ℕ∞) < absorbingTime M ω} ∩
        (fun ω ↦ ω (n + 1)) ⁻¹' (B' ×ˢ (Set.univ : Set A)) =
      (fun ω : ℕ → X × A ↦ (frestrictLe n ω, ω (n + 1))) ⁻¹'
        (E_n ×ˢ (B' ×ˢ (Set.univ : Set A))) := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, natCast_lt_absorbingTime_iff, mem_preimage,
      mem_prod, mem_univ, and_true, E_n, frestrictLe_apply]
    constructor
    · rintro ⟨hall, hB'_mem⟩
      exact ⟨fun k ↦ hall k.1 (Nat.le_succ_of_le (Finset.mem_Iic.mp k.2)), hB'_mem⟩
    · rintro ⟨hall, hB'_mem⟩
      refine ⟨fun k hk ↦ ?_, hB'_mem⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with hlt | rfl
      · exact hall ⟨k, Finset.mem_Iic.mpr (Nat.le_of_lt_succ hlt)⟩
      · exact hB'_mem.2
  rw [hev, ← Measure.map_apply (by fun_prop) (hE_n.prod (hB'.prod MeasurableSet.univ)),
    strategicMeasure_map_frestrictLe_succ,
    Measure.compProd_apply (hE_n.prod (hB'.prod MeasurableSet.univ))]
  have hpre : ∀ w : (i : Finset.Iic n) → X × A,
      Prod.mk w ⁻¹' (E_n ×ˢ (B' ×ˢ (Set.univ : Set A))) =
        if w ∈ E_n then (B' ×ˢ (Set.univ : Set A)) else ∅ := by
    intro w; ext p; by_cases hw : w ∈ E_n <;> simp [hw]
  have houter : ∀ w : (i : Finset.Iic n) → X × A,
      stepKernel M π n w (Prod.mk w ⁻¹' (E_n ×ˢ (B' ×ˢ (Set.univ : Set A)))) =
        E_n.indicator (fun w' ↦ M.transition (w' ⟨n, Finset.mem_Iic.mpr le_rfl⟩) B') w := by
    intro w
    rw [hpre w]
    by_cases hw : w ∈ E_n
    · simp [hw, lintegral_stepKernel_fst M π n w hB']
    · simp [hw]
  simp_rw [houter]
  let lastCoord : ((i : Finset.Iic n) → X × A) → X × A :=
    fun w ↦ w ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have hlast : Measurable lastCoord := measurable_pi_apply _
  rw [lintegral_indicator hE_n,
    ← lintegral_map (M.transition.measurable_coe hB') hlast]
  change ∫⁻ p, M.transition p B'
    ∂(((strategicMeasure M π).map (frestrictLe n)).restrict E_n).map lastCoord = _
  congr 1
  ext S hS
  rw [Measure.map_apply hlast hS,
    Measure.map_apply (measurable_pi_apply n) hS,
    Measure.restrict_apply (hS.preimage hlast),
    Measure.restrict_apply (hS.preimage (measurable_pi_apply n)),
    Measure.map_apply (measurable_frestrictLe n)
      ((hS.preimage hlast).inter hE_n)]
  congr 1
  ext ω
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, natCast_lt_absorbingTime_iff, E_n,
    frestrictLe_apply, lastCoord, Finset.mem_Iic, Subtype.forall]

/-- For every `Δ`-absorbing control model `M` and every admissible policy `π ∈ Π`, the signed
occupancy measure `μ_π` belongs to `characteristicSet M` (`𝒞`). -/
theorem occupancyMeasure_mem_characteristicSet {M : AbsorbingMDP X A d} (hM : IsAbsorbing M)
    (π : Policy M) :
    (have : IsFiniteMeasure (occupancyMeasure M π) := isFiniteMeasure_occupancyMeasure hM π
     (occupancyMeasure M π).toSignedMeasure) ∈ characteristicSet M := by
  let _ : IsFiniteMeasure (occupancyMeasure M π) := isFiniteMeasure_occupancyMeasure hM π
  refine ⟨VectorMeasure.le_iff.mpr fun s hs ↦ ?_, ?_, ?_⟩
  · simp [Measure.toSignedMeasure_apply, hs, Measure.real_def, ENNReal.toReal_nonneg]
  · simp [Measure.toSignedMeasure_apply, Measure.real_def, M.measurableSet_admissible.compl,
      occupancyMeasure_admissible_compl M π]
  · ext B hB
    let B' := B ∩ M.absorbingSetᶜ
    have hB' : MeasurableSet B' := hB.inter M.measurableSet_absorbingSet.compl
    have hfstB : MeasurableSet (Prod.fst ⁻¹' B : Set (X × A)) := hB.preimage measurable_fst
    rw [VectorMeasure.map_apply _ measurable_fst hB,
      VectorMeasure.restrict_apply _ M.measurableSet_absorbingSet.compl hB,
      add_apply, Measure.toSignedMeasure_apply, Measure.toSignedMeasure_apply,
      signedKernelComp_toSignedMeasure, Measure.toSignedMeasure_apply]
    simp only [B', hfstB, hB', ↓reduceIte, Measure.real_def]
    have hfst_eq : occupancyMeasure M π (Prod.fst ⁻¹' B) =
        occupancyMeasure M π (B' ×ˢ (Set.univ : Set A)) := by
      rw [occupancyMeasure_apply M π (hB.preimage measurable_fst),
        occupancyMeasure_apply M π (hB'.prod MeasurableSet.univ)]
      refine tsum_congr fun t ↦ ?_
      congr 1
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, natCast_lt_absorbingTime_iff, mem_preimage,
        mem_prod, mem_univ, and_true, B']
      exact ⟨fun ⟨ht, hB_mem⟩ ↦ ⟨ht, hB_mem, ht t le_rfl⟩, fun ⟨ht, hB_mem, _⟩ ↦ ⟨ht, hB_mem⟩⟩
    have hsum_eq : occupancyMeasure M π (B' ×ˢ (Set.univ : Set A)) =
        M.initial B' + (M.transition ∘ₘ occupancyMeasure M π) B' := by
      let f : ℕ → ℝ≥0∞ := fun t ↦
        strategicMeasure M π
          ({ω | (t : ℕ∞) < absorbingTime M ω} ∩
            (fun ω ↦ ω t) ⁻¹' (B' ×ˢ (Set.univ : Set A)))
      have hsplit0 : ∑' t : ℕ, f t = f 0 + ∑' t : ℕ, f (t + 1) := by
        simpa [Finset.sum_range_one] using
          (Summable.sum_add_tsum_nat_add' (k := 1) (f := f) CompleteLattice.summable).symm
      rw [occupancyMeasure_apply M π (hB'.prod MeasurableSet.univ)]
      change ∑' t : ℕ, f t = M.initial B' + (M.transition ∘ₘ occupancyMeasure M π) B'
      rw [hsplit0]
      change strategicMeasure M π
          ({ω | (0 : ℕ∞) < absorbingTime M ω} ∩
            (fun ω ↦ ω 0) ⁻¹' (B' ×ˢ (Set.univ : Set A))) +
        ∑' t : ℕ, strategicMeasure M π
          ({ω | ((t + 1 : ℕ) : ℕ∞) < absorbingTime M ω} ∩
            (fun ω ↦ ω (t + 1)) ⁻¹' (B' ×ˢ (Set.univ : Set A))) =
        M.initial B' + (M.transition ∘ₘ occupancyMeasure M π) B'
      have h0 : strategicMeasure M π
          ({ω : ℕ → X × A | (0 : ℕ∞) < absorbingTime M ω} ∩
            (fun ω ↦ ω 0) ⁻¹' (B' ×ˢ (Set.univ : Set A))) = M.initial B' := by
        have hB'_inter : B' ∩ M.absorbingSetᶜ = B' := inter_eq_left.mpr inter_subset_right
        simpa [B', hB'_inter] using measure_lt_absorbingTime_zero_fst M π hB'
      rw [h0]
      congr 1
      rw [Measure.bind_apply hB' M.transition.aemeasurable, occupancyMeasure_def,
        lintegral_sum_measure]
      refine tsum_congr fun n ↦ ?_
      exact measure_lt_absorbingTime_succ_fst M π n hB
    rw [hfst_eq, hsum_eq, ENNReal.toReal_add (measure_ne_top _ B') (measure_ne_top _ B')]

end CharacteristicEquations

section ConvexLinearStructure

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [CompactSpace A] {d : ℕ}

/-- The set `characteristicSet M` (`𝒞`) of signed solutions to the characteristic equations is
convex. -/
theorem characteristicSet_convex (M : AbsorbingMDP X A d) :
    Convex ℝ (characteristicSet M) := by
  rintro ν₁ ⟨h1_nn, h1_adm, h1_char⟩ ν₂ ⟨h2_nn, h2_adm, h2_char⟩ a b ha hb hab
  refine ⟨VectorMeasure.le_iff.mpr fun s hs ↦ ?_, ?_, ?_⟩
  · simp only [add_apply, smul_apply, smul_eq_mul, zero_apply]
    exact add_nonneg (mul_nonneg ha (VectorMeasure.le_iff.mp h1_nn s hs))
      (mul_nonneg hb (VectorMeasure.le_iff.mp h2_nn s hs))
  · simp [h1_adm, h2_adm]
  · ext B hB
    have h1B := congrArg (fun ξ : SignedMeasure X ↦ ξ B) h1_char
    have h2B := congrArg (fun ξ : SignedMeasure X ↦ ξ B) h2_char
    simp only [VectorMeasure.map_apply _ measurable_fst hB,
      VectorMeasure.restrict_apply _ M.measurableSet_absorbingSet.compl hB,
      add_apply, smul_apply, smul_eq_mul] at h1B h2B ⊢
    have hQ : signedKernelComp M.transition (a • ν₁ + b • ν₂) (B ∩ M.absorbingSetᶜ) =
        a * signedKernelComp M.transition ν₁ (B ∩ M.absorbingSetᶜ) +
          b * signedKernelComp M.transition ν₂ (B ∩ M.absorbingSetᶜ) := by
      have hlin := congrArg (fun ξ : SignedMeasure X ↦ ξ (B ∩ M.absorbingSetᶜ))
        (map_add (signedKernelCompLinear M.transition) (a • ν₁) (b • ν₂))
      rw [map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hlin
      exact hlin
    rw [hQ]
    calc
      a * ν₁ (Prod.fst ⁻¹' B) + b * ν₂ (Prod.fst ⁻¹' B)
        = a * (M.initial.toSignedMeasure (B ∩ M.absorbingSetᶜ) +
            signedKernelComp M.transition ν₁ (B ∩ M.absorbingSetᶜ)) +
          b * (M.initial.toSignedMeasure (B ∩ M.absorbingSetᶜ) +
            signedKernelComp M.transition ν₂ (B ∩ M.absorbingSetᶜ)) := by rw [h1B, h2B]
      _ = (a + b) * M.initial.toSignedMeasure (B ∩ M.absorbingSetᶜ) +
          (a * signedKernelComp M.transition ν₁ (B ∩ M.absorbingSetᶜ) +
            b * signedKernelComp M.transition ν₂ (B ∩ M.absorbingSetᶜ)) := by ring
      _ = M.initial.toSignedMeasure (B ∩ M.absorbingSetᶜ) +
          (a * signedKernelComp M.transition ν₁ (B ∩ M.absorbingSetᶜ) +
            b * signedKernelComp M.transition ν₂ (B ∩ M.absorbingSetᶜ)) := by rw [hab, one_mul]

/-- The set `characteristicSet M` (`𝒞`) is linearly closed in `SignedMeasure (X × A)`. -/
theorem isLinearlyClosed_characteristicSet (M : AbsorbingMDP X A d) :
    IsLinearlyClosed (characteristicSet M) := by
  intro ν₀ ν₁
  have heq : {t : ℝ | ν₀ + t • ν₁ ∈ characteristicSet M} =
      (⋂ (s : Set (X × A)) (_hs : MeasurableSet s), {t : ℝ | 0 ≤ ν₀ s + t * ν₁ s}) ∩
        {t : ℝ | ν₀ M.admissibleᶜ + t * ν₁ M.admissibleᶜ = 0} ∩
        (⋂ (B : Set X) (_hB : MeasurableSet B),
          {t : ℝ | ν₀ (Prod.fst ⁻¹' B) + t * ν₁ (Prod.fst ⁻¹' B) =
            M.initial.toSignedMeasure (B ∩ M.absorbingSetᶜ) +
              (signedKernelComp M.transition ν₀ (B ∩ M.absorbingSetᶜ) +
                t * signedKernelComp M.transition ν₁ (B ∩ M.absorbingSetᶜ))}) := by
    ext t
    simp only [mem_ofPred_eq, characteristicSet_def, VectorMeasure.le_iff, zero_apply,
      add_apply, smul_apply, smul_eq_mul, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hnn, hadm, hchar⟩
      refine ⟨⟨fun s hs ↦ hnn s hs, hadm⟩, fun B hB ↦ ?_⟩
      have hB' := congrArg (fun ξ : SignedMeasure X ↦ ξ B) hchar
      simp only [VectorMeasure.map_apply _ measurable_fst hB,
        VectorMeasure.restrict_apply _ M.measurableSet_absorbingSet.compl hB,
        add_apply, smul_apply, smul_eq_mul] at hB'
      have hQ : signedKernelComp M.transition (ν₀ + t • ν₁) (B ∩ M.absorbingSetᶜ) =
          signedKernelComp M.transition ν₀ (B ∩ M.absorbingSetᶜ) +
            t * signedKernelComp M.transition ν₁ (B ∩ M.absorbingSetᶜ) := by
        have hlin := congrArg (fun ξ : SignedMeasure X ↦ ξ (B ∩ M.absorbingSetᶜ))
          (map_add (signedKernelCompLinear M.transition) ν₀ (t • ν₁))
        rw [map_smul, add_apply, smul_apply, smul_eq_mul] at hlin
        exact hlin
      rwa [hQ] at hB'
    · rintro ⟨⟨hnn, hadm⟩, hchar⟩
      refine ⟨fun s hs ↦ hnn s hs, hadm, ?_⟩
      ext B hB
      simp only [VectorMeasure.map_apply _ measurable_fst hB,
        VectorMeasure.restrict_apply _ M.measurableSet_absorbingSet.compl hB,
        add_apply, smul_apply, smul_eq_mul]
      have hQ : signedKernelComp M.transition (ν₀ + t • ν₁) (B ∩ M.absorbingSetᶜ) =
          signedKernelComp M.transition ν₀ (B ∩ M.absorbingSetᶜ) +
            t * signedKernelComp M.transition ν₁ (B ∩ M.absorbingSetᶜ) := by
        have hlin := congrArg (fun ξ : SignedMeasure X ↦ ξ (B ∩ M.absorbingSetᶜ))
          (map_add (signedKernelCompLinear M.transition) ν₀ (t • ν₁))
        rw [map_smul, add_apply, smul_apply, smul_eq_mul] at hlin
        exact hlin
      rw [hQ]
      exact hchar B hB
  rw [heq]
  refine ((isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ ?_).inter ?_).inter
    (isClosed_iInter fun B ↦ isClosed_iInter fun _ ↦ ?_)
  · exact isClosed_le continuous_const (continuous_const.add (continuous_id.mul continuous_const))
  · exact isClosed_eq (continuous_const.add (continuous_id.mul continuous_const)) continuous_const
  · exact isClosed_eq (continuous_const.add (continuous_id.mul continuous_const))
      (continuous_const.add (continuous_const.add (continuous_id.mul continuous_const)))

/-- When `M` is uniformly `Δ`-absorbing, the total mass `μ_π(X × A)` is uniformly bounded across
all policies `π ∈ Π`. -/
lemma exists_uniform_occupancyMeasure_bound {M : AbsorbingMDP X A d}
    (hM : IsUniformlyAbsorbing M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ π : Policy M,
      (have : IsFiniteMeasure (occupancyMeasure M π) := isFiniteMeasure_occupancyMeasure hM.1 π
       (occupancyMeasure M π).toSignedMeasure Set.univ) ≤ C := by
  have htend := ENNReal.tendsto_nhds_zero.mp hM.2 1 zero_lt_one
  rw [Filter.eventually_atTop] at htend
  obtain ⟨n₀, hn₀⟩ := htend
  have hsup_le : (⨆ π : Policy M,
      ∑' t : ℕ, strategicMeasure M π {ω | ((n₀ + t : ℕ) : ℕ∞) < absorbingTime M ω}) ≤ 1 :=
    hn₀ n₀ le_rfl
  refine ⟨(n₀ : ℝ) + 1, by positivity, fun π ↦ ?_⟩
  let _ : IsFiniteMeasure (occupancyMeasure M π) := isFiniteMeasure_occupancyMeasure hM.1 π
  simp only [Measure.toSignedMeasure_apply, MeasurableSet.univ, ↓reduceIte, Measure.real_def]
  rw [occupancyMeasure_univ]
  let f : ℕ → ℝ≥0∞ := fun t ↦ strategicMeasure M π {ω | (t : ℕ∞) < absorbingTime M ω}
  have hsplit : (∑' t : ℕ, f t) =
      (∑ t ∈ Finset.range n₀, f t) + (∑' t : ℕ, f (n₀ + t)) := by
    simp_rw [Nat.add_comm n₀]
    exact (Summable.sum_add_tsum_nat_add' (k := n₀) (f := f) CompleteLattice.summable).symm
  have hhead_le : (∑ t ∈ Finset.range n₀, f t) ≤ (n₀ : ℝ≥0∞) := by
    calc
      (∑ t ∈ Finset.range n₀, f t) ≤ ∑ _t ∈ Finset.range n₀, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun t _ ↦ prob_le_one
      _ = (n₀ : ℝ≥0∞) := by simp
  have htail_le : (∑' t : ℕ, f (n₀ + t)) ≤ 1 := by
    have hle_sup : (∑' t : ℕ, f (n₀ + t)) ≤
        ⨆ π' : Policy M,
          ∑' t : ℕ, strategicMeasure M π' {ω | ((n₀ + t : ℕ) : ℕ∞) < absorbingTime M ω} :=
      le_iSup (fun π' : Policy M ↦
        ∑' t : ℕ, strategicMeasure M π' {ω | ((n₀ + t : ℕ) : ℕ∞) < absorbingTime M ω}) π
    exact hle_sup.trans hsup_le
  have htot : (∑' t : ℕ, f t) ≤ (n₀ : ℝ≥0∞) + 1 := by
    rw [hsplit]
    exact add_le_add hhead_le htail_le
  have hfin : ((n₀ : ℝ≥0∞) + 1) ≠ ⊤ := by simp
  have htoReal := ENNReal.toReal_mono hfin htot
  rwa [ENNReal.toReal_add (ENNReal.natCast_ne_top n₀) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one] at htoReal

/-- When `M` is uniformly `Δ`-absorbing, `signedOccupancySet` is linearly bounded
(Dufour–Prieto-Rumeau 2025, Proposition 3.2). -/
theorem isLinearlyBounded_signedOccupancySet {M : AbsorbingMDP X A d}
    (hM : IsUniformlyAbsorbing M) :
    IsLinearlyBounded (signedOccupancySet hM.1) := by
  obtain ⟨C, hC0, hC⟩ := exists_uniform_occupancyMeasure_bound hM
  intro ν₀ ν₁ hν₁
  have hex : ∃ s : Set (X × A), MeasurableSet s ∧ ν₁ s ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hν₁
    ext s hs
    exact hall s hs
  obtain ⟨s, hs, hs_ne⟩ := hex
  set R : ℝ := (|ν₀ s| + C) / |ν₁ s|
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun t ht ↦ ?_
  obtain ⟨π, hπ⟩ := ht
  let _ : IsFiniteMeasure (occupancyMeasure M π) := isFiniteMeasure_occupancyMeasure hM.1 π
  have heval := congrArg (fun ξ : SignedMeasure (X × A) ↦ ξ s) hπ
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.toSignedMeasure_apply, hs,
    ↓reduceIte, Measure.real_def] at heval
  have h0_le : 0 ≤ ν₀ s + t * ν₁ s := by
    rw [← heval]
    exact ENNReal.toReal_nonneg
  have hle_C : ν₀ s + t * ν₁ s ≤ C := by
    rw [← heval]
    have hmono : occupancyMeasure M π s ≤ occupancyMeasure M π Set.univ :=
      measure_mono (subset_univ s)
    have htoReal := ENNReal.toReal_mono (measure_ne_top _ Set.univ) hmono
    have huniv := hC π
    simp only [Measure.toSignedMeasure_apply, MeasurableSet.univ, ↓reduceIte,
      Measure.real_def] at huniv
    exact htoReal.trans huniv
  have habs_val : |ν₀ s + t * ν₁ s| ≤ C := abs_le.mpr ⟨by linarith, hle_C⟩
  have habs_t_mul : |t| * |ν₁ s| ≤ |ν₀ s| + C := by
    have htri : |t * ν₁ s| ≤ |ν₀ s + t * ν₁ s| + |ν₀ s| := by
      simpa [add_sub_cancel_left] using abs_sub (ν₀ s + t * ν₁ s) (ν₀ s)
    rw [abs_mul] at htri
    linarith
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact (le_div_iff₀ (abs_pos.mpr hs_ne)).mpr habs_t_mul

end ConvexLinearStructure

end Papers.arxiv_2512_17511
