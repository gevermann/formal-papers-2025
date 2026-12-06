module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Dufour, Tomas Prieto-Rumeau,
   "Absorbing Markov Decision Processes: Geometric Properties and Sufficiency of Finite Mixtures
   of Deterministic Policies", arXiv:2512.17511v2, https://arxiv.org/abs/2512.17511. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17511.OccupancyChar

/-!
# Markovian Trajectory Decomposition and Substochastic Semigroup Estimates

This module develops the Markovian path-space transition identities and substochastic semigroup
machinery used in the proof of Lemma 2.9 of Dufour–Prieto-Rumeau (2025) / `arXiv:2510.04808`:
- nonemptiness of `X` and `A` for any `AbsorbingMDP` (`AbsorbingMDP.nonempty_state`,
  `AbsorbingMDP.nonempty_action`);
- Jordan positive-part identification for nonnegative finite signed measures
  (`toSignedMeasure_posPart_eq_of_nonneg`, `toSignedMeasure_posPart_eq_measure`);
- recursive decomposition `stationary_restrict_map_eq_compProd` of the pre-absorption state-action
  laws under a randomized stationary policy `φ ∈ 𝕊`;
- switched policies `switchedPolicy`, the `Δᶜ`-restricted transition kernel
  `absorbedStateKernel` and its iterates `absorbedStateKernelPow`.

## Main declarations

- `Papers.arxiv_2512_17511.AbsorbingMDP.nonempty_state`,
  `Papers.arxiv_2512_17511.AbsorbingMDP.nonempty_action`: nonemptiness of state and action spaces.
- `Papers.arxiv_2512_17511.toSignedMeasure_posPart_eq_of_nonneg`,
  `Papers.arxiv_2512_17511.toSignedMeasure_posPart_eq_measure`: Jordan positive-part lemmas.
- `Papers.arxiv_2512_17511.stationary_restrict_map_eq_compProd`: pre-absorption time-slice
  factorization for stationary policies.
- `Papers.arxiv_2512_17511.switchedPolicy`, `Papers.arxiv_2512_17511.absorbedStateKernel`,
  `Papers.arxiv_2512_17511.absorbedStateKernelPow`.

## Source correspondence

- Section 2.2: stationary policy time-slice recurrence.
- Section 3: semigroup
  ingredients for Lemma 2.9 in `arXiv:2510.04808` / Dufour–Prieto-Rumeau (2025).

## Formalization Notes

None.
-/

public section

open Filter MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2512_17511

section NonemptyAndJordan

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [CompactSpace A] {d : ℕ}

/-- Every `AbsorbingMDP` has a nonempty state space `X` because `M.initial` is a probability
measure. -/
lemma AbsorbingMDP.nonempty_state (M : AbsorbingMDP X A d) : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have huniv : (Set.univ : Set X) = ∅ := Set.univ_eq_empty_iff.mpr h
  have h1 : M.initial Set.univ = 1 := measure_univ
  rw [huniv, measure_empty] at h1
  exact zero_ne_one h1

/-- Every `AbsorbingMDP` has a nonempty action space `A` via its measurable selector `θ`. -/
lemma AbsorbingMDP.nonempty_action (M : AbsorbingMDP X A d) : Nonempty A := by
  obtain ⟨x₀⟩ := M.nonempty_state
  obtain ⟨θ, _, _⟩ := M.exists_measurable_selector
  exact ⟨θ x₀⟩

/-- For a nonnegative finite signed measure `ν ≥ 0`, the negative part of its Jordan
decomposition vanishes. -/
lemma jordan_negPart_eq_zero_of_nonneg {α : Type*} [MeasurableSpace α]
    {ν : SignedMeasure α} (hν : 0 ≤ ν) :
    ν.toJordanDecomposition.negPart = 0 := by
  obtain ⟨S, hS, hposS, hnegS⟩ := ν.toJordanDecomposition.mutuallySingular
  ext B hB
  have h1 : ν.toJordanDecomposition.negPart (B ∩ Sᶜ) = 0 :=
    le_antisymm ((measure_mono inter_subset_right).trans hnegS.le) zero_le
  have h2 : ν.toJordanDecomposition.negPart (B ∩ S) = 0 := by
    have hpos0 : ν.toJordanDecomposition.posPart (B ∩ S) = 0 :=
      le_antisymm ((measure_mono inter_subset_right).trans hposS.le) zero_le
    have hge0 : 0 ≤ ν (B ∩ S) := VectorMeasure.le_iff.mp hν (B ∩ S) (hB.inter hS)
    have hjd := congrArg (fun ξ : SignedMeasure α ↦ ξ (B ∩ S))
      ν.toSignedMeasure_toJordanDecomposition
    simp only [JordanDecomposition.toSignedMeasure, sub_apply, Measure.toSignedMeasure_apply,
      hB.inter hS, ↓reduceIte, Measure.real_def, hpos0, ENNReal.toReal_zero, zero_sub] at hjd
    have hle0 : (ν.toJordanDecomposition.negPart (B ∩ S)).toReal ≤ 0 := by linarith
    have heq0 : (ν.toJordanDecomposition.negPart (B ∩ S)).toReal = 0 :=
      le_antisymm hle0 ENNReal.toReal_nonneg
    rw [ENNReal.toReal_eq_zero_iff] at heq0
    exact heq0.resolve_right (measure_ne_top _ _)
  have hdisj : Disjoint (B ∩ S) (B ∩ Sᶜ) :=
    disjoint_left.mpr fun _ h1' h2' ↦ h2'.2 h1'.2
  have hsplit : B = (B ∩ S) ∪ (B ∩ Sᶜ) := (inter_union_compl B S).symm
  rw [hsplit]
  change ν.toJordanDecomposition.negPart ((B ∩ S) ∪ (B ∩ Sᶜ)) = 0
  rw [measure_union hdisj (hB.inter hS.compl), h2, h1, add_zero]

/-- For a nonnegative finite signed measure `ν ≥ 0`, `ν.toJordanDecomposition.posPart` recovers
`ν` via `toSignedMeasure`. -/
lemma toSignedMeasure_posPart_eq_of_nonneg {α : Type*} [MeasurableSpace α]
    {ν : SignedMeasure α} (hν : 0 ≤ ν) :
    ν.toJordanDecomposition.posPart.toSignedMeasure = ν := by
  have hneg := jordan_negPart_eq_zero_of_nonneg hν
  conv_rhs => rw [← ν.toSignedMeasure_toJordanDecomposition]
  simp [JordanDecomposition.toSignedMeasure, hneg]

/-- For a finite measure `μ`, the positive part of `μ.toSignedMeasure` equals `μ`. -/
lemma toSignedMeasure_posPart_eq_measure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toJordanDecomposition.posPart = μ := by
  have hnn : 0 ≤ μ.toSignedMeasure := VectorMeasure.le_iff.mpr fun s hs ↦ by
    simp [Measure.toSignedMeasure_apply, hs, Measure.real_def, ENNReal.toReal_nonneg]
  have hpos := toSignedMeasure_posPart_eq_of_nonneg hnn
  ext s hs
  have heval := congrArg (fun ξ : SignedMeasure α ↦ ξ s) hpos
  simp only [Measure.toSignedMeasure_apply, hs, ↓reduceIte, Measure.real_def] at heval
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ s) (measure_ne_top _ s)).mp heval

end NonemptyAndJordan

section StationaryRecurrence

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [CompactSpace A] {d : ℕ}

/-- Recursive pre-absorption decomposition for a randomized stationary policy `φ ∈ 𝕊`: at each
time `t : ℕ`, the joint law of `(X_t, A_t)` restricted to `{T_Δ > t}` factors as `α_t ⊗ₘ φ`,
where `α_0 = η|_{Δ^c}` and `α_{t+1} = ((α_t ⊗ₘ φ) Q)|_{Δ^c}`. -/
lemma stationary_restrict_map_eq_compProd (M : AbsorbingMDP X A d)
    (φ : StationaryPolicy M) :
    ∃ α : ℕ → Measure X,
      α 0 = M.initial.restrict M.absorbingSetᶜ ∧
      (∀ t : ℕ, α (t + 1) = (M.transition ∘ₘ (α t ⊗ₘ φ.kernel)).restrict M.absorbingSetᶜ) ∧
      (∀ t : ℕ,
        ((strategicMeasure M φ.toPolicy).restrict {ω | (t : ℕ∞) < absorbingTime M ω}).map
          (fun ω ↦ ω t) = α t ⊗ₘ φ.kernel) := by
  classical
  let α : ℕ → Measure X := Nat.rec (M.initial.restrict M.absorbingSetᶜ)
    (fun _ m ↦ (M.transition ∘ₘ (m ⊗ₘ φ.kernel)).restrict M.absorbingSetᶜ)
  have hα_fin : ∀ t : ℕ, IsFiniteMeasure (α t) := by
    intro t
    induction t with
    | zero => dsimp [α]; infer_instance
    | succ n ih => dsimp [α]; infer_instance
  refine ⟨α, rfl, fun _ ↦ rfl, fun t ↦ ?_⟩
  induction t with
  | zero =>
    dsimp [α]
    ext Γ hΓ
    rw [Measure.map_apply (measurable_pi_apply 0) hΓ,
      Measure.restrict_apply (hΓ.preimage (measurable_pi_apply 0)),
      Measure.compProd_apply hΓ]
    have hev : (fun ω : ℕ → X × A ↦ ω 0) ⁻¹' Γ ∩
          {ω : ℕ → X × A | ((0 : ℕ) : ℕ∞) < absorbingTime M ω} =
        (fun ω : ℕ → X × A ↦ ω 0) ⁻¹' (Γ ∩ (M.absorbingSetᶜ ×ˢ (Set.univ : Set A))) := by
      ext ω
      have h0 : (((0 : ℕ) : ℕ∞) < absorbingTime M ω) ↔ (ω 0).1 ∉ M.absorbingSet := by
        rw [natCast_lt_absorbingTime_iff]; simp
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, h0, mem_prod, mem_univ, and_true]
      rfl
    rw [hev, ← Measure.map_apply (μ := strategicMeasure M φ.toPolicy) (measurable_pi_apply 0)
          (hΓ.inter (M.measurableSet_absorbingSet.compl.prod MeasurableSet.univ)),
      strategicMeasure_map_zero, initStateAction_def,
      Measure.compProd_apply
        (hΓ.inter (M.measurableSet_absorbingSet.compl.prod MeasurableSet.univ))]
    simp only [StationaryPolicy.toPolicy_def, Kernel.comap_apply, History.currentState_def,
      stateToHistoryZero_def]
    rw [← lintegral_indicator M.measurableSet_absorbingSet.compl]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ M.absorbingSetᶜ
    · have hpre : Prod.mk x ⁻¹' (Γ ∩ (M.absorbingSetᶜ ×ˢ (Set.univ : Set A))) =
          Prod.mk x ⁻¹' Γ := by
        ext a; simp [hx]
      simp [hx, hpre]
    · have hpre : Prod.mk x ⁻¹' (Γ ∩ (M.absorbingSetᶜ ×ˢ (Set.univ : Set A))) = ∅ := by
        ext a; simp [hx]
      simp [hx, hpre]
  | succ n ih =>
    let _ : IsFiniteMeasure (α n) := hα_fin n
    let _ : IsFiniteMeasure (α (n + 1)) := hα_fin (n + 1)
    ext Γ hΓ
    rw [Measure.map_apply (measurable_pi_apply (n + 1)) hΓ,
      Measure.restrict_apply (hΓ.preimage (measurable_pi_apply (n + 1))),
      Measure.compProd_apply hΓ]
    let E_n : Set ((i : Finset.Iic n) → X × A) :=
      {w | ∀ k : Finset.Iic n, (w k).1 ∉ M.absorbingSet}
    have hE_n : MeasurableSet E_n := by
      have heq : E_n =
          ⋂ k : Finset.Iic n,
            {w : (i : Finset.Iic n) → X × A | (w k).1 ∉ M.absorbingSet} := by
        ext w; simp [E_n]
      rw [heq]
      refine MeasurableSet.iInter fun k ↦ ?_
      exact M.measurableSet_absorbingSet.compl.preimage
        (measurable_fst.comp (measurable_pi_apply k))
    let Γ' : Set (X × A) := Γ ∩ (M.absorbingSetᶜ ×ˢ (Set.univ : Set A))
    have hΓ' : MeasurableSet Γ' :=
      hΓ.inter (M.measurableSet_absorbingSet.compl.prod MeasurableSet.univ)
    have hev : (fun ω : ℕ → X × A ↦ ω (n + 1)) ⁻¹' Γ ∩
          {ω : ℕ → X × A | ((n + 1 : ℕ) : ℕ∞) < absorbingTime M ω} =
        (fun ω : ℕ → X × A ↦ (frestrictLe n ω, ω (n + 1))) ⁻¹' (E_n ×ˢ Γ') := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, natCast_lt_absorbingTime_iff,
        mem_prod, mem_univ, and_true, E_n, Γ', frestrictLe_apply]
      constructor
      · rintro ⟨hΓ_mem, hall⟩
        exact ⟨fun k ↦ hall k.1 (Nat.le_succ_of_le (Finset.mem_Iic.mp k.2)),
          hΓ_mem, hall (n + 1) le_rfl⟩
      · rintro ⟨hall, hΓ_mem, hnot_abs⟩
        refine ⟨hΓ_mem, fun k hk ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with hlt | rfl
        · exact hall ⟨k, Finset.mem_Iic.mpr (Nat.le_of_lt_succ hlt)⟩
        · exact hnot_abs
    rw [hev, ← Measure.map_apply (by fun_prop) (hE_n.prod hΓ'),
      strategicMeasure_map_frestrictLe_succ, Measure.compProd_apply (hE_n.prod hΓ')]
    have hpre_w : ∀ w : (i : Finset.Iic n) → X × A,
        Prod.mk w ⁻¹' (E_n ×ˢ Γ') = if w ∈ E_n then Γ' else ∅ := by
      intro w; ext p; by_cases hw : w ∈ E_n <;> simp [hw]
    let κ_step : Kernel (X × A) (X × A) :=
      (((Kernel.id : Kernel X X) ⊗ₖ φ.kernel.prodMkRight X).restrict
        (M.measurableSet_absorbingSet.compl.prod MeasurableSet.univ)) ∘ₖ M.transition
    have hstep_val : ∀ p : X × A,
        κ_step p Γ =
          ∫⁻ x' in M.absorbingSetᶜ, φ.kernel x' (Prod.mk x' ⁻¹' Γ) ∂M.transition p := by
      intro p
      dsimp [κ_step]
      rw [Kernel.comp_apply' _ _ _ hΓ,
        ← lintegral_indicator M.measurableSet_absorbingSet.compl]
      refine lintegral_congr fun x' ↦ ?_
      rw [Kernel.restrict_apply, Measure.restrict_apply hΓ,
        Kernel.compProd_apply hΓ', Kernel.id_apply]
      simp only [Kernel.prodMkRight_apply]
      have hm : Measurable (fun b : X ↦
          (φ.kernel x') (Prod.mk b ⁻¹' (Γ ∩ (M.absorbingSetᶜ ×ˢ (Set.univ : Set A))))) :=
        (Kernel.const X (φ.kernel x')).measurable_kernel_prodMk_left
          (hΓ.inter (M.measurableSet_absorbingSet.compl.prod MeasurableSet.univ))
      rw [lintegral_dirac' _ hm]
      by_cases hx' : x' ∈ M.absorbingSetᶜ
      · have hpre_x : Prod.mk x' ⁻¹' (Γ ∩ (M.absorbingSetᶜ ×ˢ (Set.univ : Set A))) =
            Prod.mk x' ⁻¹' Γ := by
          ext a; simp [hx']
        simp [hx', hpre_x]
      · have hpre_x : Prod.mk x' ⁻¹' (Γ ∩ (M.absorbingSetᶜ ×ˢ (Set.univ : Set A))) = ∅ := by
          ext a; simp [hx']
        simp [hx', hpre_x]
    have hstep : ∀ w : (i : Finset.Iic n) → X × A,
        stepKernel M φ.toPolicy n w (Prod.mk w ⁻¹' (E_n ×ˢ Γ')) =
          E_n.indicator (fun w' ↦ κ_step (w' ⟨n, Finset.mem_Iic.mpr le_rfl⟩) Γ) w := by
      intro w
      rw [hpre_w w]
      by_cases hw : w ∈ E_n
      · simp only [hw, ↓reduceIte, indicator_of_mem, hstep_val]
        rw [stepKernel_def, Kernel.compProd_apply hΓ',
          ← lintegral_indicator M.measurableSet_absorbingSet.compl, Kernel.comap_apply]
        refine lintegral_congr fun x' ↦ ?_
        by_cases hx' : x' ∈ M.absorbingSetᶜ
        · have hpre_x : Prod.mk x' ⁻¹' Γ' = Prod.mk x' ⁻¹' Γ := by ext a; simp [Γ', hx']
          have hcur : (prefixToHistory n w x').currentState = x' := by
            simp [History.currentState_def, prefixToHistory_def]
          simp [hx', hpre_x, StationaryPolicy.toPolicy_def, Kernel.comap_apply, hcur]
        · have hpre_x : Prod.mk x' ⁻¹' Γ' = ∅ := by ext a; simp [Γ', hx']
          simp [hx', hpre_x]
      · simp [hw]
    simp_rw [hstep]
    let lastCoord : ((i : Finset.Iic n) → X × A) → X × A :=
      fun w ↦ w ⟨n, Finset.mem_Iic.mpr le_rfl⟩
    have hlast : Measurable lastCoord := measurable_pi_apply _
    rw [lintegral_indicator hE_n, ← lintegral_map (κ_step.measurable_coe hΓ) hlast]
    have hmap_eq :
        (((strategicMeasure M φ.toPolicy).map (frestrictLe n)).restrict E_n).map lastCoord =
          α n ⊗ₘ φ.kernel := by
      rw [← ih]
      ext S hS
      rw [Measure.map_apply hlast hS, Measure.map_apply (measurable_pi_apply n) hS,
        Measure.restrict_apply (hS.preimage hlast),
        Measure.restrict_apply (hS.preimage (measurable_pi_apply n)),
        Measure.map_apply (measurable_frestrictLe n) ((hS.preimage hlast).inter hE_n)]
      congr 1
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, natCast_lt_absorbingTime_iff, E_n,
        frestrictLe_apply, lastCoord, Finset.mem_Iic, Subtype.forall]
    rw [hmap_eq]
    simp_rw [hstep_val]
    change ∫⁻ p : X × A,
        ∫⁻ x' in M.absorbingSetᶜ,
          (φ.kernel x') (Prod.mk x' ⁻¹' Γ) ∂M.transition p ∂α n ⊗ₘ φ.kernel =
      ∫⁻ x : X, (φ.kernel x) (Prod.mk x ⁻¹' Γ)
        ∂(M.transition ∘ₘ (α n ⊗ₘ φ.kernel)).restrict M.absorbingSetᶜ
    rw [← lintegral_indicator M.measurableSet_absorbingSet.compl,
      Measure.lintegral_bind M.transition.aemeasurable
        ((φ.kernel.measurable_kernel_prodMk_left hΓ).indicator
          M.measurableSet_absorbingSet.compl).aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    rw [← lintegral_indicator M.measurableSet_absorbingSet.compl]

/-- Policy that follows `π₀` strictly before time `t` and switches to the stationary policy `φ`
from time `t` onwards. -/
@[expose]
noncomputable def switchedPolicy (M : AbsorbingMDP X A d) (π₀ : Policy M)
    (φ : StationaryPolicy M) (t : ℕ) : Policy M where
  kernel n :=
    if n < t then π₀.kernel n else φ.kernel.comap History.currentState (measurable_currentState n)
  isMarkovKernel n := by
    split_ifs
    · exact π₀.isMarkovKernel n
    · exact Kernel.IsMarkovKernel.comap φ.kernel (measurable_currentState n)
  admissible n h := by
    split_ifs
    · exact π₀.admissible n h
    · rw [Kernel.comap_apply]
      exact φ.admissible h.currentState

/-- Definitional unfolding of `switchedPolicy`. -/
lemma switchedPolicy_def (M : AbsorbingMDP X A d) (π₀ : Policy M)
    (φ : StationaryPolicy M) (t n : ℕ) :
    (switchedPolicy M π₀ φ t).kernel n =
      if n < t then π₀.kernel n
      else φ.kernel.comap History.currentState (measurable_currentState n) := rfl

/-- Substochastic state transition kernel `(x, B) ↦ ∫_A Q(B ∩ Δ^c | x, a) φ(da | x)` on `X`. -/
@[expose]
noncomputable def absorbedStateKernel (M : AbsorbingMDP X A d)
    (φ : StationaryPolicy M) : Kernel X X :=
  (M.transition ∘ₖ ((Kernel.id : Kernel X X) ⊗ₖ φ.kernel.prodMkRight X)).restrict
    M.measurableSet_absorbingSet.compl

/-- Definitional unfolding of `absorbedStateKernel`. -/
lemma absorbedStateKernel_def (M : AbsorbingMDP X A d) (φ : StationaryPolicy M) :
    absorbedStateKernel M φ =
      (M.transition ∘ₖ ((Kernel.id : Kernel X X) ⊗ₖ φ.kernel.prodMkRight X)).restrict
        M.measurableSet_absorbingSet.compl := rfl

/-- Action of `absorbedStateKernel M φ` on an s-finite measure `m : Measure X`. -/
lemma absorbedStateKernel_bind (M : AbsorbingMDP X A d) (φ : StationaryPolicy M)
    (m : Measure X) [SFinite m] :
    (absorbedStateKernel M φ) ∘ₘ m =
      (M.transition ∘ₘ (m ⊗ₘ φ.kernel)).restrict M.absorbingSetᶜ := by
  ext B hB
  dsimp [absorbedStateKernel]
  rw [Measure.bind_apply hB (Kernel.aemeasurable _), Measure.restrict_apply hB,
    Measure.bind_apply (hB.inter M.measurableSet_absorbingSet.compl) M.transition.aemeasurable,
    Measure.lintegral_compProd
      (M.transition.measurable_coe (hB.inter M.measurableSet_absorbingSet.compl))]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.restrict_apply' _ _ _ hB,
    Kernel.comp_apply' _ _ _ (hB.inter M.measurableSet_absorbingSet.compl),
    Kernel.lintegral_compProd _ _ _
      (M.transition.measurable_coe (hB.inter M.measurableSet_absorbingSet.compl)),
    Kernel.id_apply]
  simp only [Kernel.prodMkRight_apply]
  rw [lintegral_dirac' _ ((M.transition.measurable_coe
    (hB.inter M.measurableSet_absorbingSet.compl)).lintegral_prod_right')]

/-- `n`-step Chapman–Kolmogorov iterates of `absorbedStateKernel M φ`. -/
@[expose]
noncomputable def absorbedStateKernelPow (M : AbsorbingMDP X A d)
    (φ : StationaryPolicy M) : ℕ → Kernel X X
  | 0 => Kernel.id
  | n + 1 => (absorbedStateKernel M φ) ∘ₖ absorbedStateKernelPow M φ n

/-- Definitional unfolding of `absorbedStateKernelPow` at `0` and `n + 1`. -/
lemma absorbedStateKernelPow_zero (M : AbsorbingMDP X A d) (φ : StationaryPolicy M) :
    absorbedStateKernelPow M φ 0 = Kernel.id := rfl

/-- Definitional unfolding of `absorbedStateKernelPow` at `n + 1`. -/
lemma absorbedStateKernelPow_succ (M : AbsorbingMDP X A d) (φ : StationaryPolicy M) (n : ℕ) :
    absorbedStateKernelPow M φ (n + 1) =
      (absorbedStateKernel M φ) ∘ₖ absorbedStateKernelPow M φ n := rfl

/-- Any `absorbedStateKernel`-invariant finite measure `δ` is invariant under every iterate
`absorbedStateKernelPow M φ n`. -/
lemma absorbedStateKernelPow_bind_invariant (M : AbsorbingMDP X A d)
    (φ : StationaryPolicy M) {δ : Measure X} [IsFiniteMeasure δ]
    (hinv : (M.transition ∘ₘ (δ ⊗ₘ φ.kernel)).restrict M.absorbingSetᶜ = δ) (n : ℕ) :
    (absorbedStateKernelPow M φ n) ∘ₘ δ = δ := by
  induction n with
  | zero => simp [absorbedStateKernelPow]
  | succ n ih =>
    dsimp [absorbedStateKernelPow]
    rw [← Measure.comp_assoc, ih, absorbedStateKernel_bind M φ, hinv]

end StationaryRecurrence

end Papers.arxiv_2512_17511
