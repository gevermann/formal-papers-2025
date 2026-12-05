module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendon McBain, Yi Hong, Emanuele Viterbo,
   "Stochastic Channel Models for Satellite Mega-Constellations", arXiv:2507.20255 (v1),
   https://arxiv.org/abs/2507.20255, DOI: https://doi.org/10.1109/TCOMM.2025.3591171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2507_20255.SignalDistributions
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# CCU Uniform Random Satellite Selection and LTV Channel Model

This module formalizes the central control unit (CCU) uniform random priority permutation
over the `N`-satellite mega-constellation NBPP, the selected visible satellite
`chosenSatellite`, the CCU exchangeability theorem `map_cond_channelModelMeasure_chosenSatellite`,
and the linear time-varying (LTV) channel model and spreading functional (`Definition 2`,
`\label{def:ch_model}`) of `arXiv:2507.20255v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2507.20255».ccuPermMeasure`, `channelModelMeasure`, `hasVisibleSatEvent`,
  `ccuIndicator`, `chosenSatellite`: CCU uniform random priority permutation and selection.
* `Papers.«arxiv-2507.20255».map_cond_channelModelMeasure_chosenSatellite`: CCU exchangeability
  showing that conditional on availability, `chosenSatellite` follows `visibleSatMeasure`.
* `Papers.«arxiv-2507.20255».spreadingFunctional`, `ltvChannelOp`, `ltvChannelOp_eq_of_mem`:
  LTV satellite channel spreading functional and input-output operator (`\label{def:ch_model}`).

## Source correspondence

* `main.tex` (`arXiv:2507.20255v1`):
  - CCU uniform random visible-satellite selection and `\label{def:ch_model}`: lines 475–501.
-/

public section

namespace Papers.arxiv_2507_20255

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal SchwartzMap

/-- Discrete measurable space on `Equiv.Perm (Fin N)`
(scoped to `Papers.«arxiv-2507.20255»`). -/
scoped instance instMeasurableSpacePerm (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

/-- Discrete measurable singletons on `Equiv.Perm (Fin N)`
(scoped to `Papers.«arxiv-2507.20255»`). -/
scoped instance instMeasurableSingletonClassPerm (N : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin N)) := ⟨fun _ ↦ trivial⟩

/-! ### Shared helpers -/

private lemma iter_ch {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma measurableSet_visibleCap_ch (b ϕu σ : ℝ) : MeasurableSet (visibleCap b ϕu σ) := by
  rw [visibleCap_def]
  have hc : Measurable fun p : ℝ × ℝ ↦ centralAngle ϕu p.1 p.2 := by
    simp only [centralAngle_def]; fun_prop
  exact (measurableSet_le measurable_const measurable_fst).inter <|
    (measurableSet_le measurable_fst measurable_const).inter <|
      (measurableSet_le measurable_const measurable_snd).inter <|
        (measurableSet_le measurable_snd measurable_const).inter
          (measurableSet_le hc measurable_const)

private lemma availabilityProb_pos_ch {N : ℕ} (hN : 1 ≤ N) {b ϕu σ₁ : ℝ}
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) : 0 < availabilityProb N b ϕu σ₁ := by
  have hp0 := satSuccessProb_pos hb.1 hb.2 hϕu.1 hϕu.2 hσ₁.1 hσ₁.2 hvis
  have hp1 := satSuccessProb_le_one hb.1 hb.2 ϕu σ₁
  rw [availabilityProb_apply, sub_pos]
  exact pow_lt_one₀ (sub_nonneg.mpr hp1) (by linarith) (by omega)

/-! ### CCU uniform random satellite selection and exchangeability -/

/-- Uniform distribution on permutations `Equiv.Perm (Fin N)` representing the CCU's
uniform random priority order over the `N` constellation satellites (`main.tex:477`). -/
noncomputable def ccuPermMeasure (N : ℕ) : Measure (Equiv.Perm (Fin N)) :=
  ProbabilityTheory.uniformOn Set.univ

theorem ccuPermMeasure_def (N : ℕ) :
    ccuPermMeasure N = ProbabilityTheory.uniformOn Set.univ := by rfl

/-- `ccuPermMeasure N` is a probability measure for every `N`. -/
theorem isProbabilityMeasure_ccuPermMeasure (N : ℕ) :
    IsProbabilityMeasure (ccuPermMeasure N) :=
  ccuPermMeasure_def N ▸ ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ

/-- Joint product probability measure `(nbppMeasure N b).prod (ccuPermMeasure N)` on
satellite configurations and CCU priority permutations (`main.tex:475-477`). -/
noncomputable def channelModelMeasure (N : ℕ) (b : ℝ) :
    Measure ((Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)) :=
  (nbppMeasure N b).prod (ccuPermMeasure N)

theorem channelModelMeasure_def (N : ℕ) (b : ℝ) :
    channelModelMeasure N b = (nbppMeasure N b).prod (ccuPermMeasure N) := by rfl

/-- `channelModelMeasure N b` is a probability measure for `0 < b ≤ π / 2`. -/
theorem isProbabilityMeasure_channelModelMeasure (N : ℕ) {b : ℝ} (hb₀ : 0 < b)
    (hb₁ : b ≤ Real.pi / 2) : IsProbabilityMeasure (channelModelMeasure N b) :=
  have := isProbabilityMeasure_nbppMeasure N hb₀ hb₁
  have := isProbabilityMeasure_ccuPermMeasure N
  channelModelMeasure_def N b ▸ inferInstance

/-- Event that at least one satellite lies in `visibleCap b ϕu σ₁` (`main.tex:475`). -/
def hasVisibleSatEvent (N : ℕ) (b ϕu σ₁ : ℝ) :
    Set ((Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)) :=
  {s | 1 ≤ visibleCount b ϕu σ₁ s.1}

theorem hasVisibleSatEvent_def (N : ℕ) (b ϕu σ₁ : ℝ) :
    hasVisibleSatEvent N b ϕu σ₁ = {s | 1 ≤ visibleCount b ϕu σ₁ s.1} := by rfl

@[simp]
theorem mem_hasVisibleSatEvent_iff {N : ℕ} {b ϕu σ₁ : ℝ}
    {s : (Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)} :
    s ∈ hasVisibleSatEvent N b ϕu σ₁ ↔ 1 ≤ visibleCount b ϕu σ₁ s.1 := by rfl

/-- Measurability of `hasVisibleSatEvent N b ϕu σ₁`. -/
theorem measurableSet_hasVisibleSatEvent (N : ℕ) (b ϕu σ₁ : ℝ) :
    MeasurableSet (hasVisibleSatEvent N b ϕu σ₁) := by
  have hm : Measurable (fun ω : Fin N → (ℝ × ℝ) × ℝ ↦ visibleCount b ϕu σ₁ ω) := by
    simp only [visibleCount_def]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_one.indicator (measurableSet_visibleCap_ch b ϕu σ₁)).comp
        (measurable_fst.comp (measurable_pi_apply i))
  exact measurableSet_Ici.preimage (hm.comp measurable_fst)

/-- Under `channelModelMeasure N b`, the availability event `hasVisibleSatEvent N b ϕu σ₁`
has probability `availabilityProb N b ϕu σ₁` (`main.tex:475`). -/
theorem channelModelMeasure_real_hasVisibleSatEvent (N : ℕ) {b : ℝ} (hb₀ : 0 < b)
    (hb₁ : b ≤ Real.pi / 2) (ϕu σ₁ : ℝ) :
    (channelModelMeasure N b).real (hasVisibleSatEvent N b ϕu σ₁) =
      availabilityProb N b ϕu σ₁ := by
  have := isProbabilityMeasure_nbppMeasure N hb₀ hb₁
  have := isProbabilityMeasure_ccuPermMeasure N
  have hev : hasVisibleSatEvent N b ϕu σ₁ =
      {ω : Fin N → (ℝ × ℝ) × ℝ | 1 ≤ visibleCount b ϕu σ₁ ω} ×ˢ Set.univ := by
    ext ⟨ω, perm⟩; simp
  rw [channelModelMeasure_def, hev, MeasureTheory.measureReal_prod_prod,
    Measure.real_def (ccuPermMeasure N) Set.univ, measure_univ, ENNReal.toReal_one, mul_one,
    prob_visibleCount_pos_eq_availabilityProb N hb₀ hb₁ ϕu σ₁]

/-- One-hot transmission indicator `I_i` selected by the CCU: equals `1` for the highest-
priority visible satellite `s.2 (vis.min' h)` under `s.2`, and `0` for all other indices (or
when no satellite is visible) (`main.tex:477`). -/
noncomputable def ccuIndicator (b ϕu σ₁ : ℝ) {N : ℕ}
    (s : (Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)) (i : Fin N) : ℝ := by
  classical
  let vis : Finset (Fin N) :=
    Finset.univ.filter fun k : Fin N ↦ (s.1 (s.2 k)).1 ∈ visibleCap b ϕu σ₁
  exact if h : vis.Nonempty then (if i = s.2 (vis.min' h) then 1 else 0) else 0

/-- Marked spherical coordinates `((Θ̃, Φ̃), Ã)` of the visible satellite chosen by the CCU
(`main.tex:477`), defaulting to `((0, 0), 0)` when no satellite is visible. -/
noncomputable def chosenSatellite (b ϕu σ₁ : ℝ) {N : ℕ}
    (s : (Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)) : (ℝ × ℝ) × ℝ := by
  classical
  let vis : Finset (Fin N) :=
    Finset.univ.filter fun k : Fin N ↦ (s.1 (s.2 k)).1 ∈ visibleCap b ϕu σ₁
  exact if h : vis.Nonempty then s.1 (s.2 (vis.min' h)) else ((0, 0), 0)

private noncomputable def visFinset (b ϕu σ₁ : ℝ) {N : ℕ}
    (s : (Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun k : Fin N ↦ (s.1 (s.2 k)).1 ∈ visibleCap b ϕu σ₁

private lemma visFilter_nonempty_iff {b ϕu σ₁ : ℝ} {N : ℕ}
    (s : (Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)) :
    (visFinset b ϕu σ₁ s).Nonempty ↔ s ∈ hasVisibleSatEvent N b ϕu σ₁ := by
  classical
  rw [mem_hasVisibleSatEvent_iff, visibleCount_eq_card_filter, Nat.succ_le_iff,
    Finset.card_pos]
  constructor
  · rintro ⟨k, hk⟩
    simp only [visFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨s.2 k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  · rintro ⟨i, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨s.2.symm i, by
      dsimp [visFinset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩⟩

/-- The CCU transmission indicators sum to `1` on `hasVisibleSatEvent` and `0` outside it
(`main.tex:475-477`). -/
theorem sum_ccuIndicator_eq_indicator (b ϕu σ₁ : ℝ) {N : ℕ}
    (s : (Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)) :
    ∑ i : Fin N, ccuIndicator b ϕu σ₁ s i = (hasVisibleSatEvent N b ϕu σ₁).indicator 1 s := by
  classical
  change ∑ i : Fin N, (if h : (visFinset b ϕu σ₁ s).Nonempty then
    (if i = s.2 ((visFinset b ϕu σ₁ s).min' h) then 1 else 0) else 0) =
    (hasVisibleSatEvent N b ϕu σ₁).indicator 1 s
  rw [Set.indicator_apply, Pi.one_apply]
  split_ifs with h1 h2 h2
  · simp [Finset.sum_ite_eq']
  · exact absurd ((visFilter_nonempty_iff s).mp h1) h2
  · exact absurd ((visFilter_nonempty_iff s).mpr h2) h1
  · simp

/-- Mutual exclusivity of the CCU transmission indicators: `I_i * I_j = δ_{ij} I_i`
(`main.tex:477`). -/
theorem ccuIndicator_mul (b ϕu σ₁ : ℝ) {N : ℕ}
    (s : (Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)) (i j : Fin N) :
    ccuIndicator b ϕu σ₁ s i * ccuIndicator b ϕu σ₁ s j =
      if i = j then ccuIndicator b ϕu σ₁ s i else 0 := by
  classical
  dsimp [ccuIndicator]
  split_ifs with h1 h2 h3 <;> simp_all

/-- On `hasVisibleSatEvent`, `chosenSatellite` lies in `visibleCap`. -/
theorem chosenSatellite_mem_visibleCap {b ϕu σ₁ : ℝ} {N : ℕ}
    {s : (Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)}
    (hs : s ∈ hasVisibleSatEvent N b ϕu σ₁) :
    (chosenSatellite b ϕu σ₁ s).1 ∈ visibleCap b ϕu σ₁ := by
  classical
  rw [mem_hasVisibleSatEvent_iff] at hs
  have hne := (visFilter_nonempty_iff s).mpr hs
  change (if h : (visFinset b ϕu σ₁ s).Nonempty then
    s.1 (s.2 ((visFinset b ϕu σ₁ s).min' h)) else ((0, 0), 0)).1 ∈ visibleCap b ϕu σ₁
  split_ifs
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

private lemma ccuIndicator_eq_one_iff {b ϕu σ₁ : ℝ} {N : ℕ}
    (s : (Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)) (i : Fin N) :
    ccuIndicator b ϕu σ₁ s i = 1 ↔
      ∃ h : (visFinset b ϕu σ₁ s).Nonempty, i = s.2 ((visFinset b ϕu σ₁ s).min' h) := by
  classical
  change (if h : (visFinset b ϕu σ₁ s).Nonempty then
    (if i = s.2 ((visFinset b ϕu σ₁ s).min' h) then (1 : ℝ) else 0) else 0) = 1 ↔ _
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩
  · simp only [zero_ne_one, false_iff, not_exists]; intro _ he; exact h2 he
  · simp only [zero_ne_one, false_iff, not_exists]; intro h _; exact h1 h

private lemma chosenSatellite_eq_of_ccuIndicator {b ϕu σ₁ : ℝ} {N : ℕ}
    {s : (Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)} {i : Fin N}
    (hi : ccuIndicator b ϕu σ₁ s i = 1) :
    chosenSatellite b ϕu σ₁ s = s.1 i := by
  classical
  obtain ⟨h, rfl⟩ := (ccuIndicator_eq_one_iff s i).mp hi
  change (if h' : (visFinset b ϕu σ₁ s).Nonempty then
    s.1 (s.2 ((visFinset b ϕu σ₁ s).min' h')) else ((0, 0), 0)) = _
  split_ifs
  rfl

/-- Measurability of `chosenSatellite b ϕu σ₁`. -/
theorem measurable_chosenSatellite (b ϕu σ₁ : ℝ) (N : ℕ) :
    Measurable (chosenSatellite b ϕu σ₁ (N := N)) := by
  classical
  intro s hs
  have hm_cap := measurableSet_visibleCap_ch b ϕu σ₁
  have h_eq : chosenSatellite b ϕu σ₁ ⁻¹' s =
      ⋃ perm : Equiv.Perm (Fin N),
        ((fun ω : Fin N → (ℝ × ℝ) × ℝ ↦ chosenSatellite b ϕu σ₁ (ω, perm)) ⁻¹' s) ×ˢ {perm} := by
    ext ⟨ω, perm⟩
    simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨perm, h, rfl⟩, fun ⟨perm', h, hperm⟩ ↦ hperm ▸ h⟩
  rw [h_eq]
  refine MeasurableSet.iUnion fun perm ↦ MeasurableSet.prod ?_ (measurableSet_singleton perm)
  let Snone : Set (Fin N → (ℝ × ℝ) × ℝ) :=
    ⋂ j : Fin N, {ω | (ω (perm j)).1 ∉ visibleCap b ϕu σ₁}
  let Sfirst : Fin N → Set (Fin N → (ℝ × ℝ) × ℝ) := fun k ↦
    {ω | (ω (perm k)).1 ∈ visibleCap b ϕu σ₁} ∩
      ⋂ (j : Fin N) (_ : j < k), {ω | (ω (perm j)).1 ∉ visibleCap b ϕu σ₁}
  have hm_none : MeasurableSet Snone := MeasurableSet.iInter fun j ↦
    (hm_cap.preimage (measurable_fst.comp (measurable_pi_apply (perm j)))).compl
  have hm_first : ∀ k : Fin N, MeasurableSet (Sfirst k) := fun k ↦
    (hm_cap.preimage (measurable_fst.comp (measurable_pi_apply (perm k)))).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        (hm_cap.preimage (measurable_fst.comp (measurable_pi_apply (perm j)))).compl)
  have h_slice :
      (fun ω : Fin N → (ℝ × ℝ) × ℝ ↦ chosenSatellite b ϕu σ₁ (ω, perm)) ⁻¹' s =
        (Snone ∩ if (((0 : ℝ), 0), (0 : ℝ)) ∈ s then univ else ∅) ∪
          ⋃ k : Fin N, Sfirst k ∩ ((fun ω ↦ ω (perm k)) ⁻¹' s) := by
    ext ω
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_iUnion, Snone, Sfirst, mem_iInter,
      mem_ofPred_eq]
    by_cases hne :
        (Finset.univ.filter fun k : Fin N ↦ (ω (perm k)).1 ∈ visibleCap b ϕu σ₁).Nonempty
    · have hk0 := Finset.min'_mem _ hne
      set k₀ :=
        (Finset.univ.filter fun k : Fin N ↦ (ω (perm k)).1 ∈ visibleCap b ϕu σ₁).min' hne
      have h_min : ∀ j < k₀, (ω (perm j)).1 ∉ visibleCap b ϕu σ₁ := fun j hj hin ↦
        not_le.mpr hj (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩))
      have hc : chosenSatellite b ϕu σ₁ (ω, perm) = ω (perm k₀) := by
        dsimp [chosenSatellite]; split_ifs with h1
        · rfl
        · exact absurd hne h1
      constructor
      · intro hs_mem; right; exact ⟨k₀, ⟨(Finset.mem_filter.mp hk0).2, h_min⟩, hc ▸ hs_mem⟩
      · rintro (⟨hnone, _⟩ | ⟨k, ⟨hk_vis, hk_min⟩, hks⟩)
        · exact absurd (Finset.mem_filter.mp hk0).2 (hnone k₀)
        · have hkk : k = k₀ := by
            rcases lt_trichotomy k k₀ with hlt | rfl | hgt
            · exact absurd hk_vis (h_min k hlt)
            · rfl
            · exact absurd (Finset.mem_filter.mp hk0).2 (hk_min k₀ hgt)
          rw [hc, ← hkk]; exact hks
    · have hc : chosenSatellite b ϕu σ₁ (ω, perm) = ((0, 0), 0) := by
        dsimp [chosenSatellite]; exact dite_eq_right_iff.mpr (fun hp ↦ absurd hp hne)
      have hnone : ∀ j : Fin N, (ω (perm j)).1 ∉ visibleCap b ϕu σ₁ := fun j hj ↦
        hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      constructor
      · intro hs_mem; left; exact ⟨hnone, by simp [hc ▸ hs_mem]⟩
      · rintro (⟨_, hif⟩ | ⟨k, ⟨hk_vis, _⟩, _⟩)
        · split_ifs at hif with h0
          · exact hc ▸ h0
          · exact False.elim hif
        · exact absurd hk_vis (hnone k)
  rw [h_slice]
  exact (hm_none.inter (by split_ifs <;> simp)).union
    (MeasurableSet.iUnion fun k ↦
      (hm_first k).inter (hs.preimage (measurable_pi_apply (perm k))))

private lemma ccuPerm_prob_chosen_eq {b ϕu σ₁ : ℝ} {N : ℕ}
    {ω : Fin N → (ℝ × ℝ) × ℝ} {i : Fin N} (hi : (ω i).1 ∈ visibleCap b ϕu σ₁) :
    (ccuPermMeasure N) {perm : Equiv.Perm (Fin N) | ccuIndicator b ϕu σ₁ (ω, perm) i = 1} =
      ((visibleCount b ϕu σ₁ ω : ℝ≥0∞))⁻¹ := by
  classical
  have hmin_eq : ∀ {s t : Finset (Fin N)} (hst : s = t) (hs : s.Nonempty) (ht : t.Nonempty),
      s.min' hs = t.min' ht := by rintro s _ rfl hs ht; rfl
  let V : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ (ω j).1 ∈ visibleCap b ϕu σ₁
  have hV_card : V.card = visibleCount b ϕu σ₁ ω := (visibleCount_eq_card_filter b ϕu σ₁ ω).symm
  let A : Fin N → Set (Equiv.Perm (Fin N)) := fun j ↦
    {perm : Equiv.Perm (Fin N) | ccuIndicator b ϕu σ₁ (ω, perm) j = 1}
  have heq : ∀ j ∈ V, ccuPermMeasure N (A j) = ccuPermMeasure N (A i) := fun j hj ↦ by
    let τ : Equiv.Perm (Fin N) := Equiv.swap i j
    have hτ_vis : ∀ x : Fin N, (ω (τ x)).1 ∈ visibleCap b ϕu σ₁ ↔
        (ω x).1 ∈ visibleCap b ϕu σ₁ := fun x ↦ by
      by_cases hxi : x = i
      · subst hxi; simp [τ, hi, (Finset.mem_filter.mp hj).2]
      · by_cases hxj : x = j
        · subst hxj; simp [τ, hi, (Finset.mem_filter.mp hj).2]
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hxi hxj]
    have hbij : Set.BijOn (fun perm : Equiv.Perm (Fin N) ↦ τ * perm) (A i) (A j) := by
      refine ⟨fun perm hperm ↦ ?_, fun p₁ _ p₂ _ h ↦ mul_left_cancel h, fun perm' hperm' ↦
          ⟨τ * perm', ?_, by simp [τ, ← mul_assoc]⟩⟩
      · obtain ⟨hne, hperm_eq⟩ := (ccuIndicator_eq_one_iff (ω, perm) i).mp hperm
        have hvis_eq : visFinset b ϕu σ₁ (ω, τ * perm) = visFinset b ϕu σ₁ (ω, perm) := by
          ext k; simp only [visFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.Perm.mul_apply, hτ_vis]
        rw [mem_ofPred_eq, ccuIndicator_eq_one_iff]
        have hne' : (visFinset b ϕu σ₁ (ω, τ * perm)).Nonempty := hvis_eq ▸ hne
        refine ⟨hne', ?_⟩
        dsimp only
        rw [Equiv.Perm.mul_apply, hmin_eq hvis_eq hne' hne, ← hperm_eq]
        simp [τ]
      · obtain ⟨hne', hperm'_eq⟩ := (ccuIndicator_eq_one_iff (ω, perm') j).mp hperm'
        have hvis_eq : visFinset b ϕu σ₁ (ω, τ * perm') = visFinset b ϕu σ₁ (ω, perm') := by
          ext k; simp only [visFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.Perm.mul_apply, hτ_vis]
        rw [mem_ofPred_eq, ccuIndicator_eq_one_iff]
        have hne : (visFinset b ϕu σ₁ (ω, τ * perm')).Nonempty := hvis_eq ▸ hne'
        refine ⟨hne, ?_⟩
        rw [Equiv.Perm.mul_apply, hmin_eq hvis_eq hne hne', ← hperm'_eq]
        simp [τ]
    rw [ccuPermMeasure_def, ProbabilityTheory.uniformOn_univ, ProbabilityTheory.uniformOn_univ]
    have hcard : Nat.card (A j) = Nat.card (A i) := (Nat.card_congr hbij.equiv).symm
    have hfin_j : (A j).Finite := Set.toFinite _
    have hfin_i : (A i).Finite := Set.toFinite _
    simp only [Measure.count_apply (MeasurableSet.of_discrete),
      hfin_j.encard_eq_coe_toFinset_card, hfin_i.encard_eq_coe_toFinset_card]
    congr 1
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
      Set.Finite.coe_toFinset, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hcard]
  have hpart : (⋃ j ∈ V, A j) = Set.univ := by
    ext perm
    simp only [mem_iUnion, mem_univ, iff_true, A, mem_ofPred_eq, ccuIndicator_eq_one_iff]
    have hne :
        (Finset.univ.filter fun k : Fin N ↦ (ω (perm k)).1 ∈ visibleCap b ϕu σ₁).Nonempty :=
      ⟨perm.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩⟩
    let k0 := (Finset.univ.filter fun k : Fin N ↦ (ω (perm k)).1 ∈ visibleCap b ϕu σ₁).min' hne
    exact ⟨perm k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩, hne, rfl⟩
  have hdisj : Set.Pairwise (V : Set (Fin N)) (fun j₁ j₂ ↦ Disjoint (A j₁) (A j₂)) := by
    intro j₁ _ j₂ _ hne
    rw [Set.disjoint_left]
    intro perm h1 h2
    have h1' := (ccuIndicator_eq_one_iff (ω, perm) j₁).mp h1
    have h2' := (ccuIndicator_eq_one_iff (ω, perm) j₂).mp h2
    rcases h1' with ⟨_, hj1⟩
    rcases h2' with ⟨_, hj2⟩
    exact hne (hj1.trans hj2.symm)
  have hsum : (∑ j ∈ V, ccuPermMeasure N (A j)) = 1 := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete), hpart]
    have := isProbabilityMeasure_ccuPermMeasure N
    exact measure_univ
  have hsum2 : (V.card : ℝ≥0∞) * ccuPermMeasure N (A i) = 1 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl heq, hsum]
  have hne0 : (visibleCount b ϕu σ₁ ω : ℝ≥0∞) ≠ 0 := by
    rw [← hV_card]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).ne'
  have hnetop : (visibleCount b ϕu σ₁ ω : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ccuPermMeasure N (A i)
      = 1 * ccuPermMeasure N (A i) := (one_mul _).symm
    _ = (((visibleCount b ϕu σ₁ ω : ℝ≥0∞))⁻¹ * (visibleCount b ϕu σ₁ ω : ℝ≥0∞)) *
          ccuPermMeasure N (A i) := by rw [ENNReal.inv_mul_cancel hne0 hnetop]
    _ = ((visibleCount b ϕu σ₁ ω : ℝ≥0∞))⁻¹ *
          ((V.card : ℝ≥0∞) * ccuPermMeasure N (A i)) := by rw [← hV_card, mul_assoc]
    _ = ((visibleCount b ϕu σ₁ ω : ℝ≥0∞))⁻¹ := by rw [hsum2, mul_one]

/-- **CCU Exchangeability** (`main.tex:475-478, 500`): for any `N ≥ 1` and any nonempty visible
cap, conditioning `(nbppMeasure N b).prod (ccuPermMeasure N)` on `hasVisibleSatEvent` and
pushing forward along `chosenSatellite` recovers `visibleSatMeasure b ϕu σ₁`. -/
theorem map_cond_channelModelMeasure_chosenSatellite {N : ℕ} (hN : 1 ≤ N)
    {b ϕu σ₁ : ℝ} (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2))
    (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁) :
    (ProbabilityTheory.cond (channelModelMeasure N b) (hasVisibleSatEvent N b ϕu σ₁)).map
        (chosenSatellite b ϕu σ₁) =
      visibleSatMeasure b ϕu σ₁ := by
  classical
  have := isProbabilityMeasure_markedSatelliteMeasure hb.1 hb.2
  have := isProbabilityMeasure_nbppMeasure N hb.1 hb.2
  have := isProbabilityMeasure_ccuPermMeasure N
  have := isProbabilityMeasure_channelModelMeasure N hb.1 hb.2
  have := isProbabilityMeasure_visibleSatMeasure hb hϕu hσ₁ hvis
  have hm_chosen : Measurable (chosenSatellite b ϕu σ₁ (N := N)) :=
    measurable_chosenSatellite b ϕu σ₁ N
  have hm_cap : MeasurableSet (visibleCap b ϕu σ₁) := measurableSet_visibleCap_ch b ϕu σ₁
  have hm_ev : MeasurableSet (hasVisibleSatEvent N b ϕu σ₁) :=
    measurableSet_hasVisibleSatEvent N b ϕu σ₁
  have hpa_pos : 0 < availabilityProb N b ϕu σ₁ := availabilityProb_pos_ch hN hb hϕu hσ₁ hvis
  have hev_ne : channelModelMeasure N b (hasVisibleSatEvent N b ϕu σ₁) ≠ 0 := by
    intro h0
    have hreal := channelModelMeasure_real_hasVisibleSatEvent N hb.1 hb.2 ϕu σ₁
    rw [Measure.real_def, h0, ENNReal.toReal_zero] at hreal
    linarith
  have := cond_isProbabilityMeasure hev_ne
  let μ := markedSatelliteMeasure b
  let C : ℝ≥0∞ :=
    ∑ i : Fin N,
      ∫⁻ y : {j : Fin N // j ≠ i} → (ℝ × ℝ) × ℝ,
        ((1 + ∑ j : {j : Fin N // j ≠ i},
          (visibleCap b ϕu σ₁).indicator (1 : ℝ × ℝ → ℕ) (y j).1 : ℕ) : ℝ≥0∞)⁻¹
        ∂(Measure.pi fun _ : {j : Fin N // j ≠ i} ↦ μ)
  have h_key : ∀ (B : Set ((ℝ × ℝ) × ℝ)), MeasurableSet B →
      channelModelMeasure N b (hasVisibleSatEvent N b ϕu σ₁ ∩ chosenSatellite b ϕu σ₁ ⁻¹' B) =
        μ (Prod.fst ⁻¹' visibleCap b ϕu σ₁ ∩ B) * C := fun B hB ↦ by
    let S : Set ((Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)) :=
      hasVisibleSatEvent N b ϕu σ₁ ∩ chosenSatellite b ϕu σ₁ ⁻¹' B
    have hSm : MeasurableSet S := hm_ev.inter (hm_chosen hB)
    have h_inner : ∀ ω : Fin N → (ℝ × ℝ) × ℝ,
        ccuPermMeasure N (Prod.mk ω ⁻¹' S) =
          ∑ i : Fin N,
            (if (ω i).1 ∈ visibleCap b ϕu σ₁ ∧ ω i ∈ B then
              ((visibleCount b ϕu σ₁ ω : ℝ≥0∞))⁻¹ else 0) := fun ω ↦ by
      by_cases hω : 1 ≤ visibleCount b ϕu σ₁ ω
      · have h_part : Prod.mk ω ⁻¹' S =
            ⋃ i : Fin N, {perm : Equiv.Perm (Fin N) |
              ccuIndicator b ϕu σ₁ (ω, perm) i = 1 ∧ (ω i).1 ∈ visibleCap b ϕu σ₁ ∧ ω i ∈ B} := by
          ext perm
          simp only [mem_preimage, S, mem_inter_iff, mem_hasVisibleSatEvent_iff, mem_iUnion,
            mem_ofPred_eq]
          constructor
          · rintro ⟨_, hB'⟩
            have hsum1 : ∑ i : Fin N, ccuIndicator b ϕu σ₁ (ω, perm) i = 1 := by
              rw [sum_ccuIndicator_eq_indicator, indicator_of_mem hω, Pi.one_apply]
            have hex : ∃ i : Fin N, ccuIndicator b ϕu σ₁ (ω, perm) i ≠ 0 := by
              by_contra hn; push Not at hn
              simp [hn] at hsum1
            obtain ⟨i, hi_ne⟩ := hex
            have hi1 : ccuIndicator b ϕu σ₁ (ω, perm) i = 1 := by
              dsimp [ccuIndicator] at hi_ne ⊢
              split_ifs at hi_ne ⊢ <;> simp_all
            have hcs : chosenSatellite b ϕu σ₁ (ω, perm) = ω i :=
              chosenSatellite_eq_of_ccuIndicator hi1
            have hcap_i : (ω i).1 ∈ visibleCap b ϕu σ₁ := by
              rw [← hcs]; exact chosenSatellite_mem_visibleCap hω
            exact ⟨i, hi1, hcap_i, hcs ▸ hB'⟩
          · rintro ⟨i, hi1, _, hB'⟩
            exact ⟨hω, (chosenSatellite_eq_of_ccuIndicator hi1) ▸ hB'⟩
        have hdisj : Pairwise fun i j : Fin N ↦ Disjoint
            {perm : Equiv.Perm (Fin N) |
              ccuIndicator b ϕu σ₁ (ω, perm) i = 1 ∧ (ω i).1 ∈ visibleCap b ϕu σ₁ ∧ ω i ∈ B}
            {perm : Equiv.Perm (Fin N) |
              ccuIndicator b ϕu σ₁ (ω, perm) j = 1 ∧ (ω j).1 ∈ visibleCap b ϕu σ₁ ∧
                ω j ∈ B} := fun i j hij ↦ by
          dsimp only
          rw [Set.disjoint_left]
          intro perm ⟨h1, _⟩ ⟨h2, _⟩
          have hmul := ccuIndicator_mul b ϕu σ₁ (ω, perm) i j
          rw [h1, h2, mul_one, iter_ch hij] at hmul
          norm_num at hmul
        rw [h_part, measure_iUnion hdisj (fun _ ↦ MeasurableSet.of_discrete), tsum_fintype]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with h
        · rw [show {perm | ccuIndicator b ϕu σ₁ (ω, perm) i = 1 ∧
              (ω i).1 ∈ visibleCap b ϕu σ₁ ∧ ω i ∈ B} =
              {perm | ccuIndicator b ϕu σ₁ (ω, perm) i = 1} from by ext perm; simp [h]]
          exact ccuPerm_prob_chosen_eq h.1
        · rw [show {perm | ccuIndicator b ϕu σ₁ (ω, perm) i = 1 ∧
              (ω i).1 ∈ visibleCap b ϕu σ₁ ∧ ω i ∈ B} = ∅ from by
            ext perm
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
            exact fun _ hcap hB' ↦ h ⟨hcap, hB'⟩,
            measure_empty]
      · have h_empty : Prod.mk ω ⁻¹' S = ∅ := by
          ext perm; simp only [mem_preimage, S, mem_inter_iff, mem_hasVisibleSatEvent_iff,
            mem_empty_iff_false, iff_false, not_and]
          exact fun h1 _ ↦ hω h1
        rw [h_empty, measure_empty]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with h
        · exfalso
          have hpos : 1 ≤ visibleCount b ϕu σ₁ ω := by
            rw [visibleCount_eq_card_filter, Nat.succ_le_iff, Finset.card_pos]
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩⟩
          exact hω hpos
        · rfl
    have hm_vc : Measurable (fun ω : Fin N → (ℝ × ℝ) × ℝ ↦ visibleCount b ϕu σ₁ ω) := by
      simp only [visibleCount_def]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_one.indicator hm_cap).comp (measurable_fst.comp (measurable_pi_apply j))
    have hm_term : ∀ i : Fin N, Measurable fun ω : Fin N → (ℝ × ℝ) × ℝ ↦
        (if (ω i).1 ∈ visibleCap b ϕu σ₁ ∧ ω i ∈ B then
          ((visibleCount b ϕu σ₁ ω : ℝ≥0∞))⁻¹ else 0) := fun i ↦ by
      have hm_cnt : Measurable (fun ω : Fin N → (ℝ × ℝ) × ℝ ↦ (visibleCount b ϕu σ₁ ω : ℝ≥0∞)) :=
        (measurable_from_top : Measurable fun n : ℕ ↦ (n : ℝ≥0∞)).comp hm_vc
      exact Measurable.ite
        ((hm_cap.preimage (measurable_fst.comp (measurable_pi_apply i))).inter
          (hB.preimage (measurable_pi_apply i)))
        hm_cnt.inv measurable_const
    rw [channelModelMeasure_def, Measure.prod_apply hSm]
    simp_rw [h_inner]
    have hsum_int : ∀ s : Finset (Fin N),
        (∫⁻ ω, ∑ i ∈ s, (if (ω i).1 ∈ visibleCap b ϕu σ₁ ∧ ω i ∈ B then
            ((visibleCount b ϕu σ₁ ω : ℝ≥0∞))⁻¹ else 0) ∂(nbppMeasure N b)) =
          ∑ i ∈ s, ∫⁻ ω, (if (ω i).1 ∈ visibleCap b ϕu σ₁ ∧ ω i ∈ B then
            ((visibleCount b ϕu σ₁ ω : ℝ≥0∞))⁻¹ else 0) ∂(nbppMeasure N b) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [lintegral_add_left (hm_term a), ih]
    rw [hsum_int Finset.univ]
    have h_split : ∀ i : Fin N,
        (∫⁻ ω, (if (ω i).1 ∈ visibleCap b ϕu σ₁ ∧ ω i ∈ B then
            ((visibleCount b ϕu σ₁ ω : ℝ≥0∞))⁻¹ else 0) ∂(nbppMeasure N b)) =
          μ (Prod.fst ⁻¹' visibleCap b ϕu σ₁ ∩ B) *
            ∫⁻ y : {j : Fin N // j ≠ i} → (ℝ × ℝ) × ℝ,
              ((1 + ∑ j : {j : Fin N // j ≠ i},
                (visibleCap b ϕu σ₁).indicator (1 : ℝ × ℝ → ℕ) (y j).1 : ℕ) : ℝ≥0∞)⁻¹
              ∂(Measure.pi fun _ : {j : Fin N // j ≠ i} ↦ μ) := fun i ↦ by
      have hmp := TauCeti.measurePreserving_piSplitAt (fun _ : Fin N ↦ μ) i
      let f : ((ℝ × ℝ) × ℝ) → ℝ≥0∞ := (Prod.fst ⁻¹' visibleCap b ϕu σ₁ ∩ B).indicator 1
      let g : ({j : Fin N // j ≠ i} → (ℝ × ℝ) × ℝ) → ℝ≥0∞ := fun y ↦
        ((1 + ∑ j : {j : Fin N // j ≠ i},
          (visibleCap b ϕu σ₁).indicator (1 : ℝ × ℝ → ℕ) (y j).1 : ℕ) : ℝ≥0∞)⁻¹
      have hfm : Measurable f :=
        measurable_one.indicator ((hm_cap.preimage measurable_fst).inter hB)
      have hm_g_nat : Measurable fun y : {j : Fin N // j ≠ i} → (ℝ × ℝ) × ℝ ↦
          1 + ∑ j : {j : Fin N // j ≠ i},
            (visibleCap b ϕu σ₁).indicator (1 : ℝ × ℝ → ℕ) (y j).1 :=
        measurable_const.add (Finset.measurable_sum Finset.univ fun j _ ↦
          (measurable_one.indicator hm_cap).comp (measurable_fst.comp (measurable_pi_apply j)))
      have hm_g' : Measurable g :=
        ((measurable_from_top : Measurable fun n : ℕ ↦ (n : ℝ≥0∞)).comp hm_g_nat).inv
      have h_comp : (fun ω : Fin N → (ℝ × ℝ) × ℝ ↦
          (if (ω i).1 ∈ visibleCap b ϕu σ₁ ∧ ω i ∈ B then
            ((visibleCount b ϕu σ₁ ω : ℝ≥0∞))⁻¹ else 0)) =
          fun ω ↦ f (Equiv.piSplitAt i (fun _ ↦ (ℝ × ℝ) × ℝ) ω).1 *
            g (Equiv.piSplitAt i (fun _ ↦ (ℝ × ℝ) × ℝ) ω).2 := by
        ext ω
        simp only [f, g, Equiv.piSplitAt_apply, indicator_apply, mem_inter_iff, mem_preimage,
          Pi.one_apply]
        split_ifs with h
        · rw [one_mul]; congr 2
          rw [visibleCount_apply]
          have h_sum_split := Finset.add_sum_erase Finset.univ
            (fun j : Fin N ↦ (visibleCap b ϕu σ₁).indicator (1 : ℝ × ℝ → ℕ) (ω j).1)
            (Finset.mem_univ i)
          rw [indicator_of_mem h.1, Pi.one_apply] at h_sum_split
          rw [← h_sum_split]; congr 1
          refine (Finset.sum_bij (fun (j : {j : Fin N // j ≠ i}) _ ↦ (j : Fin N))
            (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun (k : Fin N) hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
            fun j _ ↦ rfl).symm
        · rw [zero_mul]
      rw [nbppMeasure_def, h_comp,
        ← lintegral_map (f := fun p : ((ℝ × ℝ) × ℝ) × ({j : Fin N // j ≠ i} → (ℝ × ℝ) × ℝ) ↦
          f p.1 * g p.2) ((hfm.comp measurable_fst).mul (hm_g'.comp measurable_snd)) hmp.measurable,
        hmp.map_eq, lintegral_prod_mul hfm.aemeasurable hm_g'.aemeasurable]
      simp only [f, g, lintegral_indicator ((hm_cap.preimage measurable_fst).inter hB),
        Pi.one_apply, setLIntegral_one]
    simp_rw [h_split, ← Finset.mul_sum]; rfl
  ext B hB
  have hev_eq := h_key Set.univ MeasurableSet.univ
  rw [preimage_univ, inter_univ, inter_univ] at hev_eq
  rw [Measure.map_apply hm_chosen hB, ProbabilityTheory.cond_apply hm_ev, h_key B hB, hev_eq]
  have hC_ne : C ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hev_eq
    exact hev_ne hev_eq
  have hC_top : C ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ ↦ by
    have hm1 : Measure.pi (fun _ : {j : Fin N // j ≠ i} ↦ μ) Set.univ = 1 := measure_univ
    have hlt : ∫⁻ y : {j : Fin N // j ≠ i} → (ℝ × ℝ) × ℝ,
        ((1 + ∑ j : {j : Fin N // j ≠ i},
          (visibleCap b ϕu σ₁).indicator (1 : ℝ × ℝ → ℕ) (y j).1 : ℕ) : ℝ≥0∞)⁻¹
        ∂(Measure.pi fun _ : {j : Fin N // j ≠ i} ↦ μ) < ⊤ := by
      refine (lintegral_mono fun _ ↦ ENNReal.inv_le_one.mpr (by norm_cast; omega)).trans_lt ?_
      rw [lintegral_one, hm1]; exact ENNReal.one_lt_top
    exact hlt.ne
  rw [visibleSatMeasure_def, ProbabilityTheory.cond_apply (hm_cap.preimage measurable_fst),
    ENNReal.mul_inv (Or.inr hC_top) (Or.inr hC_ne), mul_assoc, mul_comm C⁻¹, ← mul_assoc,
    mul_assoc, mul_assoc _ C, ENNReal.mul_inv_cancel hC_ne hC_top, mul_one, mul_comm]

/-! ### LTV satellite channel model (`Definition 2`, `\label{def:ch_model}`) -/

/-- Random LTV spreading functional `\mathsf{S}` (`main.tex:484`) paired with a 2D Schwartz
test function `φ ∈ 𝓢(ℝ × ℝ, ℂ)`: vanishes off `hasVisibleSatEvent`, and on
`hasVisibleSatEvent` evaluates
`\sqrt{\tilde{G}} e^{-2\pi i \tilde{V}} \varphi(\tilde{T}, \tilde{V})` at `chosenSatellite`. -/
noncomputable def spreadingFunctional (r R c v : ℝ) (N : ℕ) (b ϕu σ₁ : ℝ)
    (s : (Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)) (φ : 𝓢(ℝ × ℝ, ℂ)) : ℂ :=
  (hasVisibleSatEvent N b ϕu σ₁).indicator (fun s ↦
    let ω := chosenSatellite b ϕu σ₁ s
    (√(visibleGainRV r R ϕu ω) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (visibleDopplerRV r R v b ϕu ω : ℂ)) *
      φ (visibleDelayRV r R c ϕu ω, visibleDopplerRV r R v b ϕu ω)) s

theorem spreadingFunctional_def (r R c v : ℝ) (N : ℕ) (b ϕu σ₁ : ℝ)
    (s : (Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)) (φ : 𝓢(ℝ × ℝ, ℂ)) :
    spreadingFunctional r R c v N b ϕu σ₁ s φ =
      (hasVisibleSatEvent N b ϕu σ₁).indicator (fun s ↦
        let ω := chosenSatellite b ϕu σ₁ s
        (√(visibleGainRV r R ϕu ω) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (visibleDopplerRV r R v b ϕu ω : ℂ)) *
          φ (visibleDelayRV r R c ϕu ω, visibleDopplerRV r R v b ϕu ω)) s := by rfl

/-- Time-domain LTV channel input-output operator `(H x)(t)` (`Definition 2`, `main.tex:480-485`)
corresponding to the random spreading function `\mathsf{S}(\tau, \nu)`: sends waveform `x` at
time `t` to `\sqrt{\tilde{G}} e^{2\pi i \tilde{V}(t - 1)} x(t - \tilde{T})` when a visible
satellite is active and `0` otherwise. -/
noncomputable def ltvChannelOp (r R c v : ℝ) (N : ℕ) (b ϕu σ₁ : ℝ)
    (s : (Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)) (x : ℝ → ℂ) (t : ℝ) : ℂ :=
  (hasVisibleSatEvent N b ϕu σ₁).indicator (fun s ↦
    let ω := chosenSatellite b ϕu σ₁ s
    (√(visibleGainRV r R ϕu ω) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (visibleDopplerRV r R v b ϕu ω : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (visibleDopplerRV r R v b ϕu ω : ℂ) * (t : ℂ)) *
      x (t - visibleDelayRV r R c ϕu ω)) s

theorem ltvChannelOp_def (r R c v : ℝ) (N : ℕ) (b ϕu σ₁ : ℝ)
    (s : (Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)) (x : ℝ → ℂ) (t : ℝ) :
    ltvChannelOp r R c v N b ϕu σ₁ s x t =
      (hasVisibleSatEvent N b ϕu σ₁).indicator (fun s ↦
        let ω := chosenSatellite b ϕu σ₁ s
        (√(visibleGainRV r R ϕu ω) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (visibleDopplerRV r R v b ϕu ω : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (visibleDopplerRV r R v b ϕu ω : ℂ) * (t : ℂ)) *
          x (t - visibleDelayRV r R c ϕu ω)) s := by rfl

/-- On any Schwartz kernel `φ` matching `exp(2π i ν t) x(t - τ)` at the active
`(visibleDelayRV, visibleDopplerRV)` point, `ltvChannelOp` coincides with `spreadingFunctional`. -/
theorem ltvChannelOp_eq_of_mem {r R c v : ℝ} {N : ℕ} {b ϕu σ₁ : ℝ}
    {s : (Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)} {x : ℝ → ℂ} {t : ℝ}
    {φ : 𝓢(ℝ × ℝ, ℂ)}
    (hφ : ∀ τ ν,
      s ∈ hasVisibleSatEvent N b ϕu σ₁ →
      τ = visibleDelayRV r R c ϕu (chosenSatellite b ϕu σ₁ s) →
      ν = visibleDopplerRV r R v b ϕu (chosenSatellite b ϕu σ₁ s) →
      φ (τ, ν) = Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * (t : ℂ)) * x (t - τ)) :
    ltvChannelOp r R c v N b ϕu σ₁ s x t = spreadingFunctional r R c v N b ϕu σ₁ s φ := by
  classical
  rw [ltvChannelOp_def, spreadingFunctional_def, Set.indicator_apply, Set.indicator_apply]
  split_ifs with hs
  · dsimp only
    rw [hφ _ _ hs rfl rfl]
    ring
  · rfl

end Papers.arxiv_2507_20255
