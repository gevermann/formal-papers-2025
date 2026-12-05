module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, T. Kucherenko, A. Quas,
   "Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts",
   arXiv:2504.20881, https://arxiv.org/abs/2504.20881v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20881.OneDimSubshiftPins

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

/-!
# Superpin Tiling, Potential Bounds, and Binary-Expansion Pattern Counting

This module develops the superpin tiling `SuperpinTile` of the pin-sequence space `PinSpace`,
establishes its measurability, pairwise disjointness, and almost-sure coverage for shift-invariant
lifts of measures giving zero weight to `twoSidedOfOneSidedSubshift X0p`, and proves the tile-level
potential upper bound and binary-expansion pattern count used in Section 5.2 of
Chazottes--Kucherenko--Quas (`arXiv:2504.20881`).

## Source correspondence

* Section 5.2, superpin induced system, eq. (`eq:phi+_estimate`), and the binary-expansion
  cylinder-counting estimate in the proof of Theorem 5.3 (`thm:super-pins`) of `arXiv:2504.20881`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift Dynamics
open scoped Topology ENNReal NNReal BigOperators

namespace Papers.arxiv_2504_20881

/-! ### 1. Superpins, Tile Disjointness, and Almost-Sure Coverage -/

section SuperpinTiling

variable {A : Type*}

/-- `z : (Fin 1 → ℤ) → Bool` has a pin at `k` (`z (intToInt1 k) = true`). -/
def IsPin (z : (Fin 1 → ℤ) → Bool) (k : ℤ) : Prop := z (intToInt1 k) = true

lemma isPin_def (z : (Fin 1 → ℤ) → Bool) (k : ℤ) :
    IsPin z k = (z (intToInt1 k) = true) := by rfl

/-- `z` has a pin at `0` followed by its next pin at `g ≥ 1`. -/
def HasNextPinGap (z : (Fin 1 → ℤ) → Bool) (g : ℕ) : Prop :=
  1 ≤ g ∧ z (intToInt1 0) = true ∧
    (∀ k : ℕ, 1 ≤ k → k < g → z (intToInt1 (k : ℤ)) = false) ∧
    z (intToInt1 (g : ℤ)) = true

/-- `z` has a pin at `0` preceded by its previous pin at `-g` (`g ≥ 1`). -/
def HasPrevPinGap (z : (Fin 1 → ℤ) → Bool) (g : ℕ) : Prop :=
  1 ≤ g ∧ z (intToInt1 0) = true ∧
    (∀ k : ℕ, 1 ≤ k → k < g → z (intToInt1 (-(k : ℤ))) = false) ∧
    z (intToInt1 (-(g : ℤ))) = true

/-- `0` is a **superpin** of `z`: there is a pin at `0`, a next pin at `g_next ≥ 1`, a previous
pin at `-g_prev` (`g_prev ≥ 1`), and `g_next ≤ g_prev`. -/
def IsSuperpinAtZero (z : (Fin 1 → ℤ) → Bool) : Prop :=
  ∃ g_next g_prev : ℕ, HasNextPinGap z g_next ∧ HasPrevPinGap z g_prev ∧ g_next ≤ g_prev

/-- Tile anchor set `SuperpinTile X0p i`: configurations `p ∈ PinSpace X0p` such that `0` is a
superpin, `i + 1` is a superpin, and no `1 ≤ k < i + 1` is a superpin. -/
def SuperpinTile [TopologicalSpace A] (X0p : Subshift A ℕ) (i : ℕ) :
    Set ((Fin 1 → ℤ) → A × Bool) :=
  {p | p ∈ PinSpace X0p ∧
    IsSuperpinAtZero (pinSnd p) ∧
    (∀ k : ℕ, 1 ≤ k → k < i + 1 → ¬ IsSuperpinAtZero (pinSnd (shift (intToInt1 (k : ℤ)) p))) ∧
    IsSuperpinAtZero (pinSnd (shift (intToInt1 ((i + 1 : ℕ) : ℤ)) p))}

lemma measurableSet_isSuperpinAtZero [MeasurableSpace A] :
    MeasurableSet {p : (Fin 1 → ℤ) → A × Bool | IsSuperpinAtZero (pinSnd p)} := by
  have hpt : ∀ (k : ℤ) (b : Bool),
      MeasurableSet {p : (Fin 1 → ℤ) → A × Bool | (p (intToInt1 k)).2 = b} := fun k b ↦
    (measurable_snd.comp (measurable_pi_apply (intToInt1 k)))
      (MeasurableSet.of_discrete (s := {b}))
  have hnext : ∀ g : ℕ, MeasurableSet {p : (Fin 1 → ℤ) → A × Bool | HasNextPinGap (pinSnd p) g} :=
    fun g ↦ by
      by_cases hg : 1 ≤ g
      · have heq : {p : (Fin 1 → ℤ) → A × Bool | HasNextPinGap (pinSnd p) g} =
            {p | (p (intToInt1 0)).2 = true} ∩
            (⋂ k ∈ Finset.Ico 1 g, {p | (p (intToInt1 (k : ℤ))).2 = false}) ∩
            {p | (p (intToInt1 (g : ℤ))).2 = true} := by
          ext p
          simp only [HasNextPinGap, pinSnd_apply, hg, true_and, Set.mem_ofPred, Set.mem_inter_iff,
            Set.mem_iInter, Finset.mem_Ico]
          tauto
        rw [heq]
        exact ((hpt 0 true).inter
          (Finset.measurableSet_biInter (Finset.Ico 1 g) fun k _ ↦ hpt (k : ℤ) false)).inter
          (hpt (g : ℤ) true)
      · have : {p : (Fin 1 → ℤ) → A × Bool | HasNextPinGap (pinSnd p) g} = ∅ := by
          ext p; simp [HasNextPinGap, hg]
        rw [this]; exact MeasurableSet.empty
  have hprev : ∀ g : ℕ, MeasurableSet {p : (Fin 1 → ℤ) → A × Bool | HasPrevPinGap (pinSnd p) g} :=
    fun g ↦ by
      by_cases hg : 1 ≤ g
      · have heq : {p : (Fin 1 → ℤ) → A × Bool | HasPrevPinGap (pinSnd p) g} =
            {p | (p (intToInt1 0)).2 = true} ∩
            (⋂ k ∈ Finset.Ico 1 g, {p | (p (intToInt1 (-(k : ℤ)))).2 = false}) ∩
            {p | (p (intToInt1 (-(g : ℤ)))).2 = true} := by
          ext p
          simp only [HasPrevPinGap, pinSnd_apply, hg, true_and, Set.mem_ofPred, Set.mem_inter_iff,
            Set.mem_iInter, Finset.mem_Ico]
          tauto
        rw [heq]
        exact ((hpt 0 true).inter
          (Finset.measurableSet_biInter (Finset.Ico 1 g) fun k _ ↦ hpt (-(k : ℤ)) false)).inter
          (hpt (-(g : ℤ)) true)
      · have : {p : (Fin 1 → ℤ) → A × Bool | HasPrevPinGap (pinSnd p) g} = ∅ := by
          ext p; simp [HasPrevPinGap, hg]
        rw [this]; exact MeasurableSet.empty
  have heq : {p : (Fin 1 → ℤ) → A × Bool | IsSuperpinAtZero (pinSnd p)} =
      ⋃ g_next : ℕ, ⋃ g_prev : ℕ,
        if g_next ≤ g_prev then
          {p | HasNextPinGap (pinSnd p) g_next} ∩ {p | HasPrevPinGap (pinSnd p) g_prev}
        else ∅ := by
    ext p; simp only [Set.mem_ofPred, IsSuperpinAtZero, Set.mem_iUnion]
    constructor
    · rintro ⟨gn, gp, h1, h2, hle⟩; exact ⟨gn, gp, by simp [hle, h1, h2]⟩
    · rintro ⟨gn, gp, h⟩
      by_cases hle : gn ≤ gp
      · simp only [hle, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred] at h
        exact ⟨gn, gp, h.1, h.2, hle⟩
      · simp [hle] at h
  rw [heq]
  refine MeasurableSet.iUnion fun gn ↦ MeasurableSet.iUnion fun gp ↦ ?_
  split_ifs
  · exact (hnext gn).inter (hprev gp)
  · exact MeasurableSet.empty

lemma measurableSet_superpinTile [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] (X0p : Subshift A ℕ) (i : ℕ) :
    MeasurableSet (SuperpinTile X0p i) := by
  let S : Set ((Fin 1 → ℤ) → A × Bool) := {p | IsSuperpinAtZero (pinSnd p)}
  have hS : MeasurableSet S := measurableSet_isSuperpinAtZero
  have heq : SuperpinTile X0p i =
      PinSpace X0p ∩ S ∩
        (⋂ k ∈ Finset.Ico 1 (i + 1), shift (intToInt1 (k : ℤ)) ⁻¹' Sᶜ) ∩
        shift (intToInt1 ((i + 1 : ℕ) : ℤ)) ⁻¹' S := by
    ext p
    simp only [SuperpinTile, S, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico,
      Set.mem_preimage, Set.mem_compl_iff]
    tauto
  rw [heq]
  exact (((measurableSet_pinSpace X0p).inter hS).inter
    (Finset.measurableSet_biInter (Finset.Ico 1 (i + 1)) fun k _ ↦
      (measurable_zdShift _) hS.compl)).inter
    ((measurable_zdShift _) hS)

/-- Disjointness of shifted superpin tiles. -/
lemma superpinTile_disjoint [TopologicalSpace A] (X0p : Subshift A ℕ) :
    ∀ i₁ i₂ (v₁ : ergBox 1 (i₁ + 1)) (v₂ : ergBox 1 (i₂ + 1)),
      (i₁, v₁.1) ≠ (i₂, v₂.1) →
      Disjoint (shift (-v₁.1) ⁻¹' SuperpinTile X0p i₁)
        (shift (-v₂.1) ⁻¹' SuperpinTile X0p i₂) := by
  intro i₁ i₂ v₁ v₂ hne
  refine Set.disjoint_left.mpr fun p h₁ h₂ ↦ hne ?_
  have hv₁ := (mem_ergBox.mp v₁.2) 0
  have hv₂ := (mem_ergBox.mp v₂.2) 0
  have hv₁_eq : -v₁.1 = intToInt1 (-v₁.1 0) := by ext j; fin_cases j; simp [intToInt1_apply]
  have hv₂_eq : -v₂.1 = intToInt1 (-v₂.1 0) := by ext j; fin_cases j; simp [intToInt1_apply]
  rw [Set.mem_preimage, hv₁_eq] at h₁
  rw [Set.mem_preimage, hv₂_eq] at h₂
  have ha_eq : v₁.1 0 = v₂.1 0 := by
    by_contra hne0
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have hr1 : 1 ≤ (v₂.1 0 - v₁.1 0).toNat := by omega
      have hr2 : (v₂.1 0 - v₁.1 0).toNat < i₂ + 1 := by omega
      have hnot := h₂.2.2.1 _ hr1 hr2
      rw [shift_int1_add, show (((v₂.1 0 - v₁.1 0).toNat : ℕ) : ℤ) + (-v₂.1 0) =
        -v₁.1 0 by omega] at hnot
      exact hnot h₁.2.1
    · have hr1 : 1 ≤ (v₁.1 0 - v₂.1 0).toNat := by omega
      have hr2 : (v₁.1 0 - v₂.1 0).toNat < i₁ + 1 := by omega
      have hnot := h₁.2.2.1 _ hr1 hr2
      rw [shift_int1_add, show (((v₁.1 0 - v₂.1 0).toNat : ℕ) : ℤ) + (-v₁.1 0) =
        -v₂.1 0 by omega] at hnot
      exact hnot h₂.2.1
  have hv_eq : v₁.1 = v₂.1 := by ext j; fin_cases j; exact ha_eq
  have hi_eq : i₁ = i₂ := by
    by_contra hnei
    rcases lt_or_gt_of_ne hnei with hlt | hgt
    · have hnot := h₂.2.2.1 (i₁ + 1) (Nat.succ_pos i₁) (by omega)
      rw [shift_int1_add, ← ha_eq] at hnot
      have hmem := h₁.2.2.2; rw [shift_int1_add] at hmem
      exact hnot hmem
    · have hnot := h₁.2.2.1 (i₂ + 1) (Nat.succ_pos i₂) (by omega)
      rw [shift_int1_add, ha_eq] at hnot
      have hmem := h₂.2.2.2; rw [shift_int1_add] at hmem
      exact hnot hmem
  exact Prod.ext hi_eq hv_eq

/-- Almost-sure coverage by shifted superpin tiles for any shift-invariant `ρ` on `PinSpace X0p`
whose first marginal gives measure `0` to `twoSidedOfOneSidedSubshift X0p`. -/
theorem superpinTile_ae_cover [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {X0p : Subshift A ℕ}
    {ρ : Measure ((Fin 1 → ℤ) → A × Bool)} [IsProbabilityMeasure ρ]
    (hinv : IsZdShiftInvariant ρ)
    (hpin : ρ (PinSpace X0p)ᶜ = 0)
    (hμX0 : (ρ.map pinFst) (twoSidedOfOneSidedSubshift X0p).carrier = 0) :
    ρ (⋃ i : ℕ, ⋃ v ∈ ergBox 1 (i + 1), shift (-v) ⁻¹' SuperpinTile X0p i)ᶜ = 0 := by
  classical
  let X₀ := twoSidedOfOneSidedSubshift X0p
  have hmp : ∀ v : Fin 1 → ℤ, MeasurePreserving (shift (A := A × Bool) v) ρ ρ :=
    isZdShiftInvariant_iff.mp hinv
  let T1 : ((Fin 1 → ℤ) → A × Bool) → ((Fin 1 → ℤ) → A × Bool) := shift (intToInt1 1)
  let Tm1 : ((Fin 1 → ℤ) → A × Bool) → ((Fin 1 → ℤ) → A × Bool) := shift (intToInt1 (-1))
  have hT1_iter : ∀ n : ℕ, T1^[n] = shift (intToInt1 (n : ℤ)) := fun n ↦ by
    induction n with
    | zero =>
      funext p; ext v : 1; simp only [Function.iterate_zero, id_eq, shift_apply]
      congr 1; ext j; fin_cases j; simp [intToInt1_apply]
    | succ n ih =>
      funext p
      rw [Function.iterate_succ_apply', ih]
      change shift (intToInt1 1) (shift (intToInt1 (n : ℤ)) p) = _
      rw [shift_int1_add]; congr 2; omega
  have hTm1_iter : ∀ n : ℕ, Tm1^[n] = shift (intToInt1 (-(n : ℤ))) := fun n ↦ by
    induction n with
    | zero =>
      funext p; ext v : 1; simp only [Function.iterate_zero, id_eq, shift_apply]
      congr 1; ext j; fin_cases j; simp [intToInt1_apply]
    | succ n ih =>
      funext p
      rw [Function.iterate_succ_apply', ih]
      change shift (intToInt1 (-1)) (shift (intToInt1 (-(n : ℤ))) p) = _
      rw [shift_int1_add]; congr 2; omega
  -- Measure-zero sets from Poincaré recurrence
  let Ag : ℕ → Set ((Fin 1 → ℤ) → A × Bool) := fun g ↦ {p | HasNextPinGap (pinSnd p) g}
  have hAg_meas : ∀ g, MeasurableSet (Ag g) := fun g ↦ by
    by_cases hg : 1 ≤ g
    · have heq : Ag g = {p | (p (intToInt1 0)).2 = true} ∩
          (⋂ k ∈ Finset.Ico 1 g, {p | (p (intToInt1 (k : ℤ))).2 = false}) ∩
          {p | (p (intToInt1 (g : ℤ))).2 = true} := by
        ext p
        simp only [Ag, HasNextPinGap, pinSnd_apply, hg, true_and, Set.mem_ofPred, Set.mem_inter_iff,
          Set.mem_iInter, Finset.mem_Ico]
        tauto
      rw [heq]
      have hpt : ∀ (k : ℤ) (b : Bool),
          MeasurableSet {p : (Fin 1 → ℤ) → A × Bool | (p (intToInt1 k)).2 = b} := fun k b ↦
        (measurable_snd.comp (measurable_pi_apply (intToInt1 k)))
          (MeasurableSet.of_discrete (s := {b}))
      exact ((hpt 0 true).inter
        (Finset.measurableSet_biInter (Finset.Ico 1 g) fun k _ ↦ hpt (k : ℤ) false)).inter
        (hpt (g : ℤ) true)
    · have : Ag g = ∅ := by ext p; simp [Ag, HasNextPinGap, hg]
      rw [this]; exact MeasurableSet.empty
  let Nfwd_g : ℕ → Set ((Fin 1 → ℤ) → A × Bool) := fun g ↦
    Ag g \ ⋃ m : ℕ, T1^[m + 1] ⁻¹' Ag g
  let E_bad : Set ((Fin 1 → ℤ) → A × Bool) := pinFst ⁻¹' (oneSidedProj ⁻¹' X0p.carrierᶜ)
  have hEbad_meas : MeasurableSet E_bad :=
    measurable_pinFst (measurable_oneSidedProj X0p.isClosed.measurableSet.compl)
  let Nfwd_bad : Set ((Fin 1 → ℤ) → A × Bool) := E_bad \ ⋃ m : ℕ, T1^[m + 1] ⁻¹' E_bad
  let E_bad_L : ℕ → Set ((Fin 1 → ℤ) → A × Bool) := fun L ↦
    {p | (fun i : Fin (L + 1) ↦ (p (intToInt1 (i.1 : ℤ))).1) ∉ oneSidedWords X0p.carrier (L + 1)}
  have hEbadL_meas : ∀ L, MeasurableSet (E_bad_L L) := fun L ↦ by
    let proj : ((Fin 1 → ℤ) → A × Bool) → (Fin (L + 1) → A) :=
      fun p i ↦ (p (intToInt1 (i.1 : ℤ))).1
    have hproj : Measurable proj :=
      Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply _)
    exact hproj (isOpen_discrete (oneSidedWords X0p.carrier (L + 1))ᶜ).measurableSet
  let Nbwd_badL : ℕ → Set ((Fin 1 → ℤ) → A × Bool) := fun L ↦
    E_bad_L L \ ⋃ m : ℕ, Tm1^[m + 1] ⁻¹' E_bad_L L
  have hnull_Ag_fwd : ∀ g, ρ (Nfwd_g g) = 0 := fun g ↦
    poincare_null (hmp (intToInt1 1)) (hAg_meas g)
  have hnull_bad_fwd : ρ Nfwd_bad = 0 := poincare_null (hmp (intToInt1 1)) hEbad_meas
  have hnull_badL_bwd : ∀ L, ρ (Nbwd_badL L) = 0 := fun L ↦
    poincare_null (hmp (intToInt1 (-1))) (hEbadL_meas L)
  have hpreX0_null : ρ (pinFst ⁻¹' X₀.carrier) = 0 := by
    rwa [Measure.map_apply measurable_pinFst X₀.isClosed.measurableSet] at hμX0
  let Nall : Set ((Fin 1 → ℤ) → A × Bool) :=
    (PinSpace X0p)ᶜ ∪ (pinFst ⁻¹' X₀.carrier) ∪
    (⋃ k : ℤ, shift (intToInt1 k) ⁻¹' Nfwd_bad) ∪
    (⋃ L : ℕ, ⋃ k : ℤ, shift (intToInt1 k) ⁻¹' Nbwd_badL L) ∪
    (⋃ g : ℕ, ⋃ k : ℤ, shift (intToInt1 k) ⁻¹' Nfwd_g g)
  have hNall_null : ρ Nall = 0 := by
    have hNfwd_bad_meas : MeasurableSet Nfwd_bad :=
      hEbad_meas.diff (MeasurableSet.iUnion fun m ↦ by
        rw [hT1_iter]; exact (measurable_zdShift _) hEbad_meas)
    have hNbwd_badL_meas : ∀ L, MeasurableSet (Nbwd_badL L) := fun L ↦
      (hEbadL_meas L).diff (MeasurableSet.iUnion fun m ↦ by
        rw [hTm1_iter]; exact (measurable_zdShift _) (hEbadL_meas L))
    have hNfwd_g_meas : ∀ g, MeasurableSet (Nfwd_g g) := fun g ↦
      (hAg_meas g).diff (MeasurableSet.iUnion fun m ↦ by
        rw [hT1_iter]; exact (measurable_zdShift _) (hAg_meas g))
    refine measure_union_null (measure_union_null (measure_union_null
      (measure_union_null hpin hpreX0_null) ?_) ?_) ?_
    · exact measure_iUnion_null fun k ↦ by
        rw [(hmp (intToInt1 k)).measure_preimage hNfwd_bad_meas.nullMeasurableSet, hnull_bad_fwd]
    · exact measure_iUnion_null fun L ↦ measure_iUnion_null fun k ↦ by
        rw [(hmp (intToInt1 k)).measure_preimage (hNbwd_badL_meas L).nullMeasurableSet,
          hnull_badL_bwd L]
    · exact measure_iUnion_null fun g ↦ measure_iUnion_null fun k ↦ by
        rw [(hmp (intToInt1 k)).measure_preimage (hNfwd_g_meas g).nullMeasurableSet, hnull_Ag_fwd g]
  refine measure_mono_null (fun p hp ↦ by_contra fun hpN ↦ hp ?_) hNall_null
  have hp_pin : p ∈ PinSpace X0p := by_contra fun h ↦ hpN (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have hp_notX0 : pinFst p ∉ X₀.carrier := fun h ↦ hpN (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hbad_fwd : ∀ k : ℤ, shift (intToInt1 k) p ∉ Nfwd_bad := fun k h ↦
    hpN (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, h⟩))))
  have hbadL_bwd : ∀ (L : ℕ) (k : ℤ), shift (intToInt1 k) p ∉ Nbwd_badL L := fun L k h ↦
    hpN (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨L, Set.mem_iUnion.mpr ⟨k, h⟩⟩)))
  have hAg_fwd : ∀ (g : ℕ) (k : ℤ), shift (intToInt1 k) p ∉ Nfwd_g g := fun g k h ↦
    hpN (Or.inr (Set.mem_iUnion.mpr ⟨g, Set.mem_iUnion.mpr ⟨k, h⟩⟩))
  have hshift_pt : ∀ (s t : ℤ),
      shift (intToInt1 s) p (intToInt1 t) = p (intToInt1 (s + t)) := fun s t ↦ by
    simp only [shift_apply, intToInt1_add]
  -- Step 1: `p` has infinitely many pins in both `+∞` and `-∞`
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, shift (intToInt1 k₀) p ∈ E_bad := by
    by_contra hall; push Not at hall
    exact hp_notX0 (mem_twoSidedOfOneSidedSubshift_iff.mpr fun k ↦ by
      have := hall k; simpa [E_bad, pinFst_shift] using this)
  have hbad_far_fwd : ∀ M : ℤ, ∃ k : ℤ, M ≤ k ∧ shift (intToInt1 k) p ∈ E_bad := fun M ↦ by
    have hstep : ∀ n : ℕ, ∃ k : ℤ, k₀ + (n : ℤ) ≤ k ∧ shift (intToInt1 k) p ∈ E_bad := fun n ↦ by
      induction n with
      | zero => exact ⟨k₀, by omega, hk₀⟩
      | succ n ih =>
        obtain ⟨k, hk, hkE⟩ := ih
        have hret : shift (intToInt1 k) p ∈ ⋃ m : ℕ, T1^[m + 1] ⁻¹' E_bad :=
          by_contra fun hnot ↦ hbad_fwd k ⟨hkE, hnot⟩
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hret
        rw [Set.mem_preimage, hT1_iter, shift_int1_add] at hm
        exact ⟨((m + 1 : ℕ) : ℤ) + k, by omega, hm⟩
    obtain ⟨k, hk, hkE⟩ := hstep (M - k₀).toNat
    exact ⟨k, by omega, hkE⟩
  have hpin_fwd : ∀ M : ℤ, ∃ t : ℤ, M < t ∧ (p (intToInt1 t)).2 = true := fun M ↦ by
    obtain ⟨k, hk, hkE⟩ := hbad_far_fwd (M + 1)
    have hnot_mem : oneSidedProj (shift (intToInt1 k) (pinFst p)) ∉ X0p.carrier := by
      simpa [E_bad, pinFst_shift] using hkE
    obtain ⟨L, hL⟩ := exists_prefix_not_mem_oneSidedWords hnot_mem
    by_contra hno; push Not at hno
    have hfalse : ∀ t : ℤ, k - 1 < t → t ≤ k + (L : ℤ) → (p (intToInt1 t)).2 = false :=
      fun t ht1 _ ↦ Bool.eq_false_iff.mpr (hno t (by omega))
    have hw := (mem_pinSpace_iff.mp hp_pin).1 (k - 1) (k + (L : ℤ)) (by omega) hfalse
    obtain ⟨y, hyX, hyw⟩ := mem_oneSidedWords.mp hw
    apply hL
    refine mem_oneSidedWords.mpr ⟨shift 1 y, X0p.mapsTo 1 hyX, fun i ↦ ?_⟩
    have hi := hyw ⟨i.1 + 1, by omega⟩
    simp only [shift_apply, oneSidedProj_apply, pinFst_apply] at hi ⊢
    rw [Nat.add_comm 1 i.1, hi, natToInt1_eq_intToInt1, intToInt1_add]
    exact congrArg (fun z ↦ (p (intToInt1 z)).1) (by omega)
  have hpin_bwd : ∀ M : ℤ, ∃ t : ℤ, t < M ∧ (p (intToInt1 t)).2 = true := fun M ↦ by
    have hnot_mem0 : oneSidedProj (shift (intToInt1 k₀) (pinFst p)) ∉ X0p.carrier := by
      simpa [E_bad, pinFst_shift] using hk₀
    obtain ⟨L₀, hL₀⟩ := exists_prefix_not_mem_oneSidedWords hnot_mem0
    have hk₀L : shift (intToInt1 k₀) p ∈ E_bad_L L₀ := fun hmem ↦ hL₀ <| by
      obtain ⟨y, hyX, hyw⟩ := mem_oneSidedWords.mp hmem
      refine mem_oneSidedWords.mpr ⟨y, hyX, fun i ↦ ?_⟩
      have hi := hyw i
      simp only [oneSidedProj_apply, shift_apply, pinFst_apply] at hi ⊢
      rw [hi, natToInt1_eq_intToInt1]
    have hstep : ∀ n : ℕ, ∃ k : ℤ, k ≤ k₀ - (n : ℤ) ∧ shift (intToInt1 k) p ∈ E_bad_L L₀ :=
      fun n ↦ by
        induction n with
        | zero => exact ⟨k₀, by omega, hk₀L⟩
        | succ n ih =>
          obtain ⟨k, hk, hkE⟩ := ih
          have hret : shift (intToInt1 k) p ∈ ⋃ m : ℕ, Tm1^[m + 1] ⁻¹' E_bad_L L₀ :=
            by_contra fun hnot ↦ hbadL_bwd L₀ k ⟨hkE, hnot⟩
          obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hret
          rw [Set.mem_preimage, hTm1_iter, shift_int1_add] at hm
          exact ⟨-((m + 1 : ℕ) : ℤ) + k, by omega, hm⟩
    obtain ⟨k, hk, hkE⟩ := hstep (k₀ - (M - (L₀ : ℤ) - 2)).toNat
    by_contra hno; push Not at hno
    have hfalse : ∀ t : ℤ, k - 1 < t → t ≤ k + (L₀ : ℤ) → (p (intToInt1 t)).2 = false :=
      fun t _ ht2 ↦ Bool.eq_false_iff.mpr (hno t (by omega))
    have hw := (mem_pinSpace_iff.mp hp_pin).1 (k - 1) (k + (L₀ : ℤ)) (by omega) hfalse
    obtain ⟨y, hyX, hyw⟩ := mem_oneSidedWords.mp hw
    apply hkE
    refine mem_oneSidedWords.mpr ⟨shift 1 y, X0p.mapsTo 1 hyX, fun i ↦ ?_⟩
    have hi := hyw ⟨i.1 + 1, by omega⟩
    simp only [shift_apply] at hi ⊢
    rw [Nat.add_comm 1 i.1, hi, intToInt1_add]
    exact congrArg (fun z ↦ (p (intToInt1 z)).1) (by omega)
  -- Helper lemmas for next and previous pin gaps at any pin `s : ℤ`
  have hex_next : ∀ s : ℤ, (p (intToInt1 s)).2 = true →
      ∃ g : ℕ, HasNextPinGap (pinSnd (shift (intToInt1 s) p)) g := fun s hs ↦ by
    let S : Set ℕ := {n : ℕ | 1 ≤ n ∧ (p (intToInt1 (s + (n : ℤ)))).2 = true}
    obtain ⟨t, ht, htp⟩ := hpin_fwd s
    have hne : S.Nonempty :=
      ⟨(t - s).toNat, by omega, by rwa [show s + ((t - s).toNat : ℤ) = t by omega]⟩
    have hmem := Nat.sInf_mem hne
    refine ⟨sInf S, hmem.1, ?_, fun k hk1 hkg ↦ ?_, ?_⟩
    · simpa [pinSnd_apply, shift_apply, intToInt1_add] using hs
    · rw [pinSnd_apply, hshift_pt]
      exact Bool.eq_false_iff.mpr fun ht' ↦ by
        have := Nat.sInf_le (show k ∈ S from ⟨hk1, ht'⟩); omega
    · simpa [pinSnd_apply, shift_apply, intToInt1_add] using hmem.2
  have hex_prev : ∀ s : ℤ, (p (intToInt1 s)).2 = true →
      ∃ g : ℕ, HasPrevPinGap (pinSnd (shift (intToInt1 s) p)) g := fun s hs ↦ by
    let S : Set ℕ := {n : ℕ | 1 ≤ n ∧ (p (intToInt1 (s - (n : ℤ)))).2 = true}
    obtain ⟨t, ht, htp⟩ := hpin_bwd s
    have hne : S.Nonempty :=
      ⟨(s - t).toNat, by omega, by rwa [show s - ((s - t).toNat : ℤ) = t by omega]⟩
    have hmem := Nat.sInf_mem hne
    refine ⟨sInf S, hmem.1, ?_, fun k hk1 hkg ↦ ?_, ?_⟩
    · simpa [pinSnd_apply, shift_apply, intToInt1_add] using hs
    · rw [pinSnd_apply, hshift_pt, show s + -(k : ℤ) = s - (k : ℤ) by ring]
      exact Bool.eq_false_iff.mpr fun ht' ↦ by
        have := Nat.sInf_le (show k ∈ S from ⟨hk1, ht'⟩); omega
    · simpa [pinSnd_apply, shift_apply, intToInt1_add, sub_eq_add_neg] using hmem.2
  have hnext_uniq : ∀ (s : ℤ) (g₁ g₂ : ℕ),
      HasNextPinGap (pinSnd (shift (intToInt1 s) p)) g₁ →
      HasNextPinGap (pinSnd (shift (intToInt1 s) p)) g₂ → g₁ = g₂ := fun s g₁ g₂ h₁ h₂ ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd h₁.2.2.2 (by rw [h₂.2.2.1 g₁ h₁.1 hlt]; decide)
    · exact absurd h₂.2.2.2 (by rw [h₁.2.2.1 g₂ h₂.1 hgt]; decide)
  -- Step 2(a): Existence of a superpin `> 0`
  have hex_sp_pos : ∃ w : ℤ, 0 < w ∧ IsSuperpinAtZero (pinSnd (shift (intToInt1 w) p)) := by
    obtain ⟨t₀, ht₀_pos, ht₀_pin⟩ := hpin_fwd 0
    obtain ⟨g₀, hg₀⟩ := hex_next t₀ ht₀_pin
    have hret : shift (intToInt1 t₀) p ∈ ⋃ m : ℕ, T1^[m + 1] ⁻¹' Ag g₀ :=
      by_contra fun hnot ↦ hAg_fwd g₀ t₀ ⟨hg₀, hnot⟩
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hret
    rw [Set.mem_preimage, hT1_iter, shift_int1_add] at hm
    set t' : ℤ := ((m + 1 : ℕ) : ℤ) + t₀
    have ht'_pin : (p (intToInt1 t')).2 = true := by
      simpa [pinSnd_apply, shift_apply, intToInt1_add] using hm.2.1
    have hstep : ∀ (n : ℕ) (s : ℤ) (g : ℕ), t₀ ≤ s → s < t' → (t' - s).toNat ≤ n →
        g₀ ≤ g → HasNextPinGap (pinSnd (shift (intToInt1 s) p)) g →
        ∃ w : ℤ, 0 < w ∧ IsSuperpinAtZero (pinSnd (shift (intToInt1 w) p)) := fun n ↦ by
      induction n with
      | zero => intro s _ _ hlt hn; omega
      | succ n ih =>
        intro s g hs0 hslt hn hg_ge hsg
        let s₁ : ℤ := s + (g : ℤ)
        have hs₁_le : s₁ ≤ t' := by
          by_contra hgt
          have hbad := hsg.2.2.1 (t' - s).toNat (by omega) (by omega)
          rw [pinSnd_apply, hshift_pt, show s + ((t' - s).toNat : ℤ) = t' by omega] at hbad
          exact absurd ht'_pin (by rw [hbad]; decide)
        have hs₁_pin : (p (intToInt1 s₁)).2 = true := by
          simpa [pinSnd_apply, shift_apply, intToInt1_add, s₁] using hsg.2.2.2
        have hs₁_prev : HasPrevPinGap (pinSnd (shift (intToInt1 s₁) p)) g := by
          refine ⟨hsg.1, by simpa [pinSnd_apply, shift_apply, intToInt1_add] using hs₁_pin,
            fun k hk1 hkg ↦ ?_, ?_⟩
          · rw [pinSnd_apply, hshift_pt, show s₁ + -(k : ℤ) = s + ((g - k : ℕ) : ℤ) by omega]
            simpa [pinSnd_apply, shift_apply, intToInt1_add] using
              hsg.2.2.1 (g - k) (by omega) (by omega)
          · rw [pinSnd_apply, hshift_pt, show s₁ + -(g : ℤ) = s by omega]
            simpa [pinSnd_apply, shift_apply, intToInt1_add] using hsg.2.1
        obtain ⟨g₁, hg₁⟩ := hex_next s₁ hs₁_pin
        by_cases hle : g₁ ≤ g
        · exact ⟨s₁, by omega, ⟨g₁, g, hg₁, hs₁_prev, hle⟩⟩
        · have hs₁_lt : s₁ < t' := by
            rcases eq_or_lt_of_le hs₁_le with heq | hlt
            · have := hnext_uniq s₁ g₁ g₀ hg₁ (heq.symm ▸ hm); omega
            · exact hlt
          exact ih s₁ g₁ (by omega) hs₁_lt (by have := hsg.1; omega) (by omega) hg₁
    exact hstep (t' - t₀).toNat t₀ g₀ le_rfl (by omega) le_rfl le_rfl hg₀
  -- Step 2(b): Existence of a superpin `≤ 0`
  have hex_sp_nonpos : ∃ u : ℤ, u ≤ 0 ∧ IsSuperpinAtZero (pinSnd (shift (intToInt1 u) p)) := by
    have hdesc : ∀ (g : ℕ) (s : ℤ), s ≤ 0 → HasNextPinGap (pinSnd (shift (intToInt1 s) p)) g →
        ∃ u : ℤ, u ≤ 0 ∧ IsSuperpinAtZero (pinSnd (shift (intToInt1 u) p)) := fun g ↦ by
      induction g using Nat.strong_induction_on with
      | _ g ih =>
        intro s hs0 hsg
        have hs_pin : (p (intToInt1 s)).2 = true := by
          simpa [pinSnd_apply, shift_apply, intToInt1_add] using hsg.2.1
        obtain ⟨gp, hgp⟩ := hex_prev s hs_pin
        by_cases hle : g ≤ gp
        · exact ⟨s, hs0, ⟨g, gp, hsg, hgp, hle⟩⟩
        · let s' : ℤ := s - (gp : ℤ)
          have hs'_next : HasNextPinGap (pinSnd (shift (intToInt1 s') p)) gp := by
            refine ⟨hgp.1, ?_, fun k hk1 hkg ↦ ?_, ?_⟩
            · rw [pinSnd_apply, hshift_pt, show s' + 0 = s + -(gp : ℤ) by omega]
              simpa [pinSnd_apply, shift_apply, intToInt1_add] using hgp.2.2.2
            · rw [pinSnd_apply, hshift_pt, show s' + (k : ℤ) = s + -((gp - k : ℕ) : ℤ) by omega]
              simpa [pinSnd_apply, shift_apply, intToInt1_add] using
                hgp.2.2.1 (gp - k) (by omega) (by omega)
            · rw [pinSnd_apply, hshift_pt, show s' + (gp : ℤ) = s by omega]; exact hs_pin
          exact ih gp (by omega) s' (by omega) hs'_next
    obtain ⟨s₀, hs₀_lt, hs₀_pin⟩ := hpin_bwd 1
    obtain ⟨g₀, hg₀⟩ := hex_next s₀ hs₀_pin
    exact hdesc g₀ s₀ (by omega) hg₀
  -- Step 3: Bracket `0` between largest superpin `a ≤ 0` and smallest superpin `b > 0`
  obtain ⟨u, hu_le, hu_sp⟩ := hex_sp_nonpos
  obtain ⟨w, hw_pos, hw_sp⟩ := hex_sp_pos
  let Sle : Finset ℕ := (Finset.range ((-u).toNat + 1)).filter fun k ↦
    IsSuperpinAtZero (pinSnd (shift (intToInt1 (-(k : ℤ))) p))
  have hSle_ne : Sle.Nonempty := ⟨(-u).toNat, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by rwa [show -((-u).toNat : ℤ) = u by omega]⟩⟩
  let k_min : ℕ := Sle.min' hSle_ne
  have hk_min_mem := Finset.mem_filter.mp (Finset.min'_mem Sle hSle_ne)
  let a : ℤ := -(k_min : ℤ)
  have ha_sp : IsSuperpinAtZero (pinSnd (shift (intToInt1 a) p)) := hk_min_mem.2
  have ha_max : ∀ r : ℤ, a < r → r ≤ 0 → ¬ IsSuperpinAtZero (pinSnd (shift (intToInt1 r) p)) := by
    intro r hr1 hr2 hrsp
    have hmem : (-r).toNat ∈ Sle := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk_min_mem.1; omega),
        by rwa [show -((-r).toNat : ℤ) = r by omega]⟩
    have hle := Finset.min'_le Sle _ hmem
    omega
  let Sgt : Finset ℕ := (Finset.range (w.toNat + 1)).filter fun k ↦
    1 ≤ k ∧ IsSuperpinAtZero (pinSnd (shift (intToInt1 (k : ℤ)) p))
  have hSgt_ne : Sgt.Nonempty := ⟨w.toNat, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by omega, by rwa [show (w.toNat : ℤ) = w by omega]⟩⟩
  let b_nat : ℕ := Sgt.min' hSgt_ne
  have hb_mem := Finset.mem_filter.mp (Finset.min'_mem Sgt hSgt_ne)
  let b : ℤ := (b_nat : ℤ)
  have hb_sp : IsSuperpinAtZero (pinSnd (shift (intToInt1 b) p)) := hb_mem.2.2
  have hb_min : ∀ r : ℤ, 0 < r → r < b → ¬ IsSuperpinAtZero (pinSnd (shift (intToInt1 r) p)) := by
    intro r hr1 hr2 hrsp
    have hmem : r.toNat ∈ Sgt := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hb_mem.1; omega),
        by omega, by rwa [show (r.toNat : ℤ) = r by omega]⟩
    have hle := Finset.min'_le Sgt _ hmem
    omega
  let j : ℕ := (b - a).toNat
  have hj_pos : 1 ≤ j := by have := hb_mem.2.1; omega
  let i : ℕ := j - 1
  have hi_eq : i + 1 = j := Nat.sub_add_cancel hj_pos
  let v : Fin 1 → ℤ := intToInt1 (-a)
  have hv_box : v ∈ ergBox 1 (i + 1) := mem_ergBox.mpr fun t ↦ by
    fin_cases t; simp only [v, intToInt1_apply]; have := hb_mem.2.1; omega
  have hnegv : -v = intToInt1 a := by ext t; fin_cases t; simp [v, intToInt1_apply]
  refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hv_box, ?_⟩⟩⟩
  rw [Set.mem_preimage, hnegv]
  refine ⟨pinSpace_shift_invariant X0p (intToInt1 a) hp_pin, ha_sp, fun k hk1 hki ↦ ?_, ?_⟩
  · rw [shift_int1_add]
    by_cases hle0 : (k : ℤ) + a ≤ 0
    · exact ha_max ((k : ℤ) + a) (by omega) hle0
    · exact hb_min ((k : ℤ) + a) (by omega) (by have := hb_mem.2.1; omega)
  · rw [shift_int1_add, show (((i + 1 : ℕ) : ℤ) + a) = b by have := hb_mem.2.1; omega]
    exact hb_sp

end SuperpinTiling

/-! ### 2. Potential Upper Bound and Binary-Expansion Pattern Count on Superpin Tiles -/

section SuperpinBounds

variable {A : Type*}

/-- Tile-level potential upper bound (source eq. `eq:phi+_estimate`): for every configuration
`p ∈ SuperpinTile X0p i` and every `r < i + 1`, the one-sided potential at the `r`-shifted first
coordinate is at most `-a (3 * (i + 1))`. -/
theorem superpinTile_potential_le [TopologicalSpace A] {X0p : Subshift A ℕ}
    {a : ℕ → ℝ} (hanti : Antitone a) {i : ℕ} {p : (Fin 1 → ℤ) → A × Bool}
    (hp : p ∈ SuperpinTile X0p i) {r : ℕ} (hr : r < i + 1) :
    oneSidedPotentialOfSeq X0p a (oneSidedProj (shift (intToInt1 (r : ℤ)) (pinFst p))) ≤
      -a (3 * (i + 1)) := by
  set j : ℕ := i + 1
  obtain ⟨g_next, g_prev, hnext, hprev, hle⟩ := hp.2.2.2
  have h0_pin : (p (intToInt1 0)).2 = true := by
    obtain ⟨_, _, h0next, _, _⟩ := hp.2.1
    simpa [pinSnd_apply] using h0next.2.1
  have hgprev_le : g_prev ≤ j := by
    by_contra hgt
    have hfalse := hprev.2.2.1 j (Nat.succ_pos i) (by omega)
    rw [pinSnd_apply, shift_apply, intToInt1_add, show (j : ℤ) + -(j : ℤ) = 0 by omega] at hfalse
    exact absurd h0_pin (by rw [hfalse]; decide)
  have hgnext_le : g_next ≤ j := hle.trans hgprev_le
  have hj_pin : (p (intToInt1 (j : ℤ))).2 = true := by
    simpa [pinSnd_apply, shift_apply, intToInt1_add, j] using hnext.2.1
  have hjg_pin : (p (intToInt1 ((j : ℤ) + (g_next : ℤ)))).2 = true := by
    simpa [pinSnd_apply, shift_apply, intToInt1_add, j] using hnext.2.2.2
  have hno_between : ∀ k : ℤ, (j : ℤ) < k → k < (j : ℤ) + (g_next : ℤ) →
      (p (intToInt1 k)).2 = false := fun k hk1 hk2 ↦ by
    have h1 := hnext.2.2.1 (k - (j : ℤ)).toNat (by omega) (by omega)
    rw [pinSnd_apply, shift_apply, intToInt1_add,
      show (j : ℤ) + ((k - (j : ℤ)).toNat : ℤ) = k by omega] at h1
    exact h1
  have hnot_block := ((mem_pinSpace_iff.mp hp.1).2 (j : ℤ) ((j : ℤ) + (g_next : ℤ))
    (by have := hnext.1; omega) hj_pin hjg_pin hno_between).2
  apply oneSidedPotentialOfSeq_le_neg_of_not_mem_words hanti
  intro hmem
  apply hnot_block
  obtain ⟨y, hyX, hyw⟩ := mem_oneSidedWords.mp hmem
  refine mem_oneSidedWords.mpr ⟨shift (j - r) y, X0p.mapsTo (j - r) hyX, fun t ↦ ?_⟩
  have ht_lt : (j - r) + t.1 < 3 * j + 1 := by omega
  have ht := hyw ⟨(j - r) + t.1, ht_lt⟩
  simp only [shift_apply, oneSidedProj_apply, pinFst_apply, natToInt1_eq_intToInt1,
    intToInt1_add] at ht ⊢
  rw [ht]
  exact congrArg (fun z ↦ (p (intToInt1 z)).1) (by omega)

/-- Bit-sum helper: `testBit` of a sum of distinct powers of `2` over a finite set `E`. -/
private lemma testBit_sum_two_pow :
    ∀ (N : ℕ) (E : Finset ℕ), (∀ e ∈ E, e < N) → ∀ k : ℕ,
      (∑ e ∈ E, 2 ^ e).testBit k = decide (k ∈ E) := by
  intro N
  induction N with
  | zero =>
    intro E hE k
    have hE0 : E = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦ by have := hE e he; omega
    subst hE0; simp
  | succ N ih =>
    intro E hE k
    let E' : Finset ℕ := (E.erase 0).image (· - 1)
    have hE'_lt : ∀ e ∈ E', e < N := fun e he ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he
      have hmE := Finset.mem_of_mem_erase hm
      have hm0 := (Finset.mem_erase.mp hm).1
      have := hE m hmE; omega
    have hsum_eq : ∑ e ∈ E, 2 ^ e = 2 * (∑ e ∈ E', 2 ^ e) + if 0 ∈ E then 1 else 0 := by
      have h1 : ∑ e ∈ E, 2 ^ e = (∑ e ∈ E.erase 0, 2 ^ e) + if 0 ∈ E then 1 else 0 := by
        by_cases h0 : 0 ∈ E
        · simp only [h0, ↓reduceIte]
          rw [add_comm, ← show 2 ^ 0 = 1 by rfl, Finset.add_sum_erase _ _ h0]
        · simp only [h0, ↓reduceIte, add_zero, Finset.erase_eq_of_notMem h0]
      rw [h1]; congr 1
      have hinj : Set.InjOn (fun m : ℕ ↦ m - 1) (E.erase 0 : Set ℕ) := by
        intro a ha b hb hab
        have ha0 := (Finset.mem_erase.mp ha).1
        have hb0 := (Finset.mem_erase.mp hb).1
        dsimp only at hab
        omega
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm0 := (Finset.mem_erase.mp hm).1
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
    rw [hsum_eq]
    rcases k with _ | k
    · by_cases h0 : 0 ∈ E
      · simp [h0, Nat.testBit_zero]
      · simp [h0, Nat.testBit_zero]
    · rw [Nat.testBit_succ]
      have hdiv : (2 * ∑ e ∈ E', 2 ^ e + if 0 ∈ E then 1 else 0) / 2 = ∑ e ∈ E', 2 ^ e := by
        split_ifs <;> omega
      rw [hdiv, ih E' hE'_lt k]
      have hmem : k ∈ E' ↔ k + 1 ∈ E := by
        simp only [E', Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨m, ⟨hm0, hmE⟩, hmk⟩
          rwa [show k + 1 = m by omega]
        · intro hkE
          exact ⟨k + 1, ⟨Nat.succ_ne_zero k, hkE⟩, by omega⟩
      simp [hmem]

/-- Binary-expansion starting position of the `2^k`-block in `[0, j)`. -/
def superpinBitPos (j k : ℕ) : ℕ :=
  ∑ l ∈ (Finset.range k).filter (fun l ↦ j.testBit l = true), 2 ^ l

lemma superpinBitPos_def (j k : ℕ) :
    superpinBitPos j k =
      ∑ l ∈ (Finset.range k).filter (fun l ↦ j.testBit l = true), 2 ^ l := by rfl

/-- Sum of `2 ^ l` over all set bits of `j` equals `j`. -/
lemma sum_two_pow_testBit_eq (j : ℕ) :
    ∑ l ∈ (Finset.range (Nat.log 2 j + 1)).filter (fun l ↦ j.testBit l = true), 2 ^ l = j := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_sum_two_pow (Nat.log 2 j + 1) _
    (fun e he ↦ Finset.mem_range.mp (Finset.mem_filter.mp he).1) k]
  simp only [Finset.mem_filter, Finset.mem_range]
  by_cases hbit : j.testBit k = true
  · have hlt : k < Nat.log 2 j + 1 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp at hbit
      · have hle : 2 ^ k ≤ j := Nat.ge_two_pow_of_testBit hbit
        exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hle)
    simp [hbit, hlt]
  · simp [hbit]

/-- Pattern-count upper bound `|A| * ∏_{1 ≤ k ≤ log_2(i+1), (i+1).testBit k} |L_{2^k}(X0p)|`
on `SuperpinTile X0p i`. -/
def superpinPatternBound [Fintype A] [TopologicalSpace A] (X0p : Subshift A ℕ) (i : ℕ) : ℕ :=
  Fintype.card A *
    ∏ k ∈ (Finset.Ico 1 (Nat.log 2 (i + 1) + 1)).filter (fun k ↦ (i + 1).testBit k = true),
      oneSidedLanguageCard X0p (2 ^ k)

lemma superpinPatternBound_def [Fintype A] [TopologicalSpace A] (X0p : Subshift A ℕ) (i : ℕ) :
    superpinPatternBound X0p i =
      Fintype.card A *
        ∏ k ∈ (Finset.Ico 1 (Nat.log 2 (i + 1) + 1)).filter (fun k ↦ (i + 1).testBit k = true),
          oneSidedLanguageCard X0p (2 ^ k) := by rfl

lemma one_le_superpinPatternBound [Fintype A] [Nonempty A] [TopologicalSpace A]
    {X0p : Subshift A ℕ} (hX₀ : X0p.carrier.Nonempty) (i : ℕ) :
    1 ≤ superpinPatternBound X0p i := by
  rw [superpinPatternBound_def]
  exact Nat.mul_pos Fintype.card_pos
    (Finset.prod_pos fun k _ ↦ one_le_oneSidedLanguageCard hX₀ (2 ^ k))

/-- Binary-expansion pattern bound on `SuperpinTile X0p i`: there exists a finite set `W` of
patterns on `ergBox 1 (i + 1)` with `W.card ≤ superpinPatternBound X0p i` containing the
first-coordinate restriction of every `p ∈ SuperpinTile X0p i`. -/
theorem superpinTile_exists_pattern_finset [Fintype A] [TopologicalSpace A]
    (X0p : Subshift A ℕ) (i : ℕ) :
    ∃ W : Finset (ergBox 1 (i + 1) → A),
      W.card ≤ superpinPatternBound X0p i ∧
      ∀ p ∈ SuperpinTile X0p i, (fun w : ergBox 1 (i + 1) ↦ pinFst p w.1) ∈ W := by
  classical
  set j : ℕ := i + 1
  let K : Finset ℕ := (Finset.Ico 1 (Nat.log 2 j + 1)).filter fun k ↦ j.testBit k = true
  have hbit_bound : ∀ k ∈ K, superpinBitPos j k + 2 ^ k ≤ j := fun k hk ↦ by
    have hk_lt : k < Nat.log 2 j + 1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2
    have hk_bit : j.testBit k = true := (Finset.mem_filter.mp hk).2
    have hsub : insert k ((Finset.range k).filter fun l ↦ j.testBit l = true) ⊆
        (Finset.range (Nat.log 2 j + 1)).filter fun l ↦ j.testBit l = true := by
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hk_bit⟩
      · have hfl := Finset.mem_filter.mp hl'
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hfl.1) hk_lt), hfl.2⟩
    have hnotmem : k ∉ (Finset.range k).filter fun l ↦ j.testBit l = true := by simp
    calc superpinBitPos j k + 2 ^ k
        = ∑ l ∈ insert k ((Finset.range k).filter fun l ↦ j.testBit l = true), 2 ^ l := by
          rw [Finset.sum_insert hnotmem, add_comm, superpinBitPos_def]
      _ ≤ ∑ l ∈ (Finset.range (Nat.log 2 j + 1)).filter fun l ↦ j.testBit l = true, 2 ^ l :=
          Finset.sum_le_sum_of_subset hsub
      _ = j := sum_two_pow_testBit_eq j
  let W : Finset (ergBox 1 j → A) := Finset.univ.filter fun w ↦
    ∀ k : K,
      (fun r : Fin (2 ^ k.1) ↦
        w ⟨intToInt1 ((superpinBitPos j k.1 + r.1 : ℕ) : ℤ),
          mem_ergBox.mpr fun t ↦ by
            fin_cases t; simp only [intToInt1_apply]
            have := hbit_bound k.1 k.2; omega⟩) ∈
        oneSidedWords X0p.carrier (2 ^ k.1)
  refine ⟨W, ?_, ?_⟩
  · -- Cardinality bound `W.card ≤ superpinPatternBound X0p i`
    let encode : (ergBox 1 j → A) → A × (∀ k : K, Fin (2 ^ k.1) → A) := fun w ↦
      (w ⟨intToInt1 0, mem_ergBox.mpr fun t ↦ by
          fin_cases t; simp only [intToInt1_apply]
          exact ⟨le_rfl, Nat.cast_pos.mpr (Nat.succ_pos i)⟩⟩,
       fun k r ↦ w ⟨intToInt1 ((superpinBitPos j k.1 + r.1 : ℕ) : ℤ),
        mem_ergBox.mpr fun t ↦ by
          fin_cases t; simp only [intToInt1_apply]
          have := hbit_bound k.1 k.2; omega⟩)
    have hinj : Function.Injective encode := by
      intro w₁ w₂ heq
      funext ⟨v, hv⟩
      have hv0 := (mem_ergBox.mp hv) 0
      set t : ℕ := (v 0).toNat
      have ht_lt : t < j := by omega
      have hv_eq : v = intToInt1 (t : ℤ) := by
        ext u; fin_cases u; change v 0 = intToInt1 (t : ℤ) 0; simp only [intToInt1_apply]; omega
      by_cases ht0 : t = 0
      · have hsub_eq : (⟨v, hv⟩ : ergBox 1 j) =
            ⟨intToInt1 0, mem_ergBox.mpr fun u ↦ by
              fin_cases u; simp only [intToInt1_apply]
              exact ⟨le_rfl, Nat.cast_pos.mpr (Nat.succ_pos i)⟩⟩ := by
          ext u; fin_cases u; change v 0 = intToInt1 0 0; simp only [intToInt1_apply]; omega
        rw [hsub_eq]
        exact congrArg Prod.fst heq
      · -- Find the largest set bit `k` of `j` with `superpinBitPos j k ≤ t`
        let B : Finset ℕ := (Finset.range (Nat.log 2 j + 1)).filter fun l ↦
          j.testBit l = true ∧ superpinBitPos j l ≤ t
        have hB_ne : B.Nonempty := by
          let allB : Finset ℕ := (Finset.range (Nat.log 2 j + 1)).filter fun l ↦ j.testBit l = true
          have hallB_ne : allB.Nonempty := by
            by_contra hem
            rw [Finset.not_nonempty_iff_eq_empty] at hem
            have h0 := sum_two_pow_testBit_eq j
            change ∑ l ∈ allB, 2 ^ l = j at h0
            rw [hem, Finset.sum_empty] at h0; omega
          let l₀ := allB.min' hallB_ne
          have hl₀_mem := Finset.mem_filter.mp (Finset.min'_mem allB hallB_ne)
          have hpos0 : superpinBitPos j l₀ = 0 := by
            rw [superpinBitPos_def]
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            exfalso
            have hfl := Finset.mem_filter.mp hl
            have hl_in : l ∈ allB := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hfl.1)
                (Finset.mem_range.mp hl₀_mem.1)), hfl.2⟩
            have := Finset.min'_le allB l hl_in
            have := Finset.mem_range.mp hfl.1
            omega
          exact ⟨l₀, Finset.mem_filter.mpr ⟨hl₀_mem.1, hl₀_mem.2, by omega⟩⟩
        let k : ℕ := B.max' hB_ne
        have hk_mem := Finset.mem_filter.mp (Finset.max'_mem B hB_ne)
        have hk_lt : k < Nat.log 2 j + 1 := Finset.mem_range.mp hk_mem.1
        have hk_bit : j.testBit k = true := hk_mem.2.1
        have hk_le_t : superpinBitPos j k ≤ t := hk_mem.2.2
        have ht_lt_next : t < superpinBitPos j k + 2 ^ k := by
          by_contra hge
          push Not at hge
          let upper : Finset ℕ := (Finset.Ico (k + 1) (Nat.log 2 j + 1)).filter fun l ↦
            j.testBit l = true
          by_cases hup : upper.Nonempty
          · let k' := upper.min' hup
            have hk'_mem := Finset.mem_filter.mp (Finset.min'_mem upper hup)
            have hk'_ico := Finset.mem_Ico.mp hk'_mem.1
            have hpos_k' : superpinBitPos j k' = superpinBitPos j k + 2 ^ k := by
              rw [superpinBitPos_def, superpinBitPos_def]
              have hset : (Finset.range k').filter (fun l ↦ j.testBit l = true) =
                  insert k ((Finset.range k).filter fun l ↦ j.testBit l = true) := by
                ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
                constructor
                · rintro ⟨hl1, hl2⟩
                  by_cases hlk : l < k
                  · exact Or.inr ⟨hlk, hl2⟩
                  · by_cases hlek : l = k
                    · exact Or.inl hlek
                    · exfalso
                      have hl_up : l ∈ upper := Finset.mem_filter.mpr
                        ⟨Finset.mem_Ico.mpr ⟨by omega, lt_trans hl1 hk'_ico.2⟩, hl2⟩
                      have := Finset.min'_le upper l hl_up; omega
                · rintro (rfl | ⟨hl1, hl2⟩)
                  · exact ⟨by omega, hk_bit⟩
                  · exact ⟨by omega, hl2⟩
              rw [hset, Finset.sum_insert (by simp), add_comm]
            have hk'_in_B : k' ∈ B := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hk'_ico.2, hk'_mem.2, by omega⟩
            have := Finset.le_max' B k' hk'_in_B; omega
          · rw [Finset.not_nonempty_iff_eq_empty] at hup
            have hfull : (Finset.range (Nat.log 2 j + 1)).filter (fun l ↦ j.testBit l = true) =
                insert k ((Finset.range k).filter fun l ↦ j.testBit l = true) := by
              ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
              constructor
              · rintro ⟨hl1, hl2⟩
                by_cases hlk : l < k
                · exact Or.inr ⟨hlk, hl2⟩
                · by_cases hlek : l = k
                  · exact Or.inl hlek
                  · exfalso
                    have hl_up : l ∈ upper := Finset.mem_filter.mpr
                      ⟨Finset.mem_Ico.mpr ⟨by omega, hl1⟩, hl2⟩
                    rw [hup] at hl_up; exact Finset.notMem_empty l hl_up
              · rintro (rfl | ⟨hl1, hl2⟩)
                · exact ⟨hk_lt, hk_bit⟩
                · exact ⟨lt_trans hl1 hk_lt, hl2⟩
            have hsum_j := sum_two_pow_testBit_eq j
            rw [hfull, Finset.sum_insert (by simp), add_comm] at hsum_j
            change superpinBitPos j k + 2 ^ k = j at hsum_j
            omega
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have hk_eq0 : k = 0 := by omega
          rw [hk_eq0] at ht_lt_next
          simp [superpinBitPos_def] at ht_lt_next
          omega
        have hkK : k ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk_pos, hk_lt⟩, hk_bit⟩
        let r : Fin (2 ^ k) := ⟨t - superpinBitPos j k, by omega⟩
        have hsub_eq : (⟨v, hv⟩ : ergBox 1 j) =
            ⟨intToInt1 ((superpinBitPos j k + r.1 : ℕ) : ℤ),
              mem_ergBox.mpr fun u ↦ by
                fin_cases u; simp only [intToInt1_apply]
                have := hbit_bound k hkK; omega⟩ := by
          ext u; fin_cases u
          change v 0 = intToInt1 ((superpinBitPos j k + r.1 : ℕ) : ℤ) 0
          simp only [intToInt1_apply, r]; omega
        rw [hsub_eq]
        exact congrFun (congrFun (congrArg Prod.snd heq) ⟨k, hkK⟩) r
    let Tset : Finset (A × (∀ k : K, Fin (2 ^ k.1) → A)) :=
      (Finset.univ : Finset A) ×ˢ
        Fintype.piFinset fun k : K ↦
          (Finset.univ : Finset (Fin (2 ^ k.1) → A)).filter fun u ↦
            u ∈ oneSidedWords X0p.carrier (2 ^ k.1)
    have hsub : W.image encode ⊆ Tset := by
      intro y hy
      obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hy
      have hw := (Finset.mem_filter.mp hwW).2
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun k ↦ ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw k⟩
    have hcard_T : Tset.card = superpinPatternBound X0p i := by
      rw [superpinPatternBound_def, Finset.card_product, Finset.card_univ, Fintype.card_piFinset]
      congr 1
      rw [← Finset.prod_coe_sort K]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [oneSidedLanguageCard_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc W.card = (W.image encode).card := (Finset.card_image_of_injective W hinj).symm
      _ ≤ Tset.card := Finset.card_le_card hsub
      _ = superpinPatternBound X0p i := hcard_T
  · -- Membership: every `p ∈ SuperpinTile X0p i` has its pattern in `W`
    intro p hp
    have h0_pin : (p (intToInt1 0)).2 = true := by
      obtain ⟨_, _, h0next, _, _⟩ := hp.2.1
      simpa [pinSnd_apply] using h0next.2.1
    have hj_pin : (p (intToInt1 (j : ℤ))).2 = true := by
      obtain ⟨_, _, hjnext, _, _⟩ := hp.2.2.2
      simpa [pinSnd_apply, shift_apply, intToInt1_add, j] using hjnext.2.1
    -- For every pin `t < j`, define its next pin gap `gap t` and exponent `exp t`
    have hex_gap : ∀ t : ℕ, t < j → (p (intToInt1 (t : ℤ))).2 = true →
        ∃ g : ℕ, 1 ≤ g ∧ t + g ≤ j ∧
          (∀ u : ℕ, t < u → u < t + g → (p (intToInt1 (u : ℤ))).2 = false) ∧
          (p (intToInt1 ((t + g : ℕ) : ℤ))).2 = true ∧
          ∃ e : ℕ, g = 2 ^ e := fun t htj ht_pin ↦ by
      let S : Set ℕ := {g : ℕ | 1 ≤ g ∧ (p (intToInt1 ((t + g : ℕ) : ℤ))).2 = true}
      have hne : S.Nonempty := ⟨j - t, by omega, by rwa [Nat.add_sub_cancel' htj.le]⟩
      set g := sInf S
      have hg_mem : g ∈ S := Nat.sInf_mem hne
      have hg_le : g ≤ j - t := Nat.sInf_le ⟨by omega, by rwa [Nat.add_sub_cancel' htj.le]⟩
      have hno : ∀ u : ℕ, t < u → u < t + g → (p (intToInt1 (u : ℤ))).2 = false := fun u hu1 hu2 ↦
        Bool.eq_false_iff.mpr fun hu_pin ↦ by
          have hle : g ≤ u - t :=
            Nat.sInf_le (s := S) (m := u - t) ⟨by omega, by rwa [show t + (u - t) = u by omega]⟩
          omega
      have hno_z : ∀ k : ℤ, (t : ℤ) < k → k < ((t + g : ℕ) : ℤ) →
          (p (intToInt1 k)).2 = false := fun k hk1 hk2 ↦ by
        have := hno k.toNat (by omega) (by omega)
        rwa [show (k.toNat : ℤ) = k by omega] at this
      obtain ⟨⟨e, he⟩, _⟩ := (mem_pinSpace_iff.mp hp.1).2 (t : ℤ) ((t + g : ℕ) : ℤ)
        (by have := hg_mem.1; omega) ht_pin hg_mem.2 hno_z
      have hpow : g = 2 ^ e := by
        have : (g : ℤ) = ((2 ^ e : ℕ) : ℤ) := by push_cast; omega
        exact_mod_cast this
      exact ⟨g, hg_mem.1, by omega, hno, hg_mem.2, ⟨e, hpow⟩⟩
    -- Next-pin gap strictly increases across consecutive pins inside `[0, j)`
    have hgap_step : ∀ (t₁ g₁ t₂ g₂ : ℕ), t₁ < j → t₂ < j → t₁ + g₁ = t₂ →
        1 ≤ g₁ → 1 ≤ g₂ →
        (p (intToInt1 (t₁ : ℤ))).2 = true → (p (intToInt1 (t₂ : ℤ))).2 = true →
        (∀ u : ℕ, t₁ < u → u < t₂ → (p (intToInt1 (u : ℤ))).2 = false) →
        (∀ u : ℕ, t₂ < u → u < t₂ + g₂ → (p (intToInt1 (u : ℤ))).2 = false) →
        (p (intToInt1 ((t₂ + g₂ : ℕ) : ℤ))).2 = true →
        g₁ < g₂ := fun t₁ g₁ t₂ g₂ ht₁ ht₂ hsum hg₁ hg₂ hp₁ hp₂ hno₁ hno₂ hp₃ ↦ by
      by_contra hle
      have hnot_sp := hp.2.2.1 t₂ (by omega) ht₂
      apply hnot_sp
      refine ⟨g₂, g₁, ?_, ?_, by omega⟩
      · refine ⟨hg₂, by simpa [pinSnd_apply, shift_apply, intToInt1_add] using hp₂,
          fun k hk1 hkg ↦ ?_, by simpa [pinSnd_apply, shift_apply, intToInt1_add] using hp₃⟩
        rw [pinSnd_apply, shift_apply, intToInt1_add,
          show (t₂ : ℤ) + (k : ℤ) = ((t₂ + k : ℕ) : ℤ) by push_cast; rfl]
        exact hno₂ (t₂ + k) (by omega) (by omega)
      · refine ⟨hg₁, by simpa [pinSnd_apply, shift_apply, intToInt1_add] using hp₂,
          fun k hk1 hkg ↦ ?_, ?_⟩
        · rw [pinSnd_apply, shift_apply, intToInt1_add,
            show (t₂ : ℤ) + -(k : ℤ) = ((t₂ - k : ℕ) : ℤ) by omega]
          exact hno₁ (t₂ - k) (by omega) (by omega)
        · rw [pinSnd_apply, shift_apply, intToInt1_add,
            show (t₂ : ℤ) + -(g₁ : ℤ) = (t₁ : ℤ) by omega]
          exact hp₁
    -- Collect all pins in `[0, j)` and their exponents
    let Pins : Finset ℕ := (Finset.range j).filter fun t ↦ (p (intToInt1 (t : ℤ))).2 = true
    -- Define `nextGap t` and `gapExp t` for `t ∈ Pins`
    let nextGap : ℕ → ℕ := fun t ↦
      if h : t < j ∧ (p (intToInt1 (t : ℤ))).2 = true then
        (hex_gap t h.1 h.2).choose
      else 0
    have hnextGap_spec : ∀ t ∈ Pins,
        1 ≤ nextGap t ∧ t + nextGap t ≤ j ∧
        (∀ u : ℕ, t < u → u < t + nextGap t → (p (intToInt1 (u : ℤ))).2 = false) ∧
        (p (intToInt1 ((t + nextGap t : ℕ) : ℤ))).2 = true ∧
        ∃ e : ℕ, nextGap t = 2 ^ e := fun t ht ↦ by
      have hft := Finset.mem_filter.mp ht
      have hcond : t < j ∧ (p (intToInt1 (t : ℤ))).2 = true := ⟨Finset.mem_range.mp hft.1, hft.2⟩
      have hval : nextGap t = (hex_gap t hcond.1 hcond.2).choose := by
        simp only [nextGap, hcond.1, hcond.2, and_self, ↓reduceDIte]
      rw [hval]
      exact (hex_gap t hcond.1 hcond.2).choose_spec
    let gapExp : ℕ → ℕ := fun t ↦
      if h : t ∈ Pins then (hnextGap_spec t h).2.2.2.2.choose else 0
    have hgapExp_eq : ∀ t ∈ Pins, nextGap t = 2 ^ gapExp t := fun t ht ↦ by
      simpa only [gapExp, ht, ↓reduceDIte] using (hnextGap_spec t ht).2.2.2.2.choose_spec
    -- `nextGap` is strictly increasing on `Pins`
    have hnextGap_mono : ∀ t₁ ∈ Pins, ∀ t₂ ∈ Pins, t₁ < t₂ → nextGap t₁ < nextGap t₂ := by
      have haux : ∀ (d : ℕ) (t₁ t₂ : ℕ), t₂ - t₁ ≤ d →
          t₁ ∈ Pins → t₂ ∈ Pins → t₁ < t₂ → nextGap t₁ < nextGap t₂ := fun d ↦ by
        induction d with
        | zero => intro t₁ t₂ hd _ _ hlt; omega
        | succ d ih =>
          intro t₁ t₂ hd ht₁ ht₂ hlt
          have hs₁ := hnextGap_spec t₁ ht₁
          have hs₂ := hnextGap_spec t₂ ht₂
          have hft₁ := Finset.mem_filter.mp ht₁
          have hft₂ := Finset.mem_filter.mp ht₂
          let t' := t₁ + nextGap t₁
          have ht'_le : t' ≤ t₂ := by
            by_contra hgt
            exact absurd hft₂.2 (by rw [hs₁.2.2.1 t₂ hlt (by omega)]; decide)
          have ht'_pin : t' ∈ Pins := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (lt_of_le_of_lt ht'_le (Finset.mem_range.mp hft₂.1)), hs₁.2.2.2.1⟩
          have hs' := hnextGap_spec t' ht'_pin
          have hstep1 : nextGap t₁ < nextGap t' :=
            hgap_step t₁ (nextGap t₁) t' (nextGap t') (Finset.mem_range.mp hft₁.1)
              (lt_of_le_of_lt ht'_le (Finset.mem_range.mp hft₂.1)) rfl hs₁.1 hs'.1
              hft₁.2 hs₁.2.2.2.1 hs₁.2.2.1 hs'.2.2.1 hs'.2.2.2.1
          rcases eq_or_lt_of_le ht'_le with rfl | hlt'
          · exact hstep1
          · exact lt_trans hstep1 (ih t' t₂ (by have := hs₁.1; omega) ht'_pin ht₂ hlt')
      intro t₁ ht₁ t₂ ht₂ hlt
      exact haux (t₂ - t₁) t₁ t₂ le_rfl ht₁ ht₂ hlt
    have hgapExp_mono : ∀ t₁ ∈ Pins, ∀ t₂ ∈ Pins, t₁ < t₂ → gapExp t₁ < gapExp t₂ :=
      fun t₁ ht₁ t₂ ht₂ hlt ↦ by
        have hltg := hnextGap_mono t₁ ht₁ t₂ ht₂ hlt
        rw [hgapExp_eq t₁ ht₁, hgapExp_eq t₂ ht₂] at hltg
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hltg
    -- For every pin `m ≤ j`, `∑ t ∈ Pins.filter (· < m), nextGap t = m`
    have hsum_to_pin : ∀ m : ℕ, m ≤ j → (p (intToInt1 (m : ℤ))).2 = true →
        ∑ t ∈ Pins.filter (· < m), nextGap t = m := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm_le hm_pin
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp
        · let Pprev : Finset ℕ := Pins.filter (· < m)
          have hPprev_ne : Pprev.Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.succ_pos i), h0_pin⟩, hm_pos⟩⟩
          let u := Pprev.max' hPprev_ne
          have hu_mem := Finset.mem_filter.mp (Finset.max'_mem Pprev hPprev_ne)
          have hu_lt : u < m := hu_mem.2
          have hu_pin : u ∈ Pins := hu_mem.1
          have hsu := hnextGap_spec u hu_pin
          have hu_next_eq : u + nextGap u = m := by
            have hle_m : u + nextGap u ≤ m := by
              by_contra hgt
              exact absurd hm_pin (by rw [hsu.2.2.1 m hu_lt (by omega)]; decide)
            by_contra hne
            have hlt_m : u + nextGap u < m := lt_of_le_of_ne hle_m hne
            have hin : u + nextGap u ∈ Pprev := Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsu.2.2.2.1⟩, hlt_m⟩
            have := Finset.le_max' Pprev _ hin
            have := hsu.1; omega
          have hsplit : Pprev = insert u (Pins.filter (· < u)) := by
            ext t; simp only [Pprev, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨htP, htm⟩
              have hle_u : t ≤ u := Finset.le_max' Pprev t (Finset.mem_filter.mpr ⟨htP, htm⟩)
              rcases eq_or_lt_of_le hle_u with rfl | hlt_u
              · exact Or.inl rfl
              · exact Or.inr ⟨htP, hlt_u⟩
            · rintro (rfl | ⟨htP, htu⟩)
              · exact ⟨hu_pin, hu_lt⟩
              · exact ⟨htP, lt_trans htu hu_lt⟩
          have hnotmem : u ∉ Pins.filter (· < u) := by simp
          rw [show Pins.filter (· < m) = Pprev from rfl, hsplit, Finset.sum_insert hnotmem,
            ih u hu_lt (by omega) (Finset.mem_filter.mp hu_pin).2]
          omega
    -- Image `E := Pins.image gapExp` satisfies `∑ e ∈ E, 2 ^ e = j`
    let E : Finset ℕ := Pins.image gapExp
    have hgapExp_inj : Set.InjOn gapExp (Pins : Set ℕ) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd heq (ne_of_lt (hgapExp_mono t₁ ht₁ t₂ ht₂ hlt))
      · exact absurd heq.symm (ne_of_lt (hgapExp_mono t₂ ht₂ t₁ ht₁ hgt))
    have hE_sum : ∑ e ∈ E, 2 ^ e = j := by
      rw [Finset.sum_image hgapExp_inj]
      calc ∑ t ∈ Pins, 2 ^ gapExp t
          = ∑ t ∈ Pins, nextGap t := Finset.sum_congr rfl fun t ht ↦ (hgapExp_eq t ht).symm
        _ = ∑ t ∈ Pins.filter (· < j), nextGap t := by
            congr 1; ext t; simp only [Finset.mem_filter]
            exact ⟨fun ht ↦ ⟨ht, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩, fun h ↦ h.1⟩
        _ = j := hsum_to_pin j le_rfl hj_pin
    have hE_lt : ∀ e ∈ E, e < Nat.log 2 j + 1 := fun e he ↦ by
      have hle : 2 ^ e ≤ j := by
        rw [← hE_sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) he
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hle)
    have hE_iff : ∀ k : ℕ, k ∈ E ↔ j.testBit k = true := fun k ↦ by
      rw [← hE_sum, testBit_sum_two_pow (Nat.log 2 j + 1) E hE_lt k]
      simp
    -- Now verify membership in `W`
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨k, hkK⟩ ↦ ?_⟩
    have hk_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hkK).1
    have hk_bit : j.testBit k = true := (Finset.mem_filter.mp hkK).2
    have hk_in_E : k ∈ E := (hE_iff k).mpr hk_bit
    obtain ⟨u, hu_pin, hu_exp⟩ := Finset.mem_image.mp hk_in_E
    have hsu := hnextGap_spec u hu_pin
    have hgu : nextGap u = 2 ^ k := by rw [hgapExp_eq u hu_pin, hu_exp]
    have hu_eq : u = superpinBitPos j k := by
      have h1 := (hsum_to_pin u (le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hu_pin).1))
        (Finset.mem_filter.mp hu_pin).2).symm
      rw [h1, superpinBitPos_def]
      have h2 : ∑ t ∈ Pins.filter (· < u), nextGap t =
          ∑ t ∈ Pins.filter (· < u), 2 ^ gapExp t :=
        Finset.sum_congr rfl fun t ht ↦ hgapExp_eq t (Finset.mem_filter.mp ht).1
      rw [h2]
      have hinj' : Set.InjOn gapExp (Pins.filter (· < u) : Set ℕ) :=
        hgapExp_inj.mono (Finset.filter_subset _ _)
      rw [← Finset.sum_image hinj']
      congr 1; ext l
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨t, ⟨htP, htu⟩, rfl⟩
        exact ⟨hu_exp ▸ hgapExp_mono t htP u hu_pin htu,
          (hE_iff _).mp (Finset.mem_image.mpr ⟨t, htP, rfl⟩)⟩
      · rintro ⟨hlk, hlbit⟩
        obtain ⟨t, htP, hte⟩ := Finset.mem_image.mp ((hE_iff l).mpr hlbit)
        refine ⟨t, ⟨htP, ?_⟩, hte⟩
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
        · omega
        · have := hgapExp_mono u hu_pin t htP hgt; omega
    -- Apply (P1) on `[u, u + 2^k - 1]` (valid since `1 ≤ k`, so `2 ≤ 2^k`)
    have h2k_ge2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_ico.1
    have hfalse_block : ∀ s : ℤ, (u : ℤ) < s → s ≤ (u : ℤ) + ((2 ^ k : ℕ) : ℤ) - 1 →
        (p (intToInt1 s)).2 = false := fun s hs1 hs2 ↦ by
      have h1 := hsu.2.2.1 s.toNat (by omega) (by rw [hgu]; omega)
      rwa [show (s.toNat : ℤ) = s by omega] at h1
    have hword := (mem_pinSpace_iff.mp hp.1).1 (u : ℤ) ((u : ℤ) + ((2 ^ k : ℕ) : ℤ) - 1)
      (by omega) hfalse_block
    have hlen : ((u : ℤ) + ((2 ^ k : ℕ) : ℤ) - 1 - (u : ℤ) + 1).toNat = 2 ^ k := by omega
    obtain ⟨y, hyX, hyw⟩ := mem_oneSidedWords.mp hword
    refine mem_oneSidedWords.mpr ⟨y, hyX, fun r ↦ ?_⟩
    have hr := hyw ⟨r.1, hlen.symm ▸ r.2⟩
    simpa only [pinFst_apply, hu_eq, Nat.cast_add] using hr

end SuperpinBounds

end Papers.arxiv_2504_20881
