module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Staiger, "A polynomial-time
   algorithm for the automatic Baire property", arXiv:2501.15192,
   https://arxiv.org/abs/2501.15192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Minimal
public import Papers.arxiv_2501_15192.AutomataLoops
import Mathlib.Data.Finset.Max

/-!
# Loops, Strongly Connected Components, and Density

Formalization of Section 2.2 of Ludwig Staiger, *A Polynomial-Time Algorithm for the Automatic
Baire Property* (`arXiv:2501.15192`).

## Main definitions

* `Papers.arxiv_2501_15192.reachesSet`: the condensation reachability relation `Z₁ ↦ Z₂`.
* `Papers.arxiv_2501_15192.sccSet`: the set `SCC_A` of maximal loops (strongly connected
  components of the automaton graph).
* `Papers.arxiv_2501_15192.terminalSccSet`: the set `SCC_A^t` of terminal strongly connected
  components.
* `Papers.arxiv_2501_15192.reachSetLang`: the language `{w | δ(s₀, w) ∈ Z}`.

## Main results

* `Papers.arxiv_2501_15192.mem_sccSet_iff_maximal`: `SCC_A` consists of the `⊆`-maximal loops.
* `Papers.arxiv_2501_15192.reachesSet_asymm`, `reachesSet_trans`: `↦` is a strict partial
  order on `SCC_A`.
* `Papers.arxiv_2501_15192.scc_closed_between`: Property 3.1 (`pro.scc1`).
* `Papers.arxiv_2501_15192.terminalScc_closed`: Property 3.2 (`pro.scc2`).
* `Papers.arxiv_2501_15192.dense_loopCompleting_omegaPow_of_mem_terminalScc`: Theorem 4.1
  (`th.termloop1`).
* `Papers.arxiv_2501_15192.isNowhereDense_loopCompleting_omegaPow_of_not_mem_terminalScc`:
  Theorem 4.2 (`th.termloop2`).
* `Papers.arxiv_2501_15192.mullerLang_powerset_terminalScc`,
  `isOpen_mullerLang_powerset_terminalScc`: Lemma 5 (`l.open`).
* `Papers.arxiv_2501_15192.isMeagre_mullerLang_of_disjoint_terminalScc`: Lemma 6 (`l.meagre`).
-/

public section

namespace Papers.arxiv_2501_15192

open Cslib Cslib.Automata Cslib.ωSequence Cslib.ωLanguage Set Filter
open scoped Computability

variable {S X : Type*}

/-! ### Condensation relation, SCCs, and terminal SCCs -/

/-- The reachability relation `Z₁ ↦ Z₂` between subsets of states (Section 2.2). -/
def reachesSet (A : DA S X) (Z₁ Z₂ : Set S) : Prop :=
  Z₁ ≠ Z₂ ∧ ∃ s ∈ Z₁, ∃ w : List X, A.mtr s w ∈ Z₂

theorem reachesSet_iff {A : DA S X} {Z₁ Z₂ : Set S} :
    reachesSet A Z₁ Z₂ ↔ Z₁ ≠ Z₂ ∧ ∃ s ∈ Z₁, ∃ w : List X, A.mtr s w ∈ Z₂ :=
  Iff.rfl

/-- The set `SCC_A` of strongly connected components (maximal loops) of `A`. -/
def sccSet (A : DA S X) : Set (Set S) :=
  { Z | Z ∈ loopSet A ∧ ∀ Z' ∈ loopSet A, Z' ⊆ Z ∨ Disjoint Z' Z }

theorem mem_sccSet {A : DA S X} {Z : Set S} :
    Z ∈ sccSet A ↔ Z ∈ loopSet A ∧ ∀ Z' ∈ loopSet A, Z' ⊆ Z ∨ Disjoint Z' Z :=
  Iff.rfl

/-- The set `SCC_A^t` of terminal strongly connected components of `A`. -/
def terminalSccSet (A : DA S X) : Set (Set S) :=
  { Z | Z ∈ sccSet A ∧ ∀ Z' ∈ sccSet A, Z ≠ Z' → ¬reachesSet A Z Z' }

theorem mem_terminalSccSet {A : DA S X} {Z : Set S} :
    Z ∈ terminalSccSet A ↔ Z ∈ sccSet A ∧ ∀ Z' ∈ sccSet A, Z ≠ Z' → ¬reachesSet A Z Z' :=
  Iff.rfl

/-- The finite-word language `{w | δ(s₀, w) ∈ Z}` of words leading into `Z`. -/
def reachSetLang (A : DA S X) (Z : Set S) : Language X :=
  { w : List X | A.mtr A.start w ∈ Z }

theorem mem_reachSetLang {A : DA S X} {Z : Set S} {w : List X} :
    w ∈ reachSetLang A Z ↔ A.mtr A.start w ∈ Z :=
  Iff.rfl

theorem mem_loopSet_nonempty [Finite S] {A : DA S X} {Z : Set S} (hZ : Z ∈ loopSet A) :
    Z.Nonempty := by
  obtain ⟨ξ, rfl⟩ := mem_loopSet.mp hZ
  exact infOcc_nonempty A ξ

/-- The union of two intersecting loops is again a loop. -/
theorem loopSet_union_of_nonempty_inter [Finite S] {A : DA S X} {Z₁ Z₂ : Set S}
    (h₁ : Z₁ ∈ loopSet A) (h₂ : Z₂ ∈ loopSet A) (hinter : (Z₁ ∩ Z₂).Nonempty) :
    Z₁ ∪ Z₂ ∈ loopSet A := by
  obtain ⟨⟨u₁, hu₁⟩, hc₁⟩ := mem_loopSet_iff.mp h₁
  obtain ⟨-, hc₂⟩ := mem_loopSet_iff.mp h₂
  obtain ⟨p, hp₁, hp₂⟩ := hinter
  rw [mem_loopSet_iff]
  refine ⟨⟨u₁, Or.inl hu₁⟩, fun s hs s' hs' => ?_⟩
  have hto : ∃ w₁ : List X, w₁ ≠ [] ∧ A.mtr s w₁ = p ∧ ∀ w', w' <+: w₁ → A.mtr s w' ∈ Z₁ ∪ Z₂ := by
    rcases hs with hs₁ | hs₂
    · obtain ⟨w, hne, hend, hin⟩ := hc₁ s hs₁ p hp₁
      exact ⟨w, hne, hend, fun w' hw' => Or.inl (hin w' hw')⟩
    · obtain ⟨w, hne, hend, hin⟩ := hc₂ s hs₂ p hp₂
      exact ⟨w, hne, hend, fun w' hw' => Or.inr (hin w' hw')⟩
  have hfrom : ∃ w₂ : List X, w₂ ≠ [] ∧ A.mtr p w₂ = s' ∧
      ∀ w', w' <+: w₂ → A.mtr p w' ∈ Z₁ ∪ Z₂ := by
    rcases hs' with hs'₁ | hs'₂
    · obtain ⟨w, hne, hend, hin⟩ := hc₁ p hp₁ s' hs'₁
      exact ⟨w, hne, hend, fun w' hw' => Or.inl (hin w' hw')⟩
    · obtain ⟨w, hne, hend, hin⟩ := hc₂ p hp₂ s' hs'₂
      exact ⟨w, hne, hend, fun w' hw' => Or.inr (hin w' hw')⟩
  obtain ⟨w₁, hw₁ne, hw₁end, hw₁in⟩ := hto
  obtain ⟨w₂, hw₂ne, hw₂end, hw₂in⟩ := hfrom
  refine ⟨w₁ ++ w₂, List.append_ne_nil_of_left_ne_nil hw₁ne w₂, ?_, ?_⟩
  · rw [FLTS.mtr_append_eq, hw₁end, hw₂end]
  · intro w' hw'
    have hsub : visitedStates A s (w₁ ++ w₂) ⊆ Z₁ ∪ Z₂ := by
      rw [visitedStates_append, hw₁end]
      refine Set.union_subset ?_ ?_
      · intro t ht
        obtain ⟨v', hv', rfl⟩ := mem_visitedStates.mp ht
        exact hw₁in v' hv'
      · intro t ht
        obtain ⟨v', hv', rfl⟩ := mem_visitedStates.mp ht
        exact hw₂in v' hv'
    exact hsub (mem_visitedStates.mpr ⟨w', hw', rfl⟩)

/-- `Z ∈ SCC_A` if and only if `Z` is maximal with respect to `⊆` in `LOOP_A`. -/
theorem mem_sccSet_iff_maximal [Finite S] {A : DA S X} {Z : Set S} :
    Z ∈ sccSet A ↔ Maximal (· ∈ loopSet A) Z := by
  constructor
  · rintro ⟨hZ, hmax⟩
    refine ⟨hZ, fun Z' hZ' hsub => ?_⟩
    rcases hmax Z' hZ' with hle | hdisj
    · exact hle
    · obtain ⟨s, hs⟩ := mem_loopSet_nonempty hZ
      exact absurd (hsub hs) (Set.disjoint_right.mp hdisj hs)
  · rintro ⟨hZ, hmax⟩
    refine ⟨hZ, fun Z' hZ' => ?_⟩
    by_cases hdisj : Disjoint Z' Z
    · exact Or.inr hdisj
    · rw [Set.not_disjoint_iff] at hdisj
      obtain ⟨s, hs', hs⟩ := hdisj
      have hunion : Z ∪ Z' ∈ loopSet A :=
        loopSet_union_of_nonempty_inter hZ hZ' ⟨s, hs, hs'⟩
      have hle : Z ∪ Z' ⊆ Z := hmax hunion Set.subset_union_left
      exact Or.inl (Set.subset_union_right.trans hle)

/-- Distinct strongly connected components are disjoint. -/
theorem disjoint_of_mem_sccSet_ne {A : DA S X} {Z₁ Z₂ : Set S}
    (h₁ : Z₁ ∈ sccSet A) (h₂ : Z₂ ∈ sccSet A) (hne : Z₁ ≠ Z₂) : Disjoint Z₁ Z₂ := by
  rcases h₁.2 Z₂ h₂.1 with hsub | hdisj
  · rcases h₂.2 Z₁ h₁.1 with hsub' | hdisj'
    · exact absurd (Set.Subset.antisymm hsub' hsub) hne
    · exact hdisj'
  · exact hdisj.symm

/-- Every loop of a finite automaton is contained in some strongly connected component. -/
theorem exists_sccSet_superset [Finite S] {A : DA S X} {Z : Set S} (hZ : Z ∈ loopSet A) :
    ∃ Z' ∈ sccSet A, Z ⊆ Z' := by
  classical
  have hfin : (Set.univ : Set (Set S)).Finite := Set.toFinite _
  let F : Finset (Set S) := hfin.toFinset.filter fun Y => Y ∈ loopSet A ∧ Z ⊆ Y
  have hFne : F.Nonempty := ⟨Z, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr trivial, hZ, le_rfl⟩⟩
  obtain ⟨Z', hZ'F, hZ'max⟩ :=
    Finset.exists_max_image F (fun Y => (Set.toFinite Y).toFinset.card) hFne
  have hZ'mem := (Finset.mem_filter.mp hZ'F).2
  refine ⟨Z', mem_sccSet_iff_maximal.mpr ⟨hZ'mem.1, fun Y hY hsub => ?_⟩, hZ'mem.2⟩
  have hYF : Y ∈ F :=
    Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr trivial, hY, hZ'mem.2.trans hsub⟩
  have hcard : (Set.toFinite Y).toFinset.card ≤ (Set.toFinite Z').toFinset.card := hZ'max Y hYF
  have hsub_fin : (Set.toFinite Z').toFinset ⊆ (Set.toFinite Y).toFinset := by
    intro s hs
    exact (Set.toFinite Y).mem_toFinset.mpr (hsub ((Set.toFinite Z').mem_toFinset.mp hs))
  have heq_fin : (Set.toFinite Z').toFinset = (Set.toFinite Y).toFinset :=
    Finset.eq_of_subset_of_card_le hsub_fin hcard
  intro s hs
  exact (Set.toFinite Z').mem_toFinset.mp (heq_fin ▸ (Set.toFinite Y).mem_toFinset.mpr hs)

/-- Adjoining a path starting and ending inside a loop `Z` produces a loop. -/
private theorem loopSet_union_path [Finite S] {A : DA S X} {Z : Set S} (hZ : Z ∈ loopSet A)
    {z : S} (hz : z ∈ Z) {w : List X} (hzw : A.mtr z w ∈ Z) :
    Z ∪ visitedStates A z w ∈ loopSet A := by
  obtain ⟨⟨u, hu⟩, hconn⟩ := mem_loopSet_iff.mp hZ
  rw [mem_loopSet_iff]
  refine ⟨⟨u, Or.inl hu⟩, fun s hs s' hs' => ?_⟩
  have htoZ : ∃ w₁ : List X, A.mtr s w₁ ∈ Z ∧
      visitedStates A s w₁ ⊆ Z ∪ visitedStates A z w := by
    rcases hs with hsZ | hsV
    · refine ⟨[], by simpa [FLTS.mtr_nil_eq] using hsZ, fun t ht => ?_⟩
      obtain ⟨v', hv', rfl⟩ := mem_visitedStates.mp ht
      rw [List.prefix_nil.mp hv', FLTS.mtr_nil_eq]
      exact Or.inl hsZ
    · obtain ⟨v₁, ⟨v₂, hv12⟩, rfl⟩ := mem_visitedStates.mp hsV
      refine ⟨v₂, ?_, fun t ht => ?_⟩
      · rw [← FLTS.mtr_append_eq, hv12]; exact hzw
      · obtain ⟨v', hv', rfl⟩ := mem_visitedStates.mp ht
        rw [← FLTS.mtr_append_eq]
        have hpref : v₁ ++ v' <+: w := by
          rcases hv' with ⟨r, rfl⟩
          exact ⟨r, by rw [List.append_assoc, hv12]⟩
        exact Or.inr (mem_visitedStates.mpr ⟨v₁ ++ v', hpref, rfl⟩)
  have hfromZ : ∃ a ∈ Z, ∃ w₂ : List X, A.mtr a w₂ = s' ∧
      visitedStates A a w₂ ⊆ Z ∪ visitedStates A z w := by
    rcases hs' with hs'Z | hs'V
    · refine ⟨s', hs'Z, [], FLTS.mtr_nil_eq, fun t ht => ?_⟩
      obtain ⟨u', hu', rfl⟩ := mem_visitedStates.mp ht
      rw [List.prefix_nil.mp hu', FLTS.mtr_nil_eq]
      exact Or.inl hs'Z
    · obtain ⟨v', hv', rfl⟩ := mem_visitedStates.mp hs'V
      refine ⟨z, hz, v', rfl, fun t ht => ?_⟩
      obtain ⟨u', hu', rfl⟩ := mem_visitedStates.mp ht
      exact Or.inr (mem_visitedStates.mpr ⟨u', hu'.trans hv', rfl⟩)
  obtain ⟨w₁, hw₁Z, hw₁sub⟩ := htoZ
  obtain ⟨a, haZ, w₂, hw₂eq, hw₂sub⟩ := hfromZ
  obtain ⟨wm, hwmne, hwmend, hwmin⟩ := hconn (A.mtr s w₁) hw₁Z a haZ
  refine ⟨w₁ ++ (wm ++ w₂), by simp [hwmne], ?_, ?_⟩
  · rw [FLTS.mtr_append_eq, FLTS.mtr_append_eq, hwmend, hw₂eq]
  · intro u' hu'
    have hsub : visitedStates A s (w₁ ++ (wm ++ w₂)) ⊆ Z ∪ visitedStates A z w := by
      rw [visitedStates_append, visitedStates_append, hwmend]
      refine Set.union_subset hw₁sub (Set.union_subset ?_ hw₂sub)
      intro t ht
      obtain ⟨v', hv', rfl⟩ := mem_visitedStates.mp ht
      exact Or.inl (hwmin v' hv')
    exact hsub (mem_visitedStates.mpr ⟨u', hu', rfl⟩)

/-- **Property 3.1 (`pro.scc1`)**: If `Z ∈ SCC_A` and `z, δ(z, w) ∈ Z`, then
`δ(z, w') ∈ Z` for all `w' ⊑ w`. -/
theorem scc_closed_between [Finite S] {A : DA S X} {Z : Set S} (hZ : Z ∈ sccSet A)
    {z : S} (hz : z ∈ Z) {w : List X} (hzw : A.mtr z w ∈ Z) {w' : List X} (hw' : w' <+: w) :
    A.mtr z w' ∈ Z := by
  have hunion : Z ∪ visitedStates A z w ∈ loopSet A := loopSet_union_path hZ.1 hz hzw
  have hle : Z ∪ visitedStates A z w ⊆ Z :=
    (mem_sccSet_iff_maximal.mp hZ).2 hunion Set.subset_union_left
  exact hle (Or.inr (mem_visitedStates.mpr ⟨w', hw', rfl⟩))

/-- The condensation relation `↦` is asymmetric on `SCC_A`. -/
theorem reachesSet_asymm [Finite S] {A : DA S X} {Z₁ Z₂ : Set S}
    (h₁ : Z₁ ∈ sccSet A) (h₂ : Z₂ ∈ sccSet A)
    (h12 : reachesSet A Z₁ Z₂) : ¬reachesSet A Z₂ Z₁ := by
  rintro ⟨_, s₂, hs₂, w₂, hw₂⟩
  obtain ⟨hne, s₁, hs₁, w₁, hw₁⟩ := h12
  obtain ⟨-, hc₂⟩ := mem_loopSet_iff.mp h₂.1
  obtain ⟨u, -, huend, -⟩ := hc₂ (A.mtr s₁ w₁) hw₁ s₂ hs₂
  have hback : A.mtr s₁ (w₁ ++ u ++ w₂) ∈ Z₁ := by
    rw [FLTS.mtr_append_eq, FLTS.mtr_append_eq, huend]
    exact hw₂
  have hmid : A.mtr s₁ w₁ ∈ Z₁ :=
    scc_closed_between h₁ hs₁ hback ((List.prefix_append w₁ u).trans (List.prefix_append _ w₂))
  exact Set.disjoint_left.mp (disjoint_of_mem_sccSet_ne h₁ h₂ hne) hmid hw₁

/-- The condensation relation `↦` is transitive on `SCC_A`. -/
theorem reachesSet_trans [Finite S] {A : DA S X} {Z₁ Z₂ Z₃ : Set S}
    (h₁ : Z₁ ∈ sccSet A) (h₂ : Z₂ ∈ sccSet A) (h₃ : Z₃ ∈ sccSet A)
    (h12 : reachesSet A Z₁ Z₂) (h23 : reachesSet A Z₂ Z₃) : reachesSet A Z₁ Z₃ := by
  obtain ⟨hne12, s₁, hs₁, w₁, hw₁⟩ := h12
  obtain ⟨hne23, s₂, hs₂, w₂, hw₂⟩ := h23
  obtain ⟨-, hc₂⟩ := mem_loopSet_iff.mp h₂.1
  obtain ⟨u, -, huend, -⟩ := hc₂ (A.mtr s₁ w₁) hw₁ s₂ hs₂
  have hreach : ∃ s ∈ Z₁, ∃ w : List X, A.mtr s w ∈ Z₃ :=
    ⟨s₁, hs₁, w₁ ++ u ++ w₂, by rw [FLTS.mtr_append_eq, FLTS.mtr_append_eq, huend]; exact hw₂⟩
  refine ⟨?_, hreach⟩
  rintro rfl
  exact reachesSet_asymm h₁ h₂ ⟨hne12, s₁, hs₁, w₁, hw₁⟩ ⟨hne23, s₂, hs₂, w₂, hw₂⟩

/-- **Property 3.2 (`pro.scc2`)**: If `Z ∈ SCC_A^t` and `z ∈ Z`, then `δ(z, w) ∈ Z` for all
`w ∈ X^*`. -/
theorem terminalScc_closed [Finite S] {A : DA S X} {Z : Set S} (hZ : Z ∈ terminalSccSet A)
    {z : S} (hz : z ∈ Z) (w : List X) : A.mtr z w ∈ Z := by
  by_contra hnot
  cases w with
  | nil => exact hnot (by simpa [FLTS.mtr_nil_eq] using hz)
  | cons x xs =>
    obtain ⟨⟨u, hu⟩, hconn⟩ := mem_loopSet_iff.mp hZ.1.1
    obtain ⟨v, -, hvend, -⟩ := hconn (A.mtr A.start u) hu z hz
    let ξ : ωSequence X := (u ++ v ++ (x :: xs)) ++ω ωSequence.const x
    let Z₀ : Set S := (A.run ξ).infOcc
    have hZ₀ : Z₀ ∈ loopSet A := mem_loopSet.mpr ⟨ξ, rfl⟩
    obtain ⟨Z', hZ'scc, hZ₀sub⟩ := exists_sccSet_superset hZ₀
    obtain ⟨t, ht₀⟩ := infOcc_nonempty A ξ
    obtain ⟨k, hk, hkt⟩ := Filter.frequently_atTop.mp ht₀ (u ++ v ++ (x :: xs)).length
    let w' : List X := (ωSequence.const x).take (k - (u ++ v ++ (x :: xs)).length)
    have hmtr_end : A.mtr z ((x :: xs) ++ w') ∈ Z' := by
      have hrun := run_append_right A (u ++ v ++ (x :: xs)) (ωSequence.const x)
        (k - (u ++ v ++ (x :: xs)).length)
      have hkeq : (u ++ v ++ (x :: xs)).length + (k - (u ++ v ++ (x :: xs)).length) = k := by omega
      rw [hkeq, hkt] at hrun
      have hr2 := DA.mtr_extract_eq_run
        (da := shiftStart A (A.mtr A.start (u ++ v ++ (x :: xs))))
        (xs := ωSequence.const x) (n := k - (u ++ v ++ (x :: xs)).length)
      rw [extract_eq_take, shiftStart_start, shiftStart_mtr] at hr2
      have hstart : A.mtr A.start (u ++ v ++ (x :: xs)) = A.mtr z (x :: xs) := by
        rw [FLTS.mtr_append_eq, FLTS.mtr_append_eq, hvend]
      have hval : A.mtr z ((x :: xs) ++ w') = t := by
        rw [FLTS.mtr_append_eq, ← hstart]
        exact hr2.trans hrun.symm
      rw [hval]
      exact hZ₀sub ht₀
    by_cases heq : Z = Z'
    · subst heq
      exact hnot (scc_closed_between hZ.1 hz hmtr_end (List.prefix_append (x :: xs) w'))
    · exact hZ.2 Z' hZ'scc heq ⟨heq, z, hz, (x :: xs) ++ w', hmtr_end⟩

/-- Characterization of terminal SCCs among loops: a loop `Z ∈ LOOP_A` is in `SCC_A^t` iff
`Z` is closed under all transitions. -/
theorem mem_terminalSccSet_iff_closed [Finite S] {A : DA S X} {Z : Set S} (hZ : Z ∈ loopSet A) :
    Z ∈ terminalSccSet A ↔ ∀ z ∈ Z, ∀ w : List X, A.mtr z w ∈ Z := by
  constructor
  · intro ht z hz w
    exact terminalScc_closed ht hz w
  · intro hclosed
    have hscc : Z ∈ sccSet A := by
      refine ⟨hZ, fun Z' hZ' => ?_⟩
      by_cases hdisj : Disjoint Z' Z
      · exact Or.inr hdisj
      · rw [Set.not_disjoint_iff] at hdisj
        obtain ⟨p, hp', hp⟩ := hdisj
        refine Or.inl fun z' hz' => ?_
        obtain ⟨-, hc'⟩ := mem_loopSet_iff.mp hZ'
        obtain ⟨w, -, rfl, -⟩ := hc' p hp' z' hz'
        exact hclosed p hp w
    refine ⟨hscc, fun Z' hZ' hne hreach => ?_⟩
    obtain ⟨-, s, hs, w, hw⟩ := hreach
    have hwZ : A.mtr s w ∈ Z := hclosed s hs w
    exact Set.disjoint_left.mp (disjoint_of_mem_sccSet_ne hscc hZ' hne) hwZ hw

/-- Every non-terminal loop has a state and a finite word leaving the loop. -/
theorem exists_exit_of_not_mem_terminalScc [Finite S] {A : DA S X} {Z : Set S}
    (hZ : Z ∈ loopSet A) (hnt : Z ∉ terminalSccSet A) :
    ∃ s' ∈ Z, ∃ u : List X, A.mtr s' u ∉ Z := by
  rw [mem_terminalSccSet_iff_closed hZ] at hnt
  push Not at hnt
  exact hnt

/-! ### Theorem 4 (`th.termloop`), Lemma 5 (`l.open`), and Lemma 6 (`l.meagre`) -/

/-- **Theorem 4.1 (`th.termloop1`)**: If `Z ∈ SCC_A^t` and `s ∈ Z`, then `V_{(s; Z)}^ω` is
dense in `X^ω`, i.e., `C(V_{(s; Z)}^ω) = X^ω`. -/
theorem dense_loopCompleting_omegaPow_of_mem_terminalScc [Finite S] [Inhabited X]
    {A : DA S X} {Z : Set S} {s : S} (hZ : Z ∈ terminalSccSet A) (hs : s ∈ Z) :
    Dense ((loopCompleting A s Z)^ω).toSet ∧ ((loopCompleting A s Z)^ω).closure = ⊤ := by
  have hdense : Dense ((loopCompleting A s Z)^ω).toSet := by
    rw [dense_iff_pref_eq_univ, pref_loopCompleting_omegaPow hZ.1.1]
    exact Set.eq_univ_iff_forall.mpr fun w w' _ => terminalScc_closed hZ hs w'
  refine ⟨hdense, ?_⟩
  apply ωLanguage.mem_ext
  intro ξ
  rw [iff_true_intro (ωLanguage.mem_top ξ), iff_true]
  exact hdense ξ

/-- **Theorem 4.2 (`th.termloop2`)**: If `Z ∈ LOOP_A` and `Z ∉ SCC_A^t`, then `V_{(s; Z)}^ω`
is nowhere dense in `X^ω`. -/
theorem isNowhereDense_loopCompleting_omegaPow_of_not_mem_terminalScc [Finite S] [Inhabited X]
    {A : DA S X} {Z : Set S} {s : S} (hZ : Z ∈ loopSet A) (hnt : Z ∉ terminalSccSet A) :
    IsNowhereDense ((loopCompleting A s Z)^ω).toSet := by
  rw [isNowhereDense_iff_pref, pref_loopCompleting_omegaPow hZ]
  intro w hw
  obtain ⟨s', hs', u, hu⟩ := exists_exit_of_not_mem_terminalScc hZ hnt
  have hsw : A.mtr s w ∈ Z := hw w (List.prefix_refl w)
  obtain ⟨-, hconn⟩ := mem_loopSet_iff.mp hZ
  obtain ⟨v, -, hv, -⟩ := hconn (A.mtr s w) hsw s' hs'
  refine ⟨v ++ u, fun hmem => ?_⟩
  have hstay := hmem (w ++ (v ++ u)) (List.prefix_refl _)
  rw [FLTS.mtr_append_eq, FLTS.mtr_append_eq, hv] at hstay
  exact hu hstay

/-- **Lemma 5 (`l.open`, identities)**: If `Z ∈ SCC_A^t`, then
`L(A, 2^Z) = {ξ | Inf(A; ξ) ∩ Z ≠ ∅} = {w | δ(s₀, w) ∈ Z} · X^ω`. -/
theorem mullerLang_powerset_terminalScc [Finite S] {A : DA S X} {Z : Set S}
    (hZ : Z ∈ terminalSccSet A) :
    mullerLang A (Set.powerset Z) =
        ωLanguage.ofSet { ξ : ωSequence X | ((A.run ξ).infOcc ∩ Z).Nonempty } ∧
      mullerLang A (Set.powerset Z) =
        reachSetLang A Z * (⊤ : ωLanguage X) := by
  have h1 : mullerLang A (Set.powerset Z) =
      ωLanguage.ofSet { ξ : ωSequence X | ((A.run ξ).infOcc ∩ Z).Nonempty } := by
    apply ωLanguage.mem_ext
    intro ξ
    rw [mem_mullerLang]
    change (A.run ξ).infOcc ⊆ Z ↔ ((A.run ξ).infOcc ∩ Z).Nonempty
    constructor
    · intro hsub
      obtain ⟨z, hz⟩ := infOcc_nonempty A ξ
      exact ⟨z, hz, hsub hz⟩
    · rintro ⟨z, hzInf, hzZ⟩ s hsInf
      obtain ⟨m, -, hmz⟩ := Filter.frequently_atTop.mp hzInf 0
      obtain ⟨n, hnm, hns⟩ := Filter.frequently_atTop.mp hsInf m
      have hm := mtr_extract_eq_run_add A ξ hnm
      rw [hmz, hns] at hm
      exact hm ▸ terminalScc_closed hZ hzZ (ξ.extract m n)
  have h2 : mullerLang A (Set.powerset Z) = reachSetLang A Z * (⊤ : ωLanguage X) := by
    apply ωLanguage.mem_ext
    intro ξ
    rw [mem_mullerLang, mem_hmul]
    change (A.run ξ).infOcc ⊆ Z ↔ ∃ w ∈ reachSetLang A Z,
      ∃ η ∈ (⊤ : ωLanguage X), w ++ω η = ξ
    constructor
    · intro hsub
      obtain ⟨z, hz⟩ := infOcc_nonempty A ξ
      obtain ⟨n, -, hn⟩ := Filter.frequently_atTop.mp hz 0
      refine ⟨ξ.take n, ?_, ξ.drop n, ωLanguage.mem_top _, append_take_drop n ξ⟩
      rw [mem_reachSetLang, ← extract_eq_take, DA.mtr_extract_eq_run, hn]
      exact hsub hz
    · rintro ⟨w, hw, η, -, rfl⟩ s hsInf
      obtain ⟨n, hnw, hns⟩ := Filter.frequently_atTop.mp hsInf w.length
      have hrun := run_append_right A w η (n - w.length)
      have hneq : w.length + (n - w.length) = n := by omega
      rw [hneq, hns] at hrun
      have hr := DA.mtr_extract_eq_run
        (da := shiftStart A (A.mtr A.start w)) (xs := η) (n := n - w.length)
      rw [shiftStart_start, shiftStart_mtr, ← hrun] at hr
      exact hr ▸ terminalScc_closed hZ (mem_reachSetLang.mp hw) (η.extract 0 (n - w.length))
  exact ⟨h1, h2⟩

/-- **Lemma 5 (`l.open`, openness)**: If `Z ∈ SCC_A^t`, then `L(A, 2^Z)` is open in `X^ω`. -/
theorem isOpen_mullerLang_powerset_terminalScc [Finite S] {A : DA S X} {Z : Set S}
    (hZ : Z ∈ terminalSccSet A) :
    IsOpen (mullerLang A (Set.powerset Z)).toSet := by
  rw [(mullerLang_powerset_terminalScc hZ).2]
  exact isOpen_hmul_top _

/-- **Lemma 6 (`l.meagre`)**: If `T ∩ SCC_A^t = ∅`, then `L(A, T)` is meagre (of first Baire
category) in `X^ω`. -/
theorem isMeagre_mullerLang_of_disjoint_terminalScc [Finite S] [Countable X] [Inhabited X]
    {A : DA S X} {T : Set (Set S)} (hdisj : Disjoint T (terminalSccSet A)) :
    IsMeagre (mullerLang A T).toSet := by
  have heq_loop : mullerLang A T = mullerLang A (T ∩ loopSet A) := by
    apply le_antisymm
    · rw [mullerLang_le_iff]; intro Z hZ; exact ⟨⟨hZ.1, hZ.2⟩, hZ.2⟩
    · rw [mullerLang_le_iff]; intro Z hZ; exact ⟨hZ.1.1, hZ.2⟩
  rw [heq_loop, mullerLang_eq_iSup_decomp]
  have hset : (⨆ Z ∈ T ∩ loopSet A, ⨆ s ∈ Z,
      reachLang A s * (loopCompleting A s Z)^ω).toSet =
      ⋃ Z ∈ T ∩ loopSet A, ⋃ s ∈ Z, ⋃ w ∈ (reachLang A s : Set (List X)),
        (({w} : Language X) * (loopCompleting A s Z)^ω).toSet := by
    ext ξ
    simp only [← mem_def, ωLanguage.mem_iSup, mem_hmul, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨Z, hZ, s, hs, w, hw, η, hη, rfl⟩
      exact ⟨Z, hZ, s, hs, w, hw, w, rfl, η, hη, rfl⟩
    · rintro ⟨Z, hZ, s, hs, w, hw, u, hu, η, hη, rfl⟩
      have huw : u = w := hu
      exact ⟨Z, hZ, s, hs, w, hw, η, hη, huw ▸ rfl⟩
  rw [hset]
  refine isMeagre_biUnion (Set.to_countable _) fun Z hZ => ?_
  refine isMeagre_biUnion (Set.to_countable _) fun s _ => ?_
  refine isMeagre_biUnion (Set.to_countable _) fun w _ => ?_
  have hnt : Z ∉ terminalSccSet A := Set.disjoint_left.mp hdisj hZ.1
  exact (isNowhereDense_prepend w
    (isNowhereDense_loopCompleting_omegaPow_of_not_mem_terminalScc hZ.2 hnt)).isMeagre

end Papers.arxiv_2501_15192
