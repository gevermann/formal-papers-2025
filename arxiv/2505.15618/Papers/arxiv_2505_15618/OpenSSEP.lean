module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.SpinConfiguration
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_2505_15618.MarkovDetailedBalance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Equilibrium Steady States and Open Boundary Exclusion Processes (`arXiv:2505.15618v1`)

Formalization of Sections 1.2 and 2.5 (plus the open ASEP carrier of Section 3.3) of Bernard
Derrida, *Lecture notes on large deviations in non-equilibrium diffusive systems*
(`arXiv:2505.15618v1`, SciPost Phys. Lect. Notes 106 (2025),
DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under standard Lean axioms:

1. **Observables on `Fin L → Bool`**: particle number `occCount` and position moment `posMoment`,
   with increments under `ProbabilityTheory.setCoord` and `ProbabilityTheory.swapCoord`.
2. **Open ASEP/SSEP generators** (Section 2.5 `\label{SSEP-sec}`, Section 3.3): `ssepSiteGenerator`,
   `ssepLeftGenerator`, `ssepRightGenerator`, `asepBondGenerator`, `ssepBondGenerator`,
   `asepBulkGenerator`, `ssepBulkGenerator`, `asepGenerator`, and `ssepGenerator`.
3. **Detailed balance & non-equilibrium** (Section 2.5):
   bulk detailed balance for particle-number energies, boundary criteria, equilibrium condition
   `α * β = γ * δ` at `βeq = -(Real.log (α / γ) / e₀)`, and universal failure on `L = 2` whenever
   `α * β ≠ γ * δ`.
4. **Non-equilibrium steady state & weak contact** (Section 1.2): Dirichlet-form uniqueness of the
   connected detailed-balance Gibbs stationary state, general finite-state weak left- and
   right-contact steady-state convergence `P ε → gibbsProb`, general-`L` (`L ≥ 1`) open SSEP
   single-reservoir connectedness and weak-contact steady-state convergence, explicit `L = 1` steady
   state `ssepOneSteadyProb`, non-invariance under `(α, γ) ↦ (2 * α, 2 * γ)` when `α * β ≠ γ * δ`,
   and explicit `L = 1` weak-contact limits.

## Main declarations

- Observables: `occCount`, `occCount_setCoord_true`, `occCount_setCoord_false`,
  `occCount_swapCoord`, `posMoment`, `posMoment_setCoord_zero`, `posMoment_setCoord_last`,
  `posMoment_swapCoord_succ`.
- Generators: `ssepSiteGenerator`, `ssepLeftGenerator`, `ssepRightGenerator`, `asepBondGenerator`,
  `ssepBondGenerator`, `asepBulkGenerator`, `ssepBulkGenerator`, `asepGenerator`, `ssepGenerator`.
- Section 2.5: `hasDetailedBalance_ssepBulkGenerator`, `hasDetailedBalance_ssepLeftGenerator_iff`,
  `hasDetailedBalance_ssepRightGenerator_iff`, `exists_common_temp_ssep_iff`,
  `hasDetailedBalance_ssepGenerator_of_mul_eq`, `ssepGenerator_mulVec_gibbsProb_eq_zero_of_mul_eq`,
  `not_hasDetailedBalance_ssepGenerator_two_of_ne`.
- Section 1.2: `eq_gibbsProb_of_mulVec_eq_zero_of_connected`,
  `tendsto_weakLeftContact_steadyProb_gibbsProb`, `tendsto_weakRightContact_steadyProb_gibbsProb`,
  `connected_ssepBulk_add_rightGenerator`, `tendsto_weakLeftContact_ssepSteadyProb_gibbsProb`,
  `ssepOneSteadyProb`, `ssepGenerator_one_mulVec_ssepOneSteadyProb`,
  `ssepOneSteadyProb_rescale_left_ne`, `tendsto_ssepOneSteadyProb_weakLeftContact`,
  `tendsto_ssepOneSteadyProb_weakRightContact`.

## Source correspondence

- `main.tex` (`arXiv:2505.15618v1`):
  - Section 1.2 (lines 192–212): `eq_gibbsProb_of_mulVec_eq_zero_of_connected`,
    `tendsto_weakLeftContact_steadyProb_gibbsProb`,
    `tendsto_weakRightContact_steadyProb_gibbsProb`, `connected_ssepBulk_add_rightGenerator`,
    `tendsto_weakLeftContact_ssepSteadyProb_gibbsProb`, `ssepOneSteadyProb`,
    `ssepGenerator_one_mulVec_ssepOneSteadyProb`, `ssepOneSteadyProb_rescale_left_ne`,
    `tendsto_ssepOneSteadyProb_weakLeftContact`, `tendsto_ssepOneSteadyProb_weakRightContact`.
  - Section 2.5 `\label{SSEP-sec}`, `\label{condition2}` (lines 370–413):
    `ssepLeftGenerator`, `ssepRightGenerator`, `ssepBulkGenerator`, `ssepGenerator`,
    `hasDetailedBalance_ssepBulkGenerator`, `hasDetailedBalance_ssepLeftGenerator_iff`,
    `hasDetailedBalance_ssepRightGenerator_iff`, `exists_common_temp_ssep_iff`,
    `hasDetailedBalance_ssepGenerator_of_mul_eq`, `not_hasDetailedBalance_ssepGenerator_two_of_ne`.
  - Section 3.3 (lines 585–595): `asepBondGenerator`, `asepBulkGenerator`, `asepGenerator`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix Topology

/-! ### Occupation and Position Observables on `Fin L → Bool` -/

section Observables

/-- Total particle number `∑ i : Fin L, occInd (c i)` of a configuration `c : Fin L → Bool`. -/
noncomputable def occCount {L : ℕ} (c : Fin L → Bool) : ℝ := ∑ i : Fin L, occInd (c i)
theorem occCount_def {L : ℕ} (c : Fin L → Bool) : occCount c = ∑ i : Fin L, occInd (c i) := rfl

private theorem occCount_setCoord {L : ℕ} (c : Fin L → Bool) (i : Fin L) (b : Bool) :
    occCount (setCoord c i b) = occCount c + (occInd b - occInd (c i)) := by
  simp only [occCount_def]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ occInd (setCoord c i b j)) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ occInd (c j)) (Finset.mem_univ i), setCoord_same,
    Finset.sum_congr rfl fun j hj ↦ by rw [setCoord_of_ne c b (Finset.ne_of_mem_erase hj)]]
  ring

/-- `occCount` increases by `1` when an empty site `i` (`c i = false`) becomes occupied. -/
theorem occCount_setCoord_true {L : ℕ} {c : Fin L → Bool} {i : Fin L} (hi : c i = false) :
    occCount (setCoord c i true) = occCount c + 1 := by
  rw [occCount_setCoord, hi, occInd_true, occInd_false, sub_zero]

/-- `occCount` decreases by `1` when an occupied site `i` (`c i = true`) becomes empty. -/
theorem occCount_setCoord_false {L : ℕ} {c : Fin L → Bool} {i : Fin L} (hi : c i = true) :
    occCount (setCoord c i false) = occCount c - 1 := by
  rw [occCount_setCoord, hi, occInd_false, occInd_true]; ring

/-- `occCount` is preserved by swapping any two coordinates `i` and `j`. -/
@[simp, grind =]
theorem occCount_swapCoord {L : ℕ} (i j : Fin L) (c : Fin L → Bool) :
    occCount (swapCoord i j c) = occCount c := by
  simp only [occCount_def, swapCoord_def, Function.comp_apply]
  exact Fintype.sum_equiv (@Equiv.swap (Fin L) (Classical.decEq (Fin L)) i j)
    (fun k ↦ occInd (c ((@Equiv.swap (Fin L) (Classical.decEq (Fin L)) i j) k)))
    (fun k ↦ occInd (c k)) (fun _ ↦ rfl)

/-- First position moment `∑ i : Fin L, (i.1 : ℝ) * occInd (c i)` on `Fin L → Bool`. -/
noncomputable def posMoment {L : ℕ} (c : Fin L → Bool) : ℝ := ∑ i : Fin L, (i.1 : ℝ) * occInd (c i)
theorem posMoment_def {L : ℕ} (c : Fin L → Bool) :
    posMoment c = ∑ i : Fin L, (i.1 : ℝ) * occInd (c i) := rfl

private theorem posMoment_setCoord {L : ℕ} (c : Fin L → Bool) (i : Fin L) (b : Bool) :
    posMoment (setCoord c i b) = posMoment c + (i.1 : ℝ) * (occInd b - occInd (c i)) := by
  simp only [posMoment_def]
  rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ (j.1 : ℝ) * occInd (setCoord c i b j)) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ (j.1 : ℝ) * occInd (c j)) (Finset.mem_univ i),
    setCoord_same,
    Finset.sum_congr rfl fun j hj ↦ by rw [setCoord_of_ne c b (Finset.ne_of_mem_erase hj)]]
  ring

/-- Updating coordinate `0 : Fin L` leaves `posMoment` unchanged. -/
@[simp, grind =]
theorem posMoment_setCoord_zero {L : ℕ} [NeZero L] (c : Fin L → Bool) (b : Bool) :
    posMoment (setCoord c 0 b) = posMoment c := by rw [posMoment_setCoord]; simp

/-- Flipping the right-boundary site `L - 1` adds `(L - 1 : ℝ)` when empty and subtracts
`(L - 1 : ℝ)` when occupied. -/
theorem posMoment_setCoord_last {L : ℕ} [NeZero L] (c : Fin L → Bool) :
    posMoment (setCoord c ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
        (!c ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩)) =
      if c ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ then posMoment c - (L - 1 : ℝ)
      else posMoment c + (L - 1 : ℝ) := by
  have hcast : ((L - 1 : ℕ) : ℝ) = (L - 1 : ℝ) := by rw [Nat.cast_sub NeZero.one_le, Nat.cast_one]
  rw [posMoment_setCoord]
  cases c ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ <;> simp [hcast]; ring

/-- Occupying an empty right-boundary site `L - 1` adds `(L - 1 : ℝ)` to `posMoment`. -/
theorem posMoment_setCoord_last_true {L : ℕ} [NeZero L] {c : Fin L → Bool}
    (hc : c ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ = false) :
    posMoment (setCoord c ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ true) =
      posMoment c + (L - 1 : ℝ) := by simpa [hc] using posMoment_setCoord_last c

/-- Emptying an occupied right-boundary site `L - 1` subtracts `(L - 1 : ℝ)` from `posMoment`. -/
theorem posMoment_setCoord_last_false {L : ℕ} [NeZero L] {c : Fin L → Bool}
    (hc : c ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ = true) :
    posMoment (setCoord c ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ false) =
      posMoment c - (L - 1 : ℝ) := by simpa [hc] using posMoment_setCoord_last c

/-- A rightward particle hop across `(k, k + 1)` (`c k = true`, `c (k + 1) = false`) increases
`posMoment` by `1`. -/
theorem posMoment_swapCoord_succ {L : ℕ} (k : Fin (L - 1)) {c : Fin L → Bool}
    (hi : c ⟨k.1, by omega⟩ = true) (hj : c ⟨k.1 + 1, by omega⟩ = false) :
    posMoment (swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ c) = posMoment c + 1 := by
  let i : Fin L := ⟨k.1, by omega⟩; let j : Fin L := ⟨k.1 + 1, by omega⟩
  have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [i, j] at this; omega
  have hswap : swapCoord i j c = setCoord (setCoord c i false) j true := by
    ext m; by_cases hmj : m = j
    · subst hmj; simp [i, j, hi]
    · by_cases hmi : m = i
      · subst hmi; simp [setCoord_of_ne _ _ hij, i, j, hj]
      · rw [swapCoord_of_ne c hmi hmj, setCoord_of_ne _ _ hmj, setCoord_of_ne _ _ hmi]
  change posMoment (swapCoord i j c) = posMoment c + 1
  have hi' : c i = true := hi
  have hj' : setCoord c i false j = false := by rw [setCoord_of_ne _ _ hij.symm]; exact hj
  rw [hswap, posMoment_setCoord, posMoment_setCoord, hj', hi', occInd_true, occInd_false]
  simp only [i, j, Nat.cast_add, Nat.cast_one]; ring

end Observables

/-! ### Section 2.5 & Section 3.3: Boundary and Bulk ASEP/SSEP Markov Generators -/

section Generators

private theorem sum_two_support {S : Type*} [Fintype S] (f : S → ℝ) {a b : S}
    (hba : b ≠ a) (h0 : ∀ x, x ≠ a → x ≠ b → f x = 0) : ∑ x : S, f x = f a + f b := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩),
    Finset.sum_eq_zero fun x hx ↦
      h0 x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx),
    add_zero]

/-- Single-site birth-death generator at site `i : Fin L` with entry rate `rIn` and exit rate
`rOut`. -/
noncomputable def ssepSiteGenerator (L : ℕ) (i : Fin L) (rIn rOut : ℝ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℝ := fun c' c ↦
  if c' = c then if c i then -rOut else -rIn
  else if c' = setCoord c i (!c i) then if c i then rOut else rIn else 0

theorem ssepSiteGenerator_def (L : ℕ) (i : Fin L) (rIn rOut : ℝ) (c' c : Fin L → Bool) :
    ssepSiteGenerator L i rIn rOut c' c =
      if c' = c then if c i then -rOut else -rIn
      else if c' = setCoord c i (!c i) then if c i then rOut else rIn else 0 := rfl

@[simp, grind =]
theorem ssepSiteGenerator_diag (L : ℕ) (i : Fin L) (rIn rOut : ℝ) (c : Fin L → Bool) :
    ssepSiteGenerator L i rIn rOut c c = if c i then -rOut else -rIn := by simp [ssepSiteGenerator]

theorem ssepSiteGenerator_flip (L : ℕ) (i : Fin L) (rIn rOut : ℝ) (c : Fin L → Bool) :
    ssepSiteGenerator L i rIn rOut (setCoord c i (!c i)) c = if c i then rOut else rIn := by
  have hne : setCoord c i (!c i) ≠ c := fun h ↦ by simpa using congrFun h i
  simp [ssepSiteGenerator, hne]

theorem ssepSiteGenerator_of_ne (L : ℕ) (i : Fin L) (rIn rOut : ℝ) {c' c : Fin L → Bool}
    (h1 : c' ≠ c) (h2 : c' ≠ setCoord c i (!c i)) : ssepSiteGenerator L i rIn rOut c' c = 0 := by
  simp [ssepSiteGenerator, h1, h2]

/-- `ssepSiteGenerator` is a column-Markov generator whenever `0 ≤ rIn` and `0 ≤ rOut`. -/
theorem isColMarkovGenerator_ssepSiteGenerator (L : ℕ) (i : Fin L) {rIn rOut : ℝ}
    (hIn : 0 ≤ rIn) (hOut : 0 ≤ rOut) :
    IsColMarkovGenerator (ssepSiteGenerator L i rIn rOut) := by
  refine ⟨fun c' c hc'c ↦ ?_, fun c ↦ ?_⟩
  · simp only [ssepSiteGenerator_def, hc'c, ↓reduceIte]; split_ifs <;> linarith
  · have hne : setCoord c i (!c i) ≠ c := fun h ↦ by simpa using congrFun h i
    rw [sum_two_support _ hne fun _ ↦ ssepSiteGenerator_of_ne L i rIn rOut,
      ssepSiteGenerator_diag, ssepSiteGenerator_flip]
    cases c i <;> simp

/-- Left-boundary reservoir generator `M₁` at site `0` with entry rate `α` and exit rate `γ`. -/
noncomputable def ssepLeftGenerator (L : ℕ) [NeZero L] (α γ : ℝ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℝ := ssepSiteGenerator L 0 α γ
theorem ssepLeftGenerator_def (L : ℕ) [NeZero L] (α γ : ℝ) (c' c : Fin L → Bool) :
    ssepLeftGenerator L α γ c' c = ssepSiteGenerator L 0 α γ c' c := rfl
@[simp, grind =]
theorem ssepLeftGenerator_diag (L : ℕ) [NeZero L] (α γ : ℝ) (c : Fin L → Bool) :
    ssepLeftGenerator L α γ c c = if c 0 then -γ else -α := ssepSiteGenerator_diag L 0 α γ c
theorem ssepLeftGenerator_flip (L : ℕ) [NeZero L] (α γ : ℝ) (c : Fin L → Bool) :
    ssepLeftGenerator L α γ (setCoord c 0 (!c 0)) c = if c 0 then γ else α :=
  ssepSiteGenerator_flip L 0 α γ c
theorem ssepLeftGenerator_of_ne (L : ℕ) [NeZero L] (α γ : ℝ) {c' c : Fin L → Bool}
    (h1 : c' ≠ c) (h2 : c' ≠ setCoord c 0 (!c 0)) : ssepLeftGenerator L α γ c' c = 0 :=
  ssepSiteGenerator_of_ne L 0 α γ h1 h2

/-- `ssepLeftGenerator` is a column-Markov generator whenever `0 ≤ α` and `0 ≤ γ`. -/
theorem isColMarkovGenerator_ssepLeftGenerator (L : ℕ) [NeZero L] {α γ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) : IsColMarkovGenerator (ssepLeftGenerator L α γ) :=
  isColMarkovGenerator_ssepSiteGenerator L 0 hα hγ

/-- Right-boundary reservoir generator `M₂` at site `L - 1` with entry rate `δ` and exit rate
`β`. -/
noncomputable def ssepRightGenerator (L : ℕ) [NeZero L] (β δ : ℝ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℝ :=
  ssepSiteGenerator L ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ δ β
theorem ssepRightGenerator_def (L : ℕ) [NeZero L] (β δ : ℝ) (c' c : Fin L → Bool) :
    ssepRightGenerator L β δ c' c =
      ssepSiteGenerator L ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ δ β c' c := rfl
@[simp, grind =]
theorem ssepRightGenerator_diag (L : ℕ) [NeZero L] (β δ : ℝ) (c : Fin L → Bool) :
    ssepRightGenerator L β δ c c =
      if c ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ then -β else -δ :=
  ssepSiteGenerator_diag L ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ δ β c
theorem ssepRightGenerator_flip (L : ℕ) [NeZero L] (β δ : ℝ) (c : Fin L → Bool) :
    ssepRightGenerator L β δ
        (setCoord c ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
          (!c ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩)) c =
      if c ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ then β else δ :=
  ssepSiteGenerator_flip L ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ δ β c
theorem ssepRightGenerator_of_ne (L : ℕ) [NeZero L] (β δ : ℝ) {c' c : Fin L → Bool}
    (h1 : c' ≠ c)
    (h2 : c' ≠ setCoord c ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
      (!c ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩)) :
    ssepRightGenerator L β δ c' c = 0 :=
  ssepSiteGenerator_of_ne L ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ δ β h1 h2

/-- `ssepRightGenerator` is a column-Markov generator whenever `0 ≤ β` and `0 ≤ δ`. -/
theorem isColMarkovGenerator_ssepRightGenerator (L : ℕ) [NeZero L] {β δ : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) : IsColMarkovGenerator (ssepRightGenerator L β δ) :=
  isColMarkovGenerator_ssepSiteGenerator L ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ hδ hβ

/-- Directed bond generator on `(i, j)` with forward (`i → j`) hopping rate `1` and backward
(`j → i`) hopping rate `r`. -/
noncomputable def asepBondGenerator (L : ℕ) (r : ℝ) (i j : Fin L) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℝ := fun c' c ↦
  if c i = c j then 0
  else if c' = c then if c i then -1 else -r
  else if c' = swapCoord i j c then if c i then 1 else r else 0
theorem asepBondGenerator_def (L : ℕ) (r : ℝ) (i j : Fin L) (c' c : Fin L → Bool) :
    asepBondGenerator L r i j c' c =
      if c i = c j then 0
      else if c' = c then if c i then -1 else -r
      else if c' = swapCoord i j c then if c i then 1 else r else 0 := rfl
@[simp, grind =]
theorem asepBondGenerator_diag (L : ℕ) (r : ℝ) (i j : Fin L) (c : Fin L → Bool) :
    asepBondGenerator L r i j c c = if c i = c j then 0 else if c i then -1 else -r := by
  simp [asepBondGenerator]

theorem asepBondGenerator_swap_of_true_false (L : ℕ) (r : ℝ) (i j : Fin L) {c : Fin L → Bool}
    (hi : c i = true) (hj : c j = false) :
    asepBondGenerator L r i j (swapCoord i j c) c = 1 := by
  have hswap : swapCoord i j c ≠ c := fun h ↦ by have h0 := congrFun h i; simp [hi, hj] at h0
  simp [asepBondGenerator, hi, hj, hswap]

theorem asepBondGenerator_swap_of_false_true (L : ℕ) (r : ℝ) (i j : Fin L) {c : Fin L → Bool}
    (hi : c i = false) (hj : c j = true) :
    asepBondGenerator L r i j (swapCoord i j c) c = r := by
  have hswap : swapCoord i j c ≠ c := fun h ↦ by have h0 := congrFun h i; simp [hi, hj] at h0
  simp [asepBondGenerator, hi, hj, hswap]

theorem asepBondGenerator_of_eq (L : ℕ) (r : ℝ) (i j : Fin L) {c : Fin L → Bool}
    (heq : c i = c j) (c' : Fin L → Bool) : asepBondGenerator L r i j c' c = 0 := by
  simp [asepBondGenerator, heq]

theorem asepBondGenerator_of_ne (L : ℕ) (r : ℝ) (i j : Fin L) {c' c : Fin L → Bool}
    (h1 : c' ≠ c) (h2 : c' ≠ swapCoord i j c) : asepBondGenerator L r i j c' c = 0 := by
  simp [asepBondGenerator, h1, h2]

/-- `asepBondGenerator L r i j` is a column-Markov generator whenever `0 ≤ r`. -/
theorem isColMarkovGenerator_asepBondGenerator (L : ℕ) {r : ℝ} (hr : 0 ≤ r) (i j : Fin L) :
    IsColMarkovGenerator (asepBondGenerator L r i j) := by
  refine ⟨fun c' c hc'c ↦ ?_, fun c ↦ ?_⟩
  · simp only [asepBondGenerator_def, hc'c, ↓reduceIte]; split_ifs <;> linarith
  · by_cases heq : c i = c j
    · exact Finset.sum_eq_zero fun c' _ ↦ asepBondGenerator_of_eq L r i j heq c'
    · have hswap : swapCoord i j c ≠ c := fun h ↦
        heq (by simpa only [swapCoord_left] using (congrFun h i).symm)
      rw [sum_two_support _ hswap fun _ ↦ asepBondGenerator_of_ne L r i j, asepBondGenerator_diag]
      cases hci : c i <;> cases hcj : c j
      · exact absurd (hci.trans hcj.symm) heq
      · rw [asepBondGenerator_swap_of_false_true L r i j hci hcj]
        simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · rw [asepBondGenerator_swap_of_true_false L r i j hci hcj]; simp
      · exact absurd (hci.trans hcj.symm) heq

/-- Symmetric nearest-neighbor bond generator on `(i, j)` (`r = 1`). -/
noncomputable def ssepBondGenerator (L : ℕ) (i j : Fin L) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℝ := asepBondGenerator L 1 i j
theorem ssepBondGenerator_def (L : ℕ) (i j : Fin L) :
    ssepBondGenerator L i j = asepBondGenerator L 1 i j := rfl
theorem ssepBondGenerator_of_eq (L : ℕ) (i j : Fin L) {c : Fin L → Bool}
    (heq : c i = c j) (c' : Fin L → Bool) : ssepBondGenerator L i j c' c = 0 :=
  asepBondGenerator_of_eq L 1 i j heq c'
theorem ssepBondGenerator_swap_of_ne (L : ℕ) (i j : Fin L) {c : Fin L → Bool}
    (hne : c i ≠ c j) : ssepBondGenerator L i j (swapCoord i j c) c = 1 := by
  cases hci : c i <;> cases hcj : c j
  · exact absurd (hci.trans hcj.symm) hne
  · exact asepBondGenerator_swap_of_false_true L 1 i j hci hcj
  · exact asepBondGenerator_swap_of_true_false L 1 i j hci hcj
  · exact absurd (hci.trans hcj.symm) hne
theorem ssepBondGenerator_of_ne (L : ℕ) (i j : Fin L) {c' c : Fin L → Bool}
    (h1 : c' ≠ c) (h2 : c' ≠ swapCoord i j c) : ssepBondGenerator L i j c' c = 0 :=
  asepBondGenerator_of_ne L 1 i j h1 h2

/-- `ssepBondGenerator L i j` is a column-Markov generator. -/
theorem isColMarkovGenerator_ssepBondGenerator (L : ℕ) (i j : Fin L) :
    IsColMarkovGenerator (ssepBondGenerator L i j) :=
  isColMarkovGenerator_asepBondGenerator L zero_le_one i j

/-- Bulk ASEP Markov generator on `Fin L → Bool` with rightward rate `1` and leftward rate `r`. -/
noncomputable def asepBulkGenerator (L : ℕ) (r : ℝ) : Matrix (Fin L → Bool) (Fin L → Bool) ℝ :=
  ∑ k : Fin (L - 1), asepBondGenerator L r ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
theorem asepBulkGenerator_def (L : ℕ) (r : ℝ) :
    asepBulkGenerator L r =
      ∑ k : Fin (L - 1), asepBondGenerator L r ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := rfl

/-- `asepBulkGenerator L r` is a column-Markov generator whenever `0 ≤ r`. -/
theorem isColMarkovGenerator_asepBulkGenerator (L : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    IsColMarkovGenerator (asepBulkGenerator L r) :=
  isColMarkovGenerator_sum fun _ _ ↦ isColMarkovGenerator_asepBondGenerator L hr _ _

/-- Bulk SSEP Markov generator `M₀` on `Fin L → Bool`, defined as `asepBulkGenerator L 1`. -/
noncomputable def ssepBulkGenerator (L : ℕ) : Matrix (Fin L → Bool) (Fin L → Bool) ℝ :=
  asepBulkGenerator L 1
theorem ssepBulkGenerator_def (L : ℕ) : ssepBulkGenerator L = asepBulkGenerator L 1 := rfl
theorem ssepBulkGenerator_eq_sum (L : ℕ) :
    ssepBulkGenerator L =
      ∑ k : Fin (L - 1), ssepBondGenerator L ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := rfl

/-- `ssepBulkGenerator L` is a column-Markov generator for every `L : ℕ`. -/
theorem isColMarkovGenerator_ssepBulkGenerator (L : ℕ) :
    IsColMarkovGenerator (ssepBulkGenerator L) :=
  isColMarkovGenerator_asepBulkGenerator L zero_le_one

private theorem ssepBulkGenerator_two_apply (c' c : Fin 2 → Bool) :
    ssepBulkGenerator 2 c' c = ssepBondGenerator 2 0 1 c' c := by
  rw [ssepBulkGenerator_eq_sum, Matrix.sum_apply, Finset.sum_eq_single (0 : Fin 1)]
  · rfl
  · intro b _ hb; exact absurd (Subsingleton.elim b 0) hb
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- Full open-boundary ASEP Markov generator on `Fin L → Bool` (`L ≥ 1`). -/
noncomputable def asepGenerator (L : ℕ) [NeZero L] (r α β γ δ : ℝ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℝ :=
  asepBulkGenerator L r + ssepLeftGenerator L α γ + ssepRightGenerator L β δ
theorem asepGenerator_def (L : ℕ) [NeZero L] (r α β γ δ : ℝ) :
    asepGenerator L r α β γ δ =
      asepBulkGenerator L r + ssepLeftGenerator L α γ + ssepRightGenerator L β δ := rfl

/-- `asepGenerator L r α β γ δ` is a column-Markov generator whenever `0 ≤ r, α, β, γ, δ`. -/
theorem isColMarkovGenerator_asepGenerator (L : ℕ) [NeZero L] {r α β γ δ : ℝ}
    (hr : 0 ≤ r) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    IsColMarkovGenerator (asepGenerator L r α β γ δ) :=
  ((isColMarkovGenerator_asepBulkGenerator L hr).add
    (isColMarkovGenerator_ssepLeftGenerator L hα hγ)).add
    (isColMarkovGenerator_ssepRightGenerator L hβ hδ)

/-- Full open-boundary SSEP Markov generator `M = M₀ + M₁ + M₂` on `Fin L → Bool` (`L ≥ 1`). -/
noncomputable def ssepGenerator (L : ℕ) [NeZero L] (α β γ δ : ℝ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℝ := asepGenerator L 1 α β γ δ
theorem ssepGenerator_def (L : ℕ) [NeZero L] (α β γ δ : ℝ) :
    ssepGenerator L α β γ δ = asepGenerator L 1 α β γ δ := rfl
theorem ssepGenerator_eq_add (L : ℕ) [NeZero L] (α β γ δ : ℝ) :
    ssepGenerator L α β γ δ =
      ssepBulkGenerator L + ssepLeftGenerator L α γ + ssepRightGenerator L β δ := rfl

/-- `ssepGenerator L α β γ δ` is a column-Markov generator whenever `0 ≤ α, β, γ, δ`. -/
theorem isColMarkovGenerator_ssepGenerator (L : ℕ) [NeZero L] {α β γ δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    IsColMarkovGenerator (ssepGenerator L α β γ δ) :=
  isColMarkovGenerator_asepGenerator L zero_le_one hα hβ hγ hδ

end Generators

/-! ### Section 2.5: Detailed Balance and Out-of-Equilibrium Criteria -/

section DetailedBalanceSSEP

private theorem hasDetailedBalance_ssepSiteGenerator_iff (L : ℕ) (i : Fin L)
    (rIn rOut e₀ β : ℝ) :
    HasDetailedBalance (ssepSiteGenerator L i rIn rOut) (fun c ↦ e₀ * occCount c) β ↔
      rIn = rOut * Real.exp (-β * e₀) := by
  have hflip_inv {a b : Fin L → Bool} (h : b = setCoord a i (!a i)) : a = setCoord b i (!b i) := by
    ext j; by_cases hj : j = i <;> simp [hj, h, setCoord_of_ne]
  have hpair {a b : Fin L → Bool} (hb : b = setCoord a i (!a i)) (ha : a i = false) :
      ssepSiteGenerator L i rIn rOut b a = rIn ∧ ssepSiteGenerator L i rIn rOut a b = rOut ∧
        occCount b = occCount a + 1 := by
    refine ⟨by rw [hb]; simpa [ha] using ssepSiteGenerator_flip L i rIn rOut a, ?_, ?_⟩
    · conv_lhs => rw [hflip_inv hb]
      simpa [hb, ha] using ssepSiteGenerator_flip L i rIn rOut b
    · rw [hb, ha]; exact occCount_setCoord_true ha
  constructor
  · intro hdb
    let c₀ : Fin L → Bool := fun _ ↦ false
    obtain ⟨h1, h2, hocc⟩ := hpair (a := c₀) (b := setCoord c₀ i (!c₀ i)) rfl rfl
    have hc₀ : occCount c₀ = 0 := by simp [occCount, c₀]
    have h01 := hdb c₀ (setCoord c₀ i (!c₀ i))
    dsimp only at h01; rw [h1, h2, hocc, hc₀] at h01; simpa using h01
  · intro hcond
    have hstep {a b : Fin L → Bool} (hb : b = setCoord a i (!a i)) (ha : a i = false) :
        ssepSiteGenerator L i rIn rOut b a * Real.exp (-β * (e₀ * occCount a)) =
          ssepSiteGenerator L i rIn rOut a b * Real.exp (-β * (e₀ * occCount b)) := by
      obtain ⟨h1, h2, hocc⟩ := hpair hb ha
      rw [h1, h2, hocc, show -β * (e₀ * (occCount a + 1)) = -β * e₀ + -β * (e₀ * occCount a) by
        ring, Real.exp_add, hcond]; ring
    intro c c'
    by_cases hcc' : c' = c
    · subst hcc'; rfl
    · by_cases hfl : c' = setCoord c i (!c i)
      · cases hci : c i
        · exact hstep hfl hci
        · exact (hstep (hflip_inv hfl) (by simp [hfl, hci])).symm
      · rw [ssepSiteGenerator_of_ne L i rIn rOut hcc' hfl,
          ssepSiteGenerator_of_ne L i rIn rOut (Ne.symm hcc') (fun h ↦ hfl (hflip_inv h)),
          zero_mul, zero_mul]

/-- Every bulk SSEP generator `ssepBulkGenerator L` satisfies detailed balance at every inverse
temperature `β` with respect to any energy `E` depending solely on `occCount`. -/
theorem hasDetailedBalance_ssepBulkGenerator (L : ℕ) {E : (Fin L → Bool) → ℝ}
    (hE : ∃ f : ℝ → ℝ, ∀ c, E c = f (occCount c)) (β : ℝ) :
    HasDetailedBalance (ssepBulkGenerator L) E β := by
  rcases hE with ⟨f, hf⟩
  have hbond (i j : Fin L) (c c' : Fin L → Bool) :
      ssepBondGenerator L i j c' c * Real.exp (-β * E c) =
        ssepBondGenerator L i j c c' * Real.exp (-β * E c') := by
    by_cases hcc' : c' = c
    · subst hcc'; rfl
    · by_cases hswap : c' = swapCoord i j c
      · have hswap' : c = swapCoord i j c' := by subst hswap; rw [swapCoord_swapCoord]
        have heq_E : E c' = E c := by subst hswap; rw [hf, hf, occCount_swapCoord]
        have hiff : (c i = c j) ↔ (c' i = c' j) := by
          subst hswap; simp only [swapCoord_left, swapCoord_right, eq_comm]
        by_cases hij : c i = c j
        · rw [ssepBondGenerator_of_eq L i j hij, ssepBondGenerator_of_eq L i j (hiff.mp hij),
            zero_mul, zero_mul]
        · have h1 : ssepBondGenerator L i j c' c = 1 := by
            rw [hswap]; exact ssepBondGenerator_swap_of_ne L i j hij
          have h2 : ssepBondGenerator L i j c c' = 1 := by
            rw [hswap']; exact ssepBondGenerator_swap_of_ne L i j fun h ↦ hij (hiff.mpr h)
          rw [h1, h2, one_mul, one_mul, heq_E]
      · rw [ssepBondGenerator_of_ne L i j hcc' hswap, ssepBondGenerator_of_ne L i j (Ne.symm hcc')
          (fun h ↦ hswap (by rw [h, swapCoord_swapCoord])), zero_mul, zero_mul]
  intro c c'
  simp only [ssepBulkGenerator_eq_sum, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ hbond _ _ c c'

/-- Left-boundary detailed balance criterion for `E c = e₀ * occCount c` at `β₁`. -/
theorem hasDetailedBalance_ssepLeftGenerator_iff (L : ℕ) [NeZero L] (α γ e₀ β₁ : ℝ) :
    HasDetailedBalance (ssepLeftGenerator L α γ) (fun c ↦ e₀ * occCount c) β₁ ↔
      α = γ * Real.exp (-β₁ * e₀) :=
  hasDetailedBalance_ssepSiteGenerator_iff L 0 α γ e₀ β₁

/-- Right-boundary detailed balance criterion for `E c = e₀ * occCount c` at `β₂`. -/
theorem hasDetailedBalance_ssepRightGenerator_iff (L : ℕ) [NeZero L] (β δ e₀ β₂ : ℝ) :
    HasDetailedBalance (ssepRightGenerator L β δ) (fun c ↦ e₀ * occCount c) β₂ ↔
      δ = β * Real.exp (-β₂ * e₀) :=
  hasDetailedBalance_ssepSiteGenerator_iff L
    ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ δ β e₀ β₂

private theorem hasDetailedBalance_parts_of_mul_eq (L : ℕ) [NeZero L] {α β γ δ e₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (he₀ : e₀ ≠ 0) (heq : α * β = γ * δ) :
    let βeq := -(Real.log (α / γ) / e₀)
    HasDetailedBalance (ssepBulkGenerator L) (fun c ↦ e₀ * occCount c) βeq ∧
      HasDetailedBalance (ssepLeftGenerator L α γ) (fun c ↦ e₀ * occCount c) βeq ∧
      HasDetailedBalance (ssepRightGenerator L β δ) (fun c ↦ e₀ * occCount c) βeq := by
  dsimp only
  have hlog : Real.exp (-(-(Real.log (α / γ) / e₀)) * e₀) = α / γ := by
    rw [neg_neg, div_mul_cancel₀ _ he₀, Real.exp_log (div_pos hα hγ)]
  refine ⟨hasDetailedBalance_ssepBulkGenerator L ⟨fun n ↦ e₀ * n, fun _ ↦ rfl⟩ _, ?_, ?_⟩
  · rw [hasDetailedBalance_ssepLeftGenerator_iff, hlog, mul_div_cancel₀ _ hγ.ne']
  · rw [hasDetailedBalance_ssepRightGenerator_iff, hlog]; field_simp [hγ.ne']; linarith

/-- Common-temperature equilibrium condition: for `0 < α, γ` and `e₀ ≠ 0`, the bulk, left, and
right SSEP generators share a common detailed-balance inverse temperature iff `α * β = γ * δ`. -/
theorem exists_common_temp_ssep_iff (L : ℕ) [NeZero L] {α β γ δ e₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (he₀ : e₀ ≠ 0) :
    (∃ βeq : ℝ,
      HasDetailedBalance (ssepBulkGenerator L) (fun c ↦ e₀ * occCount c) βeq ∧
      HasDetailedBalance (ssepLeftGenerator L α γ) (fun c ↦ e₀ * occCount c) βeq ∧
      HasDetailedBalance (ssepRightGenerator L β δ) (fun c ↦ e₀ * occCount c) βeq) ↔
      α * β = γ * δ := by
  refine ⟨?_, fun h ↦ ⟨_, hasDetailedBalance_parts_of_mul_eq L hα hγ he₀ h⟩⟩
  rintro ⟨βeq, _, hL, hR⟩
  rw [hasDetailedBalance_ssepLeftGenerator_iff] at hL
  rw [hasDetailedBalance_ssepRightGenerator_iff] at hR
  calc α * β = (γ * Real.exp (-βeq * e₀)) * β := by rw [← hL]
    _ = γ * (β * Real.exp (-βeq * e₀)) := by ring
    _ = γ * δ := by rw [← hR]

/-- When `0 < α, γ`, `e₀ ≠ 0`, and `α * β = γ * δ`, the full open SSEP generator satisfies detailed
balance at `βeq = -(Real.log (α / γ) / e₀)`. -/
theorem hasDetailedBalance_ssepGenerator_of_mul_eq (L : ℕ) [NeZero L] {α β γ δ e₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (he₀ : e₀ ≠ 0) (heq : α * β = γ * δ) :
    HasDetailedBalance (ssepGenerator L α β γ δ) (fun c ↦ e₀ * occCount c)
      (-(Real.log (α / γ) / e₀)) := by
  obtain ⟨hB, hL, hR⟩ := hasDetailedBalance_parts_of_mul_eq L hα hγ he₀ heq
  rw [ssepGenerator_eq_add]; exact (hB.add hL).add hR

/-- When `0 < α, β, γ, δ`, `e₀ ≠ 0`, and `α * β = γ * δ`, `ssepGenerator L α β γ δ` annihilates
`gibbsProb` at `βeq = -(Real.log (α / γ) / e₀)`. -/
theorem ssepGenerator_mulVec_gibbsProb_eq_zero_of_mul_eq (L : ℕ) [NeZero L] {α β γ δ e₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (he₀ : e₀ ≠ 0) (heq : α * β = γ * δ) :
    ssepGenerator L α β γ δ *ᵥ
        gibbsProb (fun c ↦ e₀ * occCount c) (-(Real.log (α / γ) / e₀)) = 0 :=
  (hasDetailedBalance_ssepGenerator_of_mul_eq L hα hγ he₀ heq).mulVec_gibbsProb_eq_zero
    (isColMarkovGenerator_ssepGenerator L hα.le hβ.le hγ.le hδ.le)

/-- Kolmogorov 4-cycle mismatch on `L = 2`: when `α * β ≠ γ * δ`, `ssepGenerator 2 α β γ δ` fails
detailed balance for every energy function `E` and every inverse temperature `θ`. -/
theorem not_hasDetailedBalance_ssepGenerator_two_of_ne {α β γ δ : ℝ}
    (hneq : α * β ≠ γ * δ) (E : (Fin 2 → Bool) → ℝ) (θ : ℝ) :
    ¬ HasDetailedBalance (ssepGenerator 2 α β γ δ) E θ := by
  intro hdb
  let c₀₀ : Fin 2 → Bool := ![false, false]
  let c₁₀ : Fin 2 → Bool := ![true, false]
  let c₀₁ : Fin 2 → Bool := ![false, true]
  have heq2 (u v : Fin 2 → Bool) : (u = v) ↔ (u 0 = v 0 ∧ u 1 = v 1) :=
    ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩
  have h01n : (1 : Fin 2) ≠ 0 := by decide
  have evalGen (a b : Fin 2 → Bool) :
      ssepGenerator 2 α β γ δ a b =
        (if b 0 = b 1 then 0 else if a 0 = b 0 ∧ a 1 = b 1 then -1
          else if a 0 = b 1 ∧ a 1 = b 0 then 1 else 0) +
        (if a 0 = b 0 ∧ a 1 = b 1 then if b 0 then -γ else -α
          else if a 0 = !b 0 ∧ a 1 = b 1 then if b 0 then γ else α else 0) +
        (if a 0 = b 0 ∧ a 1 = b 1 then if b 1 then -β else -δ
          else if a 0 = b 0 ∧ a 1 = !b 1 then if b 1 then β else δ else 0) := by
    simp only [ssepGenerator_eq_add, Matrix.add_apply, ssepBulkGenerator_two_apply,
      ssepBondGenerator_def, asepBondGenerator_def, ssepLeftGenerator_def,
      show ssepRightGenerator 2 β δ a b = ssepSiteGenerator 2 1 δ β a b from rfl,
      ssepSiteGenerator_def, heq2, swapCoord_left, swapCoord_right, setCoord_same,
      setCoord_of_ne _ _ h01n, setCoord_of_ne _ _ h01n.symm]
    cases b 0 <;> simp
  have heq1 := hdb c₀₀ c₁₀; have heq2' := hdb c₁₀ c₀₁; have heq3 := hdb c₀₁ c₀₀
  rw [evalGen, evalGen] at heq1 heq2' heq3
  simp only [show c₀₀ 0 = false from rfl, show c₀₀ 1 = false from rfl,
    show c₁₀ 0 = true from rfl, show c₁₀ 1 = false from rfl,
    show c₀₁ 0 = false from rfl, show c₀₁ 1 = true from rfl,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and,
    and_self, ↓reduceIte, zero_add, add_zero, one_mul] at heq1 heq2' heq3
  have hprod : (α * β) * Real.exp (-θ * E c₀₀) = (γ * δ) * Real.exp (-θ * E c₀₀) := by
    calc (α * β) * Real.exp (-θ * E c₀₀) = (α * Real.exp (-θ * E c₀₀)) * β := by ring
      _ = (γ * Real.exp (-θ * E c₁₀)) * β := by rw [heq1]
      _ = γ * (β * Real.exp (-θ * E c₀₁)) := by rw [heq2']; ring
      _ = γ * (δ * Real.exp (-θ * E c₀₀)) := by rw [heq3]
      _ = (γ * δ) * Real.exp (-θ * E c₀₀) := by ring
  exact hneq (mul_right_cancel₀ (Real.exp_pos (-θ * E c₀₀)).ne' hprod)

end DetailedBalanceSSEP

/-! ### Section 1.2: Non-Equilibrium Steady State and Weak-Contact Limits -/

section NonEquilibriumSteadyState

/-- Dirichlet-form uniqueness of the Gibbs stationary distribution: if a column-Markov generator
`M` satisfies detailed balance with respect to `E` at inverse temperature `β` and its positive
off-diagonal transition graph is strongly connected, then every unit-sum vector `p` annihilated by
`M` (`M *ᵥ p = 0`) equals `gibbsProb E β`. -/
theorem eq_gibbsProb_of_mulVec_eq_zero_of_connected {S : Type*} [Fintype S] [Nonempty S]
    {M : Matrix S S ℝ} {E : S → ℝ} {β : ℝ}
    (hgen : IsColMarkovGenerator M) (hdb : HasDetailedBalance M E β)
    (hconn : ∀ x y : S, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < M b a) x y)
    {p : S → ℝ} (hsum : ∑ c : S, p c = 1) (hstat : M *ᵥ p = 0) :
    p = gibbsProb E β := by
  let π : S → ℝ := gibbsProb E β
  have hπ_pos : ∀ x : S, 0 < π x := gibbsProb_pos E β
  have hdbπ : ∀ x y : S, M y x * π x = M x y * π y := fun x y ↦ by
    simp only [π, gibbsProb_def, gibbsWeight_def, mul_div_assoc']
    rw [hdb x y]
  let q : S → ℝ := fun x ↦ p x / π x
  have hpq : ∀ x : S, π x * q x = p x := fun x ↦ mul_div_cancel₀ (p x) (hπ_pos x).ne'
  have hsum1 : ∑ x : S, ∑ y : S, M y x * π x * (q y) ^ 2 = 0 := by
    calc ∑ x : S, ∑ y : S, M y x * π x * (q y) ^ 2
        = ∑ x : S, ∑ y : S, M x y * π y * (q y) ^ 2 :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hdbπ x y]
      _ = ∑ y : S, ∑ x : S, M x y * (π y * (q y) ^ 2) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
      _ = ∑ y : S, (∑ x : S, M x y) * (π y * (q y) ^ 2) :=
          Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun y _ ↦ by rw [hgen.2 y, zero_mul]
  have hsum2 : ∑ x : S, ∑ y : S, q y * (M y x * p x) = 0 := by
    calc ∑ x : S, ∑ y : S, q y * (M y x * p x)
        = ∑ y : S, ∑ x : S, q y * (M y x * p x) := Finset.sum_comm
      _ = ∑ y : S, q y * ∑ x : S, M y x * p x :=
          Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ y : S, q y * (M *ᵥ p) y := rfl
      _ = 0 := Finset.sum_eq_zero fun y _ ↦ by rw [congrFun hstat y, Pi.zero_apply, mul_zero]
  have hsum3 : ∑ x : S, ∑ y : S, M y x * π x * (q x) ^ 2 = 0 := by
    calc ∑ x : S, ∑ y : S, M y x * π x * (q x) ^ 2
        = ∑ x : S, (∑ y : S, M y x) * (π x * (q x) ^ 2) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _
      _ = 0 := Finset.sum_eq_zero fun x _ ↦ by rw [hgen.2 x, zero_mul]
  have hdir_zero : ∑ x : S, ∑ y : S, M y x * π x * (q y - q x) ^ 2 = 0 := by
    have hexp : ∀ x y : S, M y x * π x * (q y - q x) ^ 2 =
        M y x * π x * (q y) ^ 2 - 2 * (q y * (M y x * p x)) + M y x * π x * (q x) ^ 2 := by
      intro x y
      have h := hpq x
      calc M y x * π x * (q y - q x) ^ 2
          = M y x * π x * (q y) ^ 2 - 2 * (q y * (M y x * (π x * q x))) +
              M y x * π x * (q x) ^ 2 := by ring
        _ = M y x * π x * (q y) ^ 2 - 2 * (q y * (M y x * p x)) +
              M y x * π x * (q x) ^ 2 := by rw [h]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum1, hsum2, hsum3]; ring
  have hterm_nonneg : ∀ x y : S, 0 ≤ M y x * π x * (q y - q x) ^ 2 := fun x y ↦ by
    by_cases hxy : y = x
    · subst hxy; simp
    · exact mul_nonneg (mul_nonneg (hgen.1.offDiag hxy) (hπ_pos x).le) (sq_nonneg _)
  have hterm_zero : ∀ x y : S, M y x * π x * (q y - q x) ^ 2 = 0 := by
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ hterm_nonneg x y).mp hdir_zero
    intro x y
    exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hterm_nonneg x z).mp
      (houter x (Finset.mem_univ x)) y (Finset.mem_univ y)
  have hq_edge : ∀ {a b : S}, a ≠ b ∧ 0 < M b a → q a = q b := by
    intro a b ⟨_, hpos⟩
    have hsq : (q b - q a) ^ 2 = 0 :=
      (mul_eq_zero.mp (hterm_zero a b)).resolve_left (mul_pos hpos (hπ_pos a)).ne'
    linarith [sq_eq_zero_iff.mp hsq]
  have hq_eq : ∀ x y : S, q x = q y := fun x y ↦
    Relation.ReflTransGen.head_induction_on (hconn x y) rfl fun hab _ ih ↦ (hq_edge hab).trans ih
  let x₀ : S := Classical.arbitrary S
  have hpx : ∀ x : S, p x = π x * q x₀ := fun x ↦ by rw [← hpq x, hq_eq x x₀]
  have hq₀ : q x₀ = 1 := by
    have h1 : (1 : ℝ) = ∑ x : S, π x * q x₀ := by
      rw [← hsum]; exact Finset.sum_congr rfl fun x _ ↦ hpx x
    rw [← Finset.sum_mul, sum_gibbsProb E β, one_mul] at h1
    exact h1.symm
  ext x; rw [hpx x, hq₀, mul_one]

/-- Two-bath weak left-contact steady-state convergence: if `M₂` is a strongly connected
column-Markov generator satisfying detailed balance with respect to `E` at inverse temperature
`β₂`, then any family of stationary probability distributions `P ε` of `ε • M₁ + M₂` converges to
`gibbsProb E β₂` as `ε → 0⁺`. -/
theorem tendsto_weakLeftContact_steadyProb_gibbsProb {S : Type*} [Fintype S] [Nonempty S]
    (M₁ : Matrix S S ℝ) {M₂ : Matrix S S ℝ} {E : S → ℝ} {β₂ : ℝ}
    (hgen₂ : IsColMarkovGenerator M₂) (hdb₂ : HasDetailedBalance M₂ E β₂)
    (hconn₂ : ∀ x y : S, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < M₂ b a) x y)
    {P : ℝ → S → ℝ}
    (hnonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c, 0 ≤ P ε c)
    (hsum : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑ c, P ε c = 1)
    (hstat : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (ε • M₁ + M₂) *ᵥ P ε = 0) :
    Tendsto P (𝓝[>] 0) (𝓝 (gibbsProb E β₂)) := by
  have hcont_sum : ∀ s : Finset S, Continuous fun p : S → ℝ ↦ ∑ c ∈ s, p c := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have h : Continuous (fun p : S → ℝ ↦ p a + ∑ c ∈ s, p c) := (continuous_apply a).add ih
      simpa only [Finset.sum_insert ha] using h
  have htend_sum : ∀ (s : Finset S) {l : Filter ℝ} {f : S → ℝ → ℝ} {a : S → ℝ},
      (∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) →
      Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
    intro s l f a hf; classical
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  let Δ : Set (S → ℝ) := {p | (∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1}
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {p : S → ℝ | ∀ c, 0 ≤ p c} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun c : S ↦ isClosed_le continuous_const (continuous_apply c)
    have h2 : IsClosed {p : S → ℝ | ∑ c : S, p c = 1} :=
      isClosed_eq (hcont_sum Finset.univ) continuous_const
    exact h1.inter h2
  have hΔ_sub : Δ ⊆ Set.univ.pi fun _ : S ↦ Set.Icc (0 : ℝ) 1 := fun p hp c _ ↦
    ⟨hp.1 c, hp.2 ▸ Finset.single_le_sum (fun x _ ↦ hp.1 x) (Finset.mem_univ c)⟩
  have hΔ_compact : IsCompact Δ :=
    (isCompact_univ_pi fun _ : S ↦ isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  refine hΔ_compact.tendsto_nhds_of_unique_mapClusterPt (hnonneg.and hsum) fun p _ hp ↦ ?_
  let l : Filter ℝ := comap P (𝓝 p) ⊓ 𝓝[>] (0 : ℝ)
  have hmap : (map P l).NeBot := by
    have hpp : map P l = 𝓝 p ⊓ map P (𝓝[>] (0 : ℝ)) := Filter.push_pull' P (𝓝[>] (0 : ℝ)) (𝓝 p)
    rw [hpp]; exact hp
  have : l.NeBot := hmap.of_map
  have hl_le : l ≤ 𝓝[>] (0 : ℝ) := inf_le_right
  have hP_l : Tendsto P l (𝓝 p) := tendsto_comap.mono_left inf_le_left
  have hε_l : Tendsto (fun ε : ℝ ↦ ε) l (𝓝 0) :=
    tendsto_id.mono_left (hl_le.trans nhdsWithin_le_nhds)
  have hp_sum : ∑ c : S, p c = 1 := by
    have ht1 : Tendsto (fun ε : ℝ ↦ ∑ c : S, P ε c) l (𝓝 (∑ c : S, p c)) :=
      htend_sum Finset.univ fun c _ ↦ (tendsto_pi_nhds.mp hP_l) c
    have ht2 : Tendsto (fun ε : ℝ ↦ ∑ c : S, P ε c) l (𝓝 1) :=
      tendsto_const_nhds.congr' ((hsum.filter_mono hl_le).mono fun _ h ↦ h.symm)
    exact tendsto_nhds_unique ht1 ht2
  have hM₂p : M₂ *ᵥ p = 0 := by
    ext c
    have ht1 : Tendsto (fun ε : ℝ ↦ ((ε • M₁ + M₂) *ᵥ P ε) c) l (𝓝 ((M₂ *ᵥ p) c)) := by
      have hsum_t : Tendsto (fun ε : ℝ ↦ ∑ x : S, (ε * M₁ c x + M₂ c x) * P ε x) l
          (𝓝 (∑ x : S, (0 * M₁ c x + M₂ c x) * p x)) :=
        htend_sum Finset.univ fun x _ ↦
          ((hε_l.mul_const (M₁ c x)).add tendsto_const_nhds).mul ((tendsto_pi_nhds.mp hP_l) x)
      simpa only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        zero_mul, zero_add] using hsum_t
    have ht2 : Tendsto (fun ε : ℝ ↦ ((ε • M₁ + M₂) *ᵥ P ε) c) l (𝓝 0) :=
      tendsto_const_nhds.congr' ((hstat.filter_mono hl_le).mono fun ε h ↦ (congrFun h c).symm)
    exact tendsto_nhds_unique ht1 ht2
  exact eq_gibbsProb_of_mulVec_eq_zero_of_connected hgen₂ hdb₂ hconn₂ hp_sum hM₂p

/-- Two-bath weak right-contact steady-state convergence: if `M₁` is a strongly connected
column-Markov generator satisfying detailed balance with respect to `E` at inverse temperature
`β₁`, then any family of stationary probability distributions `P ε` of `M₁ + ε • M₂` converges to
`gibbsProb E β₁` as `ε → 0⁺`. -/
theorem tendsto_weakRightContact_steadyProb_gibbsProb {S : Type*} [Fintype S] [Nonempty S]
    {M₁ : Matrix S S ℝ} (M₂ : Matrix S S ℝ) {E : S → ℝ} {β₁ : ℝ}
    (hgen₁ : IsColMarkovGenerator M₁) (hdb₁ : HasDetailedBalance M₁ E β₁)
    (hconn₁ : ∀ x y : S, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < M₁ b a) x y)
    {P : ℝ → S → ℝ}
    (hnonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c, 0 ≤ P ε c)
    (hsum : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑ c, P ε c = 1)
    (hstat : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (M₁ + ε • M₂) *ᵥ P ε = 0) :
    Tendsto P (𝓝[>] 0) (𝓝 (gibbsProb E β₁)) :=
  tendsto_weakLeftContact_steadyProb_gibbsProb M₂ hgen₁ hdb₁ hconn₁ hnonneg hsum
    (hstat.mono fun _ h ↦ by rwa [add_comm])

/-- Single-reservoir open SSEP connectedness for every chain length `L ≥ 1`: whenever `0 < β` and
`0 < δ`, the positive off-diagonal transitions of `ssepBulkGenerator L + ssepRightGenerator L β δ`
strongly connect all configurations on `Fin L → Bool`. -/
theorem connected_ssepBulk_add_rightGenerator (L : ℕ) [NeZero L] {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (x y : Fin L → Bool) :
    Relation.ReflTransGen
      (fun a b ↦ a ≠ b ∧ 0 < (ssepBulkGenerator L + ssepRightGenerator L β δ) b a) x y := by
  let M₂ := ssepBulkGenerator L + ssepRightGenerator L β δ
  let R : (Fin L → Bool) → (Fin L → Bool) → Prop := fun a b ↦ a ≠ b ∧ 0 < M₂ b a
  let last : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
  have hstep_swap : ∀ (k : Fin (L - 1)) (c : Fin L → Bool),
      c ⟨k.1, by omega⟩ ≠ c ⟨k.1 + 1, by omega⟩ →
      R c (swapCoord ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ c) := by
    intro k c hne
    let i : Fin L := ⟨k.1, by omega⟩
    let j : Fin L := ⟨k.1 + 1, by omega⟩
    have hsw : swapCoord i j c ≠ c := fun h ↦
      hne (by simpa only [swapCoord_left] using (congrFun h i).symm)
    have hR_nn : 0 ≤ ssepRightGenerator L β δ (swapCoord i j c) c :=
      (isColMarkovGenerator_ssepRightGenerator L hβ.le hδ.le).1.offDiag hsw
    have hB_ge : 1 ≤ ssepBulkGenerator L (swapCoord i j c) c := by
      rw [ssepBulkGenerator_eq_sum, Matrix.sum_apply,
        ← ssepBondGenerator_swap_of_ne L i j hne]
      exact Finset.single_le_sum
        (f := fun m : Fin (L - 1) ↦
          ssepBondGenerator L ⟨m.1, by omega⟩ ⟨m.1 + 1, by omega⟩ (swapCoord i j c) c)
        (fun m _ ↦ (isColMarkovGenerator_ssepBondGenerator L _ _).1.offDiag hsw)
        (Finset.mem_univ k)
    exact ⟨hsw.symm, by dsimp [M₂]; linarith⟩
  have hstep_last : ∀ c : Fin L → Bool, R c (setCoord c last (!c last)) := by
    intro c
    have hne : setCoord c last (!c last) ≠ c := fun h ↦ by simpa using congrFun h last
    have hB_nn : 0 ≤ ssepBulkGenerator L (setCoord c last (!c last)) c :=
      (isColMarkovGenerator_ssepBulkGenerator L).1.offDiag hne
    have hR_pos : 0 < ssepRightGenerator L β δ (setCoord c last (!c last)) c := by
      rw [ssepRightGenerator_flip]; cases c last <;> simp [hβ, hδ]
    exact ⟨hne.symm, by dsimp [M₂]; linarith⟩
  have hR_symm : ∀ {a b : Fin L → Bool}, R a b → R b a := by
    let θ : ℝ := -Real.log (δ / β)
    have hδ_eq : δ = β * Real.exp (-θ * 1) := by
      simp only [θ, neg_neg, mul_one, Real.exp_log (div_pos hδ hβ)]
      exact (mul_div_cancel₀ δ hβ.ne').symm
    have hdb : HasDetailedBalance M₂ (fun c ↦ 1 * occCount c) θ :=
      (hasDetailedBalance_ssepBulkGenerator L ⟨fun n ↦ 1 * n, fun _ ↦ rfl⟩ θ).add
        ((hasDetailedBalance_ssepRightGenerator_iff L β δ 1 θ).mpr hδ_eq)
    intro a b hab
    have hpos : 0 < M₂ a b * Real.exp (-θ * (1 * occCount b)) :=
      (hdb a b) ▸ mul_pos hab.2 (Real.exp_pos _)
    exact ⟨hab.1.symm, pos_of_mul_pos_left hpos (Real.exp_pos _).le⟩
  have hRT_symm : ∀ {a b : Fin L → Bool}, Relation.ReflTransGen R a b →
      Relation.ReflTransGen R b a := fun h ↦
    Relation.ReflTransGen.head_induction_on h .refl fun hab _ ih ↦
      ih.trans (.single (hR_symm hab))
  let numOcc : (Fin L → Bool) → ℕ := fun c ↦
    (Finset.univ.filter fun i : Fin L ↦ c i = true).card
  have hnumOcc_cast : ∀ c : Fin L → Bool, (numOcc c : ℝ) = occCount c := by
    intro c
    rw [occCount_def]
    calc ((Finset.univ.filter fun i : Fin L ↦ c i = true).card : ℝ)
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin L ↦ c i = true), (1 : ℝ) := by simp
      _ = ∑ i : Fin L, if c i = true then (1 : ℝ) else 0 := Finset.sum_filter _ _
      _ = ∑ i : Fin L, occInd (c i) := Finset.sum_congr rfl fun i _ ↦ by cases c i <;> simp
  have hpush_right : ∀ d : ℕ, ∀ c : Fin L → Bool, ∀ i : Fin L,
      L - 1 - i.1 = d → c i = true → (∀ j : Fin L, i.1 < j.1 → c j = false) →
      ∃ c' : Fin L → Bool, Relation.ReflTransGen R c c' ∧ numOcc c' + 1 = numOcc c := by
    intro d
    induction d with
    | zero =>
      intro c i hd hi _
      have hi_lt := i.isLt
      have hi_eq : i = last := Fin.ext (by dsimp [last]; omega)
      subst hi_eq
      refine ⟨setCoord c last (!c last), .single (hstep_last c), ?_⟩
      apply Nat.cast_injective (R := ℝ)
      rw [Nat.cast_add, Nat.cast_one, hnumOcc_cast, hnumOcc_cast, hi, Bool.not_true,
        occCount_setCoord_false hi]
      ring
    | succ d ih =>
      intro c i hd hi hright
      let k : Fin (L - 1) := ⟨i.1, by omega⟩
      let j : Fin L := ⟨i.1 + 1, by omega⟩
      have hj : c j = false := hright j (by dsimp [j]; omega)
      have hne : c ⟨k.1, by omega⟩ ≠ c ⟨k.1 + 1, by omega⟩ := by
        have hi' : c ⟨k.1, by omega⟩ = true := hi
        have hj' : c ⟨k.1 + 1, by omega⟩ = false := hj
        rw [hi', hj']; decide
      let c₁ : Fin L → Bool := swapCoord i j c
      have hstep : R c c₁ := hstep_swap k c hne
      have hc₁_j : c₁ j = true := by simp [c₁, swapCoord_right, hi]
      have hc₁_right : ∀ m : Fin L, j.1 < m.1 → c₁ m = false := by
        intro m hm
        have hmi : m ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [j] at hm; omega
        have hmj : m ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
        rw [show c₁ m = c m from swapCoord_of_ne c hmi hmj]
        exact hright m (by dsimp [j] at hm; omega)
      obtain ⟨c', hpath, hcard⟩ := ih c₁ j (by dsimp [j]; omega) hc₁_j hc₁_right
      have hcard_eq : numOcc c₁ = numOcc c := by
        apply Nat.cast_injective (R := ℝ)
        rw [hnumOcc_cast, hnumOcc_cast]; exact occCount_swapCoord i j c
      exact ⟨c', (Relation.ReflTransGen.single hstep).trans hpath, hcard_eq ▸ hcard⟩
  have hreach_empty : ∀ n : ℕ, ∀ c : Fin L → Bool, numOcc c = n →
      Relation.ReflTransGen R c (fun _ ↦ false) := by
    intro n
    induction n with
    | zero =>
      intro c hn
      have hc : c = fun _ ↦ false := by
        ext i
        by_contra h
        have ht : c i = true := by
          cases hc' : c i
          · exact absurd hc' h
          · rfl
        have hpos : 0 < numOcc c :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
        omega
      subst hc; exact .refl
    | succ n ih =>
      intro c hn
      have hne : (Finset.univ.filter fun k : Fin L ↦ c k = true).Nonempty :=
        Finset.card_pos.mp (by dsimp [numOcc] at hn; omega)
      let i : Fin L := (Finset.univ.filter fun k : Fin L ↦ c k = true).max' hne
      have hi : c i = true := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      have hright : ∀ j : Fin L, i.1 < j.1 → c j = false := by
        intro j hj
        by_contra h
        have ht : c j = true := by
          cases hc' : c j
          · exact absurd hc' h
          · rfl
        have hle : j ≤ i := Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        exact absurd hj (Nat.not_lt.mpr hle)
      obtain ⟨c', hpath, hcard⟩ := hpush_right (L - 1 - i.1) c i rfl hi hright
      exact hpath.trans (ih c' (by omega))
  exact (hreach_empty (numOcc x) x rfl).trans (hRT_symm (hreach_empty (numOcc y) y rfl))

/-- General-`L` weak left-contact steady-state convergence for the open SSEP (`L ≥ 1`): when
`0 < β` and `δ = β * exp (-β₂ * e₀)`, any family of stationary probability distributions `P ε` of
`ssepGenerator L (ε * α) β (ε * γ) δ` converges to `gibbsProb (fun c ↦ e₀ * occCount c) β₂` as
`ε → 0⁺`. -/
theorem tendsto_weakLeftContact_ssepSteadyProb_gibbsProb (L : ℕ) [NeZero L]
    (α : ℝ) {β : ℝ} (γ : ℝ) {δ e₀ β₂ : ℝ}
    (hβ : 0 < β) (hδ : δ = β * Real.exp (-β₂ * e₀))
    {P : ℝ → (Fin L → Bool) → ℝ}
    (hnonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c, 0 ≤ P ε c)
    (hsum : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑ c, P ε c = 1)
    (hstat : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ssepGenerator L (ε * α) β (ε * γ) δ *ᵥ P ε = 0) :
    Tendsto P (𝓝[>] 0) (𝓝 (gibbsProb (fun c ↦ e₀ * occCount c) β₂)) := by
  have hδ_pos : 0 < δ := hδ ▸ mul_pos hβ (Real.exp_pos (-β₂ * e₀))
  have hgen₂ : IsColMarkovGenerator (ssepBulkGenerator L + ssepRightGenerator L β δ) :=
    (isColMarkovGenerator_ssepBulkGenerator L).add
      (isColMarkovGenerator_ssepRightGenerator L hβ.le hδ_pos.le)
  have hdb₂ : HasDetailedBalance (ssepBulkGenerator L + ssepRightGenerator L β δ)
      (fun c ↦ e₀ * occCount c) β₂ :=
    (hasDetailedBalance_ssepBulkGenerator L ⟨fun n ↦ e₀ * n, fun _ ↦ rfl⟩ β₂).add
      ((hasDetailedBalance_ssepRightGenerator_iff L β δ e₀ β₂).mpr hδ)
  have hconn₂ := connected_ssepBulk_add_rightGenerator L hβ hδ_pos
  refine tendsto_weakLeftContact_steadyProb_gibbsProb (ssepLeftGenerator L α γ)
    hgen₂ hdb₂ hconn₂ hnonneg hsum (hstat.mono fun ε hε ↦ ?_)
  have hsmul : ε • ssepLeftGenerator L α γ = ssepLeftGenerator L (ε * α) (ε * γ) := by
    ext c' c
    simp only [Matrix.smul_apply, smul_eq_mul, ssepLeftGenerator_def, ssepSiteGenerator_def]
    by_cases h1 : c' = c
    · simp only [h1, ↓reduceIte]; cases c 0 <;> simp
    · by_cases h2 : c' = setCoord c 0 (!c 0)
      · simp only [h2, ↓reduceIte]; cases c 0 <;> simp
      · simp only [h1, h2, ↓reduceIte, mul_zero]
  have hEq : ε • ssepLeftGenerator L α γ + (ssepBulkGenerator L + ssepRightGenerator L β δ) =
      ssepGenerator L (ε * α) β (ε * γ) δ := by
    rw [hsmul, ssepGenerator_eq_add]; abel
  rwa [hEq]

private theorem sum_fin_one_bool (f : (Fin 1 → Bool) → ℝ) :
    ∑ c : Fin 1 → Bool, f c = f (fun _ ↦ true) + f (fun _ ↦ false) := by
  have heq : ∀ c : Fin 1 → Bool, f c = f (fun _ ↦ c 0) := fun c ↦
    congrArg f (funext fun i ↦ congrArg c (Subsingleton.elim i 0))
  exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b ↦ f (fun _ ↦ b)) heq).trans
    (Fintype.sum_bool _)

/-- Explicit steady-state distribution of the single-site (`L = 1`) open SSEP. -/
noncomputable def ssepOneSteadyProb (α β γ δ : ℝ) (c : Fin 1 → Bool) : ℝ :=
  if c 0 then (α + δ) / (α + β + γ + δ) else (β + γ) / (α + β + γ + δ)
theorem ssepOneSteadyProb_def (α β γ δ : ℝ) (c : Fin 1 → Bool) :
    ssepOneSteadyProb α β γ δ c =
      if c 0 then (α + δ) / (α + β + γ + δ) else (β + γ) / (α + β + γ + δ) := rfl

/-- `ssepOneSteadyProb` is nonnegative whenever `0 ≤ α, β, γ, δ`. -/
theorem ssepOneSteadyProb_nonneg {α β γ δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (c : Fin 1 → Bool) :
    0 ≤ ssepOneSteadyProb α β γ δ c := by
  rw [ssepOneSteadyProb_def]
  cases c 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact div_nonneg (by linarith) (by linarith)

/-- `ssepOneSteadyProb` sums to `1` over `Fin 1 → Bool` whenever `0 < α + β + γ + δ`. -/
theorem sum_ssepOneSteadyProb {α β γ δ : ℝ} (hpos : 0 < α + β + γ + δ) :
    ∑ c : Fin 1 → Bool, ssepOneSteadyProb α β γ δ c = 1 := by
  rw [sum_fin_one_bool]
  simp only [ssepOneSteadyProb_def, ↓reduceIte, Bool.false_eq_true, ← add_div]
  rw [show (α + δ) + (β + γ) = α + β + γ + δ by ring, div_self hpos.ne']

/-- `ssepOneSteadyProb α β γ δ` is annihilated by `ssepGenerator 1 α β γ δ`. -/
theorem ssepGenerator_one_mulVec_ssepOneSteadyProb (α β γ δ : ℝ) :
    ssepGenerator 1 α β γ δ *ᵥ ssepOneSteadyProb α β γ δ = 0 := by
  have hsite (rIn rOut : ℝ) (c' c : Fin 1 → Bool) :
      ssepSiteGenerator 1 0 rIn rOut c' c =
        if c' 0 = c 0 then (if c 0 then -rOut else -rIn) else (if c 0 then rOut else rIn) := by
    by_cases h0 : c' 0 = c 0
    · have hcc : c' = c := funext fun i ↦ by rw [Subsingleton.elim i 0, h0]
      subst hcc; simp
    · have hfl : c' = setCoord c 0 (!c 0) := funext fun i ↦ by
        rw [Subsingleton.elim i 0, setCoord_same]
        cases hc : c 0 <;> cases hc' : c' 0 <;> simp_all
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, hfl, ssepSiteGenerator_flip]
  have hbulk : ssepBulkGenerator 1 = 0 := by ext; simp [ssepBulkGenerator_eq_sum]
  ext c'
  rw [Matrix.mulVec, dotProduct, sum_fin_one_bool, Pi.zero_apply]
  simp only [ssepGenerator_eq_add, hbulk, zero_add, Matrix.add_apply, ssepLeftGenerator_def,
    show ssepRightGenerator 1 β δ = ssepSiteGenerator 1 0 δ β from rfl, hsite,
    ssepOneSteadyProb_def]
  cases c' 0 <;> simp <;> ring

/-- Out of equilibrium (`α * β ≠ γ * δ`), doubling the left-reservoir coupling
`(α, γ) ↦ (2 * α, 2 * γ)` at fixed bath temperatures strictly changes `ssepOneSteadyProb`. -/
theorem ssepOneSteadyProb_rescale_left_ne {α β γ δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hneq : α * β ≠ γ * δ) :
    ssepOneSteadyProb (2 * α) β (2 * γ) δ ≠ ssepOneSteadyProb α β γ δ := by
  intro heq
  have hnz : ¬ (α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0) := by
    rintro ⟨rfl, rfl, rfl, rfl⟩; exact hneq (by ring)
  have hden₁ : α + β + γ + δ ≠ 0 := fun h ↦ hnz ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hden₂ : 2 * α + β + 2 * γ + δ ≠ 0 := fun h ↦
    hnz ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hT := congrFun heq (fun _ ↦ true)
  simp only [ssepOneSteadyProb_def, ↓reduceIte] at hT
  rw [div_eq_div_iff hden₂ hden₁] at hT; exact hneq (by linarith)

private theorem gibbsProb_fin_one_occCount (e₀ θ : ℝ) (c : Fin 1 → Bool) :
    gibbsProb (fun x : Fin 1 → Bool ↦ e₀ * occCount x) θ c =
      if c 0 then Real.exp (-θ * e₀) / (Real.exp (-θ * e₀) + 1)
      else 1 / (Real.exp (-θ * e₀) + 1) := by
  have hoccT : occCount (fun _ : Fin 1 ↦ true) = 1 := by simp [occCount_def]
  have hoccF : occCount (fun _ : Fin 1 ↦ false) = 0 := by simp [occCount_def]
  have hZ : partitionFunction (fun x : Fin 1 → Bool ↦ e₀ * occCount x) θ =
      Real.exp (-θ * e₀) + 1 := by
    rw [partitionFunction_def, sum_fin_one_bool]; simp [gibbsWeight_def, hoccT, hoccF]
  have hc : occCount c = if c 0 then 1 else 0 := by
    conv_lhs => rw [show c = fun _ ↦ c 0 from funext fun i ↦ congrArg c (Subsingleton.elim i 0)]
    cases c 0 <;> [exact hoccF; exact hoccT]
  rw [gibbsProb_def, gibbsWeight_def, hZ, hc]; cases c 0 <;> simp

/-- Weak left-contact limit (`ε → 0⁺`): when `0 < β` and `δ = β * exp (-β₂ * e₀)`,
`ssepOneSteadyProb (ε * α) β (ε * γ) δ c` tends to `gibbsProb (fun x ↦ e₀ * occCount x) β₂ c`. -/
theorem tendsto_ssepOneSteadyProb_weakLeftContact (α : ℝ) {β : ℝ} (γ : ℝ) {δ e₀ β₂ : ℝ}
    (hβ : 0 < β) (hδ : δ = β * Real.exp (-β₂ * e₀)) (c : Fin 1 → Bool) :
    Tendsto (fun ε : ℝ ↦ ssepOneSteadyProb (ε * α) β (ε * γ) δ c) (𝓝[>] 0)
      (𝓝 (gibbsProb (fun x ↦ e₀ * occCount x) β₂ c)) := by
  have hden0 : 0 * α + β + 0 * γ + δ ≠ 0 := by
    have hδ_pos : 0 < δ := hδ ▸ mul_pos hβ (Real.exp_pos (-β₂ * e₀))
    linarith
  have hg : Tendsto (fun ε : ℝ ↦ ε * α + β + ε * γ + δ) (𝓝 0) (𝓝 (0 * α + β + 0 * γ + δ)) :=
    (by fun_prop : Continuous fun ε : ℝ ↦ ε * α + β + ε * γ + δ).tendsto 0
  rw [gibbsProb_fin_one_occCount]; simp only [ssepOneSteadyProb_def]
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  cases c 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [← show (β + 0 * γ) / (0 * α + β + 0 * γ + δ) = 1 / (Real.exp (-β₂ * e₀) + 1) by
      rw [hδ, show β + 0 * γ = β * 1 by ring,
        show 0 * α + β + 0 * γ + β * Real.exp (-β₂ * e₀) = β * (Real.exp (-β₂ * e₀) + 1) by ring,
        mul_div_mul_left _ _ hβ.ne']]
    exact (((by fun_prop : Continuous fun ε : ℝ ↦ β + ε * γ).tendsto 0).div hg hden0)
  · rw [← show (0 * α + δ) / (0 * α + β + 0 * γ + δ) =
        Real.exp (-β₂ * e₀) / (Real.exp (-β₂ * e₀) + 1) by
      rw [hδ, show 0 * α + β * Real.exp (-β₂ * e₀) = β * Real.exp (-β₂ * e₀) by ring,
        show 0 * α + β + 0 * γ + β * Real.exp (-β₂ * e₀) = β * (Real.exp (-β₂ * e₀) + 1) by ring,
        mul_div_mul_left _ _ hβ.ne']]
    exact (((by fun_prop : Continuous fun ε : ℝ ↦ ε * α + δ).tendsto 0).div hg hden0)

/-- Weak right-contact limit (`ε → 0⁺`): when `0 < γ` and `α = γ * exp (-β₁ * e₀)`,
`ssepOneSteadyProb α (ε * β) γ (ε * δ) c` tends to `gibbsProb (fun x ↦ e₀ * occCount x) β₁ c`. -/
theorem tendsto_ssepOneSteadyProb_weakRightContact {α : ℝ} (β : ℝ) {γ : ℝ} (δ : ℝ) {e₀ β₁ : ℝ}
    (hγ : 0 < γ) (hα : α = γ * Real.exp (-β₁ * e₀)) (c : Fin 1 → Bool) :
    Tendsto (fun ε : ℝ ↦ ssepOneSteadyProb α (ε * β) γ (ε * δ) c) (𝓝[>] 0)
      (𝓝 (gibbsProb (fun x ↦ e₀ * occCount x) β₁ c)) := by
  refine (tendsto_ssepOneSteadyProb_weakLeftContact δ β hγ hα c).congr fun ε ↦ ?_
  simp only [ssepOneSteadyProb_def]; cases c 0 <;> simp <;> ring

end NonEquilibriumSteadyState

end Papers.arxiv_2505_15618
