module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav De, "On Robust Popular Matchings
   with Tie-Bounded Preferences and Stable Matchings with Two-Sided Ties", arXiv:2510.25209,
   https://arxiv.org/abs/2510.25209. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25209.Defs
public import Papers.arxiv_2510_25209.HybridRobust

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Papers.arxiv_2510_25209.TwoSidedCharacterization

/-!
# Monotone Dulmage–Mendelsohn Solver for Popular Matchings in `\TwoSd`

This module proves an exact, unconditionally verified polynomial-round monotone
Dulmage–Mendelsohn solver deciding whether a `\TwoSd` instance `I` admits a popular matching
satisfying one of three constraints (`SolverMode`):

- `SolverMode.plain`: any popular matching of `I`;
- `SolverMode.forbidA a₀`: a popular matching leaving `a₀` unmatched;
- `SolverMode.forceEdge a₀ b₀`: a popular matching containing the edge `(a₀, b₀)`.

Together with `HybridRobust`, this provides complete decision procedures for both single-agent
two-instance and multi-instance `\RPMTwoSd` (`main.tex:517-537`), and supplies the exact
combinatorial specification verified to run in `Cslib.Complexity.P` in `Complexity.lean`.

## Main definitions

- `SolverMode`, `MatchesMode`, `HasPopularInMode`: the three constrained popularity queries.
- `isPlainLevelEdge`, `levelGraph`, `reqA`, `reqB`, `modeOK`: the 3-level tight subgraph `H(ℓ)`
  and required vertex sets at level assignment `ℓ : B → Fin 3`.
- `dmEvenRProp`, `HasSatLeft`, `restrictLeft`, `restrictRight`, `deleteRight`: canonical
  matching-independent predicates used by each iteration.
- `SolverState`, `solverStep`, `solverRun`: the `(2|B| + 1)`-round monotone DM solver.

## Main results

- `dmEvenRProp_iff_mem_dmEvenR`, `dmEvenRProp_iff_maxCard_delete_eq`: a right vertex belongs to
  the Dulmage–Mendelsohn even set `E_R` iff some maximum matching leaves it free iff deleting it
  does not decrease the maximum matching size.
- `hasSatLeft_iff_maxCard_restrict_eq`: `S` is saturable iff every maximum matching of
  `restrictLeft G S` has cardinality `|S|`.
- `solverRun_eq_accepted_iff`: exact correctness of `solverRun` across all three modes.
- `solver_decide_oneAgent_iff`, `solver_decide_multi_iff`: exact characterizations of
  single-agent and multi-instance `\RPMTwoSd` in terms of `solverRun`.
-/

public section

namespace Papers.arxiv_2510_25209

open Cslib.Algorithms.Lean.MaxFlow

namespace TwoSidedOneTieInstance

variable {A B : Type*}

/-! ### 1. Matching-Independent DM-Even & Saturation Predicates -/

/-- Restrict a bipartite graph `G : A × B → Bool` to left vertices in `S`. -/
def restrictLeft [DecidableEq A] (G : A × B → Bool) (S : Finset A) : A × B → Bool :=
  fun e => decide (e.1 ∈ S) && G e

/-- Restrict a bipartite graph `G : A × B → Bool` to right vertices in `T`. -/
def restrictRight [DecidableEq B] (G : A × B → Bool) (T : Finset B) : A × B → Bool :=
  fun e => decide (e.2 ∈ T) && G e

/-- Delete right vertex `b` from a bipartite graph `G : A × B → Bool`. -/
def deleteRight [DecidableEq B] (G : A × B → Bool) (b : B) : A × B → Bool :=
  fun e => decide (e.2 ≠ b) && G e

/-- Existence of a maximum matching of `G` (every finite-left bipartite graph has one). -/
theorem exists_isMaxMatching [Finite A] (G : A × B → Bool) :
    ∃ M, IsMaxMatching G M := by
  classical
  have := Fintype.ofFinite A
  have hEmpty : IsMatching G (∅ : Finset (A × B)) :=
    ⟨fun _ h => absurd h (Finset.notMem_empty _),
     fun _ _ _ h => absurd h (Finset.notMem_empty _),
     fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
  let P : ℕ → Prop := fun n => ∃ M : Finset (A × B), IsMatching G M ∧ M.card = n
  have h0 : P 0 := ⟨∅, hEmpty, Finset.card_empty⟩
  obtain ⟨M, hM, hcard⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card A)) h0
  exact ⟨M, hM, fun N hN =>
    hcard ▸ Nat.le_findGreatest (P := P) hN.card_le_card_left ⟨N, hN, rfl⟩⟩

private lemma exists_maxMatching_unmatched_of_isLayer [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {G : A × B → Bool} {M : Finset (A × B)}
    (hM : IsMaxMatching G M) :
    ∀ j u, IsLayer G M u j →
      ∃ M', IsMatching G M' ∧ M'.card = M.card ∧ u ∉ matchedLeft M' ∧
        ∀ x y, (x, y) ∈ M → x ∉ altLeft G M j → (x, y) ∈ M' := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro u hlayer
    cases j with
    | zero =>
      exact ⟨M, hM.1, rfl, isLayer_zero.mp hlayer, fun _ _ h _ => h⟩
    | succ k =>
      have hu_mem : u ∈ altLeft G M (k + 1) := hlayer.1
      have hu_not : u ∉ altLeft G M k := hlayer.2 k (Nat.lt_succ_self k)
      rcases mem_altLeft_succ.mp hu_mem with hprev | ⟨v, huvM, hvR⟩
      · exact absurd hprev hu_not
      · obtain ⟨u', hu'alt, hu'vG⟩ := mem_altRight.mp hvR
        obtain ⟨i, hik, hu'layer⟩ := exists_isLayer hu'alt
        obtain ⟨M₁, hM₁, hcard₁, hu'free, hkeep₁⟩ := ih i (Nat.lt_succ_of_le hik) u' hu'layer
        have hu_not_i : u ∉ altLeft G M i := hlayer.2 i (Nat.lt_succ_of_le hik)
        have huvM₁ : (u, v) ∈ M₁ := hkeep₁ u v huvM hu_not_i
        have hu'_ne_u : u' ≠ u := fun h => hu_not (h ▸ hu'alt)
        let M' : Finset (A × B) := insert (u', v) (M₁.erase (u, v))
        have hv_not_erase : ∀ x, (x, v) ∉ M₁.erase (u, v) := by
          intro x hx
          obtain ⟨hne, hxM₁⟩ := Finset.mem_erase.mp hx
          exact hne (Prod.ext (hM₁.2.2 x u v hxM₁ huvM₁) rfl)
        have hu'_not_erase : ∀ y, (u', y) ∉ M₁.erase (u, v) := fun y hy =>
          hu'free (mem_matchedLeft.mpr ⟨y, (Finset.mem_erase.mp hy).2⟩)
        have hM' : IsMatching G M' := by
          refine ⟨?_, ?_, ?_⟩
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact hu'vG
            · exact hM₁.1 e (Finset.mem_erase.mp he').2
          · intro x y₁ y₂ h1 h2
            rcases Finset.mem_insert.mp h1 with h1 | h1 <;>
              rcases Finset.mem_insert.mp h2 with h2 | h2
            · exact (Prod.mk.inj (h1.trans h2.symm)).2
            · have hx : x = u' := (Prod.mk.inj h1).1
              exact absurd (hx ▸ h2) (hu'_not_erase y₂)
            · have hx : x = u' := (Prod.mk.inj h2).1
              exact absurd (hx ▸ h1) (hu'_not_erase y₁)
            · exact hM₁.2.1 x y₁ y₂ (Finset.mem_erase.mp h1).2 (Finset.mem_erase.mp h2).2
          · intro x₁ x₂ y h1 h2
            rcases Finset.mem_insert.mp h1 with h1 | h1 <;>
              rcases Finset.mem_insert.mp h2 with h2 | h2
            · exact (Prod.mk.inj (h1.trans h2.symm)).1
            · have hy : y = v := (Prod.mk.inj h1).2
              exact absurd (hy ▸ h2) (hv_not_erase x₂)
            · have hy : y = v := (Prod.mk.inj h2).2
              exact absurd (hy ▸ h1) (hv_not_erase x₁)
            · exact hM₁.2.2 x₁ x₂ y (Finset.mem_erase.mp h1).2 (Finset.mem_erase.mp h2).2
        have hcard' : M'.card = M.card := by
          have hnotmem : (u', v) ∉ M₁.erase (u, v) := hu'_not_erase v
          have hpos : 0 < M₁.card := Finset.card_pos.mpr ⟨(u, v), huvM₁⟩
          rw [Finset.card_insert_of_notMem hnotmem, Finset.card_erase_of_mem huvM₁]
          omega
        have hu_free' : u ∉ matchedLeft M' := by
          intro hmem
          obtain ⟨y, hy⟩ := mem_matchedLeft.mp hmem
          rcases Finset.mem_insert.mp hy with h | h
          · exact hu'_ne_u (Prod.mk.inj h).1.symm
          · obtain ⟨hne, hyM₁⟩ := Finset.mem_erase.mp h
            exact hne (Prod.ext rfl (hM₁.2.1 u y v hyM₁ huvM₁))
        refine ⟨M', hM', hcard', hu_free', fun x y hxyM hxnot => ?_⟩
        have hxnot_i : x ∉ altLeft G M i := fun h =>
          hxnot (altLeft_mono (Nat.le_succ_of_le hik) h)
        have hxyM₁ : (x, y) ∈ M₁ := hkeep₁ x y hxyM hxnot_i
        have hxu : x ≠ u := fun h => hxnot (h ▸ hu_mem)
        exact Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨fun h => hxu (Prod.mk.inj h).1, hxyM₁⟩)

/-- Canonical matching-independent predicate: `b` lies in the Dulmage–Mendelsohn even right set
`E_R(G)` (equivalently, some maximum matching of `G` leaves `b` unmatched). -/
def dmEvenRProp [DecidableEq B] (G : A × B → Bool) (b : B) : Prop :=
  ∃ M, IsMaxMatching G M ∧ b ∉ matchedRight M

/-- `dmEvenRProp G b` holds iff `b ∈ dmEvenR G M` for any maximum matching `M` of `G`. -/
theorem dmEvenRProp_iff_mem_dmEvenR [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {G : A × B → Bool} {M : Finset (A × B)} (hM : IsMaxMatching G M) (b : B) :
    dmEvenRProp G b ↔ b ∈ dmEvenR G M := by
  have hflipM : IsMaxMatching (flipBip G) (flipMatching M) := isMaxMatching_flipMatching hM
  constructor
  · rintro ⟨M', hM', hbFree⟩
    have hbl0 : b ∈ altLeft (flipBip G) (flipMatching M') 0 := by
      rw [mem_altLeft_zero]
      intro hmem
      obtain ⟨a, ha⟩ := mem_matchedLeft.mp hmem
      exact hbFree (mem_matchedRight.mpr ⟨a, mem_flipMatching.mp ha⟩)
    have hdm' : b ∈ dmEvenR G M' := by
      rw [dmEvenR_eq_altLeft]
      exact altLeft_mono (Nat.zero_le _) hbl0
    have hindep := (dulmageMendelsohn_properties hM).2.1 M' hM'
    rwa [← hindep.2.2.1] at hdm'
  · intro hdm
    rw [dmEvenR_eq_altLeft] at hdm
    obtain ⟨j, _, hlayer⟩ := exists_isLayer hdm
    obtain ⟨F', hF', hcardF', hbFreeF', _⟩ :=
      exists_maxMatching_unmatched_of_isLayer hflipM j b hlayer
    let M' : Finset (A × B) := flipMatching F'
    have hM' : IsMatching G M' := by
      have h := isMatching_flipMatching hF'
      rwa [flipBip_flipBip] at h
    have hcardM' : M'.card = M.card := by
      rw [card_flipMatching, hcardF', card_flipMatching]
    have hmaxM' : IsMaxMatching G M' := ⟨hM', fun N hN => hcardM' ▸ hM.2 N hN⟩
    refine ⟨M', hmaxM', fun hmem => ?_⟩
    obtain ⟨a, ha⟩ := mem_matchedRight.mp hmem
    exact hbFreeF' (mem_matchedLeft.mpr ⟨a, mem_flipMatching.mp ha⟩)

/-- **Maximum-matching-size characterization of `dmEvenRProp`**: `b` belongs to `E_R(G)` if and
only if deleting `b` from `G` does not decrease the maximum matching size. -/
theorem dmEvenRProp_iff_maxCard_delete_eq [DecidableEq B]
    (G : A × B → Bool) (b : B) {M Mdel : Finset (A × B)}
    (hM : IsMaxMatching G M) (hMdel : IsMaxMatching (deleteRight G b) Mdel) :
    dmEvenRProp G b ↔ Mdel.card = M.card := by
  have hsubG : ∀ N, IsMatching (deleteRight G b) N → IsMatching G N ∧ b ∉ matchedRight N := by
    intro N hN
    refine ⟨⟨fun e he => (Bool.and_eq_true _ _).mp (hN.1 e he) |>.2, hN.2.1, hN.2.2⟩, ?_⟩
    intro hmem
    obtain ⟨a, ha⟩ := mem_matchedRight.mp hmem
    have h := ((Bool.and_eq_true _ _).mp (hN.1 (a, b) ha)).1
    simp at h
  constructor
  · rintro ⟨M', hM', hbFree⟩
    have hM'del : IsMatching (deleteRight G b) M' := by
      refine ⟨fun e he => ?_, hM'.1.2.1, hM'.1.2.2⟩
      have hne : e.2 ≠ b := fun h => hbFree (mem_matchedRight.mpr ⟨e.1, h ▸ he⟩)
      simp [deleteRight, hne, hM'.1.1 e he]
    have hle1 : Mdel.card ≤ M.card := hM.2 Mdel (hsubG Mdel hMdel.1).1
    have hle2 : M'.card ≤ Mdel.card := hMdel.2 M' hM'del
    have hEq : M'.card = M.card := le_antisymm (hM.2 M' hM'.1) (hM'.2 M hM.1)
    omega
  · intro hcardEq
    obtain ⟨hMdelG, hbFree⟩ := hsubG Mdel hMdel.1
    exact ⟨Mdel, ⟨hMdelG, fun N hN => hcardEq ▸ hM.2 N hN⟩, hbFree⟩

/-- Canonical predicate: `G` admits a matching saturating left subset `S`. -/
def HasSatLeft [DecidableEq A] (G : A × B → Bool) (S : Finset A) : Prop :=
  ∃ M, IsMatching G M ∧ S ⊆ matchedLeft M

/-- `HasSatLeft G S` holds iff every maximum matching of `restrictLeft G S` has size `|S|`. -/
theorem hasSatLeft_iff_maxCard_restrict_eq [DecidableEq A]
    (G : A × B → Bool) (S : Finset A) {M : Finset (A × B)}
    (hM : IsMaxMatching (restrictLeft G S) M) :
    HasSatLeft G S ↔ M.card = S.card := by
  classical
  have hMsub : ∀ N, IsMatching (restrictLeft G S) N → IsMatching G N ∧ matchedLeft N ⊆ S := by
    intro N hN
    refine ⟨⟨fun e he => ((Bool.and_eq_true _ _).mp (hN.1 e he)).2, hN.2.1, hN.2.2⟩, ?_⟩
    intro a ha
    obtain ⟨b, hb⟩ := mem_matchedLeft.mp ha
    exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (hN.1 (a, b) hb)).1
  constructor
  · rintro ⟨N, hN, hSsub⟩
    let N' : Finset (A × B) := N.filter fun e => e.1 ∈ S
    have hN' : IsMatching (restrictLeft G S) N' := by
      refine ⟨fun e he => ?_, ?_, ?_⟩
      · obtain ⟨heN, heS⟩ := Finset.mem_filter.mp he
        simp [restrictLeft, heS, hN.1 e heN]
      · intro u v₁ v₂ h1 h2
        exact hN.2.1 u v₁ v₂ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      · intro u₁ u₂ v h1 h2
        exact hN.2.2 u₁ u₂ v (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
    have hML : matchedLeft N' = S := by
      refine Finset.Subset.antisymm (hMsub N' hN').2 fun a ha => ?_
      obtain ⟨b, hb⟩ := mem_matchedLeft.mp (hSsub ha)
      exact mem_matchedLeft.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, ha⟩⟩
    have hN'card : N'.card = S.card := by
      rw [← card_matchedLeft hN', hML]
    have hle1 : M.card ≤ S.card := by
      rw [← card_matchedLeft hM.1]
      exact Finset.card_le_card (hMsub M hM.1).2
    have hle2 : S.card ≤ M.card := hN'card ▸ hM.2 N' hN'
    omega
  · intro hcardEq
    obtain ⟨hMG, hsub⟩ := hMsub M hM.1
    have heq : matchedLeft M = S :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_matchedLeft hM.1, hcardEq])
    exact ⟨M, hMG, heq ▸ Finset.Subset.refl S⟩

/-! ### 2. Solver Modes, 3-Level Tight Subgraph, and Witness Equivalence -/

/-- Query mode for the `\TwoSd` popular-matching solver: unconstrained, forbidding an applicant
`a₀` from being matched, or forcing an edge `(a₀, b₀)` into the matching. -/
inductive SolverMode (A B : Type*)
  | plain
  | forbidA (a₀ : A)
  | forceEdge (a₀ : A) (b₀ : B)

/-- Whether matching `M` satisfies the constraint of `mode`. -/
@[expose] def MatchesMode (mode : SolverMode A B) (M : Finset (A × B)) : Prop :=
  match mode with
  | .plain => True
  | .forbidA a₀ => partnerA M a₀ = none
  | .forceEdge a₀ b₀ => (a₀, b₀) ∈ M

/-- Whether `I` admits a popular matching satisfying `mode`. -/
def HasPopularInMode [Fintype A] [Fintype B] (I : TwoSidedOneTieInstance A B)
    (mode : SolverMode A B) : Prop :=
  ∃ M, I.IsPopular M ∧ MatchesMode mode M

/-- Characterization of `HasPopularInMode`. -/
theorem hasPopularInMode_iff [Fintype A] [Fintype B] {I : TwoSidedOneTieInstance A B}
    {mode : SolverMode A B} :
    I.HasPopularInMode mode ↔ ∃ M, I.IsPopular M ∧ MatchesMode mode M :=
  Iff.rfl

/-- Whether `(a, b)` is a tight edge of `I` at level assignment `ℓ : B → Fin 3`:
- at level `0`: `b` is `a`'s top neighbor overall and `a` has no level-`2` neighbor;
- at level `1`: `b` is `a`'s top neighbor among jobs of level `≥ 1`;
- at level `2`: `b` is `a`'s top neighbor among jobs of level `2`. -/
def isPlainLevelEdge (I : TwoSidedOneTieInstance A B) (ℓ : B → Fin 3) (a : A) (b : B) : Prop :=
  I.adj (a, b) = true ∧
    ((ℓ b).val = 0 →
      (∀ b', I.adj (a, b') = true → (ℓ b').val ≤ 1) ∧
      (∀ b', I.adj (a, b') = true → I.rankA a b ≤ I.rankA a b')) ∧
    ((ℓ b).val = 1 →
      ∀ b', I.adj (a, b') = true → 1 ≤ (ℓ b').val → I.rankA a b ≤ I.rankA a b') ∧
    ((ℓ b).val = 2 →
      ∀ b', I.adj (a, b') = true → (ℓ b').val = 2 → I.rankA a b ≤ I.rankA a b')

/-- Whether level assignment `ℓ` is still compatible with `mode` (checked before matching). -/
def modeOK (I : TwoSidedOneTieInstance A B) (mode : SolverMode A B) (ℓ : B → Fin 3) : Prop :=
  match mode with
  | .plain => True
  | .forbidA a₀ => ∀ b, I.adj (a₀, b) = true → (ℓ b).val = 0
  | .forceEdge a₀ b₀ => I.adj (a₀, b₀) = true

/-- The mode-restricted 3-level tight subgraph `H(mode, ℓ)` as a boolean adjacency indicator. -/
noncomputable def levelGraph [DecidableEq A] [DecidableEq B] (I : TwoSidedOneTieInstance A B)
    (mode : SolverMode A B) (ℓ : B → Fin 3) : A × B → Bool := by
  classical
  exact fun e =>
    match mode with
    | .plain => decide (I.isPlainLevelEdge ℓ e.1 e.2)
    | .forbidA a₀ => decide (e.1 ≠ a₀ ∧ I.isPlainLevelEdge ℓ e.1 e.2)
    | .forceEdge a₀ b₀ =>
      decide ((e.1 = a₀ ∧ e.2 = b₀ ∧ I.isPlainLevelEdge ℓ a₀ b₀) ∨
        (e.1 ≠ a₀ ∧ e.2 ≠ b₀ ∧ I.isPlainLevelEdge ℓ e.1 e.2))

/-- Required jobs `B_req(mode, ℓ)` that must be saturated at level `ℓ`. -/
noncomputable def reqB [Fintype B] [DecidableEq B] (mode : SolverMode A B)
    (ℓ : B → Fin 3) : Finset B := by
  classical
  exact match mode with
    | .plain => Finset.univ.filter fun b => (ℓ b).val ≤ 1
    | .forbidA _ => Finset.univ.filter fun b => (ℓ b).val ≤ 1
    | .forceEdge _ b₀ => Finset.univ.filter fun b => (ℓ b).val ≤ 1 ∨ b = b₀

/-- Required applicants `A_req(I, mode, ℓ)` that must be saturated at level `ℓ`. -/
noncomputable def reqA [Fintype A] [DecidableEq A] (I : TwoSidedOneTieInstance A B)
    (mode : SolverMode A B) (ℓ : B → Fin 3) : Finset A := by
  classical
  exact match mode with
    | .plain => Finset.univ.filter fun a => ∃ b, I.adj (a, b) = true ∧ 1 ≤ (ℓ b).val
    | .forbidA a₀ =>
      Finset.univ.filter fun a => a ≠ a₀ ∧ ∃ b, I.adj (a, b) = true ∧ 1 ≤ (ℓ b).val
    | .forceEdge a₀ _ =>
      Finset.univ.filter fun a => a = a₀ ∨ ∃ b, I.adj (a, b) = true ∧ 1 ≤ (ℓ b).val

private lemma isPlainLevelEdge_of_levelGraph [DecidableEq A] [DecidableEq B]
    {I : TwoSidedOneTieInstance A B} {mode : SolverMode A B} {ℓ : B → Fin 3} {a : A} {b : B}
    (h : I.levelGraph mode ℓ (a, b) = true) : I.isPlainLevelEdge ℓ a b := by
  classical
  cases mode with
  | plain => simpa [levelGraph] using h
  | forbidA a₀ => exact (by simpa [levelGraph] using h : a ≠ a₀ ∧ I.isPlainLevelEdge ℓ a b).2
  | forceEdge a₀ b₀ =>
    rcases (by simpa [levelGraph] using h :
      (a = a₀ ∧ b = b₀ ∧ I.isPlainLevelEdge ℓ a₀ b₀) ∨
      (a ≠ a₀ ∧ b ≠ b₀ ∧ I.isPlainLevelEdge ℓ a b)) with ⟨rfl, rfl, hp⟩ | ⟨_, _, hp⟩
    · exact hp
    · exact hp

private lemma isThreeLevelWitness_and_mode_iff [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {I : TwoSidedOneTieInstance A B}
    {mode : SolverMode A B} {M : Finset (A × B)} {ℓ : B → Fin 3} :
    (I.IsThreeLevelWitness M ℓ ∧ MatchesMode mode M) ↔
      (I.modeOK mode ℓ ∧ IsMatching (I.levelGraph mode ℓ) M ∧
        I.reqA mode ℓ ⊆ matchedLeft M ∧ reqB mode ℓ ⊆ matchedRight M) := by
  classical
  constructor
  · rintro ⟨hwit, hmode⟩
    obtain ⟨hM, hUnmB, hUnmA, hMatch⟩ := isThreeLevelWitness_iff.mp hwit
    have hplain : ∀ a b, (a, b) ∈ M → I.isPlainLevelEdge ℓ a b := by
      intro a b hab
      have hadj : I.adj (a, b) = true := hM.1 (a, b) hab
      refine ⟨hadj, ?_, ?_, ?_⟩
      · intro h0
        refine ⟨fun b' hb' => ?_, fun b' hb' => ?_⟩
        · by_cases heq : b' = b
          · subst heq; omega
          · by_cases hlt : I.rankA a b' < I.rankA a b
            · have := (hMatch a b hab b' hb').1 hlt; omega
            · have hne : I.rankA a b' ≠ I.rankA a b := fun h => heq (I.strictA a b' b hb' hadj h)
              have hgt : I.rankA a b < I.rankA a b' := by omega
              have := (hMatch a b hab b' hb').2 hgt; omega
        · by_contra hnot
          have := (hMatch a b hab b' hb').1 (by omega)
          omega
      · intro h1 b' hb' hℓ1
        by_contra hnot
        have := (hMatch a b hab b' hb').1 (by omega)
        omega
      · intro h2 b' hb' hℓ2
        by_contra hnot
        have := (hMatch a b hab b' hb').1 (by omega)
        omega
    have hok : I.modeOK mode ℓ := by
      cases mode with
      | plain => trivial
      | forbidA a₀ => exact hUnmA a₀ hmode
      | forceEdge a₀ b₀ => exact hM.1 (a₀, b₀) hmode
    have hMlvl : IsMatching (I.levelGraph mode ℓ) M := by
      refine ⟨fun e he => ?_, hM.2.1, hM.2.2⟩
      have hp := hplain e.1 e.2 he
      cases mode with
      | plain => simpa [levelGraph] using hp
      | forbidA a₀ =>
        have hne : e.1 ≠ a₀ := fun h => partnerA_eq_none_iff.mp hmode e.2 (h ▸ he)
        simpa [levelGraph] using And.intro hne hp
      | forceEdge a₀ b₀ =>
        simp only [levelGraph, decide_eq_true_eq]
        by_cases ha : e.1 = a₀
        · have hb : e.2 = b₀ := hM.2.1 a₀ e.2 b₀ (ha ▸ he) hmode
          exact Or.inl ⟨ha, hb, ha ▸ hb ▸ hp⟩
        · have hb : e.2 ≠ b₀ := fun h => ha (hM.2.2 e.1 a₀ b₀ (h ▸ he) hmode)
          exact Or.inr ⟨ha, hb, hp⟩
    have hreqA : I.reqA mode ℓ ⊆ matchedLeft M := by
      intro a ha
      by_contra hnot
      have hMa : partnerA M a = none := partnerA_eq_none_iff.mpr fun b hb =>
        hnot (mem_matchedLeft.mpr ⟨b, hb⟩)
      cases mode with
      | plain =>
        obtain ⟨b, hadj, h1⟩ : ∃ b, I.adj (a, b) = true ∧ 1 ≤ (ℓ b).val := by simpa [reqA] using ha
        have := hUnmA a hMa b hadj; omega
      | forbidA a₀ =>
        obtain ⟨_, b, hadj, h1⟩ : a ≠ a₀ ∧ ∃ b, I.adj (a, b) = true ∧ 1 ≤ (ℓ b).val := by
          simpa [reqA] using ha
        have := hUnmA a hMa b hadj; omega
      | forceEdge a₀ b₀ =>
        rcases (by simpa [reqA] using ha :
          a = a₀ ∨ ∃ b, I.adj (a, b) = true ∧ 1 ≤ (ℓ b).val) with rfl | ⟨b, hadj, h1⟩
        · exact hnot (mem_matchedLeft.mpr ⟨b₀, hmode⟩)
        · have := hUnmA a hMa b hadj; omega
    have hreqB : reqB mode ℓ ⊆ matchedRight M := by
      intro b hb
      by_contra hnot
      have hMb : partnerB M b = none := partnerB_eq_none_iff.mpr fun a ha =>
        hnot (mem_matchedRight.mpr ⟨a, ha⟩)
      have h2 := hUnmB b hMb
      cases mode with
      | plain =>
        have h1 : (ℓ b).val ≤ 1 := by simpa [reqB] using hb
        omega
      | forbidA a₀ =>
        have h1 : (ℓ b).val ≤ 1 := by simpa [reqB] using hb
        omega
      | forceEdge a₀ b₀ =>
        rcases (by simpa [reqB] using hb : (ℓ b).val ≤ 1 ∨ b = b₀) with h1 | rfl
        · omega
        · exact hnot (mem_matchedRight.mpr ⟨a₀, hmode⟩)
    exact ⟨hok, hMlvl, hreqA, hreqB⟩
  · rintro ⟨hok, hMlvl, hreqA, hreqB⟩
    have hM : IsMatching I.adj M :=
      ⟨fun e he => (isPlainLevelEdge_of_levelGraph (hMlvl.1 e he)).1, hMlvl.2.1, hMlvl.2.2⟩
    have hmode : MatchesMode mode M := by
      cases mode with
      | plain => trivial
      | forbidA a₀ =>
        refine partnerA_eq_none_iff.mpr fun b hb => ?_
        have h := hMlvl.1 (a₀, b) hb
        simp [levelGraph] at h
      | forceEdge a₀ b₀ =>
        have hb₀req : b₀ ∈ reqB (SolverMode.forceEdge a₀ b₀) ℓ := by
          simp [reqB]
        obtain ⟨a, ha⟩ := mem_matchedRight.mp (hreqB hb₀req)
        have h := hMlvl.1 (a, b₀) ha
        simp only [levelGraph, decide_eq_true_eq] at h
        rcases h with ⟨rfl, _, _⟩ | ⟨_, hne, _⟩
        · exact ha
        · exact absurd rfl hne
    refine ⟨isThreeLevelWitness_iff.mpr ⟨hM, ?_, ?_, ?_⟩, hmode⟩
    · intro b hMb
      have hnot : b ∉ matchedRight M := fun h => by
        obtain ⟨a, ha⟩ := mem_matchedRight.mp h
        exact partnerB_eq_none_iff.mp hMb a ha
      have hnotReq : b ∉ reqB mode ℓ := fun h => hnot (hreqB h)
      have hlt : (ℓ b).val < 3 := (ℓ b).isLt
      cases mode with
      | plain =>
        have hgt : ¬ (ℓ b).val ≤ 1 := fun h => hnotReq (by simp [reqB, h])
        omega
      | forbidA a₀ =>
        have hgt : ¬ (ℓ b).val ≤ 1 := fun h => hnotReq (by simp [reqB, h])
        omega
      | forceEdge a₀ b₀ =>
        have hgt : ¬ (ℓ b).val ≤ 1 := fun h => hnotReq (by simp [reqB, h])
        omega
    · intro a hMa b hadj
      have hnot : a ∉ matchedLeft M := fun h => by
        obtain ⟨b', hb'⟩ := mem_matchedLeft.mp h
        exact partnerA_eq_none_iff.mp hMa b' hb'
      cases mode with
      | plain =>
        by_contra hnz
        have h1 : 1 ≤ (ℓ b).val := by omega
        exact hnot (hreqA (by
          simp only [reqA, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨b, hadj, h1⟩))
      | forbidA a₀ =>
        by_cases ha : a = a₀
        · subst ha; exact hok b hadj
        · by_contra hnz
          have h1 : 1 ≤ (ℓ b).val := by omega
          exact hnot (hreqA (by
            simp only [reqA, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨ha, b, hadj, h1⟩))
      | forceEdge a₀ b₀ =>
        by_contra hnz
        have h1 : 1 ≤ (ℓ b).val := by omega
        exact hnot (hreqA (by
          simp only [reqA, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr ⟨b, hadj, h1⟩))
    · intro a b₀ hab₀ b hadj
      obtain ⟨_, h0, h1, h2⟩ := isPlainLevelEdge_of_levelGraph (hMlvl.1 (a, b₀) hab₀)
      have hlt3 : (ℓ b).val < 3 := (ℓ b).isLt
      have hlt3₀ : (ℓ b₀).val < 3 := (ℓ b₀).isLt
      constructor
      · intro hlt
        by_cases hv0 : (ℓ b₀).val = 0
        · have := (h0 hv0).2 b hadj; omega
        · by_cases hv1 : (ℓ b₀).val = 1
          · by_contra hge
            have := h1 hv1 b hadj (by omega)
            omega
          · have hv2 : (ℓ b₀).val = 2 := by omega
            by_contra hge
            have := h2 hv2 b hadj (by omega)
            omega
      · intro _
        by_cases hv0 : (ℓ b₀).val = 0
        · have := (h0 hv0).1 b hadj; omega
        · omega

/-! ### 3. The Three Monotone Invariant Lemmas (A: Tightness, B: DM-Even Forcing, C: `STUCK_A`) -/

/-- **Lemma A (Exact Monotone Tightness)**: if `(M*, ℓ*)` is a valid witness in `mode`, `ℓ ≤ ℓ*`
pointwise, `(a, b) ∈ M*`, and `ℓ(b) = ℓ*(b)`, then `(a, b)` is an edge of `levelGraph I mode ℓ`. -/
private lemma exact_monotone_tightness [DecidableEq A] [DecidableEq B]
    {I : TwoSidedOneTieInstance A B} {mode : SolverMode A B}
    {Mstar : Finset (A × B)} {ℓ ℓstar : B → Fin 3}
    (hwit : I.IsThreeLevelWitness Mstar ℓstar) (hmode : MatchesMode mode Mstar)
    (hle : ∀ b, (ℓ b).val ≤ (ℓstar b).val)
    {a : A} {b : B} (hab : (a, b) ∈ Mstar) (heq : (ℓ b).val = (ℓstar b).val) :
    I.levelGraph mode ℓ (a, b) = true := by
  classical
  obtain ⟨hM, _, _, hMatch⟩ := isThreeLevelWitness_iff.mp hwit
  have hadj : I.adj (a, b) = true := hM.1 (a, b) hab
  have hplainStar : I.isPlainLevelEdge ℓstar a b := by
    refine ⟨hadj, ?_, ?_, ?_⟩
    · intro h0
      refine ⟨fun b' hb' => ?_, fun b' hb' => ?_⟩
      · by_cases heqb : b' = b
        · subst heqb; omega
        · by_cases hlt : I.rankA a b' < I.rankA a b
          · have := (hMatch a b hab b' hb').1 hlt; omega
          · have hne : I.rankA a b' ≠ I.rankA a b := fun h => heqb (I.strictA a b' b hb' hadj h)
            have hgt : I.rankA a b < I.rankA a b' := by omega
            have := (hMatch a b hab b' hb').2 hgt; omega
      · by_contra hnot
        have := (hMatch a b hab b' hb').1 (by omega)
        omega
    · intro h1 b' hb' hℓ1
      by_contra hnot
      have := (hMatch a b hab b' hb').1 (by omega)
      omega
    · intro h2 b' hb' hℓ2
      by_contra hnot
      have := (hMatch a b hab b' hb').1 (by omega)
      omega
  obtain ⟨_, h0, h1, h2⟩ := hplainStar
  have hplain : I.isPlainLevelEdge ℓ a b := by
    refine ⟨hadj, ?_, ?_, ?_⟩
    · intro hv0
      have hv0s : (ℓstar b).val = 0 := heq.symm.trans hv0
      exact ⟨fun b' hb' => le_trans (hle b') ((h0 hv0s).1 b' hb'), (h0 hv0s).2⟩
    · intro hv1 b' hb' hge1
      have hv1s : (ℓstar b).val = 1 := heq.symm.trans hv1
      exact h1 hv1s b' hb' (le_trans hge1 (hle b'))
    · intro hv2 b' hb' hv2'
      have hv2s : (ℓstar b).val = 2 := heq.symm.trans hv2
      have hv2's : (ℓstar b').val = 2 := by have := hle b'; have := (ℓstar b').isLt; omega
      exact h2 hv2s b' hb' hv2's
  cases mode with
  | plain => simpa [levelGraph] using hplain
  | forbidA a₀ =>
    have hne : a ≠ a₀ := fun h => partnerA_eq_none_iff.mp hmode b (h ▸ hab)
    simpa [levelGraph] using And.intro hne hplain
  | forceEdge a₀ b₀ =>
    simp only [levelGraph, decide_eq_true_eq]
    by_cases ha : a = a₀
    · have hb : b = b₀ := hM.2.1 a₀ b b₀ (ha ▸ hab) hmode
      exact Or.inl ⟨ha, hb, ha ▸ hb ▸ hplain⟩
    · have hb : b ≠ b₀ := fun h => ha (hM.2.2 a a₀ b₀ (h ▸ hab) hmode)
      exact Or.inr ⟨ha, hb, hplain⟩

private lemma no_cross_edge_in_GB [Fintype B] [DecidableEq A] [DecidableEq B]
    {I : TwoSidedOneTieInstance A B} {mode : SolverMode A B}
    {Mstar : Finset (A × B)} {ℓ ℓstar : B → Fin 3}
    (hwit : I.IsThreeLevelWitness Mstar ℓstar) (hmode : MatchesMode mode Mstar)
    (hle : ∀ b, (ℓ b).val ≤ (ℓstar b).val)
    {a : A} {bStay bUp : B}
    (hStayM : (a, bStay) ∈ Mstar)
    (hStayEq : (ℓ bStay).val = (ℓstar bStay).val)
    (hStayReq : bStay ∈ reqB mode ℓ)
    (hUpReq : bUp ∈ reqB mode ℓ)
    (hUpStrict : (ℓ bUp).val < (ℓstar bUp).val)
    (hUpLvl : I.levelGraph mode ℓ (a, bUp) = true) : False := by
  classical
  have hStayLvl : I.levelGraph mode ℓ (a, bStay) = true :=
    exact_monotone_tightness hwit hmode hle hStayM hStayEq
  have hne : bStay ≠ bUp := fun h => by subst h; omega
  have hStayLe1 : (ℓ bStay).val ≤ 1 := by
    cases mode with
    | plain => simpa [reqB] using hStayReq
    | forbidA a₀ => simpa [reqB] using hStayReq
    | forceEdge a₀ b₀ =>
      rcases (by simpa [reqB] using hStayReq : (ℓ bStay).val ≤ 1 ∨ bStay = b₀) with h1 | rfl
      · exact h1
      · -- `bStay = b₀` forces `a = a₀` in `Mstar`, forcing `bUp = b₀` in `levelGraph`!
        have hM := (isThreeLevelWitness_iff.mp hwit).1
        have ha : a = a₀ := hM.2.2 a a₀ bStay hStayM hmode
        subst ha
        have hUp := hUpLvl
        simp only [levelGraph, decide_eq_true_eq] at hUp
        rcases hUp with ⟨_, hb, _⟩ | ⟨hc, _, _⟩
        · exact absurd hb.symm hne
        · exact absurd rfl hc
  have hUpLe1 : (ℓ bUp).val ≤ 1 := by have := (ℓstar bUp).isLt; omega
  have hpStay := isPlainLevelEdge_of_levelGraph hStayLvl
  have hpUp := isPlainLevelEdge_of_levelGraph hUpLvl
  obtain ⟨_, _, _, hMatch⟩ := isThreeLevelWitness_iff.mp hwit
  by_cases hs0 : (ℓ bStay).val = 0
  · by_cases hu0 : (ℓ bUp).val = 0
    · have hle1 : I.rankA a bStay ≤ I.rankA a bUp := (hpStay.2.1 hs0).2 bUp hpUp.1
      have hle2 : I.rankA a bUp ≤ I.rankA a bStay := (hpUp.2.1 hu0).2 bStay hpStay.1
      exact hne (I.strictA a bStay bUp hpStay.1 hpUp.1 (le_antisymm hle1 hle2))
    · have hu1 : (ℓ bUp).val = 1 := by omega
      have hstarUp : (ℓstar bUp).val = 2 := by have := (ℓstar bUp).isLt; omega
      have hrankLe : I.rankA a bStay ≤ I.rankA a bUp := (hpStay.2.1 hs0).2 bUp hpUp.1
      have hrankNe : I.rankA a bStay ≠ I.rankA a bUp := fun h =>
        hne (I.strictA a bStay bUp hpStay.1 hpUp.1 h)
      have hrankLt : I.rankA a bStay < I.rankA a bUp := by omega
      have hbound := (hMatch a bStay hStayM bUp hpUp.1).2 hrankLt
      omega
  · have hs1 : (ℓ bStay).val = 1 := by omega
    by_cases hu0 : (ℓ bUp).val = 0
    · have hrankLe : I.rankA a bUp ≤ I.rankA a bStay := (hpUp.2.1 hu0).2 bStay hpStay.1
      have hrankNe : I.rankA a bUp ≠ I.rankA a bStay := fun h =>
        hne (I.strictA a bUp bStay hpUp.1 hpStay.1 h).symm
      have hrankLt : I.rankA a bUp < I.rankA a bStay := by omega
      have hbound := (hMatch a bStay hStayM bUp hpUp.1).1 hrankLt
      omega
    · have hu1 : (ℓ bUp).val = 1 := by omega
      have hle1 : I.rankA a bStay ≤ I.rankA a bUp := hpStay.2.2.1 hs1 bUp hpUp.1 (by omega)
      have hle2 : I.rankA a bUp ≤ I.rankA a bStay := hpUp.2.2.1 hu1 bStay hpStay.1 (by omega)
      exact hne (I.strictA a bStay bUp hpStay.1 hpUp.1 (le_antisymm hle1 hle2))

/-- **Lemma B (DM-Even Forcing)**: if `(M*, ℓ*)` is a valid witness in `mode` with `ℓ ≤ ℓ*`, then
every `b ∈ dmEvenRProp (restrictRight (levelGraph I mode ℓ) (reqB mode ℓ)) ∩ reqB mode ℓ`
satisfies `(ℓ b).val < (ℓ* b).val`. -/
private lemma dmEvenR_strict_lt [Finite A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {I : TwoSidedOneTieInstance A B} {mode : SolverMode A B}
    {Mstar : Finset (A × B)} {ℓ ℓstar : B → Fin 3}
    (hwit : I.IsThreeLevelWitness Mstar ℓstar) (hmode : MatchesMode mode Mstar)
    (hle : ∀ b, (ℓ b).val ≤ (ℓstar b).val) :
    let GB := restrictRight (I.levelGraph mode ℓ) (reqB mode ℓ)
    ∀ b ∈ reqB mode ℓ, dmEvenRProp GB b → (ℓ b).val < (ℓstar b).val := by
  classical
  have := Fintype.ofFinite A
  intro GB
  obtain ⟨M₀, hM₀⟩ := exists_isMaxMatching GB
  let ER : Finset B := (reqB mode ℓ).filter fun b => b ∈ dmEvenR GB M₀
  let T₀ : Finset B := ER.filter fun b => (ℓ b).val = (ℓstar b).val
  suffices hT₀ : T₀ = ∅ by
    intro b hbReq hbProp
    have hbER : b ∈ ER :=
      Finset.mem_filter.mpr ⟨hbReq, (dmEvenRProp_iff_mem_dmEvenR hM₀ b).mp hbProp⟩
    have hnot : b ∉ T₀ := by rw [hT₀]; exact Finset.notMem_empty b
    have hne : (ℓ b).val ≠ (ℓstar b).val := fun h => hnot (Finset.mem_filter.mpr ⟨hbER, h⟩)
    have := hle b
    omega
  by_contra hneT₀
  have hT₀nonempty : T₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hneT₀
  have hMstar := (isThreeLevelWitness_iff.mp hwit).1
  obtain ⟨_, _, _, hreqBstar⟩ := isThreeLevelWitness_and_mode_iff.mp ⟨hwit, hmode⟩
  have hT₀subMstar : T₀ ⊆ matchedRight Mstar := by
    intro b hb
    have hbER := (Finset.mem_filter.mp hb).1
    have hbEq : (ℓ b).val = (ℓstar b).val := (Finset.mem_filter.mp hb).2
    have hbReq := (Finset.mem_filter.mp hbER).1
    refine hreqBstar ?_
    cases mode with
    | plain =>
      have h1 : (ℓ b).val ≤ 1 := by simpa [reqB] using hbReq
      simp [reqB, ← hbEq, h1]
    | forbidA a₀ =>
      have h1 : (ℓ b).val ≤ 1 := by simpa [reqB] using hbReq
      simp [reqB, ← hbEq, h1]
    | forceEdge a₀ b₀ =>
      rcases (by simpa [reqB] using hbReq : (ℓ b).val ≤ 1 ∨ b = b₀) with h1 | rfl
      · simp [reqB, ← hbEq, h1]
      · simp [reqB]
  let SA : Finset A := (Mstar.filter fun e => e.2 ∈ T₀).image Prod.fst
  have hSA_card : SA.card = T₀.card := by
    have h1 : SA.card = (Mstar.filter fun e => e.2 ∈ T₀).card := by
      refine Finset.card_image_of_injOn ?_
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 (ha : a₁ = a₂)
      subst ha
      exact Prod.ext rfl
        (hMstar.2.1 a₁ b₁ b₂ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1)
    have h2 : ((Mstar.filter fun e => e.2 ∈ T₀).image Prod.snd) = T₀ := by
      ext b
      simp only [Finset.mem_image, Finset.mem_filter, Prod.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun h => h.2, fun hb => ⟨mem_matchedRight.mp (hT₀subMstar hb), hb⟩⟩
    have h3 : ((Mstar.filter fun e => e.2 ∈ T₀).image Prod.snd).card =
        (Mstar.filter fun e => e.2 ∈ T₀).card := by
      refine Finset.card_image_of_injOn ?_
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 (hb : b₁ = b₂)
      subst hb
      exact Prod.ext
        (hMstar.2.2 a₁ a₂ b₁ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1) rfl
    rw [h1, ← h3, h2]
  have hdm := dulmageMendelsohn_properties hM₀
  have hSA_sub_OL : SA ⊆ dmOddL GB M₀ := by
    intro a ha
    obtain ⟨⟨a', b⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨habM, hbT₀⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hbER, hbEq⟩ := Finset.mem_filter.mp hbT₀
    obtain ⟨hbReq, hbDM⟩ := Finset.mem_filter.mp hbER
    have habGB : GB (a', b) = true := by
      simp [GB, restrictRight, hbReq, exact_monotone_tightness hwit hmode hle habM hbEq]
    have hnoEU := hdm.2.2.2.2 a' b hbDM
    rcases dmPartitionL GB M₀ a' with haE | haO | haU
    · exact Bool.noConfusion ((hnoEU (Or.inl haE)).symm.trans habGB)
    · exact haO
    · exact Bool.noConfusion ((hnoEU (Or.inr haU)).symm.trans habGB)
  -- No edge of `GB` connects `SA` to `ER \ T₀`.
  have hnoCross : ∀ a ∈ SA, ∀ b ∈ ER, b ∉ T₀ → GB (a, b) = false := by
    intro a ha b hbER hbNot
    cases hGB : GB (a, b)
    · rfl
    · exfalso
      obtain ⟨⟨a', bStay⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hStayM, hStayT₀⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hStayER, hStayEq⟩ := Finset.mem_filter.mp hStayT₀
      have hStayReq := (Finset.mem_filter.mp hStayER).1
      have hUpReq := (Finset.mem_filter.mp hbER).1
      have hUpNe : (ℓ b).val ≠ (ℓstar b).val := fun h => hbNot (Finset.mem_filter.mpr ⟨hbER, h⟩)
      have hUpStrict : (ℓ b).val < (ℓstar b).val := lt_of_le_of_ne (hle b) hUpNe
      have hUpLvl : I.levelGraph mode ℓ (a', b) = true := ((Bool.and_eq_true _ _).mp hGB).2
      exact no_cross_edge_in_GB hwit hmode hle hStayM hStayEq hStayReq hUpReq hUpStrict hUpLvl
  -- Every `a ∈ SA` is matched in `M₀` to some `b ∈ T₀`!
  let M₀_SA : Finset B := (M₀.filter fun e => e.1 ∈ SA).image Prod.snd
  have hM₀_SA_sub : M₀_SA ⊆ T₀ := by
    intro b hb
    obtain ⟨⟨a, b'⟩, hmem, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hab'M₀, haSA⟩ := Finset.mem_filter.mp hmem
    have haOL : a ∈ dmOddL GB M₀ := hSA_sub_OL haSA
    have hb'DM : b' ∈ dmEvenR GB M₀ := hdm.2.2.1.2.2.2.1 a b' hab'M₀ haOL
    have hab'GB : GB (a, b') = true := hM₀.1.1 (a, b') hab'M₀
    have hb'Req : b' ∈ reqB mode ℓ := of_decide_eq_true ((Bool.and_eq_true _ _).mp hab'GB).1
    have hb'ER : b' ∈ ER := Finset.mem_filter.mpr ⟨hb'Req, hb'DM⟩
    by_contra hb'Not
    exact Bool.noConfusion ((hnoCross a haSA b' hb'ER hb'Not).symm.trans hab'GB)
  have hM₀_SA_card : M₀_SA.card = SA.card := by
    have hsatO : SA ⊆ matchedLeft M₀ := fun a ha =>
      hdm.2.2.1.1 (Finset.mem_union_left _ (hSA_sub_OL ha))
    have h1 : M₀_SA.card = (M₀.filter fun e => e.1 ∈ SA).card := by
      refine Finset.card_image_of_injOn ?_
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 (hb : b₁ = b₂)
      subst hb
      exact Prod.ext
        (hM₀.1.2.2 a₁ a₂ b₁ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1) rfl
    have h2 : ((M₀.filter fun e => e.1 ∈ SA).image Prod.fst) = SA := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Prod.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun h => h.2, fun ha => ⟨mem_matchedLeft.mp (hsatO ha), ha⟩⟩
    have h3 : ((M₀.filter fun e => e.1 ∈ SA).image Prod.fst).card =
        (M₀.filter fun e => e.1 ∈ SA).card := by
      refine Finset.card_image_of_injOn ?_
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 (ha : a₁ = a₂)
      subst ha
      exact Prod.ext rfl
        (hM₀.1.2.1 a₁ b₁ b₂ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1)
    rw [h1, ← h3, h2]
  have hM₀_SA_eq : M₀_SA = T₀ :=
    Finset.eq_of_subset_of_card_le hM₀_SA_sub (by rw [hM₀_SA_card, hSA_card])
  -- Induct on `j`: `altLeft (flipBip GB) (flipMatching M₀) j` never enters `T₀`!
  have hdisj : ∀ j, ∀ b ∈ altLeft (flipBip GB) (flipMatching M₀) j, b ∉ T₀ := by
    intro j
    induction j with
    | zero =>
      intro b hb hbT₀
      rw [← hM₀_SA_eq] at hbT₀
      obtain ⟨⟨a, b'⟩, hmem, rfl⟩ := Finset.mem_image.mp hbT₀
      have hab'M₀ := (Finset.mem_filter.mp hmem).1
      exact (mem_altLeft_zero.mp hb) (mem_matchedLeft.mpr ⟨a, mem_flipMatching.mpr hab'M₀⟩)
    | succ k ih =>
      intro b hb hbT₀
      rcases mem_altLeft_succ.mp hb with hprev | ⟨a, hbaFlip, haR⟩
      · exact ih b hprev hbT₀
      · have habM₀ : (a, b) ∈ M₀ := mem_flipMatching.mp hbaFlip
        have haSA : a ∈ SA := by
          rw [← hM₀_SA_eq] at hbT₀
          obtain ⟨⟨a₁, b₁⟩, hmem, hbEq⟩ := Finset.mem_image.mp hbT₀
          dsimp only at hbEq
          subst hbEq
          obtain ⟨ha₁bM₀, ha₁SA⟩ := Finset.mem_filter.mp hmem
          have heqA : a = a₁ := hM₀.1.2.2 a a₁ b₁ habM₀ ha₁bM₀
          exact heqA ▸ ha₁SA
        obtain ⟨b', hb'alt, hb'aG⟩ := mem_altRight.mp haR
        have hab'GB : GB (a, b') = true := by rwa [flipBip_apply] at hb'aG
        have hb'Req : b' ∈ reqB mode ℓ := of_decide_eq_true ((Bool.and_eq_true _ _).mp hab'GB).1
        have hb'DM : b' ∈ dmEvenR GB M₀ := by
          rw [dmEvenR_eq_altLeft]
          exact altLeft_subset_card (flipBip GB) (flipMatching M₀) k hb'alt
        have hb'ER : b' ∈ ER := Finset.mem_filter.mpr ⟨hb'Req, hb'DM⟩
        have hb'NotT₀ : b' ∉ T₀ := ih b' hb'alt
        exact Bool.noConfusion ((hnoCross a haSA b' hb'ER hb'NotT₀).symm.trans hab'GB)
  obtain ⟨b₀, hb₀T₀⟩ := hT₀nonempty
  have hb₀DM : b₀ ∈ dmEvenR GB M₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₀T₀).1).2
  rw [dmEvenR_eq_altLeft] at hb₀DM
  exact hdisj (Fintype.card B) b₀ hb₀DM hb₀T₀

/-- **Lemma C (`STUCK_A` Pigeonhole Contradiction)**: if `M_B` is a matching of `levelGraph I mode`
at `ℓ` saturating `reqB mode ℓ`, and `levelGraph I mode ℓ` has NO matching saturating
`reqA I mode ℓ`, then NO valid witness `(M*, ℓ*)` exists with `ℓ ≤ ℓ*`. -/
private lemma stuckA_contradiction [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {I : TwoSidedOneTieInstance A B} {mode : SolverMode A B} {ℓ : B → Fin 3}
    (hMBex : ∃ MB, IsMatching (I.levelGraph mode ℓ) MB ∧ reqB mode ℓ ⊆ matchedRight MB)
    (hNoSatA : ¬ HasSatLeft (I.levelGraph mode ℓ) (I.reqA mode ℓ))
    {Mstar : Finset (A × B)} {ℓstar : B → Fin 3}
    (hwit : I.IsThreeLevelWitness Mstar ℓstar) (hmode : MatchesMode mode Mstar)
    (hle : ∀ b, (ℓ b).val ≤ (ℓstar b).val) : False := by
  classical
  obtain ⟨MB, hMB, hMBsat⟩ := hMBex
  let GA := restrictLeft (I.levelGraph mode ℓ) (I.reqA mode ℓ)
  obtain ⟨MA, hMA⟩ := exists_isMaxMatching GA
  let SA : Finset A := (I.reqA mode ℓ).filter fun a => a ∈ dmEvenL GA MA
  let TB : Finset B := dmOddR GA MA
  have hdmA := dulmageMendelsohn_properties hMA
  -- `SA` has strictly more vertices than `TB` because `MA` fails to saturate `reqA`.
  have hTB_lt_SA : TB.card < SA.card := by
    have hUnmA : ∃ a ∈ I.reqA mode ℓ, a ∉ matchedLeft MA := by
      by_contra hall
      push Not at hall
      refine hNoSatA ⟨MA, ?_, hall⟩
      exact ⟨fun e he => ((Bool.and_eq_true _ _).mp (hMA.1.1 e he)).2, hMA.1.2.1, hMA.1.2.2⟩
    obtain ⟨aFree, haFreeReq, haFreeNot⟩ := hUnmA
    have haFreeSA : aFree ∈ SA := by
      refine Finset.mem_filter.mpr ⟨haFreeReq, ?_⟩
      rw [dmEvenL_eq_altLeft]
      exact altLeft_mono (Nat.zero_le _) (mem_altLeft_zero.mpr haFreeNot)
    -- Every `b ∈ TB` is matched in `MA` to a unique `a ∈ SA \ {aFree}`.
    let fA : Finset A := (MA.filter fun e => e.2 ∈ TB).image Prod.fst
    have hfA_sub : fA ⊆ SA.erase aFree := by
      intro a ha
      obtain ⟨⟨a', b⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨habMA, hbTB⟩ := Finset.mem_filter.mp hmem
      have habGA : GA (a', b) = true := hMA.1.1 (a', b) habMA
      have haReq : a' ∈ I.reqA mode ℓ := of_decide_eq_true ((Bool.and_eq_true _ _).mp habGA).1
      have haEven : a' ∈ dmEvenL GA MA := hdmA.2.2.1.2.2.2.2.1 a' b habMA hbTB
      have hne : a' ≠ aFree := fun h => haFreeNot (mem_matchedLeft.mpr ⟨b, h ▸ habMA⟩)
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨haReq, haEven⟩⟩
    have hfA_card : fA.card = TB.card := by
      have hTBsat : TB ⊆ matchedRight MA := fun b hb =>
        hdmA.2.2.1.2.1 (Finset.mem_union_left _ hb)
      have h1 : fA.card = (MA.filter fun e => e.2 ∈ TB).card := by
        refine Finset.card_image_of_injOn ?_
        rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 (ha : a₁ = a₂)
        subst ha
        exact Prod.ext rfl
          (hMA.1.2.1 a₁ b₁ b₂ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1)
      have h2 : ((MA.filter fun e => e.2 ∈ TB).image Prod.snd) = TB := by
        ext b
        simp only [Finset.mem_image, Finset.mem_filter, Prod.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun h => h.2, fun hb => ⟨mem_matchedRight.mp (hTBsat hb), hb⟩⟩
      have h3 : ((MA.filter fun e => e.2 ∈ TB).image Prod.snd).card =
          (MA.filter fun e => e.2 ∈ TB).card := by
        refine Finset.card_image_of_injOn ?_
        rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 (hb : b₁ = b₂)
        subst hb
        exact Prod.ext
          (hMA.1.2.2 a₁ a₂ b₁ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1) rfl
      rw [h1, ← h3, h2]
    have hleCard : TB.card ≤ (SA.erase aFree).card := hfA_card ▸ Finset.card_le_card hfA_sub
    have herase : (SA.erase aFree).card + 1 = SA.card := Finset.card_erase_add_one haFreeSA
    omega
  -- Every `levelGraph`-neighbor of `a ∈ SA` belongs to `TB`.
  have hSA_nbr : ∀ a ∈ SA, ∀ b, I.levelGraph mode ℓ (a, b) = true → b ∈ TB := by
    intro a ha b hH
    obtain ⟨haReq, haEven⟩ := Finset.mem_filter.mp ha
    have habGA : GA (a, b) = true := by simp [GA, restrictLeft, haReq, hH]
    have hnoEU := hdmA.2.2.2.1 a b haEven
    rcases dmPartitionR GA MA b with hbE | hbO | hbU
    · exact Bool.noConfusion ((hnoEU (Or.inl hbE)).symm.trans habGA)
    · exact hbO
    · exact Bool.noConfusion ((hnoEU (Or.inr hbU)).symm.trans habGA)
  -- Define `X = {b : ℓ b < ℓ* b}` and `Y = MB(X)`.
  let X : Finset B := Finset.univ.filter fun b => (ℓ b).val < (ℓstar b).val
  have hXsubReqB : X ⊆ reqB mode ℓ := by
    intro b hb
    have hlt : (ℓ b).val < (ℓstar b).val := (Finset.mem_filter.mp hb).2
    have h1 : (ℓ b).val ≤ 1 := by have := (ℓstar b).isLt; omega
    cases mode <;> simp [reqB, h1]
  have hXsubMB : X ⊆ matchedRight MB := hXsubReqB.trans hMBsat
  let Y : Finset A := (MB.filter fun e => e.2 ∈ X).image Prod.fst
  have hY_card : Y.card = X.card := by
    have h1 : Y.card = (MB.filter fun e => e.2 ∈ X).card := by
      refine Finset.card_image_of_injOn ?_
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 (ha : a₁ = a₂)
      subst ha
      exact Prod.ext rfl (hMB.2.1 a₁ b₁ b₂ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1)
    have h2 : ((MB.filter fun e => e.2 ∈ X).image Prod.snd) = X := by
      ext b
      simp only [Finset.mem_image, Finset.mem_filter, Prod.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun h => h.2, fun hb => ⟨mem_matchedRight.mp (hXsubMB hb), hb⟩⟩
    have h3 : ((MB.filter fun e => e.2 ∈ X).image Prod.snd).card =
        (MB.filter fun e => e.2 ∈ X).card := by
      refine Finset.card_image_of_injOn ?_
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 (hb : b₁ = b₂)
      subst hb
      exact Prod.ext (hMB.2.2 a₁ a₂ b₁ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1) rfl
    rw [h1, ← h3, h2]
  -- `MB` injects `SA ∩ Y` into `TB ∩ X`, so `|SA ∩ Y| ≤ |TB ∩ X|`.
  have hInter_le : (SA ∩ Y).card ≤ (TB ∩ X).card := by
    let img : Finset B := (MB.filter fun e => e.1 ∈ SA ∩ Y).image Prod.snd
    have himg_sub : img ⊆ TB ∩ X := by
      intro b hb
      obtain ⟨⟨a, b'⟩, hmem, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hab'MB, haInter⟩ := Finset.mem_filter.mp hmem
      obtain ⟨haSA, haY⟩ := Finset.mem_inter.mp haInter
      have hb'TB : b' ∈ TB := hSA_nbr a haSA b' (hMB.1 (a, b') hab'MB)
      obtain ⟨⟨a₁, b₁⟩, hmem₁, haEq⟩ := Finset.mem_image.mp haY
      dsimp only at haEq; subst haEq
      obtain ⟨hab₁MB, hb₁X⟩ := Finset.mem_filter.mp hmem₁
      have hbEq : b' = b₁ := hMB.2.1 a₁ b' b₁ hab'MB hab₁MB
      exact Finset.mem_inter.mpr ⟨hb'TB, hbEq ▸ hb₁X⟩
    have himg_card : img.card = (SA ∩ Y).card := by
      have hsubL : SA ∩ Y ⊆ matchedLeft MB := by
        intro a ha
        obtain ⟨⟨a₁, b₁⟩, hmem₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ha).2
        exact mem_matchedLeft.mpr ⟨b₁, (Finset.mem_filter.mp hmem₁).1⟩
      have h1 : img.card = (MB.filter fun e => e.1 ∈ SA ∩ Y).card := by
        refine Finset.card_image_of_injOn ?_
        rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 (hb : b₁ = b₂)
        subst hb
        exact Prod.ext
          (hMB.2.2 a₁ a₂ b₁ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1) rfl
      have h2 : ((MB.filter fun e => e.1 ∈ SA ∩ Y).image Prod.fst) = SA ∩ Y := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Prod.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun h => h.2, fun ha => ⟨mem_matchedLeft.mp (hsubL ha), ha⟩⟩
      have h3 : ((MB.filter fun e => e.1 ∈ SA ∩ Y).image Prod.fst).card =
          (MB.filter fun e => e.1 ∈ SA ∩ Y).card := by
        refine Finset.card_image_of_injOn ?_
        rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 (ha : a₁ = a₂)
        subst ha
        exact Prod.ext rfl
          (hMB.2.1 a₁ b₁ b₂ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1)
      rw [h1, ← h3, h2]
    exact himg_card ▸ Finset.card_le_card himg_sub
  -- `M*` matches every `a ∈ SA ∪ Y` into `TB ∪ X`, so `|SA ∪ Y| ≤ |TB ∪ X|`.
  obtain ⟨hMstar, _, hUnmAstar, hMatchstar⟩ := isThreeLevelWitness_iff.mp hwit
  obtain ⟨_, _, hreqAstar, _⟩ := isThreeLevelWitness_and_mode_iff.mp ⟨hwit, hmode⟩
  have hUnion_sat : SA ∪ Y ⊆ matchedLeft Mstar := by
    intro a ha
    rcases Finset.mem_union.mp ha with haSA | haY
    · have haReq := (Finset.mem_filter.mp haSA).1
      refine hreqAstar ?_
      cases mode with
      | plain =>
        obtain ⟨b, hadj, h1⟩ : ∃ b, I.adj (a, b) = true ∧ 1 ≤ (ℓ b).val := by
          simpa [reqA] using haReq
        simp only [reqA, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨b, hadj, le_trans h1 (hle b)⟩
      | forbidA a₀ =>
        obtain ⟨hne, b, hadj, h1⟩ : a ≠ a₀ ∧ ∃ b, I.adj (a, b) = true ∧ 1 ≤ (ℓ b).val := by
          simpa [reqA] using haReq
        simp only [reqA, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hne, b, hadj, le_trans h1 (hle b)⟩
      | forceEdge a₀ b₀ =>
        rcases (by simpa [reqA] using haReq :
          a = a₀ ∨ ∃ b, I.adj (a, b) = true ∧ 1 ≤ (ℓ b).val) with rfl | ⟨b, hadj, h1⟩
        · simp [reqA]
        · simp only [reqA, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr ⟨b, hadj, le_trans h1 (hle b)⟩
    · obtain ⟨⟨a', b⟩, hmem, rfl⟩ := Finset.mem_image.mp haY
      obtain ⟨habMB, hbX⟩ := Finset.mem_filter.mp hmem
      have hadj : I.adj (a', b) = true := (isPlainLevelEdge_of_levelGraph (hMB.1 (a', b) habMB)).1
      have hlt : (ℓ b).val < (ℓstar b).val := (Finset.mem_filter.mp hbX).2
      by_contra hnot
      have hMa' : partnerA Mstar a' = none := partnerA_eq_none_iff.mpr fun b' hb' =>
        hnot (mem_matchedLeft.mpr ⟨b', hb'⟩)
      have := hUnmAstar a' hMa' b hadj
      omega
  have hUnion_map : ∀ a ∈ SA ∪ Y, ∀ b', (a, b') ∈ Mstar → b' ∈ TB ∪ X := by
    intro a ha b' hab'
    by_cases hb'X : b' ∈ X
    · exact Finset.mem_union_right _ hb'X
    · have hb'Eq : (ℓ b').val = (ℓstar b').val := by
        have h1 := hle b'
        have hnot : ¬ (ℓ b').val < (ℓstar b').val := fun h =>
          hb'X (Finset.mem_filter.mpr ⟨Finset.mem_univ b', h⟩)
        omega
      rcases Finset.mem_union.mp ha with haSA | haY
      · have hH := exact_monotone_tightness hwit hmode hle hab' hb'Eq
        exact Finset.mem_union_left _ (hSA_nbr a haSA b' hH)
      · -- `a ∈ Y` and `(a, b') ∈ M*` with `b' ∉ X` is impossible!
        exfalso
        obtain ⟨⟨a', b⟩, hmem, rfl⟩ := Finset.mem_image.mp haY
        obtain ⟨habMB, hbX⟩ := Finset.mem_filter.mp hmem
        have hbStrict : (ℓ b).val < (ℓstar b).val := (Finset.mem_filter.mp hbX).2
        have hne : b ≠ b' := fun h => hb'X (h ▸ hbX)
        have hpB := isPlainLevelEdge_of_levelGraph (hMB.1 (a', b) habMB)
        have hadj' : I.adj (a', b') = true := hMstar.1 (a', b') hab'
        have hbLe1 : (ℓ b).val ≤ 1 := by have := (ℓstar b).isLt; omega
        by_cases hb0 : (ℓ b).val = 0
        · have hb'Le1 : (ℓ b').val ≤ 1 := (hpB.2.1 hb0).1 b' hadj'
          have hrankLe : I.rankA a' b ≤ I.rankA a' b' := (hpB.2.1 hb0).2 b' hadj'
          have hrankNe : I.rankA a' b ≠ I.rankA a' b' := fun h =>
            hne (I.strictA a' b b' hpB.1 hadj' h)
          have hrankLt : I.rankA a' b < I.rankA a' b' := by omega
          have hltStar := (hMatchstar a' b' hab' b hpB.1).1 hrankLt
          omega
        · have hb1 : (ℓ b).val = 1 := by omega
          have hbStar2 : (ℓstar b).val = 2 := by have := (ℓstar b).isLt; omega
          have hb'Ge1 : 1 ≤ (ℓ b').val := by
            by_contra hlt1
            have hb'Star0 : (ℓstar b').val = 0 := by omega
            by_cases hrank : I.rankA a' b < I.rankA a' b'
            · have := (hMatchstar a' b' hab' b hpB.1).1 hrank; omega
            · have hrankNe : I.rankA a' b ≠ I.rankA a' b' := fun h =>
                hne (I.strictA a' b b' hpB.1 hadj' h)
              have hrankGt : I.rankA a' b' < I.rankA a' b := by omega
              have := (hMatchstar a' b' hab' b hpB.1).2 hrankGt; omega
          have hrankLe : I.rankA a' b ≤ I.rankA a' b' := hpB.2.2.1 hb1 b' hadj' hb'Ge1
          have hrankNe : I.rankA a' b ≠ I.rankA a' b' := fun h =>
            hne (I.strictA a' b b' hpB.1 hadj' h)
          have hrankLt : I.rankA a' b < I.rankA a' b' := by omega
          have hltStar := (hMatchstar a' b' hab' b hpB.1).1 hrankLt
          have hlt3 := (ℓstar b').isLt
          omega
  have hUnion_le : (SA ∪ Y).card ≤ (TB ∪ X).card := by
    let img : Finset B := (Mstar.filter fun e => e.1 ∈ SA ∪ Y).image Prod.snd
    have himg_sub : img ⊆ TB ∪ X := by
      intro b hb
      obtain ⟨⟨a, b'⟩, hmem, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hab', haU⟩ := Finset.mem_filter.mp hmem
      exact hUnion_map a haU b' hab'
    have himg_card : img.card = (SA ∪ Y).card := by
      have h1 : img.card = (Mstar.filter fun e => e.1 ∈ SA ∪ Y).card := by
        refine Finset.card_image_of_injOn ?_
        rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 (hb : b₁ = b₂)
        subst hb
        exact Prod.ext
          (hMstar.2.2 a₁ a₂ b₁ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1) rfl
      have h2 : ((Mstar.filter fun e => e.1 ∈ SA ∪ Y).image Prod.fst) = SA ∪ Y := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Prod.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun h => h.2, fun ha => ⟨mem_matchedLeft.mp (hUnion_sat ha), ha⟩⟩
      have h3 : ((Mstar.filter fun e => e.1 ∈ SA ∪ Y).image Prod.fst).card =
          (Mstar.filter fun e => e.1 ∈ SA ∪ Y).card := by
        refine Finset.card_image_of_injOn ?_
        rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 (ha : a₁ = a₂)
        subst ha
        exact Prod.ext rfl
          (hMstar.2.1 a₁ b₁ b₂ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1)
      rw [h1, ← h3, h2]
    exact himg_card ▸ Finset.card_le_card himg_sub
  have hIE1 := Finset.card_union_add_card_inter SA Y
  have hIE2 := Finset.card_union_add_card_inter TB X
  omega

/-! ### 4. The Monotone DM Solver and Complete Correctness Proof -/

/-- State of the monotone Dulmage–Mendelsohn solver. -/
inductive SolverState (B : Type*)
  | running (ℓ : B → Fin 3)
  | accepted
  | rejected

/-- Raise every job in `E_R` (whose current level is `< 2`) by `1`. -/
def raiseLevels [DecidableEq B] (ℓ : B → Fin 3) (ER : Finset B) : B → Fin 3 :=
  fun b => if b ∈ ER then
    if h : (ℓ b).val < 2 then ⟨(ℓ b).val + 1, by omega⟩ else ℓ b
  else ℓ b

/-- One iteration of the monotone Dulmage–Mendelsohn solver for `(I, mode)`. -/
noncomputable def solverStep [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (I : TwoSidedOneTieInstance A B) (mode : SolverMode A B) :
    SolverState B → SolverState B
  | .accepted => .accepted
  | .rejected => .rejected
  | .running ℓ => by
    classical
    exact if ¬ I.modeOK mode ℓ then .rejected
    else
      let GB := restrictRight (I.levelGraph mode ℓ) (reqB mode ℓ)
      let ER := (reqB mode ℓ).filter fun b => dmEvenRProp GB b
      if ER.Nonempty then
        if ∃ b ∈ ER, (ℓ b).val = 2 then .rejected
        else .running (raiseLevels ℓ ER)
      else
        if HasSatLeft (I.levelGraph mode ℓ) (I.reqA mode ℓ) then .accepted
        else .rejected

/-- Full `(2|B| + 1)`-round monotone Dulmage–Mendelsohn solver starting from `ℓ ≡ 0`. -/
noncomputable def solverRun [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (I : TwoSidedOneTieInstance A B) (mode : SolverMode A B) : SolverState B :=
  (I.solverStep mode)^[2 * Fintype.card B + 1] (.running fun _ => ⟨0, by omega⟩)

/-- Helper: when no job of `reqB mode ℓ` satisfies `dmEvenRProp`, `levelGraph I mode ℓ` admits a
matching saturating `reqB mode ℓ`. -/
private lemma exists_satRight_of_er_empty [Finite A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {I : TwoSidedOneTieInstance A B} {mode : SolverMode A B} {ℓ : B → Fin 3}
    (hEmpty : ∀ b ∈ reqB mode ℓ,
      ¬ dmEvenRProp (restrictRight (I.levelGraph mode ℓ) (reqB mode ℓ)) b) :
    ∃ MB, IsMatching (I.levelGraph mode ℓ) MB ∧ reqB mode ℓ ⊆ matchedRight MB := by
  classical
  let GB := restrictRight (I.levelGraph mode ℓ) (reqB mode ℓ)
  obtain ⟨M₀, hM₀⟩ := exists_isMaxMatching GB
  refine ⟨M₀, ⟨fun e he => ((Bool.and_eq_true _ _).mp (hM₀.1.1 e he)).2, hM₀.1.2.1, hM₀.1.2.2⟩, ?_⟩
  intro b hbReq
  by_contra hnot
  exact hEmpty b hbReq ⟨M₀, hM₀, hnot⟩

/-- Loop invariant preserved by `solverStep` at step `t`:
1. `accepted → HasPopularInMode I mode`;
2. `rejected → ¬ HasPopularInMode I mode`;
3. `running ℓ → (∀ M* ℓ*, IsThreeLevelWitness I M* ℓ* → MatchesMode mode M* → ℓ ≤ ℓ*) ∧
   t ≤ ∑ b, (ℓ b).val`. -/
private def SolverInv [Fintype A] [Fintype B] (I : TwoSidedOneTieInstance A B)
    (mode : SolverMode A B) (t : ℕ) : SolverState B → Prop
  | .accepted => I.HasPopularInMode mode
  | .rejected => ¬ I.HasPopularInMode mode
  | .running ℓ =>
    (∀ Mstar ℓstar, I.IsThreeLevelWitness Mstar ℓstar → MatchesMode mode Mstar →
      ∀ b, (ℓ b).val ≤ (ℓstar b).val) ∧
    t ≤ ∑ b : B, (ℓ b).val

private lemma solverInv_step [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (I : TwoSidedOneTieInstance A B) (mode : SolverMode A B)
    {t : ℕ} {s : SolverState B} (hinv : I.SolverInv mode t s) :
    I.SolverInv mode (t + 1) (I.solverStep mode s) := by
  classical
  cases s with
  | accepted => exact hinv
  | rejected => exact hinv
  | running ℓ =>
    obtain ⟨hLower, hSum⟩ := hinv
    unfold solverStep
    dsimp only
    by_cases hok : I.modeOK mode ℓ
    · simp only [hok, not_true_eq_false, ite_false]
      let ER := (reqB mode ℓ).filter fun b =>
        dmEvenRProp (restrictRight (I.levelGraph mode ℓ) (reqB mode ℓ)) b
      change I.SolverInv mode (t + 1)
        (if ER.Nonempty then
          if ∃ b ∈ ER, (ℓ b).val = 2 then .rejected
          else .running (raiseLevels ℓ ER)
        else
          if HasSatLeft (I.levelGraph mode ℓ) (I.reqA mode ℓ) then .accepted
          else .rejected)
      by_cases hER : ER.Nonempty
      · simp only [hER, ite_true]
        by_cases htwo : ∃ b ∈ ER, (ℓ b).val = 2
        · simp only [htwo, ite_true]
          rintro ⟨Mstar, hpop, hmode⟩
          obtain ⟨ℓstar, hwit⟩ := twoSided_popular_iff_exists_threeLevelWitness.mp hpop
          have hle := hLower Mstar ℓstar hwit hmode
          obtain ⟨b, hbER, hb2⟩ := htwo
          obtain ⟨hbReq, hbProp⟩ := Finset.mem_filter.mp hbER
          have hlt := dmEvenR_strict_lt hwit hmode hle b hbReq hbProp
          have := (ℓstar b).isLt
          omega
        · simp only [htwo, ite_false]
          refine ⟨fun Mstar ℓstar hwit hmode b => ?_, ?_⟩
          · have hle := hLower Mstar ℓstar hwit hmode
            dsimp only [raiseLevels]
            by_cases hbER : b ∈ ER
            · simp only [hbER, ite_true]
              obtain ⟨hbReq, hbProp⟩ := Finset.mem_filter.mp hbER
              have hlt := dmEvenR_strict_lt hwit hmode hle b hbReq hbProp
              have hne2 : (ℓ b).val ≠ 2 := fun h => htwo ⟨b, hbER, h⟩
              have hlt2 : (ℓ b).val < 2 := by have := (ℓ b).isLt; omega
              simp only [hlt2, dite_true]
              omega
            · simp only [hbER, ite_false]
              exact hle b
          · obtain ⟨b₀, hb₀ER⟩ := hER
            have hleEach : ∀ b : B, (ℓ b).val ≤ (raiseLevels ℓ ER b).val := by
              intro b
              dsimp only [raiseLevels]
              split_ifs
              · exact Nat.le_succ _
              · exact le_rfl
              · exact le_rfl
            have hstrict0 : (ℓ b₀).val + 1 ≤ (raiseLevels ℓ ER b₀).val := by
              have hne2 : (ℓ b₀).val ≠ 2 := fun h => htwo ⟨b₀, hb₀ER, h⟩
              have hlt2 : (ℓ b₀).val < 2 := by have := (ℓ b₀).isLt; omega
              simp [raiseLevels, hb₀ER, hlt2]
            have hsum_inc : (∑ b : B, (ℓ b).val) + 1 ≤ ∑ b : B, (raiseLevels ℓ ER b).val := by
              have hsplit1 := Finset.add_sum_erase Finset.univ (fun b : B => (ℓ b).val)
                (Finset.mem_univ b₀)
              have hsplit2 := Finset.add_sum_erase Finset.univ
                (fun b : B => (raiseLevels ℓ ER b).val) (Finset.mem_univ b₀)
              have hrest : ∑ b ∈ Finset.univ.erase b₀, (ℓ b).val ≤
                  ∑ b ∈ Finset.univ.erase b₀, (raiseLevels ℓ ER b).val :=
                Finset.sum_le_sum fun b _ => hleEach b
              omega
            omega
      · simp only [hER, ite_false]
        have hEmpty : ∀ b ∈ reqB mode ℓ,
            ¬ dmEvenRProp (restrictRight (I.levelGraph mode ℓ) (reqB mode ℓ)) b :=
          fun b hb hprop => hER ⟨b, Finset.mem_filter.mpr ⟨hb, hprop⟩⟩
        have hMBex := exists_satRight_of_er_empty hEmpty
        by_cases hSatA : HasSatLeft (I.levelGraph mode ℓ) (I.reqA mode ℓ)
        · simp only [hSatA, ite_true]
          obtain ⟨M, hMlvl, hSatBoth⟩ := exists_matching_saturating_both hSatA hMBex
          obtain ⟨hSatL, hSatR⟩ := saturatesBoth_iff.mp hSatBoth
          obtain ⟨hwit, hmode⟩ :=
            isThreeLevelWitness_and_mode_iff.mpr ⟨hok, hMlvl, hSatL, hSatR⟩
          exact ⟨M, twoSided_popular_iff_exists_threeLevelWitness.mpr ⟨ℓ, hwit⟩, hmode⟩
        · simp only [hSatA, ite_false]
          rintro ⟨Mstar, hpop, hmode⟩
          obtain ⟨ℓstar, hwit⟩ := twoSided_popular_iff_exists_threeLevelWitness.mp hpop
          exact stuckA_contradiction hMBex hSatA hwit hmode (hLower Mstar ℓstar hwit hmode)
    · simp only [hok, not_false_eq_true, ite_true]
      rintro ⟨Mstar, hpop, hmode⟩
      obtain ⟨ℓstar, hwit⟩ := twoSided_popular_iff_exists_threeLevelWitness.mp hpop
      have hle := hLower Mstar ℓstar hwit hmode
      obtain ⟨hokStar, _, _, _⟩ := isThreeLevelWitness_and_mode_iff.mp ⟨hwit, hmode⟩
      cases mode with
      | plain => exact hok trivial
      | forbidA a₀ =>
        refine hok fun b hadj => ?_
        have h0 : (ℓstar b).val = 0 := hokStar b hadj
        have := hle b
        omega
      | forceEdge a₀ b₀ => exact hok hokStar

private lemma solverInv_iterate [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (I : TwoSidedOneTieInstance A B) (mode : SolverMode A B) (t : ℕ) :
    I.SolverInv mode t ((I.solverStep mode)^[t] (.running fun _ => ⟨0, by omega⟩)) := by
  induction t with
  | zero =>
    exact ⟨fun _ _ _ _ _ => Nat.zero_le _, Nat.zero_le _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact solverInv_step I mode ih

/-- **Exact correctness of the monotone Dulmage–Mendelsohn solver**:
`I.solverRun mode = .accepted` if and only if `I` admits a popular matching satisfying `mode`
(and otherwise `I.solverRun mode = .rejected`). -/
theorem solverRun_eq_accepted_iff [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (I : TwoSidedOneTieInstance A B) (mode : SolverMode A B) :
    I.solverRun mode = .accepted ↔ I.HasPopularInMode mode := by
  have hinv := solverInv_iterate I mode (2 * Fintype.card B + 1)
  change I.SolverInv mode (2 * Fintype.card B + 1) (I.solverRun mode) at hinv
  cases h : I.solverRun mode with
  | accepted =>
    rw [h] at hinv
    exact ⟨fun _ => hinv, fun _ => rfl⟩
  | rejected =>
    rw [h] at hinv
    exact ⟨fun hc => (by cases hc), fun hpop => absurd hpop hinv⟩
  | running ℓ =>
    exfalso
    rw [h] at hinv
    have hle : ∑ b : B, (ℓ b).val ≤ ∑ _b : B, (2 : ℕ) :=
      Finset.sum_le_sum fun b _ => by have := (ℓ b).isLt; omega
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    have := hinv.2
    omega

/-- **Complete solver characterization for single-agent `\RPMTwoSd`** (`thm:one-agent-poly`,
`main.tex:517`): `(I, I')` differing only at `a₀` admits a robust popular matching iff either
`I.solverRun (.forbidA a₀) = .accepted` or some incident edge `(a₀, b₀)` satisfies
`(mkHybridInstance a₀ b₀ I I').solverRun (.forceEdge a₀ b₀) = .accepted`. -/
theorem solver_decide_oneAgent_iff [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {a₀ : A} {I I' : TwoSidedOneTieInstance A B} (hp : PerturbedAt a₀ I I') :
    (∃ M, IsRobustPopular I I' M) ↔
      I.solverRun (.forbidA a₀) = .accepted ∨
      ∃ b₀, I.adj (a₀, b₀) = true ∧
        (mkHybridInstance a₀ b₀ I I').solverRun (.forceEdge a₀ b₀) = .accepted := by
  rw [exists_robustPopular_oneAgent_iff hp]
  constructor
  · rintro (⟨M, hunm, hpop⟩ | ⟨b₀, hadj, M, he, hpopH⟩)
    · exact Or.inl ((solverRun_eq_accepted_iff I (.forbidA a₀)).mpr ⟨M, hpop, hunm⟩)
    · exact Or.inr ⟨b₀, hadj,
        (solverRun_eq_accepted_iff _ (.forceEdge a₀ b₀)).mpr ⟨M, hpopH, he⟩⟩
  · rintro (hacc | ⟨b₀, hadj, hacc⟩)
    · obtain ⟨M, hpop, hunm⟩ := (solverRun_eq_accepted_iff I (.forbidA a₀)).mp hacc
      exact Or.inl ⟨M, hunm, hpop⟩
    · obtain ⟨M, hpopH, he⟩ := (solverRun_eq_accepted_iff _ (.forceEdge a₀ b₀)).mp hacc
      exact Or.inr ⟨b₀, hadj, M, he, hpopH⟩

/-- **Complete solver characterization for multi-instance single-agent `\RPMTwoSd`**
(`thm:multiple-instances`, `main.tex:534`): a nonempty finite family `fam : Fin k → ...` differing
only at `a₀` admits a robust popular matching iff either
`(fam ⟨0, hk⟩).solverRun (.forbidA a₀) = .accepted` or some incident edge `(a₀, b₀)` satisfies
`(mkMultiHybridInstance hk a₀ b₀ fam).solverRun (.forceEdge a₀ b₀) = .accepted`. -/
theorem solver_decide_multi_iff [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {k : ℕ} (hk : 0 < k) {a₀ : A} {fam : Fin k → TwoSidedOneTieInstance A B}
    (hp : MultiPerturbedAt a₀ fam) :
    (∃ M, IsMultiRobustPopular fam M) ↔
      (fam ⟨0, hk⟩).solverRun (.forbidA a₀) = .accepted ∨
      ∃ b₀, (fam ⟨0, hk⟩).adj (a₀, b₀) = true ∧
        (mkMultiHybridInstance hk a₀ b₀ fam).solverRun (.forceEdge a₀ b₀) = .accepted := by
  rw [exists_multiRobustPopular_iff hk hp]
  constructor
  · rintro (⟨M, hunm, hpop⟩ | ⟨b₀, hadj, M, he, hpopH⟩)
    · exact Or.inl ((solverRun_eq_accepted_iff _ (.forbidA a₀)).mpr ⟨M, hpop, hunm⟩)
    · exact Or.inr ⟨b₀, hadj,
        (solverRun_eq_accepted_iff _ (.forceEdge a₀ b₀)).mpr ⟨M, hpopH, he⟩⟩
  · rintro (hacc | ⟨b₀, hadj, hacc⟩)
    · obtain ⟨M, hpop, hunm⟩ := (solverRun_eq_accepted_iff _ (.forbidA a₀)).mp hacc
      exact Or.inl ⟨M, hunm, hpop⟩
    · obtain ⟨M, hpopH, he⟩ := (solverRun_eq_accepted_iff _ (.forceEdge a₀ b₀)).mp hacc
      exact Or.inr ⟨b₀, hadj, M, he, hpopH⟩

/-- Characterization of `HasSatLeft`. -/
theorem hasSatLeft_iff [DecidableEq A] {G : A × B → Bool} {S : Finset A} :
    HasSatLeft G S ↔ ∃ M, IsMatching G M ∧ S ⊆ matchedLeft M := by exact Iff.rfl

/-- Evaluation of `restrictLeft`. -/
theorem restrictLeft_apply [DecidableEq A] (G : A × B → Bool) (S : Finset A) (e : A × B) :
    restrictLeft G S e = (decide (e.1 ∈ S) && G e) := by rfl

/-- Evaluation of `restrictRight`. -/
theorem restrictRight_apply [DecidableEq B] (G : A × B → Bool) (T : Finset B) (e : A × B) :
    restrictRight G T e = (decide (e.2 ∈ T) && G e) := by rfl

/-- Evaluation of `deleteRight`. -/
theorem deleteRight_apply [DecidableEq B] (G : A × B → Bool) (b : B) (e : A × B) :
    deleteRight G b e = (decide (e.2 ≠ b) && G e) := by rfl

/-- Characterization of `isPlainLevelEdge`. -/
theorem isPlainLevelEdge_iff (I : TwoSidedOneTieInstance A B) (ℓ : B → Fin 3) (a : A) (b : B) :
    I.isPlainLevelEdge ℓ a b ↔
      I.adj (a, b) = true ∧
        ((ℓ b).val = 0 →
          (∀ b', I.adj (a, b') = true → (ℓ b').val ≤ 1) ∧
          (∀ b', I.adj (a, b') = true → I.rankA a b ≤ I.rankA a b')) ∧
        ((ℓ b).val = 1 →
          ∀ b', I.adj (a, b') = true → 1 ≤ (ℓ b').val → I.rankA a b ≤ I.rankA a b') ∧
        ((ℓ b).val = 2 →
          ∀ b', I.adj (a, b') = true → (ℓ b').val = 2 → I.rankA a b ≤ I.rankA a b') := by
  exact Iff.rfl

/-- Characterization of `modeOK` for `.plain`. -/
theorem modeOK_plain (I : TwoSidedOneTieInstance A B) (ℓ : B → Fin 3) :
    I.modeOK .plain ℓ ↔ True := by exact Iff.rfl

/-- Characterization of `modeOK` for `.forbidA`. -/
theorem modeOK_forbidA (I : TwoSidedOneTieInstance A B) (a₀ : A) (ℓ : B → Fin 3) :
    I.modeOK (.forbidA a₀) ℓ ↔ ∀ b, I.adj (a₀, b) = true → (ℓ b).val = 0 := by exact Iff.rfl

/-- Characterization of `modeOK` for `.forceEdge`. -/
theorem modeOK_forceEdge (I : TwoSidedOneTieInstance A B) (a₀ : A) (b₀ : B) (ℓ : B → Fin 3) :
    I.modeOK (.forceEdge a₀ b₀) ℓ ↔ I.adj (a₀, b₀) = true := by exact Iff.rfl

/-- Edge characterization of `levelGraph` for `.plain`. -/
theorem levelGraph_plain_iff [DecidableEq A] [DecidableEq B] (I : TwoSidedOneTieInstance A B)
    (ℓ : B → Fin 3) (e : A × B) :
    I.levelGraph .plain ℓ e = true ↔ I.isPlainLevelEdge ℓ e.1 e.2 := by
  classical simp [levelGraph]

/-- Edge characterization of `levelGraph` for `.forbidA`. -/
theorem levelGraph_forbidA_iff [DecidableEq A] [DecidableEq B] (I : TwoSidedOneTieInstance A B)
    (a₀ : A) (ℓ : B → Fin 3) (e : A × B) :
    I.levelGraph (.forbidA a₀) ℓ e = true ↔ e.1 ≠ a₀ ∧ I.isPlainLevelEdge ℓ e.1 e.2 := by
  classical simp [levelGraph]

/-- Edge characterization of `levelGraph` for `.forceEdge`. -/
theorem levelGraph_forceEdge_iff [DecidableEq A] [DecidableEq B] (I : TwoSidedOneTieInstance A B)
    (a₀ : A) (b₀ : B) (ℓ : B → Fin 3) (e : A × B) :
    I.levelGraph (.forceEdge a₀ b₀) ℓ e = true ↔
      (e.1 = a₀ ∧ e.2 = b₀ ∧ I.isPlainLevelEdge ℓ a₀ b₀) ∨
      (e.1 ≠ a₀ ∧ e.2 ≠ b₀ ∧ I.isPlainLevelEdge ℓ e.1 e.2) := by
  classical simp [levelGraph]

/-- Membership in `reqB` for `.plain`. -/
theorem mem_reqB_plain [Fintype B] [DecidableEq B] (ℓ : B → Fin 3) (b : B) :
    b ∈ reqB (A := A) .plain ℓ ↔ (ℓ b).val ≤ 1 := by
  classical simp [reqB]

/-- Membership in `reqB` for `.forbidA`. -/
theorem mem_reqB_forbidA [Fintype B] [DecidableEq B] (a₀ : A) (ℓ : B → Fin 3) (b : B) :
    b ∈ reqB (.forbidA a₀) ℓ ↔ (ℓ b).val ≤ 1 := by
  classical simp [reqB]

/-- Membership in `reqB` for `.forceEdge`. -/
theorem mem_reqB_forceEdge [Fintype B] [DecidableEq B] (a₀ : A) (b₀ : B) (ℓ : B → Fin 3) (b : B) :
    b ∈ reqB (.forceEdge a₀ b₀) ℓ ↔ (ℓ b).val ≤ 1 ∨ b = b₀ := by
  classical simp [reqB]

/-- Membership in `reqA` for `.plain`. -/
theorem mem_reqA_plain [Fintype A] [DecidableEq A] (I : TwoSidedOneTieInstance A B)
    (ℓ : B → Fin 3) (a : A) :
    a ∈ I.reqA .plain ℓ ↔ ∃ b, I.adj (a, b) = true ∧ 1 ≤ (ℓ b).val := by
  classical simp [reqA]

/-- Membership in `reqA` for `.forbidA`. -/
theorem mem_reqA_forbidA [Fintype A] [DecidableEq A] (I : TwoSidedOneTieInstance A B)
    (a₀ : A) (ℓ : B → Fin 3) (a : A) :
    a ∈ I.reqA (.forbidA a₀) ℓ ↔ a ≠ a₀ ∧ ∃ b, I.adj (a, b) = true ∧ 1 ≤ (ℓ b).val := by
  classical simp [reqA]

/-- Membership in `reqA` for `.forceEdge`. -/
theorem mem_reqA_forceEdge [Fintype A] [DecidableEq A] (I : TwoSidedOneTieInstance A B)
    (a₀ : A) (b₀ : B) (ℓ : B → Fin 3) (a : A) :
    a ∈ I.reqA (.forceEdge a₀ b₀) ℓ ↔ a = a₀ ∨ ∃ b, I.adj (a, b) = true ∧ 1 ≤ (ℓ b).val := by
  classical simp [reqA]

/-- Evaluation of `raiseLevels`. -/
theorem raiseLevels_apply [DecidableEq B] (ℓ : B → Fin 3) (ER : Finset B) (b : B) :
    raiseLevels ℓ ER b =
      if b ∈ ER then
        if h : (ℓ b).val < 2 then ⟨(ℓ b).val + 1, by omega⟩ else ℓ b
      else ℓ b := by rfl

/-- `solverStep` fixes `.accepted`. -/
theorem solverStep_accepted [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (I : TwoSidedOneTieInstance A B) (mode : SolverMode A B) :
    I.solverStep mode .accepted = .accepted := by rfl

/-- `solverStep` fixes `.rejected`. -/
theorem solverStep_rejected [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (I : TwoSidedOneTieInstance A B) (mode : SolverMode A B) :
    I.solverStep mode .rejected = .rejected := by rfl

/-- Step equation for `solverStep` on `.running ℓ`. -/
theorem solverStep_running [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (I : TwoSidedOneTieInstance A B) (mode : SolverMode A B) (ℓ : B → Fin 3)
    [d1 : Decidable (I.modeOK mode ℓ)]
    [d2 : DecidablePred fun b : B =>
      dmEvenRProp (restrictRight (I.levelGraph mode ℓ) (reqB mode ℓ)) b]
    [d3 : Decidable (HasSatLeft (I.levelGraph mode ℓ) (I.reqA mode ℓ))] :
    I.solverStep mode (.running ℓ) =
      if ¬ I.modeOK mode ℓ then .rejected
      else
        let GB := restrictRight (I.levelGraph mode ℓ) (reqB mode ℓ)
        let ER := (reqB mode ℓ).filter fun b => dmEvenRProp GB b
        if ER.Nonempty then
          if ∃ b ∈ ER, (ℓ b).val = 2 then .rejected
          else .running (raiseLevels ℓ ER)
        else
          if HasSatLeft (I.levelGraph mode ℓ) (I.reqA mode ℓ) then .accepted
          else .rejected := by
  classical
  unfold solverStep
  dsimp only
  have hEReq : @Finset.filter B (fun b => dmEvenRProp (restrictRight (I.levelGraph mode ℓ)
      (reqB mode ℓ)) b) (Classical.decPred _) (reqB mode ℓ) = @Finset.filter B (fun b =>
      dmEvenRProp (restrictRight (I.levelGraph mode ℓ) (reqB mode ℓ)) b) d2 (reqB mode ℓ) := by
    ext b; simp
  rw [hEReq]
  by_cases hok : I.modeOK mode ℓ
  · simp only [hok, not_true_eq_false, ite_false]
    by_cases hne : (@Finset.filter B (fun b => dmEvenRProp (restrictRight (I.levelGraph mode ℓ)
        (reqB mode ℓ)) b) d2 (reqB mode ℓ)).Nonempty
    · simp only [hne, ite_true]
    · simp only [hne, ite_false]
      by_cases hsat : HasSatLeft (I.levelGraph mode ℓ) (I.reqA mode ℓ) <;>
        simp only [hsat, ite_true, ite_false]
  · simp only [hok, not_false_eq_true, ite_true]

/-- Unfolding equation for `solverRun`. -/
theorem solverRun_eq_iterate [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (I : TwoSidedOneTieInstance A B) (mode : SolverMode A B) :
    I.solverRun mode =
      (I.solverStep mode)^[2 * Fintype.card B + 1] (.running fun _ => ⟨0, by omega⟩) := by rfl

end TwoSidedOneTieInstance

end Papers.arxiv_2510_25209
