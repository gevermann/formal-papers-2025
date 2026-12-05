module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. I. Farrán, J. C. Rosales, R.
   Tapia-Ramos, A. Vigneron-Tenorio, "On some affine semigroups characterized by a finite-state
   automata", arXiv:2510.13612 (v1), https://arxiv.org/abs/2510.13612. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13612.Cone53Steps
public import Papers.arxiv_2510_13612.FrobeniusTree

import Mathlib.Tactic.FinCases

/-!
# Worked Example 12 (Genus Tree) and Joint 2D Non-Vacuity

This module formalizes Example 12 (`\label{example:treeGenus}`, `Csemig_and_automata_arXiv.tex`
lines 475–504 and Figure 3 `\label{fig:treeGenus}`) of J. I. Farrán, J. C. Rosales, R.
Tapia-Ramos, and A. Vigneron-Tenorio, *On some affine semigroups characterized by a finite-state
automata* (`arXiv:2510.13612v1`), together with a joint non-vacuity theorem verifying simultaneous
satisfiability of all standing hypotheses on `exCone53`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13612.ex12PPairs`, `Papers.arxiv_2510_13612.ex12P`,
  `Papers.arxiv_2510_13612.ex12P_props`: $P = \{(1, 4), (3, 1)\}$ for Examples 12 and 15.
- `Papers.arxiv_2510_13612.ex12Level1Gaps`, `Papers.arxiv_2510_13612.ex12Level2Gaps`,
  `Papers.arxiv_2510_13612.ex12Fig3Level3Gaps`, `Papers.arxiv_2510_13612.ex12Level3Gaps`:
  exact gap lists at genera 1, 2, and 3.
- `Papers.arxiv_2510_13612.ex12_level1_eq`, `Papers.arxiv_2510_13612.ex12_level2_eq`,
  `Papers.arxiv_2510_13612.ex12_level3_eq`, `Papers.arxiv_2510_13612.ex12_fig3_and_counts`,
  `Papers.arxiv_2510_13612.ex12_omitted_31_branch`: exact classification of all 3 genus-1,
  9 genus-2, and 25 genus-3 $P$-semigroups of Example 12 (the 16 leaves of Figure 3 together with
  the 9 leaves under `(3, 1)` dropped by literal Algorithm 1).
- `Papers.arxiv_2510_13612.joint_hypotheses_nonvacuous_2d`: simultaneous satisfiability of all
  standing assumptions across Sections 1–5 on `exCone53`.

## Source correspondence

- Section 3, Example 12 (`\label{example:treeGenus}`, lines 475–504, Figure 3
  `\label{fig:treeGenus}`): `ex12P`, `ex12_level1_eq`, `ex12_level2_eq`, `ex12_level3_eq`,
  `ex12_fig3_and_counts`.

## Formalization Notes

- Example 12, Figure 3 (`\label{fig:treeGenus}`, lines 484–495): omits the genus-1 node `(3, 1)`
  and its 3 genus-2 / 9 genus-3 descendants due to the missing `\ {0}` in line 461 of Algorithm 1
  (`genusChildFilter` vs `literalAlg1Filter`). `ex12_level1_eq`, `ex12_level2_eq`,
  `ex12_level3_eq`, and `ex12_omitted_31_branch` witness all 3 + 9 + 25 semigroups under the
  repaired algorithm.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped MonomialOrder

section Example12GenusTree

/-- The set $P = \{(1, 4), (3, 1)\}$ of Examples 12 and 15 (`Csemig_and_automata_arXiv.tex`,
lines 476 and 572). -/
@[expose] def ex12PPairs : List (ℕ × ℕ) := [(1, 4), (3, 1)]

/-- Set form of `ex12PPairs`. -/
def ex12P : Set (Fin 2 →₀ ℕ) :=
  {v | (v 0, v 1) ∈ ex12PPairs}

lemma ex12P_def : ex12P = {v | (v 0, v 1) ∈ ex12PPairs} := by rfl

/-- Standing hypotheses for `ex12P` on `exCone53`: finite, nonempty, `0 ∉ ex12P`, and
`ex12P ∩ exCone53 ≠ ∅`. -/
theorem ex12P_props :
    ex12P.Finite ∧ ex12P.Nonempty ∧ (0 : Fin 2 →₀ ℕ) ∉ ex12P ∧
      (ex12P ∩ (exCone53 : Set (Fin 2 →₀ ℕ))).Nonempty := by
  have hfin : ex12P.Finite := by
    refine (Set.finite_range fun p : ex12PPairs.toFinset ↦ vec2 p.1.1 p.1.2).subset ?_
    intro x hx
    exact ⟨⟨(x 0, x 1), List.mem_toFinset.mpr hx⟩, (vec2_eta x).symm⟩
  refine ⟨hfin, ⟨vec2 1 4, by simp [ex12P, ex12PPairs]⟩, fun h0 ↦ ?_,
    ⟨vec2 3 1, by simp [ex12P, ex12PPairs], mem_exCone53_iff.mpr (by simp)⟩⟩
  simp only [ex12P, Set.mem_ofPred_eq, Finsupp.coe_zero, Pi.zero_apply] at h0
  revert h0; decide

/-- The 3 genus-1 gap lists of Example 12 (including `[(3, 1)]` dropped by literal Algorithm 1).
-/
@[expose] def ex12Level1Gaps : List (List (ℕ × ℕ)) :=
  [[(3, 1)], [(4, 1)], [(5, 1)]]

/-- The 9 genus-2 gap lists of Example 12 (6 in Figure 3 plus 3 under `(3, 1)`). -/
@[expose] def ex12Level2Gaps : List (List (ℕ × ℕ)) :=
  [[(4, 1), (3, 1)], [(5, 1), (3, 1)], [(6, 2), (3, 1)],
   [(5, 1), (4, 1)], [(7, 2), (4, 1)], [(9, 2), (4, 1)],
   [(9, 2), (5, 1)], [(10, 2), (5, 1)], [(15, 3), (5, 1)]]

/-- The 16 genus-3 gap lists explicitly shown in Figure 3. -/
@[expose] def ex12Fig3Level3Gaps : List (List (ℕ × ℕ)) :=
  [[(5, 1), (4, 1), (7, 2)], [(5, 1), (4, 1), (8, 2)], [(5, 1), (4, 1), (9, 2)],
   [(5, 1), (4, 1), (10, 2)], [(5, 1), (4, 1), (14, 3)], [(5, 1), (4, 1), (15, 3)],
   [(7, 2), (4, 1), (9, 2)], [(7, 2), (4, 1), (10, 3)], [(9, 2), (4, 1), (14, 3)],
   [(9, 2), (5, 1), (10, 2)], [(9, 2), (5, 1), (15, 3)],
   [(10, 2), (5, 1), (14, 3)], [(10, 2), (5, 1), (15, 3)], [(10, 2), (5, 1), (20, 4)],
   [(10, 2), (5, 1), (25, 5)], [(15, 3), (5, 1), (25, 5)]]

/-- All 25 genus-3 gap lists of Example 12 (the 16 leaves of Figure 3 plus the 9 omitted leaves
under `(3, 1)`). -/
@[expose] def ex12Level3Gaps : List (List (ℕ × ℕ)) :=
  [[(5, 1), (4, 1), (3, 1)], [(6, 2), (4, 1), (3, 1)],
   [(7, 2), (4, 1), (3, 1)], [(9, 2), (4, 1), (3, 1)],
   [(6, 2), (5, 1), (3, 1)], [(9, 2), (5, 1), (3, 1)],
   [(10, 2), (5, 1), (3, 1)], [(15, 3), (5, 1), (3, 1)],
   [(9, 3), (6, 2), (3, 1)],
   [(7, 2), (5, 1), (4, 1)], [(8, 2), (5, 1), (4, 1)],
   [(9, 2), (5, 1), (4, 1)], [(10, 2), (5, 1), (4, 1)],
   [(14, 3), (5, 1), (4, 1)], [(15, 3), (5, 1), (4, 1)],
   [(9, 2), (7, 2), (4, 1)], [(10, 3), (7, 2), (4, 1)],
   [(14, 3), (9, 2), (4, 1)],
   [(10, 2), (9, 2), (5, 1)], [(15, 3), (9, 2), (5, 1)],
   [(14, 3), (10, 2), (5, 1)], [(15, 3), (10, 2), (5, 1)],
   [(20, 4), (10, 2), (5, 1)], [(25, 5), (10, 2), (5, 1)],
   [(25, 5), (15, 3), (5, 1)]]

/-- Exact genus-1 node set of Example 12 computed by `computePSemigroupsByGenus` (3 semigroups). -/
theorem ex12_level1_eq :
    computePSemigroupsByGenus exCone53 ex12P MonomialOrder.degLex 1 =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ gs ∈ ex12Level1Gaps, ∃ hok : isEx53ValidGaps gs = true, S = ex53OfGaps gs hok} := by
  have hnil : isEx53ValidGaps [] = true := by decide
  have hch : ex53ChildPairs ex12PPairs [] = [(3, 1), (4, 1), (5, 1)] := by decide
  have h0 : ({exCone53} : Set (AddSubmonoid (Fin 2 →₀ ℕ))) = {ex53OfGaps [] hnil} := by
    have heq : ex53OfGaps [] hnil = exCone53 := by
      apply SetLike.coe_injective; ext v; simp
    rw [heq]
  rw [computePSemigroupsByGenus_succ, computePSemigroupsByGenus_zero, h0, ex12P_def,
    genusStep_singleton_ex53OfGaps ex12PPairs hnil (fun _ h ↦ by simp at h)
      (.inl fun _ h ↦ by simp at h), hch]
  ext S
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, ex12Level1Gaps]
  constructor
  · rintro ⟨a, (rfl | rfl | rfl), hok, rfl⟩ <;> exact ⟨_, by simp, hok, rfl⟩
  · rintro ⟨gs, (rfl | rfl | rfl), hok, rfl⟩ <;> exact ⟨_, by simp, hok, rfl⟩

/-- Exact genus-2 node set of Example 12 computed by `computePSemigroupsByGenus` (9 semigroups). -/
theorem ex12_level2_eq :
    computePSemigroupsByGenus exCone53 ex12P MonomialOrder.degLex 2 =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ gs ∈ ex12Level2Gaps, ∃ hok : isEx53ValidGaps gs = true, S = ex53OfGaps gs hok} := by
  have hok1 : ∀ gs ∈ ex12Level1Gaps, isEx53ValidGaps gs = true := by
    intro gs hgs
    have hAll : ex12Level1Gaps.all isEx53ValidGaps = true := by decide
    exact List.all_eq_true.mp hAll gs hgs
  have h3_1 : ∀ gs ∈ ex12Level1Gaps, ∀ p ∈ gs, p.2 ≤ 3 := by
    intro gs hgs p hp
    have hAll : ex12Level1Gaps.all (fun g ↦ g.all fun q ↦ decide (q.2 ≤ 3)) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hAll gs hgs) p hp)
  have hsp_1 : ∀ gs ∈ ex12Level1Gaps, (∀ p ∈ gs, p.2 ≠ 3) ∨ (∀ p ∈ gs, p.2 ≠ 2) := fun _ _ ↦ by
    left
    have hAll : ex12Level1Gaps.all (fun g ↦ g.all fun q ↦ decide (q.2 ≠ 3)) = true := by decide
    intro p hp
    exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hAll _ ‹_›) p hp)
  have hflat : ex12Level1Gaps.flatMap (fun g ↦ (ex53ChildPairs ex12PPairs g).map fun a ↦ a :: g) =
      ex12Level2Gaps := by
    decide
  rw [computePSemigroupsByGenus_succ, ex12_level1_eq, ex12P_def,
    genusStep_iUnion_ex53 ex12PPairs ex12Level1Gaps hok1 h3_1 hsp_1, hflat]

/-- Exact genus-3 node set of Example 12 computed by `computePSemigroupsByGenus` (25 semigroups).
-/
theorem ex12_level3_eq :
    computePSemigroupsByGenus exCone53 ex12P MonomialOrder.degLex 3 =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ gs ∈ ex12Level3Gaps, ∃ hok : isEx53ValidGaps gs = true, S = ex53OfGaps gs hok} := by
  have hok2 : ∀ gs ∈ ex12Level2Gaps, isEx53ValidGaps gs = true := by
    intro gs hgs
    have hAll : ex12Level2Gaps.all isEx53ValidGaps = true := by decide
    exact List.all_eq_true.mp hAll gs hgs
  have h3_2 : ∀ gs ∈ ex12Level2Gaps, ∀ p ∈ gs, p.2 ≤ 3 := by
    intro gs hgs p hp
    have hAll : ex12Level2Gaps.all (fun g ↦ g.all fun q ↦ decide (q.2 ≤ 3)) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hAll gs hgs) p hp)
  have hsp_2 : ∀ gs ∈ ex12Level2Gaps, (∀ p ∈ gs, p.2 ≠ 3) ∨ (∀ p ∈ gs, p.2 ≠ 2) := by
    intro gs hgs
    have hAll : ex12Level2Gaps.all (fun g ↦
        g.all (fun q ↦ decide (q.2 ≠ 3)) || g.all (fun q ↦ decide (q.2 ≠ 2))) = true := by
      decide
    have hrow := List.all_eq_true.mp hAll gs hgs
    simp only [Bool.or_eq_true] at hrow
    rcases hrow with hno3 | hno2
    · left; intro p hp; exact decide_eq_true_eq.mp (List.all_eq_true.mp hno3 p hp)
    · right; intro p hp; exact decide_eq_true_eq.mp (List.all_eq_true.mp hno2 p hp)
  have hflat : ex12Level2Gaps.flatMap (fun g ↦ (ex53ChildPairs ex12PPairs g).map fun a ↦ a :: g) =
      ex12Level3Gaps := by
    decide
  rw [computePSemigroupsByGenus_succ, ex12_level2_eq, ex12P_def,
    genusStep_iUnion_ex53 ex12PPairs ex12Level2Gaps hok2 h3_2 hsp_2, hflat]

/-- **Example 12** (`\label{example:treeGenus}`, lines 475–504, Figure 3 `\label{fig:treeGenus}`):
exact node counts `(3, 9, 25)` at genera `1, 2, 3`, and explicit membership of all 16 leaves of
Figure 3 in `computePSemigroupsByGenus exCone53 ex12P MonomialOrder.degLex 3`. -/
theorem ex12_fig3_and_counts :
    ex12Level1Gaps.length = 3 ∧ ex12Level2Gaps.length = 9 ∧ ex12Level3Gaps.length = 25 ∧
      (∀ gs ∈ ex12Fig3Level3Gaps,
        ∃ hok : isEx53ValidGaps gs = true,
          ex53OfGaps gs hok ∈ computePSemigroupsByGenus exCone53 ex12P MonomialOrder.degLex 3) := by
  refine ⟨by decide, by decide, by decide, fun gs hgs ↦ ?_⟩
  have hok_fig : isEx53ValidGaps gs = true := by
    have hAll : ex12Fig3Level3Gaps.all isEx53ValidGaps = true := by decide
    exact List.all_eq_true.mp hAll gs hgs
  have hex : ∃ gs' ∈ ex12Level3Gaps,
      gs'.all (fun p ↦ gs.contains p) && gs.all (fun p ↦ gs'.contains p) = true := by
    have hAll : ex12Fig3Level3Gaps.all (fun f ↦
        ex12Level3Gaps.any fun g ↦
          g.all (fun p ↦ f.contains p) && f.all (fun p ↦ g.contains p)) = true := by
      decide
    simpa [List.any_eq_true] using List.all_eq_true.mp hAll gs hgs
  obtain ⟨gs', hgs', hsame⟩ := hex
  have hok' : isEx53ValidGaps gs' = true := by
    have hAll : ex12Level3Gaps.all isEx53ValidGaps = true := by decide
    exact List.all_eq_true.mp hAll gs' hgs'
  refine ⟨hok_fig, ?_⟩
  rw [ex12_level3_eq]
  refine ⟨gs', hgs', hok', ?_⟩
  apply SetLike.coe_injective
  ext v
  simp only [SetLike.mem_coe, mem_ex53OfGaps_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hsame
  exact and_congr_right fun _ ↦ not_congr
    ⟨fun h ↦ hsame.2 (v 0, v 1) h, fun h ↦ hsame.1 (v 0, v 1) h⟩

/-- **Example 12 erratum link** (`Csemig_and_automata_arXiv.tex`, lines 461 and 484–495):
$\mathcal{C} \setminus \{(3, 1)\}$ belongs to `computePSemigroupsByGenus ... 1` (and accounts for
3 genus-2 and 9 genus-3 descendants omitted from Figure 3), yet `literalAlg1Filter` rejects
$(3, 1)$. -/
theorem ex12_omitted_31_branch :
    ∃ hok : isEx53ValidGaps [(3, 1)] = true,
      ex53OfGaps [(3, 1)] hok ∈ computePSemigroupsByGenus exCone53 ex12P MonomialOrder.degLex 1 ∧
      genusChildFilter ex12P exCone53 (vec2 3 1) ∧
      ¬ literalAlg1Filter ex12P exCone53 (vec2 3 1) := by
  have hok : isEx53ValidGaps [(3, 1)] = true := by decide
  refine ⟨hok, ?_, ?_, ?_⟩
  · rw [ex12_level1_eq]
    exact ⟨[(3, 1)], List.mem_cons_self, hok, rfl⟩
  · rw [genusChildFilter_iff]
    rintro ⟨p, hp, t, _, ht0, htp, _⟩
    have hp1 := DFunLike.congr_fun htp 1
    simp only [Finsupp.coe_add, Pi.add_apply, vec2_one] at hp1
    have hp_mem : (p 0, p 1) ∈ ex12PPairs := hp
    simp only [ex12PPairs, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
    rcases hp_mem with hp14 | hp31
    · have hp1' : p 1 = 4 := congrArg Prod.snd hp14
      omega
    · have hp0' : p 0 = 3 := congrArg Prod.fst hp31
      have hp1' : p 1 = 1 := congrArg Prod.snd hp31
      have hp0_add := DFunLike.congr_fun htp 0
      simp only [Finsupp.coe_add, Pi.add_apply, vec2_zero] at hp0_add
      exact ht0 (by rw [vec2_eta t, show t 0 = 0 by omega, show t 1 = 0 by omega]; simp)
  · rw [literalAlg1Filter_iff, not_not]
    refine ⟨vec2 3 1, by simp [ex12P, ex12PPairs], 0, zero_mem exCone53, zero_add _,
      fun p' hp' hne hp'C ↦ ?_⟩
    have hp_mem : (p' 0, p' 1) ∈ ex12PPairs := hp'
    simp only [ex12PPairs, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
    rcases hp_mem with hp14 | hp31
    · have h0_p' : p' 0 = 1 := congrArg Prod.fst hp14
      have h1_p' : p' 1 = 4 := congrArg Prod.snd hp14
      have hc := mem_exCone53_iff.mp (zero_add p' ▸ hp'C)
      omega
    · apply hne
      have hp0' : p' 0 = 3 := congrArg Prod.fst hp31
      have hp1' : p' 1 = 1 := congrArg Prod.snd hp31
      rw [vec2_eta p', hp0', hp1']

end Example12GenusTree

section JointNonVacuity

/-- **Joint non-vacuity across Sections 1–5**: all standing assumptions of the paper are
simultaneously inhabited on `exCone53`, `P = {(3, 1)}`, a genuine non-ordinary 2D
$P$-semigroup `S = ex53OfGaps [(5, 1), (3, 1)]`, Frobenius element `(5, 1)`, and multiplicity
`(4, 1)`. -/
theorem joint_hypotheses_nonvacuous_2d :
    let hok : isEx53ValidGaps [(5, 1), (3, 1)] = true := by decide
    let P : Set (Fin 2 →₀ ℕ) := {vec2 3 1}
    let S := ex53OfGaps [(5, 1), (3, 1)] hok
    let f := vec2 5 1
    let m := vec2 4 1
    HasFullDimCone exCone53 ∧ exCone53.FG ∧
      HasFiniteInitialSegments exCone53 MonomialOrder.degLex ∧
      P.Finite ∧ P.Nonempty ∧ (0 : Fin 2 →₀ ℕ) ∉ P ∧
      (P ∩ (exCone53 : Set (Fin 2 →₀ ℕ))).Nonempty ∧
      P ⊆ (exCone53 : Set (Fin 2 →₀ ℕ)) ∧ Disjoint P ((S : Set (Fin 2 →₀ ℕ)) \ {0}) ∧
      IsCPSemigroup exCone53 P S ∧ S ≠ exCone53 ∧
      S ≠ ordinarySemigroup exCone53 MonomialOrder.degLex f ∧
      f ∈ exCone53 ∧ f ≠ 0 ∧ m ∈ exCone53 ∧ m ≠ 0 ∧
      IsCPSemigroupWithFrobenius exCone53 P MonomialOrder.degLex f S ∧
      IsCPSemigroupWithMultiplicity exCone53 P MonomialOrder.degLex m S := by
  intro hok P S f m
  have hCS : IsCSemigroup exCone53 S := isCSemigroup_ex53OfGaps hok
  have hCP : IsCPSemigroup exCone53 P S := by
    rw [isCPSemigroup_iff]
    refine ⟨hCS, fun s hs hs0 ↦ ⟨vec2 3 1, rfl, ?_⟩⟩
    obtain ⟨hsC, _⟩ := (mem_ex53OfGaps_iff).mp hs
    refine (mem_ex53OfGaps_iff).mpr ⟨add_mem hsC (mem_exCone53_iff.mpr (by simp)), ?_⟩
    have hs_b := mem_exCone53_iff.mp hsC
    have hs1 : 1 ≤ s 1 := by
      by_contra hlt; apply hs0; rw [vec2_eta s]
      have : s 1 = 0 := by omega
      simp [this, show s 0 = 0 by omega]
    simp only [Finsupp.coe_add, Pi.add_apply, vec2_zero, vec2_one, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro (h | h) <;> have h1 := congrArg Prod.snd h <;> simp at h1 <;> omega
  have hfb : frobeniusElem exCone53 MonomialOrder.degLex S = f := by
    have hmax : ex53DegLexMax [(5, 1), (3, 1)] = (5, 1) := by decide
    rw [frobeniusElem_ex53OfGaps hok (by simp), hmax]
  have hm_eq : multiplicity MonomialOrder.degLex S = m := by
    have hm_in : m ∈ S := (mem_ex53OfGaps_iff).mpr
      ⟨mem_exCone53_iff.mpr (by simp [m]), by simp [m]⟩
    have hm0 : m ≠ 0 := by simp [m, vec2_eq_zero_iff]
    have hne_bot : S ≠ ⊥ := fun hbot ↦ by
      rw [hbot, AddSubmonoid.mem_bot] at hm_in
      exact hm0 hm_in
    have hle1 := multiplicity_le_of_mem MonomialOrder.degLex hm_in hm0
    have hle2 : m ≼[MonomialOrder.degLex] multiplicity MonomialOrder.degLex S := by
      have hmS := (mem_ex53OfGaps_iff).mp (multiplicity_mem MonomialOrder.degLex hne_bot)
      change multiplicity MonomialOrder.degLex S ∈ exCone53 ∧
        (multiplicity MonomialOrder.degLex S 0, multiplicity MonomialOrder.degLex S 1) ∉
          [(5, 1), (3, 1)] at hmS
      have hm0' := multiplicity_ne_zero MonomialOrder.degLex hne_bot
      have hm_b := mem_exCone53_iff.mp hmS.1
      have hm1 : 1 ≤ multiplicity MonomialOrder.degLex S 1 := by
        by_contra hlt; apply hm0'; rw [vec2_eta (multiplicity MonomialOrder.degLex S)]
        have h1z : multiplicity MonomialOrder.degLex S 1 = 0 := by omega
        simp [h1z, show multiplicity MonomialOrder.degLex S 0 = 0 by omega]
      by_contra hlt
      have hlt' := degLex_lt_iff_fin2.mp (not_le.mp hlt)
      simp only [m, vec2_zero, vec2_one] at hlt'
      have h31 : (multiplicity MonomialOrder.degLex S 0,
          multiplicity MonomialOrder.degLex S 1) = (3, 1) := Prod.ext (by omega) (by omega)
      exact hmS.2 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr h31)))
    exact MonomialOrder.degLex.toSyn.injective (le_antisymm hle1 hle2)
  refine ⟨exCone53_hasFullDimCone, exCone53_fg, hasFiniteInitialSegments_degLex exCone53,
    Set.finite_singleton _, Set.singleton_nonempty _, fun h ↦ by
      have h' : (0 : Fin 2 →₀ ℕ) = vec2 3 1 := h
      have h1 := DFunLike.congr_fun h' 1
      simp at h1,
    ⟨vec2 3 1, rfl, mem_exCone53_iff.mpr (by simp)⟩,
    Set.singleton_subset_iff.mpr (mem_exCone53_iff.mpr (by simp)), ?_,
    hCP, fun hEq ↦ ?_, fun hEq ↦ ?_,
    mem_exCone53_iff.mpr (by simp [f]), by simp [f, vec2_eq_zero_iff],
    mem_exCone53_iff.mpr (by simp [m]), by simp [m, vec2_eq_zero_iff],
    isCPSemigroupWithFrobenius_iff.mpr ⟨hCP, hfb⟩,
    isCPSemigroupWithMultiplicity_iff.mpr ⟨hCP, hm_eq⟩⟩
  · rw [Set.disjoint_singleton_left]
    rintro ⟨hS, _⟩
    exact ((mem_ex53OfGaps_iff).mp hS).2 (by simp)
  · have h31 : vec2 3 1 ∈ S := hEq.symm ▸ mem_exCone53_iff.mpr (by simp)
    exact ((mem_ex53OfGaps_iff).mp h31).2 (by simp)
  · have hm_in : m ∈ ordinarySemigroup exCone53 MonomialOrder.degLex f := by
      rw [← hEq]
      exact (mem_ex53OfGaps_iff).mpr ⟨mem_exCone53_iff.mpr (by simp [m]), by simp [m]⟩
    rcases (mem_ordinarySemigroup_iff (m := MonomialOrder.degLex)).mp hm_in with hm0 | ⟨_, hlt⟩
    · simp [m, vec2_eq_zero_iff] at hm0
    · rw [degLex_lt_iff_fin2] at hlt
      simp [f, m] at hlt

end JointNonVacuity

end Papers.arxiv_2510_13612
