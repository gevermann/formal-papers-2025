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

public import Papers.arxiv_2510_13612.Examples
public import Papers.arxiv_2510_13612.TreeExamples

/-!
# Worked Examples 18 (Figure 5) and 19 (2D Multiplicity Tree, Figure 6)

This module formalizes the Figure 5 invariants for Example 18 (`Csemig_and_automata_arXiv.tex`,
lines 668–686) and the complete 2D multiplicity tree up to genus `3` in Example 19
(`Csemig_and_automata_arXiv.tex`, lines 696–735, Figure 6 `\label{fig:treeMultiplicity}`) of J. I.
Farrán, J. C. Rosales, R. Tapia-Ramos, and A. Vigneron-Tenorio, *On some affine semigroups
characterized by a finite-state automata* (`arXiv:2510.13612v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13612.ex18_fig5_frob_and_tree`: Frobenius elements
  (`Fb(R) = 4`, `Fb(R') = 7`, `Fb(W) = 5`) and directed edges of the 1D multiplicity tree in
  Figure 5.
- `Papers.arxiv_2510_13612.ex19P`, `Papers.arxiv_2510_13612.ex19Mult`,
  `Papers.arxiv_2510_13612.ex19Root_eq`, `Papers.arxiv_2510_13612.ex19_step1_eq`,
  `Papers.arxiv_2510_13612.ex19_step2_eq`,
  `Papers.arxiv_2510_13612.ex19_upToGenus3_eq`: exact 2D multiplicity tree up to genus `3`
  (`1 + 4 + 13 = 18` semigroups across steps 0, 1, 2).
- `Papers.arxiv_2510_13612.ex19_fig6_errata`: exact witnesses for the two Figure 6 errata
  (line 708 `(6, 1) ∉ C_{5,3}` vs `(6, 2)`, and omitted `(7, 2)` under `(6, 2)` rejected by
  `literalAlg1Filter`).

## Source correspondence

- Section 5, Example 18 (lines 668–686, Figure 5 `\label{fig:finito}`):
  `ex18_fig5_frob_and_tree`.
- Section 5, Example 19 (lines 696–735, Figure 6 `\label{fig:treeMultiplicity}`): `ex19P`,
  `ex19Root_eq`, `ex19_step1_eq`, `ex19_step2_eq`, `ex19_upToGenus3_eq`, `ex19_fig6_errata`.

## Formalization Notes

- Example 19, Figure 6 (`\label{fig:treeMultiplicity}`, lines 708 and 715–720):
  1. Line 708 labels a child of `(5, 1)` as `(6, 1)`, which lies outside $\mathcal{C}_{5,3}$;
     the true child is `(6, 2)`.
  2. Lines 715–720 omit the child `(7, 2)` under `(6, 2)` because literal Algorithm 1
     (`literalAlg1Filter`) rejects `a = (7, 2)` via `p = (7, 2)` with `a - p = (0, 0) ∈ S`
     (`ex19_fig6_errata`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped MonomialOrder

section Example18Figure5

private lemma frobeniusElem_top_finOne_eq {S : AddSubmonoid (Fin 1 →₀ ℕ)}
    {f : ℕ} (hgap : Finsupp.single (0 : Fin 1) f ∉ S)
    (hge : ∀ n : ℕ, f < n → Finsupp.single (0 : Fin 1) n ∈ S) :
    frobeniusElem ⊤ MonomialOrder.degLex S = Finsupp.single 0 f := by
  have hcs : IsCSemigroup ⊤ S := by
    rw [isCSemigroup_iff]
    refine ⟨le_top, (hasFiniteInitialSegments_iff.mp
      (hasFiniteInitialSegments_top_fin_one MonomialOrder.degLex)
      (Finsupp.single 0 (f + 1))).subset fun x ⟨_, hxS⟩ ↦ ⟨trivial, ?_⟩⟩
    rw [monomialOrder_fin_one_lt_iff]
    simp only [Finsupp.single_eq_same]
    by_contra hnot
    push Not at hnot
    have hxf : f < x 0 := by omega
    have hxeq : x = Finsupp.single (0 : Fin 1) (x 0) :=
      Finsupp.ext fun i ↦ by simp [Fin.eq_zero i]
    exact hxS (hxeq ▸ hge (x 0) hxf)
  have hne : S ≠ ⊤ := fun htop ↦ hgap (htop ▸ trivial)
  have hgap' : Finsupp.single 0 f ∈ gaps ⊤ S := mem_gaps_iff.mpr ⟨trivial, hgap⟩
  have hmax : ∀ g ∈ gaps ⊤ S, g ≼[MonomialOrder.degLex] Finsupp.single 0 f := by
    intro g hg
    by_cases heq : g = Finsupp.single 0 f
    · rw [heq]
    · refine le_of_lt ((monomialOrder_fin_one_lt_iff _ _ _).mpr ?_)
      simp only [Finsupp.single_eq_same]
      have hgnot : g ∉ S := (mem_gaps_iff.mp hg).2
      by_contra hnot
      push Not at hnot
      rcases lt_or_eq_of_le hnot with hlt | heq0
      · have hgeq : g = Finsupp.single (0 : Fin 1) (g 0) :=
          Finsupp.ext fun i ↦ by simp [Fin.eq_zero i]
        exact hgnot (hgeq ▸ hge (g 0) hlt)
      · exact heq (Finsupp.ext fun i ↦ by simp [Fin.eq_zero i, heq0])
  exact MonomialOrder.degLex.toSyn.injective
    (le_antisymm (hmax _ (frobeniusElem_mem_gaps hcs hne)) (le_frobeniusElem_of_mem_gaps hcs hgap'))

/-- **Example 18 (Figure 5 labels and tree edges)** (`Csemig_and_automata_arXiv.tex`, lines
668–686, Figure 5 `\label{fig:finito}`): exact Frobenius elements `Fb(R) = 4`, `Fb(R') = 7`,
`Fb(W) = 5` and directed edges `R' → R → S₃` and `W → S₃` in `multiplicityTreeDigraph`. -/
theorem ex18_fig5_frob_and_tree :
    frobeniusElem ⊤ MonomialOrder.degLex ex18R = Finsupp.single 0 4 ∧
      frobeniusElem ⊤ MonomialOrder.degLex ex18R' = Finsupp.single 0 7 ∧
      frobeniusElem ⊤ MonomialOrder.degLex ex18W = Finsupp.single 0 5 ∧
      (ex18R : Set (Fin 1 →₀ ℕ)) ∪ {Finsupp.single 0 4} = (ex18S3 : Set (Fin 1 →₀ ℕ)) ∧
      (ex18R' : Set (Fin 1 →₀ ℕ)) ∪ {Finsupp.single 0 7} = (ex18R : Set (Fin 1 →₀ ℕ)) ∧
      (ex18W : Set (Fin 1 →₀ ℕ)) ∪ {Finsupp.single 0 5} = (ex18S3 : Set (Fin 1 →₀ ℕ)) := by
  have hR_fb : frobeniusElem ⊤ MonomialOrder.degLex ex18R = Finsupp.single 0 4 := by
    refine frobeniusElem_top_finOne_eq (f := 4) ?_ fun n hn ↦ ?_
    · rw [mem_ex18R_iff]; simp
    · rw [mem_ex18R_iff]; simp only [Finsupp.single_eq_same]; omega
  have hR'_fb : frobeniusElem ⊤ MonomialOrder.degLex ex18R' = Finsupp.single 0 7 := by
    refine frobeniusElem_top_finOne_eq (f := 7) ?_ fun n hn ↦ ?_
    · rw [mem_ex18R'_iff]; simp
    · rw [mem_ex18R'_iff]; simp only [Finsupp.single_eq_same]; omega
  have hW_fb : frobeniusElem ⊤ MonomialOrder.degLex ex18W = Finsupp.single 0 5 := by
    refine frobeniusElem_top_finOne_eq (f := 5) ?_ fun n hn ↦ ?_
    · rw [mem_ex18W_iff]; simp
    · rw [mem_ex18W_iff]; simp only [Finsupp.single_eq_same]; omega
  refine ⟨hR_fb, hR'_fb, hW_fb, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.union_singleton, Set.mem_insert_iff, SetLike.mem_coe,
      mem_ex18R_iff, mem_ex18S3_iff]
    constructor
    · rintro (rfl | h)
      · simp
      · omega
    · rintro (h0 | h3)
      · right; exact .inl h0
      · by_cases h4 : x 0 = 4
        · left; exact Finsupp.ext fun i ↦ by simp [Fin.eq_zero i, h4]
        · right; right; omega
  · ext x
    simp only [Set.union_singleton, Set.mem_insert_iff, SetLike.mem_coe,
      mem_ex18R'_iff, mem_ex18R_iff]
    constructor
    · rintro (rfl | h)
      · simp
      · omega
    · rintro (h0 | h3 | h5)
      · right; exact .inl h0
      · right; exact .inr (.inl h3)
      · by_cases h7 : x 0 = 7
        · left; exact Finsupp.ext fun i ↦ by simp [Fin.eq_zero i, h7]
        · right; right; right; omega
  · ext x
    simp only [Set.union_singleton, Set.mem_insert_iff, SetLike.mem_coe,
      mem_ex18W_iff, mem_ex18S3_iff]
    constructor
    · rintro (rfl | h)
      · simp
      · omega
    · rintro (h0 | h3)
      · right; exact .inl h0
      · by_cases h5 : x 0 = 5
        · left; exact Finsupp.ext fun i ↦ by simp [Fin.eq_zero i, h5]
        · right; right; omega

end Example18Figure5

section Example19MultiplicityTree

/-- The set $P = \{(1, 4), (6, 2), (7, 2)\}$ of Example 19 (`Csemig_and_automata_arXiv.tex`,
line 697). -/
@[expose] def ex19PPairs : List (ℕ × ℕ) := [(1, 4), (6, 2), (7, 2)]

/-- Set form of `ex19PPairs`. -/
def ex19P : Set (Fin 2 →₀ ℕ) :=
  {v | (v 0, v 1) ∈ ex19PPairs}

lemma ex19P_def : ex19P = {v | (v 0, v 1) ∈ ex19PPairs} := by rfl

/-- The multiplicity $m = (4, 1)$ of Example 19 (`Csemig_and_automata_arXiv.tex`, line 697). -/
def ex19Mult : Fin 2 →₀ ℕ := vec2 4 1

/-- Standing assumptions for Example 19 on `exCone53`: `ex19P` is finite, nonempty, excludes
`0`, meets `exCone53`, and `ex19Mult ∈ exCone53 \ {0}`. -/
theorem ex19P_props :
    ex19P.Finite ∧ ex19P.Nonempty ∧ (0 : Fin 2 →₀ ℕ) ∉ ex19P ∧
      (ex19P ∩ (exCone53 : Set (Fin 2 →₀ ℕ))).Nonempty ∧ ex19Mult ∈ exCone53 ∧ ex19Mult ≠ 0 := by
  have hfin : ex19P.Finite := by
    refine (Set.finite_range fun p : ex19PPairs.toFinset ↦ vec2 p.1.1 p.1.2).subset ?_
    intro x hx
    exact ⟨⟨(x 0, x 1), List.mem_toFinset.mpr hx⟩, (vec2_eta x).symm⟩
  refine ⟨hfin, ⟨vec2 1 4, by simp [ex19P, ex19PPairs]⟩, fun h0 ↦ ?_,
    ⟨vec2 6 2, by simp [ex19P, ex19PPairs], mem_exCone53_iff.mpr (by simp)⟩,
    mem_exCone53_iff.mpr (by simp [ex19Mult]), by simp [ex19Mult, vec2_eq_zero_iff]⟩
  simp only [ex19P, Set.mem_ofPred_eq, Finsupp.coe_zero, Pi.zero_apply] at h0
  revert h0; decide

/-- Exact characterization of the root $S_{(4, 1)} = \mathcal{C}_{5,3} \setminus \{(3, 1)\}$
of Example 19 (`genus = 1`). -/
theorem ex19Root_eq :
    multiplicityRoot exCone53 MonomialOrder.degLex ex19Mult =
      ex53OfGaps [(3, 1)] (by decide) := by
  apply SetLike.coe_injective
  ext v
  simp only [SetLike.mem_coe, mem_multiplicityRoot_iff, mem_ex53OfGaps_iff, List.mem_cons,
    List.not_mem_nil, or_false, mem_exCone53_iff]
  constructor
  · rintro (rfl | ⟨⟨h3, h5⟩, hle⟩)
    · exact ⟨⟨by simp, by simp⟩, by simp⟩
    · refine ⟨⟨h3, h5⟩, fun h31 ↦ ?_⟩
      have hlt : v ≺[MonomialOrder.degLex] ex19Mult := by
        rw [degLex_lt_iff_fin2]
        simp only [ex19Mult, vec2_zero, vec2_one]
        left
        have h0' := congrArg Prod.fst h31
        have h1' := congrArg Prod.snd h31
        omega
      exact not_lt_of_ge hle hlt
  · rintro ⟨⟨h3, h5⟩, hnot⟩
    by_cases hv0 : v = 0
    · exact .inl hv0
    · refine .inr ⟨⟨h3, h5⟩, ?_⟩
      by_contra hlt
      have hlt' := degLex_lt_iff_fin2.mp (not_le.mp hlt)
      simp only [ex19Mult, vec2_zero, vec2_one] at hlt'
      have hv1 : 1 ≤ v 1 := by
        by_contra h1
        exact hv0 (by rw [vec2_eta v, show v 1 = 0 by omega, show v 0 = 0 by omega]; simp)
      exact hnot (Prod.ext (by omega) (by omega))

/-- All 4 genus-2 gap lists at step 1 of Example 19 (Figure 6 `\label{fig:treeMultiplicity}`). -/
@[expose] def ex19Step1Gaps : List (List (ℕ × ℕ)) :=
  [[(5, 1), (3, 1)], [(6, 2), (3, 1)], [(7, 2), (3, 1)], [(9, 3), (3, 1)]]

/-- All 13 genus-3 gap lists of Example 19 (Figure 6's 12 valid semigroups after replacing
`(6, 1)` by `(6, 2)` under `(5, 1)`, together with `[(7, 2), (6, 2), (3, 1)]`). -/
@[expose] def ex19Step2Gaps : List (List (ℕ × ℕ)) :=
  [[(6, 2), (5, 1), (3, 1)], [(7, 2), (5, 1), (3, 1)], [(9, 2), (5, 1), (3, 1)],
   [(10, 2), (5, 1), (3, 1)], [(9, 3), (5, 1), (3, 1)], [(15, 3), (5, 1), (3, 1)],
   [(7, 2), (6, 2), (3, 1)], [(9, 3), (6, 2), (3, 1)], [(10, 3), (6, 2), (3, 1)],
   [(12, 4), (6, 2), (3, 1)], [(15, 5), (6, 2), (3, 1)],
   [(9, 3), (7, 2), (3, 1)], [(15, 5), (9, 3), (3, 1)]]

/-- Exact genus-2 node set at step 1 of Example 19 (4 semigroups). -/
theorem ex19_step1_eq :
    computePSemigroupsByMultiplicityStep exCone53 ex19P MonomialOrder.degLex ex19Mult 1 =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ gs ∈ ex19Step1Gaps, ∃ hok : isEx53ValidGaps gs = true, S = ex53OfGaps gs hok} := by
  have hok0 : isEx53ValidGaps [(3, 1)] = true := by decide
  have hch : ex53MultChildPairs ex19PPairs (4, 1) [(3, 1)] = [(5, 1), (6, 2), (7, 2), (9, 3)] := by
    decide
  rw [computePSemigroupsByMultiplicityStep_succ, computePSemigroupsByMultiplicityStep_zero,
    ex19Root_eq, ex19P_def, show ex19Mult = vec2 4 1 from rfl,
    multiplicityStep_singleton_ex53OfGaps ex19PPairs (4, 1) hok0
      (fun p hp ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; simp)
      (.inl fun p hp ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; simp), hch]
  ext S
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, ex19Step1Gaps]
  constructor
  · rintro ⟨a, (rfl | rfl | rfl | rfl), hok, rfl⟩ <;> exact ⟨_, by simp, hok, rfl⟩
  · rintro ⟨gs, (rfl | rfl | rfl | rfl), hok, rfl⟩ <;> exact ⟨_, by simp, hok, rfl⟩

/-- Exact genus-3 node set at step 2 of Example 19 (13 semigroups, including repaired `(6, 2)`
and omitted `(7, 2)` under `(6, 2)`). -/
theorem ex19_step2_eq :
    computePSemigroupsByMultiplicityStep exCone53 ex19P MonomialOrder.degLex ex19Mult 2 =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ gs ∈ ex19Step2Gaps, ∃ hok : isEx53ValidGaps gs = true, S = ex53OfGaps gs hok} := by
  have hok1 : ∀ gs ∈ ex19Step1Gaps, isEx53ValidGaps gs = true := by
    intro gs hgs
    exact List.all_eq_true.mp (by decide : ex19Step1Gaps.all isEx53ValidGaps = true) gs hgs
  have h3_1 : ∀ gs ∈ ex19Step1Gaps, ∀ p ∈ gs, p.2 ≤ 3 := by
    intro gs hgs p hp
    have hAll : ex19Step1Gaps.all (fun g ↦ g.all fun q ↦ decide (q.2 ≤ 3)) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hAll gs hgs) p hp)
  have hsp_1 : ∀ gs ∈ ex19Step1Gaps, (∀ p ∈ gs, p.2 ≠ 3) ∨ (∀ p ∈ gs, p.2 ≠ 2) := by
    intro gs hgs
    have hAll : ex19Step1Gaps.all (fun g ↦
        g.all (fun q ↦ decide (q.2 ≠ 3)) || g.all (fun q ↦ decide (q.2 ≠ 2))) = true := by
      decide
    have hrow := List.all_eq_true.mp hAll gs hgs
    simp only [Bool.or_eq_true] at hrow
    rcases hrow with hno3 | hno2
    · left; intro p hp; exact decide_eq_true_eq.mp (List.all_eq_true.mp hno3 p hp)
    · right; intro p hp; exact decide_eq_true_eq.mp (List.all_eq_true.mp hno2 p hp)
  have hflat : ex19Step1Gaps.flatMap
      (fun g ↦ (ex53MultChildPairs ex19PPairs (4, 1) g).map fun a ↦ a :: g) =
      ex19Step2Gaps := by
    decide
  rw [computePSemigroupsByMultiplicityStep_succ, ex19_step1_eq, ex19P_def,
    show ex19Mult = vec2 4 1 from rfl,
    multiplicityStep_iUnion_ex53 ex19PPairs (4, 1) ex19Step1Gaps hok1 h3_1 hsp_1, hflat]

/-- **Example 19** (`Csemig_and_automata_arXiv.tex`, lines 696–735): exact characterization of
all `1 + 4 + 13 = 18` semigroups in $\mathcal{S}(P)_{(4, 1)}$ up to genus `3`. -/
theorem ex19_upToGenus3_eq :
    ex19Step1Gaps.length = 4 ∧ ex19Step2Gaps.length = 13 ∧
      computePSemigroupsByMultiplicityUpToGenus exCone53 ex19P MonomialOrder.degLex ex19Mult 3 =
        {S : AddSubmonoid (Fin 2 →₀ ℕ) |
          ∃ gs ∈ ([(3, 1)] :: (ex19Step1Gaps ++ ex19Step2Gaps)),
            ∃ hok : isEx53ValidGaps gs = true, S = ex53OfGaps gs hok} := by
  have hok0 : isEx53ValidGaps [(3, 1)] = true := by decide
  have hg_root : genus exCone53 (multiplicityRoot exCone53 MonomialOrder.degLex ex19Mult) = 1 := by
    rw [ex19Root_eq, genus_ex53OfGaps hok0]
    rfl
  refine ⟨by decide, by decide, ?_⟩
  rw [computePSemigroupsByMultiplicityUpToGenus_def, hg_root]
  ext S
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk3, hSk⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · rw [computePSemigroupsByMultiplicityStep_zero, Set.mem_singleton_iff, ex19Root_eq] at hSk
      subst hSk
      exact ⟨[(3, 1)], List.mem_cons_self, hok0, rfl⟩
    · rw [ex19_step1_eq] at hSk
      obtain ⟨gs, hgs, hok, rfl⟩ := hSk
      exact ⟨gs, List.mem_cons_of_mem _ (List.mem_append_left _ hgs), hok, rfl⟩
    · rw [ex19_step2_eq] at hSk
      obtain ⟨gs, hgs, hok, rfl⟩ := hSk
      exact ⟨gs, List.mem_cons_of_mem _ (List.mem_append_right _ hgs), hok, rfl⟩
  · rintro ⟨gs, hgs, hok, rfl⟩
    rcases List.mem_cons.mp hgs with rfl | hrest
    · refine ⟨0, by omega, ?_⟩
      rw [computePSemigroupsByMultiplicityStep_zero, Set.mem_singleton_iff, ex19Root_eq]
    · rcases List.mem_append.mp hrest with h1 | h2
      · exact ⟨1, by omega, ex19_step1_eq ▸ ⟨gs, h1, hok, rfl⟩⟩
      · exact ⟨2, by omega, ex19_step2_eq ▸ ⟨gs, h2, hok, rfl⟩⟩

/-- **Example 19 errata witnesses** (`Csemig_and_automata_arXiv.tex`, Figure 6 lines 708 and
715–720):
1. `(6, 1)` printed in Figure 6 line 708 lies outside `exCone53`, whereas `(6, 2)` yields a valid
   semigroup under `(5, 1)`.
2. For `T = ex53OfGaps [(6, 2), (3, 1)] hokT`, removing `a = (7, 2)` yields a valid child in
   `computePSemigroupsByMultiplicityUpToGenus ... 3` accepted by `genusChildFilter`, yet rejected by
   `literalAlg1Filter` (via `p = (7, 2)` and `t = 0`), explaining its omission from Figure 6. -/
theorem ex19_fig6_errata :
    vec2 6 1 ∉ exCone53 ∧
      ∃ (hokT : isEx53ValidGaps [(6, 2), (3, 1)] = true)
        (hokChild : isEx53ValidGaps [(7, 2), (6, 2), (3, 1)] = true),
        ex53OfGaps [(7, 2), (6, 2), (3, 1)] hokChild ∈
          computePSemigroupsByMultiplicityUpToGenus exCone53 ex19P MonomialOrder.degLex ex19Mult 3 ∧
        vec2 7 2 ∈ msg (ex53OfGaps [(6, 2), (3, 1)] hokT) ∧
        genusChildFilter ex19P (ex53OfGaps [(6, 2), (3, 1)] hokT) (vec2 7 2) ∧
        ¬ literalAlg1Filter ex19P (ex53OfGaps [(6, 2), (3, 1)] hokT) (vec2 7 2) := by
  have h61 : vec2 6 1 ∉ exCone53 := fun h ↦ by
    have hb := mem_exCone53_iff.mp h
    simp at hb
  have hokT : isEx53ValidGaps [(6, 2), (3, 1)] = true := by decide
  have hokChild : isEx53ValidGaps [(7, 2), (6, 2), (3, 1)] = true := by decide
  refine ⟨h61, hokT, hokChild, ?_, ?_, ?_, ?_⟩
  · rw [ex19_upToGenus3_eq.2.2]
    exact ⟨[(7, 2), (6, 2), (3, 1)], by decide, hokChild, rfl⟩
  · rw [mem_msg_ex53OfGaps_iff hokT (by decide) (.inl (by decide))]
    simp only [vec2_zero, vec2_one]
    decide
  · rw [ex19P_def, show vec2 7 2 = vec2 (7, 2).1 (7, 2).2 from rfl,
      genusChildFilter_ex53OfGaps_iff ex19PPairs hokT (7, 2)]
    decide
  · rw [literalAlg1Filter_iff, not_not]
    refine ⟨vec2 7 2, by simp [ex19P, ex19PPairs], 0, zero_mem _, zero_add _,
      fun p' hp' hne hp'T ↦ ?_⟩
    have hp_mem : (p' 0, p' 1) ∈ ex19PPairs := hp'
    simp only [ex19PPairs, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
    rcases hp_mem with hp14 | hp62 | hp72
    · rw [zero_add, mem_ex53OfGaps_iff, mem_exCone53_iff] at hp'T
      have h0' := congrArg Prod.fst hp14
      have h1' := congrArg Prod.snd hp14
      omega
    · rw [zero_add, mem_ex53OfGaps_iff] at hp'T
      have h0' := congrArg Prod.fst hp62
      have h1' := congrArg Prod.snd hp62
      exact hp'T.2 (List.mem_cons.mpr (.inl (Prod.ext h0' h1')))
    · apply hne
      have h0' : p' 0 = 7 := congrArg Prod.fst hp72
      have h1' : p' 1 = 2 := congrArg Prod.snd hp72
      rw [vec2_eta p', h0', h1']

end Example19MultiplicityTree

end Papers.arxiv_2510_13612
