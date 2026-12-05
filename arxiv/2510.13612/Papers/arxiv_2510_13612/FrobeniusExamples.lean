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

public import Papers.arxiv_2510_13612.FrobeniusExampleSetup

/-!
# Worked Example 15 (Frobenius Tree of Figure 4)

This module formalizes the exact level-by-level enumeration of all 21 semigroups in
$\mathcal{S}(P, (9, 2))$ for Example 15 (`\label{example:Frobenius}`, Figure 4
`\label{fig:treeFrobenius}`, `Csemig_and_automata_arXiv.tex`, lines 571–622) of J. I. Farrán,
J. C. Rosales, R. Tapia-Ramos, and A. Vigneron-Tenorio, *On some affine semigroups characterized
by a finite-state automata* (`arXiv:2510.13612v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13612.frobeniusChildren_ex15OfSmall`: exact equivalence between
  `frobeniusChildren` and `ex15FrobChildrenPairs` on `ex15OfSmall`.
- `Papers.arxiv_2510_13612.ex15_level0_eq` through
  `Papers.arxiv_2510_13612.ex15_level6_eq_empty`:
  exact characterizations of BFS levels `0..6`.
- `Papers.arxiv_2510_13612.ex15_fig4_and_count`: exact level sizes `(1, 3, 5, 6, 4, 2)` and
  cardinality `21` for `computePSemigroupsByFrobenius exCone53 ex12P MonomialOrder.degLex ex15Frob`.

## Source correspondence

- Section 4, Example 15 (`\label{example:Frobenius}`, lines 571–622, Figure 4
  `\label{fig:treeFrobenius}`): `frobeniusChildren_ex15OfSmall`, `ex15_level0_eq`–
  `ex15_level6_eq_empty`, `ex15_fig4_and_count`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped MonomialOrder

section Example15FrobeniusTree

/-- Exact characterization of `frobeniusChildren` on `ex15OfSmall ls` via the computable filter
`ex15FrobChildrenPairs ls`. -/
theorem frobeniusChildren_ex15OfSmall {ls : List (ℕ × ℕ)} (hok : isEx15ValidSmall ls = true) :
    frobeniusChildren exCone53 ex12P MonomialOrder.degLex (vec2 9 2) (ex15OfSmall ls hok) =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ x ∈ ex15FrobChildrenPairs ls,
          ∃ hok' : isEx15ValidSmall (x :: ls) = true, S = ex15OfSmall (x :: ls) hok'} := by
  have hm_spec := ex15Min_mem_and_min hok
  have hS_ne_bot : ex15OfSmall ls hok ≠ ⊥ := fun hbot ↦ by
    rw [hbot, AddSubmonoid.mem_bot] at hm_spec
    exact hm_spec.2.1 hm_spec.1
  have hm_eq : multiplicity MonomialOrder.degLex (ex15OfSmall ls hok) =
      vec2 (ex15Min ls).1 (ex15Min ls).2 :=
    MonomialOrder.degLex.toSyn.injective (le_antisymm
      (multiplicity_le_of_mem MonomialOrder.degLex hm_spec.1 hm_spec.2.1)
      (hm_spec.2.2 _ (multiplicity_mem MonomialOrder.degLex hS_ne_bot)
        (multiplicity_ne_zero MonomialOrder.degLex hS_ne_bot)))
  ext S
  rw [mem_frobeniusChildren_iff]
  constructor
  · rintro ⟨x, hx_sg, hxf, hx_lt, ⟨p, hpP, hxpS⟩, rfl⟩
    obtain ⟨hx_gap, hx2, hxadd⟩ := (mem_specialGaps_iff).mp hx_sg
    obtain ⟨hxC, hx_notS⟩ := mem_gaps_iff.mp hx_gap
    have hx_small : (x 0, x 1) ∈ ex15SmallPairs := mem_ex15SmallPairs_of_gap_root hxC
      (fun h0 ↦ hx_notS (h0 ▸ zero_mem _))
      (fun hxR ↦ hx_notS ((mem_ex15OfSmall_iff).mpr (.inl hxR))) (ex15Frob_def ▸ hxf)
    have hx_notL : (x 0, x 1) ∉ ls := fun hL ↦ hx_notS ((mem_ex15OfSmall_iff).mpr (.inr hL))
    have hx_lt' : pairDegLexLt (x 0, x 1) (ex15Min ls) = true := by
      rw [pairDegLexLt_iff, ← vec2_eta x, ← hm_eq]
      exact hx_lt
    have hx2' : 12 ≤ 2 * x 0 + 2 * x 1 ∨ (2 * x 0, 2 * x 1) ∈ ls := by
      rcases (mem_ex15OfSmall_iff).mp hx2 with hR | hL
      · rcases mem_ex15Root_iff.mp hR with h0 | ⟨_, _, h12⟩
        · rw [two_smul, add_eq_zero] at h0
          exact absurd h0.1 fun h ↦ hx_notS (h ▸ zero_mem _)
        · left; simp only [two_smul, Finsupp.coe_add, Pi.add_apply] at h12; omega
      · right; simpa [two_smul, two_mul] using hL
    have hall' : ∀ s ∈ ls, 12 ≤ x 0 + s.1 + x 1 + s.2 ∨ (x 0 + s.1, x 1 + s.2) ∈ ls := by
      intro s hsL
      have hs_bnd := ex15_small_bounds hok hsL
      have hsS : vec2 s.1 s.2 ∈ ex15OfSmall ls hok :=
        (mem_ex15OfSmall_iff).mpr (.inr (by simpa using hsL))
      have hs0 : vec2 s.1 s.2 ≠ 0 := by
        intro h0; have := DFunLike.congr_fun h0 1; simp at this; omega
      rcases (mem_ex15OfSmall_iff).mp (hxadd (vec2 s.1 s.2) hsS hs0) with hR | hL
      · rcases mem_ex15Root_iff.mp hR with h0 | ⟨_, _, h12⟩
        · have h1 := DFunLike.congr_fun h0 1
          simp only [Finsupp.coe_add, Pi.add_apply, vec2_one, Finsupp.coe_zero,
            Pi.zero_apply] at h1
          omega
        · left; simp only [Finsupp.coe_add, Pi.add_apply, vec2_zero, vec2_one] at h12; omega
      · right; simpa using hL
    have hp_mem : (p 0, p 1) ∈ ex12PPairs := by rwa [ex12P_def] at hpP
    have hp1_pos : 1 ≤ p 1 := by
      have hAll : ex12PPairs.all (fun q ↦ decide (1 ≤ q.2)) = true := by decide
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hAll (p 0, p 1) hp_mem)
    have hxp_pair : (3 * (x 1 + p 1) ≤ x 0 + p 0 ∧ x 0 + p 0 ≤ 5 * (x 1 + p 1)) ∧
        (12 ≤ x 0 + p 0 + x 1 + p 1 ∨ (x 0 + p 0, x 1 + p 1) ∈ ls) := by
      rcases (mem_ex15OfSmall_iff).mp hxpS with hR | hL
      · rcases mem_ex15Root_iff.mp hR with h0 | ⟨h3, h5, h12⟩
        · have h1 := DFunLike.congr_fun h0 1
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
          omega
        · simp only [Finsupp.coe_add, Pi.add_apply] at h3 h5 h12
          exact ⟨⟨h3, h5⟩, .inl (by omega)⟩
      · have hb := ex15_small_bounds hok hL
        simp only [Finsupp.coe_add, Pi.add_apply] at hb hL
        exact ⟨⟨hb.2.1, hb.2.2.1⟩, .inr hL⟩
    have hx_ch_true : isEx15FrobChildPair ls (x 0, x 1) = true := by
      rw [isEx15FrobChildPair_def]
      simp only [Bool.and_eq_true, List.contains_eq_mem, Bool.not_eq_true',
        decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.any_eq_true]
      exact ⟨⟨⟨⟨⟨hx_small, hx_notL⟩, hx_lt'⟩, hx2'⟩, hall'⟩, (p 0, p 1), hp_mem, hxp_pair⟩
    have hx_ch : (x 0, x 1) ∈ ex15FrobChildrenPairs ls := by
      rw [ex15FrobChildrenPairs_def]
      simp only [List.mem_filter]
      exact ⟨hx_small, hx_ch_true⟩
    refine ⟨(x 0, x 1), hx_ch, isEx15ValidSmall_cons_of_child hok hx_ch_true, ?_⟩
    apply SetLike.coe_injective
    ext v
    rw [coe_insertSpecialGap, Set.mem_insert_iff, SetLike.mem_coe, SetLike.mem_coe,
      mem_ex15OfSmall_iff, mem_ex15OfSmall_iff, List.mem_cons]
    constructor
    · rintro (rfl | hR | hL)
      · exact .inr (.inl rfl)
      · exact .inl hR
      · exact .inr (.inr hL)
    · rintro (hR | heq | hL)
      · exact .inr (.inl hR)
      · left
        have h0 : v 0 = x 0 := congrArg Prod.fst heq
        have h1 : v 1 = x 1 := congrArg Prod.snd heq
        rw [vec2_eta v, h0, h1, ← vec2_eta x]
      · exact .inr (.inr hL)
  · rintro ⟨x, hx_ch, hok', rfl⟩
    rw [ex15FrobChildrenPairs_def] at hx_ch
    simp only [List.mem_filter] at hx_ch
    obtain ⟨hx_small, hx_ch_true⟩ := hx_ch
    have hx_bnd : 1 ≤ x.2 ∧ 3 * x.2 ≤ x.1 ∧ x.1 ≤ 5 * x.2 ∧ x.1 + x.2 < 12 ∧ x ≠ (9, 2) := by
      have hAll : ex15SmallPairs.all (fun p ↦
          decide (1 ≤ p.2 ∧ 3 * p.2 ≤ p.1 ∧ p.1 ≤ 5 * p.2 ∧ p.1 + p.2 < 12 ∧ p ≠ (9, 2))) =
          true := by
        decide
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hAll x hx_small)
    rw [isEx15FrobChildPair_def] at hx_ch_true
    simp only [Bool.and_eq_true, List.contains_eq_mem, Bool.not_eq_true',
      decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true] at hx_ch_true
    obtain ⟨⟨⟨⟨⟨_, hx_notL⟩, hx_lt'⟩, hx2'⟩, hall'⟩, p, hp_mem, hp_b, hp_sl⟩ := hx_ch_true
    have hx_notR : vec2 x.1 x.2 ∉ ex15Root := by
      intro hR
      rcases mem_ex15Root_iff.mp hR with h0 | ⟨_, _, h12⟩
      · have := DFunLike.congr_fun h0 1; simp at this; omega
      · simp at h12; omega
    have hx_gap : vec2 x.1 x.2 ∈ gaps exCone53 (ex15OfSmall ls hok) := by
      rw [mem_gaps_iff, mem_ex15OfSmall_iff]
      refine ⟨mem_exCone53_iff.mpr ⟨by simp [hx_bnd.2.1], by simp [hx_bnd.2.2.1]⟩, ?_⟩
      rintro (hR | hL)
      · exact hx_notR hR
      · simp only [vec2_zero, vec2_one] at hL; exact hx_notL hL
    have hx_sg : vec2 x.1 x.2 ∈ specialGaps exCone53 (ex15OfSmall ls hok) := by
      rw [mem_specialGaps_iff]
      refine ⟨hx_gap, ?_, fun s hsS hs0 ↦ ?_⟩
      · rw [mem_ex15OfSmall_iff]
        rcases hx2' with h12 | hL
        · left
          refine mem_ex15Root_iff.mpr (.inr ⟨?_, ?_, ?_⟩) <;>
            simp only [two_smul, Finsupp.coe_add, Pi.add_apply, vec2_zero, vec2_one] <;> omega
        · right
          simp only [two_smul, Finsupp.coe_add, Pi.add_apply, vec2_zero, vec2_one]
          simpa [two_mul] using hL
      · rw [mem_ex15OfSmall_iff]
        rcases (mem_ex15OfSmall_iff).mp hsS with hR | hL
        · rcases mem_ex15Root_iff.mp hR with rfl | ⟨hs3, hs5, hs12⟩
          · exact absurd rfl hs0
          · left
            refine mem_ex15Root_iff.mpr (.inr ⟨?_, ?_, ?_⟩) <;>
              simp only [Finsupp.coe_add, Pi.add_apply, vec2_zero, vec2_one] <;> omega
        · have hs_bnd := ex15_small_bounds hok hL
          rcases hall' (s 0, s 1) hL with h12 | hmem
          · left
            refine mem_ex15Root_iff.mpr (.inr ⟨?_, ?_, ?_⟩) <;>
              simp only [Finsupp.coe_add, Pi.add_apply, vec2_zero, vec2_one] <;> omega
          · right
            simpa using hmem
    have hxf : vec2 x.1 x.2 ≠ vec2 9 2 := fun hEq ↦
      hx_bnd.2.2.2.2 (Prod.ext (vec2_inj.mp hEq).1 (vec2_inj.mp hEq).2)
    have hx_lt_m : vec2 x.1 x.2 ≺[MonomialOrder.degLex]
        multiplicity MonomialOrder.degLex (ex15OfSmall ls hok) := by
      rw [hm_eq, ← pairDegLexLt_iff]
      exact hx_lt'
    have hxp : vec2 x.1 x.2 + vec2 p.1 p.2 ∈ ex15OfSmall ls hok := by
      rw [mem_ex15OfSmall_iff]
      rcases hp_sl with h12 | hL
      · left
        refine mem_ex15Root_iff.mpr (.inr ⟨?_, ?_, ?_⟩) <;>
          simp only [Finsupp.coe_add, Pi.add_apply, vec2_zero, vec2_one] <;> omega
      · right
        simpa using hL
    refine ⟨vec2 x.1 x.2, hx_sg, hxf, hx_lt_m,
      ⟨vec2 p.1 p.2, by rw [ex12P_def]; simpa using hp_mem, hxp⟩, ?_⟩
    apply SetLike.coe_injective
    ext v
    rw [coe_insertSpecialGap, Set.mem_insert_iff, SetLike.mem_coe, SetLike.mem_coe,
      mem_ex15OfSmall_iff, mem_ex15OfSmall_iff, List.mem_cons]
    constructor
    · rintro (hR | heq | hL)
      · exact .inr (.inl hR)
      · left
        have h0 : v 0 = x.1 := congrArg Prod.fst heq
        have h1 : v 1 = x.2 := congrArg Prod.snd heq
        rw [vec2_eta v, h0, h1]
      · exact .inr (.inr hL)
    · rintro (rfl | hR | hL)
      · exact .inr (.inl (by simp))
      · exact .inl hR
      · exact .inr (.inr hL)

lemma frobeniusLevel_iUnion_ex15 (L : List (List (ℕ × ℕ)))
    (hokL : ∀ ls ∈ L, isEx15ValidSmall ls = true) :
    (⋃ T ∈ {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ ls ∈ L, ∃ hok : isEx15ValidSmall ls = true, S = ex15OfSmall ls hok},
      frobeniusChildren exCone53 ex12P MonomialOrder.degLex (vec2 9 2) T) =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ ls ∈ L.flatMap (fun l ↦ (ex15FrobChildrenPairs l).map fun x ↦ x :: l),
          ∃ hok : isEx15ValidSmall ls = true, S = ex15OfSmall ls hok} := by
  ext S
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨T, ⟨ls, hls, hok, rfl⟩, hS⟩
    rw [frobeniusChildren_ex15OfSmall hok] at hS
    obtain ⟨x, hx, hok', hEq⟩ := hS
    exact ⟨x :: ls, ⟨ls, hls, x, hx, rfl⟩, hok', hEq⟩
  · rintro ⟨ls', ⟨ls, hls, x, hx, rfl⟩, hok', rfl⟩
    refine ⟨ex15OfSmall ls (hokL ls hls), ⟨ls, hls, hokL ls hls, rfl⟩, ?_⟩
    rw [frobeniusChildren_ex15OfSmall (hokL ls hls)]
    exact ⟨x, hx, hok', rfl⟩

/-- Small-element list at level 0 of Figure 4 (`1` semigroup). -/
@[expose] def ex15Level0Ls : List (List (ℕ × ℕ)) := [[]]

/-- Small-element lists at level 1 of Figure 4 (`3` semigroups). -/
@[expose] def ex15Level1Ls : List (List (ℕ × ℕ)) :=
  [[(6, 2)], [(7, 2)], [(8, 2)]]

/-- Small-element lists at level 2 of Figure 4 (`5` semigroups). -/
@[expose] def ex15Level2Ls : List (List (ℕ × ℕ)) :=
  [[(3, 1), (6, 2)], [(6, 2), (7, 2)], [(5, 1), (8, 2)], [(6, 2), (8, 2)], [(7, 2), (8, 2)]]

/-- Small-element lists at level 3 of Figure 4 (`6` semigroups). -/
@[expose] def ex15Level3Ls : List (List (ℕ × ℕ)) :=
  [[(3, 1), (6, 2), (7, 2)], [(3, 1), (6, 2), (8, 2)], [(5, 1), (6, 2), (8, 2)],
   [(4, 1), (7, 2), (8, 2)], [(5, 1), (7, 2), (8, 2)], [(6, 2), (7, 2), (8, 2)]]

/-- Small-element lists at level 4 of Figure 4 (`4` semigroups). -/
@[expose] def ex15Level4Ls : List (List (ℕ × ℕ)) :=
  [[(3, 1), (5, 1), (6, 2), (8, 2)], [(3, 1), (6, 2), (7, 2), (8, 2)],
   [(4, 1), (6, 2), (7, 2), (8, 2)], [(5, 1), (6, 2), (7, 2), (8, 2)]]

/-- Small-element lists at level 5 of Figure 4 (`2` semigroups). -/
@[expose] def ex15Level5Ls : List (List (ℕ × ℕ)) :=
  [[(3, 1), (4, 1), (6, 2), (7, 2), (8, 2)], [(3, 1), (5, 1), (6, 2), (7, 2), (8, 2)]]

/-- Concatenated small-element lists across all levels `0..5` of Figure 4 (`21` semigroups). -/
@[expose] def ex15AllLs : List (List (ℕ × ℕ)) :=
  ex15Level0Ls ++ ex15Level1Ls ++ ex15Level2Ls ++ ex15Level3Ls ++ ex15Level4Ls ++ ex15Level5Ls

private theorem ex15_levels_step (L next : List (List (ℕ × ℕ)))
    (hokL : ∀ ls ∈ L, isEx15ValidSmall ls = true)
    (hflat : L.flatMap (fun l ↦ (ex15FrobChildrenPairs l).map fun x ↦ x :: l) = next) :
    (⋃ T ∈ {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ ls ∈ L, ∃ hok : isEx15ValidSmall ls = true, S = ex15OfSmall ls hok},
      frobeniusChildren exCone53 ex12P MonomialOrder.degLex (vec2 9 2) T) =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ ls ∈ next, ∃ hok : isEx15ValidSmall ls = true, S = ex15OfSmall ls hok} := by
  rw [frobeniusLevel_iUnion_ex15 L hokL, hflat]

/-- Exact BFS level 0 of Example 15 (`1` semigroup, the root $\Delta((9, 2))$). -/
theorem ex15_level0_eq :
    frobeniusLevel exCone53 ex12P MonomialOrder.degLex ex15Frob 0 =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ ls ∈ ex15Level0Ls, ∃ hok : isEx15ValidSmall ls = true, S = ex15OfSmall ls hok} := by
  have hnil : isEx15ValidSmall [] = true := by decide
  have hroot : ex15OfSmall [] hnil = ex15Root := by
    apply SetLike.coe_injective; ext v; simp
  rw [frobeniusLevel_zero, ← ex15Root_def]
  ext S
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, ex15Level0Ls, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro rfl; exact ⟨[], rfl, hnil, hroot.symm⟩
  · rintro ⟨_, rfl, _, rfl⟩; exact hroot

/-- Exact BFS level 1 of Example 15 (`3` semigroups). -/
theorem ex15_level1_eq :
    frobeniusLevel exCone53 ex12P MonomialOrder.degLex ex15Frob 1 =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ ls ∈ ex15Level1Ls, ∃ hok : isEx15ValidSmall ls = true, S = ex15OfSmall ls hok} := by
  have hok0 : ∀ ls ∈ ex15Level0Ls, isEx15ValidSmall ls = true := by decide
  have hflat : ex15Level0Ls.flatMap (fun l ↦ (ex15FrobChildrenPairs l).map fun x ↦ x :: l) =
      ex15Level1Ls := by
    decide
  rw [frobeniusLevel_succ, ex15_level0_eq, ex15Frob_def]
  exact ex15_levels_step ex15Level0Ls ex15Level1Ls hok0 hflat

/-- Exact BFS level 2 of Example 15 (`5` semigroups). -/
theorem ex15_level2_eq :
    frobeniusLevel exCone53 ex12P MonomialOrder.degLex ex15Frob 2 =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ ls ∈ ex15Level2Ls, ∃ hok : isEx15ValidSmall ls = true, S = ex15OfSmall ls hok} := by
  have hok1 : ∀ ls ∈ ex15Level1Ls, isEx15ValidSmall ls = true := by
    intro ls hls
    exact List.all_eq_true.mp (by decide : ex15Level1Ls.all isEx15ValidSmall = true) ls hls
  have hflat : ex15Level1Ls.flatMap (fun l ↦ (ex15FrobChildrenPairs l).map fun x ↦ x :: l) =
      ex15Level2Ls := by
    decide
  rw [frobeniusLevel_succ, ex15_level1_eq, ex15Frob_def]
  exact ex15_levels_step ex15Level1Ls ex15Level2Ls hok1 hflat

/-- Exact BFS level 3 of Example 15 (`6` semigroups). -/
theorem ex15_level3_eq :
    frobeniusLevel exCone53 ex12P MonomialOrder.degLex ex15Frob 3 =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ ls ∈ ex15Level3Ls, ∃ hok : isEx15ValidSmall ls = true, S = ex15OfSmall ls hok} := by
  have hok2 : ∀ ls ∈ ex15Level2Ls, isEx15ValidSmall ls = true := by
    intro ls hls
    exact List.all_eq_true.mp (by decide : ex15Level2Ls.all isEx15ValidSmall = true) ls hls
  have hflat : ex15Level2Ls.flatMap (fun l ↦ (ex15FrobChildrenPairs l).map fun x ↦ x :: l) =
      ex15Level3Ls := by
    decide
  rw [frobeniusLevel_succ, ex15_level2_eq, ex15Frob_def]
  exact ex15_levels_step ex15Level2Ls ex15Level3Ls hok2 hflat

/-- Exact BFS level 4 of Example 15 (`4` semigroups). -/
theorem ex15_level4_eq :
    frobeniusLevel exCone53 ex12P MonomialOrder.degLex ex15Frob 4 =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ ls ∈ ex15Level4Ls, ∃ hok : isEx15ValidSmall ls = true, S = ex15OfSmall ls hok} := by
  have hok3 : ∀ ls ∈ ex15Level3Ls, isEx15ValidSmall ls = true := by
    intro ls hls
    exact List.all_eq_true.mp (by decide : ex15Level3Ls.all isEx15ValidSmall = true) ls hls
  have hflat : ex15Level3Ls.flatMap (fun l ↦ (ex15FrobChildrenPairs l).map fun x ↦ x :: l) =
      ex15Level4Ls := by
    decide
  rw [frobeniusLevel_succ, ex15_level3_eq, ex15Frob_def]
  exact ex15_levels_step ex15Level3Ls ex15Level4Ls hok3 hflat

/-- Exact BFS level 5 of Example 15 (`2` semigroups). -/
theorem ex15_level5_eq :
    frobeniusLevel exCone53 ex12P MonomialOrder.degLex ex15Frob 5 =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ ls ∈ ex15Level5Ls, ∃ hok : isEx15ValidSmall ls = true, S = ex15OfSmall ls hok} := by
  have hok4 : ∀ ls ∈ ex15Level4Ls, isEx15ValidSmall ls = true := by
    intro ls hls
    exact List.all_eq_true.mp (by decide : ex15Level4Ls.all isEx15ValidSmall = true) ls hls
  have hflat : ex15Level4Ls.flatMap (fun l ↦ (ex15FrobChildrenPairs l).map fun x ↦ x :: l) =
      ex15Level5Ls := by
    decide
  rw [frobeniusLevel_succ, ex15_level4_eq, ex15Frob_def]
  exact ex15_levels_step ex15Level4Ls ex15Level5Ls hok4 hflat

/-- Stabilization of BFS at level 6 (`∅`) in Example 15. -/
theorem ex15_level6_eq_empty :
    frobeniusLevel exCone53 ex12P MonomialOrder.degLex ex15Frob 6 = ∅ := by
  have hok5 : ∀ ls ∈ ex15Level5Ls, isEx15ValidSmall ls = true := by
    intro ls hls
    exact List.all_eq_true.mp (by decide : ex15Level5Ls.all isEx15ValidSmall = true) ls hls
  have hflat : ex15Level5Ls.flatMap (fun l ↦ (ex15FrobChildrenPairs l).map fun x ↦ x :: l) =
      [] := by
    decide
  rw [frobeniusLevel_succ, ex15_level5_eq, ex15Frob_def,
    ex15_levels_step ex15Level5Ls [] hok5 hflat]
  ext S
  simp

/-- **Example 15** (`\label{example:Frobenius}`, lines 571–622, Figure 4
`\label{fig:treeFrobenius}`): exact level sizes `(1, 3, 5, 6, 4, 2, 0)` matching every vertex and
edge of Figure 4, and exact equality and cardinality `21` for
`computePSemigroupsByFrobenius exCone53 ex12P MonomialOrder.degLex ex15Frob`. -/
theorem ex15_fig4_and_count :
    ex15Level0Ls.length = 1 ∧ ex15Level1Ls.length = 3 ∧ ex15Level2Ls.length = 5 ∧
      ex15Level3Ls.length = 6 ∧ ex15Level4Ls.length = 4 ∧ ex15Level5Ls.length = 2 ∧
      computePSemigroupsByFrobenius exCone53 ex12P MonomialOrder.degLex ex15Frob =
        {S : AddSubmonoid (Fin 2 →₀ ℕ) |
          ∃ ls ∈ ex15AllLs, ∃ hok : isEx15ValidSmall ls = true, S = ex15OfSmall ls hok} ∧
      (computePSemigroupsByFrobenius exCone53 ex12P MonomialOrder.degLex ex15Frob).ncard = 21 := by
  have heq_set :
      computePSemigroupsByFrobenius exCone53 ex12P MonomialOrder.degLex ex15Frob =
        {S : AddSubmonoid (Fin 2 →₀ ℕ) |
          ∃ ls ∈ ex15AllLs, ∃ hok : isEx15ValidSmall ls = true, S = ex15OfSmall ls hok} := by
    rw [computePSemigroupsByFrobenius_def, ← ex15Root_def, genus_ex15Root]
    ext S
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk8, hSk⟩
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [ex15_level0_eq] at hSk
        obtain ⟨ls, hls, hok, rfl⟩ := hSk
        exact ⟨ls, by simp [ex15AllLs, hls], hok, rfl⟩
      · rw [ex15_level1_eq] at hSk
        obtain ⟨ls, hls, hok, rfl⟩ := hSk
        exact ⟨ls, by simp [ex15AllLs, hls], hok, rfl⟩
      · rw [ex15_level2_eq] at hSk
        obtain ⟨ls, hls, hok, rfl⟩ := hSk
        exact ⟨ls, by simp [ex15AllLs, hls], hok, rfl⟩
      · rw [ex15_level3_eq] at hSk
        obtain ⟨ls, hls, hok, rfl⟩ := hSk
        exact ⟨ls, by simp [ex15AllLs, hls], hok, rfl⟩
      · rw [ex15_level4_eq] at hSk
        obtain ⟨ls, hls, hok, rfl⟩ := hSk
        exact ⟨ls, by simp [ex15AllLs, hls], hok, rfl⟩
      · rw [ex15_level5_eq] at hSk
        obtain ⟨ls, hls, hok, rfl⟩ := hSk
        exact ⟨ls, by simp [ex15AllLs, hls], hok, rfl⟩
      · rw [ex15_level6_eq_empty] at hSk; exact absurd hSk id
      · rw [frobeniusLevel_eq_empty_of_eq_empty _ _ _ _ ex15_level6_eq_empty 7 (by omega)] at hSk
        exact absurd hSk id
    · rintro ⟨ls, hls, hok, rfl⟩
      simp only [ex15AllLs, List.mem_append] at hls
      rcases hls with ((((hls0 | hls1) | hls2) | hls3) | hls4) | hls5
      · exact ⟨0, by omega, ex15_level0_eq ▸ ⟨ls, hls0, hok, rfl⟩⟩
      · exact ⟨1, by omega, ex15_level1_eq ▸ ⟨ls, hls1, hok, rfl⟩⟩
      · exact ⟨2, by omega, ex15_level2_eq ▸ ⟨ls, hls2, hok, rfl⟩⟩
      · exact ⟨3, by omega, ex15_level3_eq ▸ ⟨ls, hls3, hok, rfl⟩⟩
      · exact ⟨4, by omega, ex15_level4_eq ▸ ⟨ls, hls4, hok, rfl⟩⟩
      · exact ⟨5, by omega, ex15_level5_eq ▸ ⟨ls, hls5, hok, rfl⟩⟩
  have hok_all : ∀ ls ∈ ex15AllLs, isEx15ValidSmall ls = true := by
    intro ls hls
    exact List.all_eq_true.mp (by decide : ex15AllLs.all isEx15ValidSmall = true) ls hls
  let sig : List (ℕ × ℕ) → List Bool := fun ls ↦ ex15SmallPairs.map fun p ↦ ls.contains p
  have hnodup_sig : (ex15AllLs.map sig).Nodup := by decide
  have hlen : ex15AllLs.length = 21 := by decide
  let g : Fin 21 → AddSubmonoid (Fin 2 →₀ ℕ) := fun i ↦
    ex15OfSmall ex15AllLs[i.1] (hok_all _ (List.getElem_mem _))
  have hrange : computePSemigroupsByFrobenius exCone53 ex12P MonomialOrder.degLex ex15Frob =
      Set.range g := by
    rw [heq_set]
    ext S
    constructor
    · rintro ⟨ls, hls, hok, rfl⟩
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hls
      exact ⟨⟨k, hlen ▸ hk⟩, by simp only [g, hget]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨ex15AllLs[i.1], List.getElem_mem _, hok_all _ (List.getElem_mem _), rfl⟩
  have hinj : Function.Injective g := by
    intro i j hEq
    have hsig : sig ex15AllLs[i.1] = sig ex15AllLs[j.1] := by
      simp only [sig, List.map_inj_left]
      intro p hp
      have hp_notR : vec2 p.1 p.2 ∉ ex15Root := by
        intro hR
        have hAll : ex15SmallPairs.all (fun q ↦ decide (q.1 + q.2 < 12)) = true := by decide
        have h12 := decide_eq_true_eq.mp (List.all_eq_true.mp hAll p hp)
        rcases mem_ex15Root_iff.mp hR with h0 | ⟨_, _, hge12⟩
        · have := DFunLike.congr_fun h0 1
          have hAll0 : ex15SmallPairs.all (fun q ↦ decide (1 ≤ q.2)) = true := by decide
          have h1 := decide_eq_true_eq.mp (List.all_eq_true.mp hAll0 p hp)
          simp at this; omega
        · simp at hge12; omega
      have hiff := SetLike.ext_iff.mp hEq (vec2 p.1 p.2)
      simp only [g, mem_ex15OfSmall_iff, vec2_zero, vec2_one, hp_notR, false_or] at hiff
      apply Bool.eq_iff_iff.mpr
      simpa only [List.contains_eq_mem, decide_eq_true_eq] using hiff
    have hidx : ((ex15AllLs.map sig)[i.1]'(by simp [hlen])) =
        ((ex15AllLs.map sig)[j.1]'(by simp [hlen])) := by
      simpa using hsig
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup_sig).mp hidx)
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, heq_set, ?_⟩
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]

end Example15FrobeniusTree

end Papers.arxiv_2510_13612
