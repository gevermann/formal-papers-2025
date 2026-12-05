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

public import Papers.arxiv_2510_13612.Cone53Box
public import Papers.arxiv_2510_13612.GenusTree
public import Papers.arxiv_2510_13612.MultiplicityTree

import Mathlib.Tactic.FinCases

/-!
# Computable Minimal-Generator and Child-Expansion Steps on $\mathcal{C}_{5,3}$

This module provides computable boolean minimal-generator (`isEx53MsgPair`) and child-filter
(`isEx53ChildValid`) predicates together with exactness theorems for single-node and level-wise
expansion in both `genusStep` and `multiplicityStep` on `ex53OfGaps` (`Papers.arxiv_2510_13612`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13612.isEx53MsgPair`, `Papers.arxiv_2510_13612.mem_msg_ex53OfGaps_iff`:
  computable characterization of $\mathrm{msg}(S)$ when all gaps lie in `y ≤ 3` and avoid either
  `y = 2` or `y = 3`.
- `Papers.arxiv_2510_13612.isEx53ChildValid`,
  `Papers.arxiv_2510_13612.genusChildFilter_ex53OfGaps_iff`: computable child filter.
- `Papers.arxiv_2510_13612.isEx53ValidGaps_cons_of_msg`,
  `Papers.arxiv_2510_13612.eraseGenerator_ex53OfGaps_eq`: closedness under removing a minimal
  generator.
- `Papers.arxiv_2510_13612.ex53ChildPairs`, `Papers.arxiv_2510_13612.ex53MultChildPairs`,
  `Papers.arxiv_2510_13612.genusStep_singleton_ex53OfGaps`,
  `Papers.arxiv_2510_13612.multiplicityStep_singleton_ex53OfGaps`,
  `Papers.arxiv_2510_13612.genusStep_iUnion_ex53`,
  `Papers.arxiv_2510_13612.multiplicityStep_iUnion_ex53`: exact expansion bridges for
  Examples 12 and 19.

## Source correspondence

- Sections 3 and 5, Examples 12 and 19 (`Csemig_and_automata_arXiv.tex`, lines 475–504 and
  696–735): computable expansion infrastructure for `exCone53`.

## Formalization Notes

None in this module (see `TreeExamples.lean`, `FrobeniusExamples.lean`, and
`MultiplicityExamples.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped MonomialOrder

/-- Computable test whether `a ∈ ex53Box5` is a minimal generator of `ex53OfGaps gs hok`. -/
@[expose] def isEx53MsgPair (gs : List (ℕ × ℕ)) (a : ℕ × ℕ) : Bool :=
  decide (1 ≤ a.2 ∧ a.2 ≤ 5 ∧ 3 * a.2 ≤ a.1 ∧ a.1 ≤ 5 * a.2) &&
    !(gs.contains a) &&
    ex53Box4.all fun u ↦
      gs.contains u || decide (a.1 ≤ u.1 ∨ a.2 ≤ u.2) ||
        !decide (3 * (a.2 - u.2) ≤ a.1 - u.1 ∧ a.1 - u.1 ≤ 5 * (a.2 - u.2)) ||
        gs.contains (a.1 - u.1, a.2 - u.2)

theorem mem_msg_ex53OfGaps_iff {gs : List (ℕ × ℕ)} (hok : isEx53ValidGaps gs = true)
    (hgs3 : ∀ p ∈ gs, p.2 ≤ 3)
    (hsplit : (∀ p ∈ gs, p.2 ≠ 3) ∨ (∀ p ∈ gs, p.2 ≠ 2))
    {a : Fin 2 →₀ ℕ} :
    a ∈ msg (ex53OfGaps gs hok) ↔ isEx53MsgPair gs (a 0, a 1) = true := by
  rw [mem_msg_iff]
  constructor
  · rintro ⟨haS, ha0, hmin⟩
    obtain ⟨haC, haG⟩ := (mem_ex53OfGaps_iff).mp haS
    have ha_b := mem_exCone53_iff.mp haC
    have ha1_pos : 1 ≤ a 1 := by
      by_contra hlt
      have h1z : a 1 = 0 := by omega
      have h0z : a 0 = 0 := by omega
      exact ha0 (by rw [vec2_eta a, h0z, h1z]; simp)
    have ha5 : a 1 ≤ 5 := by
      by_contra hgt
      have h6 : 6 ≤ a 1 := by omega
      rcases hsplit with hno3 | hno2
      · obtain ⟨huC, hvC, huv⟩ := exCone53_split ha_b.1 ha_b.2 (by omega : 3 ≤ a 1)
        set x₁ := min (5 * 3) (a 0 - 3 * (a 1 - 3))
        have huS : vec2 x₁ 3 ∈ ex53OfGaps gs hok :=
          (mem_ex53OfGaps_iff).mpr ⟨huC, fun hm ↦ hno3 _ hm (by simp)⟩
        have hvS : vec2 (a 0 - x₁) (a 1 - 3) ∈ ex53OfGaps gs hok := by
          refine (mem_ex53OfGaps_iff).mpr ⟨hvC, fun hm ↦ ?_⟩
          have hb := hgs3 _ hm
          simp only [vec2_one] at hb
          have h3' : a 1 - 3 = 3 := by omega
          exact hno3 _ hm (by simp [h3'])
        have hu0 : vec2 x₁ 3 ≠ 0 := by
          intro h0; have := DFunLike.congr_fun h0 1; simp at this
        have hv0 : vec2 (a 0 - x₁) (a 1 - 3) ≠ 0 := by
          intro h0; have := DFunLike.congr_fun h0 1
          simp only [vec2_one, Finsupp.coe_zero, Pi.zero_apply] at this; omega
        exact hmin _ huS _ hvS hu0 hv0 (huv.trans (vec2_eta a).symm)
      · obtain ⟨huC, hvC, huv⟩ := exCone53_split ha_b.1 ha_b.2 (by omega : 2 ≤ a 1)
        set x₁ := min (5 * 2) (a 0 - 3 * (a 1 - 2))
        have huS : vec2 x₁ 2 ∈ ex53OfGaps gs hok :=
          (mem_ex53OfGaps_iff).mpr ⟨huC, fun hm ↦ hno2 _ hm (by simp)⟩
        have hvS : vec2 (a 0 - x₁) (a 1 - 2) ∈ ex53OfGaps gs hok := by
          refine (mem_ex53OfGaps_iff).mpr ⟨hvC, fun hm ↦ ?_⟩
          have hb := hgs3 _ hm
          simp only [vec2_one] at hb
          omega
        have hu0 : vec2 x₁ 2 ≠ 0 := by
          intro h0; have := DFunLike.congr_fun h0 1; simp at this
        have hv0 : vec2 (a 0 - x₁) (a 1 - 2) ≠ 0 := by
          intro h0; have := DFunLike.congr_fun h0 1
          simp only [vec2_one, Finsupp.coe_zero, Pi.zero_apply] at this; omega
        exact hmin _ huS _ hvS hu0 hv0 (huv.trans (vec2_eta a).symm)
    simp only [isEx53MsgPair, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨ha1_pos, ha5, ha_b.1, ha_b.2⟩, haG⟩, fun u hu_box ↦ ?_⟩
    by_contra hbad
    simp only [not_or, not_not] at hbad
    obtain ⟨⟨⟨huG, hlt⟩, hc_diff⟩, hdiffG⟩ := hbad
    have hAll4 : ex53Box4.all (fun p ↦
        decide (1 ≤ p.2 ∧ p.2 ≤ 4 ∧ 3 * p.2 ≤ p.1 ∧ p.1 ≤ 5 * p.2)) = true := by
      decide
    have hu_b := decide_eq_true_eq.mp (List.all_eq_true.mp hAll4 u hu_box)
    have huS : vec2 u.1 u.2 ∈ ex53OfGaps gs hok :=
      (mem_ex53OfGaps_iff).mpr
        ⟨mem_exCone53_iff.mpr ⟨by simp [hu_b.2.2.1], by simp [hu_b.2.2.2]⟩, by simpa using huG⟩
    have hvC : vec2 (a 0 - u.1) (a 1 - u.2) ∈ exCone53 :=
      mem_exCone53_iff.mpr ⟨by simp [hc_diff.1], by simp [hc_diff.2]⟩
    have hvS : vec2 (a 0 - u.1) (a 1 - u.2) ∈ ex53OfGaps gs hok :=
      (mem_ex53OfGaps_iff).mpr ⟨hvC, by simpa using hdiffG⟩
    have hu0 : vec2 u.1 u.2 ≠ 0 := by
      intro h0; have := DFunLike.congr_fun h0 1; simp at this; omega
    have hv0 : vec2 (a 0 - u.1) (a 1 - u.2) ≠ 0 := by
      intro h0; have := DFunLike.congr_fun h0 1
      simp only [vec2_one, Finsupp.coe_zero, Pi.zero_apply] at this; omega
    have huv : vec2 u.1 u.2 + vec2 (a 0 - u.1) (a 1 - u.2) = a := by
      ext i; fin_cases i <;> simp <;> omega
    exact hmin _ huS _ hvS hu0 hv0 huv
  · intro hok'
    simp only [isEx53MsgPair, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true] at hok'
    obtain ⟨⟨⟨ha1, ha5, ha3, ha5'⟩, haG⟩, hall⟩ := hok'
    refine ⟨(mem_ex53OfGaps_iff).mpr ⟨mem_exCone53_iff.mpr ⟨ha3, ha5'⟩, haG⟩, fun h0 ↦ ?_,
      fun u hu v hv hu0 hv0 huv ↦ ?_⟩
    · have := DFunLike.congr_fun h0 1; simp at this; omega
    · obtain ⟨huC, huG⟩ := (mem_ex53OfGaps_iff).mp hu
      obtain ⟨hvC, hvG⟩ := (mem_ex53OfGaps_iff).mp hv
      have hu_b := mem_exCone53_iff.mp huC
      have hv_b := mem_exCone53_iff.mp hvC
      have h0 := DFunLike.congr_fun huv 0
      have h1 := DFunLike.congr_fun huv 1
      simp only [Finsupp.coe_add, Pi.add_apply] at h0 h1
      have hu1 : 1 ≤ u 1 := by
        by_contra hlt; apply hu0; rw [vec2_eta u]
        have : u 1 = 0 := by omega
        simp [this, show u 0 = 0 by omega]
      have hv1 : 1 ≤ v 1 := by
        by_contra hlt; apply hv0; rw [vec2_eta v]
        have : v 1 = 0 := by omega
        simp [this, show v 0 = 0 by omega]
      have hu_box : (u 0, u 1) ∈ ex53Box4 :=
        mem_ex53Box4_of_bounds hu1 (by omega) hu_b.1 hu_b.2
      have hrow := hall (u 0, u 1) hu_box
      rcases hrow with ((h | h) | h) | h
      · exact huG h
      · omega
      · exact h ⟨by simp [show a 1 - u 1 = v 1 by omega, show a 0 - u 0 = v 0 by omega, hv_b.1],
          by simp [show a 1 - u 1 = v 1 by omega, show a 0 - u 0 = v 0 by omega, hv_b.2]⟩
      · have heq : (a 0 - u 0, a 1 - u 1) = (v 0, v 1) := Prod.ext (by omega) (by omega)
        rw [heq] at h
        exact hvG h

/-- Computable test of `genusChildFilter` on `ex53OfGaps gs hok`. -/
@[expose] def isEx53ChildValid (P_pairs : List (ℕ × ℕ)) (gs : List (ℕ × ℕ)) (a : ℕ × ℕ) : Bool :=
  !(P_pairs.any fun p ↦
    decide (p.1 ≤ a.1 ∧ p.2 ≤ a.2 ∧ (a.1 - p.1, a.2 - p.2) ≠ (0, 0) ∧
      3 * (a.2 - p.2) ≤ a.1 - p.1 ∧ a.1 - p.1 ≤ 5 * (a.2 - p.2)) &&
    !(gs.contains (a.1 - p.1, a.2 - p.2)) &&
    P_pairs.all fun p' ↦
      decide (p' = p) ||
        !decide (3 * (a.2 - p.2 + p'.2) ≤ a.1 - p.1 + p'.1 ∧
          a.1 - p.1 + p'.1 ≤ 5 * (a.2 - p.2 + p'.2)) ||
        gs.contains (a.1 - p.1 + p'.1, a.2 - p.2 + p'.2))

theorem genusChildFilter_ex53OfGaps_iff (P_pairs : List (ℕ × ℕ)) {gs : List (ℕ × ℕ)}
    (hok : isEx53ValidGaps gs = true) (a : ℕ × ℕ) :
    genusChildFilter {v | (v 0, v 1) ∈ P_pairs} (ex53OfGaps gs hok) (vec2 a.1 a.2) ↔
      isEx53ChildValid P_pairs gs a = true := by
  rw [genusChildFilter_iff, isEx53ChildValid, Bool.not_eq_true', Bool.eq_false_iff]
  refine not_congr ?_
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Set.mem_ofPred_eq, mem_ex53OfGaps_iff, mem_exCone53_iff]
  constructor
  · rintro ⟨p, hp, t, ⟨htC, htG⟩, ht0, htp, hmiss⟩
    have h0 := DFunLike.congr_fun htp 0
    have h1 := DFunLike.congr_fun htp 1
    simp only [Finsupp.coe_add, Pi.add_apply, vec2_zero, vec2_one] at h0 h1
    have ht0_eq : a.1 - p 0 = t 0 := by omega
    have ht1_eq : a.2 - p 1 = t 1 := by omega
    refine ⟨(p 0, p 1), hp, ⟨⟨⟨by omega, by omega, fun hz ↦ ht0 ?_,
      by rw [ht0_eq, ht1_eq]; exact htC.1, by rw [ht0_eq, ht1_eq]; exact htC.2⟩,
      by rw [ht0_eq, ht1_eq]; exact htG⟩, fun p' hp' ↦ ?_⟩⟩
    · ext i; fin_cases i
      · simp only [Finsupp.coe_zero, Pi.zero_apply]
        exact ht0_eq.symm.trans (congrArg Prod.fst hz)
      · simp only [Finsupp.coe_zero, Pi.zero_apply]
        exact ht1_eq.symm.trans (congrArg Prod.snd hz)
    · by_cases hpeq : p' = (p 0, p 1)
      · exact .inl (.inl hpeq)
      · by_cases hC' : 3 * (a.2 - p 1 + p'.2) ≤ a.1 - p 0 + p'.1 ∧
            a.1 - p 0 + p'.1 ≤ 5 * (a.2 - p 1 + p'.2)
        · right
          by_contra hnot
          refine hmiss (vec2 p'.1 p'.2) (by simpa using hp') (fun heq ↦ hpeq ?_) ⟨?_, ?_⟩
          · exact Prod.ext (by simpa using DFunLike.congr_fun heq 0)
              (by simpa using DFunLike.congr_fun heq 1)
          · simp only [Finsupp.coe_add, Pi.add_apply, vec2_zero, vec2_one]
            omega
          · simp only [Finsupp.coe_add, Pi.add_apply, vec2_zero, vec2_one]
            rw [← ht0_eq, ← ht1_eq]
            exact hnot
        · exact .inl (.inr hC')
  · rintro ⟨p, hp, ⟨⟨hle0, hle1, ht00, hc1, hc2⟩, htG⟩, hmiss⟩
    refine ⟨vec2 p.1 p.2, by simpa using hp, vec2 (a.1 - p.1) (a.2 - p.2), ⟨⟨by simp [hc1],
      by simp [hc2]⟩, by simpa using htG⟩, fun hz ↦ ht00 ?_,
      by ext i; fin_cases i <;> simp <;> omega, fun p' hp' hne ⟨hc', hG'⟩ ↦ ?_⟩
    · exact Prod.ext (by simpa using DFunLike.congr_fun hz 0)
        (by simpa using DFunLike.congr_fun hz 1)
    · rcases hmiss (p' 0, p' 1) hp' with (heq | hc_not) | hG_in
      · apply hne
        have hp0' : p' 0 = p.1 := congrArg Prod.fst heq
        have hp1' : p' 1 = p.2 := congrArg Prod.snd heq
        rw [vec2_eta p', hp0', hp1']
      · simp only [Finsupp.coe_add, Pi.add_apply, vec2_zero, vec2_one] at hc'
        exact hc_not ⟨by omega, by omega⟩
      · simp only [Finsupp.coe_add, Pi.add_apply, vec2_zero, vec2_one] at hG'
        exact hG' hG_in

theorem isEx53ValidGaps_cons_of_msg {gs : List (ℕ × ℕ)} (hok : isEx53ValidGaps gs = true)
    (hgs3 : ∀ p ∈ gs, p.2 ≤ 3) (hsplit : (∀ p ∈ gs, p.2 ≠ 3) ∨ (∀ p ∈ gs, p.2 ≠ 2))
    {a : ℕ × ℕ} (ha : isEx53MsgPair gs a = true) :
    isEx53ValidGaps (a :: gs) = true := by
  have ha_msg : vec2 a.1 a.2 ∈ msg (ex53OfGaps gs hok) :=
    (mem_msg_ex53OfGaps_iff hok hgs3 hsplit).mpr (by simpa using ha)
  have ha_bounds : 1 ≤ a.2 ∧ a.2 ≤ 5 ∧ 3 * a.2 ≤ a.1 ∧ a.1 ≤ 5 * a.2 := by
    simp only [isEx53MsgPair, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ha.1.1
  have ha_not : a ∉ gs := by
    simp only [isEx53MsgPair, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at ha
    exact ha.1.2
  have hAll4 : ex53Box4.all (fun p ↦
      decide (1 ≤ p.2 ∧ p.2 ≤ 4 ∧ 3 * p.2 ≤ p.1 ∧ p.1 ≤ 5 * p.2)) = true := by
    decide
  rw [isEx53ValidGaps_def]
  simp only [Bool.and_eq_true, List.all_eq_true, List.all_cons,
    decide_eq_true_eq, List.nodup_cons, List.contains_eq_mem, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨⟨ha_bounds, fun p hp ↦ ex53_gap_bounds hok hp⟩, ⟨ha_not, ex53_nodup hok⟩⟩, ?_⟩
  intro x hx y hy
  by_cases hgt : 5 < x.2 + y.2
  · exact .inl (.inl (.inl hgt))
  · by_cases hx_mem : x ∈ a :: gs
    · exact .inl (.inl (.inr hx_mem))
    · by_cases hy_mem : y ∈ a :: gs
      · exact .inl (.inr hy_mem)
      · right
        have hxb := decide_eq_true_eq.mp (List.all_eq_true.mp hAll4 x hx)
        have hyb := decide_eq_true_eq.mp (List.all_eq_true.mp hAll4 y hy)
        have hxE : vec2 x.1 x.2 ∈ eraseGenerator (ex53OfGaps gs hok) (vec2 a.1 a.2) ha_msg := by
          rw [mem_eraseGenerator_iff, mem_ex53OfGaps_iff]
          refine ⟨⟨mem_exCone53_iff.mpr ⟨by simp [hxb.2.2.1], by simp [hxb.2.2.2]⟩,
            fun h ↦ hx_mem (List.mem_cons.mpr (.inr (by simpa using h)))⟩,
            fun heq ↦ hx_mem (List.mem_cons.mpr (.inl (Prod.ext
              (by simpa using DFunLike.congr_fun heq 0)
              (by simpa using DFunLike.congr_fun heq 1))))⟩
        have hyE : vec2 y.1 y.2 ∈ eraseGenerator (ex53OfGaps gs hok) (vec2 a.1 a.2) ha_msg := by
          rw [mem_eraseGenerator_iff, mem_ex53OfGaps_iff]
          refine ⟨⟨mem_exCone53_iff.mpr ⟨by simp [hyb.2.2.1], by simp [hyb.2.2.2]⟩,
            fun h ↦ hy_mem (List.mem_cons.mpr (.inr (by simpa using h)))⟩,
            fun heq ↦ hy_mem (List.mem_cons.mpr (.inl (Prod.ext
              (by simpa using DFunLike.congr_fun heq 0)
              (by simpa using DFunLike.congr_fun heq 1))))⟩
        have hsumE := add_mem hxE hyE
        rw [vec2_add, mem_eraseGenerator_iff, mem_ex53OfGaps_iff] at hsumE
        intro hmem
        rcases List.mem_cons.mp hmem with heq | hgs
        · have heq0 : x.1 + y.1 = a.1 := congrArg Prod.fst heq
          have heq1 : x.2 + y.2 = a.2 := congrArg Prod.snd heq
          exact hsumE.2 (by rw [heq0, heq1])
        · exact hsumE.1.2 (by simpa using hgs)

theorem eraseGenerator_ex53OfGaps_eq {gs : List (ℕ × ℕ)} (hok : isEx53ValidGaps gs = true)
    (hgs3 : ∀ p ∈ gs, p.2 ≤ 3) (hsplit : (∀ p ∈ gs, p.2 ≠ 3) ∨ (∀ p ∈ gs, p.2 ≠ 2))
    {a : ℕ × ℕ} (ha : isEx53MsgPair gs a = true)
    (ha_msg : vec2 a.1 a.2 ∈ msg (ex53OfGaps gs hok)) :
    eraseGenerator (ex53OfGaps gs hok) (vec2 a.1 a.2) ha_msg =
      ex53OfGaps (a :: gs) (isEx53ValidGaps_cons_of_msg hok hgs3 hsplit ha) := by
  apply SetLike.coe_injective
  ext v
  simp only [SetLike.mem_coe, mem_eraseGenerator_iff, mem_ex53OfGaps_iff, List.mem_cons, not_or]
  constructor
  · rintro ⟨⟨hvC, hvG⟩, hva⟩
    refine ⟨hvC, fun heq ↦ hva ?_, hvG⟩
    have hv0 : v 0 = a.1 := congrArg Prod.fst heq
    have hv1 : v 1 = a.2 := congrArg Prod.snd heq
    rw [vec2_eta v, hv0, hv1]
  · rintro ⟨hvC, hva, hvG⟩
    refine ⟨⟨hvC, hvG⟩, fun heq ↦ hva ?_⟩
    rw [heq]
    simp

/-- Computable child-generator pairs of `ex53OfGaps gs` in `genusStep`. -/
@[expose] def ex53ChildPairs (P_pairs : List (ℕ × ℕ)) (gs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ex53Box5.filter fun a ↦
    isEx53MsgPair gs a &&
      (if gs.isEmpty then true else pairDegLexLt (ex53DegLexMax gs) a) &&
      isEx53ChildValid P_pairs gs a

/-- Computable child-generator pairs of `ex53OfGaps gs` in `multiplicityStep`. -/
@[expose] def ex53MultChildPairs (P_pairs : List (ℕ × ℕ)) (m : ℕ × ℕ) (gs : List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  (ex53ChildPairs P_pairs gs).filter fun a ↦ decide (a ≠ m)

theorem genusStep_singleton_ex53OfGaps (P_pairs : List (ℕ × ℕ)) {gs : List (ℕ × ℕ)}
    (hok : isEx53ValidGaps gs = true) (hgs3 : ∀ p ∈ gs, p.2 ≤ 3)
    (hsplit : (∀ p ∈ gs, p.2 ≠ 3) ∨ (∀ p ∈ gs, p.2 ≠ 2)) :
    genusStep exCone53 {v | (v 0, v 1) ∈ P_pairs} MonomialOrder.degLex {ex53OfGaps gs hok} =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ a ∈ ex53ChildPairs P_pairs gs,
          ∃ hok' : isEx53ValidGaps (a :: gs) = true, S = ex53OfGaps (a :: gs) hok'} := by
  ext S
  rw [mem_genusStep_iff]
  simp only [Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, hfb, hflt, rfl⟩
    have ha_msg : isEx53MsgPair gs (a 0, a 1) = true :=
      (mem_msg_ex53OfGaps_iff hok hgs3 hsplit).mp ha
    have hfb' : gs = [] ∨ pairDegLexLt (ex53DegLexMax gs) (a 0, a 1) = true :=
      (frobeniusWithBot_lt_vec2_iff hok (a 0, a 1)).mp (by simpa [← vec2_eta a] using hfb)
    have hflt' : isEx53ChildValid P_pairs gs (a 0, a 1) = true :=
      (genusChildFilter_ex53OfGaps_iff P_pairs hok (a 0, a 1)).mp
        (by simpa [← vec2_eta a] using hflt)
    have ha_box : (a 0, a 1) ∈ ex53Box5 := by
      simp only [isEx53MsgPair, Bool.and_eq_true, decide_eq_true_eq] at ha_msg
      exact mem_ex53Box5_iff.mpr ha_msg.1.1
    have ha_child : (a 0, a 1) ∈ ex53ChildPairs P_pairs gs := by
      simp only [ex53ChildPairs, List.mem_filter, Bool.and_eq_true]
      refine ⟨ha_box, ⟨ha_msg, ?_⟩, hflt'⟩
      cases gs with
      | nil => simp
      | cons p ps => simpa using hfb'.resolve_left (List.cons_ne_nil p ps)
    refine ⟨(a 0, a 1), ha_child, isEx53ValidGaps_cons_of_msg hok hgs3 hsplit ha_msg, ?_⟩
    have ha_msg' : vec2 (a 0) (a 1) ∈ msg (ex53OfGaps gs hok) := by
      simpa [← vec2_eta a] using ha
    have heq1 : eraseGenerator (ex53OfGaps gs hok) a ha =
        eraseGenerator (ex53OfGaps gs hok) (vec2 (a 0) (a 1)) ha_msg' := by
      apply SetLike.coe_injective
      ext v
      simp [← vec2_eta a]
    rw [heq1, eraseGenerator_ex53OfGaps_eq hok hgs3 hsplit ha_msg ha_msg']
  · rintro ⟨a, ha_child, hok', rfl⟩
    simp only [ex53ChildPairs, List.mem_filter, Bool.and_eq_true] at ha_child
    obtain ⟨_, ⟨ha_msg, hfb_b⟩, hflt_b⟩ := ha_child
    have ha_m : vec2 a.1 a.2 ∈ msg (ex53OfGaps gs hok) :=
      (mem_msg_ex53OfGaps_iff hok hgs3 hsplit).mpr (by simpa using ha_msg)
    have hfb_or : gs = [] ∨ pairDegLexLt (ex53DegLexMax gs) a = true := by
      cases gs with
      | nil => exact .inl rfl
      | cons p ps => exact .inr (by simpa using hfb_b)
    refine ⟨vec2 a.1 a.2, ha_m, (frobeniusWithBot_lt_vec2_iff hok a).mpr hfb_or,
      (genusChildFilter_ex53OfGaps_iff P_pairs hok a).mpr hflt_b, ?_⟩
    exact (eraseGenerator_ex53OfGaps_eq hok hgs3 hsplit ha_msg ha_m).symm

theorem multiplicityStep_singleton_ex53OfGaps (P_pairs : List (ℕ × ℕ)) (m : ℕ × ℕ)
    {gs : List (ℕ × ℕ)} (hok : isEx53ValidGaps gs = true) (hgs3 : ∀ p ∈ gs, p.2 ≤ 3)
    (hsplit : (∀ p ∈ gs, p.2 ≠ 3) ∨ (∀ p ∈ gs, p.2 ≠ 2)) :
    multiplicityStep exCone53 {v | (v 0, v 1) ∈ P_pairs} MonomialOrder.degLex
        (vec2 m.1 m.2) {ex53OfGaps gs hok} =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ a ∈ ex53MultChildPairs P_pairs m gs,
          ∃ hok' : isEx53ValidGaps (a :: gs) = true, S = ex53OfGaps (a :: gs) hok'} := by
  ext S
  rw [mem_multiplicityStep_iff]
  simp only [Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, hne, hfb, hflt, rfl⟩
    have hS_gen : eraseGenerator (ex53OfGaps gs hok) a ha ∈
        genusStep exCone53 {v | (v 0, v 1) ∈ P_pairs} MonomialOrder.degLex
          {ex53OfGaps gs hok} := by
      rw [mem_genusStep_iff]
      exact ⟨ex53OfGaps gs hok, rfl, a, ha, hfb, hflt, rfl⟩
    rw [genusStep_singleton_ex53OfGaps P_pairs hok hgs3 hsplit] at hS_gen
    obtain ⟨b, hb_ch, hok', hEq⟩ := hS_gen
    have hnot_in : vec2 b.1 b.2 ∉ eraseGenerator (ex53OfGaps gs hok) a ha := by
      rw [hEq, mem_ex53OfGaps_iff]
      intro ⟨_, hbad⟩
      simp only [vec2_zero, vec2_one] at hbad
      exact hbad List.mem_cons_self
    have hba : vec2 b.1 b.2 = a := by
      by_contra hne_ba
      apply hnot_in
      rw [mem_eraseGenerator_iff]
      have hb_msg : isEx53MsgPair gs b = true := by
        simp only [ex53ChildPairs, List.mem_filter, Bool.and_eq_true] at hb_ch
        exact hb_ch.2.1.1
      have hbm : vec2 b.1 b.2 ∈ ex53OfGaps gs hok :=
        (mem_msg_iff.mp ((mem_msg_ex53OfGaps_iff hok hgs3 hsplit).mpr (by simpa using hb_msg))).1
      exact ⟨hbm, hne_ba⟩
    have hbm_ne : b ≠ m := fun heq ↦ hne (hba ▸ heq ▸ rfl)
    refine ⟨b, ?_, hok', hEq⟩
    simp only [ex53MultChildPairs, List.mem_filter, decide_eq_true_eq]
    exact ⟨hb_ch, hbm_ne⟩
  · rintro ⟨a, ha_mch, hok', rfl⟩
    simp only [ex53MultChildPairs, List.mem_filter, decide_eq_true_eq] at ha_mch
    have hS_gen : ex53OfGaps (a :: gs) hok' ∈
        genusStep exCone53 {v | (v 0, v 1) ∈ P_pairs} MonomialOrder.degLex
          {ex53OfGaps gs hok} := by
      rw [genusStep_singleton_ex53OfGaps P_pairs hok hgs3 hsplit]
      exact ⟨a, ha_mch.1, hok', rfl⟩
    rw [mem_genusStep_iff] at hS_gen
    obtain ⟨T, hT, b, hb, hfb, hflt, hEq⟩ := hS_gen
    subst hT
    have hb_eq : b = vec2 a.1 a.2 := by
      by_contra hne_ba
      have hbm : vec2 a.1 a.2 ∈ eraseGenerator (ex53OfGaps gs hok) b hb := by
        rw [mem_eraseGenerator_iff]
        have ha_msg : isEx53MsgPair gs a = true := by
          simp only [ex53ChildPairs, List.mem_filter, Bool.and_eq_true] at ha_mch
          exact ha_mch.1.2.1.1
        exact ⟨(mem_msg_iff.mp ((mem_msg_ex53OfGaps_iff hok hgs3 hsplit).mpr
          (by simpa using ha_msg))).1, fun heq ↦ hne_ba heq.symm⟩
      rw [← hEq, mem_ex53OfGaps_iff] at hbm
      simp only [vec2_zero, vec2_one] at hbm
      exact hbm.2 List.mem_cons_self
    have hne_m : b ≠ vec2 m.1 m.2 := fun heq ↦ ha_mch.2 (by
      have := vec2_inj.mp (hb_eq.symm.trans heq)
      exact Prod.ext this.1 this.2)
    exact ⟨b, hb, hne_m, hfb, hflt, hEq⟩

theorem genusStep_iUnion_ex53 (P_pairs : List (ℕ × ℕ)) (L : List (List (ℕ × ℕ)))
    (hokL : ∀ gs ∈ L, isEx53ValidGaps gs = true)
    (h3L : ∀ gs ∈ L, ∀ p ∈ gs, p.2 ≤ 3)
    (hspL : ∀ gs ∈ L, (∀ p ∈ gs, p.2 ≠ 3) ∨ (∀ p ∈ gs, p.2 ≠ 2)) :
    genusStep exCone53 {v | (v 0, v 1) ∈ P_pairs} MonomialOrder.degLex
        {S : AddSubmonoid (Fin 2 →₀ ℕ) |
          ∃ gs ∈ L, ∃ hok : isEx53ValidGaps gs = true, S = ex53OfGaps gs hok} =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ gs ∈ L.flatMap (fun g ↦ (ex53ChildPairs P_pairs g).map fun a ↦ a :: g),
          ∃ hok : isEx53ValidGaps gs = true, S = ex53OfGaps gs hok} := by
  ext S
  rw [mem_genusStep_iff]
  simp only [Set.mem_ofPred_eq, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨T, ⟨gs, hgs, hok, rfl⟩, a, ha, hfb, hflt, rfl⟩
    have hS : eraseGenerator (ex53OfGaps gs hok) a ha ∈
        genusStep exCone53 {v | (v 0, v 1) ∈ P_pairs} MonomialOrder.degLex
          {ex53OfGaps gs hok} := by
      rw [mem_genusStep_iff]
      exact ⟨ex53OfGaps gs hok, rfl, a, ha, hfb, hflt, rfl⟩
    rw [genusStep_singleton_ex53OfGaps P_pairs hok (h3L gs hgs) (hspL gs hgs)] at hS
    obtain ⟨b, hb, hok', hEq⟩ := hS
    exact ⟨b :: gs, ⟨gs, hgs, b, hb, rfl⟩, hok', hEq⟩
  · rintro ⟨gs', ⟨gs, hgs, b, hb, rfl⟩, hok', rfl⟩
    have hS : ex53OfGaps (b :: gs) hok' ∈
        genusStep exCone53 {v | (v 0, v 1) ∈ P_pairs} MonomialOrder.degLex
          {ex53OfGaps gs (hokL gs hgs)} := by
      rw [genusStep_singleton_ex53OfGaps P_pairs (hokL gs hgs) (h3L gs hgs) (hspL gs hgs)]
      exact ⟨b, hb, hok', rfl⟩
    rw [mem_genusStep_iff] at hS
    obtain ⟨T, hT, a, ha, hfb, hflt, hEq⟩ := hS
    subst hT
    exact ⟨ex53OfGaps gs (hokL gs hgs), ⟨gs, hgs, hokL gs hgs, rfl⟩, a, ha, hfb, hflt, hEq⟩

theorem multiplicityStep_iUnion_ex53 (P_pairs : List (ℕ × ℕ)) (m : ℕ × ℕ)
    (L : List (List (ℕ × ℕ)))
    (hokL : ∀ gs ∈ L, isEx53ValidGaps gs = true)
    (h3L : ∀ gs ∈ L, ∀ p ∈ gs, p.2 ≤ 3)
    (hspL : ∀ gs ∈ L, (∀ p ∈ gs, p.2 ≠ 3) ∨ (∀ p ∈ gs, p.2 ≠ 2)) :
    multiplicityStep exCone53 {v | (v 0, v 1) ∈ P_pairs} MonomialOrder.degLex (vec2 m.1 m.2)
        {S : AddSubmonoid (Fin 2 →₀ ℕ) |
          ∃ gs ∈ L, ∃ hok : isEx53ValidGaps gs = true, S = ex53OfGaps gs hok} =
      {S : AddSubmonoid (Fin 2 →₀ ℕ) |
        ∃ gs ∈ L.flatMap (fun g ↦ (ex53MultChildPairs P_pairs m g).map fun a ↦ a :: g),
          ∃ hok : isEx53ValidGaps gs = true, S = ex53OfGaps gs hok} := by
  ext S
  rw [mem_multiplicityStep_iff]
  simp only [Set.mem_ofPred_eq, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨T, ⟨gs, hgs, hok, rfl⟩, a, ha, hne, hfb, hflt, rfl⟩
    have hS : eraseGenerator (ex53OfGaps gs hok) a ha ∈
        multiplicityStep exCone53 {v | (v 0, v 1) ∈ P_pairs} MonomialOrder.degLex (vec2 m.1 m.2)
          {ex53OfGaps gs hok} := by
      rw [mem_multiplicityStep_iff]
      exact ⟨ex53OfGaps gs hok, rfl, a, ha, hne, hfb, hflt, rfl⟩
    rw [multiplicityStep_singleton_ex53OfGaps P_pairs m hok (h3L gs hgs) (hspL gs hgs)] at hS
    obtain ⟨b, hb, hok', hEq⟩ := hS
    exact ⟨b :: gs, ⟨gs, hgs, b, hb, rfl⟩, hok', hEq⟩
  · rintro ⟨gs', ⟨gs, hgs, b, hb, rfl⟩, hok', rfl⟩
    have hS : ex53OfGaps (b :: gs) hok' ∈
        multiplicityStep exCone53 {v | (v 0, v 1) ∈ P_pairs} MonomialOrder.degLex (vec2 m.1 m.2)
          {ex53OfGaps gs (hokL gs hgs)} := by
      rw [multiplicityStep_singleton_ex53OfGaps P_pairs m (hokL gs hgs) (h3L gs hgs) (hspL gs hgs)]
      exact ⟨b, hb, hok', rfl⟩
    rw [mem_multiplicityStep_iff] at hS
    obtain ⟨T, hT, a, ha, hne, hfb, hflt, hEq⟩ := hS
    subst hT
    exact ⟨ex53OfGaps gs (hokL gs hgs), ⟨gs, hgs, hokL gs hgs, rfl⟩, a, ha, hne, hfb, hflt, hEq⟩

end Papers.arxiv_2510_13612
