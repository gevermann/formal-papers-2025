module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Isabel Cortez, Till Hauser, "A note on
   the structural stability of almost one-to-one maps", arXiv:2509.23015 (v1),
   https://arxiv.org/abs/2509.23015v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23015.HyperspaceMaps
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact

/-!
# Counterexamples and Non-Tautology Interval Witnesses

This module formalizes under standard Lean axioms the concrete counterexamples from Sections 1
and 4 of María Isabel Cortez and Till Hauser, *"A note on the structural stability of almost
one-to-one maps"* (`arXiv:2509.23015v1`):

1. **Alexandroff double-arrow space** (`DoubleArrow`, `doubleArrowProj`): an irreducible
   continuous surjection between compact Hausdorff spaces that is not almost one-to-one, witnessing
   that the metrizability assumption in `isIrreducibleMap_iff_isAlmostOneToOne` cannot be dropped.
2. **Clamping surjection** (`clampZero : [-1, 1] → [0, 1]`) and **singleton collapse**
   (`collapseToZero : [0, 1] → {0}`): witnessing that dense image of injectivity points is strictly
   weaker than being almost one-to-one, that left factors of open compositions need not be
   semi-open, and that the Vietoris hyperspace functor preserves failure of openness,
   semi-openness, irreducibility, and the almost one-to-one property.

## Main declarations

* `Papers.arxiv_2509_23015.DoubleArrow` and
  `Papers.arxiv_2509_23015.doubleArrowProj`: the compact Hausdorff double-arrow space and its
  natural projection onto `[0, 1]`.
* `Papers.arxiv_2509_23015.isIrreducibleMap_doubleArrowProj`,
  `Papers.arxiv_2509_23015.not_isAlmostOneToOne_doubleArrowProj`, and
  `Papers.arxiv_2509_23015.exists_irreducible_not_isAlmostOneToOne`: proof that `doubleArrowProj`
  is irreducible between compact Hausdorff spaces yet not almost one-to-one.
* `Papers.arxiv_2509_23015.clampZero`,
  `Papers.arxiv_2509_23015.dense_image_injectivityPoints_clampZero`,
  `Papers.arxiv_2509_23015.not_isSemiOpenMap_clampZero`, and
  `Papers.arxiv_2509_23015.not_isAlmostOneToOne_clampZero`: clamping map counterexample.
* `Papers.arxiv_2509_23015.collapseToZero`,
  `Papers.arxiv_2509_23015.example_clampZero_collapseToZero`, and
  `Papers.arxiv_2509_23015.example_nonemptyCompacts_map_clampZero`: left-decomposition and
  hyperspace non-tautology witnesses.

## Source correspondence

* Section 1 (`main.tex`, line 77): existence of an irreducible continuous surjection between compact
  Hausdorff spaces that is not almost one-to-one (`DoubleArrow`, `doubleArrowProj`,
  `exists_irreducible_not_isAlmostOneToOne`).
* Section 1 (`main.tex`, lines 79–81) and Section 4 (`Example 4.3`, `main.tex`, lines 323–327):
  `clampZero`, `collapseToZero`, `example_clampZero_collapseToZero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_23015

open scoped Topology

/-! ### Alexandroff Double-Arrow Space (Irreducible, Not Almost One-to-One) -/

section DoubleArrowCounterexample

/-- The Alexandroff double-arrow space `([0, 1] ×ₗ Bool) \ {(0, false), (1, true)}`, ordered
lexicographically and carrying the order topology. -/
@[ext]
structure DoubleArrow : Type where
  /-- Underlying coordinate in `[0, 1]`. -/
  coord : Set.Icc (0 : ℝ) 1
  /-- Branch indicator (`false` is the lower arrow, `true` is the upper arrow). -/
  side : Bool
  /-- Exclusion of the isolated bottom point `(0, false)`. -/
  not_bot : ¬ (coord = ⟨0, le_rfl, zero_le_one⟩ ∧ side = false)
  /-- Exclusion of the isolated top point `(1, true)`. -/
  not_top : ¬ (coord = ⟨1, zero_le_one, le_rfl⟩ ∧ side = true)

noncomputable instance : LinearOrder DoubleArrow where
  le p q := p.coord < q.coord ∨ (p.coord = q.coord ∧ p.side ≤ q.side)
  lt p q := p.coord < q.coord ∨ (p.coord = q.coord ∧ p.side < q.side)
  le_refl p := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with h₁ | ⟨h₁c, h₁s⟩
    · rcases hbc with h₂ | ⟨h₂c, _⟩
      · exact Or.inl (h₁.trans h₂)
      · exact Or.inl (h₂c ▸ h₁)
    · rcases hbc with h₂ | ⟨h₂c, h₂s⟩
      · exact Or.inl (h₁c.symm ▸ h₂)
      · exact Or.inr ⟨h₁c.trans h₂c, h₁s.trans h₂s⟩
  lt_iff_le_not_ge a b := by
    constructor
    · rintro (h | ⟨hc, hs⟩)
      · refine ⟨Or.inl h, fun hba ↦ ?_⟩
        rcases hba with h' | ⟨h'c, _⟩
        · exact h.asymm h'
        · exact h.ne' h'c
      · refine ⟨Or.inr ⟨hc, hs.le⟩, fun hba ↦ ?_⟩
        rcases hba with h' | ⟨h'c, h's⟩
        · exact h'.ne' hc
        · exact hs.not_ge h's
    · rintro ⟨h | ⟨hc, hs⟩, hnot⟩
      · exact Or.inl h
      · exact Or.inr ⟨hc, lt_of_le_not_ge hs fun hba ↦ hnot (Or.inr ⟨hc.symm, hba⟩)⟩
  le_antisymm a b hab hba := by
    rcases hab with h₁ | ⟨h₁c, h₁s⟩
    · rcases hba with h₂ | ⟨h₂c, _⟩
      · exact False.elim (h₁.asymm h₂)
      · exact False.elim (h₁.ne h₂c.symm)
    · rcases hba with h₂ | ⟨h₂c, h₂s⟩
      · exact False.elim (h₂.ne' h₁c)
      · exact DoubleArrow.ext h₁c (le_antisymm h₁s h₂s)
  le_total a b := by
    rcases lt_trichotomy a.coord b.coord with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.side b.side with hs | hs
      · exact Or.inl (Or.inr ⟨h, hs⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hs⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

private lemma doubleArrow_le_iff {p q : DoubleArrow} :
    p ≤ q ↔ p.coord < q.coord ∨ (p.coord = q.coord ∧ p.side ≤ q.side) := Iff.rfl

private lemma doubleArrow_lt_iff {p q : DoubleArrow} :
    p < q ↔ p.coord < q.coord ∨ (p.coord = q.coord ∧ p.side < q.side) := Iff.rfl

private def doubleArrowBot : DoubleArrow :=
  ⟨⟨0, le_rfl, zero_le_one⟩, true, fun h ↦ Bool.noConfusion h.2,
    fun h ↦ zero_ne_one (congrArg Subtype.val h.1)⟩

private def doubleArrowTop : DoubleArrow :=
  ⟨⟨1, zero_le_one, le_rfl⟩, false, fun h ↦ one_ne_zero (congrArg Subtype.val h.1),
    fun h ↦ Bool.noConfusion h.2⟩

private lemma doubleArrowBot_le (p : DoubleArrow) : doubleArrowBot ≤ p := by
  rw [doubleArrow_le_iff]
  rcases eq_or_lt_of_le p.coord.2.1 with h0 | h0
  · have hc : p.coord = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext h0.symm
    have hs : p.side = true := by
      cases hside : p.side
      · exact False.elim (p.not_bot ⟨hc, hside⟩)
      · rfl
    exact Or.inr ⟨hc.symm, by simp [doubleArrowBot, hs]⟩
  · exact Or.inl h0

private lemma le_doubleArrowTop (p : DoubleArrow) : p ≤ doubleArrowTop := by
  rw [doubleArrow_le_iff]
  rcases eq_or_lt_of_le p.coord.2.2 with h1 | h1
  · have hc : p.coord = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext h1
    have hs : p.side = false := by
      cases hside : p.side
      · rfl
      · exact False.elim (p.not_top ⟨hc, hside⟩)
    exact Or.inr ⟨hc, by simp [doubleArrowTop, hs]⟩
  · exact Or.inl h1

private noncomputable def doubleArrowSSup (S : Set DoubleArrow) : DoubleArrow := by
  classical
  exact if hS : S.Nonempty then
    let t : ℝ := sSup ((fun p : DoubleArrow ↦ (p.coord : ℝ)) '' S)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
      obtain ⟨p₀, hp₀⟩ := hS
      have hne : ((fun p : DoubleArrow ↦ (p.coord : ℝ)) '' S).Nonempty :=
        ⟨(p₀.coord : ℝ), p₀, hp₀, rfl⟩
      exact ⟨p₀.coord.2.1.trans (le_csSup ⟨1, by rintro _ ⟨p, _, rfl⟩; exact p.coord.2.2⟩
          ⟨p₀, hp₀, rfl⟩),
        csSup_le hne (by rintro _ ⟨p, _, rfl⟩; exact p.coord.2.2)⟩
    if ht0 : t = 0 then doubleArrowBot
    else if ht1 : t = 1 then doubleArrowTop
    else
      let c : Set.Icc (0 : ℝ) 1 := ⟨t, ht_mem⟩
      have htrue_ne : ¬ (c = ⟨0, le_rfl, zero_le_one⟩ ∧ true = false) :=
        fun h ↦ Bool.noConfusion h.2
      have htrue_nt : ¬ (c = ⟨1, zero_le_one, le_rfl⟩ ∧ true = true) :=
        fun h ↦ ht1 (congrArg Subtype.val h.1)
      let p_true : DoubleArrow := ⟨c, true, htrue_ne, htrue_nt⟩
      if p_true ∈ S then p_true
      else ⟨c, false, fun h ↦ ht0 (congrArg Subtype.val h.1), fun h ↦ Bool.noConfusion h.2⟩
  else doubleArrowBot

private lemma bool_lt_false_absurd {b : Bool} (h : b < false) : False := by
  cases b <;> exact absurd h (by decide)

private lemma bool_true_lt_absurd {b : Bool} (h : true < b) : False := by
  cases b <;> exact absurd h (by decide)

private lemma bool_lt_chain_absurd {a p b : Bool} (hap : a < p) (hpb : p < b) : False := by
  cases a <;> cases p <;> cases b <;>
    first | exact absurd hap (by decide) | exact absurd hpb (by decide)

private lemma isLUB_doubleArrowSSup (S : Set DoubleArrow) : IsLUB S (doubleArrowSSup S) := by
  classical
  dsimp only [doubleArrowSSup]
  split_ifs with hS ht0 ht1 hmem
  · refine ⟨fun p hp ↦ ?_, fun u _ ↦ doubleArrowBot_le u⟩
    have hbdd : BddAbove ((fun p : DoubleArrow ↦ (p.coord : ℝ)) '' S) :=
      ⟨1, by rintro _ ⟨q, _, rfl⟩; exact q.coord.2.2⟩
    have hp_le : (p.coord : ℝ) ≤ 0 := by linarith [le_csSup hbdd ⟨p, hp, rfl⟩]
    have hc : p.coord = ⟨0, le_rfl, zero_le_one⟩ :=
      Subtype.ext (le_antisymm hp_le p.coord.2.1)
    have hs : p.side = true := by
      cases hside : p.side
      · exact False.elim (p.not_bot ⟨hc, hside⟩)
      · rfl
    exact (DoubleArrow.ext hc hs : p = doubleArrowBot) ▸ le_rfl
  · refine ⟨fun p _ ↦ le_doubleArrowTop p, fun u hu ↦ ?_⟩
    set A : Set ℝ := (fun p : DoubleArrow ↦ (p.coord : ℝ)) '' S
    have hA_ne : A.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hS; exact ⟨(p₀.coord : ℝ), p₀, hp₀, rfl⟩
    have hu_ub : (u.coord : ℝ) ∈ upperBounds A := by
      rintro _ ⟨p, hp, rfl⟩
      exact (doubleArrow_le_iff.mp (hu hp)).elim le_of_lt (fun h ↦ h.1 ▸ le_rfl)
    have hu1 : (u.coord : ℝ) = 1 :=
      le_antisymm u.coord.2.2 (by linarith [csSup_le hA_ne hu_ub])
    have hc : u.coord = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext hu1
    have hs : u.side = false := by
      cases hside : u.side
      · rfl
      · exact False.elim (u.not_top ⟨hc, hside⟩)
    exact (DoubleArrow.ext hc hs : u = doubleArrowTop) ▸ le_rfl
  · refine ⟨fun p hp ↦ ?_, fun u hu ↦ hu hmem⟩
    have hbdd : BddAbove ((fun p : DoubleArrow ↦ (p.coord : ℝ)) '' S) :=
      ⟨1, by rintro _ ⟨q, _, rfl⟩; exact q.coord.2.2⟩
    have hp_le : (p.coord : ℝ) ≤ sSup ((fun p : DoubleArrow ↦ (p.coord : ℝ)) '' S) :=
      le_csSup hbdd ⟨p, hp, rfl⟩
    rw [doubleArrow_le_iff]
    rcases eq_or_lt_of_le hp_le with hpeq | hplt
    · exact Or.inr ⟨Subtype.ext hpeq, Bool.le_true p.side⟩
    · exact Or.inl hplt
  · set A : Set ℝ := (fun p : DoubleArrow ↦ (p.coord : ℝ)) '' S
    have hA_ne : A.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hS; exact ⟨(p₀.coord : ℝ), p₀, hp₀, rfl⟩
    have hA_bdd : BddAbove A := ⟨1, by rintro _ ⟨q, _, rfl⟩; exact q.coord.2.2⟩
    refine ⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩
    · have hp_le : (p.coord : ℝ) ≤ sSup A := le_csSup hA_bdd ⟨p, hp, rfl⟩
      rw [doubleArrow_le_iff]
      rcases eq_or_lt_of_le hp_le with hpeq | hplt
      · have hps : p.side = false := by
          cases hside : p.side
          · rfl
          · exfalso
            apply hmem
            convert hp using 1
            exact DoubleArrow.ext (Subtype.ext hpeq.symm) hside.symm
        exact Or.inr ⟨Subtype.ext hpeq, by rw [hps]⟩
      · exact Or.inl hplt
    · have hu_ub : (u.coord : ℝ) ∈ upperBounds A := by
        rintro _ ⟨p, hp, rfl⟩
        exact (doubleArrow_le_iff.mp (hu hp)).elim le_of_lt (fun h ↦ h.1 ▸ le_rfl)
      have ht_le : sSup A ≤ (u.coord : ℝ) := csSup_le hA_ne hu_ub
      rw [doubleArrow_le_iff]
      rcases eq_or_lt_of_le ht_le with hueq | hult
      · exact Or.inr ⟨Subtype.ext hueq, Bool.false_le u.side⟩
      · exact Or.inl hult
  · refine ⟨fun p hp ↦ False.elim (hS ⟨p, hp⟩), fun u _ ↦ doubleArrowBot_le u⟩

private noncomputable def doubleArrowSInf (S : Set DoubleArrow) : DoubleArrow := by
  classical
  exact if hS : S.Nonempty then
    let t : ℝ := sInf ((fun p : DoubleArrow ↦ (p.coord : ℝ)) '' S)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
      obtain ⟨p₀, hp₀⟩ := hS
      have hne : ((fun p : DoubleArrow ↦ (p.coord : ℝ)) '' S).Nonempty :=
        ⟨(p₀.coord : ℝ), p₀, hp₀, rfl⟩
      have hbdd : BddBelow ((fun p : DoubleArrow ↦ (p.coord : ℝ)) '' S) :=
        ⟨0, by rintro _ ⟨p, _, rfl⟩; exact p.coord.2.1⟩
      exact ⟨le_csInf hne (by rintro _ ⟨p, _, rfl⟩; exact p.coord.2.1),
        (csInf_le hbdd ⟨p₀, hp₀, rfl⟩).trans p₀.coord.2.2⟩
    if ht1 : t = 1 then doubleArrowTop
    else if ht0 : t = 0 then doubleArrowBot
    else
      let c : Set.Icc (0 : ℝ) 1 := ⟨t, ht_mem⟩
      have hfalse_nb : ¬ (c = ⟨0, le_rfl, zero_le_one⟩ ∧ false = false) :=
        fun h ↦ ht0 (congrArg Subtype.val h.1)
      have hfalse_nt : ¬ (c = ⟨1, zero_le_one, le_rfl⟩ ∧ false = true) :=
        fun h ↦ Bool.noConfusion h.2
      let p_false : DoubleArrow := ⟨c, false, hfalse_nb, hfalse_nt⟩
      if p_false ∈ S then p_false
      else ⟨c, true, fun h ↦ Bool.noConfusion h.2, fun h ↦ ht1 (congrArg Subtype.val h.1)⟩
  else doubleArrowTop

private lemma isGLB_doubleArrowSInf (S : Set DoubleArrow) : IsGLB S (doubleArrowSInf S) := by
  classical
  dsimp only [doubleArrowSInf]
  split_ifs with hS ht1 ht0 hmem
  · refine ⟨fun p hp ↦ ?_, fun l _ ↦ le_doubleArrowTop l⟩
    have hbdd : BddBelow ((fun p : DoubleArrow ↦ (p.coord : ℝ)) '' S) :=
      ⟨0, by rintro _ ⟨q, _, rfl⟩; exact q.coord.2.1⟩
    have hp_ge : 1 ≤ (p.coord : ℝ) := by linarith [csInf_le hbdd ⟨p, hp, rfl⟩]
    have hc : p.coord = ⟨1, zero_le_one, le_rfl⟩ :=
      Subtype.ext (le_antisymm p.coord.2.2 hp_ge)
    have hs : p.side = false := by
      cases hside : p.side
      · rfl
      · exact False.elim (p.not_top ⟨hc, hside⟩)
    exact (DoubleArrow.ext hc hs : p = doubleArrowTop) ▸ le_rfl
  · refine ⟨fun _ _ ↦ doubleArrowBot_le _, fun l hl ↦ ?_⟩
    set A : Set ℝ := (fun p : DoubleArrow ↦ (p.coord : ℝ)) '' S
    have hA_ne : A.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hS; exact ⟨(p₀.coord : ℝ), p₀, hp₀, rfl⟩
    have hl_lb : (l.coord : ℝ) ∈ lowerBounds A := by
      rintro _ ⟨p, hp, rfl⟩
      exact (doubleArrow_le_iff.mp (hl hp)).elim le_of_lt (fun h ↦ h.1 ▸ le_rfl)
    have hl0 : (l.coord : ℝ) = 0 :=
      le_antisymm (by linarith [le_csInf hA_ne hl_lb]) l.coord.2.1
    have hc : l.coord = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hl0
    have hs : l.side = true := by
      cases hside : l.side
      · exact False.elim (l.not_bot ⟨hc, hside⟩)
      · rfl
    exact (DoubleArrow.ext hc hs : l = doubleArrowBot) ▸ le_rfl
  · refine ⟨fun p hp ↦ ?_, fun l hl ↦ hl hmem⟩
    have hbdd : BddBelow ((fun p : DoubleArrow ↦ (p.coord : ℝ)) '' S) :=
      ⟨0, by rintro _ ⟨q, _, rfl⟩; exact q.coord.2.1⟩
    have hp_ge : sInf ((fun p : DoubleArrow ↦ (p.coord : ℝ)) '' S) ≤ (p.coord : ℝ) :=
      csInf_le hbdd ⟨p, hp, rfl⟩
    rw [doubleArrow_le_iff]
    rcases eq_or_lt_of_le hp_ge with hpeq | hplt
    · exact Or.inr ⟨Subtype.ext hpeq, Bool.false_le p.side⟩
    · exact Or.inl hplt
  · set A : Set ℝ := (fun p : DoubleArrow ↦ (p.coord : ℝ)) '' S
    have hA_ne : A.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hS; exact ⟨(p₀.coord : ℝ), p₀, hp₀, rfl⟩
    have hA_bdd : BddBelow A := ⟨0, by rintro _ ⟨q, _, rfl⟩; exact q.coord.2.1⟩
    refine ⟨fun p hp ↦ ?_, fun l hl ↦ ?_⟩
    · have hp_ge : sInf A ≤ (p.coord : ℝ) := csInf_le hA_bdd ⟨p, hp, rfl⟩
      rw [doubleArrow_le_iff]
      rcases eq_or_lt_of_le hp_ge with hpeq | hplt
      · have hps : p.side = true := by
          cases hside : p.side
          · exfalso
            apply hmem
            convert hp using 1
            exact DoubleArrow.ext (Subtype.ext hpeq) hside.symm
          · rfl
        exact Or.inr ⟨Subtype.ext hpeq, by rw [hps]⟩
      · exact Or.inl hplt
    · have hl_lb : (l.coord : ℝ) ∈ lowerBounds A := by
        rintro _ ⟨p, hp, rfl⟩
        exact (doubleArrow_le_iff.mp (hl hp)).elim le_of_lt (fun h ↦ h.1 ▸ le_rfl)
      have hl_le : (l.coord : ℝ) ≤ sInf A := le_csInf hA_ne hl_lb
      rw [doubleArrow_le_iff]
      rcases eq_or_lt_of_le hl_le with hleq | hllt
      · exact Or.inr ⟨Subtype.ext hleq, Bool.le_true l.side⟩
      · exact Or.inl hllt
  · refine ⟨fun p hp ↦ False.elim (hS ⟨p, hp⟩), fun l _ ↦ le_doubleArrowTop l⟩

@[no_expose]
noncomputable instance : CompleteLattice DoubleArrow :=
  { LinearOrder.toLattice with
    top := doubleArrowTop
    bot := doubleArrowBot
    le_top := le_doubleArrowTop
    bot_le := doubleArrowBot_le
    sSup := doubleArrowSSup
    sInf := doubleArrowSInf
    isLUB_sSup := isLUB_doubleArrowSSup
    isGLB_sInf := isGLB_doubleArrowSInf }

@[no_expose]
noncomputable instance : CompleteLinearOrder DoubleArrow :=
  { (inferInstance : CompleteLattice DoubleArrow),
    (inferInstance : LinearOrder DoubleArrow),
    @LinearOrder.toBiheytingAlgebra DoubleArrow _
      (inferInstance : CompleteLattice DoubleArrow).toBoundedOrder with }

noncomputable instance : TopologicalSpace DoubleArrow := Preorder.topology DoubleArrow
instance : OrderTopology DoubleArrow := ⟨rfl⟩
noncomputable instance : CompactSpace DoubleArrow := compactSpace_of_completeLinearOrder

private lemma coe_bot_doubleArrow : ((⊥ : DoubleArrow).coord : ℝ) = 0 := rfl
private lemma coe_top_doubleArrow : ((⊤ : DoubleArrow).coord : ℝ) = 1 := rfl
private lemma side_bot_doubleArrow : (⊥ : DoubleArrow).side = true := rfl
private lemma side_top_doubleArrow : (⊤ : DoubleArrow).side = false := rfl

instance : Nontrivial DoubleArrow :=
  ⟨⟨⊥, ⊤, fun h ↦ by
    have hval := congrArg (fun p : DoubleArrow ↦ (p.coord : ℝ)) h
    rw [coe_bot_doubleArrow, coe_top_doubleArrow] at hval
    exact zero_ne_one hval⟩⟩

/-- The canonical projection `DoubleArrow → [0, 1]` forgetting the branch indicator. -/
def doubleArrowProj (p : DoubleArrow) : Set.Icc (0 : ℝ) 1 :=
  p.coord

/-- Definitional unfolding of `doubleArrowProj`. -/
theorem doubleArrowProj_def (p : DoubleArrow) : doubleArrowProj p = p.coord := rfl

@[simp, grind =]
theorem coe_doubleArrowProj (p : DoubleArrow) : (doubleArrowProj p : ℝ) = p.coord := rfl

/-- The projection `doubleArrowProj : DoubleArrow → [0, 1]` is continuous. -/
theorem continuous_doubleArrowProj : Continuous doubleArrowProj := by
  rw [OrderTopology.continuous_iff]
  intro a
  refine ⟨?_, ?_⟩
  · by_cases ha1 : a = ⟨1, zero_le_one, le_rfl⟩
    · subst ha1
      have hemp : doubleArrowProj ⁻¹' Set.Ioi ⟨1, zero_le_one, le_rfl⟩ = ∅ := by
        ext p
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_lt]
        exact p.coord.2.2
      rw [hemp]
      exact isOpen_empty
    · let q₀ : DoubleArrow :=
        ⟨a, true, fun h ↦ Bool.noConfusion h.2, fun h ↦ ha1 h.1⟩
      have heq : doubleArrowProj ⁻¹' Set.Ioi a = Set.Ioi q₀ := by
        ext p
        simp only [Set.mem_preimage, Set.mem_Ioi, doubleArrowProj_def, doubleArrow_lt_iff, q₀]
        constructor
        · intro h
          exact Or.inl h
        · rintro (h | ⟨_, hs⟩)
          · exact h
          · exact False.elim (bool_true_lt_absurd hs)
      rw [heq]
      exact isOpen_Ioi
  · by_cases hb0 : a = ⟨0, le_rfl, zero_le_one⟩
    · subst hb0
      have hemp : doubleArrowProj ⁻¹' Set.Iio ⟨0, le_rfl, zero_le_one⟩ = ∅ := by
        ext p
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
        exact p.coord.2.1
      rw [hemp]
      exact isOpen_empty
    · let q₀ : DoubleArrow :=
        ⟨a, false, fun h ↦ hb0 h.1, fun h ↦ Bool.noConfusion h.2⟩
      have heq : doubleArrowProj ⁻¹' Set.Iio a = Set.Iio q₀ := by
        ext p
        simp only [Set.mem_preimage, Set.mem_Iio, doubleArrowProj_def, doubleArrow_lt_iff, q₀]
        constructor
        · intro h
          exact Or.inl h
        · rintro (h | ⟨_, hs⟩)
          · exact h
          · exact False.elim (bool_lt_false_absurd hs)
      rw [heq]
      exact isOpen_Iio

/-- The projection `doubleArrowProj : DoubleArrow → [0, 1]` is surjective. -/
theorem surjective_doubleArrowProj : Function.Surjective doubleArrowProj := by
  intro t
  by_cases ht0 : t = ⟨0, le_rfl, zero_le_one⟩
  · subst ht0
    exact ⟨⊥, Subtype.ext coe_bot_doubleArrow⟩
  · exact ⟨⟨t, false, fun h ↦ ht0 h.1, fun h ↦ Bool.noConfusion h.2⟩, rfl⟩

/-- The projection `doubleArrowProj : DoubleArrow → [0, 1]` is an irreducible continuous
surjection between compact Hausdorff spaces. -/
theorem isIrreducibleMap_doubleArrowProj :
    TopologicalSpace.IsIrreducibleMap doubleArrowProj := by
  rw [isIrreducibleMap_iff_exists_fiber_subset
    continuous_doubleArrowProj surjective_doubleArrowProj]
  intro U hUo ⟨p, hpU⟩
  have hmem_nhds : U ∈ 𝓝 p := hUo.mem_nhds hpU
  have exists_fiber_in_Ioo : ∀ (a b : DoubleArrow), a < p → p < b → Set.Ioo a b ⊆ U →
      ∃ y : Set.Icc (0 : ℝ) 1, doubleArrowProj ⁻¹' {y} ⊆ U := by
    intro a b hap hpb hsub
    have hlt_ab : (a.coord : ℝ) < (b.coord : ℝ) := by
      rcases doubleArrow_lt_iff.mp hap with ha | ⟨hac, has⟩
      · exact ha.trans_le ((doubleArrow_lt_iff.mp hpb).elim le_of_lt (fun h ↦ h.1 ▸ le_rfl))
      · rcases doubleArrow_lt_iff.mp hpb with hb | ⟨_, hbs⟩
        · exact hac.symm ▸ hb
        · exact False.elim (bool_lt_chain_absurd has hbs)
    let r : ℝ := ((a.coord : ℝ) + (b.coord : ℝ)) / 2
    have har : (a.coord : ℝ) < r := by dsimp only [r]; linarith
    have hrb : r < (b.coord : ℝ) := by dsimp only [r]; linarith
    have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨a.coord.2.1.trans har.le, hrb.le.trans b.coord.2.2⟩
    refine ⟨⟨r, hr_mem⟩, fun q (hq : q.coord = ⟨r, hr_mem⟩) ↦ hsub ⟨?_, ?_⟩⟩
    · exact doubleArrow_lt_iff.mpr
        (Or.inl (by change (a.coord : ℝ) < q.coord; rw [hq]; exact har))
    · exact doubleArrow_lt_iff.mpr
        (Or.inl (by change (q.coord : ℝ) < b.coord; rw [hq]; exact hrb))
  by_cases hp_bot : p = ⊥
  · subst hp_bot
    obtain ⟨b, hpb, hsub⟩ := nhds_bot_basis.mem_iff.mp hmem_nhds
    have hbot_lt_b := doubleArrow_lt_iff.mp hpb
    have hb_pos : (0 : ℝ) < b.coord := by
      rcases hbot_lt_b with h | ⟨_, hs⟩
      · exact h
      · rw [side_bot_doubleArrow] at hs
        exact False.elim (bool_true_lt_absurd hs)
    let r : ℝ := (b.coord : ℝ) / 2
    have hr_pos : 0 < r := by positivity
    have hrb : r < b.coord := by dsimp only [r]; linarith
    have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr_pos.le, hrb.le.trans b.coord.2.2⟩
    refine ⟨⟨r, hr_mem⟩, fun q (hq : q.coord = ⟨r, hr_mem⟩) ↦ hsub ?_⟩
    exact doubleArrow_lt_iff.mpr (Or.inl (by change (q.coord : ℝ) < b.coord; rw [hq]; exact hrb))
  · by_cases hp_top : p = ⊤
    · subst hp_top
      obtain ⟨a, hap, hsub⟩ := nhds_top_basis.mem_iff.mp hmem_nhds
      have ha_lt_1 : (a.coord : ℝ) < 1 := by
        rcases doubleArrow_lt_iff.mp hap with h | ⟨_, hs⟩
        · exact h
        · rw [side_top_doubleArrow] at hs
          exact False.elim (bool_lt_false_absurd hs)
      let r : ℝ := ((a.coord : ℝ) + 1) / 2
      have har : (a.coord : ℝ) < r := by dsimp only [r]; linarith
      have hr1 : r < 1 := by dsimp only [r]; linarith
      have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨a.coord.2.1.trans har.le, hr1.le⟩
      refine ⟨⟨r, hr_mem⟩, fun q (hq : q.coord = ⟨r, hr_mem⟩) ↦ hsub ?_⟩
      exact doubleArrow_lt_iff.mpr (Or.inl (by change (a.coord : ℝ) < q.coord; rw [hq]; exact har))
    · have hp_gt_bot : (⊥ : DoubleArrow) < p := bot_lt_iff_ne_bot.mpr hp_bot
      have hp_lt_top : p < (⊤ : DoubleArrow) := lt_top_iff_ne_top.mpr hp_top
      obtain ⟨⟨a, b⟩, ⟨hap, hpb⟩, hsub⟩ :=
        (nhds_basis_Ioo' ⟨⊥, hp_gt_bot⟩ ⟨⊤, hp_lt_top⟩).mem_iff.mp hmem_nhds
      exact exists_fiber_in_Ioo a b hap hpb hsub

/-- Every injectivity point of `doubleArrowProj` lies over `0` or `1`, so `doubleArrowProj` is not
almost one-to-one. -/
theorem not_isAlmostOneToOne_doubleArrowProj : ¬ IsAlmostOneToOne doubleArrowProj := by
  intro halm
  let a : DoubleArrow := ⟨⟨1 / 4, by norm_num, by norm_num⟩, true,
    fun h ↦ Bool.noConfusion h.2, fun h ↦ by have := congrArg Subtype.val h.1; norm_num at this⟩
  let b : DoubleArrow := ⟨⟨3 / 4, by norm_num, by norm_num⟩, false,
    fun h ↦ by have := congrArg Subtype.val h.1; norm_num at this, fun h ↦ Bool.noConfusion h.2⟩
  let m : DoubleArrow := ⟨⟨1 / 2, by norm_num, by norm_num⟩, false,
    fun h ↦ by have := congrArg Subtype.val h.1; norm_num at this, fun h ↦ Bool.noConfusion h.2⟩
  have hUm : m ∈ Set.Ioo a b :=
    ⟨doubleArrow_lt_iff.mpr (Or.inl (by change (1 / 4 : ℝ) < 1 / 2; norm_num)),
      doubleArrow_lt_iff.mpr (Or.inl (by change (1 / 2 : ℝ) < 3 / 4; norm_num))⟩
  obtain ⟨q, hqU, hq_inj⟩ :=
    dense_iff_inter_open.mp halm.dense_injectivityPoints (Set.Ioo a b) isOpen_Ioo ⟨m, hUm⟩
  have hqa : (1 / 4 : ℝ) < q.coord := by
    rcases doubleArrow_lt_iff.mp hqU.1 with h | ⟨_, hs⟩
    · exact h
    · exact False.elim (bool_true_lt_absurd hs)
  have hqb : (q.coord : ℝ) < 3 / 4 := by
    rcases doubleArrow_lt_iff.mp hqU.2 with h | ⟨_, hs⟩
    · exact h
    · exact False.elim (bool_lt_false_absurd hs)
  let q' : DoubleArrow := ⟨q.coord, !q.side,
    fun h ↦ by have := congrArg Subtype.val h.1; linarith,
    fun h ↦ by have := congrArg Subtype.val h.1; linarith⟩
  have hqq' : q' = q := (mem_injectivityPoints_iff_forall_eq.mp hq_inj) q' rfl
  have hs_eq : (!q.side) = q.side := congrArg DoubleArrow.side hqq'
  cases h : q.side <;> simp [h] at hs_eq

/-- Existence of an irreducible continuous surjection between compact Hausdorff spaces that is not
almost one-to-one (`[Ell69, Example 5.29]`). -/
theorem exists_irreducible_not_isAlmostOneToOne :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y) (π : X → Y),
      TopologicalSpace.IsIrreducibleMap π ∧ ¬ IsAlmostOneToOne π :=
  ⟨DoubleArrow, Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, doubleArrowProj,
    isIrreducibleMap_doubleArrowProj, not_isAlmostOneToOne_doubleArrowProj⟩

end DoubleArrowCounterexample

/-! ### Clamping Map and Counterexample to Left Open/Semi-Open Decomposition -/

section ClampCounterexample

/-- The clamping surjection `[-1, 1] → [0, 1]` sending `[-1, 0]` to `0` and acting as the identity
on `[0, 1]`. -/
def clampZero (x : Set.Icc (-1 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨max (x : ℝ) 0, le_max_right _ _, max_le x.2.2 zero_le_one⟩

/-- Definitional unfolding of `clampZero`. -/
theorem clampZero_def (x : Set.Icc (-1 : ℝ) 1) :
    clampZero x = ⟨max (x : ℝ) 0, le_max_right _ _, max_le x.2.2 zero_le_one⟩ :=
  rfl

@[simp, grind =]
theorem coe_clampZero (x : Set.Icc (-1 : ℝ) 1) : (clampZero x : ℝ) = max (x : ℝ) 0 :=
  rfl

/-- `clampZero` sends every nonpositive point of `[-1, 1]` to `0`. -/
theorem clampZero_of_nonpos {x : Set.Icc (-1 : ℝ) 1} (hx : (x : ℝ) ≤ 0) :
    clampZero x = ⟨0, le_rfl, zero_le_one⟩ :=
  Subtype.ext (max_eq_right hx)

/-- `clampZero` acts as the identity on `[0, 1] ⊆ [-1, 1]`. -/
theorem coe_clampZero_of_nonneg {x : Set.Icc (-1 : ℝ) 1} (hx : 0 ≤ (x : ℝ)) :
    (clampZero x : ℝ) = x :=
  max_eq_left hx

/-- `clampZero` is continuous. -/
theorem continuous_clampZero : Continuous clampZero :=
  (continuous_subtype_val.max continuous_const).subtype_mk _

/-- `clampZero` is surjective. -/
theorem surjective_clampZero : Function.Surjective clampZero := by
  intro y
  refine ⟨⟨(y : ℝ), by linarith [y.2.1], y.2.2⟩, ?_⟩
  exact Subtype.ext (max_eq_left y.2.1)

/-- The injectivity points of `clampZero` are precisely `(0, 1] ⊆ [-1, 1]`. -/
theorem injectivityPoints_clampZero :
    injectivityPoints clampZero = {x : Set.Icc (-1 : ℝ) 1 | 0 < (x : ℝ)} := by
  ext x
  simp only [mem_injectivityPoints_iff_forall_eq, Set.mem_ofPred, Subtype.ext_iff, coe_clampZero]
  refine ⟨fun hx ↦ ?_, fun hx x' hx' ↦ ?_⟩
  · by_contra hle
    push Not at hle
    have h0 : max (0 : ℝ) 0 = max (x : ℝ) 0 := by simp [max_eq_right hle]
    have hm1 : max (-1 : ℝ) 0 = max (x : ℝ) 0 := by
      rw [max_eq_right hle, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    have hx0 : (0 : ℝ) = x := hx ⟨0, by norm_num, by norm_num⟩ h0
    have hxm1 : (-1 : ℝ) = x := hx ⟨-1, by norm_num, by norm_num⟩ hm1
    linarith
  · have hx_max : max (x : ℝ) 0 = x := max_eq_left hx.le
    rw [hx_max] at hx'
    have hx'_pos : 0 < (x' : ℝ) := by
      by_contra hle
      push Not at hle
      rw [max_eq_right hle] at hx'
      linarith
    rwa [max_eq_left hx'_pos.le] at hx'

/-- The image of the injectivity points of `clampZero` is dense in `[0, 1]`, even though
`clampZero` is not almost one-to-one. -/
theorem dense_image_injectivityPoints_clampZero :
    Dense (clampZero '' injectivityPoints clampZero) := by
  rw [injectivityPoints_clampZero, Metric.dense_iff]
  intro y r hr
  by_cases hy : 0 < (y : ℝ)
  · refine ⟨y, Metric.mem_ball_self hr, ⟨(y : ℝ), by linarith [y.2.1], y.2.2⟩, hy, ?_⟩
    exact Subtype.ext (max_eq_left hy.le)
  · have hy0 : (y : ℝ) = 0 := le_antisymm (not_lt.mp hy) y.2.1
    let t : ℝ := min (r / 2) 1
    have ht_pos : 0 < t := by positivity
    have ht_le_one : t ≤ 1 := min_le_right _ _
    let x : Set.Icc (-1 : ℝ) 1 := ⟨t, by linarith, ht_le_one⟩
    refine ⟨clampZero x, ?_, x, ht_pos, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, coe_clampZero, max_eq_left ht_pos.le, hy0,
      sub_zero, abs_of_pos ht_pos]
    have ht_half : t ≤ r / 2 := min_le_left _ _
    linarith

/-- `clampZero` is not semi-open: the nonempty open subset `[-1, 0)` maps to `{0}`, which has empty
interior in `[0, 1]`. -/
theorem not_isSemiOpenMap_clampZero : ¬ IsSemiOpenMap clampZero := by
  intro hsemi
  let U : Set (Set.Icc (-1 : ℝ) 1) := {x | (x : ℝ) < 0}
  have hUo : IsOpen U := isOpen_lt continuous_subtype_val continuous_const
  have hUne : U.Nonempty := ⟨⟨-1, by norm_num, by norm_num⟩, by change (-1 : ℝ) < 0; norm_num⟩
  obtain ⟨y, hy⟩ := hsemi U hUo hUne
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have himg : clampZero '' U ⊆ {z₀} := by
    rintro _ ⟨x, hxU, rfl⟩
    exact Set.mem_singleton_iff.mpr (clampZero_of_nonpos (le_of_lt hxU))
  have hy_mem : y ∈ interior {z₀} := interior_mono himg hy
  have hy_eq : y = z₀ := Set.mem_singleton_iff.mp (interior_subset hy_mem)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_mem)
  let t : ℝ := min (r / 2) 1
  have ht_pos : 0 < t := by positivity
  let z : Set.Icc (0 : ℝ) 1 := ⟨t, ht_pos.le, min_le_right _ _⟩
  have hz_ball : z ∈ Metric.ball y r := by
    rw [Metric.mem_ball, hy_eq, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    have ht_half : t ≤ r / 2 := min_le_left _ _
    linarith
  have hz_eq : (z : ℝ) = 0 := congr_arg Subtype.val (Set.mem_singleton_iff.mp (hball hz_ball))
  exact ht_pos.ne' hz_eq

/-- `clampZero` is not an open map. -/
theorem not_isOpenMap_clampZero : ¬ IsOpenMap clampZero :=
  fun h ↦ not_isSemiOpenMap_clampZero (isSemiOpenMap_of_isOpenMap h)

/-- `clampZero` is not an irreducible map. -/
theorem not_isIrreducibleMap_clampZero : ¬ TopologicalSpace.IsIrreducibleMap clampZero :=
  fun h ↦ not_isSemiOpenMap_clampZero (isSemiOpenMap_of_isIrreducibleMap h)

/-- `clampZero` is not almost one-to-one. -/
theorem not_isAlmostOneToOne_clampZero : ¬ IsAlmostOneToOne clampZero :=
  fun h ↦ not_isIrreducibleMap_clampZero h.isIrreducibleMap

/-- The unique surjection `[0, 1] → {0}` collapsing `[0, 1]` to `{0}`. -/
def collapseToZero (_ : Set.Icc (0 : ℝ) 1) : ({(0 : ℝ)} : Set ℝ) :=
  ⟨0, rfl⟩

/-- Definitional unfolding of `collapseToZero`. -/
theorem collapseToZero_def (y : Set.Icc (0 : ℝ) 1) :
    collapseToZero y = ⟨0, rfl⟩ :=
  rfl

@[simp, grind =]
theorem coe_collapseToZero (y : Set.Icc (0 : ℝ) 1) : (collapseToZero y : ℝ) = 0 :=
  rfl

/-- `collapseToZero` is continuous. -/
theorem continuous_collapseToZero : Continuous collapseToZero :=
  continuous_const

/-- `collapseToZero` is surjective. -/
theorem surjective_collapseToZero : Function.Surjective collapseToZero :=
  fun z ↦ ⟨⟨0, le_rfl, zero_le_one⟩, Subtype.ext z.2.symm⟩

private lemma isOpenMap_to_singleton_zero {X : Type*} [TopologicalSpace X]
    (f : X → ({(0 : ℝ)} : Set ℝ)) : IsOpenMap f := by
  intro U _
  exact isOpen_discrete (f '' U)

/-- `collapseToZero` is an open map. -/
theorem isOpenMap_collapseToZero : IsOpenMap collapseToZero :=
  isOpenMap_to_singleton_zero collapseToZero

/-- The composite `collapseToZero ∘ clampZero : [-1, 1] → {0}` is an open map even though the
first factor `clampZero` is not even semi-open. -/
theorem isOpenMap_collapseToZero_comp_clampZero : IsOpenMap (collapseToZero ∘ clampZero) :=
  isOpenMap_to_singleton_zero (collapseToZero ∘ clampZero)

/-- Packaging of the clamping counterexample: `clampZero : [-1, 1] → [0, 1]` is a continuous
surjection whose injectivity points have dense image in `[0, 1]`, yet `clampZero` is neither
semi-open nor almost one-to-one, while its composition with the open surjection
`collapseToZero : [0, 1] → {0}` is open. -/
theorem example_clampZero_collapseToZero :
    Continuous clampZero ∧ Function.Surjective clampZero ∧
      Dense (clampZero '' injectivityPoints clampZero) ∧
      ¬ IsSemiOpenMap clampZero ∧ ¬ IsAlmostOneToOne clampZero ∧
      Continuous collapseToZero ∧ Function.Surjective collapseToZero ∧
      IsOpenMap collapseToZero ∧ IsOpenMap (collapseToZero ∘ clampZero) :=
  ⟨continuous_clampZero, surjective_clampZero, dense_image_injectivityPoints_clampZero,
    not_isSemiOpenMap_clampZero, not_isAlmostOneToOne_clampZero,
    continuous_collapseToZero, surjective_collapseToZero,
    isOpenMap_collapseToZero, isOpenMap_collapseToZero_comp_clampZero⟩

/-- Non-tautology witness via the clamping surjection `clampZero : [-1, 1] → [0, 1]`: its induced
Vietoris hyperspace map is a continuous surjection between nontrivial compact metrizable spaces
that is neither open, semi-open, irreducible, nor almost one-to-one. -/
theorem example_nonemptyCompacts_map_clampZero :
    Continuous (TopologicalSpace.NonemptyCompacts.map clampZero continuous_clampZero) ∧
      Function.Surjective (TopologicalSpace.NonemptyCompacts.map clampZero continuous_clampZero) ∧
      ¬ IsOpenMap (TopologicalSpace.NonemptyCompacts.map clampZero continuous_clampZero) ∧
      ¬ IsSemiOpenMap (TopologicalSpace.NonemptyCompacts.map clampZero continuous_clampZero) ∧
      ¬ TopologicalSpace.IsIrreducibleMap
          (TopologicalSpace.NonemptyCompacts.map clampZero continuous_clampZero) ∧
      ¬ IsAlmostOneToOne (TopologicalSpace.NonemptyCompacts.map clampZero continuous_clampZero) :=
  ⟨continuous_clampZero.nonemptyCompacts_map,
    surjective_nonemptyCompacts_map continuous_clampZero surjective_clampZero,
    fun h ↦ not_isOpenMap_clampZero (isOpenMap_of_nonemptyCompacts_map continuous_clampZero h),
    fun h ↦ not_isSemiOpenMap_clampZero
      (isSemiOpenMap_of_nonemptyCompacts_map continuous_clampZero h),
    fun h ↦ not_isIrreducibleMap_clampZero
      ((isIrreducibleMap_nonemptyCompacts_map_iff continuous_clampZero).mp h),
    fun h ↦ not_isAlmostOneToOne_clampZero
      ((isAlmostOneToOne_nonemptyCompacts_map_iff_of_metrizable continuous_clampZero).mp h)⟩

end ClampCounterexample

end Papers.arxiv_2509_23015
