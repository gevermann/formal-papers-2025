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

public import PaperLib.Combinatorics.Digraph.RootedForest
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Papers.arxiv_2510_13612.PSemigroups

import PaperLib.Combinatorics.Digraph.InTree

/-!
# Monomial-Order Invariants, Ordinary Semigroups, and Parent-Rank Trees

This module formalizes the monomial-order invariants of $\mathcal{C}$-semigroups from
Sections 1–5 of J. I. Farrán, J. C. Rosales, R. Tapia-Ramos, and A. Vigneron-Tenorio,
*On some affine semigroups characterized by a finite-state automata* (`arXiv:2510.13612v1`),
together with a general parent-rank rooted-tree criterion on `Digraph`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13612.frobeniusWithBot`, `Papers.arxiv_2510_13612.frobeniusElem`,
  `Papers.arxiv_2510_13612.frobeniusIntVec`, `Papers.arxiv_2510_13612.insertFrobenius`:
  the Frobenius element $\mathrm{Fb}(S)$ with respect to a monomial order on $\mathbb{N}^d$,
  its $(-1, \dots, -1)$ sentinel representation when $\mathcal{H}(S) = \emptyset$, special-gap
  membership $\mathrm{Fb}(S) \in \mathrm{SG}(S)$, and generator-deletion / gap-insertion laws.
- `Papers.arxiv_2510_13612.multiplicity`, `Papers.arxiv_2510_13612.eraseMultiplicity`:
  the multiplicity $\mathrm{m}(S) = \min_\preceq(S \setminus \{0\}) = \min_\preceq(\mathrm{msg}(S))$
  and its deletion/insertion calculus.
- `Papers.arxiv_2510_13612.smallElements`, `Papers.arxiv_2510_13612.HasFiniteInitialSegments`,
  `Papers.arxiv_2510_13612.hasFiniteInitialSegments_degLex`,
  `Papers.arxiv_2510_13612.smallElementsFinset`, `Papers.arxiv_2510_13612.smallCount`:
  the small elements $\mathrm{N}(S) = \{s \in S \mid s \prec \mathrm{Fb}(S)\}$, the finite
  initial-segment property (satisfied by `MonomialOrder.degLex`), and $\mathrm{n}(S)$.
- `Papers.arxiv_2510_13612.ordinarySemigroup`, `Papers.arxiv_2510_13612.multiplicityRoot`:
  ordinary $\mathcal{C}$-semigroups $\Delta(f) = \{x \in \mathcal{C} \mid f \prec x\} \cup \{0\}$
  and multiplicity roots $S_v = \{x \in \mathcal{C} \mid v \preceq x\} \cup \{0\}$.
- `Papers.arxiv_2510_13612.isRootedTree_reverse_of_parent_rank`:
  universal parent-rank criterion yielding a `Digraph.IsRootedTree` orientation.

## Source correspondence

- Section 1 (`\label{Sec1}`, lines 112–113): `frobeniusWithBot`, `frobeniusElem`,
  `frobeniusIntVec`, `multiplicity`, `smallElements`, `smallCount`.
- Section 2 (`\label{Sec2}`, line 182): `HasFiniteInitialSegments`,
  `hasFiniteInitialSegments_degLex`.
- Section 3 (`\label{Sec3}`, lines 401–428): `ordinarySemigroup`, `insertFrobenius`,
  `frobeniusElem_eraseGenerator_of_gt`.
- Section 4 (`\label{Sec4}`, lines 508–536): `ordinarySemigroup`, `eraseMultiplicity`,
  `smallCount_eq_one_iff_eq_ordinarySemigroup`, `smallCount_eraseMultiplicity`.
- Section 5 (`\label{Sec5}`, lines 629–664): `HasFiniteInitialSegments.exists_nsmul_gt`,
  `multiplicityRoot`, `le_multiplicityRoot_of_multiplicity_eq`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped MonomialOrder

private lemma mon_eq_of_le_of_le {d : ℕ} {m : MonomialOrder (Fin d)} {x y : Fin d →₀ ℕ}
    (h1 : x ≼[m] y) (h2 : y ≼[m] x) : x = y :=
  m.toSyn.injective (le_antisymm h1 h2)

private lemma mon_add_lt_add_right {d : ℕ} {m : MonomialOrder (Fin d)} {x s : Fin d →₀ ℕ}
    (hs0 : s ≠ 0) : x ≺[m] x + s := by
  have hs_pos : (0 : m.syn) < m.toSyn s := by
    rw [m.toSyn_lt_iff_ne_zero]
    exact fun h0 ↦ hs0 ((m.toSyn_eq_zero_iff s).mp h0)
  rw [map_add]
  exact lt_add_of_pos_right (m.toSyn x) hs_pos

private lemma mon_zero_lt_of_ne_zero {d : ℕ} {m : MonomialOrder (Fin d)} {x : Fin d →₀ ℕ}
    (hx0 : x ≠ 0) : (0 : Fin d →₀ ℕ) ≺[m] x := by
  simpa using mon_add_lt_add_right (m := m) (x := 0) hx0

section FrobeniusElement

/-- The Frobenius element of a submonoid `S` in `C` with respect to `m`, returning `⊥` when
`gaps C S` is infinite or empty (`Csemig_and_automata_arXiv.tex`, Section 1, line 112). -/
def frobeniusWithBot {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) : WithBot (Fin d →₀ ℕ) := by
  classical
  exact if h : (gaps C S).Finite ∧ (gaps C S).Nonempty then
    (m.toSyn.symm ((h.1.toFinset.image m.toSyn).max'
      (Finset.image_nonempty.mpr (h.1.toFinset_nonempty.mpr h.2))) : Fin d →₀ ℕ)
  else ⊥

/-- The Frobenius element $\mathrm{Fb}(S) = \max_\preceq \mathcal{H}(S)$ in `Fin d →₀ ℕ`,
defaulting to `0` when `frobeniusWithBot C m S = ⊥`. -/
def frobeniusElem {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) : Fin d →₀ ℕ :=
  (frobeniusWithBot C m S).unbotD 0

lemma frobeniusElem_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) :
    frobeniusElem C m S = (frobeniusWithBot C m S).unbotD 0 := by
  rfl

/-- The $\mathbb{Z}^d$-valued Frobenius vector (`(-1, ..., -1)` when $\mathcal{H}(S) = \emptyset$,
otherwise `natToIntFinsupp d (frobeniusElem C m S)`). -/
def frobeniusIntVec {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) : Fin d →₀ ℤ := by
  classical
  exact if frobeniusWithBot C m S = ⊥ then
    Finsupp.equivFunOnFinite.symm (fun _ ↦ (-1 : ℤ))
  else
    natToIntFinsupp d (frobeniusElem C m S)

private lemma frobeniusWithBot_eq_coe_of_cond {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (h : (gaps C S).Finite ∧ (gaps C S).Nonempty) :
    frobeniusWithBot C m S =
      ((m.toSyn.symm ((h.1.toFinset.image m.toSyn).max'
        (Finset.image_nonempty.mpr (h.1.toFinset_nonempty.mpr h.2))) : Fin d →₀ ℕ) :
          WithBot (Fin d →₀ ℕ)) := by
  classical
  dsimp only [frobeniusWithBot]
  split_ifs
  rfl

private lemma frobeniusElem_eq_of_cond {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (h : (gaps C S).Finite ∧ (gaps C S).Nonempty) :
    frobeniusElem C m S = m.toSyn.symm ((h.1.toFinset.image m.toSyn).max'
      (Finset.image_nonempty.mpr (h.1.toFinset_nonempty.mpr h.2))) := by
  rw [frobeniusElem_def, frobeniusWithBot_eq_coe_of_cond h, WithBot.unbotD_coe]

lemma frobeniusWithBot_eq_bot_of_not {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ))
    (h : ¬ ((gaps C S).Finite ∧ (gaps C S).Nonempty)) :
    frobeniusWithBot C m S = ⊥ := by
  classical
  dsimp only [frobeniusWithBot]
  split_ifs
  rfl

@[simp]
theorem frobeniusWithBot_self {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) : frobeniusWithBot C m C = ⊥ := by
  apply frobeniusWithBot_eq_bot_of_not
  simp [gaps_self]

@[simp]
theorem frobeniusElem_self {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) : frobeniusElem C m C = 0 := by
  simp [frobeniusElem_def]

@[simp]
theorem frobeniusIntVec_self {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) :
    frobeniusIntVec C m C = Finsupp.equivFunOnFinite.symm (fun _ ↦ (-1 : ℤ)) := by
  classical
  change (if frobeniusWithBot C m C = ⊥ then _ else _) = _
  simp [frobeniusWithBot_self]

theorem frobeniusWithBot_eq_coe {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) (hne : S ≠ C) :
    frobeniusWithBot C m S = (frobeniusElem C m S : WithBot (Fin d →₀ ℕ)) := by
  have hcond : (gaps C S).Finite ∧ (gaps C S).Nonempty :=
    ⟨hS.finite_gaps, (gaps_nonempty_iff hS.le).mpr hne⟩
  rw [frobeniusWithBot_eq_coe_of_cond hcond, frobeniusElem_eq_of_cond hcond]

theorem frobeniusWithBot_eq_bot_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) :
    frobeniusWithBot C m S = ⊥ ↔ S = C := by
  refine ⟨fun hbot ↦ by_contra fun hne ↦ ?_, fun hEq ↦ hEq ▸ frobeniusWithBot_self C m⟩
  have hcoe := frobeniusWithBot_eq_coe (m := m) hS hne
  rw [hbot] at hcoe
  exact WithBot.bot_ne_coe hcoe

theorem frobeniusIntVec_eq_natToIntFinsupp {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) (hne : S ≠ C) :
    frobeniusIntVec C m S = natToIntFinsupp d (frobeniusElem C m S) := by
  classical
  have hneBot : frobeniusWithBot C m S ≠ ⊥ := by rwa [ne_eq, frobeniusWithBot_eq_bot_iff hS]
  change (if frobeniusWithBot C m S = ⊥ then _ else _) = _
  split_ifs with h
  · exact absurd h hneBot
  · rfl

theorem frobeniusElem_mem_gaps {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) (hne : S ≠ C) :
    frobeniusElem C m S ∈ gaps C S := by
  have hcond : (gaps C S).Finite ∧ (gaps C S).Nonempty :=
    ⟨hS.finite_gaps, (gaps_nonempty_iff hS.le).mpr hne⟩
  obtain ⟨x, hx, hxm⟩ := Finset.mem_image.mp (Finset.max'_mem (hcond.1.toFinset.image m.toSyn)
    (Finset.image_nonempty.mpr (hcond.1.toFinset_nonempty.mpr hcond.2)))
  rw [frobeniusElem_eq_of_cond hcond, ← hxm, m.toSyn.symm_apply_apply]
  exact hcond.1.mem_toFinset.mp hx

theorem frobeniusElem_ne_zero {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) (hne : S ≠ C) :
    frobeniusElem C m S ≠ 0 :=
  fun h0 ↦ zero_notMem_gaps C S (h0 ▸ frobeniusElem_mem_gaps hS hne)

theorem le_frobeniusElem_of_mem_gaps {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) {x : Fin d →₀ ℕ} (hx : x ∈ gaps C S) :
    x ≼[m] frobeniusElem C m S := by
  have hcond : (gaps C S).Finite ∧ (gaps C S).Nonempty := ⟨hS.finite_gaps, ⟨x, hx⟩⟩
  rw [frobeniusElem_eq_of_cond hcond, m.toSyn.apply_symm_apply]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (hcond.1.mem_toFinset.mpr hx))

theorem mem_of_frobeniusElem_lt {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) {x : Fin d →₀ ℕ}
    (hxC : x ∈ C) (hlt : frobeniusElem C m S ≺[m] x) : x ∈ S := by
  by_contra hxS
  exact not_lt_of_ge (le_frobeniusElem_of_mem_gaps hS (mem_gaps_iff.mpr ⟨hxC, hxS⟩)) hlt

theorem frobeniusWithBot_lt_coe_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) {x : Fin d →₀ ℕ} :
    m.toWithBotSyn (frobeniusWithBot C m S) < (m.toSyn x : WithBot m.syn) ↔
      S = C ∨ frobeniusElem C m S ≺[m] x := by
  by_cases hSC : S = C
  · subst hSC
    simp [WithBot.bot_lt_coe]
  · rw [frobeniusWithBot_eq_coe (m := m) hS hSC, MonomialOrder.toWithBotSyn_apply_coe,
      WithBot.coe_lt_coe]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hSC⟩

theorem mem_of_frobeniusWithBot_lt {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) {x : Fin d →₀ ℕ} (hxC : x ∈ C)
    (hlt : m.toWithBotSyn (frobeniusWithBot C m S) < (m.toSyn x : WithBot m.syn)) : x ∈ S := by
  rcases (frobeniusWithBot_lt_coe_iff hS).mp hlt with rfl | hlt'
  · exact hxC
  · exact mem_of_frobeniusElem_lt hS hxC hlt'

theorem frobeniusElem_mem_specialGaps {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) (hne : S ≠ C) :
    frobeniusElem C m S ∈ specialGaps C S := by
  have hgap := frobeniusElem_mem_gaps (m := m) hS hne
  have hne0 := frobeniusElem_ne_zero (m := m) hS hne
  have hfC : frobeniusElem C m S ∈ C := (mem_gaps_iff.mp hgap).1
  refine mem_specialGaps_iff.mpr ⟨hgap, ?_, fun s hs hs0 ↦
    mem_of_frobeniusElem_lt hS (add_mem hfC (hS.le hs)) (mon_add_lt_add_right hs0)⟩
  exact mem_of_frobeniusElem_lt hS (nsmul_mem hfC 2)
    (by rw [two_nsmul]; exact mon_add_lt_add_right hne0)

/-- Adjoining the Frobenius element $\mathrm{Fb}(S)$ to $S \neq \mathcal{C}$ yields the
$\mathcal{C}$-semigroup $S \cup \{\mathrm{Fb}(S)\}$. -/
def insertFrobenius {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) (hS : IsCSemigroup C S) (hne : S ≠ C) :
    AddSubmonoid (Fin d →₀ ℕ) :=
  insertSpecialGap S (frobeniusElem C m S) (frobeniusElem_mem_specialGaps hS hne)

lemma insertFrobenius_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) (hS : IsCSemigroup C S) (hne : S ≠ C) :
    insertFrobenius C m S hS hne =
      insertSpecialGap S (frobeniusElem C m S) (frobeniusElem_mem_specialGaps hS hne) := by
  rfl

@[simp]
theorem coe_insertFrobenius {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    (m : MonomialOrder (Fin d)) (hS : IsCSemigroup C S) (hne : S ≠ C) :
    (insertFrobenius C m S hS hne : Set (Fin d →₀ ℕ)) =
      insert (frobeniusElem C m S) (S : Set (Fin d →₀ ℕ)) := by
  simp [insertFrobenius_def]

@[simp, grind =]
theorem mem_insertFrobenius_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) (hne : S ≠ C) {x : Fin d →₀ ℕ} :
    x ∈ insertFrobenius C m S hS hne ↔ x = frobeniusElem C m S ∨ x ∈ S := by
  rw [insertFrobenius_def, mem_insertSpecialGap_iff]

theorem isCSemigroup_insertFrobenius {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) (hne : S ≠ C) :
    IsCSemigroup C (insertFrobenius C m S hS hne) :=
  isCSemigroup_insertSpecialGap hS (frobeniusElem_mem_specialGaps hS hne)

theorem genus_insertFrobenius {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) (hne : S ≠ C) :
    genus C (insertFrobenius C m S hS hne) + 1 = genus C S :=
  genus_insertSpecialGap hS (frobeniusElem_mem_specialGaps hS hne)

theorem frobeniusElem_mem_msg_insertFrobenius {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) (hne : S ≠ C) :
    frobeniusElem C m S ∈ msg (insertFrobenius C m S hS hne) := by
  rw [mem_msg_iff]
  refine ⟨(mem_insertFrobenius_iff hS hne).mpr (.inl rfl), frobeniusElem_ne_zero hS hne, ?_⟩
  intro a ha b hb ha0 hb0 hab
  have haS : a ∈ S := by
    rcases (mem_insertFrobenius_iff hS hne).mp ha with rfl | haS
    · exact absurd (hab ▸ mon_add_lt_add_right (m := m) hb0) (lt_irrefl _)
    · exact haS
  have hbS : b ∈ S := by
    rcases (mem_insertFrobenius_iff hS hne).mp hb with hbe | hbS
    · have hlt : b ≺[m] a + b := by rw [add_comm]; exact mon_add_lt_add_right ha0
      exact absurd (hbe ▸ hab ▸ hlt) (lt_irrefl _)
    · exact hbS
  exact (mem_gaps_iff.mp (frobeniusElem_mem_gaps (m := m) hS hne)).2 (hab ▸ add_mem haS hbS)

theorem frobeniusWithBot_insertFrobenius_lt {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) (hne : S ≠ C) :
    m.toWithBotSyn (frobeniusWithBot C m (insertFrobenius C m S hS hne)) <
      m.toWithBotSyn (frobeniusWithBot C m S) := by
  rw [frobeniusWithBot_eq_coe (m := m) hS hne, MonomialOrder.toWithBotSyn_apply_coe,
    frobeniusWithBot_lt_coe_iff (isCSemigroup_insertFrobenius hS hne)]
  by_cases hC : insertFrobenius C m S hS hne = C
  · exact .inl hC
  · right
    have hgap := frobeniusElem_mem_gaps (m := m) (isCSemigroup_insertFrobenius hS hne) hC
    rw [insertFrobenius_def, gaps_insertSpecialGap] at hgap
    exact lt_of_le_of_ne (le_frobeniusElem_of_mem_gaps hS hgap.1)
      (m.toSyn.injective.ne hgap.2)

theorem frobeniusElem_insertFrobenius_lt {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) (hne : S ≠ C)
    (hne' : insertFrobenius C m S hS hne ≠ C) :
    frobeniusElem C m (insertFrobenius C m S hS hne) ≺[m] frobeniusElem C m S := by
  have hlt := frobeniusWithBot_insertFrobenius_lt (m := m) hS hne
  rwa [frobeniusWithBot_eq_coe (m := m) hS hne,
    frobeniusWithBot_eq_coe (m := m) (isCSemigroup_insertFrobenius hS hne) hne',
    MonomialOrder.toWithBotSyn_apply_coe, MonomialOrder.toWithBotSyn_apply_coe,
    WithBot.coe_lt_coe] at hlt

theorem frobeniusElem_eraseGenerator_of_gt {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) {a : Fin d →₀ ℕ} (ha : a ∈ msg S)
    (hgt : m.toWithBotSyn (frobeniusWithBot C m S) < (m.toSyn a : WithBot m.syn)) :
    frobeniusElem C m (eraseGenerator S a ha) = a := by
  have hS' := isCSemigroup_eraseGenerator hS ha
  have ha_gap : a ∈ gaps C (eraseGenerator S a ha) :=
    (gaps_eraseGenerator hS.le ha).symm ▸ Set.mem_insert a _
  have hne' : eraseGenerator S a ha ≠ C := fun hC ↦ by
    rw [hC, gaps_self] at ha_gap; exact ha_gap
  have hle : a ≼[m] frobeniusElem C m (eraseGenerator S a ha) :=
    le_frobeniusElem_of_mem_gaps hS' ha_gap
  have hfb_mem := frobeniusElem_mem_gaps (m := m) hS' hne'
  rw [gaps_eraseGenerator hS.le ha, Set.mem_insert_iff] at hfb_mem
  rcases hfb_mem with heq | hgapS
  · exact heq
  · exfalso
    have hne : S ≠ C := fun hC ↦ (mem_gaps_iff.mp hgapS).2 (hC ▸ (mem_gaps_iff.mp hgapS).1)
    have hlt' : frobeniusElem C m S ≺[m] a :=
      ((frobeniusWithBot_lt_coe_iff hS).mp hgt).resolve_left hne
    exact not_lt_of_ge hle (lt_of_le_of_lt (le_frobeniusElem_of_mem_gaps hS hgapS) hlt')

theorem frobeniusElem_insertSpecialGap_of_lt {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) (hne : S ≠ C) {x : Fin d →₀ ℕ}
    (hx : x ∈ specialGaps C S) (hlt : x ≺[m] frobeniusElem C m S) :
    frobeniusElem C m (insertSpecialGap S x hx) = frobeniusElem C m S := by
  have hT := isCSemigroup_insertSpecialGap hS hx
  have hfb_gap : frobeniusElem C m S ∈ gaps C (insertSpecialGap S x hx) := by
    rw [gaps_insertSpecialGap]
    exact ⟨frobeniusElem_mem_gaps hS hne, fun heq ↦ ne_of_gt hlt (congrArg m.toSyn heq)⟩
  have hneT : insertSpecialGap S x hx ≠ C := fun hC ↦ by
    rw [hC, gaps_self] at hfb_gap; exact hfb_gap
  have hfbT := frobeniusElem_mem_gaps (m := m) hT hneT
  rw [gaps_insertSpecialGap] at hfbT
  exact mon_eq_of_le_of_le (le_frobeniusElem_of_mem_gaps hS hfbT.1)
    (le_frobeniusElem_of_mem_gaps hT hfb_gap)

end FrobeniusElement

section Multiplicity

/-- The multiplicity $\mathrm{m}(S) = \min_\preceq (S \setminus \{0\})$ of a submonoid
$S \le \mathbb{N}^d$ (`0` when `S = ⊥`) (`Csemig_and_automata_arXiv.tex`, Section 1, line 112). -/
def multiplicity {d : ℕ} (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) :
    Fin d →₀ ℕ := by
  classical
  exact if h : ((S : Set (Fin d →₀ ℕ)) \ {0}).Nonempty then
    m.toSyn.symm (WellFounded.min m.wellFoundedLT_syn
      (m.toSyn '' ((S : Set (Fin d →₀ ℕ)) \ {0})) (h.image m.toSyn))
  else 0

private lemma sdiff_zero_nonempty_iff {d : ℕ} {S : AddSubmonoid (Fin d →₀ ℕ)} :
    ((S : Set (Fin d →₀ ℕ)) \ {0}).Nonempty ↔ S ≠ ⊥ := by
  constructor
  · rintro ⟨s, hs, hs0⟩ hbot
    rw [hbot] at hs
    exact hs0 (AddSubmonoid.mem_bot.mp hs)
  · intro hne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hne (le_antisymm
      (fun _ hx ↦ AddSubmonoid.mem_bot.mpr (Set.mem_singleton_iff.mp (hemp hx))) bot_le)

private lemma multiplicity_eq_of_nonempty {d : ℕ} (m : MonomialOrder (Fin d))
    {S : AddSubmonoid (Fin d →₀ ℕ)} (h : ((S : Set (Fin d →₀ ℕ)) \ {0}).Nonempty) :
    multiplicity m S = m.toSyn.symm (WellFounded.min m.wellFoundedLT_syn
      (m.toSyn '' ((S : Set (Fin d →₀ ℕ)) \ {0})) (h.image m.toSyn)) := by
  classical
  dsimp only [multiplicity]
  split_ifs
  rfl

@[simp]
theorem multiplicity_bot {d : ℕ} (m : MonomialOrder (Fin d)) :
    multiplicity m (⊥ : AddSubmonoid (Fin d →₀ ℕ)) = 0 := by
  classical
  have hnot : ¬ (((⊥ : AddSubmonoid (Fin d →₀ ℕ)) : Set (Fin d →₀ ℕ)) \ {0}).Nonempty :=
    fun h ↦ sdiff_zero_nonempty_iff.mp h rfl
  dsimp only [multiplicity]
  split_ifs
  rfl

theorem multiplicity_mem {d : ℕ} (m : MonomialOrder (Fin d)) {S : AddSubmonoid (Fin d →₀ ℕ)}
    (hne : S ≠ ⊥) : multiplicity m S ∈ S := by
  have hne_set := sdiff_zero_nonempty_iff.mpr hne
  obtain ⟨s, hs, hsm⟩ := WellFounded.min_mem m.wellFoundedLT_syn
    (m.toSyn '' ((S : Set (Fin d →₀ ℕ)) \ {0})) (hne_set.image m.toSyn)
  rw [multiplicity_eq_of_nonempty m hne_set, ← hsm, m.toSyn.symm_apply_apply]
  exact hs.1

theorem multiplicity_ne_zero {d : ℕ} (m : MonomialOrder (Fin d)) {S : AddSubmonoid (Fin d →₀ ℕ)}
    (hne : S ≠ ⊥) : multiplicity m S ≠ 0 := by
  have hne_set := sdiff_zero_nonempty_iff.mpr hne
  obtain ⟨s, hs, hsm⟩ := WellFounded.min_mem m.wellFoundedLT_syn
    (m.toSyn '' ((S : Set (Fin d →₀ ℕ)) \ {0})) (hne_set.image m.toSyn)
  rw [multiplicity_eq_of_nonempty m hne_set, ← hsm, m.toSyn.symm_apply_apply]
  exact hs.2

theorem multiplicity_le_of_mem {d : ℕ} (m : MonomialOrder (Fin d)) {S : AddSubmonoid (Fin d →₀ ℕ)}
    {s : Fin d →₀ ℕ} (hs : s ∈ S) (hs0 : s ≠ 0) : multiplicity m S ≼[m] s := by
  have hne_set : ((S : Set (Fin d →₀ ℕ)) \ {0}).Nonempty := ⟨s, hs, hs0⟩
  have hs_mem : s ∈ (S : Set (Fin d →₀ ℕ)) \ {0} := ⟨hs, hs0⟩
  have hnot_lt : ¬ m.toSyn s < WellFounded.min m.wellFoundedLT_syn
      (m.toSyn '' ((S : Set (Fin d →₀ ℕ)) \ {0})) (hne_set.image m.toSyn) :=
    fun hlt ↦ WellFounded.not_lt_min m.wellFoundedLT_syn
      (m.toSyn '' ((S : Set (Fin d →₀ ℕ)) \ {0}))
      (Set.mem_image_of_mem m.toSyn hs_mem) hlt
  rw [multiplicity_eq_of_nonempty m hne_set, m.toSyn.apply_symm_apply]
  exact not_lt.mp hnot_lt

theorem multiplicity_mem_msg {d : ℕ} (m : MonomialOrder (Fin d)) {S : AddSubmonoid (Fin d →₀ ℕ)}
    (hne : S ≠ ⊥) : multiplicity m S ∈ msg S := by
  rw [mem_msg_iff]
  refine ⟨multiplicity_mem m hne, multiplicity_ne_zero m hne, fun _ ha _ _ ha0 hb0 hab ↦ ?_⟩
  have hle : multiplicity m S ≼[m] _ := multiplicity_le_of_mem m ha ha0
  exact not_lt_of_ge hle (hab ▸ mon_add_lt_add_right hb0)

theorem multiplicity_eq_min_msg {d : ℕ} (m : MonomialOrder (Fin d))
    {S : AddSubmonoid (Fin d →₀ ℕ)} (hne : S ≠ ⊥) :
    (∀ a ∈ msg S, multiplicity m S ≼[m] a) ∧ multiplicity m S ∈ msg S :=
  ⟨fun _ ha ↦ multiplicity_le_of_mem m (mem_msg_iff.mp ha).1 (mem_msg_iff.mp ha).2.1,
    multiplicity_mem_msg m hne⟩

/-- Deleting the multiplicity $\mathrm{m}(S)$ from $S \neq \bot$ yields the submonoid
$S \setminus \{\mathrm{m}(S)\}$. -/
def eraseMultiplicity {d : ℕ} (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ))
    (hne : S ≠ ⊥) : AddSubmonoid (Fin d →₀ ℕ) :=
  eraseGenerator S (multiplicity m S) (multiplicity_mem_msg m hne)

lemma eraseMultiplicity_def {d : ℕ} (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ))
    (hne : S ≠ ⊥) :
    eraseMultiplicity m S hne = eraseGenerator S (multiplicity m S) (multiplicity_mem_msg m hne) :=
  by rfl

@[simp]
theorem coe_eraseMultiplicity {d : ℕ} (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ))
    (hne : S ≠ ⊥) :
    (eraseMultiplicity m S hne : Set (Fin d →₀ ℕ)) =
      (S : Set (Fin d →₀ ℕ)) \ {multiplicity m S} := by
  simp [eraseMultiplicity_def]

@[simp, grind =]
theorem mem_eraseMultiplicity_iff {d : ℕ} (m : MonomialOrder (Fin d))
    {S : AddSubmonoid (Fin d →₀ ℕ)} (hne : S ≠ ⊥) {x : Fin d →₀ ℕ} :
    x ∈ eraseMultiplicity m S hne ↔ x ∈ S ∧ x ≠ multiplicity m S := by
  rw [eraseMultiplicity_def, mem_eraseGenerator_iff]

theorem isCSemigroup_eraseMultiplicity {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    (m : MonomialOrder (Fin d)) (hS : IsCSemigroup C S) (hne : S ≠ ⊥) :
    IsCSemigroup C (eraseMultiplicity m S hne) :=
  isCSemigroup_eraseGenerator hS (multiplicity_mem_msg m hne)

theorem genus_eraseMultiplicity {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    (m : MonomialOrder (Fin d)) (hS : IsCSemigroup C S) (hne : S ≠ ⊥) :
    genus C (eraseMultiplicity m S hne) = genus C S + 1 :=
  genus_eraseGenerator hS (multiplicity_mem_msg m hne)

theorem multiplicity_lt_of_mem_eraseMultiplicity {d : ℕ} (m : MonomialOrder (Fin d))
    {S : AddSubmonoid (Fin d →₀ ℕ)} (hne : S ≠ ⊥) {x : Fin d →₀ ℕ}
    (hx : x ∈ eraseMultiplicity m S hne) (hx0 : x ≠ 0) : multiplicity m S ≺[m] x := by
  obtain ⟨hxS, hxne⟩ := (mem_eraseMultiplicity_iff m hne).mp hx
  exact lt_of_le_of_ne (multiplicity_le_of_mem m hxS hx0) fun hEq ↦
    hxne (m.toSyn.injective hEq).symm

theorem multiplicity_eraseGenerator_of_ne {d : ℕ} (m : MonomialOrder (Fin d))
    {S : AddSubmonoid (Fin d →₀ ℕ)} {a : Fin d →₀ ℕ} (ha : a ∈ msg S)
    (hne : a ≠ multiplicity m S) :
    multiplicity m (eraseGenerator S a ha) = multiplicity m S := by
  have ha_mem := mem_msg_iff.mp ha
  have hS_ne : S ≠ ⊥ := sdiff_zero_nonempty_iff.mp ⟨a, ha_mem.1, ha_mem.2.1⟩
  have hm_in : multiplicity m S ∈ eraseGenerator S a ha :=
    (mem_eraseGenerator_iff ha).mpr ⟨multiplicity_mem m hS_ne, hne.symm⟩
  have hT_ne : eraseGenerator S a ha ≠ ⊥ :=
    sdiff_zero_nonempty_iff.mp ⟨multiplicity m S, hm_in, multiplicity_ne_zero m hS_ne⟩
  exact mon_eq_of_le_of_le (multiplicity_le_of_mem m hm_in (multiplicity_ne_zero m hS_ne))
    (multiplicity_le_of_mem m ((mem_eraseGenerator_iff ha).mp (multiplicity_mem m hT_ne)).1
      (multiplicity_ne_zero m hT_ne))

theorem multiplicity_insertSpecialGap_of_lt {d : ℕ} (m : MonomialOrder (Fin d))
    {C S : AddSubmonoid (Fin d →₀ ℕ)} {x : Fin d →₀ ℕ} (hx : x ∈ specialGaps C S)
    (hlt : S = ⊥ ∨ x ≺[m] multiplicity m S) :
    multiplicity m (insertSpecialGap S x hx) = x := by
  have hx0 : x ≠ 0 := fun h0 ↦ zero_notMem_gaps C S (h0 ▸ (mem_specialGaps_iff.mp hx).1)
  have hxT : x ∈ insertSpecialGap S x hx := (mem_insertSpecialGap_iff hx).mpr (.inl rfl)
  have hT_ne : insertSpecialGap S x hx ≠ ⊥ := sdiff_zero_nonempty_iff.mp ⟨x, hxT, hx0⟩
  have hle := multiplicity_le_of_mem m hxT hx0
  rcases (mem_insertSpecialGap_iff hx).mp (multiplicity_mem m hT_ne) with heq | hmS
  · exact heq
  · exfalso
    have hm0 := multiplicity_ne_zero m hT_ne
    have hS_ne : S ≠ ⊥ := sdiff_zero_nonempty_iff.mp ⟨_, hmS, hm0⟩
    exact not_lt_of_ge (multiplicity_le_of_mem m hmS hm0)
      (lt_of_le_of_lt hle (hlt.resolve_left hS_ne))

theorem multiplicity_insertSpecialGap_of_gt {d : ℕ} (m : MonomialOrder (Fin d))
    {C S : AddSubmonoid (Fin d →₀ ℕ)} (hne : S ≠ ⊥) {x : Fin d →₀ ℕ} (hx : x ∈ specialGaps C S)
    (hgt : multiplicity m S ≺[m] x) :
    multiplicity m (insertSpecialGap S x hx) = multiplicity m S := by
  have hmS_in : multiplicity m S ∈ insertSpecialGap S x hx :=
    (mem_insertSpecialGap_iff hx).mpr (.inr (multiplicity_mem m hne))
  have hmS0 := multiplicity_ne_zero m hne
  have hT_ne : insertSpecialGap S x hx ≠ ⊥ := sdiff_zero_nonempty_iff.mp ⟨_, hmS_in, hmS0⟩
  have h1 := multiplicity_le_of_mem m hmS_in hmS0
  rcases (mem_insertSpecialGap_iff hx).mp (multiplicity_mem m hT_ne) with heq | hmT
  · exfalso; rw [heq] at h1; exact not_lt_of_ge h1 hgt
  · exact mon_eq_of_le_of_le h1 (multiplicity_le_of_mem m hmT (multiplicity_ne_zero m hT_ne))

theorem frobeniusElem_eraseMultiplicity_of_lt {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) (hne : S ≠ ⊥) (hneC : S ≠ C)
    (hlt : multiplicity m S ≺[m] frobeniusElem C m S) :
    frobeniusElem C m (eraseMultiplicity m S hne) = frobeniusElem C m S := by
  have hS' := isCSemigroup_eraseMultiplicity m hS hne
  have hfb_gap : frobeniusElem C m S ∈ gaps C (eraseMultiplicity m S hne) := by
    rw [eraseMultiplicity_def, gaps_eraseGenerator hS.le]
    exact Set.mem_insert_of_mem _ (frobeniusElem_mem_gaps hS hneC)
  have hne' : eraseMultiplicity m S hne ≠ C := fun hC ↦ by
    rw [hC, gaps_self] at hfb_gap; exact hfb_gap
  have h1 := le_frobeniusElem_of_mem_gaps (m := m) hS' hfb_gap
  have hfb' := frobeniusElem_mem_gaps (m := m) hS' hne'
  rw [eraseMultiplicity_def, gaps_eraseGenerator hS.le, Set.mem_insert_iff] at hfb'
  rcases hfb' with heq | hgapS
  · exfalso; rw [← eraseMultiplicity_def m S hne] at heq; rw [heq] at h1; exact not_lt_of_ge h1 hlt
  · exact mon_eq_of_le_of_le (le_frobeniusElem_of_mem_gaps hS hgapS) h1

end Multiplicity

section SmallElementsAndInitialSegments

/-- The set $\mathrm{N}(S) = \{s \in S \mid s \prec \mathrm{Fb}(S)\}$ of small elements of $S$
(`Csemig_and_automata_arXiv.tex`, Section 1, line 112), empty when `frobeniusWithBot C m S = ⊥`. -/
def smallElements {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) : Set (Fin d →₀ ℕ) :=
  {s ∈ S | m.toWithBotSyn (s : WithBot (Fin d →₀ ℕ)) < m.toWithBotSyn (frobeniusWithBot C m S)}

lemma smallElements_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) :
    smallElements C m S = {s ∈ S |
      m.toWithBotSyn (s : WithBot (Fin d →₀ ℕ)) < m.toWithBotSyn (frobeniusWithBot C m S)} := by
  rfl

@[simp, grind =]
theorem mem_smallElements_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {s : Fin d →₀ ℕ} :
    s ∈ smallElements C m S ↔
      s ∈ S ∧
        m.toWithBotSyn (s : WithBot (Fin d →₀ ℕ)) < m.toWithBotSyn (frobeniusWithBot C m S) := by
  rfl

theorem mem_smallElements_iff_lt {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) (hne : S ≠ C) {s : Fin d →₀ ℕ} :
    s ∈ smallElements C m S ↔ s ∈ S ∧ s ≺[m] frobeniusElem C m S := by
  rw [mem_smallElements_iff, frobeniusWithBot_eq_coe (m := m) hS hne,
    MonomialOrder.toWithBotSyn_apply_coe, MonomialOrder.toWithBotSyn_apply_coe,
    WithBot.coe_lt_coe]

@[simp]
theorem smallElements_self {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) :
    smallElements C m C = ∅ := by
  ext s; simp [frobeniusWithBot_self]

theorem smallElements_subset {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) : smallElements C m S ⊆ S :=
  fun _ hs ↦ hs.1

theorem zero_mem_smallElements {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) (hne : S ≠ C) :
    (0 : Fin d →₀ ℕ) ∈ smallElements C m S :=
  (mem_smallElements_iff_lt hS hne).mpr
    ⟨zero_mem S, mon_zero_lt_of_ne_zero (frobeniusElem_ne_zero hS hne)⟩

/-- Hypothesis that every initial segment $\{x \in \mathcal{C} \mid x \prec f\}$ of $\mathcal{C}$
with respect to `m` is finite (`Csemig_and_automata_arXiv.tex`, Section 2, line 182). -/
def HasFiniteInitialSegments {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) : Prop :=
  ∀ f : Fin d →₀ ℕ, {x ∈ C | x ≺[m] f}.Finite

lemma hasFiniteInitialSegments_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) :
    HasFiniteInitialSegments C m = ∀ f : Fin d →₀ ℕ, {x ∈ C | x ≺[m] f}.Finite := by
  rfl

theorem hasFiniteInitialSegments_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} :
    HasFiniteInitialSegments C m ↔ ∀ f : Fin d →₀ ℕ, {x ∈ C | x ≺[m] f}.Finite := by
  rfl

/-- Graded lexicographic order `MonomialOrder.degLex` has finite initial segments on every cone
`C : AddSubmonoid (Fin d →₀ ℕ)`. -/
theorem hasFiniteInitialSegments_degLex {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) :
    HasFiniteInitialSegments C MonomialOrder.degLex := by
  intro f
  let emb : (Fin d → Fin (f.degree + 1)) → (Fin d →₀ ℕ) :=
    fun g ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (g i : ℕ))
  refine (Set.finite_range emb).subset ?_
  intro x ⟨_, hx⟩
  have hdeg : x.degree ≤ f.degree := by
    rw [MonomialOrder.degLex_lt_iff] at hx
    simpa only [ofDegLex_toDegLex] using Finsupp.DegLex.monotone_degree (le_of_lt hx)
  refine ⟨fun i ↦ ⟨x i, Nat.lt_succ_of_le (le_trans ?_ hdeg)⟩, by ext i; simp [emb]⟩
  by_cases hi : i ∈ x.support
  · rw [Finsupp.degree_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

theorem HasFiniteInitialSegments.finite_smallElements {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hfis : HasFiniteInitialSegments C m) (hS : IsCSemigroup C S) :
    (smallElements C m S).Finite := by
  by_cases hSC : S = C
  · subst hSC; simp
  · refine (hfis (frobeniusElem C m S)).subset fun s hs ↦ ?_
    obtain ⟨hsS, hlt⟩ := (mem_smallElements_iff_lt hS hSC).mp hs
    exact ⟨hS.le hsS, hlt⟩

/-- The finite set of small elements $\mathrm{N}(S)$ as a `Finset`. -/
def smallElementsFinset {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) (hfis : HasFiniteInitialSegments C m)
    (hS : IsCSemigroup C S) : Finset (Fin d →₀ ℕ) :=
  (hfis.finite_smallElements hS).toFinset

lemma smallElementsFinset_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) (hfis : HasFiniteInitialSegments C m)
    (hS : IsCSemigroup C S) :
    smallElementsFinset C m S hfis hS = (hfis.finite_smallElements hS).toFinset := by
  rfl

@[simp]
theorem coe_smallElementsFinset {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ))
    (hfis : HasFiniteInitialSegments C m) (hS : IsCSemigroup C S) :
    (smallElementsFinset C m S hfis hS : Set (Fin d →₀ ℕ)) = smallElements C m S := by
  simp [smallElementsFinset_def]

@[simp]
theorem mem_smallElementsFinset_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hfis : HasFiniteInitialSegments C m) (hS : IsCSemigroup C S)
    {s : Fin d →₀ ℕ} : s ∈ smallElementsFinset C m S hfis hS ↔ s ∈ smallElements C m S := by
  rw [← Finset.mem_coe, coe_smallElementsFinset]

/-- The number of small elements $\mathrm{n}(S) = \sharp\mathrm{N}(S)$
(`Csemig_and_automata_arXiv.tex`, Section 4, line 532). -/
def smallCount {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) : ℕ :=
  (smallElements C m S).ncard

lemma smallCount_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) :
    smallCount C m S = (smallElements C m S).ncard := by
  rfl

@[simp]
theorem smallCount_self {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) :
    smallCount C m C = 0 := by
  simp [smallCount_def]

theorem smallCount_eq_card_smallElementsFinset {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ))
    (hfis : HasFiniteInitialSegments C m) (hS : IsCSemigroup C S) :
    smallCount C m S = (smallElementsFinset C m S hfis hS).card := by
  rw [smallCount_def, ← coe_smallElementsFinset C m S hfis hS, Set.ncard_coe_finset]

theorem smallCount_pos_of_ne {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hfis : HasFiniteInitialSegments C m) (hS : IsCSemigroup C S)
    (hne : S ≠ C) : 1 ≤ smallCount C m S := by
  rw [smallCount_def]
  exact (Set.ncard_pos (hfis.finite_smallElements hS)).mpr ⟨0, zero_mem_smallElements hS hne⟩

theorem smallCount_eraseMultiplicity {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hfis : HasFiniteInitialSegments C m) (hS : IsCSemigroup C S)
    (hne : S ≠ ⊥) (hneC : S ≠ C) (hlt : multiplicity m S ≺[m] frobeniusElem C m S) :
    smallCount C m (eraseMultiplicity m S hne) + 1 = smallCount C m S := by
  have hS' := isCSemigroup_eraseMultiplicity m hS hne
  have hfb_eq := frobeniusElem_eraseMultiplicity_of_lt hS hne hneC hlt
  have hneC' : eraseMultiplicity m S hne ≠ C := fun hC ↦ by
    have hm_gap : multiplicity m S ∈ gaps C (eraseMultiplicity m S hne) :=
      (gaps_eraseGenerator hS.le (multiplicity_mem_msg m hne)).symm ▸ Set.mem_insert _ _
    rw [hC, gaps_self] at hm_gap; exact hm_gap
  have hset_eq : smallElements C m (eraseMultiplicity m S hne) =
      smallElements C m S \ {multiplicity m S} := by
    ext x
    rw [mem_smallElements_iff_lt hS' hneC', Set.mem_sdiff, Set.mem_singleton_iff,
      mem_smallElements_iff_lt hS hneC, mem_eraseMultiplicity_iff m hne, hfb_eq]
    tauto
  rw [smallCount_def, smallCount_def, hset_eq]
  exact Set.ncard_sdiff_singleton_add_one
    ((mem_smallElements_iff_lt hS hneC).mpr ⟨multiplicity_mem m hne, hlt⟩)
    (hfis.finite_smallElements hS)

theorem HasFiniteInitialSegments.exists_nsmul_gt {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hfis : HasFiniteInitialSegments C m) (f : Fin d →₀ ℕ)
    {p : Fin d →₀ ℕ} (hpC : p ∈ C) (hp0 : p ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ f ≺[m] k • p := by
  by_contra hno
  push Not at hno
  have hlt : ∀ k : ℕ, (k + 1) • p ≺[m] f := by
    intro k
    refine lt_of_le_of_ne (hno (k + 1) (by omega)) fun heq ↦ ?_
    have hbad := hno (k + 2) (by omega)
    have hstep : (k + 1) • p ≺[m] (k + 2) • p := by
      simpa [show k + 2 = k + 1 + 1 from rfl, add_nsmul, one_nsmul] using
        mon_add_lt_add_right (m := m) (x := (k + 1) • p) hp0
    rw [← m.toSyn.injective heq] at hbad
    exact not_lt_of_ge hbad hstep
  have hinj : Function.Injective (fun k : ℕ ↦ (k + 1) • p) := by
    intro k₁ k₂ hk
    have hdeg := congrArg totalDeg hk
    rw [totalDeg_nsmul, totalDeg_nsmul] at hdeg
    have := Nat.eq_of_mul_eq_mul_right (totalDeg_pos_of_ne_zero hp0) hdeg
    omega
  exact (Set.infinite_range_of_injective hinj) ((hfis f).subset (by
    rintro _ ⟨k, rfl⟩; exact ⟨nsmul_mem hpC _, hlt k⟩))

end SmallElementsAndInitialSegments

section OrdinaryAndMultiplicityRoot

/-- The ordinary $\mathcal{C}$-semigroup $\Delta(f) = \{x \in \mathcal{C} \mid f \prec x\} \cup
\{0\}$ (`Csemig_and_automata_arXiv.tex`, Section 3 line 401 and Section 4 line 508). -/
def ordinarySemigroup {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (f : Fin d →₀ ℕ) : AddSubmonoid (Fin d →₀ ℕ) where
  carrier := {x ∈ C | f ≺[m] x} ∪ {0}
  zero_mem' := Set.mem_union_right _ rfl
  add_mem' {a b} ha hb := by
    rcases ha with ⟨haC, haf⟩ | ha0
    · rcases hb with ⟨hbC, _⟩ | hb0
      · refine Set.mem_union_left _ ⟨add_mem haC hbC, ?_⟩
        rw [map_add]
        exact lt_of_lt_of_le haf (le_add_of_nonneg_right (m.zero_le (m.toSyn b)))
      · rw [Set.mem_singleton_iff.mp hb0, add_zero]
        exact Set.mem_union_left _ ⟨haC, haf⟩
    · rw [Set.mem_singleton_iff.mp ha0, zero_add]
      exact hb

lemma ordinarySemigroup_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (f : Fin d →₀ ℕ) :
    (ordinarySemigroup C m f : Set (Fin d →₀ ℕ)) = {x ∈ C | f ≺[m] x} ∪ {0} := by
  rfl

@[simp]
theorem coe_ordinarySemigroup {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) :
    (ordinarySemigroup C m f : Set (Fin d →₀ ℕ)) = {x ∈ C | f ≺[m] x} ∪ {0} := by
  rfl

@[simp, grind =]
theorem mem_ordinarySemigroup_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {f x : Fin d →₀ ℕ} :
    x ∈ ordinarySemigroup C m f ↔ x = 0 ∨ (x ∈ C ∧ f ≺[m] x) := by
  rw [← SetLike.mem_coe, coe_ordinarySemigroup, Set.mem_union, Set.mem_singleton_iff, or_comm]
  rfl

theorem isCSemigroup_ordinarySemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hfis : HasFiniteInitialSegments C m) (f : Fin d →₀ ℕ) :
    IsCSemigroup C (ordinarySemigroup C m f) := by
  rw [isCSemigroup_iff]
  refine ⟨fun x hx ↦ ((mem_ordinarySemigroup_iff (m := m)).mp hx).elim
    (fun h0 ↦ h0 ▸ zero_mem C) (fun h ↦ h.1), ((hfis f).insert f).subset fun x ⟨hxC, hxnot⟩ ↦ ?_⟩
  have hnot_lt : ¬ f ≺[m] x := fun hlt ↦
    hxnot ((mem_ordinarySemigroup_iff (m := m)).mpr (.inr ⟨hxC, hlt⟩))
  rcases lt_or_eq_of_le (not_lt.mp hnot_lt) with hlt | heq
  · exact Set.mem_insert_of_mem f ⟨hxC, hlt⟩
  · exact Set.mem_insert_iff.mpr (.inl (m.toSyn.injective heq))

theorem mem_gaps_ordinarySemigroup_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {f x : Fin d →₀ ℕ} :
    x ∈ gaps C (ordinarySemigroup C m f) ↔ x ∈ C ∧ x ≠ 0 ∧ x ≼[m] f := by
  rw [mem_gaps_iff, mem_ordinarySemigroup_iff]
  simp only [not_or, not_and, not_lt]
  tauto

theorem frobeniusElem_ordinarySemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hfis : HasFiniteInitialSegments C m) {f : Fin d →₀ ℕ}
    (hfC : f ∈ C) (hf0 : f ≠ 0) :
    frobeniusElem C m (ordinarySemigroup C m f) = f := by
  have hS := isCSemigroup_ordinarySemigroup hfis f
  have hf_gap : f ∈ gaps C (ordinarySemigroup C m f) :=
    mem_gaps_ordinarySemigroup_iff.mpr ⟨hfC, hf0, le_rfl⟩
  have hne : ordinarySemigroup C m f ≠ C := fun hC ↦ by
    rw [hC, gaps_self] at hf_gap; exact hf_gap
  exact mon_eq_of_le_of_le
    (mem_gaps_ordinarySemigroup_iff.mp (frobeniusElem_mem_gaps hS hne)).2.2
    (le_frobeniusElem_of_mem_gaps hS hf_gap)

theorem isCPSemigroup_ordinarySemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hfis : HasFiniteInitialSegments C m)
    {P : Set (Fin d →₀ ℕ)} (hPC : (P ∩ C).Nonempty) (f : Fin d →₀ ℕ) :
    IsCPSemigroup C P (ordinarySemigroup C m f) := by
  obtain ⟨p, hpP, hpC⟩ := hPC
  rw [isCPSemigroup_iff]
  refine ⟨isCSemigroup_ordinarySemigroup hfis f, fun s hs hs0 ↦ ?_⟩
  rcases (mem_ordinarySemigroup_iff (m := m)).mp hs with rfl | ⟨hsC, hfs⟩
  · exact (hs0 rfl).elim
  · refine ⟨p, hpP, (mem_ordinarySemigroup_iff (m := m)).mpr (.inr ⟨add_mem hsC hpC, ?_⟩)⟩
    rw [map_add]
    exact lt_of_lt_of_le hfs (le_add_of_nonneg_right (m.zero_le (m.toSyn p)))

theorem ordinarySemigroup_le_of_frobeniusElem_eq {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S)
    {f : Fin d →₀ ℕ} (hf : frobeniusElem C m S = f) :
    ordinarySemigroup C m f ≤ S := by
  intro x hx
  rcases (mem_ordinarySemigroup_iff (m := m)).mp hx with rfl | ⟨hxC, hfx⟩
  · exact zero_mem S
  · exact mem_of_frobeniusElem_lt hS hxC (hf ▸ hfx)

@[simp]
theorem smallElements_ordinarySemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hfis : HasFiniteInitialSegments C m) {f : Fin d →₀ ℕ}
    (hfC : f ∈ C) (hf0 : f ≠ 0) :
    smallElements C m (ordinarySemigroup C m f) = {0} := by
  have hS := isCSemigroup_ordinarySemigroup hfis f
  have hne : ordinarySemigroup C m f ≠ C := fun hC ↦ by
    have hf_gap : f ∈ gaps C (ordinarySemigroup C m f) :=
      mem_gaps_ordinarySemigroup_iff.mpr ⟨hfC, hf0, le_rfl⟩
    rw [hC, gaps_self] at hf_gap; exact hf_gap
  ext x
  rw [mem_smallElements_iff_lt hS hne, frobeniusElem_ordinarySemigroup hfis hfC hf0,
    mem_ordinarySemigroup_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hx, hxf⟩ ↦ hx.elim id fun ⟨_, hfx⟩ ↦ (lt_asymm hfx hxf).elim,
    fun hx ↦ by subst hx; exact ⟨.inl rfl, mon_zero_lt_of_ne_zero hf0⟩⟩

theorem smallCount_ordinarySemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hfis : HasFiniteInitialSegments C m) {f : Fin d →₀ ℕ}
    (hfC : f ∈ C) (hf0 : f ≠ 0) :
    smallCount C m (ordinarySemigroup C m f) = 1 := by
  rw [smallCount_def, smallElements_ordinarySemigroup hfis hfC hf0, Set.ncard_singleton]

theorem smallCount_eq_one_iff_eq_ordinarySemigroup {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hfis : HasFiniteInitialSegments C m) (hS : IsCSemigroup C S)
    (hne : S ≠ C) {f : Fin d →₀ ℕ} (hf : frobeniusElem C m S = f) :
    smallCount C m S = 1 ↔ S = ordinarySemigroup C m f := by
  have hf_gap : f ∈ gaps C S := hf ▸ frobeniusElem_mem_gaps hS hne
  have hfC : f ∈ C := (mem_gaps_iff.mp hf_gap).1
  have hf0 : f ≠ 0 := hf ▸ frobeniusElem_ne_zero hS hne
  refine ⟨fun hcount ↦ ?_, fun hEq ↦ hEq ▸ smallCount_ordinarySemigroup hfis hfC hf0⟩
  refine le_antisymm (fun s hs ↦ ?_) (ordinarySemigroup_le_of_frobeniusElem_eq hS hf)
  by_cases hs0 : s = 0
  · subst hs0; exact zero_mem _
  · by_contra hs_not
    have hsC : s ∈ C := hS.le hs
    have hle : s ≼[m] f := by
      rw [mem_ordinarySemigroup_iff] at hs_not; push Not at hs_not
      exact hs_not.2 hsC
    have hs_lt : s ≺[m] frobeniusElem C m S := by
      rw [hf]; exact lt_of_le_of_ne hle fun heq ↦
        (mem_gaps_iff.mp hf_gap).2 (m.toSyn.injective heq ▸ hs)
    have hsub : ({0, s} : Set (Fin d →₀ ℕ)) ⊆ smallElements C m S := fun y hy ↦ by
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
      · exact zero_mem_smallElements hS hne
      · rw [Set.mem_singleton_iff.mp hy']
        exact (mem_smallElements_iff_lt hS hne).mpr ⟨hs, hs_lt⟩
    have hcard := Set.ncard_le_ncard hsub (hfis.finite_smallElements hS)
    rw [Set.ncard_pair (Ne.symm hs0), ← smallCount_def, hcount] at hcard
    omega

theorem multiplicity_lt_frobeniusElem_of_ne_ordinarySemigroup {d : ℕ}
    {C S : AddSubmonoid (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S)
    (hne : S ≠ C) (hne_ord : S ≠ ordinarySemigroup C m (frobeniusElem C m S)) :
    S ≠ ⊥ ∧ multiplicity m S ≺[m] frobeniusElem C m S := by
  have hle_ord := ordinarySemigroup_le_of_frobeniusElem_eq (m := m) hS rfl
  have hex : ∃ s ∈ S, s ∉ ordinarySemigroup C m (frobeniusElem C m S) := by
    by_contra hno; push Not at hno; exact hne_ord (le_antisymm hno hle_ord)
  obtain ⟨s, hsS, hs_not⟩ := hex
  have hs0 : s ≠ 0 := fun h0 ↦ hs_not (h0 ▸ zero_mem _)
  have hle : s ≼[m] frobeniusElem C m S := by
    rw [mem_ordinarySemigroup_iff] at hs_not; push Not at hs_not
    exact hs_not.2 (hS.le hsS)
  have hlt : s ≺[m] frobeniusElem C m S := lt_of_le_of_ne hle fun heq ↦
    (mem_gaps_iff.mp (frobeniusElem_mem_gaps (m := m) hS hne)).2 (m.toSyn.injective heq ▸ hsS)
  exact ⟨sdiff_zero_nonempty_iff.mp ⟨s, hsS, hs0⟩,
    lt_of_le_of_lt (multiplicity_le_of_mem m hsS hs0) hlt⟩

theorem smallCount_eraseMultiplicity_of_ne_ordinary {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hfis : HasFiniteInitialSegments C m) (hS : IsCSemigroup C S)
    (hneC : S ≠ C) (hne : S ≠ ⊥)
    (hne_ord : S ≠ ordinarySemigroup C m (frobeniusElem C m S)) :
    smallCount C m (eraseMultiplicity m S hne) + 1 = smallCount C m S :=
  smallCount_eraseMultiplicity hfis hS hne hneC
    (multiplicity_lt_frobeniusElem_of_ne_ordinarySemigroup hS hneC hne_ord).2

/-- The multiplicity root $\mathcal{C}$-semigroup $S_v = \{x \in \mathcal{C} \mid v \preceq x\}
\cup \{0\}$ (`Csemig_and_automata_arXiv.tex`, Section 5, line 656). -/
def multiplicityRoot {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (v : Fin d →₀ ℕ) : AddSubmonoid (Fin d →₀ ℕ) where
  carrier := {x ∈ C | v ≼[m] x} ∪ {0}
  zero_mem' := Set.mem_union_right _ rfl
  add_mem' {a b} ha hb := by
    rcases ha with ⟨haC, hva⟩ | ha0
    · rcases hb with ⟨hbC, _⟩ | hb0
      · refine Set.mem_union_left _ ⟨add_mem haC hbC, ?_⟩
        rw [map_add]
        exact le_trans hva (le_add_of_nonneg_right (m.zero_le (m.toSyn b)))
      · rw [Set.mem_singleton_iff.mp hb0, add_zero]
        exact Set.mem_union_left _ ⟨haC, hva⟩
    · rw [Set.mem_singleton_iff.mp ha0, zero_add]
      exact hb

lemma multiplicityRoot_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (v : Fin d →₀ ℕ) :
    (multiplicityRoot C m v : Set (Fin d →₀ ℕ)) = {x ∈ C | v ≼[m] x} ∪ {0} := by
  rfl

@[simp]
theorem coe_multiplicityRoot {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (v : Fin d →₀ ℕ) :
    (multiplicityRoot C m v : Set (Fin d →₀ ℕ)) = {x ∈ C | v ≼[m] x} ∪ {0} := by
  rfl

@[simp, grind =]
theorem mem_multiplicityRoot_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {v x : Fin d →₀ ℕ} :
    x ∈ multiplicityRoot C m v ↔ x = 0 ∨ (x ∈ C ∧ v ≼[m] x) := by
  rw [← SetLike.mem_coe, coe_multiplicityRoot, Set.mem_union, Set.mem_singleton_iff, or_comm]
  rfl

theorem isCSemigroup_multiplicityRoot {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hfis : HasFiniteInitialSegments C m) (v : Fin d →₀ ℕ) :
    IsCSemigroup C (multiplicityRoot C m v) := by
  rw [isCSemigroup_iff]
  refine ⟨fun x hx ↦ ((mem_multiplicityRoot_iff (m := m)).mp hx).elim
    (fun h0 ↦ h0 ▸ zero_mem C) (fun h ↦ h.1), (hfis v).subset fun x ⟨hxC, hxnot⟩ ↦ ?_⟩
  exact ⟨hxC, not_le.mp fun hle ↦ hxnot ((mem_multiplicityRoot_iff (m := m)).mpr (.inr ⟨hxC, hle⟩))⟩

theorem multiplicityRoot_ne_bot {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {v : Fin d →₀ ℕ} (hvC : v ∈ C) (hv0 : v ≠ 0) :
    multiplicityRoot C m v ≠ ⊥ :=
  sdiff_zero_nonempty_iff.mp
    ⟨v, (mem_multiplicityRoot_iff (m := m)).mpr (.inr ⟨hvC, le_rfl⟩), hv0⟩

theorem multiplicity_multiplicityRoot {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {v : Fin d →₀ ℕ} (hvC : v ∈ C) (hv0 : v ≠ 0) :
    multiplicity m (multiplicityRoot C m v) = v := by
  have hv_mem : v ∈ multiplicityRoot C m v :=
    (mem_multiplicityRoot_iff (m := m)).mpr (.inr ⟨hvC, le_rfl⟩)
  have hne : multiplicityRoot C m v ≠ ⊥ := multiplicityRoot_ne_bot hvC hv0
  have h2 : v ≼[m] multiplicity m (multiplicityRoot C m v) := by
    rcases (mem_multiplicityRoot_iff (m := m)).mp (multiplicity_mem m hne) with hm0 | ⟨_, hle⟩
    · exact (multiplicity_ne_zero m hne hm0).elim
    · exact hle
  exact mon_eq_of_le_of_le (multiplicity_le_of_mem m hv_mem hv0) h2

theorem isCPSemigroup_multiplicityRoot {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hfis : HasFiniteInitialSegments C m)
    {P : Set (Fin d →₀ ℕ)} (hPC : (P ∩ C).Nonempty) (v : Fin d →₀ ℕ) :
    IsCPSemigroup C P (multiplicityRoot C m v) := by
  obtain ⟨p, hpP, hpC⟩ := hPC
  rw [isCPSemigroup_iff]
  refine ⟨isCSemigroup_multiplicityRoot hfis v, fun s hs hs0 ↦ ?_⟩
  rcases (mem_multiplicityRoot_iff (m := m)).mp hs with rfl | ⟨hsC, hvs⟩
  · exact (hs0 rfl).elim
  · refine ⟨p, hpP, (mem_multiplicityRoot_iff (m := m)).mpr (.inr ⟨add_mem hsC hpC, ?_⟩)⟩
    rw [map_add]
    exact le_trans hvs (le_add_of_nonneg_right (m.zero_le (m.toSyn p)))

theorem le_multiplicityRoot_of_multiplicity_eq {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S)
    {v : Fin d →₀ ℕ} (hv : multiplicity m S = v) :
    S ≤ multiplicityRoot C m v := by
  intro s hs
  by_cases hs0 : s = 0
  · subst hs0; exact zero_mem _
  · exact (mem_multiplicityRoot_iff (m := m)).mpr
      (.inr ⟨hS.le hs, hv ▸ multiplicity_le_of_mem m hs hs0⟩)

end OrdinaryAndMultiplicityRoot

section RootedTreeFromParentRank

/-- **Parent-rank rooted tree criterion**: any digraph `D` on an arbitrary vertex type `V` whose
arcs point from every non-root `u ≠ r` to `parent u` with strictly decreasing `rank` is a
reversed `Digraph.IsRootedTree` with a tree underlying simple graph, unique sink `r`, unique
hitting times to `r`, and universal directed reachability to `r`. -/
theorem isRootedTree_reverse_of_parent_rank {V : Type*} (D : Digraph V) (r : V)
    (parent : V → V) (rank : V → ℕ)
    (hadj : ∀ u v, D.Adj u v ↔ u ≠ r ∧ v = parent u)
    (hrank : ∀ v, v ≠ r → rank (parent v) < rank v) :
    D.reverse.IsRootedTree ∧ D.toSimpleGraphInclusive.IsTree ∧
      (∀ v, D.IsSink v ↔ v = r) ∧
      (∀ v, ∃! n : ℕ, parent^[n] v = r ∧ ∀ k < n, parent^[k] v ≠ r) ∧
      ∀ v, Relation.ReflTransGen D.Adj v r := by
  have hadj' : ∀ u v, D.Adj u v ↔ u ≠ r ∧ parent u = v :=
    fun u v ↦ (hadj u v).trans (and_congr_right fun _ ↦ eq_comm)
  have hrooted := Digraph.isRootedTree_reverse_of_parentMap D r parent rank hadj' hrank
  have htree := Digraph.isTree_toSimpleGraphInclusive_of_parentMap D r parent rank hadj' hrank
  have hiter : ∀ (m : ℕ) (v : V), rank v = m →
      (∃ n : ℕ, parent^[n] v = r ∧ ∀ k < n, parent^[k] v ≠ r) ∧
        Relation.ReflTransGen D.Adj v r := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro v hrv
      by_cases hvr : v = r
      · subst hvr; exact ⟨⟨0, rfl, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩, .refl⟩
      · obtain ⟨⟨n, hn_eq, hn_lt⟩, hreach_pv⟩ :=
          ih (rank (parent v)) (hrv ▸ hrank v hvr) (parent v) rfl
        refine ⟨⟨n + 1, ?_, ?_⟩, .head ((hadj v (parent v)).mpr ⟨hvr, rfl⟩) hreach_pv⟩
        · simpa only [Function.iterate_succ_apply] using hn_eq
        · intro k hk
          cases k with
          | zero => exact hvr
          | succ k' =>
            simpa only [Function.iterate_succ_apply] using hn_lt k' (Nat.lt_of_succ_lt_succ hk)
  have hex_uniq : ∀ v, ∃! n : ℕ, parent^[n] v = r ∧ ∀ k < n, parent^[k] v ≠ r := by
    intro v
    obtain ⟨n, hn_eq, hn_lt⟩ := (hiter (rank v) v rfl).1
    refine ⟨n, ⟨hn_eq, hn_lt⟩, fun n' ⟨hn'_eq, hn'_lt⟩ ↦ ?_⟩
    rcases lt_trichotomy n n' with hlt | rfl | hgt
    · exact absurd hn_eq (hn'_lt n hlt)
    · rfl
    · exact absurd hn'_eq (hn_lt n' hgt)
  have hsink : ∀ v, D.IsSink v ↔ v = r := by
    intro v
    rw [Digraph.isSink_iff]
    refine ⟨fun h ↦ by_contra fun hvr ↦ h (parent v) ((hadj v (parent v)).mpr ⟨hvr, rfl⟩),
      fun hvr _ hw ↦ ((hadj v _).mp hw).1 hvr⟩
  exact ⟨hrooted, htree, hsink, hex_uniq, fun v ↦ (hiter (rank v) v rfl).2⟩

end RootedTreeFromParentRank

end Papers.arxiv_2510_13612
