module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Tyagi, "Multiplicative Modular Nim
   (MuM)", arXiv:2507.08830 (v1), https://arxiv.org/abs/2507.08830. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import PaperLib.Combinatorics.SubtractionGame.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod

/-!
# Multiplicative Modular Nim for Prime Moduli

This module formalizes Section 3 ("Multiplicative Modular Nim (MuM)") of Satyam Tyagi's
*Multiplicative Modular Nim (MuM)* (`arXiv:2507.08830v1`) under standard Lean axioms, together
with the distinction between literal turn-consuming product consolidation and repaired compound
consolidation on stranded positions:

1. **Valid positions and modular product (`IsValidMuMPos`, `MuMPos`, `prodZMod`)**:
   - Positions for modulus `p` are finite multisets `H : Multiset ℕ` of positive integers none of
     which is divisible by `p`, equipped with the modular product `prodZMod H : ZMod p`.
2. **Subtraction moves (`MuMSubRel`, `mumSubDigraph`)**:
   - A legal subtraction move picks a heap `h ∈ H` and an integer `1 ≤ r < p` with `r < h` and
     `¬ p ∣ (h - r)`, replacing `h` by `h - r`.
   - `mumSubDigraph p` has well-founded reverse adjacency (`mumSubDigraph_wellFounded_flip`, via
     total heap sum) and finite out-neighborhoods (`mumSubDigraph_isOutLocallyFinite`).
3. **Stranded positions and product consolidation (`IsStranded`, `mumFullDigraph`,
   `mumCompoundDigraph`)**:
   - A position `H` is stranded if `H.prodZMod ≠ 1`, every heap satisfies `h < p`, and no legal
     subtraction move reaches `prodZMod = 1`.
   - For prime `p`, every stranded position has at least two heaps (`two_le_card_of_isStranded`),
     ensuring well-foundedness of reverse adjacency for both literal turn-consuming consolidation
     `mumFullDigraph p` (`mumFullDigraph_wellFounded_flip`) and compound consolidation
     `mumCompoundDigraph p` (`mumCompoundDigraph_wellFounded_flip`) via lexicographic order on
     `(H.1.card, H.1.sum)`.
4. **Bouton-style winning/losing transitions and P-position characterizations**:
   - `winning_to_losing` (and `winning_to_losing_full`, `winning_to_losing_compound`): when `p` is
     prime, `H.prodZMod ≠ 1`, and some heap exceeds `p`, a legal subtraction move reaches
     `prodZMod = 1`.
   - `losing_to_winning` (and `losing_to_winning_full`, `losing_to_winning_compound`): when `p` is
     prime and `H.prodZMod = 1`, every move leads to `prodZMod ≠ 1`.
   - `isPPosition_mumCompoundDigraph_iff`: under compound consolidation, a position `H` is a
     P-position if and only if `H.prodZMod = 1`.
   - `isPPosition_mumFullDigraph_iff_of_invariant`: under literal turn-consuming consolidation,
     `IsPPosition` agrees with `prodZMod = 1` on any forward-invariant subset containing no
     stranded positions (including globally for `p = 2` and `p = 3`, and on `{H | H.1.card ≤ 1}`
     for every prime `p`).
5. **Worked example and consolidation counterexamples (`p = 5`)**:
   - `example_three_five_mod_five`: formalizes the worked game `{6, 6, 6} → {6, 6, 2} → {6, 3, 2}`
     and the stranded consolidation `{2, 2, 2} → {6}` (compound) vs `{2, 2, 2} → {8} → {6}`
     (turn-consuming).
   - `example_two_two_two_all_sub_moves_prod_four`: directly witnesses that at `p = 5`, every
     legal subtraction move from `{2, 2, 2}` yields modular product `4`.
   - `erratum_two_two_isPPosition`, `erratum_two_three_isNPosition`,
     `erratum_consolidation_passes_winning_state`, and
     `not_isPPosition_mumFullDigraph_iff_prodZMod_eq_one`: formal counterexamples and universal
     disproof showing that under literal turn-consuming consolidation (`mumFullDigraph 5`),
     `{2, 2}` has `prodZMod = 4 ≠ 1` yet is a P-position, `{2, 3}` has `prodZMod = 1` yet is an
     N-position, and `{2, 2, 2}` consolidates to `{8}`, which is an N-position with winning move
     to `{6}`.
6. **Single-heap subtraction game `Sub(k)` and translated variant**:
   - `subtractionSG_Icc_one`, `grundy_subtractionDigraph_eq`, `isPPosition_subGame_iff`: solves
     the single-heap subtraction game `Sub(k)` with reductions in `1, ..., k` and terminal `0`,
     showing `subtractionSG (Set.Icc 1 k) h = h % (k + 1)` and P-positions `h % (k + 1) = 0`.
   - `translatedSubDigraph`, `translatedSubDigraphIso`, `grundy_translatedSubDigraph_eq`,
     `isPPosition_translatedSubDigraph_iff`, `isPPosition_translatedSubDigraph_iff_mod_eq_one`:
     establishes the offset isomorphism `h ↦ h - 1` for the translated single-heap game with
     terminal `1`, giving Grundy value `(h - 1) % (k + 1)` and P-positions `h % (k + 1) = 1`
     (for `0 < k`).

## Main declarations

- `IsValidMuMPos`, `MuMPos`, `prodZMod`, `prodZMod_ne_zero`
- `MuMSubRel`, `mumSubDigraph`, `mumSubDigraph_wellFounded_flip`, `mumSubDigraph_isOutLocallyFinite`
- `IsStranded`, `two_le_card_of_isStranded`
- `mumFullDigraph`, `mumFullDigraph_wellFounded_flip`, `mumFullDigraph_isOutLocallyFinite`
- `mumCompoundDigraph`, `mumCompoundDigraph_wellFounded_flip`,
  `mumCompoundDigraph_isOutLocallyFinite`
- `winning_to_losing`, `winning_to_losing_full`, `winning_to_losing_compound`
- `losing_to_winning`, `losing_to_winning_full`, `losing_to_winning_compound`
- `isPPosition_mumCompoundDigraph_iff`, `isNPosition_mumCompoundDigraph_iff`
- `winning_to_losing_full_of_not_isStranded`, `isPPosition_mumFullDigraph_iff_of_invariant`,
  `isPPosition_mumFullDigraph_two_iff`, `isPPosition_mumFullDigraph_three_iff`,
  `isPPosition_mumFullDigraph_iff_of_card_le_one`,
  `isPPosition_mumFullDigraph_iff_of_invariant_nonvacuity`
- `example_three_five_mod_five`, `example_two_two_two_all_sub_moves_prod_four`,
  `erratum_two_two_isPPosition`, `erratum_two_three_isNPosition`,
  `erratum_consolidation_passes_winning_state`,
  `not_isPPosition_mumFullDigraph_iff_prodZMod_eq_one`
- `subtractionSG_Icc_one`, `grundy_subtractionDigraph_eq`, `isPPosition_subGame_iff`,
  `translatedSubDigraph`, `translatedSubDigraphIso`, `grundy_translatedSubDigraph_eq`,
  `isPPosition_translatedSubDigraph_iff`, `isPPosition_translatedSubDigraph_iff_mod_eq_one`

## Source correspondence

- `myarticle.tex`:
  - Section 3.1: `IsValidMuMPos`, `MuMPos`, `prodZMod`, `MuMSubRel`,
    `mumSubDigraph`.
  - Section 3.2: `winning_to_losing`
    and `losing_to_winning`.
  - Section 3.3: `IsStranded`, `mumFullDigraph`,
    `mumCompoundDigraph`, `isPPosition_mumCompoundDigraph_iff`, `example_three_five_mod_five`,
    `example_two_two_two_all_sub_moves_prod_four`, `isPPosition_subGame_iff`, and
    `isPPosition_translatedSubDigraph_iff_mod_eq_one`.

## Formalization Notes

- In `myarticle.tex` (Section 3.3, Definition of Product
  Consolidation), defining consolidation on a stranded position as a standalone turn replacing
  `{h₁, ..., hₙ}` by `{∏ hᵢ}` preserves the non-unit modular product while consuming a turn.
  For `p = 5`, `{2, 2}` has product `4 ≢ 1 (mod 5)` yet is a P-position
  (`erratum_two_two_isPPosition`, yielding the universal disproof
  `not_isPPosition_mumFullDigraph_iff_prodZMod_eq_one`), `{2, 3}` has product `6 ≡ 1 (mod 5)` yet
  is an N-position (`erratum_two_three_isNPosition`), and `{2, 2, 2}` consolidates to `{8}`, which
  is an N-position (`erratum_consolidation_passes_winning_state`). Compounding consolidation with an
  immediate subtraction move from `{∏ hᵢ}` (`mumCompoundDigraph`) restores the exact P-position
  characterization `H.prodZMod = 1` (`isPPosition_mumCompoundDigraph_iff`).
-/

namespace Papers.arxiv_2507_08830

public section

open Function

/-! ### 1. Valid MuM positions and modular product -/

/-- A multiset `H` of natural numbers is a valid MuM position for modulus `p` if every heap is
at least `1` and not divisible by `p`. -/
@[expose] def IsValidMuMPos (p : ℕ) (H : Multiset ℕ) : Prop :=
  ∀ h ∈ H, 1 ≤ h ∧ ¬ p ∣ h

/-- Definitional unfolding of `IsValidMuMPos`. -/
lemma isValidMuMPos_def (p : ℕ) (H : Multiset ℕ) :
    IsValidMuMPos p H = ∀ h ∈ H, 1 ≤ h ∧ ¬ p ∣ h := rfl

/-- Membership characterization of `IsValidMuMPos`. -/
@[simp]
theorem isValidMuMPos_iff {p : ℕ} {H : Multiset ℕ} :
    IsValidMuMPos p H ↔ ∀ h ∈ H, 1 ≤ h ∧ ¬ p ∣ h := .rfl

/-- The empty multiset is a valid MuM position for any modulus `p`. -/
theorem isValidMuMPos_zero (p : ℕ) : IsValidMuMPos p 0 := by
  intro h hh
  exact absurd hh (Multiset.notMem_zero h)

/-- Prepending a heap `a` to `H` preserves validity if and only if `1 ≤ a`, `¬ p ∣ a`, and
`IsValidMuMPos p H`. -/
theorem isValidMuMPos_cons {p a : ℕ} {H : Multiset ℕ} :
    IsValidMuMPos p (a ::ₘ H) ↔ (1 ≤ a ∧ ¬ p ∣ a) ∧ IsValidMuMPos p H := by
  simp only [isValidMuMPos_iff, Multiset.mem_cons]
  constructor
  · intro h
    exact ⟨h a (.inl rfl), fun x hx ↦ h x (.inr hx)⟩
  · rintro ⟨ha, hH⟩ x (rfl | hx)
    · exact ha
    · exact hH x hx

private lemma multiset_singleton_eq (a : ℕ) : ({a} : Multiset ℕ) = a ::ₘ 0 := rfl

/-- A singleton multiset `{a}` is valid for modulus `p` if and only if `1 ≤ a` and `¬ p ∣ a`. -/
theorem isValidMuMPos_singleton {p a : ℕ} :
    IsValidMuMPos p {a} ↔ 1 ≤ a ∧ ¬ p ∣ a := by
  rw [multiset_singleton_eq, isValidMuMPos_cons, and_iff_left (isValidMuMPos_zero p)]

/-- Every heap in a valid MuM position is at least `1`. -/
theorem IsValidMuMPos.pos {p : ℕ} {H : Multiset ℕ} (hH : IsValidMuMPos p H)
    {h : ℕ} (hh : h ∈ H) : 1 ≤ h :=
  (hH h hh).1

/-- No heap in a valid MuM position is divisible by the modulus `p`. -/
theorem IsValidMuMPos.not_dvd {p : ℕ} {H : Multiset ℕ} (hH : IsValidMuMPos p H)
    {h : ℕ} (hh : h ∈ H) : ¬ p ∣ h :=
  (hH h hh).2

/-- Erasing a heap from a valid MuM position preserves validity. -/
theorem IsValidMuMPos.erase {p : ℕ} {H : Multiset ℕ} (hH : IsValidMuMPos p H) (a : ℕ) :
    IsValidMuMPos p (H.erase a) :=
  fun h hh ↦ hH h (Multiset.mem_of_mem_erase hh)

/-- Adding a valid heap to a valid MuM position yields a valid MuM position. -/
theorem IsValidMuMPos.cons {p a : ℕ} {H : Multiset ℕ} (ha1 : 1 ≤ a) (hap : ¬ p ∣ a)
    (hH : IsValidMuMPos p H) : IsValidMuMPos p (a ::ₘ H) :=
  isValidMuMPos_cons.mpr ⟨⟨ha1, hap⟩, hH⟩

/-- The product of all heaps in a valid MuM position is at least `1`. -/
theorem IsValidMuMPos.prod_pos {p : ℕ} {H : Multiset ℕ} (hH : IsValidMuMPos p H) :
    1 ≤ H.prod := by
  induction H using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [isValidMuMPos_cons] at hH
    rw [Multiset.prod_cons]
    exact Nat.mul_pos hH.1.1 (ih hH.2)

/-- For a prime modulus `p`, the product of all heaps in a valid MuM position is not divisible
by `p`. -/
theorem IsValidMuMPos.not_dvd_prod {p : ℕ} [hp : Fact p.Prime] {H : Multiset ℕ}
    (hH : IsValidMuMPos p H) : ¬ p ∣ H.prod := by
  induction H using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero]
    exact hp.out.not_dvd_one
  | cons a s ih =>
    rw [isValidMuMPos_cons] at hH
    rw [Multiset.prod_cons, hp.out.dvd_mul]
    push Not
    exact ⟨hH.1.2, ih hH.2⟩

/-- For a prime modulus `p`, consolidating a valid MuM position `H` into the singleton multiset
`{H.prod}` produces a valid MuM position. -/
theorem IsValidMuMPos.singleton_prod {p : ℕ} [Fact p.Prime] {H : Multiset ℕ}
    (hH : IsValidMuMPos p H) : IsValidMuMPos p {H.prod} :=
  isValidMuMPos_singleton.mpr ⟨hH.prod_pos, hH.not_dvd_prod⟩

/-- A valid MuM position for modulus `p`, pairing a finite multiset `val : Multiset ℕ` with its
validity proof `property : IsValidMuMPos p val`. -/
@[ext]
structure MuMPos (p : ℕ) : Type where
  /-- The underlying multiset of heap sizes. -/
  val : Multiset ℕ
  /-- Validity invariant: all heaps are positive and not divisible by `p`. -/
  property : IsValidMuMPos p val

instance instInhabitedMuMPos (p : ℕ) : Inhabited (MuMPos p) :=
  ⟨⟨0, isValidMuMPos_zero p⟩⟩

namespace MuMPos

/-- Injectivity of the underlying multiset projection on `MuMPos p`. -/
theorem val_injective (p : ℕ) : Function.Injective (fun H : MuMPos p ↦ H.1) :=
  fun _ _ h ↦ MuMPos.ext h

/-- The product of all heap sizes in `H : MuMPos p`, reduced modulo `p`. -/
@[expose] def prodZMod {p : ℕ} (H : MuMPos p) : ZMod p :=
  (H.1.prod : ZMod p)

end MuMPos

export MuMPos (prodZMod)

/-- Definitional unfolding of `prodZMod`. -/
lemma prodZMod_def {p : ℕ} (H : MuMPos p) : H.prodZMod = (H.1.prod : ZMod p) := rfl

/-- Evaluation of `prodZMod` on an explicit constructor `⟨H, hH⟩`. -/
@[simp, grind =]
theorem prodZMod_mk {p : ℕ} (H : Multiset ℕ) (hH : IsValidMuMPos p H) :
    prodZMod ⟨H, hH⟩ = (H.prod : ZMod p) := rfl

/-- For a prime modulus `p`, `H.prodZMod` is nonzero for every valid MuM position `H`. -/
theorem prodZMod_ne_zero {p : ℕ} [Fact p.Prime] (H : MuMPos p) : H.prodZMod ≠ 0 := by
  rw [prodZMod_def, ne_eq, ZMod.natCast_eq_zero_iff]
  exact H.2.not_dvd_prod

/-! ### 2. Legal subtraction moves and `mumSubDigraph` -/

/-- Legal single-heap subtraction relation on multisets for modulus `p`: `H'` is obtained from `H`
by choosing `h ∈ H` and `1 ≤ r < p` with `r < h` and `¬ p ∣ (h - r)`, and replacing `h` with
`h - r`. -/
@[expose] def MuMSubRel (p : ℕ) (H H' : Multiset ℕ) : Prop :=
  ∃ h ∈ H, ∃ r : ℕ, 1 ≤ r ∧ r < p ∧ r < h ∧ ¬ p ∣ (h - r) ∧ H' = (h - r) ::ₘ (H.erase h)

/-- Definitional unfolding of `MuMSubRel`. -/
lemma mumSubRel_def (p : ℕ) (H H' : Multiset ℕ) :
    MuMSubRel p H H' =
      ∃ h ∈ H, ∃ r : ℕ, 1 ≤ r ∧ r < p ∧ r < h ∧ ¬ p ∣ (h - r) ∧ H' = (h - r) ::ₘ (H.erase h) :=
  rfl

/-- A legal subtraction move preserves validity of MuM positions. -/
theorem IsValidMuMPos.of_mumSubRel {p : ℕ} {H H' : Multiset ℕ} (hH : IsValidMuMPos p H)
    (hmove : MuMSubRel p H H') : IsValidMuMPos p H' := by
  rcases hmove with ⟨_, _, r, _, _, hrh, hndvd, rfl⟩
  exact (hH.erase _).cons (by omega) hndvd

/-- The game digraph on `MuMPos p` whose arcs are legal single-heap subtraction moves. -/
@[expose] def mumSubDigraph (p : ℕ) : Digraph (MuMPos p) where
  Adj H H' := MuMSubRel p H.1 H'.1

/-- Adjacency characterization for `mumSubDigraph`. -/
@[simp]
theorem mumSubDigraph_adj {p : ℕ} {H H' : MuMPos p} :
    (mumSubDigraph p).Adj H H' ↔ MuMSubRel p H.1 H'.1 := .rfl

/-- Every legal subtraction move strictly decreases the total sum of heap sizes. -/
theorem mumSubDigraph_sum_lt {p : ℕ} {H H' : MuMPos p}
    (hadj : (mumSubDigraph p).Adj H H') : H'.1.sum < H.1.sum := by
  rcases hadj with ⟨h, hh, r, hr1, _, hrh, _, hHeq⟩
  have hsumH : H.1.sum = h + (H.1.erase h).sum := by
    conv_lhs => rw [← Multiset.cons_erase hh, Multiset.sum_cons]
  rw [hHeq, Multiset.sum_cons, hsumH]
  omega

/-- Every legal subtraction move preserves the number of heaps. -/
theorem mumSubDigraph_card_eq {p : ℕ} {H H' : MuMPos p}
    (hadj : (mumSubDigraph p).Adj H H') : H'.1.card = H.1.card := by
  rcases hadj with ⟨h, hh, _, _, _, _, _, hHeq⟩
  rw [hHeq, Multiset.card_cons, Multiset.card_erase_add_one hh]

/-- The reverse move relation of `mumSubDigraph p` is well-founded for every modulus `p`. -/
theorem mumSubDigraph_wellFounded_flip (p : ℕ) :
    WellFounded (flip (mumSubDigraph p).Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun H : MuMPos p ↦ H.1.sum) mumSubDigraph_sum_lt

/-- Every position in `mumSubDigraph p` has finitely many legal subtraction moves. -/
theorem mumSubDigraph_isOutLocallyFinite (p : ℕ) :
    (mumSubDigraph p).IsOutLocallyFinite := by
  classical
  intro H
  let S : Finset (Multiset ℕ) :=
    (H.1.toFinset ×ˢ Finset.range p).image fun hr ↦ (hr.1 - hr.2) ::ₘ (H.1.erase hr.1)
  have hsub :
      (fun X : MuMPos p ↦ X.1) '' (mumSubDigraph p).outNeighborSet H ⊆ (S : Set (Multiset ℕ)) := by
    rintro _ ⟨H', ⟨h, hh, r, _, hrp, _, _, hHeq⟩, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(h, r), Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr hh,
      Finset.mem_range.mpr hrp⟩, hHeq.symm⟩
  exact (S.finite_toSet.subset hsub).of_finite_image (MuMPos.val_injective p).injOn

/-! ### 3. Stranded positions and product consolidation -/

/-- A valid MuM position `H` is *stranded* if `H.prodZMod ≠ 1`, every heap in `H` is strictly
smaller than `p`, and no legal subtraction move from `H` reaches a position with `prodZMod = 1`. -/
@[expose] def IsStranded (p : ℕ) (H : MuMPos p) : Prop :=
  H.prodZMod ≠ 1 ∧ (∀ h ∈ H.1, h < p) ∧ (∀ H', (mumSubDigraph p).Adj H H' → H'.prodZMod ≠ 1)

/-- Definitional unfolding of `IsStranded`. -/
lemma isStranded_def (p : ℕ) (H : MuMPos p) :
    IsStranded p H =
      (H.prodZMod ≠ 1 ∧ (∀ h ∈ H.1, h < p) ∧
        (∀ H', (mumSubDigraph p).Adj H H' → H'.prodZMod ≠ 1)) :=
  rfl

/-- For a prime modulus `p`, every stranded position contains at least two heaps. -/
theorem two_le_card_of_isStranded {p : ℕ} [hp : Fact p.Prime] {H : MuMPos p}
    (hstr : IsStranded p H) : 2 ≤ H.1.card := by
  by_contra hlt
  have hle : H.1.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hcard0 | hcard1
  · rw [Multiset.card_eq_zero] at hcard0
    apply hstr.1
    rw [prodZMod_def, hcard0, Multiset.prod_zero, Nat.cast_one]
  · obtain ⟨h, hh⟩ := Multiset.card_eq_one.mp hcard1
    have hmem : h ∈ H.1 := hh ▸ Multiset.mem_singleton_self h
    have hh1 : 1 ≤ h := H.2.pos hmem
    have hhp : h < p := hstr.2.1 h hmem
    have hne1 : h ≠ 1 := by
      rintro rfl
      apply hstr.1
      rw [prodZMod_def, hh, Multiset.prod_singleton, Nat.cast_one]
    have h1lt : 1 < h := by omega
    let H' : MuMPos p := ⟨{1}, isValidMuMPos_singleton.mpr ⟨le_rfl, hp.out.not_dvd_one⟩⟩
    have hadj : (mumSubDigraph p).Adj H H' := by
      refine ⟨h, hmem, h - 1, by omega, by omega, by omega, ?_, ?_⟩
      · have hsub : h - (h - 1) = 1 := by omega
        rw [hsub]
        exact hp.out.not_dvd_one
      · have hsub : h - (h - 1) = 1 := by omega
        rw [hsub, hh, multiset_singleton_eq, Multiset.erase_cons_head]
        rfl
    have hP' : H'.prodZMod = 1 := by
      rw [prodZMod_mk, Multiset.prod_singleton, Nat.cast_one]
    exact hstr.2.2 H' hadj hP'

/-- The game digraph for MuM with literal turn-consuming product consolidation: from a stranded
position `H`, a player may spend a turn replacing `H` with the singleton `{H.1.prod}`. -/
@[expose] def mumFullDigraph (p : ℕ) : Digraph (MuMPos p) where
  Adj H H' := (mumSubDigraph p).Adj H H' ∨ (IsStranded p H ∧ H'.1 = {H.1.prod})

/-- Adjacency characterization for `mumFullDigraph`. -/
@[simp]
theorem mumFullDigraph_adj {p : ℕ} {H H' : MuMPos p} :
    (mumFullDigraph p).Adj H H' ↔
      (mumSubDigraph p).Adj H H' ∨ (IsStranded p H ∧ H'.1 = {H.1.prod}) :=
  .rfl

/-- For a prime modulus `p`, the reverse move relation of `mumFullDigraph p` is well-founded
via lexicographic descent on `(H.1.card, H.1.sum)`. -/
theorem mumFullDigraph_wellFounded_flip (p : ℕ) [Fact p.Prime] :
    WellFounded (flip (mumFullDigraph p).Adj) := by
  let f : MuMPos p → ℕ × ℕ := fun H ↦ (H.1.card, H.1.sum)
  have hwfLex : WellFounded (Prod.Lex (· < ·) (· < ·)) :=
    WellFounded.prod_lex (wellFounded_lt (α := ℕ)) (wellFounded_lt (α := ℕ))
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) f) ?_ (InvImage.wf f hwfLex)
  intro H' H hadj
  change Prod.Lex (· < ·) (· < ·) (H'.1.card, H'.1.sum) (H.1.card, H.1.sum)
  rcases hadj with hsub | ⟨hstr, hHeq⟩
  · rw [mumSubDigraph_card_eq hsub]
    exact Prod.Lex.right _ (mumSubDigraph_sum_lt hsub)
  · have h2 : 2 ≤ H.1.card := two_le_card_of_isStranded hstr
    have h1 : H'.1.card = 1 := by rw [hHeq, Multiset.card_singleton]
    exact Prod.Lex.left _ _ (by omega)

/-- Every position in `mumFullDigraph p` has finitely many legal moves. -/
theorem mumFullDigraph_isOutLocallyFinite (p : ℕ) :
    (mumFullDigraph p).IsOutLocallyFinite := by
  intro H
  have hsub : (mumFullDigraph p).outNeighborSet H ⊆
      (mumSubDigraph p).outNeighborSet H ∪ {H' : MuMPos p | H'.1 = {H.1.prod}} := by
    intro H' hH'
    rcases hH' with h1 | ⟨_, h2⟩
    · exact .inl h1
    · exact .inr h2
  have hsing : {H' : MuMPos p | H'.1 = {H.1.prod}}.Subsingleton := by
    intro H₁ h₁ H₂ h₂
    exact MuMPos.ext (h₁.trans h₂.symm)
  exact ((mumSubDigraph_isOutLocallyFinite p H).union hsing.finite).subset hsub

/-- The game digraph for MuM with repaired compound consolidation: from a stranded position `H`,
a player consolidates `H` to `Hc` with `Hc.1 = {H.1.prod}` and immediately performs a legal
subtraction move from `Hc` to `H'`. -/
@[expose] def mumCompoundDigraph (p : ℕ) : Digraph (MuMPos p) where
  Adj H H' :=
    (mumSubDigraph p).Adj H H' ∨
      (IsStranded p H ∧ ∃ Hc : MuMPos p, Hc.1 = {H.1.prod} ∧ (mumSubDigraph p).Adj Hc H')

/-- Adjacency characterization for `mumCompoundDigraph`. -/
@[simp]
theorem mumCompoundDigraph_adj {p : ℕ} {H H' : MuMPos p} :
    (mumCompoundDigraph p).Adj H H' ↔
      (mumSubDigraph p).Adj H H' ∨
        (IsStranded p H ∧ ∃ Hc : MuMPos p, Hc.1 = {H.1.prod} ∧ (mumSubDigraph p).Adj Hc H') :=
  .rfl

/-- For a prime modulus `p`, the reverse move relation of `mumCompoundDigraph p` is well-founded
via lexicographic descent on `(H.1.card, H.1.sum)`. -/
theorem mumCompoundDigraph_wellFounded_flip (p : ℕ) [Fact p.Prime] :
    WellFounded (flip (mumCompoundDigraph p).Adj) := by
  let f : MuMPos p → ℕ × ℕ := fun H ↦ (H.1.card, H.1.sum)
  have hwfLex : WellFounded (Prod.Lex (· < ·) (· < ·)) :=
    WellFounded.prod_lex (wellFounded_lt (α := ℕ)) (wellFounded_lt (α := ℕ))
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) f) ?_ (InvImage.wf f hwfLex)
  intro H' H hadj
  change Prod.Lex (· < ·) (· < ·) (H'.1.card, H'.1.sum) (H.1.card, H.1.sum)
  rcases hadj with hsub | ⟨hstr, Hc, hHc, hadjc⟩
  · rw [mumSubDigraph_card_eq hsub]
    exact Prod.Lex.right _ (mumSubDigraph_sum_lt hsub)
  · have h2 : 2 ≤ H.1.card := two_le_card_of_isStranded hstr
    have h1 : H'.1.card = 1 := by
      rw [mumSubDigraph_card_eq hadjc, hHc, Multiset.card_singleton]
    exact Prod.Lex.left _ _ (by omega)

/-- Every position in `mumCompoundDigraph p` has finitely many legal moves. -/
theorem mumCompoundDigraph_isOutLocallyFinite (p : ℕ) :
    (mumCompoundDigraph p).IsOutLocallyFinite := by
  classical
  intro H
  have hfinC :
      {H' : MuMPos p | ∃ Hc : MuMPos p, Hc.1 = {H.1.prod} ∧ (mumSubDigraph p).Adj Hc H'}.Finite :=
    by
    by_cases hv : IsValidMuMPos p {H.1.prod}
    · let Hc₀ : MuMPos p := ⟨{H.1.prod}, hv⟩
      have hsub :
          {H' : MuMPos p | ∃ Hc : MuMPos p, Hc.1 = {H.1.prod} ∧ (mumSubDigraph p).Adj Hc H'} ⊆
            (mumSubDigraph p).outNeighborSet Hc₀ := by
        rintro H' ⟨Hc, hHc, hadj⟩
        have hEq : Hc = Hc₀ := MuMPos.ext hHc
        exact hEq ▸ hadj
      exact (mumSubDigraph_isOutLocallyFinite p Hc₀).subset hsub
    · have hemp :
          {H' : MuMPos p | ∃ Hc : MuMPos p, Hc.1 = {H.1.prod} ∧ (mumSubDigraph p).Adj Hc H'} =
            ∅ := by
        ext H'
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro Hc hHc _
        exact hv (hHc ▸ Hc.2)
      rw [hemp]
      exact Set.finite_empty
  have hsub : (mumCompoundDigraph p).outNeighborSet H ⊆
      (mumSubDigraph p).outNeighborSet H ∪
        {H' : MuMPos p | ∃ Hc : MuMPos p, Hc.1 = {H.1.prod} ∧ (mumSubDigraph p).Adj Hc H'} := by
    intro H' hH'
    rcases hH' with h1 | ⟨_, h2⟩
    · exact .inl h1
    · exact .inr h2
  exact ((mumSubDigraph_isOutLocallyFinite p H).union hfinC).subset hsub

/-! ### 4. Bouton-style transitions and P-position characterizations -/

/-- If `p` is prime, `H.prodZMod ≠ 1`, and some heap in `H` exceeds `p`, then there is a legal
subtraction move from `H` to a position `H'` with `H'.prodZMod = 1`. -/
theorem winning_to_losing {p : ℕ} [Fact p.Prime] {H : MuMPos p}
    (hP : H.prodZMod ≠ 1) (hgt : ∃ h ∈ H.1, p < h) :
    ∃ H', (mumSubDigraph p).Adj H H' ∧ H'.prodZMod = 1 := by
  obtain ⟨h, hh, hph⟩ := hgt
  let m : ZMod p := ((H.1.erase h).prod : ZMod p)
  have hm_ne : m ≠ 0 := prodZMod_ne_zero ⟨H.1.erase h, H.2.erase h⟩
  have hprod_eq : H.prodZMod = (h : ZMod p) * m := by
    rw [prodZMod_def]
    conv_lhs => rw [← Multiset.cons_erase hh, Multiset.prod_cons, Nat.cast_mul]
  let r : ℕ := ((h : ZMod p) - m⁻¹).val
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have hval0 : ((h : ZMod p) - m⁻¹).val = 0 := by omega
    rw [ZMod.val_eq_zero] at hval0
    have hh_eq : (h : ZMod p) = m⁻¹ := sub_eq_zero.mp hval0
    apply hP
    rw [hprod_eq, hh_eq, inv_mul_cancel₀ hm_ne]
  have hrp : r < p := ZMod.val_lt _
  have hrh : r < h := lt_trans hrp hph
  have hcast : ((h - r : ℕ) : ZMod p) = m⁻¹ := by
    rw [Nat.cast_sub (le_of_lt hrh)]
    have hr_cast : (r : ZMod p) = (h : ZMod p) - m⁻¹ := ZMod.natCast_zmod_val _
    rw [hr_cast]
    ring
  have hndvd : ¬ p ∣ (h - r) := by
    rw [← ZMod.natCast_eq_zero_iff, hcast]
    exact inv_ne_zero hm_ne
  have hmove : MuMSubRel p H.1 ((h - r) ::ₘ H.1.erase h) :=
    ⟨h, hh, r, hr1, hrp, hrh, hndvd, rfl⟩
  let H' : MuMPos p := ⟨(h - r) ::ₘ H.1.erase h, H.2.of_mumSubRel hmove⟩
  refine ⟨H', hmove, ?_⟩
  rw [prodZMod_mk, Multiset.prod_cons, Nat.cast_mul, hcast]
  exact inv_mul_cancel₀ hm_ne

/-- Corollary of `winning_to_losing` for `mumFullDigraph`. -/
theorem winning_to_losing_full {p : ℕ} [Fact p.Prime] {H : MuMPos p}
    (hP : H.prodZMod ≠ 1) (hgt : ∃ h ∈ H.1, p < h) :
    ∃ H', (mumFullDigraph p).Adj H H' ∧ H'.prodZMod = 1 := by
  obtain ⟨H', hadj, hP'⟩ := winning_to_losing hP hgt
  exact ⟨H', .inl hadj, hP'⟩

/-- Corollary of `winning_to_losing` for `mumCompoundDigraph`. -/
theorem winning_to_losing_compound {p : ℕ} [Fact p.Prime] {H : MuMPos p}
    (hP : H.prodZMod ≠ 1) (hgt : ∃ h ∈ H.1, p < h) :
    ∃ H', (mumCompoundDigraph p).Adj H H' ∧ H'.prodZMod = 1 := by
  obtain ⟨H', hadj, hP'⟩ := winning_to_losing hP hgt
  exact ⟨H', .inl hadj, hP'⟩

/-- If `p` is prime and `H.prodZMod = 1`, then every legal subtraction move from `H` leads to a
position `H'` with `H'.prodZMod ≠ 1`. -/
theorem losing_to_winning {p : ℕ} [Fact p.Prime] {H H' : MuMPos p}
    (hP : H.prodZMod = 1) (hadj : (mumSubDigraph p).Adj H H') : H'.prodZMod ≠ 1 := by
  rcases hadj with ⟨h, hh, r, hr1, hrp, hrh, _, hHeq⟩
  let m : ZMod p := ((H.1.erase h).prod : ZMod p)
  have hm_ne : m ≠ 0 := prodZMod_ne_zero ⟨H.1.erase h, H.2.erase h⟩
  have hprod_eq : (h : ZMod p) * m = 1 := by
    rw [← hP, prodZMod_def]
    conv_rhs => rw [← Multiset.cons_erase hh, Multiset.prod_cons, Nat.cast_mul]
  have hprod'_eq : H'.prodZMod = 1 - (r : ZMod p) * m := by
    rw [prodZMod_def, hHeq, Multiset.prod_cons, Nat.cast_mul, Nat.cast_sub (le_of_lt hrh)]
    change ((h : ZMod p) - (r : ZMod p)) * m = 1 - (r : ZMod p) * m
    rw [sub_mul, hprod_eq]
  intro hP'
  rw [hP'] at hprod'_eq
  have hrm0 : (r : ZMod p) * m = 0 := sub_eq_self.mp hprod'_eq.symm
  have hr0 : (r : ZMod p) = 0 := (mul_eq_zero.mp hrm0).resolve_right hm_ne
  rw [ZMod.natCast_eq_zero_iff] at hr0
  have hle : p ≤ r := Nat.le_of_dvd hr1 hr0
  omega

/-- Every legal move in `mumFullDigraph p` from a position with `H.prodZMod = 1` leads to a
position `H'` with `H'.prodZMod ≠ 1`. -/
theorem losing_to_winning_full {p : ℕ} [Fact p.Prime] {H H' : MuMPos p}
    (hP : H.prodZMod = 1) (hadj : (mumFullDigraph p).Adj H H') : H'.prodZMod ≠ 1 := by
  rcases hadj with hsub | ⟨hstr, _⟩
  · exact losing_to_winning hP hsub
  · exact absurd hP hstr.1

/-- Every legal move in `mumCompoundDigraph p` from a position with `H.prodZMod = 1` leads to a
position `H'` with `H'.prodZMod ≠ 1`. -/
theorem losing_to_winning_compound {p : ℕ} [Fact p.Prime] {H H' : MuMPos p}
    (hP : H.prodZMod = 1) (hadj : (mumCompoundDigraph p).Adj H H') : H'.prodZMod ≠ 1 := by
  rcases hadj with hsub | ⟨hstr, _⟩
  · exact losing_to_winning hP hsub
  · exact absurd hP hstr.1

/-- **Main Kernel Theorem (Repaired Compound Consolidation).** For a prime modulus `p`, a valid
position `H` is a P-position in `mumCompoundDigraph p` if and only if `H.prodZMod = 1`. -/
theorem isPPosition_mumCompoundDigraph_iff {p : ℕ} [hp : Fact p.Prime] (H : MuMPos p) :
    (mumCompoundDigraph p).IsPPosition (mumCompoundDigraph_wellFounded_flip p) H ↔
      H.prodZMod = 1 := by
  refine Digraph.isPPosition_iff_of_kernel (mumCompoundDigraph_wellFounded_flip p)
    (K := fun X : MuMPos p ↦ X.prodZMod = 1)
    (fun _ _ hP hadj ↦ losing_to_winning_compound hP hadj) ?_ H
  intro X hP
  by_cases hgt : ∃ h ∈ X.1, p < h
  · exact winning_to_losing_compound hP hgt
  · have hlt_all : ∀ h ∈ X.1, h < p := by
      intro h hh
      have hle : h ≤ p := not_lt.mp fun hlt ↦ hgt ⟨h, hh, hlt⟩
      have hne : h ≠ p := fun heq ↦ X.2.not_dvd hh (heq ▸ dvd_refl p)
      omega
    by_cases hsub : ∃ X', (mumSubDigraph p).Adj X X' ∧ X'.prodZMod = 1
    · obtain ⟨X', hadj, hP'⟩ := hsub
      exact ⟨X', .inl hadj, hP'⟩
    · have hno : ∀ X', (mumSubDigraph p).Adj X X' → X'.prodZMod ≠ 1 := by
        intro X' hadj hP'
        exact hsub ⟨X', hadj, hP'⟩
      have hstr : IsStranded p X := ⟨hP, hlt_all, hno⟩
      let Xc : MuMPos p := ⟨{X.1.prod}, X.2.singleton_prod⟩
      have hXc_P : Xc.prodZMod ≠ 1 := by
        rw [prodZMod_mk, Multiset.prod_singleton]
        exact hP
      have hn1 : 1 ≤ X.1.prod := X.2.prod_pos
      have hn_ne1 : X.1.prod ≠ 1 := by
        intro heq
        apply hP
        rw [prodZMod_def, heq, Nat.cast_one]
      have h1lt : 1 < X.1.prod := by omega
      have hn_nep : X.1.prod ≠ p := fun heq ↦ X.2.not_dvd_prod (by rw [heq])
      rcases lt_trichotomy X.1.prod p with hnp | hnp | hpn
      · let X' : MuMPos p := ⟨{1}, isValidMuMPos_singleton.mpr ⟨le_rfl, hp.out.not_dvd_one⟩⟩
        have hadjc : (mumSubDigraph p).Adj Xc X' := by
          refine ⟨X.1.prod, Multiset.mem_singleton_self _, X.1.prod - 1,
            by omega, by omega, by omega, ?_, ?_⟩
          · have hsub1 : X.1.prod - (X.1.prod - 1) = 1 := by omega
            rw [hsub1]
            exact hp.out.not_dvd_one
          · have hsub1 : X.1.prod - (X.1.prod - 1) = 1 := by omega
            have her : ({X.1.prod} : Multiset ℕ).erase X.1.prod = 0 :=
              Multiset.erase_cons_head X.1.prod 0
            change ({1} : Multiset ℕ) =
              (X.1.prod - (X.1.prod - 1)) ::ₘ ({X.1.prod} : Multiset ℕ).erase X.1.prod
            rw [hsub1, her]
            rfl
        have hX'_P : X'.prodZMod = 1 := by
          rw [prodZMod_mk, Multiset.prod_singleton, Nat.cast_one]
        exact ⟨X', .inr ⟨hstr, Xc, rfl, hadjc⟩, hX'_P⟩
      · exact absurd hnp hn_nep
      · obtain ⟨X', hadjc, hP'⟩ :=
          winning_to_losing hXc_P ⟨X.1.prod, Multiset.mem_singleton_self _, hpn⟩
        exact ⟨X', .inr ⟨hstr, Xc, rfl, hadjc⟩, hP'⟩

/-- N-position characterization in `mumCompoundDigraph p` for a prime modulus `p`. -/
theorem isNPosition_mumCompoundDigraph_iff {p : ℕ} [Fact p.Prime] (H : MuMPos p) :
    (mumCompoundDigraph p).IsNPosition (mumCompoundDigraph_wellFounded_flip p) H ↔
      H.prodZMod ≠ 1 := by
  rw [Digraph.isNPosition_iff_not_isPPosition, isPPosition_mumCompoundDigraph_iff H]

/-- If `p` is prime, `H.prodZMod ≠ 1`, and `H` is not stranded, then there is a legal move in
`mumFullDigraph p` from `H` to a position `H'` with `H'.prodZMod = 1`. -/
theorem winning_to_losing_full_of_not_isStranded {p : ℕ} [Fact p.Prime] {H : MuMPos p}
    (hP : H.prodZMod ≠ 1) (hns : ¬ IsStranded p H) :
    ∃ H', (mumFullDigraph p).Adj H H' ∧ H'.prodZMod = 1 := by
  by_cases hgt : ∃ h ∈ H.1, p < h
  · exact winning_to_losing_full hP hgt
  · have hlt : ∀ h ∈ H.1, h < p := by
      intro h hh
      have hle : h ≤ p := not_lt.mp fun hlt' ↦ hgt ⟨h, hh, hlt'⟩
      have hne : h ≠ p := fun heq ↦ H.2.not_dvd hh (heq ▸ dvd_refl p)
      omega
    by_contra hnone
    apply hns
    exact ⟨hP, hlt, fun H' hadj hP' ↦ hnone ⟨H', .inl hadj, hP'⟩⟩

/-- **Relative Berge Kernel (Turn-Consuming Consolidation).** On any forward-invariant subset `D`
of `MuMPos p` containing no stranded positions, `IsPPosition` in `mumFullDigraph p` agrees with
`H.prodZMod = 1`. -/
theorem isPPosition_mumFullDigraph_iff_of_invariant {p : ℕ} [Fact p.Prime]
    {D : Set (MuMPos p)}
    (hD : ∀ ⦃H H' : MuMPos p⦄, H ∈ D → (mumFullDigraph p).Adj H H' → H' ∈ D)
    (hns : ∀ ⦃H : MuMPos p⦄, H ∈ D → ¬ IsStranded p H)
    {H : MuMPos p} (hH : H ∈ D) :
    (mumFullDigraph p).IsPPosition (mumFullDigraph_wellFounded_flip p) H ↔
      H.prodZMod = 1 :=
  Digraph.isPPosition_iff_of_invariant (mumFullDigraph_wellFounded_flip p) hD
    (fun _ _ _ hP hadj ↦ losing_to_winning_full hP hadj)
    (fun _ hXD hP ↦ winning_to_losing_full_of_not_isStranded hP (hns hXD)) hH

private lemma prod_zmod_two_eq_one (M : Multiset ℕ) (hM : IsValidMuMPos 2 M) :
    (M.prod : ZMod 2) = 1 := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    rw [isValidMuMPos_cons] at hM
    have ha2 : ¬ 2 ∣ a := hM.1.2
    have ha_mod : a % 2 = 1 := by omega
    have ha_z : (a : ZMod 2) = 1 := by
      rw [← Nat.div_add_mod a 2, ha_mod, Nat.cast_add, Nat.cast_mul]
      change ((2 : ℕ) : ZMod 2) * ↑(a / 2) + 1 = 1
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
      rw [h2, zero_mul, zero_add]
    rw [Multiset.prod_cons, Nat.cast_mul, ha_z, ih hM.2, mul_one]

/-- For modulus `p = 2`, every valid position has `H.prodZMod = 1` and is a P-position in
`mumFullDigraph 2`. -/
theorem isPPosition_mumFullDigraph_two_iff (H : MuMPos 2) :
    (mumFullDigraph 2).IsPPosition (mumFullDigraph_wellFounded_flip 2) H ↔
      H.prodZMod = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine isPPosition_mumFullDigraph_iff_of_invariant (D := Set.univ)
    (fun _ _ _ _ ↦ Set.mem_univ _) (fun X _ hstr ↦ ?_) (Set.mem_univ H)
  exact hstr.1 (prod_zmod_two_eq_one X.1 X.2)

private lemma not_isStranded_three (H : MuMPos 3) : ¬ IsStranded 3 H := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rintro ⟨hP, hlt, hno⟩
  have h2mem : (2 : ℕ) ∈ H.1 := by
    by_contra h2
    have hall1 : ∀ h ∈ H.1, h = 1 := by
      intro h hh
      have h1 := H.2.pos hh
      have hlt3 := hlt h hh
      have hne2 : h ≠ 2 := fun heq ↦ h2 (heq ▸ hh)
      omega
    apply hP
    rw [prodZMod_def, Multiset.prod_eq_one hall1, Nat.cast_one]
  let H' : MuMPos 3 := ⟨1 ::ₘ (H.1.erase 2),
    (H.2.erase 2).cons le_rfl Nat.prime_three.not_dvd_one⟩
  have hadj : (mumSubDigraph 3).Adj H H' :=
    ⟨2, h2mem, 1, le_rfl, by decide, by decide, by decide, rfl⟩
  have hH_prod : H.prodZMod = (2 : ZMod 3) * H'.prodZMod := by
    conv_lhs =>
      rw [prodZMod_def, ← Multiset.cons_erase h2mem, Multiset.prod_cons, Nat.cast_mul]
    rw [prodZMod_mk, Multiset.prod_cons, Nat.cast_mul, Nat.cast_one, one_mul, Nat.cast_ofNat]
  have hne0 : H.prodZMod ≠ 0 := prodZMod_ne_zero H
  have hval_lt : H.prodZMod.val < 3 := ZMod.val_lt H.prodZMod
  have hval2 : H.prodZMod.val = 2 := by
    rcases (by omega : H.prodZMod.val = 0 ∨ H.prodZMod.val = 1 ∨ H.prodZMod.val = 2) with
      h0 | h1 | h2
    · exact absurd (by rw [← ZMod.natCast_zmod_val H.prodZMod, h0]; rfl) hne0
    · exact absurd (by rw [← ZMod.natCast_zmod_val H.prodZMod, h1]; rfl) hP
    · exact h2
  have hH2 : H.prodZMod = 2 := by
    rw [← ZMod.natCast_zmod_val H.prodZMod, hval2]
    rfl
  have hmul : (2 : ZMod 3) * H'.prodZMod = (2 : ZMod 3) * 1 := by
    rw [mul_one, ← hH_prod, hH2]
  have h2ne0 : (2 : ZMod 3) ≠ 0 := by
    rw [ne_eq, ← Nat.cast_two, ZMod.natCast_eq_zero_iff]
    decide
  exact hno H' hadj (mul_left_cancel₀ h2ne0 hmul)

/-- For modulus `p = 3`, no position is stranded, so `IsPPosition` in `mumFullDigraph 3` agrees
globally with `H.prodZMod = 1`. -/
theorem isPPosition_mumFullDigraph_three_iff (H : MuMPos 3) :
    (mumFullDigraph 3).IsPPosition (mumFullDigraph_wellFounded_flip 3) H ↔
      H.prodZMod = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact isPPosition_mumFullDigraph_iff_of_invariant (D := Set.univ)
    (fun _ _ _ _ ↦ Set.mem_univ _) (fun X _ ↦ not_isStranded_three X) (Set.mem_univ H)

private lemma card_le_one_invariant {p : ℕ} [Fact p.Prime] :
    ∀ ⦃H H' : MuMPos p⦄, H.1.card ≤ 1 → (mumFullDigraph p).Adj H H' → H'.1.card ≤ 1 := by
  intro H H' hcard hadj
  rcases hadj with hsub | ⟨hstr, _⟩
  · rwa [mumSubDigraph_card_eq hsub]
  · have h2 := two_le_card_of_isStranded hstr
    omega

/-- For any prime modulus `p`, positions with at most one heap form a forward-invariant
non-stranded subset of `mumFullDigraph p`, so `IsPPosition` agrees with `H.prodZMod = 1`. -/
theorem isPPosition_mumFullDigraph_iff_of_card_le_one {p : ℕ} [Fact p.Prime]
    {H : MuMPos p} (hcard : H.1.card ≤ 1) :
    (mumFullDigraph p).IsPPosition (mumFullDigraph_wellFounded_flip p) H ↔
      H.prodZMod = 1 :=
  isPPosition_mumFullDigraph_iff_of_invariant (D := {X : MuMPos p | X.1.card ≤ 1})
    (fun _ _ hX hadj ↦ card_le_one_invariant hX hadj)
    (fun X (hX : X.1.card ≤ 1) hstr ↦ absurd (two_le_card_of_isStranded hstr) (by omega))
    hcard

/-- **Non-Vacuity of `isPPosition_mumFullDigraph_iff_of_invariant`.** For every prime `p ≥ 3`,
`D = {H : MuMPos p | H.1.card ≤ 1}` satisfies the hypotheses of
`isPPosition_mumFullDigraph_iff_of_invariant` and contains both a non-sink P-position `{p + 1}`
and a non-sink N-position `{2}`. -/
theorem isPPosition_mumFullDigraph_iff_of_invariant_nonvacuity {p : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) :
    let D : Set (MuMPos p) := {H | H.1.card ≤ 1}
    (∀ ⦃H H' : MuMPos p⦄, H ∈ D → (mumFullDigraph p).Adj H H' → H' ∈ D) ∧
    (∀ ⦃H : MuMPos p⦄, H ∈ D → ¬ IsStranded p H) ∧
    ∃ Hₚ Hₙ : MuMPos p,
      Hₚ ∈ D ∧ Hₙ ∈ D ∧
      Hₚ.1 = {p + 1} ∧ Hₙ.1 = {2} ∧
      ¬ (mumFullDigraph p).IsSink Hₚ ∧
      ¬ (mumFullDigraph p).IsSink Hₙ ∧
      (mumFullDigraph p).IsPPosition (mumFullDigraph_wellFounded_flip p) Hₚ ∧
      (mumFullDigraph p).IsNPosition (mumFullDigraph_wellFounded_flip p) Hₙ := by
  refine ⟨fun _ _ hH hadj ↦ card_le_one_invariant hH hadj,
    fun X (hH : X.1.card ≤ 1) hstr ↦ absurd (two_le_card_of_isStranded hstr) (by omega), ?_⟩
  have hndvd_p1 : ¬ p ∣ (p + 1) := by
    intro hd
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp hd
    exact hp.out.not_dvd_one h1
  have hndvd_2 : ¬ p ∣ 2 := fun hd ↦ by
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  let Hₚ : MuMPos p := ⟨{p + 1}, isValidMuMPos_singleton.mpr ⟨by omega, hndvd_p1⟩⟩
  let Hₙ : MuMPos p := ⟨{2}, isValidMuMPos_singleton.mpr ⟨by decide, hndvd_2⟩⟩
  let H₁ : MuMPos p := ⟨{1}, isValidMuMPos_singleton.mpr ⟨le_rfl, hp.out.not_dvd_one⟩⟩
  have hHp_card : Hₚ.1.card ≤ 1 := by simp [Hₚ]
  have hHn_card : Hₙ.1.card ≤ 1 := by simp [Hₙ]
  have hHp_nsink : ¬ (mumFullDigraph p).IsSink Hₚ := by
    intro hsink
    have hadj : (mumSubDigraph p).Adj Hₚ Hₙ := by
      refine ⟨p + 1, Multiset.mem_singleton_self _, p - 1, by omega, by omega, by omega, ?_, ?_⟩
      · have hsub : (p + 1) - (p - 1) = 2 := by omega
        rwa [hsub]
      · have hsub : (p + 1) - (p - 1) = 2 := by omega
        have her : ({p + 1} : Multiset ℕ).erase (p + 1) = 0 :=
          Multiset.erase_cons_head (p + 1) 0
        change ({2} : Multiset ℕ) = ((p + 1) - (p - 1)) ::ₘ ({p + 1} : Multiset ℕ).erase (p + 1)
        rw [hsub, her]
        rfl
    exact hsink Hₙ (.inl hadj)
  have hHn_nsink : ¬ (mumFullDigraph p).IsSink Hₙ := by
    intro hsink
    have hadj : (mumSubDigraph p).Adj Hₙ H₁ := by
      refine ⟨2, Multiset.mem_singleton_self _, 1, le_rfl, by omega, by decide, ?_, ?_⟩
      · exact hp.out.not_dvd_one
      · have her : ({2} : Multiset ℕ).erase 2 = 0 := Multiset.erase_cons_head 2 0
        change ({1} : Multiset ℕ) = (2 - 1) ::ₘ ({2} : Multiset ℕ).erase 2
        rw [her]
        rfl
    exact hsink H₁ (.inl hadj)
  have hHp_prod : Hₚ.prodZMod = 1 := by
    rw [prodZMod_def]
    simp [Hₚ]
  have hHn_prod : Hₙ.prodZMod ≠ 1 := by
    intro heq
    rw [prodZMod_def] at heq
    simp only [Hₙ, Multiset.prod_singleton, Nat.cast_ofNat] at heq
    have h1 : ((1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_one]
      have h21 : (2 : ZMod p) = 1 + 1 := by ring
      rw [h21] at heq
      have heq' : (1 : ZMod p) + 1 = 1 + 0 := by
        rw [add_zero]
        exact heq
      exact add_left_cancel heq'
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact hp.out.not_dvd_one h1
  have hHp_P : (mumFullDigraph p).IsPPosition (mumFullDigraph_wellFounded_flip p) Hₚ :=
    (isPPosition_mumFullDigraph_iff_of_card_le_one hHp_card).mpr hHp_prod
  have hHn_N : (mumFullDigraph p).IsNPosition (mumFullDigraph_wellFounded_flip p) Hₙ := by
    rw [Digraph.isNPosition_iff_not_isPPosition,
      isPPosition_mumFullDigraph_iff_of_card_le_one hHn_card]
    exact hHn_prod
  exact ⟨Hₚ, Hₙ, hHp_card, hHn_card, rfl, rfl, hHp_nsink, hHn_nsink, hHp_P, hHn_N⟩

/-! ### 5. Worked example and turn-consuming consolidation counterexamples (`p = 5`) -/

private lemma zmod5_216 : ((216 : ℕ) : ZMod 5) = 1 := by decide
private lemma zmod5_72 : ((72 : ℕ) : ZMod 5) = 2 := by decide
private lemma zmod5_36 : ((36 : ℕ) : ZMod 5) = 1 := by decide
private lemma zmod5_8 : ((8 : ℕ) : ZMod 5) = 3 := by decide
private lemma zmod5_6 : ((6 : ℕ) : ZMod 5) = 1 := by decide
private lemma zmod5_4_ne_1 : ((4 : ℕ) : ZMod 5) ≠ 1 := by decide
private lemma zmod5_2_ne_1 : (2 : ZMod 5) ≠ 1 := by decide
private lemma zmod5_3_ne_1 : (3 : ZMod 5) ≠ 1 := by decide

private lemma isValidMuMPos_pair {p a b : ℕ} (ha1 : 1 ≤ a) (hap : ¬ p ∣ a)
    (hb1 : 1 ≤ b) (hbp : ¬ p ∣ b) : IsValidMuMPos p {a, b} :=
  (isValidMuMPos_singleton.mpr ⟨hb1, hbp⟩).cons ha1 hap

private lemma isValidMuMPos_triple {p a b c : ℕ} (ha1 : 1 ≤ a) (hap : ¬ p ∣ a)
    (hb1 : 1 ≤ b) (hbp : ¬ p ∣ b) (hc1 : 1 ≤ c) (hcp : ¬ p ∣ c) :
    IsValidMuMPos p {a, b, c} :=
  (isValidMuMPos_pair hb1 hbp hc1 hcp).cons ha1 hap

private lemma mumSubRel_five_singleton_one (H' : Multiset ℕ) :
    ¬ MuMSubRel 5 {1} H' := by
  rintro ⟨h, hh, r, hr1, _, hrh, _, _⟩
  rw [Multiset.mem_singleton] at hh
  omega

private lemma mumSubRel_five_one_one (H' : Multiset ℕ) :
    ¬ MuMSubRel 5 {1, 1} H' := by
  rintro ⟨h, hh, r, hr1, _, hrh, _, _⟩
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hh
  rcases hh with rfl | rfl <;> omega

private lemma mumSubRel_five_two_two (H' : Multiset ℕ) :
    MuMSubRel 5 {2, 2} H' → H' = {1, 2} := by
  rintro ⟨h, hh, r, hr1, _, hrh, _, rfl⟩
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hh
  have hh2 : h = 2 := by rcases hh with rfl | rfl <;> rfl
  have hr_eq : r = 1 := by omega
  subst hh2
  subst hr_eq
  have her : ({2, 2} : Multiset ℕ).erase 2 = {2} := Multiset.erase_cons_head 2 {2}
  rw [her]
  rfl

private lemma mumSubRel_five_two_two_two (H' : Multiset ℕ) :
    MuMSubRel 5 {2, 2, 2} H' → H' = {1, 2, 2} := by
  rintro ⟨h, hh, r, hr1, _, hrh, _, rfl⟩
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hh
  have hh2 : h = 2 := by rcases hh with rfl | rfl | rfl <;> rfl
  have hr_eq : r = 1 := by omega
  subst hh2
  subst hr_eq
  have her : ({2, 2, 2} : Multiset ℕ).erase 2 = {2, 2} := Multiset.erase_cons_head 2 {2, 2}
  rw [her]
  rfl

private lemma mumSubRel_five_six (H' : Multiset ℕ) :
    MuMSubRel 5 {6} H' → H' = {4} ∨ H' = {3} ∨ H' = {2} := by
  rintro ⟨h, hh, r, hr1, hr5, _, hndvd, rfl⟩
  rw [Multiset.mem_singleton] at hh
  subst hh
  have her : ({6} : Multiset ℕ).erase 6 = 0 := Multiset.erase_cons_head 6 0
  rw [her]
  have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr_cases with rfl | rfl | rfl | rfl
  · exact absurd (by decide : 5 ∣ 6 - 1) hndvd
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

private lemma isPPosition_full_five_singleton_one (H : MuMPos 5) (hH : H.1 = {1}) :
    (mumFullDigraph 5).IsPPosition
      (@mumFullDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩) H := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine Digraph.isPPosition_of_isSink fun H' hadj ↦ ?_
  rcases hadj with hsub | ⟨hstr, _⟩
  · rw [mumSubDigraph_adj, hH] at hsub
    exact mumSubRel_five_singleton_one H'.1 hsub
  · exfalso
    apply hstr.1
    rw [prodZMod_def, hH, Multiset.prod_singleton, Nat.cast_one]

private lemma isPPosition_full_five_one_one (H : MuMPos 5) (hH : H.1 = {1, 1}) :
    (mumFullDigraph 5).IsPPosition
      (@mumFullDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩) H := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine Digraph.isPPosition_of_isSink fun H' hadj ↦ ?_
  rcases hadj with hsub | ⟨hstr, _⟩
  · rw [mumSubDigraph_adj, hH] at hsub
    exact mumSubRel_five_one_one H'.1 hsub
  · exfalso
    apply hstr.1
    rw [prodZMod_def, hH]
    simp

private lemma isNPosition_full_five_singleton_small (k : ℕ) (hk1 : 1 < k) (hk5 : k < 5) :
    ∀ H : MuMPos 5, H.1 = {k} →
      (mumFullDigraph 5).IsNPosition
        (@mumFullDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩) H := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro H hH
  let H1 : MuMPos 5 := ⟨{1}, isValidMuMPos_singleton.mpr ⟨le_rfl, by decide⟩⟩
  refine ⟨H1, .inl ?_, isPPosition_full_five_singleton_one H1 rfl⟩
  rw [mumSubDigraph_adj, hH]
  refine ⟨k, Multiset.mem_singleton_self k, k - 1, by omega, by omega, by omega, ?_, ?_⟩
  · have hsub : k - (k - 1) = 1 := by omega
    rw [hsub]
    decide
  · have hsub : k - (k - 1) = 1 := by omega
    have her : ({k} : Multiset ℕ).erase k = 0 := Multiset.erase_cons_head k 0
    rw [hsub, her]
    rfl

/-- Worked example for modulus `p = 5`: formalizes the transitions
`{6, 6, 6} → {6, 6, 2} → {6, 3, 2}` and the stranded consolidation `{2, 2, 2} → {6}` in
`mumCompoundDigraph 5` versus `{2, 2, 2} → {8} → {6}` in `mumFullDigraph 5`. -/
theorem example_three_five_mod_five :
    ∃ H₁ H₂ H₃ H₄ H₅ H₆ : MuMPos 5,
      H₁.1 = {6, 6, 6} ∧ H₂.1 = {6, 6, 2} ∧ H₃.1 = {6, 3, 2} ∧
      H₄.1 = {2, 2, 2} ∧ H₅.1 = {8} ∧ H₆.1 = {6} ∧
      H₁.prodZMod = 1 ∧ H₂.prodZMod = 2 ∧ H₃.prodZMod = 1 ∧
      H₄.prodZMod = 3 ∧ H₅.prodZMod = 3 ∧ H₆.prodZMod = 1 ∧
      (mumSubDigraph 5).Adj H₁ H₂ ∧
      (mumSubDigraph 5).Adj H₂ H₃ ∧
      IsStranded 5 H₄ ∧
      (mumFullDigraph 5).Adj H₄ H₅ ∧
      (mumSubDigraph 5).Adj H₅ H₆ ∧
      (mumCompoundDigraph 5).Adj H₄ H₆ ∧
      (mumCompoundDigraph 5).IsPPosition
        (@mumCompoundDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩) H₁ ∧
      (mumCompoundDigraph 5).IsNPosition
        (@mumCompoundDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩) H₂ ∧
      (mumCompoundDigraph 5).IsPPosition
        (@mumCompoundDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩) H₃ ∧
      (mumCompoundDigraph 5).IsNPosition
        (@mumCompoundDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩) H₄ ∧
      (mumCompoundDigraph 5).IsPPosition
        (@mumCompoundDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩) H₆ := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let H₁ : MuMPos 5 := ⟨{6, 6, 6}, by
    refine isValidMuMPos_triple ?_ ?_ ?_ ?_ ?_ ?_ <;> decide⟩
  let H₂ : MuMPos 5 := ⟨{6, 6, 2}, by
    refine isValidMuMPos_triple ?_ ?_ ?_ ?_ ?_ ?_ <;> decide⟩
  let H₃ : MuMPos 5 := ⟨{6, 3, 2}, by
    refine isValidMuMPos_triple ?_ ?_ ?_ ?_ ?_ ?_ <;> decide⟩
  let H₄ : MuMPos 5 := ⟨{2, 2, 2}, by
    refine isValidMuMPos_triple ?_ ?_ ?_ ?_ ?_ ?_ <;> decide⟩
  let H₅ : MuMPos 5 := ⟨{8}, isValidMuMPos_singleton.mpr (by decide)⟩
  let H₆ : MuMPos 5 := ⟨{6}, isValidMuMPos_singleton.mpr (by decide)⟩
  have hP₁ : H₁.prodZMod = 1 := by
    have hp : ({6, 6, 6} : Multiset ℕ).prod = 216 := by simp
    rw [prodZMod_def, hp]
    exact zmod5_216
  have hP₂ : H₂.prodZMod = 2 := by
    have hp : ({6, 6, 2} : Multiset ℕ).prod = 72 := by simp
    rw [prodZMod_def, hp]
    exact zmod5_72
  have hP₃ : H₃.prodZMod = 1 := by
    have hp : ({6, 3, 2} : Multiset ℕ).prod = 36 := by simp
    rw [prodZMod_def, hp]
    exact zmod5_36
  have hP₄ : H₄.prodZMod = 3 := by
    have hp : ({2, 2, 2} : Multiset ℕ).prod = 8 := by simp
    rw [prodZMod_def, hp]
    exact zmod5_8
  have hP₅ : H₅.prodZMod = 3 := by
    rw [prodZMod_def, Multiset.prod_singleton]
    exact zmod5_8
  have hP₆ : H₆.prodZMod = 1 := by
    rw [prodZMod_def, Multiset.prod_singleton]
    exact zmod5_6
  have h12 : (mumSubDigraph 5).Adj H₁ H₂ := by
    refine ⟨6, Multiset.mem_cons_self 6 {6, 6}, 4, by decide, by decide, by decide, by decide, ?_⟩
    have her : ({6, 6, 6} : Multiset ℕ).erase 6 = {6, 6} := Multiset.erase_cons_head 6 {6, 6}
    change ({6, 6, 2} : Multiset ℕ) = 2 ::ₘ (({6, 6, 6} : Multiset ℕ).erase 6)
    rw [her]
    exact ((Multiset.cons_swap 2 6 {6}).trans
      (congrArg (6 ::ₘ ·) (Multiset.cons_swap 2 6 0))).symm
  have h23 : (mumSubDigraph 5).Adj H₂ H₃ := by
    refine ⟨6, Multiset.mem_cons_self 6 {6, 2}, 3, by decide, by decide, by decide, by decide, ?_⟩
    have her : ({6, 6, 2} : Multiset ℕ).erase 6 = {6, 2} := Multiset.erase_cons_head 6 {6, 2}
    change ({6, 3, 2} : Multiset ℕ) = 3 ::ₘ (({6, 6, 2} : Multiset ℕ).erase 6)
    rw [her]
    exact Multiset.cons_swap 6 3 {2}
  have hstr₄ : IsStranded 5 H₄ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hP₄]
      exact zmod5_3_ne_1
    · intro h hh
      simp only [H₄, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> decide
    · intro H' hadj
      have hH' := mumSubRel_five_two_two_two H'.1 hadj
      have hp : ({1, 2, 2} : Multiset ℕ).prod = 4 := by simp
      rw [prodZMod_def, hH', hp]
      exact zmod5_4_ne_1
  have h45 : (mumFullDigraph 5).Adj H₄ H₅ :=
    .inr ⟨hstr₄, rfl⟩
  have h56 : (mumSubDigraph 5).Adj H₅ H₆ := by
    refine ⟨8, Multiset.mem_singleton_self 8, 2, by decide, by decide, by decide, by decide, ?_⟩
    have her : ({8} : Multiset ℕ).erase 8 = 0 := Multiset.erase_cons_head 8 0
    change ({6} : Multiset ℕ) = 6 ::ₘ (({8} : Multiset ℕ).erase 8)
    rw [her]
    rfl
  have h46 : (mumCompoundDigraph 5).Adj H₄ H₆ :=
    .inr ⟨hstr₄, H₅, rfl, h56⟩
  refine ⟨H₁, H₂, H₃, H₄, H₅, H₆, rfl, rfl, rfl, rfl, rfl, rfl,
    hP₁, hP₂, hP₃, hP₄, hP₅, hP₆, h12, h23, hstr₄, h45, h56, h46, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isPPosition_mumCompoundDigraph_iff H₁).mpr hP₁
  · exact (isNPosition_mumCompoundDigraph_iff H₂).mpr (by rw [hP₂]; exact zmod5_2_ne_1)
  · exact (isPPosition_mumCompoundDigraph_iff H₃).mpr hP₃
  · exact (isNPosition_mumCompoundDigraph_iff H₄).mpr (by rw [hP₄]; exact zmod5_3_ne_1)
  · exact (isPPosition_mumCompoundDigraph_iff H₆).mpr hP₆

/-- Counterexample for literal turn-consuming consolidation (`mumFullDigraph 5`): the position
`{2, 2}` has `prodZMod = 4 ≠ 1` yet is a P-position. -/
theorem erratum_two_two_isPPosition :
    ∃ H : MuMPos 5, H.1 = {2, 2} ∧ H.prodZMod = 4 ∧ H.prodZMod ≠ 1 ∧
      (mumFullDigraph 5).IsPPosition
        (@mumFullDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩) H := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let H : MuMPos 5 := ⟨{2, 2}, by refine isValidMuMPos_pair ?_ ?_ ?_ ?_ <;> decide⟩
  have hP : H.prodZMod = 4 := by
    have hp : ({2, 2} : Multiset ℕ).prod = 4 := by simp
    rw [prodZMod_def, hp, Nat.cast_ofNat]
  have hne : H.prodZMod ≠ 1 := by
    rw [hP]
    exact zmod5_4_ne_1
  refine ⟨H, rfl, hP, hne, ?_⟩
  rw [Digraph.isPPosition_iff]
  intro H' hadj
  rcases hadj with hsub | ⟨_, hH'⟩
  · have h12 : H'.1 = {1, 2} := mumSubRel_five_two_two H'.1 hsub
    rw [← Digraph.isNPosition_iff_not_isPPosition]
    let H11 : MuMPos 5 := ⟨{1, 1}, by refine isValidMuMPos_pair ?_ ?_ ?_ ?_ <;> decide⟩
    refine ⟨H11, .inl ?_, isPPosition_full_five_one_one H11 rfl⟩
    rw [mumSubDigraph_adj, h12]
    refine ⟨2, Multiset.mem_cons_of_mem (Multiset.mem_singleton_self 2),
      1, by decide, by decide, by decide, by decide, ?_⟩
    have hswap : ({1, 2} : Multiset ℕ) = {2, 1} := Multiset.cons_swap 1 2 0
    have her : ({2, 1} : Multiset ℕ).erase 2 = {1} := Multiset.erase_cons_head 2 {1}
    change ({1, 1} : Multiset ℕ) = 1 ::ₘ (({1, 2} : Multiset ℕ).erase 2)
    rw [hswap, her]
    rfl
  · have h4 : H'.1 = {4} := by simpa [H] using hH'
    rw [← Digraph.isNPosition_iff_not_isPPosition]
    exact isNPosition_full_five_singleton_small 4 (by decide) (by decide) H' h4

/-- Counterexample for literal turn-consuming consolidation (`mumFullDigraph 5`): the position
`{2, 3}` has `prodZMod = 1` yet is an N-position (moving to the P-position `{2, 2}`). -/
theorem erratum_two_three_isNPosition :
    ∃ H : MuMPos 5, H.1 = {2, 3} ∧ H.prodZMod = 1 ∧
      (mumFullDigraph 5).IsNPosition
        (@mumFullDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩) H := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨H22, hH22, _, _, hP22⟩ := erratum_two_two_isPPosition
  let H : MuMPos 5 := ⟨{2, 3}, by refine isValidMuMPos_pair ?_ ?_ ?_ ?_ <;> decide⟩
  have hP : H.prodZMod = 1 := by
    have hp : ({2, 3} : Multiset ℕ).prod = 6 := by simp
    rw [prodZMod_def, hp]
    exact zmod5_6
  refine ⟨H, rfl, hP, H22, .inl ?_, hP22⟩
  rw [mumSubDigraph_adj, hH22]
  refine ⟨3, Multiset.mem_cons_of_mem (Multiset.mem_singleton_self 3),
    1, by decide, by decide, by decide, by decide, ?_⟩
  have hswap : ({2, 3} : Multiset ℕ) = {3, 2} := Multiset.cons_swap 2 3 0
  have her : ({3, 2} : Multiset ℕ).erase 3 = {2} := Multiset.erase_cons_head 3 {2}
  change ({2, 2} : Multiset ℕ) = 2 ::ₘ (({2, 3} : Multiset ℕ).erase 3)
  rw [hswap, her]
  rfl

/-- Counterexample for literal turn-consuming consolidation (`mumFullDigraph 5`): the stranded
position `{2, 2, 2}` consolidates to `{8}`, which is an N-position with winning move to the
P-position `{6}`. -/
theorem erratum_consolidation_passes_winning_state :
    ∃ H₂₂₂ H₈ H₆ : MuMPos 5,
      H₂₂₂.1 = {2, 2, 2} ∧ H₈.1 = {8} ∧ H₆.1 = {6} ∧
      IsStranded 5 H₂₂₂ ∧
      (mumFullDigraph 5).Adj H₂₂₂ H₈ ∧
      (mumFullDigraph 5).Adj H₈ H₆ ∧
      (mumFullDigraph 5).IsPPosition
        (@mumFullDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩) H₆ ∧
      (mumFullDigraph 5).IsNPosition
        (@mumFullDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩) H₈ := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨_, _, _, H₂₂₂, H₈, H₆, _, _, _, hH₂₂₂, hH₈, hH₆,
    _, _, _, _, _, _, _, _, hstr, h45, h56, _⟩ := example_three_five_mod_five
  have hP₆ : H₆.prodZMod = 1 := by
    rw [prodZMod_def, hH₆, Multiset.prod_singleton]
    exact zmod5_6
  have hP6 : (mumFullDigraph 5).IsPPosition
      (@mumFullDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩) H₆ := by
    rw [Digraph.isPPosition_iff]
    intro H' hadj
    rcases hadj with hsub | ⟨hstr6, _⟩
    · rw [mumSubDigraph_adj, hH₆] at hsub
      rw [← Digraph.isNPosition_iff_not_isPPosition]
      rcases mumSubRel_five_six H'.1 hsub with h4 | h3 | h2
      · exact isNPosition_full_five_singleton_small 4 (by decide) (by decide) H' h4
      · exact isNPosition_full_five_singleton_small 3 (by decide) (by decide) H' h3
      · exact isNPosition_full_five_singleton_small 2 (by decide) (by decide) H' h2
    · exact absurd hP₆ hstr6.1
  exact ⟨H₂₂₂, H₈, H₆, hH₂₂₂, hH₈, hH₆, hstr, h45, .inl h56, hP6, H₆, .inl h56, hP6⟩

/-- Direct witness for the stranded position `{2, 2, 2}` at modulus `5`: its modular product is
`3`, and every legal subtraction move yields modular product `4`. -/
theorem example_two_two_two_all_sub_moves_prod_four :
    ∃ H : MuMPos 5, H.1 = {2, 2, 2} ∧ H.prodZMod = 3 ∧
      ∀ H', (mumSubDigraph 5).Adj H H' → H'.prodZMod = 4 := by
  let H : MuMPos 5 := ⟨{2, 2, 2}, by
    refine isValidMuMPos_triple ?_ ?_ ?_ ?_ ?_ ?_ <;> decide⟩
  have hP : H.prodZMod = 3 := by
    have hp : ({2, 2, 2} : Multiset ℕ).prod = 8 := by simp
    rw [prodZMod_def, hp]
    exact zmod5_8
  refine ⟨H, rfl, hP, fun H' hadj ↦ ?_⟩
  have hH' := mumSubRel_five_two_two_two H'.1 hadj
  have hp : ({1, 2, 2} : Multiset ℕ).prod = 4 := by simp
  rw [prodZMod_def, hH', hp, Nat.cast_ofNat]

/-- Universal disproof of the P-position characterization `H.prodZMod = 1` under literal
turn-consuming product consolidation (`mumFullDigraph`). -/
theorem not_isPPosition_mumFullDigraph_iff_prodZMod_eq_one :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (H : MuMPos p),
      (mumFullDigraph p).IsPPosition (mumFullDigraph_wellFounded_flip p) H ↔ H.prodZMod = 1 := by
  intro hall
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨H, _, _, hne, hP⟩ := erratum_two_two_isPPosition
  exact hne ((hall 5 H).mp hP)

/-! ### 6. Single-heap subtraction game `Sub(k)` and translated variant -/

/-- The Sprague–Grundy value of the single-heap subtraction game `Sub(k)` (reduce a heap by an
integer in `{1, ..., k}`, with terminal position `0`) at heap size `h` is `h % (k + 1)`. -/
theorem subtractionSG_Icc_one (k h : ℕ) :
    Combinatorics.subtractionSG (Set.Icc 1 k) h = h % (k + 1) := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    rw [Combinatorics.subtractionSG_eq_iff]
    refine ⟨?_, ?_⟩
    · intro v hv hEq
      rw [Combinatorics.mem_subtractionNext_iff, Set.mem_Icc] at hv
      rw [ih v hv.1] at hEq
      have hmod : v ≡ h [MOD k + 1] := hEq
      have hdvd : k + 1 ∣ h - v := (Nat.modEq_iff_dvd' (le_of_lt hv.1)).mp hmod
      have hle : k + 1 ≤ h - v := Nat.le_of_dvd (by omega) hdvd
      omega
    · intro g' hg'
      let d : ℕ := h % (k + 1) - g'
      let v : ℕ := h - d
      have hmod_lt : h % (k + 1) < k + 1 := Nat.mod_lt h (Nat.succ_pos k)
      have hmod_le : h % (k + 1) ≤ h := Nat.mod_le h (k + 1)
      have hvh : v < h := by omega
      have hsub : h - v = d := by omega
      have hv_mem : v ∈ Combinatorics.subtractionNext (Set.Icc 1 k) h := by
        rw [Combinatorics.mem_subtractionNext_iff, Set.mem_Icc, hsub]
        exact ⟨hvh, by omega, by omega⟩
      have hdiv : h = (k + 1) * (h / (k + 1)) + h % (k + 1) := (Nat.div_add_mod h (k + 1)).symm
      have hv_eq : v = (k + 1) * (h / (k + 1)) + g' := by omega
      have hv_mod : v % (k + 1) = g' := by
        rw [hv_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_trans hg' hmod_lt)]
      exact ⟨v, hv_mem, by rw [ih v hvh, hv_mod]⟩

/-- For any subtraction set `S : Set ℕ`, the digraph Grundy value of
`Combinatorics.subtractionDigraph S` agrees with `Combinatorics.subtractionSG S`. -/
theorem grundy_subtractionDigraph_eq (S : Set ℕ) (u : ℕ) :
    (Combinatorics.subtractionDigraph S).grundy
      (Combinatorics.subtractionDigraph_wellFounded_flip S)
      (Combinatorics.subtractionDigraph_isOutLocallyFinite S) u =
      Combinatorics.subtractionSG S u := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    rw [Digraph.grundy_eq_iff]
    have hsg :=
      (Combinatorics.subtractionSG_eq_iff (S := S) (u := u)
        (g := Combinatorics.subtractionSG S u)).mp rfl
    refine ⟨?_, ?_⟩
    · intro v hadj
      have hv : v ∈ Combinatorics.subtractionNext S u := hadj
      have hvu : v < u := (Combinatorics.subtractionDigraph_adj_iff.mp hadj).1
      rw [ih v hvu]
      exact hsg.1 v hv
    · intro b hb
      obtain ⟨v, hv, hbv⟩ := hsg.2 b hb
      have hadj : (Combinatorics.subtractionDigraph S).Adj u v := hv
      have hvu : v < u := (Combinatorics.subtractionDigraph_adj_iff.mp hadj).1
      exact ⟨v, hadj, by rw [ih v hvu, hbv]⟩

/-- P-position characterization for the single-heap subtraction game `Sub(k)` with terminal `0`:
a heap of size `h` is a P-position if and only if `h % (k + 1) = 0`. -/
theorem isPPosition_subGame_iff (k h : ℕ) :
    (Combinatorics.subtractionDigraph (Set.Icc 1 k)).IsPPosition
      (Combinatorics.subtractionDigraph_wellFounded_flip (Set.Icc 1 k)) h ↔
      h % (k + 1) = 0 := by
  rw [Combinatorics.isPPosition_subtractionDigraph_iff_subtractionSG_eq_zero, subtractionSG_Icc_one]

/-- The translated single-heap subtraction game on `{h : ℕ // 1 ≤ h}` with terminal position `1`
and legal reductions in `{1, ..., k}`. -/
@[expose] def translatedSubDigraph (k : ℕ) : Digraph {h : ℕ // 1 ≤ h} where
  Adj u v := v.1 < u.1 ∧ u.1 - v.1 ∈ Set.Icc 1 k

/-- Adjacency characterization for `translatedSubDigraph`. -/
@[simp]
theorem translatedSubDigraph_adj {k : ℕ} {u v : {h : ℕ // 1 ≤ h}} :
    (translatedSubDigraph k).Adj u v ↔ v.1 < u.1 ∧ u.1 - v.1 ∈ Set.Icc 1 k :=
  .rfl

/-- The reverse move relation of `translatedSubDigraph k` is well-founded. -/
theorem translatedSubDigraph_wellFounded_flip (k : ℕ) :
    WellFounded (flip (translatedSubDigraph k).Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun u : {h : ℕ // 1 ≤ h} ↦ u.1) (fun h ↦ h.1)

/-- Every position in `translatedSubDigraph k` has finitely many legal moves. -/
theorem translatedSubDigraph_isOutLocallyFinite (k : ℕ) :
    (translatedSubDigraph k).IsOutLocallyFinite := by
  intro u
  have hsub :
      (fun v : {h : ℕ // 1 ≤ h} ↦ v.1) '' (translatedSubDigraph k).outNeighborSet u ⊆
        Set.Iio u.1 := by
    rintro _ ⟨v, hv, rfl⟩
    exact hv.1
  exact ((Set.finite_lt_nat u.1).subset hsub).of_finite_image Subtype.val_injective.injOn

/-- The offset isomorphism `h ↦ h - 1` from `translatedSubDigraph k` (terminal `1`) to
`Combinatorics.subtractionDigraph (Set.Icc 1 k)` (terminal `0`). -/
@[expose] def translatedSubDigraphIso (k : ℕ) :
    (translatedSubDigraph k).Iso (Combinatorics.subtractionDigraph (Set.Icc 1 k)) where
  toFun h := h.1 - 1
  invFun n := ⟨n + 1, Nat.succ_pos n⟩
  left_inv h := Subtype.ext (Nat.sub_add_cancel h.2)
  right_inv n := Nat.add_sub_cancel n 1
  map_rel_iff' := by
    intro u v
    simp only [Combinatorics.subtractionDigraph_adj_iff, translatedSubDigraph_adj, Set.mem_Icc,
      Equiv.coe_fn_mk]
    have hu : 1 ≤ u.1 := u.2
    have hv : 1 ≤ v.1 := v.2
    constructor <;> intro h <;> omega

/-- Forward evaluation of `translatedSubDigraphIso`. -/
@[simp]
theorem translatedSubDigraphIso_apply (k : ℕ) (h : {h : ℕ // 1 ≤ h}) :
    translatedSubDigraphIso k h = h.1 - 1 :=
  rfl

/-- Inverse evaluation of `translatedSubDigraphIso`. -/
@[simp]
theorem translatedSubDigraphIso_symm_apply (k n : ℕ) :
    (translatedSubDigraphIso k).symm n = ⟨n + 1, Nat.succ_pos n⟩ :=
  rfl

/-- The Grundy value of the translated single-heap subtraction game `translatedSubDigraph k` at
position `h` is `(h.1 - 1) % (k + 1)`. -/
theorem grundy_translatedSubDigraph_eq (k : ℕ) (h : {h : ℕ // 1 ≤ h}) :
    (translatedSubDigraph k).grundy (translatedSubDigraph_wellFounded_flip k)
      (translatedSubDigraph_isOutLocallyFinite k) h = (h.1 - 1) % (k + 1) := by
  have hiso := (translatedSubDigraphIso k).grundy_eq
    (translatedSubDigraph_wellFounded_flip k) (translatedSubDigraph_isOutLocallyFinite k)
    (Combinatorics.subtractionDigraph_wellFounded_flip (Set.Icc 1 k))
    (Combinatorics.subtractionDigraph_isOutLocallyFinite (Set.Icc 1 k)) h
  rw [← hiso, translatedSubDigraphIso_apply, grundy_subtractionDigraph_eq, subtractionSG_Icc_one]

/-- P-position characterization for `translatedSubDigraph k`: a position `h` is a P-position if
and only if `(h.1 - 1) % (k + 1) = 0`. -/
theorem isPPosition_translatedSubDigraph_iff (k : ℕ) (h : {h : ℕ // 1 ≤ h}) :
    (translatedSubDigraph k).IsPPosition (translatedSubDigraph_wellFounded_flip k) h ↔
      (h.1 - 1) % (k + 1) = 0 := by
  rw [← Digraph.grundy_eq_zero_iff_isPPosition (hfin := translatedSubDigraph_isOutLocallyFinite k),
    grundy_translatedSubDigraph_eq]

/-- For `0 < k`, a position `h` in `translatedSubDigraph k` is a P-position if and only if
`h.1 % (k + 1) = 1`. -/
theorem isPPosition_translatedSubDigraph_iff_mod_eq_one {k : ℕ} (hk : 0 < k)
    (h : {h : ℕ // 1 ≤ h}) :
    (translatedSubDigraph k).IsPPosition (translatedSubDigraph_wellFounded_flip k) h ↔
      h.1 % (k + 1) = 1 := by
  rw [isPPosition_translatedSubDigraph_iff]
  constructor
  · intro h0
    rw [← Nat.sub_add_cancel h.2, Nat.add_mod, h0, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)]
  · intro h1
    have hdiv : h.1 = (k + 1) * (h.1 / (k + 1)) + h.1 % (k + 1) :=
      (Nat.div_add_mod h.1 (k + 1)).symm
    have hsub : h.1 - 1 = (k + 1) * (h.1 / (k + 1)) := by omega
    rw [hsub, Nat.mul_mod_right]

attribute [nolint defsWithUnderscore]
  IsValidMuMPos MuMPos.val instInhabitedMuMPos MuMPos.prodZMod MuMSubRel mumSubDigraph
  IsStranded mumFullDigraph mumCompoundDigraph translatedSubDigraph translatedSubDigraphIso

end

end Papers.arxiv_2507_08830
