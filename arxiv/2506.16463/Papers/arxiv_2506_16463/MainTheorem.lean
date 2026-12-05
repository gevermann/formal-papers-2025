module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molly Lynch, Michael Weselcouch,
   "Generalized Hockey Stick Theorem", arXiv:2506.16463 (v1), https://arxiv.org/abs/2506.16463.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16463.LabeledLatticeSequences

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Generalized Hockey Stick Theorem and Specializations

This module formalizes Section 3 and the introductory examples of Molly Lynch and Michael
Weselcouch, *Generalized Hockey Stick Theorem* (`arXiv:2506.16463`), under standard Lean axioms.

## Main declarations

* `sum_sign_labeledLatticeSequences`: Weighted sum of signs over all labeled lattice sequences of
  type `(k, n, r)` equals `\sum_{i=0}^k \binom{(r+1)i+n}{i}`.
* `generalized_hockey_stick`: The Generalized Hockey Stick Theorem expressing
  `\sum_{i=0}^k \binom{(r+1)i+n}{i}` as a signed sum over `boundedCompositions k r`.
* `hockey_stick_identity`: Specialization `r = 0` yielding the Hockey Stick Identity.
* `big_hockey_stick_and_pucks`: Specialization `r = 1` yielding the Big Hockey Stick and Pucks
  Identity.
* `hockey_stick_example_two_three`, `big_hockey_stick_example_one_four`,
  `generalized_hockey_stick_example_three_five_zero`: Worked examples from the source paper.

## Source correspondence

Source file: `main.tex` (lines 70–112, 481–759):

* Section 3 (Theorem `\label{Big Boy}`, equation `\label{SRI}`): `sum_sign_labeledLatticeSequences`.
* Section 3 (Corollary `\label{Big Boy Cor}`, equation `\label{ZC}`): `generalized_hockey_stick`.
* Section 1 & Section 3 (equation `\label{Hockey Stick Identity}`, specialization at `r = 0`):
  `hockey_stick_identity`, `hockey_stick_example_two_three`.
* Section 1 & Section 3 (equation `\label{Big Hockey Stick}`, specialization at `r = 1`):
  `big_hockey_stick_and_pucks`, `big_hockey_stick_example_one_four`.
* Section 3 (worked example, equation `\label{ZC example eq}` at `r = 3, k = 5, n = 0`):
  `generalized_hockey_stick_example_three_five_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16463

open scoped BigOperators Finset

private lemma empty_tableau_mem_labeledTableaux (r : ℕ) :
    (⟨[]⟩ : LabeledTableau) ∈ labeledTableaux [] r := by
  rw [mem_labeledTableaux_iff]
  exact ⟨rfl, fun _ hs ↦ absurd hs List.not_mem_nil⟩

private lemma nil_mem_boundedCompositions (k r : ℕ) : [] ∈ boundedCompositions k r := by
  rw [mem_boundedCompositions_iff]
  exact ⟨Nat.zero_le k, fun _ ha ↦ absurd ha List.not_mem_nil⟩

private lemma card_filter_tau_eq_self (k n r : ℕ) :
    ({x ∈ labeledLatticeSequences k n r | tau k n r x = x}).card =
      ∑ i ∈ Finset.range (k + 1), ((r + 1) * i + n).choose i := by
  let η := r * k + n + 1
  let S := {L ∈ latticeSequences η k | r * L.omega η ≤ L.mu η}
  have hbij : ({x ∈ labeledLatticeSequences k n r | tau k n r x = x}).card = S.card := by
    refine Finset.card_bij' (fun x _ ↦ x.2) (fun L _ ↦ (⟨[]⟩, L)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hfix := (tau_fixed_iff k n r hx.1).mp hx.2
      have hmem := mem_labeledLatticeSequences_iff.mp hx.1
      have hL := hmem.2.2
      rw [hfix.2, List.length_nil, List.sum_nil, add_zero, Nat.sub_zero] at hL
      exact Finset.mem_filter.mpr ⟨hL, hfix.1⟩
    · intro L hL
      rw [Finset.mem_filter] at hL
      have hx : ((⟨[]⟩ : LabeledTableau), L) ∈ labeledLatticeSequences k n r := by
        rw [mem_labeledLatticeSequences_iff, LabeledTableau.shape_nil, List.length_nil,
          List.sum_nil, add_zero, Nat.sub_zero]
        exact ⟨nil_mem_boundedCompositions k r, empty_tableau_mem_labeledTableaux r, hL.1⟩
      exact Finset.mem_filter.mpr ⟨hx, (tau_fixed_iff k n r hx).mpr ⟨hL.2, rfl⟩⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hfix := (tau_fixed_iff k n r hx.1).mp hx.2
      have hnil : x.1.rows = [] := List.map_eq_nil_iff.mp (x.1.shape_def ▸ hfix.2)
      ext <;> simp [hnil]
    · intro L _
      rfl
  have hfib : S.card = ∑ i ∈ Finset.range (k + 1), ({L ∈ S | k - L.omega η = i}).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := fun L : LatticeSequence ↦ k - L.omega η) ?_
    intro L hL
    have hLk := (mem_latticeSequences_iff L η k).mp (Finset.mem_filter.mp hL).1
    have hω : L.omega η ≤ k := by rw [← hLk.2]; exact L.omega_le_height η
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  rw [hbij, hfib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hset : {L ∈ S | k - L.omega η = i} =
      {L ∈ latticeSequences η k | r * L.omega η ≤ L.mu η ∧ L.omega η = k - i} := by
    ext L
    simp only [S, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hL, hμ⟩, hsub⟩
      have hLk := (mem_latticeSequences_iff L η k).mp hL
      have hω : L.omega η ≤ k := by rw [← hLk.2]; exact L.omega_le_height η
      exact ⟨hL, hμ, by omega⟩
    · rintro ⟨hL, hμ, hω⟩
      exact ⟨⟨hL, hμ⟩, by omega⟩
  rw [hset]
  exact card_fixedPointLatticeSequences r k n i hik

/-- Sum of signs over all labeled lattice sequences of type `(k, n, r)`. -/
theorem sum_sign_labeledLatticeSequences (k n r : ℕ) :
    ∑ x ∈ labeledLatticeSequences k n r, x.1.sign =
      ∑ i ∈ Finset.range (k + 1), (((r + 1) * i + n).choose i : ℤ) := by
  have hsum := sum_eq_card_fix_of_signReversing (labeledLatticeSequences k n r)
    (fun x ↦ x.1.sign) (tau k n r) (tau_isSignReversingInvolution k n r)
    (fun _ hx hfix ↦ sign_eq_one_of_tau_eq_self k n r hx hfix)
  rw [hsum, card_filter_tau_eq_self k n r, Nat.cast_sum]

/-- Generalized Hockey Stick Theorem: expresses `\sum_{i=0}^k \binom{(r+1)i+n}{i}` as a signed
sum over bounded compositions in `boundedCompositions k r`. -/
theorem generalized_hockey_stick (k n r : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (((r + 1) * i + n).choose i : ℤ) =
      ∑ α ∈ boundedCompositions k r,
        compSign α * ((∏ j : Fin α.length, r.choose (α[j] - 1) : ℕ) : ℤ) *
          ((((r + 1) * k + n + 1 - α.sum + α.length).choose (k - α.sum) : ℕ) : ℤ) := by
  rw [← sum_sign_labeledLatticeSequences k n r]
  have hfib :
      ∑ x ∈ labeledLatticeSequences k n r, x.1.sign =
        ∑ α ∈ boundedCompositions k r,
          ∑ x ∈ {x ∈ labeledLatticeSequences k n r | x.1.shape = α}, x.1.sign :=
    (Finset.sum_fiberwise_of_maps_to
      (fun x hx ↦ (mem_labeledLatticeSequences_iff.mp hx).1)
      (fun x ↦ x.1.sign)).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hcongr :
      ∑ x ∈ {x ∈ labeledLatticeSequences k n r | x.1.shape = α}, x.1.sign =
        ∑ _x ∈ {x ∈ labeledLatticeSequences k n r | x.1.shape = α}, compSign α :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [LabeledTableau.sign_def, (Finset.mem_filter.mp hx).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_filter_shape_labeledLatticeSequences k n r hα,
    Nat.cast_mul]
  ring

/-- Hockey Stick Identity (`r = 0`): `\sum_{i=0}^k \binom{i+n}{i} = \binom{k+1+n}{k}`. -/
theorem hockey_stick_identity (k n : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (i + n).choose i = (k + 1 + n).choose k := by
  have h := generalized_hockey_stick k n 0
  rw [boundedCompositions_zero_right, Finset.sum_singleton] at h
  have hprod : (∏ j : Fin ([] : List ℕ).length, (0 : ℕ).choose (([] : List ℕ)[j] - 1)) = 1 :=
    Fin.prod_univ_zero _
  simp only [zero_add, one_mul, List.length_nil, hprod, List.sum_nil, tsub_zero, add_zero,
    compSign_nil, Nat.cast_one, mul_one, ← Nat.cast_sum, add_right_comm k n 1] at h
  exact Nat.cast_inj.mp h

/-- Generalized Hockey Stick Theorem indexed directly by Mathlib `Composition`s of size at most
`k` with parts in `{2, ..., r + 1}`. -/
theorem generalized_hockey_stick_composition (k n r : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (((r + 1) * i + n).choose i : ℤ) =
      ∑ c : {c : Σ j : Fin (k + 1), Composition j // ∀ a ∈ c.2.blocks, 2 ≤ a ∧ a ≤ r + 1},
        compSign c.1.2.blocks *
          ((∏ j : Fin c.1.2.length, r.choose (c.1.2.blocksFun j - 1) : ℕ) : ℤ) *
          ((((r + 1) * k + n + 1 - c.1.1.1 + c.1.2.length).choose (k - c.1.1.1) : ℕ) : ℤ) := by
  rw [generalized_hockey_stick k n r, ← Finset.sum_coe_sort (boundedCompositions k r)]
  refine Fintype.sum_equiv (boundedCompositionsEquivSigmaComposition k r).symm _ _ fun α ↦ ?_
  have hmem := mem_boundedCompositions_iff.mp α.2
  have hsum : ((boundedCompositionsEquivSigmaComposition k r).symm α).1.1.1 = α.1.sum := rfl
  have hlen : ((boundedCompositionsEquivSigmaComposition k r).symm α).1.2.length = α.1.length := rfl
  simp only [boundedCompositionsEquivSigmaComposition_symm_apply_blocks, hsum, hlen]
  rfl

/-- Big Hockey Stick and Pucks Identity (`r = 1`):
`\sum_{i=0}^k \binom{2i+n}{i} = \sum_{i=0}^{\lfloor k/2 \rfloor} (-1)^i \binom{2k+1+n-i}{k-2i}`. -/
theorem big_hockey_stick_and_pucks (k n : ℕ) :
    ∑ i ∈ Finset.range (k + 1), ((2 * i + n).choose i : ℤ) =
      ∑ i ∈ Finset.range (k / 2 + 1),
        (-1 : ℤ) ^ i * (((2 * k + 1 + n - i).choose (k - 2 * i)) : ℤ) := by
  have h := generalized_hockey_stick k n 1
  rw [boundedCompositions_one_right,
    Finset.sum_image (fun a _ b _ hab ↦ replicate_two_injective hab)] at h
  have h1 : (1 + 1 : ℕ) = 2 := rfl
  rw [h1] at h
  refine h.trans (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hik : 2 * i ≤ k := by
    have hi' := Finset.mem_range.mp hi
    omega
  have hlen : (List.replicate i 2).length = i := List.length_replicate
  have hsum : (List.replicate i 2).sum = 2 * i := by
    rw [List.sum_replicate, smul_eq_mul, mul_comm]
  have hsign : compSign (List.replicate i 2) = (-1 : ℤ) ^ i := by
    rw [compSign_def, hsum, hlen, show 2 * i - i = i by omega]
  have hprod : (∏ j : Fin (List.replicate i 2).length,
      (1 : ℕ).choose ((List.replicate i 2)[j] - 1)) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    simp only [Fin.getElem_fin, List.getElem_replicate]
    decide
  have htop : 2 * k + n + 1 - (List.replicate i 2).sum + (List.replicate i 2).length =
      2 * k + 1 + n - i := by
    rw [hsum, hlen]
    omega
  rw [hsign, hprod, htop, hsum, Nat.cast_one, mul_one]

/-- Worked Hockey Stick Identity example (`n = 2, k = 3`). -/
theorem hockey_stick_example_two_three :
    ∑ i ∈ Finset.range 4, (i + 2).choose i = (6).choose 3 ∧ (6).choose 3 = 20 :=
  ⟨hockey_stick_identity 3 2, by decide⟩

/-- Worked Big Hockey Stick and Pucks Identity example (`n = 1, k = 4`). -/
theorem big_hockey_stick_example_one_four :
    ∑ i ∈ Finset.range 5, ((2 * i + 1).choose i : ℤ) =
      ((10).choose 4 : ℤ) - ((9).choose 2 : ℤ) + ((8).choose 0 : ℤ) ∧
      ((10).choose 4 : ℤ) - ((9).choose 2 : ℤ) + ((8).choose 0 : ℤ) = 175 := by
  have h := big_hockey_stick_and_pucks 4 1
  exact ⟨h.trans (by decide), by decide⟩

/-- Worked Generalized Hockey Stick Theorem example (`r = 3, k = 5, n = 0`). -/
theorem generalized_hockey_stick_example_three_five_zero :
    ∑ i ∈ Finset.range 6, ((4 * i).choose i : ℤ) =
      ((21).choose 5 : ℤ) - 3 * ((20).choose 3 : ℤ) + 3 * ((19).choose 2 : ℤ) -
        ((18).choose 1 : ℤ) + 3 ^ 2 * ((19).choose 1 : ℤ) - 3 ^ 2 * ((18).choose 0 : ℤ) -
        3 ^ 2 * ((18).choose 0 : ℤ) ∧
      ∑ i ∈ Finset.range 6, ((4 * i).choose i : ℤ) = 17577 := by
  have h := generalized_hockey_stick 5 0 3
  rw [boundedCompositions_five_three] at h
  exact ⟨h.trans (by decide), by decide⟩

end Papers.arxiv_2506_16463
