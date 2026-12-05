module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karianne Calta, Timothy E. Goldberg, Lauren
   L. Rose, "How Many Cards Should You Lay Out in Quad-128: A Classification of Caps in
   AG(7,2)", arXiv:2501.11173, https://arxiv.org/abs/2501.11173v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Finite-Set Combinatorics, Venn-Diagram Atoms, and Cap Templates

This module develops pure finite-set combinatorics and explicit dependent-set templates under
standard Lean axioms to support the classification of caps in $\mathrm{AG}(7, 2)$.

Given an affine basis $B$ of a cap $C \subseteq \mathbb{Z}_2^n$ and dependent set
$D = \{x_1, \dots, x_r\}$, each $x_j$ is uniquely the sum of an odd-sized subset $F_j \subseteq B$
of cardinality at least $5$, and $C$ is quad-free if and only if no nonempty subfamily
$I \subseteq \{1, \dots, r\}$ satisfies $|\bigtriangleup_{j \in I} F_j| + |I| = 4$. Up to a
bijection of the basis $B$, the set system $(B, F_1, \dots, F_r)$ is determined by the
cardinalities of its Venn-diagram atoms, which for $r \le 3$ are uniquely determined by all
intersection cardinalities via Möbius inversion and inclusion-exclusion, and for $r = 4$ are
determined up to the symmetry group of the underlying three-set subtemplate.

## Main declarations

* `Papers.arxiv_2501_11173.card_union_two_add_inter`,
  `Papers.arxiv_2501_11173.card_union_three`, `Papers.arxiv_2501_11173.card_union_three_int`,
  `Papers.arxiv_2501_11173.card_inter_three_add_seven_of_card_five`,
  `Papers.arxiv_2501_11173.card_union_four`, `Papers.arxiv_2501_11173.card_inter_four_int`,
  `Papers.arxiv_2501_11173.nonempty_of_mem_powersetCard`,
  `Papers.arxiv_2501_11173.card_union_five`, `Papers.arxiv_2501_11173.card_inter_five_int`:
  inclusion-exclusion identities for $2$, $3$, $4$, and $5$ finite sets.
* `Papers.arxiv_2501_11173.familySymmDiff`, `Papers.arxiv_2501_11173.IsCapTemplate`:
  iterated symmetric difference over an index finset and combinatorial cap-template criterion,
  together with `card_symmDiff_two`, `card_symmDiff_three`, and `card_symmDiff_four`.
* `Papers.arxiv_2501_11173.vennAtom`,
  `Papers.arxiv_2501_11173.exists_equiv_forall_map_eq_of_vennAtom_card_eq`,
  `Papers.arxiv_2501_11173.vennAtom_card_eq_of_inter_two`,
  `Papers.arxiv_2501_11173.vennAtom_card_eq_of_inter_three`: Venn-diagram atom decomposition,
  induced basis equivalences, and determination of atom sizes for two and three sets.
* `Papers.arxiv_2501_11173.template9_dim6_553`,
  `Papers.arxiv_2501_11173.template10_754`, `Papers.arxiv_2501_11173.template10_552`,
  `Papers.arxiv_2501_11173.template10_553`, `Papers.arxiv_2501_11173.template11_755_443`,
  `Papers.arxiv_2501_11173.template11_555_333`, `Papers.arxiv_2501_11173.template11_555_332`,
  `Papers.arxiv_2501_11173.template12_7555`, `Papers.arxiv_2501_11173.template12_233333`,
  `Papers.arxiv_2501_11173.template12_233332`, `Papers.arxiv_2501_11173.badTemplate11_555_333`,
  `Papers.arxiv_2501_11173.badTemplate12_233333`: explicit cap and non-cap templates and
  `IsCapTemplate` verifications.
* `Papers.arxiv_2501_11173.match_template9_dim6_553`,
  `Papers.arxiv_2501_11173.match_template10_754`,
  `Papers.arxiv_2501_11173.match_template10_552`,
  `Papers.arxiv_2501_11173.match_template10_553`,
  `Papers.arxiv_2501_11173.match_template11_755_443`,
  `Papers.arxiv_2501_11173.match_template11_555_333`,
  `Papers.arxiv_2501_11173.match_template11_555_332`,
  `Papers.arxiv_2501_11173.match_template12_7555`,
  `Papers.arxiv_2501_11173.match_template12_233333`,
  `Papers.arxiv_2501_11173.match_template12_233333_perm`,
  `Papers.arxiv_2501_11173.match_template12_233332`,
  `Papers.arxiv_2501_11173.match_template12_233332_perm`,
  `Papers.arxiv_2501_11173.not_exists_five_sets_55555_two_disjoint_pairs`,
  `Papers.arxiv_2501_11173.not_exists_five_sets_55555_disjoint_pairs_perm`: template-matching
  and five-set inclusion-exclusion impossibility theorems on arbitrary finite sets.

## Source correspondence

* `arXiv:2501.11173v1` (`main.tex`), Lemma 2.12: matching a dependent-set template via a
  bijection between bases.
* `main.tex`, Table 1, Table 2, and Table 3: explicit
  dependent-set templates for $10$-, $11$-, and $12$-caps in dimension $7$.
* `main.tex`, Lemma 6.3 (`\label{tripintersect}`, eq. `\label{eq5}`),
  Theorem 6.4, Theorem 6.5, Lemma 7.2, Theorem 7.4, and Theorem 8.2: inclusion-exclusion
  calculations and template-matching arguments.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_11173

/-! ### Inclusion-exclusion formulas for 2, 3, 4, and 5 finite sets -/

section InclusionExclusion

variable {α : Type*} [DecidableEq α]

/-- Additive inclusion-exclusion identity for two finite sets. -/
theorem card_union_two_add_inter (A₁ A₂ : Finset α) :
    (A₁ ∪ A₂).card + (A₁ ∩ A₂).card = A₁.card + A₂.card :=
  Finset.card_union_add_card_inter A₁ A₂

/-- Additive inclusion-exclusion identity for three finite sets. -/
theorem card_union_three (A₁ A₂ A₃ : Finset α) :
    (A₁ ∪ A₂ ∪ A₃).card + (A₁ ∩ A₂).card + (A₁ ∩ A₃).card + (A₂ ∩ A₃).card =
      A₁.card + A₂.card + A₃.card + (A₁ ∩ A₂ ∩ A₃).card := by
  have h12 := Finset.card_union_add_card_inter A₁ A₂
  have h12_3 := Finset.card_union_add_card_inter (A₁ ∪ A₂) A₃
  have h13_23 := Finset.card_union_add_card_inter (A₁ ∩ A₃) (A₂ ∩ A₃)
  rw [Finset.union_inter_distrib_right] at h12_3
  rw [(by ext x; simp [Finset.mem_inter] : (A₁ ∩ A₃) ∩ (A₂ ∩ A₃) = A₁ ∩ A₂ ∩ A₃)] at h13_23; omega

/-- Integer inclusion-exclusion identity for the union of three finite sets. -/
theorem card_union_three_int (A₁ A₂ A₃ : Finset α) :
    ((A₁ ∪ A₂ ∪ A₃).card : ℤ) = (A₁.card : ℤ) + A₂.card + A₃.card -
      ((A₁ ∩ A₂).card + (A₁ ∩ A₃).card + (A₂ ∩ A₃).card) + (A₁ ∩ A₂ ∩ A₃).card := by
  have h := card_union_three A₁ A₂ A₃; omega

/-- Natural-number subtraction form of inclusion-exclusion for three finite sets. -/
theorem card_inter_three_eq_sub (A₁ A₂ A₃ : Finset α) :
    (A₁ ∩ A₂ ∩ A₃).card = (A₁ ∪ A₂ ∪ A₃).card +
      ((A₁ ∩ A₂).card + (A₁ ∩ A₃).card + (A₂ ∩ A₃).card) - (A₁.card + A₂.card + A₃.card) := by
  have h := card_union_three A₁ A₂ A₃; omega

/-- For three finite sets of cardinality `5` whose union has cardinality `8`, the triple
intersection cardinality plus `7` equals the sum of the three pairwise intersection
cardinalities. -/
theorem card_inter_three_add_seven_of_card_five {A₁ A₂ A₃ : Finset α}
    (hU : (A₁ ∪ A₂ ∪ A₃).card = 8) (h1 : A₁.card = 5) (h2 : A₂.card = 5) (h3 : A₃.card = 5) :
    (A₁ ∩ A₂ ∩ A₃).card + 7 = (A₁ ∩ A₂).card + (A₁ ∩ A₃).card + (A₂ ∩ A₃).card := by
  have h := card_union_three A₁ A₂ A₃; omega

/-- Natural-number subtraction form for the triple intersection of three `5`-element sets whose
union has cardinality `8`. -/
theorem card_inter_three_eq_sub_of_card_five {A₁ A₂ A₃ : Finset α}
    (hU : (A₁ ∪ A₂ ∪ A₃).card = 8) (h1 : A₁.card = 5) (h2 : A₂.card = 5) (h3 : A₃.card = 5) :
    (A₁ ∩ A₂ ∩ A₃).card = (A₁ ∩ A₂).card + (A₁ ∩ A₃).card + (A₂ ∩ A₃).card - 7 := by
  have h := card_inter_three_add_seven_of_card_five hU h1 h2 h3; omega

/-- Additive inclusion-exclusion identity for four finite sets. -/
theorem card_union_four (A₁ A₂ A₃ A₄ : Finset α) :
    (A₁ ∪ A₂ ∪ A₃ ∪ A₄).card +
      ((A₁ ∩ A₂).card + (A₁ ∩ A₃).card + (A₁ ∩ A₄).card +
        (A₂ ∩ A₃).card + (A₂ ∩ A₄).card + (A₃ ∩ A₄).card) +
      (A₁ ∩ A₂ ∩ A₃ ∩ A₄).card =
    (A₁.card + A₂.card + A₃.card + A₄.card) +
      ((A₁ ∩ A₂ ∩ A₃).card + (A₁ ∩ A₂ ∩ A₄).card +
        (A₁ ∩ A₃ ∩ A₄).card + (A₂ ∩ A₃ ∩ A₄).card) := by
  have h123_4 := Finset.card_union_add_card_inter (A₁ ∪ A₂ ∪ A₃) A₄
  have hdistr : (A₁ ∪ A₂ ∪ A₃) ∩ A₄ = (A₁ ∩ A₄) ∪ (A₂ ∩ A₄) ∪ (A₃ ∩ A₄) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have h123 := card_union_three A₁ A₂ A₃; have h4 := card_union_three (A₁ ∩ A₄) (A₂ ∩ A₄) (A₃ ∩ A₄)
  have hi (X Y : Finset α) : (X ∩ A₄) ∩ (Y ∩ A₄) = X ∩ Y ∩ A₄ := by ext x; simp [Finset.mem_inter]
  rw [hdistr] at h123_4; rw [hi A₁ A₂, hi (A₁ ∩ A₂) A₃, hi A₁ A₃, hi A₂ A₃] at h4; omega

/-- Integer inclusion-exclusion formula for the four-way intersection of four finite sets. -/
theorem card_inter_four_int (A₁ A₂ A₃ A₄ : Finset α) :
    ((A₁ ∩ A₂ ∩ A₃ ∩ A₄).card : ℤ) = ((A₁.card : ℤ) + A₂.card + A₃.card + A₄.card) -
      ((A₁ ∩ A₂).card + (A₁ ∩ A₃).card + (A₁ ∩ A₄).card +
        (A₂ ∩ A₃).card + (A₂ ∩ A₄).card + (A₃ ∩ A₄).card) +
      ((A₁ ∩ A₂ ∩ A₃).card + (A₁ ∩ A₂ ∩ A₄).card +
        (A₁ ∩ A₃ ∩ A₄).card + (A₂ ∩ A₃ ∩ A₄).card) - (A₁ ∪ A₂ ∪ A₃ ∪ A₄).card := by
  have h := card_union_four A₁ A₂ A₃ A₄; omega

/-- Every subset belonging to `s.powersetCard k` for `0 < k` is nonempty. -/
theorem nonempty_of_mem_powersetCard {ι : Type*} {s t : Finset ι} {k : ℕ} (hk : 0 < k)
    (ht : t ∈ s.powersetCard k) : t.Nonempty :=
  Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp ht).2]; exact hk)

/-- The intersection $\bigcap_{i \in s} F(i)$ of a subfamily indexed by `s`, defaulting to `∅`
when `s` is empty. -/
@[expose] def subfamilyInter {ι : Type*} (F : ι → Finset α) (s : Finset ι) : Finset α :=
  if hs : s.Nonempty then s.inf' hs F else ∅

theorem subfamilyInter_def {ι : Type*} (F : ι → Finset α) (s : Finset ι) :
    subfamilyInter F s = if hs : s.Nonempty then s.inf' hs F else ∅ := rfl

@[simp, grind =] theorem subfamilyInter_empty {ι : Type*} (F : ι → Finset α) :
    subfamilyInter F (∅ : Finset ι) = ∅ := rfl

theorem subfamilyInter_of_nonempty {ι : Type*} (F : ι → Finset α) {s : Finset ι}
    (hs : s.Nonempty) : subfamilyInter F s = s.inf' hs F := by simp [subfamilyInter, hs]

@[simp, grind =] theorem mem_subfamilyInter {ι : Type*} {F : ι → Finset α} {s : Finset ι}
    (hs : s.Nonempty) {x : α} : x ∈ subfamilyInter F s ↔ ∀ i ∈ s, x ∈ F i := by
  rw [subfamilyInter_of_nonempty F hs, Finset.mem_inf']

private lemma sum_powersetCard_subfamilyInter_eq_attach {ι : Type*} (u : Finset ι)
    (F : ι → Finset α) {k : ℕ} (hk : 0 < k) :
    (∑ s ∈ u.powersetCard k, (subfamilyInter F s).card) =
      ∑ s ∈ (u.powersetCard k).attach,
        (s.1.inf' (nonempty_of_mem_powersetCard hk s.2) F).card := by
  rw [← Finset.sum_attach (u.powersetCard k)]
  exact Finset.sum_congr rfl fun s _ ↦
    congrArg Finset.card (subfamilyInter_of_nonempty F (nonempty_of_mem_powersetCard hk s.2))

private lemma univ_fin5_powersetCard_five :
    (Finset.univ : Finset (Fin 5)).powersetCard 5 = {Finset.univ} := by decide

/-- Integer inclusion-exclusion identity for five finite sets indexed by `Fin 5`, expressing the
five-way intersection cardinality in terms of the union cardinality and the sums of $k$-fold
intersection cardinalities for $k = 1, 2, 3, 4$. -/
theorem card_inter_five_int (F : Fin 5 → Finset α) :
    ((Finset.univ.inf' Finset.univ_nonempty F).card : ℤ) =
      ((Finset.univ.biUnion F).card : ℤ) -
        (∑ s ∈ ((Finset.univ : Finset (Fin 5)).powersetCard 1).attach,
          ((s.1.inf' (nonempty_of_mem_powersetCard (by decide) s.2) F).card : ℤ)) +
        (∑ s ∈ ((Finset.univ : Finset (Fin 5)).powersetCard 2).attach,
          ((s.1.inf' (nonempty_of_mem_powersetCard (by decide) s.2) F).card : ℤ)) -
        (∑ s ∈ ((Finset.univ : Finset (Fin 5)).powersetCard 3).attach,
          ((s.1.inf' (nonempty_of_mem_powersetCard (by decide) s.2) F).card : ℤ)) +
        (∑ s ∈ ((Finset.univ : Finset (Fin 5)).powersetCard 4).attach,
          ((s.1.inf' (nonempty_of_mem_powersetCard (by decide) s.2) F).card : ℤ)) := by
  let U : Finset (Fin 5) := Finset.univ; have hie := Finset.inclusion_exclusion_card_biUnion U F
  let g : Finset (Fin 5) → ℤ := fun t ↦ (-1 : ℤ) ^ (t.card + 1) * (subfamilyInter F t).card
  have hrew : (∑ t : U.powerset.filter (·.Nonempty),
      (-1 : ℤ) ^ (t.1.card + 1) * ((t.1.inf' (Finset.mem_filter.1 t.2).2 F).card : ℤ)) =
      ∑ t ∈ U.powerset, g t := by
    rw [Finset.univ_eq_attach, ← Finset.sum_filter_add_sum_filter_not U.powerset (·.Nonempty) g]
    have hzero : ∑ t ∈ U.powerset.filter (fun t ↦ ¬t.Nonempty), g t = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        rw [Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp ht).2]; simp [g]
    rw [hzero, add_zero, ← Finset.sum_attach (U.powerset.filter (·.Nonempty)) g]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; dsimp only [g]
    rw [subfamilyInter_of_nonempty F (Finset.mem_filter.mp t.2).2]
  rw [hrew, Finset.powerset_card_biUnion,
    Finset.sum_biUnion (fun _ _ _ _ hij ↦ Finset.disjoint_powersetCard_of_ne hij _ _),
    (by decide : U.card = 5), (by decide : Finset.range 6 = {0, 1, 2, 3, 4, 5}),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hie
  have h0 : ∑ x ∈ U.powersetCard 0, g x = 0 := by rw [Finset.powersetCard_zero]; simp [g]
  have hsign (k : ℕ) : ∑ x ∈ U.powersetCard k, g x =
      (-1 : ℤ) ^ (k + 1) * ((∑ x ∈ U.powersetCard k, (subfamilyInter F x).card : ℕ) : ℤ) := by
    rw [Nat.cast_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx ↦ by
      dsimp [g]; rw [(Finset.mem_powersetCard.mp hx).2]
  have hs {k} (hk : 0 < k := by decide) := sum_powersetCard_subfamilyInter_eq_attach U F hk
  rw [h0, hsign 1, hsign 2, hsign 3, hsign 4, hsign 5, univ_fin5_powersetCard_five,
    Finset.sum_singleton, subfamilyInter_of_nonempty F Finset.univ_nonempty,
    hs (k := 1), hs (k := 2), hs (k := 3), hs (k := 4)] at hie
  push_cast at hie; linarith

/-- Additive inclusion-exclusion identity for five finite sets indexed by `Fin 5`, relating the
cardinality of `Finset.univ.biUnion F` to the sums of $k$-fold intersection cardinalities over
`powersetCard k` for $k = 1, 2, 3, 4, 5$. -/
theorem card_union_five (F : Fin 5 → Finset α) :
    (Finset.univ.biUnion F).card +
      (∑ s ∈ ((Finset.univ : Finset (Fin 5)).powersetCard 2).attach,
        (s.1.inf' (nonempty_of_mem_powersetCard (by decide) s.2) F).card) +
      (∑ s ∈ ((Finset.univ : Finset (Fin 5)).powersetCard 4).attach,
        (s.1.inf' (nonempty_of_mem_powersetCard (by decide) s.2) F).card) =
    (∑ s ∈ ((Finset.univ : Finset (Fin 5)).powersetCard 1).attach,
        (s.1.inf' (nonempty_of_mem_powersetCard (by decide) s.2) F).card) +
      (∑ s ∈ ((Finset.univ : Finset (Fin 5)).powersetCard 3).attach,
        (s.1.inf' (nonempty_of_mem_powersetCard (by decide) s.2) F).card) +
      (∑ s ∈ ((Finset.univ : Finset (Fin 5)).powersetCard 5).attach,
        (s.1.inf' (nonempty_of_mem_powersetCard (by decide) s.2) F).card) := by
  have hie := card_inter_five_int F
  have h5 : (∑ s ∈ ((Finset.univ : Finset (Fin 5)).powersetCard 5).attach,
      (s.1.inf' (nonempty_of_mem_powersetCard (by decide) s.2) F).card) =
      (Finset.univ.inf' Finset.univ_nonempty F).card := by
    rw [← sum_powersetCard_subfamilyInter_eq_attach _ F (by decide : 0 < 5),
      univ_fin5_powersetCard_five, Finset.sum_singleton,
      subfamilyInter_of_nonempty F Finset.univ_nonempty]
  rw [h5]; zify; linarith

/-- Additive inclusion-exclusion identity for five finite sets stated via `subfamilyInter`. -/
theorem card_union_five_subfamilyInter (F : Fin 5 → Finset α) :
    (Finset.univ.biUnion F).card +
      (∑ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, (subfamilyInter F s).card) +
      (∑ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 4, (subfamilyInter F s).card) =
    (∑ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 1, (subfamilyInter F s).card) +
      (∑ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, (subfamilyInter F s).card) +
      (subfamilyInter F Finset.univ).card := by
  have h := card_union_five F
  have hs {k} (hk : 0 < k := by decide) :=
    sum_powersetCard_subfamilyInter_eq_attach (Finset.univ : Finset (Fin 5)) F hk
  rw [← hs (k := 1), ← hs (k := 2), ← hs (k := 3), ← hs (k := 4), ← hs (k := 5),
    univ_fin5_powersetCard_five, Finset.sum_singleton] at h; exact h

end InclusionExclusion

/-! ### Iterated symmetric difference and cap template criterion -/

section SymmDiffAndTemplates

/-- The iterated symmetric difference $\bigtriangleup_{i \in I} T(i)$ of a finite family of
finsets over an index finset `I`. -/
@[expose] def familySymmDiff {ι α : Type*} [DecidableEq α] (I : Finset ι) (T : ι → Finset α) :
    Finset α := I.fold symmDiff ∅ T

theorem familySymmDiff_def {ι α : Type*} [DecidableEq α] (I : Finset ι) (T : ι → Finset α) :
    familySymmDiff I T = I.fold symmDiff ∅ T := rfl

@[simp, grind =] theorem familySymmDiff_empty {ι α : Type*} [DecidableEq α] (T : ι → Finset α) :
    familySymmDiff (∅ : Finset ι) T = ∅ := Finset.fold_empty

@[simp, grind =] theorem familySymmDiff_singleton {ι α : Type*} [DecidableEq α] (i : ι)
    (T : ι → Finset α) : familySymmDiff {i} T = T i := by
  rw [familySymmDiff, Finset.fold_singleton]; ext x; simp [Finset.mem_symmDiff]

theorem familySymmDiff_insert {ι α : Type*} [DecidableEq ι] [DecidableEq α] {i : ι} {I : Finset ι}
    (hi : i ∉ I) (T : ι → Finset α) :
    familySymmDiff (insert i I) T = symmDiff (T i) (familySymmDiff I T) := Finset.fold_insert hi

theorem familySymmDiff_pair {ι α : Type*} [DecidableEq ι] [DecidableEq α] {i j : ι} (hij : i ≠ j)
    (T : ι → Finset α) : familySymmDiff {i, j} T = symmDiff (T i) (T j) := by
  rw [familySymmDiff_insert (Finset.notMem_singleton.mpr hij), familySymmDiff_singleton]

/-- Membership in `familySymmDiff I T` holds if and only if the element belongs to `T i` for an
odd number of indices `i ∈ I`. -/
theorem mem_familySymmDiff {ι α : Type*} [DecidableEq α] (I : Finset ι) (T : ι → Finset α)
    (x : α) : x ∈ familySymmDiff I T ↔ Odd ((I.filter (fun i ↦ x ∈ T i)).card) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [familySymmDiff_insert hi, Finset.mem_symmDiff, ih, Finset.filter_insert]
    split_ifs with hxi
    · rw [Finset.card_insert_of_notMem (by simp [hi]), Nat.odd_add_one]; simp [hxi]
    · simp [hxi]

/-- `familySymmDiff` commutes with mapping along an injective embedding. -/
theorem familySymmDiff_map {ι α β : Type*} [DecidableEq α] [DecidableEq β] (I : Finset ι)
    (T : ι → Finset α) (e : α ↪ β) :
    familySymmDiff I (fun j ↦ (T j).map e) = (familySymmDiff I T).map e := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [familySymmDiff_insert hi, familySymmDiff_insert hi, ih]
    ext y; simp only [Finset.mem_symmDiff, Finset.mem_map]; constructor
    · rintro (⟨⟨x, hx, rfl⟩, hn⟩ | ⟨⟨x, hx, rfl⟩, hn⟩)
      · exact ⟨x, Or.inl ⟨hx, fun h ↦ hn ⟨x, h, rfl⟩⟩, rfl⟩
      · exact ⟨x, Or.inr ⟨hx, fun h ↦ hn ⟨x, h, rfl⟩⟩, rfl⟩
    · rintro ⟨x, h | h, rfl⟩
      · exact Or.inl ⟨⟨x, h.1, rfl⟩, fun ⟨x', hx', he⟩ ↦ h.2 (e.injective he ▸ hx')⟩
      · exact Or.inr ⟨⟨x, h.1, rfl⟩, fun ⟨x', hx', he⟩ ↦ h.2 (e.injective he ▸ hx')⟩

/-- `familySymmDiff` reindexes cleanly along an embedding of index types. -/
theorem familySymmDiff_map_index {ι₁ ι₂ α : Type*} [DecidableEq α] (I : Finset ι₁)
    (e : ι₁ ↪ ι₂) (T : ι₂ → Finset α) :
    familySymmDiff (I.map e) T = familySymmDiff I (T ∘ e) := by
  rw [familySymmDiff, Finset.fold_map, familySymmDiff]

/-- Cardinality of the symmetric difference of two finite sets in terms of their intersection. -/
theorem card_symmDiff_two {α : Type*} [DecidableEq α] (A₁ A₂ : Finset α) :
    (symmDiff A₁ A₂).card + 2 * (A₁ ∩ A₂).card = A₁.card + A₂.card := by
  have hsdiff : symmDiff A₁ A₂ = (A₁ ∪ A₂) \ (A₁ ∩ A₂) := by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have hc1 := Finset.card_sdiff_add_card_eq_card
    ((Finset.inter_subset_left (s₂ := A₂)).trans (Finset.subset_union_left (s₁ := A₁) (s₂ := A₂)))
  have hc2 := Finset.card_union_add_card_inter A₁ A₂
  rw [hsdiff]; omega

/-- Cardinality of the three-way symmetric difference in terms of singleton, pairwise, and triple
intersections. -/
theorem card_symmDiff_three {α : Type*} [DecidableEq α] (A₁ A₂ A₃ : Finset α) :
    (symmDiff (symmDiff A₁ A₂) A₃).card +
        2 * ((A₁ ∩ A₂).card + (A₁ ∩ A₃).card + (A₂ ∩ A₃).card) =
      A₁.card + A₂.card + A₃.card + 4 * (A₁ ∩ A₂ ∩ A₃).card := by
  have h12_3 := card_symmDiff_two (symmDiff A₁ A₂) A₃; have h12 := card_symmDiff_two A₁ A₂
  have hdistr : symmDiff A₁ A₂ ∩ A₃ = symmDiff (A₁ ∩ A₃) (A₂ ∩ A₃) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_symmDiff]; tauto
  have h13_23 := card_symmDiff_two (A₁ ∩ A₃) (A₂ ∩ A₃)
  have hinter : (A₁ ∩ A₃) ∩ (A₂ ∩ A₃) = A₁ ∩ A₂ ∩ A₃ := by ext x; simp [Finset.mem_inter]
  rw [hdistr] at h12_3; rw [hinter] at h13_23; omega

/-- Cardinality of the four-way symmetric difference in terms of $k$-fold intersections for
$k = 1, 2, 3, 4$. -/
theorem card_symmDiff_four {α : Type*} [DecidableEq α] (A₁ A₂ A₃ A₄ : Finset α) :
    (symmDiff (symmDiff (symmDiff A₁ A₂) A₃) A₄).card +
        2 * ((A₁ ∩ A₂).card + (A₁ ∩ A₃).card + (A₁ ∩ A₄).card +
          (A₂ ∩ A₃).card + (A₂ ∩ A₄).card + (A₃ ∩ A₄).card) +
        8 * (A₁ ∩ A₂ ∩ A₃ ∩ A₄).card =
      (A₁.card + A₂.card + A₃.card + A₄.card) +
        4 * ((A₁ ∩ A₂ ∩ A₃).card + (A₁ ∩ A₂ ∩ A₄).card +
          (A₁ ∩ A₃ ∩ A₄).card + (A₂ ∩ A₃ ∩ A₄).card) := by
  have h123_4 := card_symmDiff_two (symmDiff (symmDiff A₁ A₂) A₃) A₄
  have h123 := card_symmDiff_three A₁ A₂ A₃
  have hdistr : symmDiff (symmDiff A₁ A₂) A₃ ∩ A₄ =
      symmDiff (symmDiff (A₁ ∩ A₄) (A₂ ∩ A₄)) (A₃ ∩ A₄) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_symmDiff]; tauto
  have h4 := card_symmDiff_three (A₁ ∩ A₄) (A₂ ∩ A₄) (A₃ ∩ A₄)
  have hi (X Y : Finset α) : (X ∩ A₄) ∩ (Y ∩ A₄) = X ∩ Y ∩ A₄ := by ext x; simp [Finset.mem_inter]
  rw [hdistr] at h123_4; rw [hi A₁ A₂, hi (A₁ ∩ A₂) A₃, hi A₁ A₃, hi A₂ A₃] at h4; omega

/-- Explicit expansion of `familySymmDiff Finset.univ F` for `F : Fin 2 → Finset α`. -/
theorem familySymmDiff_univ_fin_two {α : Type*} [DecidableEq α] (F : Fin 2 → Finset α) :
    familySymmDiff Finset.univ F = symmDiff (F 0) (F 1) := by
  rw [(by decide : (Finset.univ : Finset (Fin 2)) = {0, 1}), familySymmDiff_pair (by decide)]

/-- Explicit expansion of `familySymmDiff Finset.univ F` for `F : Fin 3 → Finset α`. -/
theorem familySymmDiff_univ_fin_three {α : Type*} [DecidableEq α] (F : Fin 3 → Finset α) :
    familySymmDiff Finset.univ F = symmDiff (symmDiff (F 0) (F 1)) (F 2) := by
  rw [(by decide : (Finset.univ : Finset (Fin 3)) = insert 2 {0, 1}),
    familySymmDiff_insert (by decide), familySymmDiff_pair (by decide), symmDiff_comm]

/-- Explicit expansion of `familySymmDiff Finset.univ F` for `F : Fin 4 → Finset α`. -/
theorem familySymmDiff_univ_fin_four {α : Type*} [DecidableEq α] (F : Fin 4 → Finset α) :
    familySymmDiff Finset.univ F = symmDiff (symmDiff (symmDiff (F 0) (F 1)) (F 2)) (F 3) := by
  rw [(by decide : (Finset.univ : Finset (Fin 4)) = insert 3 (insert 2 {0, 1})),
    familySymmDiff_insert (by decide), familySymmDiff_insert (by decide),
    familySymmDiff_pair (by decide)]; ac_rfl

/-- Any three subsets of an `8`-element set `B` with sizes `7, 5, 5` and pairwise intersections
`4, 4, 2` have three-way symmetric difference of cardinality `1`. -/
theorem card_familySymmDiff_eq_one_of_755_442 {α : Type*} [DecidableEq α] {B : Finset α}
    {F : Fin 3 → Finset α} (hFB : ∀ j, F j ⊆ B) (hB : B.card = 8)
    (h0 : (F 0).card = 7) (h1 : (F 1).card = 5) (h2 : (F 2).card = 5)
    (h01 : (F 0 ∩ F 1).card = 4) (h02 : (F 0 ∩ F 2).card = 4) (h12 : (F 1 ∩ F 2).card = 2) :
    (familySymmDiff Finset.univ F).card = 1 := by
  have h01u : (F 0 ∪ F 1).card = 8 := by
    have := Finset.card_union_add_card_inter (F 0) (F 1); omega
  have hU : (F 0 ∪ F 1 ∪ F 2).card = 8 :=
    le_antisymm (hB ▸ Finset.card_le_card
        (Finset.union_subset (Finset.union_subset (hFB 0) (hFB 1)) (hFB 2)))
      (h01u ▸ Finset.card_le_card Finset.subset_union_left)
  have := card_union_three (F 0) (F 1) (F 2); have := card_symmDiff_three (F 0) (F 1) (F 2)
  rw [familySymmDiff_univ_fin_three]; omega

/-- Any three `5`-element subsets whose union has size `8` and whose pairwise intersections have
sizes `3, 2, 2` have three-way symmetric difference of cardinality `1`. -/
theorem card_familySymmDiff_eq_one_of_555_322 {α : Type*} [DecidableEq α] {F : Fin 3 → Finset α}
    (hU : (F 0 ∪ F 1 ∪ F 2).card = 8)
    (h0 : (F 0).card = 5) (h1 : (F 1).card = 5) (h2 : (F 2).card = 5)
    (h01 : (F 0 ∩ F 1).card = 3) (h02 : (F 0 ∩ F 2).card = 2) (h12 : (F 1 ∩ F 2).card = 2) :
    (familySymmDiff Finset.univ F).card = 1 := by
  have := card_union_three (F 0) (F 1) (F 2); have := card_symmDiff_three (F 0) (F 1) (F 2)
  rw [familySymmDiff_univ_fin_three]; omega

/-- Any four `5`-element subsets of an `8`-element set `B` whose six pairwise intersections all
have size `3` and whose four triple unions all have size `8` have empty four-way symmetric
difference. -/
theorem familySymmDiff_eq_empty_of_5555_all_three {α : Type*} [DecidableEq α] {B : Finset α}
    {F : Fin 4 → Finset α} (hFB : ∀ j, F j ⊆ B) (hB : B.card = 8)
    (hcard : ∀ j, (F j).card = 5)
    (hpair : ∀ i j, i < j → (F i ∩ F j).card = 3)
    (htriple : ∀ i j k, i < j → j < k → (F i ∪ F j ∪ F k).card = 8) :
    familySymmDiff Finset.univ F = ∅ := by
  have ht (i j k : Fin 4) (h₁ : i < j := by decide) (h₂ : j < k := by decide) := htriple i j k h₁ h₂
  have h012 := ht 0 1 2; have := ht 0 1 3; have := ht 0 2 3; have := ht 1 2 3
  have hU4 : (F 0 ∪ F 1 ∪ F 2 ∪ F 3).card = 8 :=
    le_antisymm (hB ▸ Finset.card_le_card (Finset.union_subset
        (Finset.union_subset (Finset.union_subset (hFB 0) (hFB 1)) (hFB 2)) (hFB 3)))
      (h012 ▸ Finset.card_le_card Finset.subset_union_left)
  have := hpair 0 1 (by decide); have := hpair 0 2 (by decide); have := hpair 0 3 (by decide)
  have := hpair 1 2 (by decide); have := hpair 1 3 (by decide); have := hpair 2 3 (by decide)
  have := hcard 0; have := hcard 1; have := hcard 2; have := hcard 3
  have := card_union_three (F 0) (F 1) (F 2); have := card_union_three (F 0) (F 1) (F 3)
  have := card_union_three (F 0) (F 2) (F 3); have := card_union_three (F 1) (F 2) (F 3)
  have := card_union_four (F 0) (F 1) (F 2) (F 3)
  have := card_symmDiff_four (F 0) (F 1) (F 2) (F 3)
  refine Finset.card_eq_zero.mp ?_; rw [familySymmDiff_univ_fin_four]; omega

/-- Combinatorial cap-template predicate for a family `T : Fin r → Finset (Fin b)` of basis
support sets: the sets `T j` are pairwise distinct, each has odd cardinality at least `5`, and no
nonempty subfamily `I` satisfies `(familySymmDiff I T).card + I.card = 4`. -/
@[expose] def IsCapTemplate {b r : ℕ} (T : Fin r → Finset (Fin b)) : Prop :=
  Function.Injective T ∧ (∀ j, Odd (T j).card ∧ 5 ≤ (T j).card) ∧
    ∀ I : Finset (Fin r), I.Nonempty → (familySymmDiff I T).card + I.card ≠ 4

theorem isCapTemplate_def {b r : ℕ} (T : Fin r → Finset (Fin b)) :
    IsCapTemplate T ↔ Function.Injective T ∧ (∀ j, Odd (T j).card ∧ 5 ≤ (T j).card) ∧
      ∀ I : Finset (Fin r), I.Nonempty → (familySymmDiff I T).card + I.card ≠ 4 := Iff.rfl

/-- Decidability of `IsCapTemplate` on finite index and basis types. -/
instance instDecidableIsCapTemplate {b r : ℕ} (T : Fin r → Finset (Fin b)) :
    Decidable (IsCapTemplate T) := by unfold IsCapTemplate; infer_instance

end SymmDiffAndTemplates

/-! ### Venn-diagram atoms, bijection construction, and Möbius determination -/

section VennAtoms

/-- The Venn-diagram atom of `B` associated to a boolean membership profile `v : Fin r → Bool`
for a set family `F : Fin r → Finset α`. -/
@[expose] def vennAtom {α : Type*} [DecidableEq α] {r : ℕ} (B : Finset α)
    (F : Fin r → Finset α) (v : Fin r → Bool) : Finset α :=
  B.filter (fun x ↦ ∀ j, decide (x ∈ F j) = v j)

theorem vennAtom_def {α : Type*} [DecidableEq α] {r : ℕ} (B : Finset α)
    (F : Fin r → Finset α) (v : Fin r → Bool) :
    vennAtom B F v = B.filter (fun x ↦ ∀ j, decide (x ∈ F j) = v j) := rfl

@[simp, grind =] theorem mem_vennAtom {α : Type*} [DecidableEq α] {r : ℕ} {B : Finset α}
    {F : Fin r → Finset α} {v : Fin r → Bool} {x : α} :
    x ∈ vennAtom B F v ↔ x ∈ B ∧ ∀ j, decide (x ∈ F j) = v j := Finset.mem_filter

theorem vennAtom_subset {α : Type*} [DecidableEq α] {r : ℕ} (B : Finset α)
    (F : Fin r → Finset α) (v : Fin r → Bool) : vennAtom B F v ⊆ B := Finset.filter_subset _ B

theorem disjoint_vennAtom {α : Type*} [DecidableEq α] {r : ℕ} (B : Finset α)
    (F : Fin r → Finset α) {v₁ v₂ : Fin r → Bool} (hne : v₁ ≠ v₂) :
    Disjoint (vennAtom B F v₁) (vennAtom B F v₂) :=
  Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
    hne (funext fun j ↦ ((mem_vennAtom.mp hx1).2 j).symm.trans ((mem_vennAtom.mp hx2).2 j))

private def equivSigmaVennAtom {α : Type*} [DecidableEq α] {r : ℕ} (B : Finset α)
    (F : Fin r → Finset α) : ↑B ≃ Σ v : Fin r → Bool, ↑(vennAtom B F v) where
  toFun x := ⟨fun j ↦ decide (x.1 ∈ F j), ⟨x.1, mem_vennAtom.mpr ⟨x.2, fun _ ↦ rfl⟩⟩⟩
  invFun y := ⟨y.2.1, (mem_vennAtom.mp y.2.2).1⟩
  left_inv _ := rfl
  right_inv := fun ⟨v, ⟨x, hx⟩⟩ ↦ by
    have hv : (fun j ↦ decide (x ∈ F j)) = v := funext (mem_vennAtom.mp hx).2; subst hv; rfl

/-- If two families `(B₁, F₁)` and `(B₂, F₂)` have equal Venn-diagram atom cardinalities for all
boolean profiles `v : Fin r → Bool`, there exists a bijection `e : ↑B₁ ≃ ↑B₂` preserving
membership in every set of the family. -/
theorem exists_equiv_mem_iff_of_vennAtom_card_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r : ℕ} (B₁ : Finset α) (F₁ : Fin r → Finset α) (B₂ : Finset β) (F₂ : Fin r → Finset β)
    (hcard : ∀ v : Fin r → Bool, (vennAtom B₁ F₁ v).card = (vennAtom B₂ F₂ v).card) :
    ∃ e : ↑B₁ ≃ ↑B₂, ∀ (x : ↑B₁) (j : Fin r), (e x : β) ∈ F₂ j ↔ (x : α) ∈ F₁ j := by
  let ev : ∀ v : Fin r → Bool, ↑(vennAtom B₁ F₁ v) ≃ ↑(vennAtom B₂ F₂ v) := fun v ↦
    Fintype.equivOfCardEq (by simp [hcard v])
  let e : ↑B₁ ≃ ↑B₂ := (equivSigmaVennAtom B₁ F₁).trans
    ((Equiv.sigmaCongrRight ev).trans (equivSigmaVennAtom B₂ F₂).symm)
  refine ⟨e, fun x j ↦ ?_⟩
  let y := ev (fun k ↦ decide ((x : α) ∈ F₁ k)) ⟨x.1, mem_vennAtom.mpr ⟨x.2, fun _ ↦ rfl⟩⟩
  have he : (e x : β) = (y : β) := rfl
  rw [he, ← decide_eq_decide, (mem_vennAtom.mp y.2).2 j]

/-- Two-sided Venn-diagram bijection lemma: equal Venn-atom sizes yield a bijection
`e : ↑B₁ ≃ ↑B₂` mapping each `F₁ j` onto `F₂ j`. -/
theorem exists_equiv_subtype_forall_map_eq_of_vennAtom_card_eq {α β : Type*}
    [DecidableEq α] [DecidableEq β] {r : ℕ}
    {B₁ : Finset α} {F₁ : Fin r → Finset α} {B₂ : Finset β} {F₂ : Fin r → Finset β}
    (hF₂ : ∀ j, F₂ j ⊆ B₂)
    (hcard : ∀ v : Fin r → Bool, (vennAtom B₁ F₁ v).card = (vennAtom B₂ F₂ v).card) :
    ∃ e : ↑B₁ ≃ ↑B₂, ∀ j : Fin r,
      F₂ j = (B₁.attach.filter (fun x : ↑B₁ ↦ x.1 ∈ F₁ j)).map
        ⟨fun x ↦ (e x).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩ := by
  obtain ⟨e, hmem⟩ := exists_equiv_mem_iff_of_vennAtom_card_eq B₁ F₁ B₂ F₂ hcard
  refine ⟨e, fun j ↦ ?_⟩; ext y; rw [Finset.mem_map]
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx, h⟩ ↦ h ▸ (hmem x j).mpr (Finset.mem_filter.mp hx).2⟩
  refine ⟨e.symm ⟨y, hF₂ j hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (hmem _ j).mp ?_⟩,
    congr_arg Subtype.val (e.apply_symm_apply ⟨y, hF₂ j hy⟩)⟩
  simpa [congr_arg Subtype.val (e.apply_symm_apply ⟨y, hF₂ j hy⟩)] using hy

/-- Template Venn-diagram bijection lemma: if a template `T : Fin r → Finset (Fin b)` on
`Finset.univ` and a family `F : Fin r → Finset α` of subsets of `B` have equal Venn-atom
cardinalities, there exists `e : Fin b ≃ ↑B` mapping each `T j` to `F j`. -/
theorem exists_equiv_forall_map_eq_of_vennAtom_card_eq {α : Type*} [DecidableEq α] {b r : ℕ}
    (T : Fin r → Finset (Fin b)) {B : Finset α} {F : Fin r → Finset α} (hFB : ∀ j, F j ⊆ B)
    (hcard : ∀ v : Fin r → Bool, (vennAtom Finset.univ T v).card = (vennAtom B F v).card) :
    ∃ e : Fin b ≃ ↑B, ∀ j : Fin r,
      F j = (T j).map ⟨fun i ↦ (e i : α), fun _ _ h ↦ e.injective (Subtype.ext h)⟩ := by
  obtain ⟨e₀, hmem⟩ := exists_equiv_mem_iff_of_vennAtom_card_eq Finset.univ T B F hcard
  let uEquiv : Fin b ≃ ↑(Finset.univ : Finset (Fin b)) :=
    ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e : Fin b ≃ ↑B := uEquiv.trans e₀
  refine ⟨e, fun j ↦ ?_⟩; ext y; rw [Finset.mem_map]
  refine ⟨fun hy ↦ ?_, fun ⟨i, hi, h⟩ ↦ h ▸ (hmem (uEquiv i) j).mpr hi⟩
  let i : Fin b := e.symm ⟨y, hFB j hy⟩
  have hei : (e i : α) = y := congr_arg Subtype.val (e.apply_symm_apply ⟨y, hFB j hy⟩)
  exact ⟨i, (hmem (uEquiv i) j).mp (hei.symm ▸ hy), hei⟩

/-- Mapping `Finset.univ` along the embedding induced by `a : Fin b ≃ ↑B` recovers `B`. -/
@[scoped simp] theorem map_univ_equivSubtype {α : Type*} {b : ℕ} (B : Finset α) (a : Fin b ≃ ↑B) :
    (Finset.univ : Finset (Fin b)).map
      ⟨fun i ↦ (a i : α), fun _ _ h ↦ a.injective (Subtype.ext h)⟩ = B := by
  ext x; rw [Finset.mem_map]
  exact ⟨fun ⟨i, _, h⟩ ↦ h ▸ (a i).2, fun hx ↦
    ⟨a.symm ⟨x, hx⟩, Finset.mem_univ _, congr_arg Subtype.val (a.apply_symm_apply ⟨x, hx⟩)⟩⟩

private lemma card_filter_vennSig {α : Type*} [DecidableEq α] {r : ℕ} (B : Finset α)
    (F : Fin r → Finset α) (q : (Fin r → Bool) → Bool) :
    (B.filter (fun x ↦ q (fun j ↦ decide (x ∈ F j)) = true)).card =
      ∑ v : Fin r → Bool, if q v = true then (vennAtom B F v).card else 0 := by
  rw [← Finset.sum_filter]
  have hbij : B.filter (fun x ↦ q (fun j ↦ decide (x ∈ F j)) = true) =
      (Finset.univ.filter (fun v : Fin r → Bool ↦ q v = true)).biUnion (vennAtom B F) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_vennAtom]
    exact ⟨fun ⟨hxB, hq⟩ ↦ ⟨fun j ↦ decide (x ∈ F j), hq, hxB, fun _ ↦ rfl⟩,
      fun ⟨v, hqv, hxB, hv⟩ ↦ ⟨hxB, (funext hv).symm ▸ hqv⟩⟩
  rw [hbij, Finset.card_biUnion (fun _ _ _ _ hne ↦ disjoint_vennAtom B F hne)]

private lemma sum_fin_two_bool {M : Type*} [AddCommMonoid M] (g : (Fin 2 → Bool) → M) :
    (∑ v : Fin 2 → Bool, g v) = ∑ b₀ : Bool, ∑ b₁ : Bool, g ![b₀, b₁] := by
  let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    ⟨fun p ↦ ![p.1, p.2], fun v ↦ (v 0, v 1), fun ⟨_, _⟩ ↦ rfl,
      fun v ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]; rfl

private lemma sum_fin_three_bool {M : Type*} [AddCommMonoid M] (g : (Fin 3 → Bool) → M) :
    (∑ v : Fin 3 → Bool, g v) = ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, g ![b₀, b₁, b₂] := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    ⟨fun p ↦ ![p.1, p.2.1, p.2.2], fun v ↦ (v 0, v 1, v 2), fun ⟨_, _, _⟩ ↦ rfl,
      fun v ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp]; simp only [Fintype.sum_prod_type]; rfl

private lemma filter_decide_eq {α : Type*} [DecidableEq α] {B S : Finset α} (h : S ⊆ B) :
    B.filter (fun x ↦ decide (x ∈ S) = true) = S := by
  ext x; simp only [decide_eq_true_eq, Finset.mem_filter, and_iff_right_iff_imp]; exact @h x

private lemma filter_and_decide_eq {α : Type*} [DecidableEq α] {B S₁ S₂ : Finset α} (h : S₁ ⊆ B) :
    B.filter (fun x ↦ (decide (x ∈ S₁) && decide (x ∈ S₂)) = true) = S₁ ∩ S₂ := by
  ext x; simp only [Finset.mem_filter, Finset.mem_inter, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨h hx.1, hx⟩⟩

private abbrev atom2 {α : Type*} [DecidableEq α] (B : Finset α) (F : Fin 2 → Finset α)
    (b₀ b₁ : Bool) : ℕ := (vennAtom B F ![b₀, b₁]).card

private lemma vennAtom_two_system {α : Type*} [DecidableEq α] (B : Finset α)
    (F : Fin 2 → Finset α) (hF : ∀ j, F j ⊆ B) :
    B.card = atom2 B F true true + atom2 B F true false +
        atom2 B F false true + atom2 B F false false ∧
      (F 0).card = atom2 B F true true + atom2 B F true false ∧
      (F 1).card = atom2 B F true true + atom2 B F false true ∧
      (F 0 ∩ F 1).card = atom2 B F true true := by
  have eq_i (i : Fin 2) : (F i).card = ∑ b₀ : Bool, ∑ b₁ : Bool,
      if ![b₀, b₁] i = true then atom2 B F b₀ b₁ else 0 := by
    have h := card_filter_vennSig B F (· i)
    rwa [filter_decide_eq (hF i), sum_fin_two_bool] at h
  have hB := card_filter_vennSig B F (fun _ ↦ true)
  rw [(by ext x; simp : B.filter (fun _ ↦ true = true) = B), sum_fin_two_bool] at hB
  have h01 := card_filter_vennSig B F (fun v ↦ v 0 && v 1)
  rw [filter_and_decide_eq (hF 0), sum_fin_two_bool] at h01
  have h0 := eq_i 0; have h1 := eq_i 1
  simp only [Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.and_self,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hB h0 h1 h01
  dsimp only [atom2] at *; omega

/-- Möbius determination for `r = 2`: if `(B₁, F₁)` and `(B₂, F₂)` have equal ambient size,
singleton sizes, and pairwise intersection size, then all `4` Venn-diagram atom cardinalities
agree. -/
theorem vennAtom_card_eq_of_inter_two {α β : Type*} [DecidableEq α] [DecidableEq β]
    {B₁ : Finset α} {F₁ : Fin 2 → Finset α} {B₂ : Finset β} {F₂ : Fin 2 → Finset β}
    (hF₁ : ∀ j, F₁ j ⊆ B₁) (hF₂ : ∀ j, F₂ j ⊆ B₂)
    (hB : B₁.card = B₂.card)
    (h0 : (F₁ 0).card = (F₂ 0).card) (h1 : (F₁ 1).card = (F₂ 1).card)
    (h01 : (F₁ 0 ∩ F₁ 1).card = (F₂ 0 ∩ F₂ 1).card) :
    ∀ v : Fin 2 → Bool, (vennAtom B₁ F₁ v).card = (vennAtom B₂ F₂ v).card := by
  obtain ⟨eB1, e0_1, e1_1, e01_1⟩ := vennAtom_two_system B₁ F₁ hF₁
  obtain ⟨eB2, e0_2, e1_2, e01_2⟩ := vennAtom_two_system B₂ F₂ hF₂
  dsimp only [atom2] at *; intro v
  rw [(by ext i; fin_cases i <;> rfl : v = ![v 0, v 1])]; cases v 0 <;> cases v 1 <;> omega

private abbrev atom3 {α : Type*} [DecidableEq α] (B : Finset α) (F : Fin 3 → Finset α)
    (b₀ b₁ b₂ : Bool) : ℕ := (vennAtom B F ![b₀, b₁, b₂]).card

private lemma vennAtom_three_system {α : Type*} [DecidableEq α] (B : Finset α)
    (F : Fin 3 → Finset α) (hF : ∀ j, F j ⊆ B) :
    B.card = atom3 B F true true true + atom3 B F true true false +
        atom3 B F true false true + atom3 B F true false false +
        atom3 B F false true true + atom3 B F false true false +
        atom3 B F false false true + atom3 B F false false false ∧
      (F 0).card = atom3 B F true true true + atom3 B F true true false +
        atom3 B F true false true + atom3 B F true false false ∧
      (F 1).card = atom3 B F true true true + atom3 B F true true false +
        atom3 B F false true true + atom3 B F false true false ∧
      (F 2).card = atom3 B F true true true + atom3 B F true false true +
        atom3 B F false true true + atom3 B F false false true ∧
      (F 0 ∩ F 1).card = atom3 B F true true true + atom3 B F true true false ∧
      (F 0 ∩ F 2).card = atom3 B F true true true + atom3 B F true false true ∧
      (F 1 ∩ F 2).card = atom3 B F true true true + atom3 B F false true true ∧
      (F 0 ∩ F 1 ∩ F 2).card = atom3 B F true true true := by
  have eq_i (i : Fin 3) : (F i).card = ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      if ![b₀, b₁, b₂] i = true then atom3 B F b₀ b₁ b₂ else 0 := by
    have h := card_filter_vennSig B F (· i); rwa [filter_decide_eq (hF i), sum_fin_three_bool] at h
  have eq_ij (i j : Fin 3) : (F i ∩ F j).card = ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      if (![b₀, b₁, b₂] i && ![b₀, b₁, b₂] j) = true then atom3 B F b₀ b₁ b₂ else 0 := by
    have h := card_filter_vennSig B F (fun v ↦ v i && v j)
    rwa [filter_and_decide_eq (hF i), sum_fin_three_bool] at h
  have hB := card_filter_vennSig B F (fun _ ↦ true)
  rw [(by ext x; simp : B.filter (fun _ ↦ true = true) = B), sum_fin_three_bool] at hB
  have h012 := card_filter_vennSig B F (fun v ↦ v 0 && v 1 && v 2)
  have hf012 : B.filter (fun x ↦
      (decide (x ∈ F 0) && decide (x ∈ F 1) && decide (x ∈ F 2)) = true) = F 0 ∩ F 1 ∩ F 2 := by
    ext x; simp only [Finset.mem_filter, Finset.mem_inter, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hF 0 hx.1.1, hx⟩⟩
  rw [hf012, sum_fin_three_bool] at h012
  have s0 := eq_i 0; have s1 := eq_i 1; have s2 := eq_i 2
  have s01 := eq_ij 0 1; have s02 := eq_ij 0 2; have s12 := eq_ij 1 2
  simp only [Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    ↓reduceIte, add_zero] at hB s0 s1 s2 s01 s02 s12 h012
  dsimp only [atom3] at *; omega

/-- Möbius determination for `r = 3`: if `(B₁, F₁)` and `(B₂, F₂)` have equal ambient size,
singleton sizes, pairwise intersection sizes, and triple intersection size, then all `8`
Venn-diagram atom cardinalities agree. -/
theorem vennAtom_card_eq_of_inter_three {α β : Type*} [DecidableEq α] [DecidableEq β]
    {B₁ : Finset α} {F₁ : Fin 3 → Finset α} {B₂ : Finset β} {F₂ : Fin 3 → Finset β}
    (hF₁ : ∀ j, F₁ j ⊆ B₁) (hF₂ : ∀ j, F₂ j ⊆ B₂) (hB : B₁.card = B₂.card)
    (h0 : (F₁ 0).card = (F₂ 0).card) (h1 : (F₁ 1).card = (F₂ 1).card)
    (h2 : (F₁ 2).card = (F₂ 2).card)
    (h01 : (F₁ 0 ∩ F₁ 1).card = (F₂ 0 ∩ F₂ 1).card)
    (h02 : (F₁ 0 ∩ F₁ 2).card = (F₂ 0 ∩ F₂ 2).card)
    (h12 : (F₁ 1 ∩ F₁ 2).card = (F₂ 1 ∩ F₂ 2).card)
    (h012 : (F₁ 0 ∩ F₁ 1 ∩ F₁ 2).card = (F₂ 0 ∩ F₂ 1 ∩ F₂ 2).card) :
    ∀ v : Fin 3 → Bool, (vennAtom B₁ F₁ v).card = (vennAtom B₂ F₂ v).card := by
  obtain ⟨eB1, e0_1, e1_1, e2_1, e01_1, e02_1, e12_1, e012_1⟩ := vennAtom_three_system B₁ F₁ hF₁
  obtain ⟨eB2, e0_2, e1_2, e2_2, e01_2, e02_2, e12_2, e012_2⟩ := vennAtom_three_system B₂ F₂ hF₂
  dsimp only [atom3] at *; intro v
  rw [(by ext i; fin_cases i <;> rfl : v = ![v 0, v 1, v 2])]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> omega

end VennAtoms

/-! ### Explicit cap templates and `IsCapTemplate` verification -/

section ExplicitTemplates

/-- Dependent-set template for $6$-dimensional $9$-caps of type $5\text{-}5\text{-}(3)$ on
`Fin 7`. -/
@[expose] def template9_dim6_553 : Fin 2 → Finset (Fin 7)
  | ⟨0, _⟩ => {0, 1, 2, 3, 4}
  | ⟨1, _⟩ => {2, 3, 4, 5, 6}
@[simp, grind =] theorem template9_dim6_553_zero : template9_dim6_553 0 = {0, 1, 2, 3, 4} := rfl
@[simp, grind =] theorem template9_dim6_553_one : template9_dim6_553 1 = {2, 3, 4, 5, 6} := rfl
theorem isCapTemplate_template9_dim6_553 : IsCapTemplate template9_dim6_553 := by decide

/-- Dependent-set template for $7$-dimensional $10$-caps of type $7\text{-}5\text{-}(4)$ on
`Fin 8`. -/
@[expose] def template10_754 : Fin 2 → Finset (Fin 8)
  | ⟨0, _⟩ => {0, 1, 2, 3, 4, 5, 6}
  | ⟨1, _⟩ => {3, 4, 5, 6, 7}
@[simp, grind =] theorem template10_754_zero : template10_754 0 = {0, 1, 2, 3, 4, 5, 6} := rfl
@[simp, grind =] theorem template10_754_one : template10_754 1 = {3, 4, 5, 6, 7} := rfl
theorem isCapTemplate_template10_754 : IsCapTemplate template10_754 := by decide

/-- Dependent-set template for $7$-dimensional $10$-caps of type $5\text{-}5\text{-}(2)$ on
`Fin 8`. -/
@[expose] def template10_552 : Fin 2 → Finset (Fin 8)
  | ⟨0, _⟩ => {0, 1, 2, 3, 4}
  | ⟨1, _⟩ => {3, 4, 5, 6, 7}
@[simp, grind =] theorem template10_552_zero : template10_552 0 = {0, 1, 2, 3, 4} := rfl
@[simp, grind =] theorem template10_552_one : template10_552 1 = {3, 4, 5, 6, 7} := rfl
theorem isCapTemplate_template10_552 : IsCapTemplate template10_552 := by decide

/-- Dependent-set template for $7$-dimensional $10$-caps of type $5\text{-}5\text{-}(3)$ on
`Fin 8`. -/
@[expose] def template10_553 : Fin 2 → Finset (Fin 8)
  | ⟨0, _⟩ => {0, 1, 2, 3, 4}
  | ⟨1, _⟩ => {2, 3, 4, 5, 6}
@[simp, grind =] theorem template10_553_zero : template10_553 0 = {0, 1, 2, 3, 4} := rfl
@[simp, grind =] theorem template10_553_one : template10_553 1 = {2, 3, 4, 5, 6} := rfl
theorem isCapTemplate_template10_553 : IsCapTemplate template10_553 := by decide

/-- Dependent-set template for $7$-dimensional $11$-caps of type $7\text{-}5\text{-}5\text{-}(4,
4, 3)$ on `Fin 8`. -/
@[expose] def template11_755_443 : Fin 3 → Finset (Fin 8)
  | ⟨0, _⟩ => {0, 1, 2, 3, 4, 5, 6}
  | ⟨1, _⟩ => {3, 4, 5, 6, 7}
  | ⟨2, _⟩ => {0, 1, 5, 6, 7}
@[simp, grind =] theorem template11_755_443_zero :
    template11_755_443 0 = {0, 1, 2, 3, 4, 5, 6} := rfl
@[simp, grind =] theorem template11_755_443_one : template11_755_443 1 = {3, 4, 5, 6, 7} := rfl
@[simp, grind =] theorem template11_755_443_two : template11_755_443 2 = {0, 1, 5, 6, 7} := rfl
theorem isCapTemplate_template11_755_443 : IsCapTemplate template11_755_443 := by decide

/-- Dependent-set template for $7$-dimensional $11$-caps of type $5\text{-}5\text{-}5\text{-}(3,
3, 3)$ on `Fin 8`. -/
@[expose] def template11_555_333 : Fin 3 → Finset (Fin 8)
  | ⟨0, _⟩ => {0, 1, 2, 3, 4}
  | ⟨1, _⟩ => {2, 3, 4, 5, 6}
  | ⟨2, _⟩ => {0, 2, 3, 5, 7}
@[simp, grind =] theorem template11_555_333_zero : template11_555_333 0 = {0, 1, 2, 3, 4} := rfl
@[simp, grind =] theorem template11_555_333_one : template11_555_333 1 = {2, 3, 4, 5, 6} := rfl
@[simp, grind =] theorem template11_555_333_two : template11_555_333 2 = {0, 2, 3, 5, 7} := rfl
theorem isCapTemplate_template11_555_333 : IsCapTemplate template11_555_333 := by decide

/-- Dependent-set template for $7$-dimensional $11$-caps of type $5\text{-}5\text{-}5\text{-}(3,
3, 2)$ on `Fin 8`. -/
@[expose] def template11_555_332 : Fin 3 → Finset (Fin 8)
  | ⟨0, _⟩ => {0, 1, 2, 3, 4}
  | ⟨1, _⟩ => {2, 3, 4, 5, 6}
  | ⟨2, _⟩ => {0, 1, 2, 6, 7}
@[simp, grind =] theorem template11_555_332_zero : template11_555_332 0 = {0, 1, 2, 3, 4} := rfl
@[simp, grind =] theorem template11_555_332_one : template11_555_332 1 = {2, 3, 4, 5, 6} := rfl
@[simp, grind =] theorem template11_555_332_two : template11_555_332 2 = {0, 1, 2, 6, 7} := rfl
theorem isCapTemplate_template11_555_332 : IsCapTemplate template11_555_332 := by decide

/-- Dependent-set template for $7$-dimensional $12$-caps of type
$7\text{-}5\text{-}5\text{-}5\text{-}(4, 4, 4, 3, 3, 3)$ on `Fin 8`. -/
@[expose] def template12_7555 : Fin 4 → Finset (Fin 8)
  | ⟨0, _⟩ => {0, 1, 2, 3, 4, 5, 6}
  | ⟨1, _⟩ => {3, 4, 5, 6, 7}
  | ⟨2, _⟩ => {0, 1, 5, 6, 7}
  | ⟨3, _⟩ => {0, 2, 4, 6, 7}
@[simp, grind =] theorem template12_7555_zero : template12_7555 0 = {0, 1, 2, 3, 4, 5, 6} := rfl
@[simp, grind =] theorem template12_7555_one : template12_7555 1 = {3, 4, 5, 6, 7} := rfl
@[simp, grind =] theorem template12_7555_two : template12_7555 2 = {0, 1, 5, 6, 7} := rfl
@[simp, grind =] theorem template12_7555_three : template12_7555 3 = {0, 2, 4, 6, 7} := rfl
theorem isCapTemplate_template12_7555 : IsCapTemplate template12_7555 := by decide

/-- Dependent-set template for $7$-dimensional $12$-caps of type
$5\text{-}5\text{-}5\text{-}5\text{-}(2, 3, 3, 3, 3, 3)$ on `Fin 8`, ordered so `(0, 1)` is the
unique pair with intersection size `2`. -/
@[expose] def template12_233333 : Fin 4 → Finset (Fin 8)
  | ⟨0, _⟩ => {0, 1, 2, 6, 7}
  | ⟨1, _⟩ => {2, 3, 4, 5, 6}
  | ⟨2, _⟩ => {0, 1, 2, 3, 4}
  | ⟨3, _⟩ => {1, 2, 3, 5, 7}
@[simp, grind =] theorem template12_233333_zero : template12_233333 0 = {0, 1, 2, 6, 7} := rfl
@[simp, grind =] theorem template12_233333_one : template12_233333 1 = {2, 3, 4, 5, 6} := rfl
@[simp, grind =] theorem template12_233333_two : template12_233333 2 = {0, 1, 2, 3, 4} := rfl
@[simp, grind =] theorem template12_233333_three : template12_233333 3 = {1, 2, 3, 5, 7} := rfl
theorem isCapTemplate_template12_233333 : IsCapTemplate template12_233333 := by decide

/-- Dependent-set template for $7$-dimensional $12$-caps of type
$5\text{-}5\text{-}5\text{-}5\text{-}(2, 3, 3, 3, 3, 2)$ on `Fin 8`, ordered so `(0, 1)` and
`(2, 3)` are the two disjoint pairs with intersection size `2`. -/
@[expose] def template12_233332 : Fin 4 → Finset (Fin 8)
  | ⟨0, _⟩ => {0, 1, 2, 3, 4}
  | ⟨1, _⟩ => {1, 3, 5, 6, 7}
  | ⟨2, _⟩ => {0, 1, 2, 6, 7}
  | ⟨3, _⟩ => {2, 3, 4, 5, 6}
@[simp, grind =] theorem template12_233332_zero : template12_233332 0 = {0, 1, 2, 3, 4} := rfl
@[simp, grind =] theorem template12_233332_one : template12_233332 1 = {1, 3, 5, 6, 7} := rfl
@[simp, grind =] theorem template12_233332_two : template12_233332 2 = {0, 1, 2, 6, 7} := rfl
@[simp, grind =] theorem template12_233332_three : template12_233332 3 = {2, 3, 4, 5, 6} := rfl
theorem isCapTemplate_template12_233332 : IsCapTemplate template12_233332 := by decide

/-- Non-cap family of three `5`-element subsets of `Fin 8` with pairwise intersections `3, 3, 3`
and union `{0, 1, 2, 3, 4, 5, 6}` of size `7`, whose three-way symmetric difference is `{2}`. -/
@[expose] def badTemplate11_555_333 : Fin 3 → Finset (Fin 8)
  | ⟨0, _⟩ => {0, 1, 2, 3, 4}
  | ⟨1, _⟩ => {2, 3, 4, 5, 6}
  | ⟨2, _⟩ => {0, 1, 2, 5, 6}
@[simp, grind =] theorem badTemplate11_555_333_zero :
    badTemplate11_555_333 0 = {0, 1, 2, 3, 4} := rfl
@[simp, grind =] theorem badTemplate11_555_333_one :
    badTemplate11_555_333 1 = {2, 3, 4, 5, 6} := rfl
@[simp, grind =] theorem badTemplate11_555_333_two :
    badTemplate11_555_333 2 = {0, 1, 2, 5, 6} := rfl
/-- Injectivity, cardinalities, intersections, and non-cap property of `badTemplate11_555_333`. -/
theorem badTemplate11_555_333_props :
    Function.Injective badTemplate11_555_333 ∧ (∀ j, (badTemplate11_555_333 j).card = 5) ∧
      (badTemplate11_555_333 0 ∩ badTemplate11_555_333 1).card = 3 ∧
      (badTemplate11_555_333 0 ∩ badTemplate11_555_333 2).card = 3 ∧
      (badTemplate11_555_333 1 ∩ badTemplate11_555_333 2).card = 3 ∧
      ¬ IsCapTemplate badTemplate11_555_333 := by decide

/-- Non-cap family of four `5`-element subsets of `Fin 8` with pairwise intersections
`2, 3, 3, 3, 3, 3` whose subfamily `{1, 2, 3}` has union of size `7`. -/
@[expose] def badTemplate12_233333 : Fin 4 → Finset (Fin 8)
  | ⟨0, _⟩ => {0, 3, 5, 6, 7}
  | ⟨1, _⟩ => {0, 1, 2, 3, 4}
  | ⟨2, _⟩ => {2, 3, 4, 5, 6}
  | ⟨3, _⟩ => {0, 1, 2, 5, 6}
@[simp, grind =] theorem badTemplate12_233333_zero :
    badTemplate12_233333 0 = {0, 3, 5, 6, 7} := rfl
@[simp, grind =] theorem badTemplate12_233333_one :
    badTemplate12_233333 1 = {0, 1, 2, 3, 4} := rfl
@[simp, grind =] theorem badTemplate12_233333_two :
    badTemplate12_233333 2 = {2, 3, 4, 5, 6} := rfl
@[simp, grind =] theorem badTemplate12_233333_three :
    badTemplate12_233333 3 = {0, 1, 2, 5, 6} := rfl
/-- Injectivity, cardinalities, intersections, and non-cap property of `badTemplate12_233333`. -/
theorem badTemplate12_233333_props :
    Function.Injective badTemplate12_233333 ∧ (∀ j, (badTemplate12_233333 j).card = 5) ∧
      (badTemplate12_233333 0 ∩ badTemplate12_233333 1).card = 2 ∧
      (badTemplate12_233333 0 ∩ badTemplate12_233333 2).card = 3 ∧
      (badTemplate12_233333 0 ∩ badTemplate12_233333 3).card = 3 ∧
      (badTemplate12_233333 1 ∩ badTemplate12_233333 2).card = 3 ∧
      (badTemplate12_233333 1 ∩ badTemplate12_233333 3).card = 3 ∧
      (badTemplate12_233333 2 ∩ badTemplate12_233333 3).card = 3 ∧
      ¬ IsCapTemplate badTemplate12_233333 := by decide

end ExplicitTemplates

/-! ### Template-matching theorems on arbitrary finite sets -/

section TemplateMatching

variable {α : Type*} [DecidableEq α]

private lemma match_two_templates {b : ℕ} (T : Fin 2 → Finset (Fin b))
    (hb : (Finset.univ : Finset (Fin b)).card = b) {B : Finset α} {F : Fin 2 → Finset α}
    (hFB : ∀ j, F j ⊆ B) (hB : B.card = b)
    (h0 : (F 0).card = (T 0).card) (h1 : (F 1).card = (T 1).card)
    (h01 : (F 0 ∩ F 1).card = (T 0 ∩ T 1).card) :
    ∃ a : Fin b ≃ ↑B, ∀ j : Fin 2,
      F j = (T j).map ⟨fun i ↦ (a i : α), fun _ _ h ↦ a.injective (Subtype.ext h)⟩ :=
  exists_equiv_forall_map_eq_of_vennAtom_card_eq T hFB
    (vennAtom_card_eq_of_inter_two (fun _ ↦ Finset.subset_univ _) hFB
      (hb.trans hB.symm) h0.symm h1.symm h01.symm)

private lemma match_three_templates (T : Fin 3 → Finset (Fin 8))
    {B : Finset α} {F : Fin 3 → Finset α}
    (hFB : ∀ j, F j ⊆ B) (hB : B.card = 8)
    (h0 : (F 0).card = (T 0).card) (h1 : (F 1).card = (T 1).card) (h2 : (F 2).card = (T 2).card)
    (h01 : (F 0 ∩ F 1).card = (T 0 ∩ T 1).card)
    (h02 : (F 0 ∩ F 2).card = (T 0 ∩ T 2).card)
    (h12 : (F 1 ∩ F 2).card = (T 1 ∩ T 2).card)
    (h012 : (F 0 ∩ F 1 ∩ F 2).card = (T 0 ∩ T 1 ∩ T 2).card) :
    ∃ a : Fin 8 ≃ ↑B, ∀ j : Fin 3,
      F j = (T j).map ⟨fun i ↦ (a i : α), fun _ _ h ↦ a.injective (Subtype.ext h)⟩ :=
  exists_equiv_forall_map_eq_of_vennAtom_card_eq T hFB
    (vennAtom_card_eq_of_inter_three (fun _ ↦ Finset.subset_univ _) hFB
      ((by decide : (Finset.univ : Finset (Fin 8)).card = 8).trans hB.symm)
      h0.symm h1.symm h2.symm h01.symm h02.symm h12.symm h012.symm)

/-- Any two `5`-element subsets of a `7`-element set `B` with intersection size `3` match
`template9_dim6_553` under a bijection `Fin 7 ≃ ↑B`. -/
theorem match_template9_dim6_553 {B : Finset α} {F : Fin 2 → Finset α}
    (hFB : ∀ j, F j ⊆ B) (hB : B.card = 7)
    (h0 : (F 0).card = 5) (h1 : (F 1).card = 5) (h01 : (F 0 ∩ F 1).card = 3) :
    ∃ a : Fin 7 ≃ ↑B, ∀ j : Fin 2,
      F j = (template9_dim6_553 j).map
        ⟨fun i ↦ (a i : α), fun _ _ h ↦ a.injective (Subtype.ext h)⟩ :=
  match_two_templates template9_dim6_553 (by decide) hFB hB h0 h1 h01

/-- Any subsets `F 0, F 1` of an `8`-element set `B` with sizes `7, 5` and intersection size `4`
match `template10_754` under a bijection `Fin 8 ≃ ↑B`. -/
theorem match_template10_754 {B : Finset α} {F : Fin 2 → Finset α}
    (hFB : ∀ j, F j ⊆ B) (hB : B.card = 8)
    (h0 : (F 0).card = 7) (h1 : (F 1).card = 5) (h01 : (F 0 ∩ F 1).card = 4) :
    ∃ a : Fin 8 ≃ ↑B, ∀ j : Fin 2,
      F j = (template10_754 j).map
        ⟨fun i ↦ (a i : α), fun _ _ h ↦ a.injective (Subtype.ext h)⟩ :=
  match_two_templates template10_754 (by decide) hFB hB h0 h1 h01

/-- Any two `5`-element subsets of an `8`-element set `B` with intersection size `2` match
`template10_552` under a bijection `Fin 8 ≃ ↑B`. -/
theorem match_template10_552 {B : Finset α} {F : Fin 2 → Finset α}
    (hFB : ∀ j, F j ⊆ B) (hB : B.card = 8)
    (h0 : (F 0).card = 5) (h1 : (F 1).card = 5) (h01 : (F 0 ∩ F 1).card = 2) :
    ∃ a : Fin 8 ≃ ↑B, ∀ j : Fin 2,
      F j = (template10_552 j).map
        ⟨fun i ↦ (a i : α), fun _ _ h ↦ a.injective (Subtype.ext h)⟩ :=
  match_two_templates template10_552 (by decide) hFB hB h0 h1 h01

/-- Any two `5`-element subsets of an `8`-element set `B` with intersection size `3` match
`template10_553` under a bijection `Fin 8 ≃ ↑B`. -/
theorem match_template10_553 {B : Finset α} {F : Fin 2 → Finset α}
    (hFB : ∀ j, F j ⊆ B) (hB : B.card = 8)
    (h0 : (F 0).card = 5) (h1 : (F 1).card = 5) (h01 : (F 0 ∩ F 1).card = 3) :
    ∃ a : Fin 8 ≃ ↑B, ∀ j : Fin 2,
      F j = (template10_553 j).map
        ⟨fun i ↦ (a i : α), fun _ _ h ↦ a.injective (Subtype.ext h)⟩ :=
  match_two_templates template10_553 (by decide) hFB hB h0 h1 h01

/-- Any three subsets of an `8`-element set `B` with sizes `7, 5, 5` and pairwise intersections
`4, 4, 3` automatically have union size `8` and match `template11_755_443` under a bijection
`Fin 8 ≃ ↑B`. -/
theorem match_template11_755_443 {B : Finset α} {F : Fin 3 → Finset α}
    (hFB : ∀ j, F j ⊆ B) (hB : B.card = 8)
    (h0 : (F 0).card = 7) (h1 : (F 1).card = 5) (h2 : (F 2).card = 5)
    (h01 : (F 0 ∩ F 1).card = 4) (h02 : (F 0 ∩ F 2).card = 4) (h12 : (F 1 ∩ F 2).card = 3) :
    ∃ a : Fin 8 ≃ ↑B, ∀ j : Fin 3,
      F j = (template11_755_443 j).map
        ⟨fun i ↦ (a i : α), fun _ _ h ↦ a.injective (Subtype.ext h)⟩ := by
  have h01u : (F 0 ∪ F 1).card = 8 := by have := Finset.card_union_add_card_inter (F 0) (F 1); omega
  have hU : (F 0 ∪ F 1 ∪ F 2).card = 8 :=
    le_antisymm (hB ▸ Finset.card_le_card
        (Finset.union_subset (Finset.union_subset (hFB 0) (hFB 1)) (hFB 2)))
      (h01u ▸ Finset.card_le_card Finset.subset_union_left)
  have h012 : (F 0 ∩ F 1 ∩ F 2).card = 2 := by have := card_union_three (F 0) (F 1) (F 2); omega
  exact match_three_templates template11_755_443 hFB hB h0 h1 h2 h01 h02 h12 h012

/-- Any three `5`-element subsets of an `8`-element set `B` whose union has size `8` and whose
pairwise intersections all have size `3` match `template11_555_333` under a bijection
`Fin 8 ≃ ↑B`. -/
theorem match_template11_555_333 {B : Finset α} {F : Fin 3 → Finset α}
    (hFB : ∀ j, F j ⊆ B) (hB : B.card = 8) (hU : (F 0 ∪ F 1 ∪ F 2).card = 8)
    (h0 : (F 0).card = 5) (h1 : (F 1).card = 5) (h2 : (F 2).card = 5)
    (h01 : (F 0 ∩ F 1).card = 3) (h02 : (F 0 ∩ F 2).card = 3) (h12 : (F 1 ∩ F 2).card = 3) :
    ∃ a : Fin 8 ≃ ↑B, ∀ j : Fin 3,
      F j = (template11_555_333 j).map
        ⟨fun i ↦ (a i : α), fun _ _ h ↦ a.injective (Subtype.ext h)⟩ := by
  have h012 : (F 0 ∩ F 1 ∩ F 2).card = 2 := by have := card_union_three (F 0) (F 1) (F 2); omega
  exact match_three_templates template11_555_333 hFB hB h0 h1 h2 h01 h02 h12 h012

/-- Any three `5`-element subsets of an `8`-element set `B` with pairwise intersections `3, 3, 2`
automatically have union size `8` and match `template11_555_332` under a bijection
`Fin 8 ≃ ↑B`. -/
theorem match_template11_555_332 {B : Finset α} {F : Fin 3 → Finset α}
    (hFB : ∀ j, F j ⊆ B) (hB : B.card = 8)
    (h0 : (F 0).card = 5) (h1 : (F 1).card = 5) (h2 : (F 2).card = 5)
    (h01 : (F 0 ∩ F 1).card = 3) (h02 : (F 0 ∩ F 2).card = 3) (h12 : (F 1 ∩ F 2).card = 2) :
    ∃ a : Fin 8 ≃ ↑B, ∀ j : Fin 3,
      F j = (template11_555_332 j).map
        ⟨fun i ↦ (a i : α), fun _ _ h ↦ a.injective (Subtype.ext h)⟩ := by
  have h12u : (F 1 ∪ F 2).card = 8 := by have := Finset.card_union_add_card_inter (F 1) (F 2); omega
  have hsub12 : F 1 ∪ F 2 ⊆ F 0 ∪ F 1 ∪ F 2 := fun x hx ↦
    (Finset.mem_union.mp hx).elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_union_right _ h))
      (Finset.mem_union_right _)
  have hU : (F 0 ∪ F 1 ∪ F 2).card = 8 :=
    le_antisymm (hB ▸ Finset.card_le_card
        (Finset.union_subset (Finset.union_subset (hFB 0) (hFB 1)) (hFB 2)))
      (h12u ▸ Finset.card_le_card hsub12)
  have h012 : (F 0 ∩ F 1 ∩ F 2).card = 1 := by have := card_union_three (F 0) (F 1) (F 2); omega
  exact match_three_templates template11_555_332 hFB hB h0 h1 h2 h01 h02 h12 h012

private def preimageFin {b : ℕ} {B : Finset α} (a : Fin b ≃ ↑B) (X : Finset α) : Finset (Fin b) :=
  Finset.univ.filter (fun i ↦ (a i : α) ∈ X)

private lemma map_preimageFin {b : ℕ} {B : Finset α} (a : Fin b ≃ ↑B) {X : Finset α}
    (hX : X ⊆ B) :
    (preimageFin a X).map ⟨fun i ↦ (a i : α), fun _ _ h ↦ a.injective (Subtype.ext h)⟩ = X := by
  ext y; rw [Finset.mem_map]
  refine ⟨fun ⟨i, hi, h⟩ ↦ h ▸ (Finset.mem_filter.mp hi).2, fun hy ↦ ?_⟩
  refine ⟨a.symm ⟨y, hX hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
    congr_arg Subtype.val (a.apply_symm_apply ⟨y, hX hy⟩)⟩
  simpa [congr_arg Subtype.val (a.apply_symm_apply ⟨y, hX hy⟩)] using hy

private lemma card_map_inter_two {b : ℕ} (e : Fin b ↪ α) (S₁ S₂ : Finset (Fin b)) :
    (S₁.map e ∩ S₂.map e).card = (S₁ ∩ S₂).card := by rw [← Finset.map_inter, Finset.card_map]

private lemma card_map_union_three {b : ℕ} (e : Fin b ↪ α) (S₁ S₂ S₃ : Finset (Fin b)) :
    (S₁.map e ∪ S₂.map e ∪ S₃.map e).card = (S₁ ∪ S₂ ∪ S₃).card := by
  rw [← Finset.map_union, ← Finset.map_union, Finset.card_map]

private lemma mem_of_union_eq_eight {U S : Finset (Fin 8)} (hU : (U ∪ S).card = 8) {i : Fin 8}
    (hi : i ∉ U) : i ∈ S := by
  have hall : U ∪ S = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hU]; decide)
  exact (Finset.mem_union.mp (hall ▸ Finset.mem_univ i)).resolve_left hi

private lemma card_inter_pair_eq_one_iff {i j : Fin 8} (hij : i ≠ j) (S : Finset (Fin 8)) :
    ({i, j} ∩ S).card = 1 ↔ (i ∈ S ↔ j ∉ S) := by
  have hflt : ({i, j} : Finset (Fin 8)) ∩ S = ({i, j} : Finset (Fin 8)).filter (· ∈ S) := by
    ext x; simp [Finset.mem_inter, Finset.mem_filter]
  rw [hflt, Finset.filter_insert, Finset.filter_singleton]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj, Finset.card_pair hij]

private lemma card_inter_triple_eq_two_of_mem {i j k : Fin 8} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {S : Finset (Fin 8)} (hk : k ∈ S) (hcard : ({i, j, k} ∩ S).card = 2) :
    i ∈ S ↔ j ∉ S := by
  have hflt : ({i, j, k} : Finset (Fin 8)) ∩ S = insert k (({i, j} : Finset (Fin 8)) ∩ S) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by tauto, fun h ↦ h.elim (fun r ↦ ⟨Or.inr (Or.inr r), r ▸ hk⟩) (by tauto)⟩
  have hknot : k ∉ ({i, j} : Finset (Fin 8)) ∩ S := by simp [hik.symm, hjk.symm]
  rw [hflt, Finset.card_insert_of_notMem hknot] at hcard
  exact (card_inter_pair_eq_one_iff hij S).mp (by omega)

/-- Elementary `2`-group action on `Fin 8` generated by `(0 1)`, `(3 4)`, and `(5 6)`. -/
private def swapPerm8 (b₀ b₃ b₅ : Bool) : Equiv.Perm (Fin 8) :=
  ((if b₀ then Equiv.refl _ else Equiv.swap 0 1).trans
    (if b₃ then Equiv.refl _ else Equiv.swap 3 4)).trans
    (if b₅ then Equiv.refl _ else Equiv.swap 5 6)

private lemma symm_swapPerm8 (b₀ b₃ b₅ : Bool) :
    (swapPerm8 b₀ b₃ b₅).symm = swapPerm8 b₀ b₃ b₅ := by
  cases b₀ <;> cases b₃ <;> cases b₅ <;> ext x <;> revert x <;> decide

private lemma map_swapPerm8_template11_755 (b₀ b₃ b₅ : Bool) (j : Fin 3) :
    (template11_755_443 j).map (swapPerm8 b₀ b₃ b₅).toEmbedding = template11_755_443 j := by
  ext x; rw [Finset.mem_map_equiv]
  cases b₀ <;> cases b₃ <;> cases b₅ <;> fin_cases j <;> fin_cases x <;> decide

private lemma map_swapPerm8_template11_332 (b₀ b₃ : Bool) (j : Fin 3) :
    (template11_555_332 j).map (swapPerm8 b₀ b₃ true).toEmbedding = template11_555_332 j := by
  ext x; rw [Finset.mem_map_equiv]
  cases b₀ <;> cases b₃ <;> fin_cases j <;> fin_cases x <;> decide

private lemma eq_map_swapPerm8_iff {T S : Finset (Fin 8)} (π : Equiv.Perm (Fin 8))
    (hsymm : π.symm = π) (h : ∀ x : Fin 8, x ∈ S ↔ π x ∈ T) : S = T.map π.toEmbedding := by
  ext x; rw [Finset.mem_map_equiv, hsymm]; exact h x

private lemma map_trans_equivSubtype {β : Type*} {b : ℕ} {B : Finset β} (π : Equiv.Perm (Fin b))
    (a₀ : Fin b ≃ ↑B) (S : Finset (Fin b)) :
    S.map ⟨fun i ↦ ((π.trans a₀) i : β),
      fun _ _ h ↦ (π.trans a₀).injective (Subtype.ext h)⟩ =
      (S.map π.toEmbedding).map ⟨fun i ↦ (a₀ i : β), fun _ _ h ↦ a₀.injective (Subtype.ext h)⟩ := by
  rw [Finset.map_map]; rfl

private lemma card_union_eq_eight_of_card {U S : Finset (Fin 8)} (hU : U.card = 8) :
    (U ∪ S).card = 8 :=
  le_antisymm (by simpa using Finset.card_le_univ (U ∪ S))
    (hU.symm.trans_le (Finset.card_le_card Finset.subset_union_left))

private lemma mem_template12_7555_three_swapPerm8 (b₀ b₃ b₅ : Bool) (x : Fin 8) :
    swapPerm8 b₀ b₃ b₅ x ∈ template12_7555 3 ↔ ((x = 0 ∧ b₀ = true) ∨ (x = 1 ∧ b₀ = false) ∨
      x = 2 ∨ (x = 3 ∧ b₃ = false) ∨ (x = 4 ∧ b₃ = true) ∨ (x = 5 ∧ b₅ = false) ∨
      (x = 6 ∧ b₅ = true) ∨ x = 7) := by
  cases b₀ <;> cases b₃ <;> cases b₅ <;> fin_cases x <;> decide

private lemma mem_template12_233333_three_swapPerm8 (b₀ b₃ : Bool) (x : Fin 8) :
    swapPerm8 b₀ b₃ true x ∈ template12_233333 3 ↔ ((x = 0 ∧ b₀ = false) ∨ (x = 1 ∧ b₀ = true) ∨
      x = 2 ∨ (x = 3 ∧ b₃ = true) ∨ (x = 4 ∧ b₃ = false) ∨ x = 5 ∨ x = 7) := by
  cases b₀ <;> cases b₃ <;> fin_cases x <;> decide

private lemma mem_template12_233332_one_swapPerm8 (b₀ b₃ : Bool) (x : Fin 8) :
    swapPerm8 b₀ b₃ true x ∈ template12_233332 1 ↔ ((x = 0 ∧ b₀ = false) ∨ (x = 1 ∧ b₀ = true) ∨
      (x = 3 ∧ b₃ = true) ∨ (x = 4 ∧ b₃ = false) ∨ x = 5 ∨ x = 6 ∨ x = 7) := by
  cases b₀ <;> cases b₃ <;> fin_cases x <;> decide

/-- Any four subsets of an `8`-element set `B` with sizes `7, 5, 5, 5`, pairwise intersections
`4, 4, 4, 3, 3, 3`, and `(F 1 ∪ F 2 ∪ F 3).card = 8` match `template12_7555` under a bijection
`Fin 8 ≃ ↑B`. -/
theorem match_template12_7555 {B : Finset α} {F : Fin 4 → Finset α}
    (hFB : ∀ j, F j ⊆ B) (hB : B.card = 8)
    (h0 : (F 0).card = 7) (h1 : (F 1).card = 5) (h2 : (F 2).card = 5) (h3 : (F 3).card = 5)
    (h01 : (F 0 ∩ F 1).card = 4) (h02 : (F 0 ∩ F 2).card = 4) (h03 : (F 0 ∩ F 3).card = 4)
    (h12 : (F 1 ∩ F 2).card = 3) (h13 : (F 1 ∩ F 3).card = 3) (h23 : (F 2 ∩ F 3).card = 3)
    (hU123 : (F 1 ∪ F 2 ∪ F 3).card = 8) :
    ∃ a : Fin 8 ≃ ↑B, ∀ j : Fin 4,
      F j = (template12_7555 j).map
        ⟨fun i ↦ (a i : α), fun _ _ h ↦ a.injective (Subtype.ext h)⟩ := by
  let G : Fin 3 → Finset α := ![F 0, F 1, F 2]
  obtain ⟨a₀, ha₀⟩ := match_template11_755_443 (F := G)
    (fun j ↦ by fin_cases j <;> exact hFB _) hB h0 h1 h2 h01 h02 h12
  let emb₀ : Fin 8 ↪ α := ⟨fun i ↦ (a₀ i : α), fun _ _ h ↦ a₀.injective (Subtype.ext h)⟩
  let T := template12_7555
  have hF0 : F 0 = (T 0).map emb₀ := ha₀ 0; have hF1 : F 1 = (T 1).map emb₀ := ha₀ 1
  have hF2 : F 2 = (T 2).map emb₀ := ha₀ 2
  let S₃ : Finset (Fin 8) := preimageFin a₀ (F 3)
  have hF3 : F 3 = S₃.map emb₀ := (map_preimageFin a₀ (hFB 3)).symm
  have hS3_card : S₃.card = 5 := by rw [← Finset.card_map emb₀, ← hF3, h3]
  have hS03 : (T 0 ∩ S₃).card = 4 := by rw [← card_map_inter_two emb₀, ← hF0, ← hF3, h03]
  have hS13 : (T 1 ∩ S₃).card = 3 := by rw [← card_map_inter_two emb₀, ← hF1, ← hF3, h13]
  have hS23 : (T 2 ∩ S₃).card = 3 := by rw [← card_map_inter_two emb₀, ← hF2, ← hF3, h23]
  have hSU123 : ((T 1 ∪ T 2) ∪ S₃).card = 8 := by
    rw [← card_map_union_three emb₀, ← hF1, ← hF2, ← hF3, hU123]
  have h2_mem : (2 : Fin 8) ∈ S₃ := mem_of_union_eq_eight hSU123 (by decide)
  have h7_mem : (7 : Fin 8) ∈ S₃ := by
    by_contra h7
    have hsub : S₃ ⊆ T 0 := fun x hx ↦ by
      fin_cases x <;> first | decide | exact False.elim (h7 hx)
    rw [Finset.inter_eq_right.mpr hsub, hS3_card] at hS03; omega
  have h123 : (T 1 ∩ T 2 ∩ S₃).card = 2 := by
    have hc : (T 1).card = 5 ∧ (T 2).card = 5 ∧ (T 1 ∩ T 2).card = 3 := by decide
    have hu := card_union_three (T 1) (T 2) S₃; omega
  rw [(by decide : T 1 ∩ T 2 = {5, 6, 7})] at h123
  have h56 : (5 : Fin 8) ∈ S₃ ↔ (6 : Fin 8) ∉ S₃ :=
    card_inter_triple_eq_two_of_mem (by decide) (by decide) (by decide) h7_mem h123
  have hp (u v : Fin 8) (huv : u ≠ v) (hd : Disjoint ({u, v} : Finset (Fin 8)) {5, 6, 7})
      (hc : (({u, v} ∪ {5, 6, 7}) ∩ S₃).card = 3) : u ∈ S₃ ↔ v ∉ S₃ := by
    have hdisj : Disjoint (({u, v} : Finset (Fin 8)) ∩ S₃) ({5, 6, 7} ∩ S₃) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left hd)
    rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hdisj, h123] at hc
    exact (card_inter_pair_eq_one_iff huv S₃).mp (by omega)
  have h34 := hp 3 4 (by decide) (by decide)
    ((by decide : T 1 = ({3, 4} : Finset (Fin 8)) ∪ {5, 6, 7}) ▸ hS13)
  have h01 := hp 0 1 (by decide) (by decide)
    ((by decide : T 2 = ({0, 1} : Finset (Fin 8)) ∪ {5, 6, 7}) ▸ hS23)
  let b₀ := decide ((0 : Fin 8) ∈ S₃); let b₃ := decide ((4 : Fin 8) ∈ S₃)
  let b₅ := decide ((6 : Fin 8) ∈ S₃); let π := swapPerm8 b₀ b₃ b₅
  have hS3_eq : S₃ = (T 3).map π.toEmbedding :=
    eq_map_swapPerm8_iff π (symm_swapPerm8 b₀ b₃ b₅) fun x ↦ by
      rw [mem_template12_7555_three_swapPerm8]
      fin_cases x <;> simp [b₀, b₃, b₅, h01, h2_mem, h34, h56, h7_mem]
  refine ⟨π.trans a₀, fun j ↦ ?_⟩; rw [map_trans_equivSubtype]; fin_cases j
  · exact hF0.trans (congr_arg (Finset.map emb₀) (map_swapPerm8_template11_755 b₀ b₃ b₅ 0).symm)
  · exact hF1.trans (congr_arg (Finset.map emb₀) (map_swapPerm8_template11_755 b₀ b₃ b₅ 1).symm)
  · exact hF2.trans (congr_arg (Finset.map emb₀) (map_swapPerm8_template11_755 b₀ b₃ b₅ 2).symm)
  · exact hF3.trans (congr_arg (Finset.map emb₀) hS3_eq)

/-- Any four `5`-element subsets of an `8`-element set `B` with `(F 0 ∩ F 1).card = 2`, the
other five pairwise intersections equal to `3`, and `(F 0 ∪ F 2 ∪ F 3).card = 8`,
`(F 1 ∪ F 2 ∪ F 3).card = 8` match `template12_233333` under a bijection `Fin 8 ≃ ↑B`. -/
theorem match_template12_233333 {B : Finset α} {F : Fin 4 → Finset α}
    (hFB : ∀ j, F j ⊆ B) (hB : B.card = 8) (hcard : ∀ j, (F j).card = 5)
    (h01 : (F 0 ∩ F 1).card = 2) (h02 : (F 0 ∩ F 2).card = 3) (h03 : (F 0 ∩ F 3).card = 3)
    (h12 : (F 1 ∩ F 2).card = 3) (h13 : (F 1 ∩ F 3).card = 3) (h23 : (F 2 ∩ F 3).card = 3)
    (hU023 : (F 0 ∪ F 2 ∪ F 3).card = 8) (hU123 : (F 1 ∪ F 2 ∪ F 3).card = 8) :
    ∃ a : Fin 8 ≃ ↑B, ∀ j : Fin 4,
      F j = (template12_233333 j).map
        ⟨fun i ↦ (a i : α), fun _ _ h ↦ a.injective (Subtype.ext h)⟩ := by
  let G : Fin 3 → Finset α := ![F 2, F 1, F 0]
  obtain ⟨a₀, ha₀⟩ := match_template11_555_332 (F := G)
    (fun j ↦ by fin_cases j <;> exact hFB _) hB (hcard 2) (hcard 1) (hcard 0)
    (by change (F 2 ∩ F 1).card = 3; rw [Finset.inter_comm, h12])
    (by change (F 2 ∩ F 0).card = 3; rw [Finset.inter_comm, h02])
    (by change (F 1 ∩ F 0).card = 2; rw [Finset.inter_comm, h01])
  let emb₀ : Fin 8 ↪ α := ⟨fun i ↦ (a₀ i : α), fun _ _ h ↦ a₀.injective (Subtype.ext h)⟩
  let T := template12_233333
  have hF2 : F 2 = (T 2).map emb₀ := ha₀ 0; have hF1 : F 1 = (T 1).map emb₀ := ha₀ 1
  have hF0 : F 0 = (T 0).map emb₀ := ha₀ 2
  let S₃ : Finset (Fin 8) := preimageFin a₀ (F 3)
  have hF3 : F 3 = S₃.map emb₀ := (map_preimageFin a₀ (hFB 3)).symm
  have hS3_card : S₃.card = 5 := by rw [← Finset.card_map emb₀, ← hF3, hcard 3]
  have hS03 : (T 0 ∩ S₃).card = 3 := by rw [← card_map_inter_two emb₀, ← hF0, ← hF3, h03]
  have hS13 : (T 1 ∩ S₃).card = 3 := by rw [← card_map_inter_two emb₀, ← hF1, ← hF3, h13]
  have hS23 : (T 2 ∩ S₃).card = 3 := by rw [← card_map_inter_two emb₀, ← hF2, ← hF3, h23]
  have hSU023 : ((T 0 ∪ T 2) ∪ S₃).card = 8 := by
    rw [← card_map_union_three emb₀, ← hF0, ← hF2, ← hF3, hU023]
  have hSU123 : ((T 1 ∪ T 2) ∪ S₃).card = 8 := by
    rw [← card_map_union_three emb₀, ← hF1, ← hF2, ← hF3, hU123]
  have h5_mem : (5 : Fin 8) ∈ S₃ := mem_of_union_eq_eight hSU023 (by decide)
  have h7_mem : (7 : Fin 8) ∈ S₃ := mem_of_union_eq_eight hSU123 (by decide)
  have hSU013 : ((T 0 ∪ T 1) ∪ S₃).card = 8 := card_union_eq_eight_of_card (by decide)
  have hSU0123 : (T 0 ∪ T 1 ∪ T 2 ∪ S₃).card = 8 := card_union_eq_eight_of_card (by decide)
  have hTc : (T 0).card = 5 ∧ (T 1).card = 5 ∧ (T 2).card = 5 ∧ (T 0 ∩ T 1).card = 2 ∧
      (T 0 ∩ T 2).card = 3 ∧ (T 1 ∩ T 2).card = 3 ∧ (T 0 ∩ T 1 ∩ T 2).card = 1 := by decide
  have hT013 : (T 0 ∩ T 1 ∩ S₃).card = 1 := by have := card_union_three (T 0) (T 1) S₃; omega
  have hT023 : (T 0 ∩ T 2 ∩ S₃).card = 2 := by have := card_union_three (T 0) (T 2) S₃; omega
  have hT123 : (T 1 ∩ T 2 ∩ S₃).card = 2 := by have := card_union_three (T 1) (T 2) S₃; omega
  have hT0123 : (T 0 ∩ T 1 ∩ T 2 ∩ S₃).card = 1 := by
    have := card_union_four (T 0) (T 1) (T 2) S₃; omega
  have h2_mem : (2 : Fin 8) ∈ S₃ := by
    rw [(by decide : T 0 ∩ T 1 ∩ T 2 = {2})] at hT0123
    by_contra h2; rw [(by simp [h2] : ({2} : Finset (Fin 8)) ∩ S₃ = ∅)] at hT0123
    exact absurd hT0123 (by decide)
  have h6_not_mem : (6 : Fin 8) ∉ S₃ :=
    ((card_inter_pair_eq_one_iff (by decide) S₃).mp ((by decide : T 0 ∩ T 1 = {2, 6}) ▸ hT013)).mp
      h2_mem
  have h01 : (0 : Fin 8) ∈ S₃ ↔ (1 : Fin 8) ∉ S₃ :=
    card_inter_triple_eq_two_of_mem (by decide) (by decide) (by decide) h2_mem
      ((by decide : T 0 ∩ T 2 = {0, 1, 2}) ▸ hT023)
  have h34 : (3 : Fin 8) ∈ S₃ ↔ (4 : Fin 8) ∉ S₃ :=
    card_inter_triple_eq_two_of_mem (by decide) (by decide) (by decide) h2_mem
      ((by decide : T 1 ∩ T 2 = {3, 4, 2}) ▸ hT123)
  let b₀ := decide ((1 : Fin 8) ∈ S₃); let b₃ := decide ((3 : Fin 8) ∈ S₃)
  let π := swapPerm8 b₀ b₃ true
  have hS3_eq : S₃ = (T 3).map π.toEmbedding :=
    eq_map_swapPerm8_iff π (symm_swapPerm8 b₀ b₃ true) fun x ↦ by
      rw [mem_template12_233333_three_swapPerm8]
      fin_cases x <;> simp [b₀, b₃, h01, h2_mem, h34, h5_mem, h6_not_mem, h7_mem]
  refine ⟨π.trans a₀, fun j ↦ ?_⟩; rw [map_trans_equivSubtype]; fin_cases j
  · exact hF0.trans (congr_arg (Finset.map emb₀) (map_swapPerm8_template11_332 b₀ b₃ 2).symm)
  · exact hF1.trans (congr_arg (Finset.map emb₀) (map_swapPerm8_template11_332 b₀ b₃ 1).symm)
  · exact hF2.trans (congr_arg (Finset.map emb₀) (map_swapPerm8_template11_332 b₀ b₃ 0).symm)
  · exact hF3.trans (congr_arg (Finset.map emb₀) hS3_eq)

private lemma card_union_three_of_ne {ι : Type*} [LinearOrder ι] {F : ι → Finset α} {m : ℕ}
    (htriple : ∀ i j k, i < j → j < k → (F i ∪ F j ∪ F k).card = m)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (F i ∪ F j ∪ F k).card = m := by
  have s {a b c : ι} (h₁ : a < b) (h₂ : b < c)
      (he : F i ∪ F j ∪ F k = F a ∪ F b ∪ F c := by ac_rfl) := he ▸ htriple a b c h₁ h₂
  rcases hij.lt_or_gt with h₁ | h₁ <;> rcases hik.lt_or_gt with h₂ | h₂ <;>
    rcases hjk.lt_or_gt with h₃ | h₃ <;>
    first | exact s h₁ h₃ | exact s h₂ h₃ | exact s h₂ h₁ | exact s h₁ h₂
          | exact s h₃ h₂ | exact s h₃ h₁

/-- Permutation-augmented form of `match_template12_233333`: if `F : Fin 4 → Finset α` has a
unique unordered pair `{i₀, j₀}` with intersection size `2` and all other pairwise intersections
equal to `3`, and all four triple unions have size `8`, then `template12_233333` matches `F ∘ σ`
for some `a : Fin 8 ≃ ↑B` and `σ : Equiv.Perm (Fin 4)` sending `(0, 1)` to `(i₀, j₀)`. -/
theorem match_template12_233333_perm {B : Finset α} {F : Fin 4 → Finset α}
    (hFB : ∀ j, F j ⊆ B) (hB : B.card = 8) (hcard : ∀ j, (F j).card = 5)
    {i₀ j₀ : Fin 4} (hne : i₀ ≠ j₀) (hpair2 : (F i₀ ∩ F j₀).card = 2)
    (hpair3 : ∀ i j, i ≠ j → ({i, j} : Finset (Fin 4)) ≠ {i₀, j₀} → (F i ∩ F j).card = 3)
    (htriple : ∀ i j k, i < j → j < k → (F i ∪ F j ∪ F k).card = 8) :
    ∃ (a : Fin 8 ≃ ↑B) (σ : Equiv.Perm (Fin 4)),
      σ 0 = i₀ ∧ σ 1 = j₀ ∧
      ∀ j : Fin 4, F (σ j) = (template12_233333 j).map
        ⟨fun i ↦ (a i : α), fun _ _ h ↦ a.injective (Subtype.ext h)⟩ := by
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 i₀
  let σ₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 (σ₁.symm j₀)
  let σ : Equiv.Perm (Fin 4) := σ₂.trans σ₁
  have hj0_ne : σ₁.symm j₀ ≠ 0 := fun h ↦ hne.symm (by simpa [σ₁] using congr_arg σ₁ h)
  have hσ0 : σ 0 = i₀ := by
    change σ₁ (σ₂ 0) = i₀
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hj0_ne.symm]; simp [σ₁]
  have hσ1 : σ 1 = j₀ := by change σ₁ (σ₂ 1) = j₀; simp [σ₂]
  have hpair_σ : ∀ p q : Fin 4, p ≠ q → ({p, q} : Finset (Fin 4)) ≠ {0, 1} →
      (F (σ p) ∩ F (σ q)).card = 3 := fun p q hpq hset ↦
    hpair3 (σ p) (σ q) (σ.injective.ne hpq) fun heq ↦ hset <| by
      ext t; have hmem : σ t ∈ ({σ p, σ q} : Finset (Fin 4)) ↔ σ t ∈ ({i₀, j₀} : Finset (Fin 4)) :=
        by rw [heq]
      rw [← hσ0, ← hσ1] at hmem; simpa [σ.injective.eq_iff] using hmem
  obtain ⟨a, ha⟩ := match_template12_233333 (F := F ∘ σ) (fun j ↦ hFB (σ j)) hB
    (fun j ↦ hcard (σ j)) (by change (F (σ 0) ∩ F (σ 1)).card = 2; rw [hσ0, hσ1, hpair2])
    (hpair_σ 0 2 (by decide) (by decide)) (hpair_σ 0 3 (by decide) (by decide))
    (hpair_σ 1 2 (by decide) (by decide)) (hpair_σ 1 3 (by decide) (by decide))
    (hpair_σ 2 3 (by decide) (by decide))
    (card_union_three_of_ne htriple (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)))
    (card_union_three_of_ne htriple (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)))
  exact ⟨a, σ, hσ0, hσ1, ha⟩

/-- When `F : Fin 4 → Finset α` consists of `5`-element subsets of an `8`-element set `B` with
`(F 0 ∩ F 1).card = 2` and `(F 2 ∩ F 3).card = 2`, all four triple unions automatically have
cardinality `8`. -/
theorem card_union_three_eq_eight_of_233332 {B : Finset α} {F : Fin 4 → Finset α}
    (hFB : ∀ j, F j ⊆ B) (hB : B.card = 8) (hcard : ∀ j, (F j).card = 5)
    (h01 : (F 0 ∩ F 1).card = 2) (h23 : (F 2 ∩ F 3).card = 2)
    {i j k : Fin 4} (hij : i < j) (hjk : j < k) :
    (F i ∪ F j ∪ F k).card = 8 := by
  have hu01 : (F 0 ∪ F 1).card = 8 := by
    have := Finset.card_union_add_card_inter (F 0) (F 1); have := hcard 0; have := hcard 1; omega
  have hu23 : (F 2 ∪ F 3).card = 8 := by
    have := Finset.card_union_add_card_inter (F 2) (F 3); have := hcard 2; have := hcard 3; omega
  have hle : (F i ∪ F j ∪ F k).card ≤ 8 :=
    hB ▸ Finset.card_le_card (Finset.union_subset (Finset.union_subset (hFB i) (hFB j)) (hFB k))
  have hcases : (i = 0 ∧ j = 1) ∨ (j = 2 ∧ k = 3) := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact le_antisymm hle (hu01 ▸ Finset.card_le_card Finset.subset_union_left)
  · have hsub : F 2 ∪ F 3 ⊆ F i ∪ F 2 ∪ F 3 := fun x hx ↦
      (Finset.mem_union.mp hx).elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_union_right _ h))
        (Finset.mem_union_right _)
    exact le_antisymm hle (hu23 ▸ Finset.card_le_card hsub)

/-- Any four `5`-element subsets of an `8`-element set `B` with `(F 0 ∩ F 1).card = 2`,
`(F 2 ∩ F 3).card = 2`, and the remaining four pairwise intersections equal to `3` automatically
have all four triple unions of size `8` and match `template12_233332` under a bijection
`Fin 8 ≃ ↑B`. -/
theorem match_template12_233332 {B : Finset α} {F : Fin 4 → Finset α}
    (hFB : ∀ j, F j ⊆ B) (hB : B.card = 8) (hcard : ∀ j, (F j).card = 5)
    (h01 : (F 0 ∩ F 1).card = 2) (h02 : (F 0 ∩ F 2).card = 3) (h03 : (F 0 ∩ F 3).card = 3)
    (h12 : (F 1 ∩ F 2).card = 3) (h13 : (F 1 ∩ F 3).card = 3) (h23 : (F 2 ∩ F 3).card = 2) :
    ∃ a : Fin 8 ≃ ↑B, ∀ j : Fin 4,
      F j = (template12_233332 j).map
        ⟨fun i ↦ (a i : α), fun _ _ h ↦ a.injective (Subtype.ext h)⟩ := by
  let G : Fin 3 → Finset α := ![F 0, F 3, F 2]
  obtain ⟨a₀, ha₀⟩ := match_template11_555_332 (F := G)
    (fun j ↦ by fin_cases j <;> exact hFB _) hB (hcard 0) (hcard 3) (hcard 2) h03 h02
    (by change (F 3 ∩ F 2).card = 2; rw [Finset.inter_comm, h23])
  let emb₀ : Fin 8 ↪ α := ⟨fun i ↦ (a₀ i : α), fun _ _ h ↦ a₀.injective (Subtype.ext h)⟩
  let T := template12_233332
  have hF0 : F 0 = (T 0).map emb₀ := ha₀ 0; have hF3 : F 3 = (T 3).map emb₀ := ha₀ 1
  have hF2 : F 2 = (T 2).map emb₀ := ha₀ 2
  let S₁ : Finset (Fin 8) := preimageFin a₀ (F 1)
  have hF1 : F 1 = S₁.map emb₀ := (map_preimageFin a₀ (hFB 1)).symm
  have hS1_card : S₁.card = 5 := by rw [← Finset.card_map emb₀, ← hF1, hcard 1]
  have hS01 : (T 0 ∩ S₁).card = 2 := by rw [← card_map_inter_two emb₀, ← hF0, ← hF1, h01]
  have hS21 : (T 2 ∩ S₁).card = 3 := by
    rw [Finset.inter_comm, ← card_map_inter_two emb₀, ← hF1, ← hF2, h12]
  have hS31 : (T 3 ∩ S₁).card = 3 := by
    rw [Finset.inter_comm, ← card_map_inter_two emb₀, ← hF1, ← hF3, h13]
  have hSU021 : ((T 0 ∪ T 2) ∪ S₁).card = 8 := by
    rw [← card_map_union_three emb₀, ← hF0, ← hF2, ← hF1, Finset.union_right_comm]
    exact card_union_three_eq_eight_of_233332 hFB hB hcard h01 h23 (by decide) (by decide)
  have hSU031 : ((T 0 ∪ T 3) ∪ S₁).card = 8 := by
    rw [← card_map_union_three emb₀, ← hF0, ← hF3, ← hF1, Finset.union_right_comm]
    exact card_union_three_eq_eight_of_233332 hFB hB hcard h01 h23 (by decide) (by decide)
  have h5_mem : (5 : Fin 8) ∈ S₁ := mem_of_union_eq_eight hSU021 (by decide)
  have h7_mem : (7 : Fin 8) ∈ S₁ := mem_of_union_eq_eight hSU031 (by decide)
  have hSU231 : ((T 2 ∪ T 3) ∪ S₁).card = 8 := card_union_eq_eight_of_card (by decide)
  have hSU0231 : (T 0 ∪ T 2 ∪ T 3 ∪ S₁).card = 8 := card_union_eq_eight_of_card (by decide)
  have hTc : (T 0).card = 5 ∧ (T 2).card = 5 ∧ (T 3).card = 5 ∧ (T 0 ∩ T 2).card = 3 ∧
      (T 0 ∩ T 3).card = 3 ∧ (T 2 ∩ T 3).card = 2 ∧ (T 0 ∩ T 2 ∩ T 3).card = 1 := by decide
  have hT021 : (T 0 ∩ T 2 ∩ S₁).card = 1 := by have := card_union_three (T 0) (T 2) S₁; omega
  have hT031 : (T 0 ∩ T 3 ∩ S₁).card = 1 := by have := card_union_three (T 0) (T 3) S₁; omega
  have hT231 : (T 2 ∩ T 3 ∩ S₁).card = 1 := by have := card_union_three (T 2) (T 3) S₁; omega
  have hT0231 : (T 0 ∩ T 2 ∩ T 3 ∩ S₁).card = 0 := by
    have := card_union_four (T 0) (T 2) (T 3) S₁; omega
  have h2_not_mem : (2 : Fin 8) ∉ S₁ := fun h2 ↦ by
    rw [(by decide : T 0 ∩ T 2 ∩ T 3 = {2}), (by simp [h2] : ({2} : Finset (Fin 8)) ∩ S₁ = {2})]
      at hT0231; exact absurd hT0231 (by decide)
  have h6_mem : (6 : Fin 8) ∈ S₁ := by
    rw [(by decide : T 2 ∩ T 3 = {2, 6})] at hT231; by_contra h6
    exact h2_not_mem (((card_inter_pair_eq_one_iff (by decide) S₁).mp hT231).mpr h6)
  have hp (u v : Fin 8) (huv : u ≠ v)
      (hc : (({u, v, 2} : Finset (Fin 8)) ∩ S₁).card = 1) : u ∈ S₁ ↔ v ∉ S₁ := by
    have hs : ({u, v, 2} : Finset (Fin 8)) ∩ S₁ = {u, v} ∩ S₁ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hm⟩ ↦
        ⟨hx.elim .inl fun h ↦ h.elim .inr fun r ↦ absurd (r ▸ hm) h2_not_mem, hm⟩,
        fun ⟨hx, hm⟩ ↦ ⟨hx.elim .inl (.inr ∘ .inl), hm⟩⟩
    exact (card_inter_pair_eq_one_iff huv S₁).mp (hs ▸ hc)
  have h01 := hp 0 1 (by decide) ((by decide : T 0 ∩ T 2 = {0, 1, 2}) ▸ hT021)
  have h34 := hp 3 4 (by decide) ((by decide : T 0 ∩ T 3 = {3, 4, 2}) ▸ hT031)
  let b₀ := decide ((1 : Fin 8) ∈ S₁); let b₃ := decide ((3 : Fin 8) ∈ S₁)
  let π := swapPerm8 b₀ b₃ true
  have hS1_eq : S₁ = (T 1).map π.toEmbedding :=
    eq_map_swapPerm8_iff π (symm_swapPerm8 b₀ b₃ true) fun x ↦ by
      rw [mem_template12_233332_one_swapPerm8]
      fin_cases x <;> simp [b₀, b₃, h01, h2_not_mem, h34, h5_mem, h6_mem, h7_mem]
  refine ⟨π.trans a₀, fun j ↦ ?_⟩; rw [map_trans_equivSubtype]; fin_cases j
  · exact hF0.trans (congr_arg (Finset.map emb₀) (map_swapPerm8_template11_332 b₀ b₃ 0).symm)
  · exact hF1.trans (congr_arg (Finset.map emb₀) hS1_eq)
  · exact hF2.trans (congr_arg (Finset.map emb₀) (map_swapPerm8_template11_332 b₀ b₃ 2).symm)
  · exact hF3.trans (congr_arg (Finset.map emb₀) (map_swapPerm8_template11_332 b₀ b₃ 1).symm)

/-- Permutation-augmented form of `match_template12_233332` for two disjoint pairs `{i₀, j₀}` and
`{k₀, ℓ₀}` in `Fin 4` with intersection size `2` and remaining pairwise intersections `3`. -/
theorem match_template12_233332_perm {B : Finset α} {F : Fin 4 → Finset α}
    (hFB : ∀ j, F j ⊆ B) (hB : B.card = 8) (hcard : ∀ j, (F j).card = 5)
    {i₀ j₀ k₀ ℓ₀ : Fin 4} (hne₁ : i₀ ≠ j₀) (hne₂ : k₀ ≠ ℓ₀)
    (hdisj : Disjoint ({i₀, j₀} : Finset (Fin 4)) {k₀, ℓ₀})
    (hpair2₁ : (F i₀ ∩ F j₀).card = 2) (hpair2₂ : (F k₀ ∩ F ℓ₀).card = 2)
    (hpair3 : ∀ i j, i ≠ j → ({i, j} : Finset (Fin 4)) ≠ {i₀, j₀} →
      ({i, j} : Finset (Fin 4)) ≠ {k₀, ℓ₀} → (F i ∩ F j).card = 3) :
    ∃ (a : Fin 8 ≃ ↑B) (σ : Equiv.Perm (Fin 4)),
      σ 0 = i₀ ∧ σ 1 = j₀ ∧ σ 2 = k₀ ∧ σ 3 = ℓ₀ ∧
      ∀ j : Fin 4, F (σ j) = (template12_233332 j).map
        ⟨fun i ↦ (a i : α), fun _ _ h ↦ a.injective (Subtype.ext h)⟩ := by
  have hinj : Function.Injective ![i₀, j₀, k₀, ℓ₀] := by
    have hd := hdisj
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    intro p q hpq; fin_cases p <;> fin_cases q <;> simp_all [Ne.symm]
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![i₀, j₀, k₀, ℓ₀]
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  have hc {u v : Fin 4} (hu : u = i₀ ∨ u = j₀) (hv : v = k₀ ∨ v = ℓ₀) : (F u ∩ F v).card = 3 := by
    have hu' : u ∈ ({i₀, j₀} : Finset (Fin 4)) := by simp [hu]
    have hv' : v ∈ ({k₀, ℓ₀} : Finset (Fin 4)) := by simp [hv]
    exact hpair3 u v (fun h ↦ Finset.disjoint_left.mp hdisj hu' (h ▸ hv'))
      (fun h ↦ Finset.disjoint_right.mp hdisj hv' (h ▸ by simp))
      (fun h ↦ Finset.disjoint_left.mp hdisj hu' (h ▸ by simp))
  obtain ⟨a, ha⟩ := match_template12_233332 (F := F ∘ σ) (fun j ↦ hFB (σ j)) hB
    (fun j ↦ hcard (σ j)) hpair2₁ (hc (.inl rfl) (.inl rfl)) (hc (.inl rfl) (.inr rfl))
    (hc (.inr rfl) (.inl rfl)) (hc (.inr rfl) (.inr rfl)) hpair2₂
  exact ⟨a, σ, rfl, rfl, rfl, rfl, ha⟩

/-- Inclusion-exclusion impossibility for five `5`-element subsets of an `8`-element set `B` with
intersections `2` on `(0, 1)` and `(2, 3)`, `3` elsewhere, and all triple unions of size `8`. -/
theorem not_exists_five_sets_55555_two_disjoint_pairs {B : Finset α} {F : Fin 5 → Finset α}
    (hFB : ∀ j, F j ⊆ B) (hB : B.card = 8) (hcard : ∀ j, (F j).card = 5)
    (h01 : (F 0 ∩ F 1).card = 2) (h23 : (F 2 ∩ F 3).card = 2)
    (hpair3 : ∀ i j, i < j → (i, j) ≠ (0, 1) → (i, j) ≠ (2, 3) → (F i ∩ F j).card = 3)
    (htriple : ∀ i j k, i < j → j < k → (F i ∪ F j ∪ F k).card = 8) : False := by
  have hp (i j : Fin 5) (h₁ : i < j := by decide) (h₂ : (i, j) ≠ (0, 1) := by decide)
      (h₃ : (i, j) ≠ (2, 3) := by decide) := hpair3 i j h₁ h₂ h₃
  have ht (i j k : Fin 5) (h₁ : i < j := by decide) (h₂ : j < k := by decide) :=
    card_inter_three_add_seven_of_card_five (htriple i j k h₁ h₂) (hcard i) (hcard j) (hcard k)
  have hu4 (i j k ℓ : Fin 5) (h₁ : i < j := by decide) (h₂ : j < k := by decide) :
      (F i ∪ F j ∪ F k ∪ F ℓ).card = 8 :=
    le_antisymm (hB ▸ Finset.card_le_card (Finset.union_subset
        (Finset.union_subset (Finset.union_subset (hFB i) (hFB j)) (hFB k)) (hFB ℓ)))
      (htriple i j k h₁ h₂ ▸ Finset.card_le_card Finset.subset_union_left)
  have huF4 : (F 0 ∩ F 4) ∪ (F 1 ∩ F 4) ∪ (F 2 ∩ F 4) ∪ (F 3 ∩ F 4) = F 4 := by
    have hB01 : F 0 ∪ F 1 = B := Finset.eq_of_subset_of_card_le
      (Finset.union_subset (hFB 0) (hFB 1))
      (by have := Finset.card_union_add_card_inter (F 0) (F 1); have := hcard 0; have := hcard 1
          omega)
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨by tauto, fun hx ↦ by have := Finset.mem_union.mp (hB01.symm ▸ hFB 4 hx); tauto⟩
  have c5 := card_union_four (F 0 ∩ F 4) (F 1 ∩ F 4) (F 2 ∩ F 4) (F 3 ∩ F 4)
  have hi (X Y : Finset α) : (X ∩ F 4) ∩ (Y ∩ F 4) = X ∩ Y ∩ F 4 := by
    ext x; simp [Finset.mem_inter]
  rw [huF4, hi (F 0) (F 1), hi (F 0) (F 2), hi (F 0) (F 3), hi (F 1) (F 2), hi (F 1) (F 3),
    hi (F 2) (F 3), hi (F 0 ∩ F 1) (F 2), hi (F 0 ∩ F 1) (F 3), hi (F 0 ∩ F 2) (F 3),
    hi (F 1 ∩ F 2) (F 3), hi (F 0 ∩ F 1 ∩ F 2) (F 3)] at c5
  have := hp 0 2; have := hp 0 3; have := hp 0 4; have := hp 1 2; have := hp 1 3
  have := hp 1 4; have := hp 2 4; have := hp 3 4; have := ht 0 1 2; have := ht 0 1 3
  have := ht 0 1 4; have := ht 0 2 3; have := ht 0 2 4; have := ht 0 3 4; have := ht 1 2 3
  have := ht 1 2 4; have := ht 1 3 4; have := ht 2 3 4; have := hu4 0 1 2 3; have := hu4 0 1 2 4
  have := hu4 0 1 3 4; have := hu4 0 2 3 4; have := hu4 1 2 3 4; let cf := card_union_four (α := α)
  have := cf (F 0) (F 1) (F 2) (F 3); have := cf (F 0) (F 1) (F 2) (F 4)
  have := cf (F 0) (F 1) (F 3) (F 4); have := cf (F 0) (F 2) (F 3) (F 4)
  have := cf (F 1) (F 2) (F 3) (F 4); have := hcard 0; have := hcard 1; have := hcard 2
  have := Finset.card_le_card (Finset.inter_subset_left (s₁ := F 0 ∩ F 1 ∩ F 2 ∩ F 3) (s₂ := F 4))
  have := hcard 3; have := hcard 4; omega

private lemma fin5_pair_ne {p q a b : Fin 5} (hpq : p < q) (hab : a < b) (hne : (p, q) ≠ (a, b)) :
    ({p, q} : Finset (Fin 5)) ≠ {a, b} := by revert p q a b hpq hab hne; decide

/-- Permutation-invariant form of `not_exists_five_sets_55555_two_disjoint_pairs` for any two
disjoint unordered pairs `{i₀, j₀}` and `{k₀, ℓ₀}` in `Fin 5`. -/
theorem not_exists_five_sets_55555_disjoint_pairs_perm {B : Finset α} {F : Fin 5 → Finset α}
    (hFB : ∀ j, F j ⊆ B) (hB : B.card = 8) (hcard : ∀ j, (F j).card = 5)
    {i₀ j₀ k₀ ℓ₀ : Fin 5} (hne₁ : i₀ ≠ j₀) (hne₂ : k₀ ≠ ℓ₀)
    (hdisj : Disjoint ({i₀, j₀} : Finset (Fin 5)) {k₀, ℓ₀})
    (hpair2₁ : (F i₀ ∩ F j₀).card = 2) (hpair2₂ : (F k₀ ∩ F ℓ₀).card = 2)
    (hpair3 : ∀ i j, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {i₀, j₀} →
      ({i, j} : Finset (Fin 5)) ≠ {k₀, ℓ₀} → (F i ∩ F j).card = 3)
    (htriple : ∀ i j k, i < j → j < k → (F i ∪ F j ∪ F k).card = 8) : False := by
  have hlt : (({i₀, j₀} ∪ {k₀, ℓ₀}) : Finset (Fin 5)).card <
      (Finset.univ : Finset (Fin 5)).card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne₁, Finset.card_pair hne₂]; decide
  obtain ⟨m₀, _, hm₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hinj : Function.Injective ![i₀, j₀, k₀, ℓ₀, m₀] := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hdisj hm₀
    intro p q hpq; fin_cases p <;> fin_cases q <;> simp_all [Ne.symm]
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![i₀, j₀, k₀, ℓ₀, m₀]
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  have hne_pair {p q a b : Fin 5} (hpq : p < q) (hne : (p, q) ≠ (a, b)) (hab : a < b) :
      ({σ p, σ q} : Finset (Fin 5)) ≠ {σ a, σ b} := fun h ↦
    fin5_pair_ne hpq hab hne (by ext t; simpa [σ.injective.eq_iff] using congr_arg (σ t ∈ ·) h)
  exact not_exists_five_sets_55555_two_disjoint_pairs (F := F ∘ σ)
    (fun j ↦ hFB (σ j)) hB (fun j ↦ hcard (σ j)) hpair2₁ hpair2₂
    (fun p q hpq h1 h2 ↦ hpair3 (σ p) (σ q) (σ.injective.ne hpq.ne)
      (hne_pair hpq h1 (by decide)) (hne_pair hpq h2 (by decide)))
    (fun p q r hpq hqr ↦ card_union_three_of_ne htriple
      (σ.injective.ne hpq.ne) (σ.injective.ne (hpq.trans hqr).ne) (σ.injective.ne hqr.ne))

end TemplateMatching

end Papers.arxiv_2501_11173
