module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Boris Khesin, Tanya Khovanova, "SET!
   From Groups to Games", arXiv:2507.11235 (v1), https://arxiv.org/abs/2507.11235v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11235.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classical SET, Product-to-Identity Games, ProSet, EvenQuads, and C53T

This module formalizes Sections 2 (`sec:SET`) and 3 (`sec:m2i`) of Khesin and Khovanova,
*SET! From Groups to Games* (`arXiv:2507.11235v1`), working under standard Lean axioms.

## Main results

- **Classical SET (`sec:SET`)**:
  - `Papers.arxiv_2507_11235.card_classicSetCard`: the classical SET deck has $81$ cards.
  - `Papers.arxiv_2507_11235.allSameOrAllDiff_zmod3_iff_add_eq_zero` and
    `Papers.arxiv_2507_11235.isClassicSet_iff_add_eq_zero`: three cards form a SET iff their
    attribute vectors sum to $0$ in $(\mathbb{Z}/3\mathbb{Z})^4$.
  - `Papers.arxiv_2507_11235.existsUnique_classicSet_completion`: any two cards uniquely
    determine a third card completing them to a SET.
  - `Papers.arxiv_2507_11235.classicSet_torsor_invariance`: SETs are invariant under
    independent permutations of the $3$ values in each of the $4$ attributes.
  - `Papers.arxiv_2507_11235.classicSet_figure_example`: verification of the Figure 1 worked
    classical SET example.
- **Product-to-identity group games (`sec:m2i`)**:
  - `Papers.arxiv_2507_11235.existsUnique_prodIdentity_completion`: in any group $G$, any
    ordered pair $(a, b)$ uniquely determines $c = (ab)^{-1}$ with $abc = 1$.
  - `Papers.arxiv_2507_11235.prodIdentity_completion_eq_first_iff` and
    `Papers.arxiv_2507_11235.prodIdentity_completion_eq_second_iff`: exact conditions under
    which $(ab)^{-1}$ repeats $a$ or $b$.
  - `Papers.arxiv_2507_11235.card_puncturedDeck`: removing the identity leaves $|G| - 1$ cards.
  - `Papers.arxiv_2507_11235.perm_sign_prod_eq_one_even_odd`: any product-to-identity sequence
    in a symmetric group contains an even number of odd permutations.
- **ProSet / Socks and EvenQuads (`sec:m2i`)**:
  - `Papers.arxiv_2507_11235.card_proSetCard`, `Papers.arxiv_2507_11235.card_proSetDeck`, and
    `Papers.arxiv_2507_11235.card_evenQuadCard`: deck sizes $64$, $63$, and $64$.
  - `Papers.arxiv_2507_11235.exists_proSet_subset_sum_zero_of_seven` and
    `Papers.arxiv_2507_11235.exists_proSet_list_addIdentity_of_seven`: any $7$ distinct cards in
    ProSet contain a non-empty subset and non-empty distinct card list forming a generalized
    zero-sum set (`IsAddIdentityList`).
  - `Papers.arxiv_2507_11235.socks_figure_example`: verification of the Figure 3 worked ProSet
    (Socks) example.
  - `Papers.arxiv_2507_11235.isEvenQuadCoord_iff_add_eq_zero` and
    `Papers.arxiv_2507_11235.isEvenQuad_iff_add_eq_zero`: four cards form an EvenQuads quad iff
    they sum to $0$ in $((\mathbb{Z}/2\mathbb{Z})^2)^3$.
  - `Papers.arxiv_2507_11235.evenQuad_torsor_invariance`: EvenQuads is invariant under
    arbitrary attribute-wise permutations in $S_4^3$.
  - `Papers.arxiv_2507_11235.proSetAddEquivEvenQuad` and
    `Papers.arxiv_2507_11235.isEvenQuad_iff_proSet_add_eq_zero`: pairing the $6$ socks into $3$
    pairs identifies $4$-card ProSet sets with EvenQuads quads.
- **Cyclic-group $n$-card sets, pentagon symmetry, and C53T (`sec:m2i`)**:
  - `Papers.arxiv_2507_11235.sum_univ_zmod_eq_zero_iff_odd`: $\sum_{x \in \mathbb{Z}/n\mathbb{Z}}
    x = 0$ iff $n$ is odd.
  - `Papers.arxiv_2507_11235.zmod4_allDiff_sum_ne_zero` and
    `Papers.arxiv_2507_11235.zmod4_two_pairs_asymmetry`: obstructions to a $4$-card torsor game
    over $\mathbb{Z}/4\mathbb{Z}$.
  - `Papers.arxiv_2507_11235.card_c53tCard`: the C53T deck has $125$ cards.
  - `Papers.arxiv_2507_11235.hasReflectionSymm_zmod5_iff_vertex_axis` and
    `Papers.arxiv_2507_11235.zmod5_multiset_sum_eq_zero_iff_hasReflectionSymm`: five elements of
    $\mathbb{Z}/5\mathbb{Z}$ sum to $0$ iff they possess a dihedral axis of reflection symmetry.
  - `Papers.arxiv_2507_11235.zmod4_multiset_hasReflectionSymm_of_sum_eq_zero`,
    `Papers.arxiv_2507_11235.zmod4_symm_not_sum_zero`, and
    `Papers.arxiv_2507_11235.zmod7_sum_zero_not_symm`: reflection symmetry for zero-sum
    $4$-multisets in $\mathbb{Z}/4\mathbb{Z}$ and counterexamples for $n = 4$ and $n = 7$.
  - `Papers.arxiv_2507_11235.c53t_figure_example` and
    `Papers.arxiv_2507_11235.isC53TSet_iff_coord_reflectionSymm`: verification of the worked
    C53T example and coordinate-wise reflection symmetry characterization.
-/

namespace Papers.arxiv_2507_11235

public section

/-! ### Classical SET (`sec:SET`) -/

/-- The classical SET deck $(\mathbb{Z}/3\mathbb{Z})^4$ contains $81$ cards. -/
theorem card_classicSetCard : Fintype.card ClassicSetCard = 81 := by
  simp [Fintype.card_pi, ZMod.card]

/-- In $\mathbb{Z}/3\mathbb{Z}$, three values are all equal or all pairwise distinct iff they
sum to $0$. -/
theorem allSameOrAllDiff_zmod3_iff_add_eq_zero (a b c : ZMod 3) :
    AllSameOrAllDiff a b c ↔ a + b + c = 0 := by
  rw [allSameOrAllDiff_def]
  revert a b c
  decide

/-- Three classical SET cards form a set iff their attribute vectors sum to $0$ in
$(\mathbb{Z}/3\mathbb{Z})^4$. -/
theorem isClassicSet_iff_add_eq_zero (a b c : ClassicSetCard) :
    IsClassicSet a b c ↔ a + b + c = 0 := by
  simp only [isClassicSet_def, allSameOrAllDiff_zmod3_iff_add_eq_zero,
    funext_iff, Pi.add_apply, Pi.zero_apply]

/-- For any two classical SET cards, there exists a unique third card completing them to a
set. -/
theorem existsUnique_classicSet_completion (a b : ClassicSetCard) :
    ∃! c : ClassicSetCard, IsClassicSet a b c := by
  refine ⟨-(a + b), ?_, ?_⟩
  · exact (isClassicSet_iff_add_eq_zero a b (-(a + b))).mpr (add_neg_cancel (a + b))
  · intro c hc
    rw [isClassicSet_iff_add_eq_zero] at hc
    exact eq_neg_of_add_eq_zero_right hc

/-- Classical SET is invariant under independent relabelings (permutations) of the three
values in each of the four attributes, witnessing its $(\mathbb{Z}/3\mathbb{Z})^4$-torsor
structure. -/
theorem classicSet_torsor_invariance (π : Fin 4 → Equiv.Perm (ZMod 3))
    {a b c : ClassicSetCard} (h : IsClassicSet a b c) :
    IsClassicSet (fun i ↦ π i (a i)) (fun i ↦ π i (b i)) (fun i ↦ π i (c i)) := by
  rw [isClassicSet_def] at h ⊢
  intro i
  specialize h i
  rw [allSameOrAllDiff_def] at h ⊢
  simpa [(π i).injective.eq_iff] using h

/-- Verification of the worked three-card classical SET example from Figure 1 of the paper:
1 empty green diamond `![0, 0, 0, 0]`, 2 striped purple squiggles `![1, 1, 1, 1]`, and 3 solid
red ovals `![2, 2, 2, 2]`. -/
theorem classicSet_figure_example :
    IsClassicSet (![0, 0, 0, 0] : ClassicSetCard) ![1, 1, 1, 1] ![2, 2, 2, 2] := by
  rw [isClassicSet_iff_add_eq_zero]
  ext i
  fin_cases i <;> decide

/-! ### General Group Product-to-Identity Games (`sec:m2i`) -/

/-- In any group $G$, an ordered pair of elements $(a, b)$ uniquely determines $c = (ab)^{-1}$
such that $abc = 1$. -/
theorem existsUnique_prodIdentity_completion {G : Type*} [Group G] (a b : G) :
    ∃! c : G, IsProdIdentityTriple a b c := by
  refine ⟨(a * b)⁻¹, ?_, ?_⟩
  · simp [mul_inv_cancel]
  · intro c hc
    rw [isProdIdentityTriple_iff] at hc
    exact eq_inv_of_mul_eq_one_right hc

/-- The unique right completion $(ab)^{-1}$ of $(a, b)$ coincides with the first element $a$
iff $aba = 1$. -/
theorem prodIdentity_completion_eq_first_iff {G : Type*} [Group G] (a b : G) :
    (a * b)⁻¹ = a ↔ a * b * a = 1 := by
  constructor
  · intro h
    exact (congrArg (fun x ↦ (a * b) * x) h.symm).trans (mul_inv_cancel (a * b))
  · intro h
    exact (eq_inv_of_mul_eq_one_right h).symm

/-- The unique right completion $(ab)^{-1}$ of $(a, b)$ coincides with the second element $b$
iff $ab^2 = 1$. -/
theorem prodIdentity_completion_eq_second_iff {G : Type*} [Group G] (a b : G) :
    (a * b)⁻¹ = b ↔ a * b ^ 2 = 1 := by
  rw [sq, ← mul_assoc]
  constructor
  · intro h
    exact (congrArg (fun x ↦ (a * b) * x) h.symm).trans (mul_inv_cancel (a * b))
  · intro h
    exact (eq_inv_of_mul_eq_one_right h).symm

/-- Removing the identity element from a finite group $G$ yields a deck of $|G| - 1$ cards. -/
theorem card_puncturedDeck (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Fintype.card (PuncturedDeck G) = Fintype.card G - 1 := by
  change Fintype.card {x : G // x ≠ 1} = Fintype.card G - 1
  have h1 := Fintype.card_subtype_compl (fun x : G ↦ x ≠ 1)
  have h2 : Fintype.card {x : G // ¬ x ≠ 1} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨1, not_not.mpr rfl⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (not_not.mp hx)⟩
  omega

private theorem perm_sign_prod_parity {α : Type*} [Fintype α] [DecidableEq α]
    (L : List (Equiv.Perm α)) :
    ((L.map Equiv.Perm.sign).prod = 1 →
      Even (L.countP (fun σ ↦ Equiv.Perm.sign σ = -1))) ∧
    ((L.map Equiv.Perm.sign).prod = -1 →
      Odd (L.countP (fun σ ↦ Equiv.Perm.sign σ = -1))) := by
  induction L with
  | nil =>
    simp
  | cons σ L ih =>
    rcases ih with ⟨ih1, ih2⟩
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
    · have hne : (1 : ℤˣ) ≠ -1 := by decide
      simp only [List.map_cons, List.prod_cons, List.countP_cons, hσ, one_mul, hne,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ih1, ih2⟩
    · simp only [List.map_cons, List.prod_cons, List.countP_cons, hσ, decide_true, ↓reduceIte,
        neg_one_mul]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hL : (L.map Equiv.Perm.sign).prod = -1 := by
          calc
            (L.map Equiv.Perm.sign).prod = -(-(L.map Equiv.Perm.sign).prod) := (neg_neg _).symm
            _ = -(1 : ℤˣ) := by rw [h]
            _ = -1 := rfl
        exact (ih2 hL).add_one
      · have hL : (L.map Equiv.Perm.sign).prod = 1 := by
          calc
            (L.map Equiv.Perm.sign).prod = -(-(L.map Equiv.Perm.sign).prod) := (neg_neg _).symm
            _ = -(-1 : ℤˣ) := by rw [h]
            _ = 1 := neg_neg 1
        exact (ih1 hL).add_one

/-- Any sequence of permutations whose product is the identity contains an even number of
odd permutations (the red-dot parity rule in symmetric-group SET). -/
theorem perm_sign_prod_eq_one_even_odd {α : Type*} [Fintype α] [DecidableEq α]
    (L : List (Equiv.Perm α)) (hL : IsProdIdentityList L) :
    Even (L.countP (fun σ ↦ Equiv.Perm.sign σ = -1)) := by
  rw [isProdIdentityList_iff] at hL
  have hprod : (L.map Equiv.Perm.sign).prod = 1 := by
    rw [← map_list_prod, hL, map_one]
  exact (perm_sign_prod_parity L).1 hprod

/-! ### ProSet / Socks and EvenQuads (`sec:m2i`) -/

/-- The unpunctured ProSet space $(\mathbb{Z}/2\mathbb{Z})^6$ has $64$ elements. -/
theorem card_proSetCard : Fintype.card ProSetCard = 64 := by
  simp [Fintype.card_pi, ZMod.card]

/-- The playable ProSet (Socks) deck $(\mathbb{Z}/2\mathbb{Z})^6 \setminus \{0\}$ has $63$
cards. -/
theorem card_proSetDeck : Fintype.card ProSetDeck = 63 := by
  change Fintype.card {x : ProSetCard // x ≠ 0} = 63
  have h1 := Fintype.card_subtype_compl (fun x : ProSetCard ↦ x ≠ 0)
  have h2 : Fintype.card {x : ProSetCard // ¬ x ≠ 0} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨0, not_not.mpr rfl⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (not_not.mp hx)⟩
  have h3 := card_proSetCard
  omega

/-- Any $7$ distinct cards in the ProSet (Socks) deck $(\mathbb{Z}/2\mathbb{Z})^6 \setminus \{0\}$
contain a non-empty subset whose elements sum to $0$ (Section 5, `sec:good`). -/
theorem exists_proSet_subset_sum_zero_of_seven (S : Finset ProSetDeck) (hS : 7 ≤ S.card) :
    ∃ T ⊆ S, T.Nonempty ∧ ∑ x ∈ T, x.1 = 0 := by
  classical
  have hlt : (Finset.univ : Finset ProSetCard).card < S.powerset.card := by
    rw [Finset.card_univ, card_proSetCard, Finset.card_powerset]
    have hpow : 2 ^ 7 ≤ 2 ^ S.card := Nat.pow_le_pow_right (by decide) hS
    omega
  obtain ⟨T₁, hT₁, T₂, hT₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (f := fun T : Finset ProSetDeck ↦ ∑ x ∈ T, x.1) (fun _ _ ↦ Finset.mem_univ _)
  refine ⟨symmDiff T₁ T₂, ?_, Finset.symmDiff_nonempty.mpr hne, ?_⟩
  · intro x hx
    rcases Finset.mem_symmDiff.mp hx with ⟨hx1, _⟩ | ⟨hx2, _⟩
    · exact Finset.mem_powerset.mp hT₁ hx1
    · exact Finset.mem_powerset.mp hT₂ hx2
  · have hsum1 : ∑ x ∈ T₁, x.1 = (∑ x ∈ T₁ \ T₂, x.1) + ∑ x ∈ T₁ ∩ T₂, x.1 := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T₁ T₂), Finset.sdiff_union_inter]
    have hsum2 : ∑ x ∈ T₂, x.1 = (∑ x ∈ T₂ \ T₁, x.1) + ∑ x ∈ T₂ ∩ T₁, x.1 := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T₂ T₁), Finset.sdiff_union_inter]
    have hdiff_eq : ∑ x ∈ T₁ \ T₂, x.1 = ∑ x ∈ T₂ \ T₁, x.1 := by
      have hcomm : ∑ x ∈ T₁ ∩ T₂, x.1 = ∑ x ∈ T₂ ∩ T₁, x.1 := by
        rw [Finset.inter_comm]
      rw [hsum1, hsum2, hcomm] at heq
      exact add_right_cancel heq
    rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff, ← hdiff_eq]
    ext i
    simp only [Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _

/-- Verification of the worked three-card ProSet (Socks) example from Figure 3 of the paper:
encoding the six sock slots in $(\mathbb{Z}/2\mathbb{Z})^6$ (top-left red, top-right blue,
middle-left green-striped, middle-right absent, bottom-left purple, bottom-right yellow), the
three cards `{blue, purple, yellow}`, `{red, green-striped, yellow}`, and
`{red, blue, green-striped, purple}` belong to `ProSetDeck`, are pairwise distinct, and form
a generalized zero-sum set (`IsAddIdentityList`). -/
theorem socks_figure_example :
    ∃ c₁ c₂ c₃ : ProSetDeck,
      c₁.1 = ![0, 1, 0, 0, 1, 1] ∧
      c₂.1 = ![1, 0, 1, 0, 0, 1] ∧
      c₃.1 = ![1, 1, 1, 0, 1, 0] ∧
      c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
      IsAddIdentityList ([c₁, c₂, c₃].map Subtype.val) := by
  refine ⟨⟨![0, 1, 0, 0, 1, 1], by decide⟩, ⟨![1, 0, 1, 0, 0, 1], by decide⟩,
    ⟨![1, 1, 1, 0, 1, 0], by decide⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro h
    exact absurd (congrArg (fun x ↦ x.1 0) h) (by decide)
  · intro h
    exact absurd (congrArg (fun x ↦ x.1 0) h) (by decide)
  · intro h
    exact absurd (congrArg (fun x ↦ x.1 1) h) (by decide)
  · rw [isAddIdentityList_iff]
    ext i
    fin_cases i <;> decide

/-- Any $7$ distinct cards in the ProSet (Socks) deck contain a non-empty list of distinct cards
forming a generalized zero-sum set (`IsAddIdentityList`). -/
theorem exists_proSet_list_addIdentity_of_seven (S : Finset ProSetDeck) (hS : 7 ≤ S.card) :
    ∃ L : List ProSetDeck, L ≠ [] ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ S) ∧
      IsAddIdentityList (L.map Subtype.val) := by
  obtain ⟨T, hTS, hTne, hTsum⟩ := exists_proSet_subset_sum_zero_of_seven S hS
  refine ⟨T.toList, ?_, T.nodup_toList, fun x hx ↦ hTS (Finset.mem_toList.mp hx), ?_⟩
  · intro hnil
    obtain ⟨x, hx⟩ := hTne
    have hmem : x ∈ T.toList := Finset.mem_toList.mpr hx
    rw [hnil] at hmem
    exact List.not_mem_nil hmem
  · have hmap : ((T.toList.map Subtype.val : List ProSetCard) : Multiset ProSetCard) =
        T.1.map Subtype.val := by
      rw [← Multiset.map_coe, Finset.coe_toList]
    rw [isAddIdentityList_iff, ← Multiset.sum_coe, hmap, ← Finset.sum_eq_multiset_sum]
    exact hTsum

/-- The EvenQuads deck $((\mathbb{Z}/2\mathbb{Z})^2)^3$ has $64$ cards. -/
theorem card_evenQuadCard : Fintype.card EvenQuadCard = 64 := by
  simp [Fintype.card_pi, ZMod.card]

private theorem fin2_zmod2_add_self (x : Fin 2 → ZMod 2) : x + x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (x i)

private theorem fin2_zmod2_add_eq_zero_iff (x y : Fin 2 → ZMod 2) : x + y = 0 ↔ x = y := by
  simp only [funext_iff, Pi.add_apply, Pi.zero_apply, CharTwo.add_eq_zero]

private theorem sum_univ_fin2_zmod2 :
    (∑ x : Fin 2 → ZMod 2, x) = 0 := by
  ext i
  fin_cases i <;> decide

private theorem sum_four_distinct_fin2_zmod2 {a b c d : Fin 2 → ZMod 2}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    a + b + c + d = 0 := by
  let S : Finset (Fin 2 → ZMod 2) := {a, b, c, d}
  have hS_card : S.card = 4 := by
    simp [S, hab, hac, had, hbc, hbd, hcd]
  have hS_univ : S = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hS_card]
    simp [Fintype.card_pi, ZMod.card]
  have hsum : S.sum id = a + b + c + d := by
    simp [S, hab, hac, had, hbc, hbd, hcd, add_assoc]
  rw [← hsum, hS_univ]
  exact sum_univ_fin2_zmod2

/-- Four values in $(\mathbb{Z}/2\mathbb{Z})^2$ satisfy the EvenQuads coordinate rule iff
their sum is $0$. -/
theorem isEvenQuadCoord_iff_add_eq_zero (a b c d : Fin 2 → ZMod 2) :
    IsEvenQuadCoord a b c d ↔ a + b + c + d = 0 := by
  rw [isEvenQuadCoord_def]
  constructor
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨hab, hac, had, hbc, hbd, hcd⟩ |
      (⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩))
    · calc
        a + a + a + a = (a + a) + (a + a) := by abel
        _ = 0 := by simp [fin2_zmod2_add_self]
    · exact sum_four_distinct_fin2_zmod2 hab hac had hbc hbd hcd
    · calc
        a + a + c + c = (a + a) + (c + c) := by abel
        _ = 0 := by simp [fin2_zmod2_add_self]
    · calc
        a + b + a + b = (a + a) + (b + b) := by abel
        _ = 0 := by simp [fin2_zmod2_add_self]
    · calc
        a + b + b + a = (a + a) + (b + b) := by abel
        _ = 0 := by simp [fin2_zmod2_add_self]
  · intro hsum
    by_cases hab : a = b
    · subst hab
      have hcd : c = d := by
        rw [fin2_zmod2_add_self, zero_add] at hsum
        exact (fin2_zmod2_add_eq_zero_iff c d).mp hsum
      subst hcd
      by_cases hac : a = c
      · exact Or.inl ⟨rfl, hac, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hac⟩))
    · by_cases hac : a = c
      · subst hac
        have hbd : b = d := by
          have h0 : (a + a) + (b + d) = 0 := by
            calc
              (a + a) + (b + d) = a + b + a + d := by abel
              _ = 0 := hsum
          rw [fin2_zmod2_add_self, zero_add] at h0
          exact (fin2_zmod2_add_eq_zero_iff b d).mp h0
        subst hbd
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hab⟩)))
      · by_cases had : a = d
        · subst had
          have hbc : b = c := by
            have h0 : (a + a) + (b + c) = 0 := by
              calc
                (a + a) + (b + c) = a + b + c + a := by abel
                _ = 0 := hsum
            rw [fin2_zmod2_add_self, zero_add] at h0
            exact (fin2_zmod2_add_eq_zero_iff b c).mp h0
          subst hbc
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hab⟩)))
        · by_cases hbc : b = c
          · subst hbc
            have h0 : a + d = 0 := by
              calc
                a + d = a + (b + b) + d := by rw [fin2_zmod2_add_self, add_zero]
                _ = a + b + b + d := by abel
                _ = 0 := hsum
            exact False.elim (had ((fin2_zmod2_add_eq_zero_iff a d).mp h0))
          · by_cases hbd : b = d
            · subst hbd
              have h0 : a + c = 0 := by
                calc
                  a + c = a + c + (b + b) := by rw [fin2_zmod2_add_self, add_zero]
                  _ = a + b + c + b := by abel
                  _ = 0 := hsum
              exact False.elim (hac ((fin2_zmod2_add_eq_zero_iff a c).mp h0))
            · by_cases hcd : c = d
              · subst hcd
                have h0 : a + b = 0 := by
                  calc
                    a + b = a + b + (c + c) := by rw [fin2_zmod2_add_self, add_zero]
                    _ = a + b + c + c := by abel
                    _ = 0 := hsum
                exact False.elim (hab ((fin2_zmod2_add_eq_zero_iff a b).mp h0))
              · exact Or.inr (Or.inl ⟨hab, hac, had, hbc, hbd, hcd⟩)

/-- Four EvenQuads cards form a quad iff their attribute vectors sum to $0$ in
$((\mathbb{Z}/2\mathbb{Z})^2)^3$. -/
theorem isEvenQuad_iff_add_eq_zero (a b c d : EvenQuadCard) :
    IsEvenQuad a b c d ↔ a + b + c + d = 0 := by
  simp only [isEvenQuad_def, isEvenQuadCoord_iff_add_eq_zero,
    funext_iff, Pi.add_apply, Pi.zero_apply]

/-- EvenQuads is invariant under independent relabelings (permutations) of the four values in
each of the three attributes. -/
theorem evenQuad_torsor_invariance (π : Fin 3 → Equiv.Perm (Fin 2 → ZMod 2))
    {a b c d : EvenQuadCard} (h : IsEvenQuad a b c d) :
    IsEvenQuad (fun i ↦ π i (a i)) (fun i ↦ π i (b i))
      (fun i ↦ π i (c i)) (fun i ↦ π i (d i)) := by
  rw [isEvenQuad_def] at h ⊢
  intro i
  specialize h i
  rw [isEvenQuadCoord_def] at h ⊢
  simpa [(π i).injective.eq_iff] using h

/-- Additive group isomorphism between ProSet cards $(\mathbb{Z}/2\mathbb{Z})^6$ and
EvenQuads cards $((\mathbb{Z}/2\mathbb{Z})^2)^3$ obtained by pairing coordinates
$(0, 1)$, $(2, 3)$, and $(4, 5)$. -/
@[expose] def proSetAddEquivEvenQuad : ProSetCard ≃+ EvenQuadCard where
  toFun v i j := v ⟨2 * i.1 + j.1, by omega⟩
  invFun w k := w ⟨k.1 / 2, by omega⟩ ⟨k.1 % 2, by omega⟩
  left_inv v := by
    ext k
    have hk : (⟨2 * (k.1 / 2) + k.1 % 2, by omega⟩ : Fin 6) = k :=
      Fin.ext (Nat.div_add_mod k.1 2)
    exact congrArg v hk
  right_inv w := by
    ext i j
    refine congrArg₂ w ?_ ?_
    · ext
      dsimp
      omega
    · ext
      dsimp
      omega
  map_add' _ _ := rfl

@[simp]
theorem proSetAddEquivEvenQuad_apply (v : ProSetCard) (i : Fin 3) (j : Fin 2) :
    proSetAddEquivEvenQuad v i j = v ⟨2 * i.1 + j.1, by omega⟩ :=
  rfl

@[simp]
theorem proSetAddEquivEvenQuad_symm_apply (w : EvenQuadCard) (k : Fin 6) :
    proSetAddEquivEvenQuad.symm w k = w ⟨k.1 / 2, by omega⟩ ⟨k.1 % 2, by omega⟩ :=
  rfl

/-- Four ProSet cards map to an EvenQuads quad under `proSetAddEquivEvenQuad` iff they sum to
$0$ in $(\mathbb{Z}/2\mathbb{Z})^6$. -/
theorem isEvenQuad_iff_proSet_add_eq_zero (a b c d : ProSetCard) :
    IsEvenQuad (proSetAddEquivEvenQuad a) (proSetAddEquivEvenQuad b)
      (proSetAddEquivEvenQuad c) (proSetAddEquivEvenQuad d) ↔
      a + b + c + d = 0 := by
  rw [isEvenQuad_iff_add_eq_zero, ← map_add, ← map_add, ← map_add, AddEquiv.map_eq_zero_iff]

/-! ### Cyclic-Group $n$-Card Sets, Pentagon Symmetry, and C53T (`sec:m2i`) -/

/-- The sum of all elements in $\mathbb{Z}/n\mathbb{Z}$ is $0$ iff $n$ is odd. -/
theorem sum_univ_zmod_eq_zero_iff_odd {n : ℕ} [NeZero n] :
    (∑ x : ZMod n, x) = 0 ↔ Odd n := by
  have hsum : (∑ x : ZMod n, x) = ((n * (n - 1) / 2 : ℕ) : ZMod n) := by
    rw [← Finset.sum_range_id, Nat.cast_sum]
    refine Finset.sum_bij (fun (x : ZMod n) _ ↦ ZMod.val x) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_range.mpr (ZMod.val_lt x)
    · intro x _ y _ hxy
      exact ZMod.val_injective n hxy
    · intro i hi
      exact ⟨(i : ZMod n), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩
    · intro x _
      exact (ZMod.natCast_zmod_val x).symm
  rw [hsum, ZMod.natCast_eq_zero_iff]
  have hpos : 0 < n := NeZero.pos n
  have htwo : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact dvd_mul_of_dvd_left ⟨k, by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
  constructor
  · rintro ⟨k, hk⟩
    have hmul : n * (n - 1) = n * (2 * k) := by
      calc
        n * (n - 1) = 2 * (n * (n - 1) / 2) := (Nat.mul_div_cancel' htwo).symm
        _ = 2 * (n * k) := by rw [hk]
        _ = n * (2 * k) := by ring
    have hsub : n - 1 = 2 * k := Nat.eq_of_mul_eq_mul_left hpos hmul
    exact ⟨k, by omega⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have h1 : 2 * k + 1 - 1 = 2 * k := by omega
    rw [h1]
    have h2 : (2 * k + 1) * (2 * k) = ((2 * k + 1) * k) * 2 := by ring
    rw [h2, Nat.mul_div_cancel _ (by decide)]

/-- In $\mathbb{Z}/4\mathbb{Z}$, the four distinct elements $0, 1, 2, 3$ do not sum to $0$. -/
theorem zmod4_allDiff_sum_ne_zero :
    (0 : ZMod 4) + 1 + 2 + 3 ≠ 0 := by
  decide

/-- In $\mathbb{Z}/4\mathbb{Z}$, two pairs of identical values can either sum to $0$ (e.g.,
$1 + 1 + 3 + 3 \equiv 0$) or fail to sum to $0$ (e.g., $1 + 1 + 2 + 2 \equiv 2$). -/
theorem zmod4_two_pairs_asymmetry :
    ((1 : ZMod 4) + 1 + 3 + 3 = 0) ∧ ((1 : ZMod 4) + 1 + 2 + 2 ≠ 0) := by
  decide

/-- The C53T deck $(\mathbb{Z}/5\mathbb{Z})^3$ contains $125$ cards. -/
theorem card_c53tCard : Fintype.card C53TCard = 125 := by
  simp [Fintype.card_pi, ZMod.card]

/-- Because $2$ is invertible in $\mathbb{Z}/5\mathbb{Z}$ ($2 \cdot 3 = 1$), reflection across
an arbitrary axis $x \mapsto k - x$ is equivalent to reflection across a pentagon vertex
axis $x \mapsto 2c - x$. -/
theorem hasReflectionSymm_zmod5_iff_vertex_axis (M : Multiset (ZMod 5)) :
    HasReflectionSymm M ↔ ∃ c : ZMod 5, M.map (fun x ↦ 2 * c - x) = M := by
  rw [hasReflectionSymm_def]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨3 * k, ?_⟩
    have h23 : (2 : ZMod 5) * (3 * k) = k := by
      calc
        (2 : ZMod 5) * (3 * k) = (5 : ZMod 5) * k + k := by ring
        _ = k := by rw [show (5 : ZMod 5) = 0 from rfl]; ring
    simpa [h23] using hk
  · rintro ⟨c, hc⟩
    exact ⟨2 * c, hc⟩

private theorem multiset_map_sub_sum_add (M : Multiset (ZMod 5)) (k : ZMod 5) :
    (M.map (fun x ↦ k - x)).sum + M.sum = M.card • k := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, succ_nsmul]
    calc
      (k - a + (M.map (fun x ↦ k - x)).sum) + (a + M.sum)
          = ((M.map (fun x ↦ k - x)).sum + M.sum) + k := by abel
      _ = M.card • k + k := by rw [ih]

private theorem zmod5_three_two_one_symm (a b c : ZMod 5) :
    HasReflectionSymm (a ::ₘ a ::ₘ b ::ₘ c ::ₘ (-2 * a - b - c) ::ₘ 0) := by
  rw [hasReflectionSymm_def]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem zmod5_univ_symm :
    HasReflectionSymm (Finset.univ.val : Multiset (ZMod 5)) := by
  rw [hasReflectionSymm_def]
  decide

private theorem multiset_exists_three_of_card_three {α : Type*} (M : Multiset α)
    (hcard : M.card = 3) : ∃ b c d : α, M = b ::ₘ c ::ₘ d ::ₘ 0 := by
  classical
  have h1 : 0 < M.card := by omega
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp h1
  rw [← Multiset.cons_erase hb] at hcard ⊢
  simp only [Multiset.card_cons] at hcard
  have h2 : 0 < (M.erase b).card := by omega
  obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp h2
  rw [← Multiset.cons_erase hc] at hcard ⊢
  simp only [Multiset.card_cons] at hcard
  have h3 : 0 < ((M.erase b).erase c).card := by omega
  obtain ⟨d, hd⟩ := Multiset.card_pos_iff_exists_mem.mp h3
  rw [← Multiset.cons_erase hd] at hcard ⊢
  simp only [Multiset.card_cons] at hcard
  have h0 : ((M.erase b).erase c).erase d = 0 := Multiset.card_eq_zero.mp (by omega)
  exact ⟨b, c, d, by rw [h0]⟩

/-- A $5$-element multiset in $\mathbb{Z}/5\mathbb{Z}$ sums to $0$ iff it admits a dihedral
axis of reflection symmetry on the regular pentagon. -/
theorem zmod5_multiset_sum_eq_zero_iff_hasReflectionSymm (M : Multiset (ZMod 5))
    (hcard : M.card = 5) :
    M.sum = 0 ↔ HasReflectionSymm M := by
  constructor
  · intro hsum
    by_cases hnd : M.Nodup
    · have huniv : M = (Finset.univ.val : Multiset (ZMod 5)) := by
        apply Multiset.eq_of_le_of_card_le
        · rw [Multiset.le_iff_count]
          intro x
          have h1 : M.count x ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd x
          have h2 : (Finset.univ.val : Multiset (ZMod 5)).count x = 1 := by simp
          omega
        · simp [hcard]
      rw [huniv]
      exact zmod5_univ_symm
    · rw [Multiset.nodup_iff_count_le_one] at hnd
      push Not at hnd
      obtain ⟨a, ha⟩ := hnd
      have ha1 : a ∈ M := Multiset.count_pos.mp (by omega)
      have ha2 : a ∈ M.erase a :=
        Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega)
      let M' := (M.erase a).erase a
      have hM : M = a ::ₘ a ::ₘ M' := by
        rw [← Multiset.cons_erase ha1, ← Multiset.cons_erase ha2]
      have hM'_card : M'.card = 3 := by
        have := congrArg Multiset.card hM
        simp only [Multiset.card_cons] at this
        omega
      obtain ⟨b, c, d, hM'⟩ := multiset_exists_three_of_card_three M' hM'_card
      rw [hM, hM'] at hsum ⊢
      simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hsum
      have hd : d = -2 * a - b - c := by
        calc
          d = (a + (a + (b + (c + d)))) - 2 * a - b - c := by ring
          _ = 0 - 2 * a - b - c := by rw [hsum]
          _ = -2 * a - b - c := by ring
      rw [hd]
      exact zmod5_three_two_one_symm a b c
  · intro hsymm
    rw [hasReflectionSymm_def] at hsymm
    obtain ⟨k, hk⟩ := hsymm
    have h1 := multiset_map_sub_sum_add M k
    rw [hk, hcard] at h1
    have h5 : (5 : ℕ) • k = 0 := by
      rw [nsmul_eq_mul, show ((5 : ℕ) : ZMod 5) = 0 from rfl, zero_mul]
    rw [h5] at h1
    calc
      M.sum = (5 : ZMod 5) * M.sum + M.sum := by
        rw [show (5 : ZMod 5) = 0 from rfl]
        ring
      _ = 3 * (M.sum + M.sum) := by ring
      _ = 3 * 0 := by rw [h1]
      _ = 0 := by ring

/-- Any $4$-element multiset in $\mathbb{Z}/4\mathbb{Z}$ whose elements sum to $0$ admits a
dihedral axis of reflection symmetry on the square. -/
theorem zmod4_multiset_hasReflectionSymm_of_sum_eq_zero (M : Multiset (ZMod 4))
    (hcard : M.card = 4) (hsum : M.sum = 0) :
    HasReflectionSymm M := by
  classical
  have hpos : 0 < M.card := by omega
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  rw [← Multiset.cons_erase ha] at hcard hsum ⊢
  simp only [Multiset.card_cons] at hcard
  obtain ⟨b, c, d, hM'⟩ := multiset_exists_three_of_card_three (M.erase a) (by omega)
  rw [hM'] at hsum ⊢
  simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hsum
  have hd : d = -a - b - c := by
    calc
      d = (a + (b + (c + d))) - a - b - c := by ring
      _ = 0 - a - b - c := by rw [hsum]
      _ = -a - b - c := by ring
  rw [hd, hasReflectionSymm_def]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- In $\mathbb{Z}/4\mathbb{Z}$, the multisets $\{0, 0, 3, 3\}$ and $\{0, 1, 2, 3\}$ both have
an axis of reflection symmetry yet fail to sum to $0$. -/
theorem zmod4_symm_not_sum_zero :
    (HasReflectionSymm ({0, 0, 3, 3} : Multiset (ZMod 4)) ∧
      ({0, 0, 3, 3} : Multiset (ZMod 4)).sum ≠ 0) ∧
    (HasReflectionSymm ({0, 1, 2, 3} : Multiset (ZMod 4)) ∧
      ({0, 1, 2, 3} : Multiset (ZMod 4)).sum ≠ 0) := by
  simp only [hasReflectionSymm_def]
  decide

/-- In $\mathbb{Z}/7\mathbb{Z}$, the $7$-element multiset $\{0, 0, 0, 0, 1, 2, 4\}$ sums to
$0$ yet admits no dihedral axis of reflection symmetry. -/
theorem zmod7_sum_zero_not_symm :
    ({0, 0, 0, 0, 1, 2, 4} : Multiset (ZMod 7)).card = 7 ∧
    ({0, 0, 0, 0, 1, 2, 4} : Multiset (ZMod 7)).sum = 0 ∧
    ¬ HasReflectionSymm ({0, 0, 0, 0, 1, 2, 4} : Multiset (ZMod 7)) := by
  simp only [hasReflectionSymm_def]
  decide

/-- Five C53T cards form a C53T set iff their projections onto each of the three pentagon
attributes have dihedral reflection symmetry. -/
theorem isC53TSet_iff_coord_reflectionSymm (M : Multiset C53TCard) (hcard : M.card = 5) :
    IsC53TSet M ↔ ∀ i : Fin 3, HasReflectionSymm (M.map (fun c ↦ c i)) := by
  rw [isC53TSet_def]
  simp only [hcard, true_and, funext_iff, Pi.zero_apply]
  refine forall_congr' fun i ↦ ?_
  have hsum_i : (M.map (fun c ↦ c i)).sum = M.sum i := by
    clear hcard
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ih => simp [ih]
  rw [← hsum_i, zmod5_multiset_sum_eq_zero_iff_hasReflectionSymm _ (by simp [hcard])]

/-- Verification of the worked five-card C53T set example from Figure 6 of the paper. -/
theorem c53t_figure_example :
    IsC53TSet {![0, 2, 0], ![1, 4, 2], ![0, 1, 3], ![0, 2, 1], ![4, 1, 4]} := by
  rw [isC53TSet_def]
  decide

end

end Papers.arxiv_2507_11235
