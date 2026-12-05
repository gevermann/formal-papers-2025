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

public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2501_11173.CapsSize12
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Nonexistence of $13$-Caps, Main Classification in $\mathrm{AG}(7, 2)$, and Quad-128 Threshold

This module completes the classification of caps in $\mathrm{AG}(7, 2)$ and $7$-dimensional caps in
$\mathrm{AG}(n, 2)$ by proving the forced extended-type structure and combinatorial impossibility of
$7$-dimensional $13$-caps, deducing the maximum cap size $12$, characterizing complete and ambiently
maximal caps, establishing the extended-type criterion for affine equivalence of $7$-dimensional
caps, and translating the classification back to the card game Quad-128, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2501_11173.basisType_and_disjoint_pairs_of_dim7_13cap`: every set basis $B$ of a
  $7$-dimensional $13$-cap $C$ has type `5-5-5-5-5`, with $|B_{i j}| = 2$ on two disjoint pairs of
  indices and $|B_{i j}| = 3$ on the remaining eight pairs (proved directly from the $11$-cap and
  $12$-cap structural theorems prior to establishing nonexistence).
* `Papers.arxiv_2501_11173.not_exists_dim7_13cap`,
  `Papers.arxiv_2501_11173.card_le_twelve_of_dim7_cap`,
  `Papers.arxiv_2501_11173.card_le_twelve_of_isCap_ag2_7`: nonexistence of $7$-dimensional
  $13$-caps and the sharp upper bound $|C| \le 12$ for $7$-dimensional caps in $\mathrm{AG}(n, 2)$
  and all caps in $\mathrm{AG}(7, 2)$.
* `Papers.arxiv_2501_11173.max_cap_size_ag2_7`,
  `Papers.arxiv_2501_11173.sSup_cap_card_ag2_7`,
  `Papers.arxiv_2501_11173.isCompleteCap_iff_card_eq_twelve_of_dim7`: maximum cap size $12$ in
  $\mathrm{AG}(7, 2)$ and equivalence between completeness and size $12$ for $7$-dimensional caps.
* `Papers.arxiv_2501_11173.classification_of_large_caps_ag2_7`,
  `Papers.arxiv_2501_11173.isMaximalCap_iff_card_eq_twelve_ag2_7`,
  `Papers.arxiv_2501_11173.counterexample9_dim6_complete_in_span_ag2_7`,
  `Papers.arxiv_2501_11173.not_isCompleteCap_of_card_ten_or_eleven`,
  `Papers.arxiv_2501_11173.not_isMaximalCap_of_card_ten_or_eleven`: headline affine-equivalence
  counts in $\mathrm{AG}(7, 2)$ ($2, 1, 1, 0$ for sizes $10, 11, 12, \ge 13$), ambient maximality
  characterization in $\mathrm{AG}(7, 2)$, the $6$-dimensional $9$-cap witness complete in its own
  hyperplane span, and incompleteness of $10$- and $11$-caps in $\mathrm{AG}(n, 2)$.
* `Papers.arxiv_2501_11173.exists_quad128_of_thirteen_le_card`,
  `Papers.arxiv_2501_11173.exists_quad_free_quad128Cards_of_lt_thirteen`,
  `Papers.arxiv_2501_11173.min_cards_forcing_quad128`: laying out $13$ or more Quad-128 cards
  guarantees a quad, while quad-free layouts exist for every $k < 13$.
* `Papers.arxiv_2501_11173.affinelyEquivalent_dim7_caps_iff_exists_same_extendedType`: two
  $7$-dimensional caps in $\mathrm{AG}(n, 2)$ are affinely equivalent if and only if they possess
  set bases of the same extended type.

## Source correspondence

* `arXiv:2501.11173v1`, Section 1: Theorem 1.2 (lines 169–175), Corollary 1.3 (lines 183–189), and
  Remark 1.4 (lines 193–195).
* `arXiv:2501.11173v1`, Section 2: Remark 2.13 (lines 351–354).
* `arXiv:2501.11173v1`, Section 8: Theorem 8.1, Theorem 8.2,
  and Corollary 8.3 (lines 1535–1546).

## Formalization Notes

* Section 1 (line 146) defines a complete cap in $\mathbb{Z}_2^n$ as an ambiently maximal quad-free
  set (`IsMaximalCap`), whereas Section 3, Definition 3.1 (line 472) defines a cap $C$ to be
  complete when it is maximal inside its own affine span $\mathrm{aff}(C)$, i.e.
  $\mathrm{QC}_1(C) = \mathrm{aff}(C)$ (`IsCompleteCap`). Under ambient maximality (`IsMaximalCap`),
  Corollary 1.3(2) ("A cap in $\mathrm{AG}(7, 2)$ is complete if and only if it has size $12$")
  holds unconditionally (`isMaximalCap_iff_card_eq_twelve_ag2_7`). Under Definition 3.1's
  span-relative `IsCompleteCap`, the equivalence holds for all $7$-dimensional caps
  (`isCompleteCap_iff_card_eq_twelve_of_dim7`, matching Corollary 8.3(2)), while a proper-flat cap
  such as the $6$-dimensional $9$-cap `counterexample9_dim6_complete_in_span_ag2_7` in `AG2 7`
  satisfies `IsCompleteCap` with cardinality $9 \ne 12$
  (`counterexample9_dim6_complete_in_span_ag2_7_props`).
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2501_11173

/-! ### Forced extended type and nonexistence of $7$-dimensional $13$-caps -/

private theorem coe_ne_of_ne {α β : Type*} {p : β → Prop} (e : α ≃ Subtype p) {i j : α}
    (hij : i ≠ j) : (e i : β) ≠ (e j : β) :=
  fun h ↦ hij (e.injective (Subtype.ext h))

private theorem basisSupport_subset_of_mem_sdiff {n : ℕ} {B S : Finset (AG2 n)}
    (hB : IsSetBasis B S) {x : AG2 n} (hx : x ∈ S \ B) : basisSupport B x ⊆ B := by
  obtain ⟨_, _, hind, hspan⟩ := isSetBasis_def B S ▸ hB
  exact basisSupport_subset hind (hspan ▸ mem_affineSpan (ZMod 2) (Finset.mem_sdiff.mp hx).1)

private theorem eq_or_disjoint_of_inter_eq_two_fin5 {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x : Fin 5 → AG2 n} (hx : ∀ j, x j ∈ C \ B) (hinj : Function.Injective x)
    (hcard : ∀ j, (basisSupport B (x j)).card = 5)
    {i j k ℓ : Fin 5} (hij : i ≠ j) (hkℓ : k ≠ ℓ)
    (h2₁ : (basisSupport B (x i) ∩ basisSupport B (x j)).card = 2)
    (h2₂ : (basisSupport B (x k) ∩ basisSupport B (x ℓ)).card = 2) :
    ({i, j} : Finset (Fin 5)) = {k, ℓ} ∨ Disjoint ({i, j} : Finset (Fin 5)) {k, ℓ} := by
  by_cases hdisj : Disjoint ({i, j} : Finset (Fin 5)) {k, ℓ}
  · exact Or.inr hdisj
  · refine Or.inl ?_
    obtain ⟨u, hu₁, hu₂⟩ := Finset.not_disjoint_iff.mp hdisj
    have pick {a b : Fin 5} (hab : a ≠ b) (hu : u ∈ ({a, b} : Finset (Fin 5)))
        (h2 : (basisSupport B (x a) ∩ basisSupport B (x b)).card = 2) :
        ∃ v : Fin 5, u ≠ v ∧ ({u, v} : Finset (Fin 5)) = {a, b} ∧
          (basisSupport B (x u) ∩ basisSupport B (x v)).card = 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact ⟨b, hab, rfl, h2⟩
      · exact ⟨a, hab.symm, Finset.pair_comm u a, by rwa [Finset.inter_comm]⟩
    obtain ⟨v, huv, pair_uv, h2_uv⟩ := pick hij hu₁ h2₁
    obtain ⟨w, huw, pair_uw, h2_uw⟩ := pick hkℓ hu₂ h2₂
    have hvw : v = w := by
      by_contra hne_vw
      exact not_two_inter_eq_two_of_five_five_five_in_dim7_cap hC hdim hB
        (hx u) (hx v) (hx w) (hinj.ne huv) (hinj.ne huw) (hinj.ne hne_vw)
        (hcard u) (hcard v) (hcard w) ⟨h2_uv, h2_uw⟩
    rw [← pair_uv, ← pair_uw, hvw]

private theorem not_three_pairwise_disjoint_pairs_fin5 {a b i₀ j₀ k₀ ℓ₀ : Fin 5}
    (hab : a ≠ b) (h1 : i₀ ≠ j₀) (h2 : k₀ ≠ ℓ₀)
    (hd12 : Disjoint ({i₀, j₀} : Finset (Fin 5)) {k₀, ℓ₀})
    (hda1 : Disjoint ({a, b} : Finset (Fin 5)) {i₀, j₀})
    (hda2 : Disjoint ({a, b} : Finset (Fin 5)) {k₀, ℓ₀}) : False := by
  have hle : (({a, b} ∪ ({i₀, j₀} ∪ {k₀, ℓ₀})) : Finset (Fin 5)).card ≤
      (Finset.univ : Finset (Fin 5)).card := Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hda1, hda2⟩),
    Finset.card_union_of_disjoint hd12, Finset.card_pair hab, Finset.card_pair h1,
    Finset.card_pair h2, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Every set basis `B` of a `7`-dimensional `13`-cap `C` has type `[5, 5, 5, 5, 5]`, and for any
enumeration `x : Fin 5 ≃ ↑(C \ B)` of the dependent set there exist two disjoint pairs `{i₀, j₀}`
and `{k₀, ℓ₀}` in `Fin 5` with support-intersection size `2`, while all remaining pairs have
support-intersection size `3`. -/
theorem basisType_and_disjoint_pairs_of_dim7_13cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsKCap C 13) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C) :
    HasBasisType B C [5, 5, 5, 5, 5] ∧
      ∀ x : Fin 5 ≃ ↑(C \ B),
        (∀ j : Fin 5, (basisSupport B (x j : AG2 n)).card = 5) ∧
        ∃ i₀ j₀ k₀ ℓ₀ : Fin 5,
          i₀ < j₀ ∧ k₀ < ℓ₀ ∧ Disjoint ({i₀, j₀} : Finset (Fin 5)) {k₀, ℓ₀} ∧
          (basisSupport B (x i₀ : AG2 n) ∩ basisSupport B (x j₀ : AG2 n)).card = 2 ∧
          (basisSupport B (x k₀ : AG2 n) ∩ basisSupport B (x ℓ₀ : AG2 n)).card = 2 ∧
          ∀ i j : Fin 5, i ≠ j →
            ({i, j} : Finset (Fin 5)) ≠ {i₀, j₀} →
            ({i, j} : Finset (Fin 5)) ≠ {k₀, ℓ₀} →
            (basisSupport B (x i : AG2 n) ∩ basisSupport B (x j : AG2 n)).card = 3 := by
  obtain ⟨hCap, hC13⟩ := isKCap_iff.mp hC
  have hB8 : B.card = 8 := hB.card_eq_dim_add_one hdim
  have hD5 : (C \ B).card = 5 := by
    have := Finset.card_sdiff_add_card_eq_card (isSetBasis_def B C ▸ hB).1; omega
  have hdic := hasBasisType_all_five_or_seven_five_of_dim7_cap hCap hdim hB (by omega)
  rw [hD5] at hdic
  have htype5 : HasBasisType B C [5, 5, 5, 5, 5] := by
    rcases hdic with h5 | h7
    · exact h5
    · exfalso
      obtain ⟨_, x₀, hot⟩ := hasBasisType_iff.mp h7
      obtain ⟨_, hsizes, _, _⟩ := hasOrderedExtendedType_iff.mp hot
      let e₅ : Fin 5 ≃ ↑(C \ B) := x₀
      have hs : [7, 5, 5, 5, 5] =
          [(basisSupport B (e₅ 0 : AG2 n)).card, (basisSupport B (e₅ 1 : AG2 n)).card,
           (basisSupport B (e₅ 2 : AG2 n)).card, (basisSupport B (e₅ 3 : AG2 n)).card,
           (basisSupport B (e₅ 4 : AG2 n)).card] := by
        simpa [List.ofFn_succ, e₅] using hsizes
      simp only [List.cons.injEq, and_true] at hs
      let y : Fin 4 → AG2 n := fun j ↦ (e₅ j.succ : AG2 n)
      have hy_mem : ∀ j, y j ∈ C \ B := fun j ↦ (e₅ j.succ).2
      have hy_inj : Function.Injective y := fun _ _ h ↦
        Fin.succ_injective _ (e₅.injective (Subtype.ext h))
      have hy_card : ∀ j, (basisSupport B (y j)).card = 5 := fun j ↦ by
        fin_cases j
        exacts [hs.2.1.symm, hs.2.2.1.symm, hs.2.2.2.1.symm, hs.2.2.2.2.symm]
      have hy_pair : ∀ i j : Fin 4, i < j →
          (basisSupport B (y i) ∩ basisSupport B (y j)).card = 3 := fun i j hij ↦
        (card_inter_eq_three_of_seven_five_five_in_dim7_cap hCap hdim hB (e₅ 0).2
          (hy_mem i) (hy_mem j) (hy_inj.ne hij.ne) hs.1.symm (hy_card i) (hy_card j)).2.2
      exact not_all_inter_eq_three_of_four_five_in_dim7_cap hCap hdim hB hy_mem hy_inj
        hy_card hy_pair
  have hall5 : ∀ z ∈ C \ B, (basisSupport B z).card = 5 := by
    obtain ⟨_, x₀, hot⟩ := hasBasisType_iff.mp htype5
    obtain ⟨_, hsizes, _, _⟩ := hasOrderedExtendedType_iff.mp hot
    let e₅ : Fin 5 ≃ ↑(C \ B) := x₀
    have hs : [5, 5, 5, 5, 5] =
        [(basisSupport B (e₅ 0 : AG2 n)).card, (basisSupport B (e₅ 1 : AG2 n)).card,
         (basisSupport B (e₅ 2 : AG2 n)).card, (basisSupport B (e₅ 3 : AG2 n)).card,
         (basisSupport B (e₅ 4 : AG2 n)).card] := by
      simpa [List.ofFn_succ, e₅] using hsizes
    simp only [List.cons.injEq, and_true] at hs
    have he₅ : ∀ j : Fin 5, (basisSupport B (e₅ j : AG2 n)).card = 5 := fun j ↦ by
      fin_cases j
      exacts [hs.1.symm, hs.2.1.symm, hs.2.2.1.symm, hs.2.2.2.1.symm, hs.2.2.2.2.symm]
    intro z hz
    have hj : (e₅ (e₅.symm ⟨z, hz⟩) : AG2 n) = z :=
      congr_arg Subtype.val (e₅.apply_symm_apply ⟨z, hz⟩)
    rw [← hj]; exact he₅ _
  refine ⟨htype5, fun x ↦ ?_⟩
  have hcard : ∀ j : Fin 5, (basisSupport B (x j : AG2 n)).card = 5 :=
    fun j ↦ hall5 (x j : AG2 n) (x j).2
  refine ⟨hcard, ?_⟩
  have hinj : Function.Injective (fun j : Fin 5 ↦ (x j : AG2 n)) :=
    fun _ _ h ↦ x.injective (Subtype.ext h)
  have h2or3 : ∀ i j : Fin 5, i ≠ j →
      (basisSupport B (x i : AG2 n) ∩ basisSupport B (x j : AG2 n)).card = 2 ∨
        (basisSupport B (x i : AG2 n) ∩ basisSupport B (x j : AG2 n)).card = 3 :=
    fun i j hij ↦ card_inter_basisSupport_eq_two_or_three hCap hdim hB (x i).2 (x j).2
      (hinj.ne hij) (hcard i) (hcard j)
  have hex1 : ∃ i₀ j₀ : Fin 5, i₀ < j₀ ∧
      (basisSupport B (x i₀ : AG2 n) ∩ basisSupport B (x j₀ : AG2 n)).card = 2 := by
    by_contra hnone; push Not at hnone
    let y : Fin 4 → AG2 n := fun j ↦ (x (Fin.succAbove 0 j) : AG2 n)
    have hy_inj : Function.Injective y := fun _ _ h ↦
      Fin.succAbove_right_injective (x.injective (Subtype.ext h))
    exact not_all_inter_eq_three_of_four_five_in_dim7_cap hCap hdim hB
      (fun j ↦ (x (Fin.succAbove 0 j)).2) hy_inj (fun j ↦ hcard _) fun a b hab ↦
      (h2or3 _ _ (Fin.succAbove_lt_succAbove_iff.mpr hab).ne).resolve_left
        (hnone _ _ (Fin.succAbove_lt_succAbove_iff.mpr hab))
  obtain ⟨i₀, j₀, hij₀, h2₀⟩ := hex1
  have hex2 : ∃ k₀ ℓ₀ : Fin 5, k₀ < ℓ₀ ∧ ({k₀, ℓ₀} : Finset (Fin 5)) ≠ {i₀, j₀} ∧
      (basisSupport B (x k₀ : AG2 n) ∩ basisSupport B (x ℓ₀ : AG2 n)).card = 2 := by
    by_contra hnone; push Not at hnone
    let y : Fin 4 → AG2 n := fun j ↦ (x (i₀.succAbove j) : AG2 n)
    have hy_inj : Function.Injective y := fun _ _ h ↦
      Fin.succAbove_right_injective (x.injective (Subtype.ext h))
    exact not_all_inter_eq_three_of_four_five_in_dim7_cap hCap hdim hB
      (fun j ↦ (x (i₀.succAbove j)).2) hy_inj (fun j ↦ hcard _) fun a b hab ↦ by
      have hlt : i₀.succAbove a < i₀.succAbove b := Fin.succAbove_lt_succAbove_iff.mpr hab
      have hne_pair : ({i₀.succAbove a, i₀.succAbove b} : Finset (Fin 5)) ≠ {i₀, j₀} := fun heq ↦ by
        have hm : i₀ ∈ ({i₀.succAbove a, i₀.succAbove b} : Finset (Fin 5)) :=
          heq.symm ▸ Finset.mem_insert_self i₀ {j₀}
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim (fun h ↦ Fin.succAbove_ne i₀ a h.symm)
          (fun h ↦ Fin.succAbove_ne i₀ b h.symm)
      exact (h2or3 _ _ hlt.ne).resolve_left (hnone _ _ hlt hne_pair)
  obtain ⟨k₀, ℓ₀, hkℓ₀, hne_pairs, h2₁⟩ := hex2
  have hdisj : Disjoint ({i₀, j₀} : Finset (Fin 5)) {k₀, ℓ₀} :=
    (eq_or_disjoint_of_inter_eq_two_fin5 hCap hdim hB (fun j ↦ (x j).2) hinj hcard
      hij₀.ne hkℓ₀.ne h2₀ h2₁).resolve_left hne_pairs.symm
  refine ⟨i₀, j₀, k₀, ℓ₀, hij₀, hkℓ₀, hdisj, h2₀, h2₁, fun a b hab hne₁ hne₂ ↦ ?_⟩
  rcases h2or3 a b hab with h2ab | h3ab
  · exfalso
    have hd1 := (eq_or_disjoint_of_inter_eq_two_fin5 hCap hdim hB (fun j ↦ (x j).2) hinj hcard
      hab hij₀.ne h2ab h2₀).resolve_left hne₁
    have hd2 := (eq_or_disjoint_of_inter_eq_two_fin5 hCap hdim hB (fun j ↦ (x j).2) hinj hcard
      hab hkℓ₀.ne h2ab h2₁).resolve_left hne₂
    exact not_three_pairwise_disjoint_pairs_fin5 hab hij₀.ne hkℓ₀.ne hdisj hd1 hd2
  · exact h3ab

/-- There are no `7`-dimensional `13`-caps in `AG2 n`, for any ambient dimension `n`. -/
theorem not_exists_dim7_13cap {n : ℕ} :
    ¬∃ C : Finset (AG2 n), IsKCap C 13 ∧ HasAffineDim C 7 := by
  rintro ⟨C, hC, hdim⟩
  obtain ⟨B, hB⟩ := exists_isSetBasis (hasAffineDim_iff.mp hdim).1
  obtain ⟨hCap, hC13⟩ := isKCap_iff.mp hC
  have hB8 : B.card = 8 := hB.card_eq_dim_add_one hdim
  have hD5 : (C \ B).card = 5 := by
    have := Finset.card_sdiff_add_card_eq_card (isSetBasis_def B C ▸ hB).1; omega
  let x : Fin 5 ≃ ↑(C \ B) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hD5])).symm
  obtain ⟨_, hx⟩ := basisType_and_disjoint_pairs_of_dim7_13cap hC hdim hB
  obtain ⟨hcard, i₀, j₀, k₀, ℓ₀, hij₀, hkℓ₀, hdisj, h2₀, h2₁, h3⟩ := hx x
  have hinj : Function.Injective (fun j : Fin 5 ↦ (x j : AG2 n)) :=
    fun _ _ h ↦ x.injective (Subtype.ext h)
  exact not_exists_five_sets_55555_disjoint_pairs_perm
    (B := B) (F := fun j ↦ basisSupport B (x j : AG2 n))
    (fun j ↦ basisSupport_subset_of_mem_sdiff hB (x j).2) hB8 hcard
    hij₀.ne hkℓ₀.ne hdisj h2₀ h2₁ h3
    (fun i j k hij hjk ↦ card_union_three_basisSupport_eq_eight hCap hdim hB
      (x i).2 (x j).2 (x k).2 (hinj.ne hij.ne) (hinj.ne (hij.trans hjk).ne) (hinj.ne hjk.ne))

/-- Sharp upper bound in dimension `7`: every `7`-dimensional cap `C` in `AG2 n` has cardinality at
most `12`. -/
theorem card_le_twelve_of_dim7_cap {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) : C.card ≤ 12 := by
  by_contra hgt
  obtain ⟨B, hB⟩ := exists_isSetBasis (hasAffineDim_iff.mp hdim).1
  obtain ⟨hBC, hBne, hind, hspan⟩ := isSetBasis_def B C ▸ hB
  have hB8 : B.card = 8 := hB.card_eq_dim_add_one hdim
  have hD5 : 5 ≤ (C \ B).card := by
    have := Finset.card_sdiff_add_card_eq_card hBC; omega
  obtain ⟨D₅, hD₅sub, hD₅card⟩ := Finset.exists_subset_card_eq hD5
  let C' : Finset (AG2 n) := B ∪ D₅
  have hC'sub : C' ⊆ C := Finset.union_subset hBC (hD₅sub.trans Finset.sdiff_subset)
  have hdisj : Disjoint B D₅ :=
    Finset.disjoint_left.mpr fun z hzB hzD ↦ (Finset.mem_sdiff.mp (hD₅sub hzD)).2 hzB
  have hC'13 : C'.card = 13 := by rw [Finset.card_union_of_disjoint hdisj, hB8, hD₅card]
  have hspan' : affineSpan (ZMod 2) (B : Set (AG2 n)) =
      affineSpan (ZMod 2) (C' : Set (AG2 n)) :=
    le_antisymm (affineSpan_mono (ZMod 2) (Finset.coe_subset.mpr Finset.subset_union_left))
      ((affineSpan_mono (ZMod 2) (Finset.coe_subset.mpr hC'sub)).trans hspan.symm.le)
  have hB' : IsSetBasis B C' :=
    (isSetBasis_def B C').symm ▸ ⟨Finset.subset_union_left, hBne, hind, hspan'⟩
  have hdim' : HasAffineDim C' 7 := by
    have := hB'.hasAffineDim_card_sub_one; rwa [hB8] at this
  exact not_exists_dim7_13cap ⟨C', isKCap_iff.mpr ⟨hC.mono hC'sub, hC'13⟩, hdim'⟩

/-- Every cap in `AG2 7` has cardinality at most `12`. -/
theorem card_le_twelve_of_isCap_ag2_7 {C : Finset (AG2 7)} (hC : IsCap C) : C.card ≤ 12 := by
  by_cases h10 : 10 ≤ C.card
  · exact card_le_twelve_of_dim7_cap hC (hasAffineDim_seven_of_isCap_ag2_7 hC h10)
  · omega

/-- No `k`-cap exists in `AG2 7` for `13 ≤ k`. -/
theorem not_exists_isKCap_ag2_7_of_thirteen_le {k : ℕ} (hk : 13 ≤ k) :
    ¬∃ C : Finset (AG2 7), IsKCap C k := by
  rintro ⟨C, hC⟩
  obtain ⟨hCap, hcard⟩ := isKCap_iff.mp hC
  have := card_le_twelve_of_isCap_ag2_7 hCap
  omega

/-- `12` is the maximum cap size in `AG2 7` (achieved by `rep12_233333` and upper-bounding all caps
in `AG2 7`). -/
theorem max_cap_size_ag2_7 :
    (∃ C : Finset (AG2 7), IsKCap C 12) ∧ ∀ C : Finset (AG2 7), IsCap C → C.card ≤ 12 :=
  ⟨⟨rep12_233333, rep12_233333_props.1⟩, fun _ hC ↦ card_le_twelve_of_isCap_ag2_7 hC⟩

/-- The supremum of cardinalities of caps in `AG2 7` equals `12`. -/
theorem sSup_cap_card_ag2_7 :
    sSup {k : ℕ | ∃ C : Finset (AG2 7), IsKCap C k} = 12 := by
  have hmem12 : (12 : ℕ) ∈ {k : ℕ | ∃ C : Finset (AG2 7), IsKCap C k} :=
    ⟨rep12_233333, rep12_233333_props.1⟩
  have hbdd : BddAbove {k : ℕ | ∃ C : Finset (AG2 7), IsKCap C k} :=
    ⟨12, fun _ ⟨C, hC⟩ ↦ (isKCap_iff.mp hC).2 ▸ card_le_twelve_of_isCap_ag2_7 (isKCap_iff.mp hC).1⟩
  exact le_antisymm
    (csSup_le ⟨12, hmem12⟩ fun _ ⟨C, hC⟩ ↦
      (isKCap_iff.mp hC).2 ▸ card_le_twelve_of_isCap_ag2_7 (isKCap_iff.mp hC).1)
    (le_csSup hbdd hmem12)

/-- A `7`-dimensional cap `C` in `AG2 n` is complete (`IsCompleteCap C`) if and only if
`C.card = 12`. -/
theorem isCompleteCap_iff_card_eq_twelve_of_dim7 {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) :
    IsCompleteCap C ↔ C.card = 12 := by
  have hne : C.Nonempty := (hasAffineDim_iff.mp hdim).1
  have hdim_eq : affineDim C = 7 := (hasAffineDim_iff.mp hdim).2
  constructor
  · intro hcomp
    have h8 : 8 ≤ C.card := hdim.card_ge_add_one
    have h12 : C.card ≤ 12 := card_le_twelve_of_dim7_cap hC hdim
    have hcases : C.card = 8 ∨ C.card = 9 ∨ C.card = 10 ∨ C.card = 11 ∨ C.card = 12 := by omega
    rcases hcases with hc8 | hc9 | hc10 | hc11 | hc12
    · exfalso
      exact not_isCompleteCap_of_card_firstQuadClosure_lt_two_pow hne
        (by rw [hc8, hdim_eq]; decide) hcomp
    · exfalso
      exact not_isCompleteCap_of_card_firstQuadClosure_lt_two_pow hne
        (by rw [hc9, hdim_eq]; decide) hcomp
    · exact absurd hcomp (not_isCompleteCap_of_isKCap_ten (isKCap_iff.mpr ⟨hC, hc10⟩))
    · exact absurd hcomp (not_isCompleteCap_of_isKCap_eleven (isKCap_iff.mpr ⟨hC, hc11⟩))
    · exact hc12
  · intro hc12
    refine (isCompleteCap_def C).symm ▸ ⟨hC, fun p hp_sp hp_not hins ↦ ?_⟩
    have hspan_eq : affineSpan (ZMod 2) ((insert p C : Finset (AG2 n)) : Set (AG2 n)) =
        affineSpan (ZMod 2) (C : Set (AG2 n)) := by
      rw [Finset.coe_insert]
      exact le_antisymm
        (affineSpan_le.mpr (Set.insert_subset_iff.mpr ⟨hp_sp, subset_affineSpan (ZMod 2) _⟩))
        (affineSpan_mono (ZMod 2) (Set.subset_insert p _))
    have hdim_ins : HasAffineDim (insert p C) 7 := by
      refine hasAffineDim_iff.mpr ⟨Finset.insert_nonempty p C, ?_⟩
      rw [affineDim_def, hspan_eq, ← affineDim_def, hdim_eq]
    have hle := card_le_twelve_of_dim7_cap hins hdim_ins
    rw [Finset.card_insert_of_notMem hp_not, hc12] at hle
    omega

/-! ### Headline classification, completeness vs. maximality, and Quad-128 -/

/-- Classification of caps of size `k ≥ 10` in `AG2 7` up to affine equivalence (`2` classes of size
`10`, `1` class each of sizes `11` and `12`, and `0` classes for `k ≥ 13`). -/
theorem classification_of_large_caps_ag2_7 :
    Nat.card (Quotient (capClassSetoid (fun C : Finset (AG2 7) ↦ IsKCap C 10))) = 2 ∧
      Nat.card (Quotient (capClassSetoid (fun C : Finset (AG2 7) ↦ IsKCap C 11))) = 1 ∧
      Nat.card (Quotient (capClassSetoid (fun C : Finset (AG2 7) ↦ IsKCap C 12))) = 1 ∧
      ∀ k ≥ 13,
        Nat.card (Quotient (capClassSetoid (fun C : Finset (AG2 7) ↦ IsKCap C k))) = 0 := by
  refine ⟨natCard_quotient_10caps_ag2_7, natCard_quotient_11caps_ag2_7,
    natCard_quotient_12caps_ag2_7, fun k hk ↦ ?_⟩
  have hempty : IsEmpty (Quotient (capClassSetoid (fun C : Finset (AG2 7) ↦ IsKCap C k))) :=
    ⟨Quotient.ind fun ⟨C, hC⟩ ↦ not_exists_isKCap_ag2_7_of_thirteen_le hk ⟨C, hC⟩⟩
  exact @Nat.card_of_isEmpty _ hempty

/-- A cap `C` in `AG2 7` is maximal among quad-free subsets of the ambient space `AG2 7`
(`IsMaximalCap C`) if and only if `C.card = 12`. -/
theorem isMaximalCap_iff_card_eq_twelve_ag2_7 {C : Finset (AG2 7)} (hC : IsCap C) :
    IsMaximalCap C ↔ C.card = 12 := by
  rw [isMaximalCap_iff_hasAffineDim_and_isCompleteCap hC]
  refine ⟨fun ⟨hdim, hcomp⟩ ↦ (isCompleteCap_iff_card_eq_twelve_of_dim7 hC hdim).mp hcomp,
    fun hc12 ↦ ?_⟩
  have hdim : HasAffineDim C 7 := hasAffineDim_seven_of_isCap_ag2_7 hC (by omega)
  exact ⟨hdim, (isCompleteCap_iff_card_eq_twelve_of_dim7 hC hdim).mpr hc12⟩

/-- Explicit `6`-dimensional `9`-cap in `AG2 7` realizing `template9_dim6_553` inside a hyperplane
of `AG2 7`. -/
@[expose] def counterexample9_dim6_complete_in_span_ag2_7 : Finset (AG2 7) :=
  realizeTemplate 7 (b := 7) (by decide) (by decide) template9_dim6_553

/-- Unfolding equation for `counterexample9_dim6_complete_in_span_ag2_7`. -/
theorem counterexample9_dim6_complete_in_span_ag2_7_def :
    counterexample9_dim6_complete_in_span_ag2_7 =
      realizeTemplate 7 (b := 7) (by decide) (by decide) template9_dim6_553 := rfl

/-- Verification that `counterexample9_dim6_complete_in_span_ag2_7` is a `6`-dimensional `9`-cap in
`AG2 7` that is complete inside its own hyperplane span (`IsCompleteCap`) yet not ambiently maximal
in `AG2 7` (`¬IsMaximalCap`). -/
theorem counterexample9_dim6_complete_in_span_ag2_7_props :
    IsKCap counterexample9_dim6_complete_in_span_ag2_7 9 ∧
      HasAffineDim counterexample9_dim6_complete_in_span_ag2_7 6 ∧
      IsCompleteCap counterexample9_dim6_complete_in_span_ag2_7 ∧
      ¬IsMaximalCap counterexample9_dim6_complete_in_span_ag2_7 := by
  let C₉ := counterexample9_dim6_complete_in_span_ag2_7
  have hT := isCapTemplate_template9_dim6_553
  obtain ⟨hinj, hodd5, _⟩ := (isCapTemplate_def template9_dim6_553).mp hT
  have hfit : FitsTemplate (stdAffineBasis 7 7 (by decide) (by decide)) C₉ template9_dim6_553 := by
    dsimp only [C₉, counterexample9_dim6_complete_in_span_ag2_7]
    exact fitsTemplate_realizeTemplate (by decide) (by decide) hinj
      (fun j ↦ (hodd5 j).1) (fun j ↦ le_trans (by decide : 3 ≤ 5) (hodd5 j).2)
  obtain ⟨_, hcard, hdim, _⟩ := fitsTemplate_props hfit
  have hCap : IsCap C₉ := by
    dsimp only [C₉, counterexample9_dim6_complete_in_span_ag2_7]
    exact realizeTemplate_isCap (by decide) (by decide) hT
  have hcomp : IsCompleteCap C₉ := by
    refine (isCompleteCap_def C₉).symm ▸ ⟨hCap, fun p hp_sp hp_not hins ↦ ?_⟩
    have hspan_eq : affineSpan (ZMod 2) ((insert p C₉ : Finset (AG2 7)) : Set (AG2 7)) =
        affineSpan (ZMod 2) (C₉ : Set (AG2 7)) := by
      rw [Finset.coe_insert]
      exact le_antisymm
        (affineSpan_le.mpr (Set.insert_subset_iff.mpr ⟨hp_sp, subset_affineSpan (ZMod 2) _⟩))
        (affineSpan_mono (ZMod 2) (Set.subset_insert p _))
    have hdim_le : affineDim (insert p C₉) ≤ 6 := by
      rw [affineDim_def, hspan_eq, ← affineDim_def, (hasAffineDim_iff.mp hdim).2]
    have hle9 := card_le_nine_of_isCap_of_affineDim_le_six hins hdim_le
    rw [Finset.card_insert_of_notMem hp_not, hcard] at hle9
    omega
  have hnotMax : ¬IsMaximalCap C₉ := by
    rw [isMaximalCap_iff_card_eq_twelve_ag2_7 hCap, hcard]; decide
  exact ⟨isKCap_iff.mpr ⟨hCap, hcard⟩, hdim, hcomp, hnotMax⟩

/-- No cap of size `10` or `11` in `AG2 n` is complete (`IsCompleteCap`), for any ambient dimension
`n`. -/
theorem not_isCompleteCap_of_card_ten_or_eleven {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsKCap C 10 ∨ IsKCap C 11) : ¬IsCompleteCap C :=
  hC.elim not_isCompleteCap_of_isKCap_ten not_isCompleteCap_of_isKCap_eleven

/-- No cap of size `10` or `11` in `AG2 n` is ambiently maximal (`IsMaximalCap`), for any ambient
dimension `n`. -/
theorem not_isMaximalCap_of_card_ten_or_eleven {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsKCap C 10 ∨ IsKCap C 11) : ¬IsMaximalCap C := by
  intro hmax
  have hCap : IsCap C := hC.elim (fun h ↦ (isKCap_iff.mp h).1) (fun h ↦ (isKCap_iff.mp h).1)
  exact not_isCompleteCap_of_card_ten_or_eleven hC
    ((isMaximalCap_iff_hasAffineDim_and_isCompleteCap hCap).mp hmax).2

/-- Quad-free subsets of `Quad128Card` correspond bijectively via `quad128CardEquiv` to caps in
`AG2 7`. -/
theorem not_exists_quad128_iff_isCap_map (S : Finset Quad128Card) :
    (¬∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, ∃ D ∈ S, IsQuad128 A B C D) ↔
      IsCap (S.map quad128CardEquiv.toEmbedding) := by
  let e := quad128CardEquiv
  constructor
  · intro hno Q hQ ⟨hQ4, hQsum⟩
    let Q₀ : Finset Quad128Card := Q.map e.symm.toEmbedding
    have hQ₀S : Q₀ ⊆ S := fun c hc ↦ by
      rcases Finset.mem_map.mp hc with ⟨v, hvQ, rfl⟩
      rcases Finset.mem_map.mp (hQ hvQ) with ⟨c', hc'S, rfl⟩
      simpa [e] using hc'S
    have hQ₀4 : Q₀.card = 4 := by rw [Finset.card_map, hQ4]
    obtain ⟨A, B, C, D, hAB, hAC, hAD, hBC, hBD, hCD, hQ₀eq⟩ := Finset.card_eq_four.mp hQ₀4
    have hQeq : Q = ({e A, e B, e C, e D} : Finset (AG2 7)) := by
      have hm : Q₀.map e.toEmbedding = Q := by
        ext v; simp [Q₀, e]
      rw [← hm, hQ₀eq]
      simp [e]
    have hsum4 : e A + e B + e C + e D = 0 := by
      rw [hQeq, Finset.sum_insert (by simp [e.injective.ne hAB, e.injective.ne hAC,
          e.injective.ne hAD]),
        Finset.sum_insert (by simp [e.injective.ne hBC, e.injective.ne hBD]),
        Finset.sum_pair (e.injective.ne hCD)] at hQsum
      simpa [add_assoc] using hQsum
    have hmem (z : Quad128Card) (hz : z ∈ ({A, B, C, D} : Finset Quad128Card)) : z ∈ S :=
      hQ₀S (hQ₀eq ▸ hz)
    exact hno ⟨A, hmem A (by simp), B, hmem B (by simp), C, hmem C (by simp),
      D, hmem D (by simp), (isQuad128_iff_sum_eq_zero A B C D).mpr
        ⟨hQ₀eq ▸ hQ₀4, hsum4⟩⟩
  · intro hCap ⟨A, hA, B, hB, C, hC, D, hD, hquad⟩
    obtain ⟨hcard4, hsum4⟩ := (isQuad128_iff_sum_eq_zero A B C D).mp hquad
    let T : Finset Quad128Card := {A, B, C, D}
    have hTS : T ⊆ S := fun z hz ↦ by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hTsum : ∑ z ∈ T, e z = 0 := by
      have hcardA : ¬(A = B ∨ A = C ∨ A = D) := fun h ↦ by
        rcases h with rfl | rfl | rfl
        · have hle := Finset.card_le_three (a := A) (b := C) (c := D)
          have heq : ({A, A, C, D} : Finset Quad128Card) = {A, C, D} := by ext; simp
          rw [heq] at hcard4; omega
        · have hle := Finset.card_le_three (a := A) (b := B) (c := D)
          have heq : ({A, B, A, D} : Finset Quad128Card) = {A, B, D} := by ext; simp [or_left_comm]
          rw [heq] at hcard4; omega
        · have hle := Finset.card_le_three (a := A) (b := B) (c := C)
          have heq : ({A, B, C, A} : Finset Quad128Card) = {A, B, C} := by
            ext; simp [or_comm, or_left_comm]
          rw [heq] at hcard4; omega
      have hcardB : ¬(B = C ∨ B = D) := fun h ↦ by
        rcases h with rfl | rfl
        · have hle := Finset.card_le_three (a := A) (b := B) (c := D)
          have heq : ({A, B, B, D} : Finset Quad128Card) = {A, B, D} := by ext; simp
          rw [heq] at hcard4; omega
        · have hle := Finset.card_le_three (a := A) (b := B) (c := C)
          have heq : ({A, B, C, B} : Finset Quad128Card) = {A, B, C} := by ext; simp [or_comm]
          rw [heq] at hcard4; omega
      have hCD : C ≠ D := fun h ↦ by
        subst h
        have hle := Finset.card_le_three (a := A) (b := B) (c := C)
        have heq : ({A, B, C, C} : Finset Quad128Card) = {A, B, C} := by ext; simp
        rw [heq] at hcard4; omega
      rw [Finset.sum_insert (by simpa using hcardA), Finset.sum_insert (by simpa using hcardB),
        Finset.sum_pair hCD]
      simpa [add_assoc] using hsum4
    let Q : Finset (AG2 7) := T.map e.toEmbedding
    have hQmap : Q ⊆ S.map e.toEmbedding := Finset.map_subset_map.mpr hTS
    have hQquad : IsQuad Q := isQuad_iff.mpr
      ⟨by rw [Finset.card_map, hcard4], by rw [Finset.sum_map]; exact hTsum⟩
    exact hCap Q hQmap hQquad

/-- Any layout `S` of `13` or more Quad-128 cards contains four distinct cards forming a quad. -/
theorem exists_quad128_of_thirteen_le_card {S : Finset Quad128Card} (hS : 13 ≤ S.card) :
    ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, ∃ D ∈ S, IsQuad128 A B C D := by
  by_contra hno
  have hCap := (not_exists_quad128_iff_isCap_map S).mp hno
  have hle := card_le_twelve_of_isCap_ag2_7 hCap
  rw [Finset.card_map] at hle
  omega

/-- For every `k < 13`, there exists a `k`-card Quad-128 layout containing no quad. -/
theorem exists_quad_free_quad128Cards_of_lt_thirteen {k : ℕ} (hk : k < 13) :
    ∃ S : Finset Quad128Card, S.card = k ∧
      ¬∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, ∃ D ∈ S, IsQuad128 A B C D := by
  obtain ⟨hCap12, hcard12⟩ := isKCap_iff.mp rep12_233333_props.1
  obtain ⟨C, hCsub, hCk⟩ := Finset.exists_subset_card_eq (s := rep12_233333) (by omega : k ≤ _)
  let S : Finset Quad128Card := C.map quad128CardEquiv.symm.toEmbedding
  refine ⟨S, by rw [Finset.card_map, hCk], (not_exists_quad128_iff_isCap_map S).mpr ?_⟩
  have hmap : S.map quad128CardEquiv.toEmbedding = C := by
    ext v; simp [S]
  rw [hmap]
  exact hCap12.mono hCsub

/-- `13` is the minimum number of laid-out Quad-128 cards that forces a quad: every layout of size
`≥ 13` contains a quad, while quad-free layouts exist for every size `< 13`. -/
theorem min_cards_forcing_quad128 :
    (∀ S : Finset Quad128Card, 13 ≤ S.card →
      ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, ∃ D ∈ S, IsQuad128 A B C D) ∧
    ∀ k < 13, ∃ S : Finset Quad128Card, S.card = k ∧
      ¬∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, ∃ D ∈ S, IsQuad128 A B C D :=
  ⟨fun _ hS ↦ exists_quad128_of_thirteen_le_card hS,
    fun _ hk ↦ exists_quad_free_quad128Cards_of_lt_thirteen hk⟩

/-! ### Extended-type criterion for affine equivalence of $7$-dimensional caps -/

/-- Every set basis `B` of a `7`-dimensional cap `C` admits some extended type `(sizes, pairs)`. -/
private theorem exists_hasBasisExtendedType_of_dim7_cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C) :
    ∃ sizes pairs : List ℕ, HasBasisExtendedType B C sizes pairs := by
  by_cases hr : 1 ≤ (C \ B).card
  · rcases hasBasisType_all_five_or_seven_five_of_dim7_cap hC hdim hB hr with ht | ht
    · obtain ⟨pairs, hext⟩ := hasBasisType_iff.mp ht; exact ⟨_, pairs, hext⟩
    · obtain ⟨pairs, hext⟩ := hasBasisType_iff.mp ht; exact ⟨_, pairs, hext⟩
  · have hD0 : (C \ B).card = 0 := by omega
    let x : Fin ([] : List ℕ).length ≃ ↑(C \ B) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hD0]; rfl)).symm
    refine ⟨[], [], hasBasisExtendedType_iff.mpr ⟨x, hasOrderedExtendedType_iff.mpr
      ⟨hB, rfl, List.Pairwise.nil, ?_⟩⟩⟩
    rw [orderedPairInterCards_def]; rfl

/-- Two `7`-dimensional caps `C₁, C₂` in `AG2 n` are affinely equivalent if and only if they possess
set bases of the same extended type. -/
theorem affinelyEquivalent_dim7_caps_iff_exists_same_extendedType {n : ℕ} {C₁ C₂ : Finset (AG2 n)}
    (hC₁ : IsCap C₁) (hd₁ : HasAffineDim C₁ 7)
    (hC₂ : IsCap C₂) (hd₂ : HasAffineDim C₂ 7) :
    AffinelyEquivalent C₁ C₂ ↔
      ∃ (B₁ B₂ : Finset (AG2 n)) (sizes pairs : List ℕ),
        HasBasisExtendedType B₁ C₁ sizes pairs ∧ HasBasisExtendedType B₂ C₂ sizes pairs := by
  constructor
  · intro heq
    obtain ⟨e, rfl⟩ := affinelyEquivalent_def C₁ C₂ ▸ heq
    obtain ⟨B₁, hB₁⟩ := exists_isSetBasis (hasAffineDim_iff.mp hd₁).1
    obtain ⟨sizes, pairs, hext₁⟩ := exists_hasBasisExtendedType_of_dim7_cap hC₁ hd₁ hB₁
    exact ⟨B₁, B₁.image e, sizes, pairs, hext₁, hext₁.image_affineEquiv e⟩
  · rintro ⟨B₁, B₂, sizes, pairs, hext₁, hext₂⟩
    have card_eq_of {B C : Finset (AG2 n)} (hd : HasAffineDim C 7)
        (hext : HasBasisExtendedType B C sizes pairs) : C.card = 8 + sizes.length := by
      obtain ⟨x, hot⟩ := hasBasisExtendedType_iff.mp hext
      have hB : IsSetBasis B C := (hasOrderedExtendedType_iff.mp hot).1
      have hB8 : B.card = 8 := hB.card_eq_dim_add_one hd
      have hDr : (C \ B).card = sizes.length := by
        rw [← Fintype.card_coe]; simpa using (Fintype.card_congr x).symm
      have := Finset.card_sdiff_add_card_eq_card (isSetBasis_def B C ▸ hB).1
      omega
    have hc₁ : C₁.card = 8 + sizes.length := card_eq_of hd₁ hext₁
    have hc₂ : C₂.card = 8 + sizes.length := card_eq_of hd₂ hext₂
    have hle12 : C₁.card ≤ 12 := card_le_twelve_of_dim7_cap hC₁ hd₁
    have hlen_cases : sizes.length = 0 ∨ sizes.length = 1 ∨ sizes.length = 2 ∨
        sizes.length = 3 ∨ sizes.length = 4 := by omega
    rcases hlen_cases with hl0 | hl1 | hl2 | hl3 | hl4
    · exact affinelyEquivalent_of_hasAffineDim_of_card_eq_add_one
        hd₁ (by omega) hd₂ (by omega)
    · obtain ⟨r, hr⟩ := List.length_eq_one_iff.mp hl1
      subst hr
      exact affinelyEquivalent_of_hasBasisType_singleton hd₁ hd₂
        (hasBasisType_iff.mpr ⟨pairs, hext₁⟩) (hasBasisType_iff.mpr ⟨pairs, hext₂⟩)
    · have hc₁10 : C₁.card = 10 := by omega
      have hc₂10 : C₂.card = 10 := by omega
      obtain ⟨x, hot₁⟩ := hasBasisExtendedType_iff.mp hext₁
      obtain ⟨hB₁, hsizes, hpw, hpairs⟩ := hasOrderedExtendedType_iff.mp hot₁
      obtain ⟨s₀, s₁, rfl⟩ := List.length_eq_two.mp hl2
      let x₂ : Fin 2 ≃ ↑(C₁ \ B₁) := x
      have hs : [s₀, s₁] =
          [(basisSupport B₁ (x₂ 0 : AG2 n)).card, (basisSupport B₁ (x₂ 1 : AG2 n)).card] := by
        simpa [List.ofFn_succ, x₂] using hsizes
      have hp : pairs =
          [(basisSupport B₁ (x₂ 0 : AG2 n) ∩ basisSupport B₁ (x₂ 1 : AG2 n)).card] := by
        simpa [orderedPairInterCards_two, x₂] using hpairs
      simp only [List.cons.injEq, and_true] at hs
      have hge : s₀ ≥ s₁ := (List.pairwise_cons.mp hpw).1 s₁ (by simp)
      have hne01 : (x₂ 0 : AG2 n) ≠ (x₂ 1 : AG2 n) :=
        coe_ne_of_ne x₂ (by decide : (0 : Fin 2) ≠ 1)
      have hs₀57 := card_basisSupport_eq_five_or_seven_of_dim7_cap hC₁ hd₁ hB₁ (x₂ 0).2
      have hs₁57 := card_basisSupport_eq_five_or_seven_of_dim7_cap hC₁ hd₁ hB₁ (x₂ 1).2
      rw [← hs.1] at hs₀57; rw [← hs.2] at hs₁57
      rcases hs₀57 with rfl | rfl <;> rcases hs₁57 with rfl | rfl
      · rcases card_inter_basisSupport_eq_two_or_three hC₁ hd₁ hB₁ (x₂ 0).2 (x₂ 1).2 hne01
            hs.1.symm hs.2.symm with hi2 | hi3
        · rw [hi2] at hp; subst hp
          exact affinelyEquivalent_of_basis_552 hd₁ hext₁ hd₂ hext₂
        · rw [hi3] at hp; subst hp
          exact affinelyEquivalent_of_basis_553 hd₁ hext₁ hd₂ hext₂
      · omega
      · have hi4 := card_inter_basisSupport_eq_four_of_seven_five hC₁ hd₁ hB₁
          (x₂ 0).2 (x₂ 1).2 hs.1.symm hs.2.symm
        rw [hi4] at hp; subst hp
        exact affinelyEquivalent_of_fitsTemplate
          ((fitsTemplate_template10_754_iff hd₁).mpr hext₁)
          ((fitsTemplate_template10_754_iff hd₂).mpr hext₂)
      · exact absurd (eq_of_card_basisSupport_eq_seven hC₁ hd₁ hB₁ (x₂ 0).2 (x₂ 1).2
          hs.1.symm hs.2.symm) hne01
    · exact affinelyEquivalent_of_dim7_11cap
        (isKCap_iff.mpr ⟨hC₁, by omega⟩) hd₁ (isKCap_iff.mpr ⟨hC₂, by omega⟩) hd₂
    · exact affinelyEquivalent_of_dim7_12cap
        (isKCap_iff.mpr ⟨hC₁, by omega⟩) hd₁ (isKCap_iff.mpr ⟨hC₂, by omega⟩) hd₂

/-- Joint intended-domain witness in `AG2 7`: `rep10_552`, `rep10_553`, `rep11_555_332`, and
`rep12_233333` simultaneously realize the two non-equivalent incomplete `10`-cap classes, the unique
incomplete `11`-cap class, and the unique complete and ambiently maximal `12`-cap class in
`AG2 7`. -/
theorem ag2_7_representatives_joint_witness :
    IsKCap rep10_552 10 ∧ IsKCap rep10_553 10 ∧ ¬AffinelyEquivalent rep10_552 rep10_553 ∧
      ¬IsCompleteCap rep10_552 ∧ ¬IsCompleteCap rep10_553 ∧
      IsKCap rep11_555_332 11 ∧ ¬IsCompleteCap rep11_555_332 ∧
      IsKCap rep12_233333 12 ∧ IsCompleteCap rep12_233333 ∧ IsMaximalCap rep12_233333 := by
  have h12Cap : IsCap rep12_233333 := (isKCap_iff.mp rep12_233333_props.1).1
  have h12card : rep12_233333.card = 12 := (isKCap_iff.mp rep12_233333_props.1).2
  have h12max : IsMaximalCap rep12_233333 :=
    (isMaximalCap_iff_card_eq_twelve_ag2_7 h12Cap).mpr h12card
  exact ⟨rep10_552_props.1, rep10_553_props.1, not_affinelyEquivalent_rep10_552_rep10_553,
    not_isCompleteCap_of_isKCap_ten rep10_552_props.1,
    not_isCompleteCap_of_isKCap_ten rep10_553_props.1,
    rep11_555_332_props.1, not_isCompleteCap_of_isKCap_eleven rep11_555_332_props.1,
    rep12_233333_props.1,
    ((isMaximalCap_iff_hasAffineDim_and_isCompleteCap h12Cap).mp h12max).2, h12max⟩

end Papers.arxiv_2501_11173
