module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hau-Yi Lin, Wu-Hsiung Lin, Gerard Jennhwa
   Chang, "The zero blocking numbers of generalized Kneser graphs and generalized Johnson
   graphs", arXiv:2508.02125 (v1), https://arxiv.org/abs/2508.02125v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02125.GeneralizedJohnsonSmall

import Mathlib.Data.Rat.Cast.Order

/-!
# Exact Zero Blocking Numbers for Generalized Johnson Graphs

This module formalizes the exact values of the zero blocking number `B(J(n, k, a))` for large
`n` from Section 3 of `arXiv:2508.02125v1`:

1. **Intersection-avoidance lemma**: given pairwise disjoint finite sets
   `S_1, ..., S_p` with `|S_1| ≥ 3`, `|S_2| ≥ 2`, positive targets `a_i ≥ 1`, and
   `2 ≤ t ≤ ∑ |S_i| - p - 1`, there is a `t`-subset `T ⊆ ⋃ S_i` with `|T ∩ S_i| ≠ a_i` for all
   `i`.
2. **Large-intersection regime (`a ≥ k / 2`)**: if `a + 2 ≤ k ≤ 2a` and
   `n ≥ (a + 5/2)(k - a + 2) - 6`, then `B(J(n, k, a)) = a + 2`.
3. **Small-intersection regime (`1 ≤ a < k / 2`)**: if `1 ≤ a` and `2a < k` and
   `n ≥ k(k - a + 2) - a`, then `B(J(n, k, a)) = k - a + 2`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_02125.exists_subset_card_eq_and_inter_ne`
- `Papers.arxiv_2508_02125.zeroBlockingNumber_generalizedJohnsonGraph_eq_add_two_of_le`
- `Papers.arxiv_2508_02125.zeroBlockingNumber_generalizedJohnsonGraph_eq_sub_add_two_of_lt`

## Source correspondence

Corresponds to `arXiv:2508.02125`
(`2025-07-18-zero_blocking-K_n,k,a_-J_n,k,a_-whlin.tex`):
- Lemma `\label{S1 S2}` (L489–514): `exists_subset_card_eq_and_inter_ne`.
- Theorem (L518–567): `zeroBlockingNumber_generalizedJohnsonGraph_eq_add_two_of_le`.
- Theorem (L571–603): `zeroBlockingNumber_generalizedJohnsonGraph_eq_sub_add_two_of_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02125

open SimpleGraph Finset Function

/-! ### 1. Finite-Subset and Counting Helpers -/

section Helpers

private lemma exists_subset_superset_card_eq {α : Type*} {S U : Finset α}
    {r : ℕ} (hSU : S ⊆ U) (hSr : S.card ≤ r) (hrU : r ≤ U.card) :
    ∃ T : Finset α, S ⊆ T ∧ T ⊆ U ∧ T.card = r := by
  classical
  have hcard : (U \ S).card + S.card = U.card := Finset.card_sdiff_add_card_eq_card hSU
  obtain ⟨R, hRU, hRcard⟩ := (U \ S).exists_subset_card_eq (by omega : r - S.card ≤ (U \ S).card)
  refine ⟨S ∪ R, Finset.subset_union_left, Finset.union_subset hSU (hRU.trans sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hRU), hRcard]
  omega

private lemma exists_sdiff_of_ne {n k : ℕ} {A B : {s : Finset (Fin n) // s.card = k}}
    (hne : A ≠ B) : ∃ x, x ∈ A.1 \ B.1 := by
  have hne1 : A.1 ≠ B.1 := fun h ↦ hne (Subtype.ext h)
  by_contra h
  push Not at h
  exact hne1 (Finset.eq_of_subset_of_card_le
    (fun z hz ↦ by_contra fun hzB ↦ h z (mem_sdiff.mpr ⟨hz, hzB⟩)) (by rw [A.2, B.2]))

private lemma inter_image_of_pairwiseDisjoint {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {S : ι → Finset α} (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    {I' : Finset ι} {f : ι → α} (hf : ∀ j ∈ I', f j ∈ S j) (i : ι) :
    (I'.image f ∩ S i).card = if i ∈ I' then 1 else 0 := by
  by_cases hi : i ∈ I'
  · have heq : I'.image f ∩ S i = {f i} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨j, hj, rfl⟩, hzi⟩
        have hij : j = i := by_contra fun hne ↦
          Finset.disjoint_left.mp (hdisj hne) (hf j hj) hzi
        subst hij; rfl
      · rintro rfl; exact ⟨⟨i, hi, rfl⟩, hf i hi⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, heq, Finset.card_singleton]
  · have heq : I'.image f ∩ S i = ∅ := by
      ext z; simp only [Finset.mem_inter, Finset.mem_image, Finset.notMem_empty, iff_false]
      rintro ⟨⟨j, hj, rfl⟩, hzi⟩
      exact Finset.disjoint_left.mp (hdisj fun h ↦ by subst h; exact hi hj) (hf j hj) hzi
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, heq, Finset.card_empty]

private lemma card_singleton_inter_of_mem {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {S : ι → Finset α} (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    {e : α} {i₀ : ι} (he : e ∈ S i₀) (i : ι) :
    ({e} ∩ S i).card = if i = i₀ then 1 else 0 := by
  by_cases hi : i = i₀
  · subst hi; simp [he]
  · have hne : e ∉ S i := fun h ↦ Finset.disjoint_left.mp (hdisj hi) h he
    simp [hi, hne]

private lemma card_union_inter_of_disjoint {α : Type*} [DecidableEq α] {A B S : Finset α}
    (h : Disjoint A B) : ((A ∪ B) ∩ S).card = (A ∩ S).card + (B ∩ S).card := by
  rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
    (h.mono Finset.inter_subset_left Finset.inter_subset_left)]

private lemma card_image_of_pairwiseDisjoint {α ι : Type*} [DecidableEq α]
    {S : ι → Finset α} (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    {I' : Finset ι} {f : ι → α} (hf : ∀ j ∈ I', f j ∈ S j) :
    (I'.image f).card = I'.card := by
  refine Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq ↦ ?_
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj hne) (hf j₁ hj₁) (heq ▸ hf j₂ hj₂)

private lemma card_sdiff_union_inter_eq {α : Type*} [DecidableEq α]
    {S₀ Add Rem Si : Finset α} (hRem : Rem ⊆ S₀) (hdisj : Disjoint S₀ Add) :
    (((S₀ \ Rem) ∪ Add) ∩ Si).card =
      (S₀ ∩ Si).card - (Rem ∩ Si).card + (Add ∩ Si).card := by
  have heq : ((S₀ \ Rem) ∪ Add) ∩ Si = ((S₀ ∩ Si) \ (Rem ∩ Si)) ∪ (Add ∩ Si) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hdisj' : Disjoint ((S₀ ∩ Si) \ (Rem ∩ Si)) (Add ∩ Si) :=
    hdisj.mono (sdiff_subset.trans Finset.inter_subset_left) Finset.inter_subset_left
  have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_inter_right (u := Si) hRem)
  rw [heq, Finset.card_union_of_disjoint hdisj']
  omega

private lemma minZeroBlockingSet_finset {n k a : ℕ} (hk : k ≤ n) :
    ∃ W : Finset {s : Finset (Fin n) // s.card = k},
      (generalizedJohnsonGraph (Fin n) k a).IsMinimumZeroBlockingSet (W : Set _) ∧
      W.card = (generalizedJohnsonGraph (Fin n) k a).zeroBlockingNumber := by
  have _ : Nonempty {s : Finset (Fin n) // s.card = k} := by
    obtain ⟨s, -, hs⟩ := (Finset.univ : Finset (Fin n)).exists_subset_card_eq (by simpa using hk)
    exact ⟨⟨s, hs⟩⟩
  obtain ⟨Wset, hW_min⟩ := (generalizedJohnsonGraph (Fin n) k a).exists_isMinimumZeroBlockingSet
  let W : Finset {s : Finset (Fin n) // s.card = k} := (Set.toFinite Wset).toFinset
  have hW_coe : (W : Set {s : Finset (Fin n) // s.card = k}) = Wset :=
    (Set.toFinite Wset).coe_toFinset
  exact ⟨W, by rwa [hW_coe], by
    rw [← Set.ncard_coe_finset W, hW_coe, (isMinimumZeroBlockingSet_iff_ncard_eq.mp hW_min).2]⟩

private lemma exists_sdiff_hittingSet {n k : ℕ}
    (W : Finset {s : Finset (Fin n) // s.card = k})
    {w₁ : {s : Finset (Fin n) // s.card = k}} (hw₁ : w₁ ∈ W) :
    ∃ H : Finset (Fin n), H ⊆ w₁.1 ∧ H.card ≤ W.card - 1 ∧
      ∀ w ∈ W.erase w₁, ∃ x ∈ H, x ∉ w.1 := by
  classical
  let f : {w // w ∈ W.erase w₁} → Fin n := fun w ↦
    (exists_sdiff_of_ne (Finset.mem_erase.mp w.2).1.symm).choose
  have hf : ∀ w : {w // w ∈ W.erase w₁}, f w ∈ w₁.1 \ w.1.1 := fun w ↦
    (exists_sdiff_of_ne (Finset.mem_erase.mp w.2).1.symm).choose_spec
  refine ⟨(W.erase w₁).attach.image f, Finset.image_subset_iff.mpr fun w _ ↦
    (Finset.mem_sdiff.mp (hf w)).1, ?_, fun w hw ↦ ⟨f ⟨w, hw⟩,
    Finset.mem_image_of_mem f (Finset.mem_attach _ _), (Finset.mem_sdiff.mp (hf ⟨w, hw⟩)).2⟩⟩
  exact Finset.card_image_le.trans_eq (by rw [Finset.card_attach, Finset.card_erase_of_mem hw₁])

end Helpers

/-! ### 2. Intersection-Avoidance Lemma -/

section IntersectionAvoidance

/-- **Intersection-avoidance lemma**: given pairwise disjoint finite sets
`S i` with `3 ≤ (S i₁).card`, `2 ≤ (S i₂).card` (`i₁ ≠ i₂`), positive targets `a i ≥ 1`, and
`2 ≤ t ≤ (∑ i, (S i).card) - Fintype.card ι - 1`, there exists `T ⊆ ⋃ i, S i` of cardinality `t`
such that `(T ∩ S i).card ≠ a i` for all `i`. -/
theorem exists_subset_card_eq_and_inter_ne {α ι : Type*} [DecidableEq α] [Fintype ι]
    {S : ι → Finset α} (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    {i₁ i₂ : ι} (hi₁₂ : i₁ ≠ i₂) (hS₁ : 3 ≤ (S i₁).card) (hS₂ : 2 ≤ (S i₂).card)
    (a : ι → ℕ) (ha : ∀ i, 1 ≤ a i) {t : ℕ} (ht1 : 2 ≤ t)
    (ht2 : t ≤ (∑ i : ι, (S i).card) - Fintype.card ι - 1) :
    ∃ T ⊆ Finset.univ.biUnion S,
      T.card = t ∧ ∀ i : ι, (T ∩ S i).card ≠ a i := by
  classical
  have hne₁ : (S i₁).Nonempty := Finset.card_pos.mp (by omega)
  have hne₂ : (S i₂).Nonempty := Finset.card_pos.mp (by omega)
  let d₀ : α := hne₁.choose
  let x : ι → α := fun i ↦ if h : (S i).Nonempty then h.choose else d₀
  have hx_mem : ∀ i, (S i).Nonempty → x i ∈ S i := fun i h ↦ by
    simp only [x, h, ↓reduceDIte]; exact h.choose_spec
  let S' : ι → Finset α := fun i ↦ if (S i).Nonempty then (S i).erase (x i) else ∅
  have hS'_sub : ∀ i, S' i ⊆ S i := fun i ↦ by
    by_cases h : (S i).Nonempty
    · simp only [S', h, ↓reduceIte]; exact Finset.erase_subset _ _
    · simp only [S', h, ↓reduceIte]; exact Finset.empty_subset _
  have hS'_card : ∀ i, (S i).card ≤ (S' i).card + 1 := fun i ↦ by
    by_cases h : (S i).Nonempty
    · simp only [S', h, ↓reduceIte, Finset.card_erase_of_mem (hx_mem i h)]
      have hpos : 0 < (S i).card := Finset.card_pos.mpr h; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]; omega
  have hS'_disj : Pairwise fun i j ↦ Disjoint (S' i) (S' j) :=
    fun i j hij ↦ (hdisj hij).mono (hS'_sub i) (hS'_sub j)
  have hS'₁_card : 2 ≤ (S' i₁).card := by
    simp only [S', hne₁, ↓reduceIte, Finset.card_erase_of_mem (hx_mem i₁ hne₁)]; omega
  have hS'₂_card : 1 ≤ (S' i₂).card := by
    simp only [S', hne₂, ↓reduceIte, Finset.card_erase_of_mem (hx_mem i₂ hne₂)]; omega
  obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < (S' i₁).card)
  have hy₁_S₁ : y₁ ∈ S i₁ := hS'_sub i₁ hy₁
  have hy₁_ne_x₁ : y₁ ≠ x i₁ := by
    simp only [S', hne₁, ↓reduceIte, Finset.mem_erase] at hy₁; exact hy₁.1
  let U₀ : Finset α := (Finset.univ.biUnion S').erase y₁
  have hy₁_bi : y₁ ∈ Finset.univ.biUnion S' :=
    Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ _, hy₁⟩
  have hU₀_card : t ≤ U₀.card := by
    have hbi_card : (Finset.univ.biUnion S').card = ∑ i : ι, (S' i).card :=
      Finset.card_biUnion fun i _ j _ hij ↦ hS'_disj hij
    have hsum_le : ∑ i : ι, (S i).card ≤ (∑ i : ι, (S' i).card) + Fintype.card ι := by
      calc ∑ i : ι, (S i).card
          ≤ ∑ i : ι, ((S' i).card + 1) := Finset.sum_le_sum fun i _ ↦ hS'_card i
        _ = (∑ i : ι, (S' i).card) + Fintype.card ι := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    rw [Finset.card_erase_of_mem hy₁_bi, hbi_card]; omega
  obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hy₁]; omega : 0 < ((S' i₁).erase y₁).card)
  obtain ⟨z₂, hz₂⟩ := Finset.card_pos.mp hS'₂_card
  have hz₁_S' : z₁ ∈ S' i₁ := Finset.erase_subset _ _ hz₁
  have hz₁_U₀ : z₁ ∈ U₀ := Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hz₁).1, Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ _, hz₁_S'⟩⟩
  have hz₂_U₀ : z₂ ∈ U₀ := Finset.mem_erase.mpr
    ⟨fun h ↦ Finset.disjoint_left.mp (hdisj hi₁₂.symm) (hS'_sub i₂ hz₂) (h ▸ hy₁_S₁),
      Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ _, hz₂⟩⟩
  have hz₁₂ : z₁ ≠ z₂ := fun h ↦
    Finset.disjoint_left.mp (hdisj hi₁₂) (hS'_sub i₁ hz₁_S') (h ▸ hS'_sub i₂ hz₂)
  obtain ⟨S₀, hpair_S₀, hS₀_U₀, hS₀_card⟩ := exists_subset_superset_card_eq
    (S := {z₁, z₂}) (U := U₀) (r := t)
    (Finset.insert_subset_iff.mpr ⟨hz₁_U₀, Finset.singleton_subset_iff.mpr hz₂_U₀⟩)
    (by rw [Finset.card_pair hz₁₂]; exact ht1) hU₀_card
  have hS₀_bi : S₀ ⊆ Finset.univ.biUnion S := fun u hu ↦
    let ⟨i, _, hui⟩ := Finset.mem_biUnion.mp (Finset.erase_subset _ _ (hS₀_U₀ hu))
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hS'_sub i hui⟩
  have hx_not_S₀ : ∀ i, (S i).Nonempty → x i ∉ S₀ := fun i hi hxi ↦ by
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (Finset.erase_subset _ _ (hS₀_U₀ hxi))
    have hij : j = i := by_contra fun hne ↦
      Finset.disjoint_left.mp (hdisj hne) (hS'_sub j hxj) (hx_mem i hi)
    subst hij; simp only [S', hi, ↓reduceIte, Finset.mem_erase] at hxj; exact hxj.1 rfl
  have hy₁_not_S₀ : y₁ ∉ S₀ := fun h ↦ (Finset.mem_erase.mp (hS₀_U₀ h)).1 rfl
  let I : Finset ι := Finset.univ.filter fun i ↦ (S₀ ∩ S i).card = a i
  have hI_ne : ∀ i ∈ I, (S i).Nonempty := fun i hi ↦ by
    have hcard : (S₀ ∩ S i).card = a i := (Finset.mem_filter.mp hi).2
    have hpos : 0 < (S₀ ∩ S i).card := by have := ha i; omega
    exact (Finset.card_pos.mp hpos).mono Finset.inter_subset_right
  let w : ι → α := fun i ↦ if h : (S₀ ∩ S i).Nonempty then h.choose else d₀
  have hw_mem : ∀ i ∈ I, w i ∈ S₀ ∩ S i := fun i hi ↦ by
    have hcard : (S₀ ∩ S i).card = a i := (Finset.mem_filter.mp hi).2
    have hne : (S₀ ∩ S i).Nonempty := Finset.card_pos.mp (by have := ha i; omega)
    simp only [w, hne, ↓reduceDIte]; exact hne.choose_spec
  have check_swap : ∀ (Ip : Finset ι) (AddE RemE : Finset α) (i₀ : ι) (a₀ r₀ : ℕ),
      Ip ⊆ I → a₀ + Ip.card = r₀ + (I \ Ip).card →
      AddE ⊆ Finset.univ.biUnion S → Disjoint S₀ AddE → Disjoint AddE (Ip.image x) →
      AddE.card = a₀ → (∀ i, (AddE ∩ S i).card = if i = i₀ then a₀ else 0) →
      RemE ⊆ S₀ → Disjoint RemE ((I \ Ip).image w) →
      RemE.card = r₀ → (∀ i, (RemE ∩ S i).card = if i = i₀ then r₀ else 0) →
      ((S₀ ∩ S i₀).card - (r₀ + if i₀ ∈ I \ Ip then 1 else 0) +
        (a₀ + if i₀ ∈ Ip then 1 else 0) ≠ a i₀) →
      ∃ T ⊆ Finset.univ.biUnion S, T.card = t ∧ ∀ i : ι, (T ∩ S i).card ≠ a i := by
    intro Ip AddE RemE i₀ a₀ r₀ hIp_sub hbal hAE_bi hAE_S₀ hAE_img hAE_c hAE_i
      hRE_S₀ hRE_img hRE_c hRE_i hi₀_ne
    let Im := I \ Ip
    have hxp : ∀ j ∈ Ip, x j ∈ S j := fun j hj ↦ hx_mem j (hI_ne j (hIp_sub hj))
    have hwm : ∀ j ∈ Im, w j ∈ S j :=
      fun j hj ↦ (Finset.mem_inter.mp (hw_mem j (sdiff_subset hj))).2
    let Add := AddE ∪ Ip.image x
    let Rem := RemE ∪ Im.image w
    have hAdd_bi : Add ⊆ Finset.univ.biUnion S := Finset.union_subset hAE_bi
      (Finset.image_subset_iff.mpr fun j hj ↦
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxp j hj⟩)
    have hRem_S₀ : Rem ⊆ S₀ := Finset.union_subset hRE_S₀
      (Finset.image_subset_iff.mpr fun j hj ↦
        (Finset.mem_inter.mp (hw_mem j (sdiff_subset hj))).1)
    have hdisj_SA : Disjoint S₀ Add := by
      change Disjoint S₀ (AddE ∪ Ip.image x)
      refine Finset.disjoint_union_right.mpr ⟨hAE_S₀, Finset.disjoint_right.mpr fun z hz hzx ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      exact hx_not_S₀ j (hI_ne j (hIp_sub hj)) hzx
    have hcard_eq : Add.card = Rem.card := by
      rw [Finset.card_union_of_disjoint hAE_img, Finset.card_union_of_disjoint hRE_img,
        hAE_c, hRE_c, card_image_of_pairwiseDisjoint hdisj hxp,
        card_image_of_pairwiseDisjoint hdisj hwm]; exact hbal
    refine ⟨(S₀ \ Rem) ∪ Add, Finset.union_subset (sdiff_subset.trans hS₀_bi) hAdd_bi, ?_, ?_⟩
    · have hsdiff := Finset.card_sdiff_add_card_eq_card hRem_S₀
      rw [Finset.card_union_of_disjoint (hdisj_SA.mono_left sdiff_subset)]; omega
    · intro i
      rw [card_sdiff_union_inter_eq hRem_S₀ hdisj_SA,
        card_union_inter_of_disjoint hRE_img, card_union_inter_of_disjoint hAE_img,
        hRE_i i, hAE_i i, inter_image_of_pairwiseDisjoint hdisj hwm i,
        inter_image_of_pairwiseDisjoint hdisj hxp i]
      by_cases hii₀ : i = i₀
      · subst i; simpa [Im] using hi₀_ne
      · simp only [hii₀, ↓reduceIte, zero_add]
        by_cases hi : i ∈ I
        · have hS₀_a : (S₀ ∩ S i).card = a i := (Finset.mem_filter.mp hi).2
          have hpos : 1 ≤ a i := ha i
          by_cases hip : i ∈ Ip
          · have him : i ∉ Im := fun h ↦ (Finset.mem_sdiff.mp h).2 hip
            simp [hip, him, hS₀_a]
          · have him : i ∈ Im := Finset.mem_sdiff.mpr ⟨hi, hip⟩
            simp only [hip, ↓reduceIte, him, hS₀_a]; omega
        · have hip : i ∉ Ip := fun h ↦ hi (hIp_sub h)
          have him : i ∉ Im := fun h ↦ hi (sdiff_subset h)
          have hne_a : (S₀ ∩ S i).card ≠ a i := by simpa [I] using hi
          simp [hip, him, hne_a]
  rcases Nat.even_or_odd I.card with ⟨s, hs⟩ | ⟨s, hs⟩
  · obtain ⟨Ip, hIp_sub, hIp_card⟩ := I.exists_subset_card_eq (by omega : s ≤ I.card)
    have hIm_card : (I \ Ip).card = s := by
      have := Finset.card_sdiff_add_card_eq_card hIp_sub; omega
    refine check_swap Ip ∅ ∅ i₁ 0 0 hIp_sub (by omega) (Finset.empty_subset _)
      (Finset.disjoint_empty_right _) (Finset.disjoint_empty_left _) rfl (fun _ ↦ by simp)
      (Finset.empty_subset _) (Finset.disjoint_empty_left _) rfl (fun _ ↦ by simp) ?_
    by_cases hi₁ : i₁ ∈ I
    · have ha₁ : (S₀ ∩ S i₁).card = a i₁ := (Finset.mem_filter.mp hi₁).2
      have hpos : 1 ≤ a i₁ := ha i₁
      by_cases hip : i₁ ∈ Ip
      · have him : i₁ ∉ I \ Ip := fun h ↦ (Finset.mem_sdiff.mp h).2 hip
        simp [hip, him, ha₁]
      · have him : i₁ ∈ I \ Ip := Finset.mem_sdiff.mpr ⟨hi₁, hip⟩
        simp only [hip, ↓reduceIte, him, ha₁]; omega
    · have hne₁' : (S₀ ∩ S i₁).card ≠ a i₁ := by simpa [I] using hi₁
      have hip : i₁ ∉ Ip := fun h ↦ hi₁ (hIp_sub h)
      have him : i₁ ∉ I \ Ip := fun h ↦ hi₁ (sdiff_subset h)
      simp [hip, him, hne₁']
  · by_cases hboth : i₁ ∈ I ∧ i₂ ∈ I
    · have hs_pos : 1 ≤ s := by
        have hle := Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨hboth.1, Finset.singleton_subset_iff.mpr hboth.2⟩)
        rw [Finset.card_pair hi₁₂] at hle; omega
      obtain ⟨Ip', hIp'_sub, hIp'_card⟩ := (I.erase i₁).exists_subset_card_eq
        (by rw [Finset.card_erase_of_mem hboth.1]; omega : s - 1 ≤ (I.erase i₁).card)
      let Ip : Finset ι := insert i₁ Ip'
      have hIp_sub : Ip ⊆ I :=
        Finset.insert_subset_iff.mpr ⟨hboth.1, hIp'_sub.trans (Finset.erase_subset _ _)⟩
      have hIp_card : Ip.card = s := by
        rw [Finset.card_insert_of_notMem fun h ↦ (Finset.mem_erase.mp (hIp'_sub h)).1 rfl,
          hIp'_card]; omega
      have hIm_card : (I \ Ip).card = s + 1 := by
        have := Finset.card_sdiff_add_card_eq_card hIp_sub; omega
      have hy₁_disj : Disjoint {y₁} (Ip.image x) := Finset.disjoint_singleton_left.mpr fun hy ↦ by
        obtain ⟨j, hj, hjy⟩ := Finset.mem_image.mp hy
        by_cases hji : j = i₁
        · subst hji; exact hy₁_ne_x₁ hjy.symm
        · exact Finset.disjoint_left.mp (hdisj hji)
            (hx_mem j (hI_ne j (hIp_sub hj))) (hjy.symm ▸ hy₁_S₁)
      have ha₁ : (S₀ ∩ S i₁).card = a i₁ := (Finset.mem_filter.mp hboth.1).2
      have hip : i₁ ∈ Ip := Finset.mem_insert_self _ _
      have him : i₁ ∉ I \ Ip := fun h ↦ (Finset.mem_sdiff.mp h).2 hip
      exact check_swap Ip {y₁} ∅ i₁ 1 0 hIp_sub (by omega)
        (Finset.singleton_subset_iff.mpr (Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ _, hy₁_S₁⟩))
        (Finset.disjoint_singleton_right.mpr hy₁_not_S₀) hy₁_disj (Finset.card_singleton _)
        (card_singleton_inter_of_mem hdisj hy₁_S₁) (Finset.empty_subset _)
        (Finset.disjoint_empty_left _) rfl (fun _ ↦ by simp) (by simp [ha₁, hip, him])
    · obtain ⟨i₀, hi₀_not_I, hne_i₀, z₀, hz₀_inter⟩ :
          ∃ i₀, i₀ ∉ I ∧ (S i₀).Nonempty ∧ (S₀ ∩ S i₀).Nonempty := by
        rw [not_and_or] at hboth
        rcases hboth with h₁ | h₂
        · exact ⟨i₁, h₁, hne₁, z₁, Finset.mem_inter.mpr
            ⟨hpair_S₀ (Finset.mem_insert_self _ _), hS'_sub i₁ hz₁_S'⟩⟩
        · exact ⟨i₂, h₂, hne₂, z₂, Finset.mem_inter.mpr
            ⟨hpair_S₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hS'_sub i₂ hz₂⟩⟩
      have hz₀_S₀ : z₀ ∈ S₀ := (Finset.mem_inter.mp hz₀_inter).1
      have hz₀_Si₀ : z₀ ∈ S i₀ := (Finset.mem_inter.mp hz₀_inter).2
      by_cases hplus : (S₀ ∩ S i₀).card + 1 ≠ a i₀
      · obtain ⟨Ip, hIp_sub, hIp_card⟩ := I.exists_subset_card_eq (by omega : s ≤ I.card)
        have hIm_card : (I \ Ip).card = s + 1 := by
          have := Finset.card_sdiff_add_card_eq_card hIp_sub; omega
        have hx₀_disj : Disjoint {x i₀} (Ip.image x) :=
          Finset.disjoint_singleton_left.mpr fun h ↦ by
            obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp h
            have hji : j ≠ i₀ := fun heq ↦ hi₀_not_I (heq ▸ hIp_sub hj)
            exact Finset.disjoint_left.mp (hdisj hji)
              (hx_mem j (hI_ne j (hIp_sub hj))) (hjx.symm ▸ hx_mem i₀ hne_i₀)
        have hip : i₀ ∉ Ip := fun h ↦ hi₀_not_I (hIp_sub h)
        have him : i₀ ∉ I \ Ip := fun h ↦ hi₀_not_I (sdiff_subset h)
        exact check_swap Ip {x i₀} ∅ i₀ 1 0 hIp_sub (by omega)
          (Finset.singleton_subset_iff.mpr
            (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, hx_mem i₀ hne_i₀⟩))
          (Finset.disjoint_singleton_right.mpr (hx_not_S₀ i₀ hne_i₀)) hx₀_disj
          (Finset.card_singleton _) (card_singleton_inter_of_mem hdisj (hx_mem i₀ hne_i₀))
          (Finset.empty_subset _) (Finset.disjoint_empty_left _) rfl (fun _ ↦ by simp)
          (by simp [hip, him, hplus])
      · have hminus : (S₀ ∩ S i₀).card - 1 ≠ a i₀ := by
          have hpos : 1 ≤ (S₀ ∩ S i₀).card := Finset.card_pos.mpr ⟨z₀, hz₀_inter⟩; omega
        obtain ⟨Ip, hIp_sub, hIp_card⟩ := I.exists_subset_card_eq (by omega : s + 1 ≤ I.card)
        have hIm_card : (I \ Ip).card = s := by
          have := Finset.card_sdiff_add_card_eq_card hIp_sub; omega
        have hz₀_disj : Disjoint {z₀} ((I \ Ip).image w) :=
          Finset.disjoint_singleton_left.mpr fun h ↦ by
            obtain ⟨j, hj, hjw⟩ := Finset.mem_image.mp h
            have hji : j ≠ i₀ := fun heq ↦ hi₀_not_I (heq ▸ sdiff_subset hj)
            exact Finset.disjoint_left.mp (hdisj hji)
              (Finset.mem_inter.mp (hw_mem j (sdiff_subset hj))).2 (hjw.symm ▸ hz₀_Si₀)
        have hip : i₀ ∉ Ip := fun h ↦ hi₀_not_I (hIp_sub h)
        have him : i₀ ∉ I \ Ip := fun h ↦ hi₀_not_I (sdiff_subset h)
        exact check_swap Ip ∅ {z₀} i₀ 0 1 hIp_sub (by omega) (Finset.empty_subset _)
          (Finset.disjoint_empty_right _) (Finset.disjoint_empty_left _) rfl (fun _ ↦ by simp)
          (Finset.singleton_subset_iff.mpr hz₀_S₀) hz₀_disj (Finset.card_singleton _)
          (card_singleton_inter_of_mem hdisj hz₀_Si₀) (by simp [hip, him, hminus])

end IntersectionAvoidance

/-! ### 3. Exact Value for `a ≥ k / 2` -/

section LargeIntersection

private lemma two_mul_card_biUnion_le_sum_add_sum_unique {α ι : Type*} [DecidableEq α]
    [DecidableEq ι] (I : Finset ι) (W' : ι → Finset α) :
    2 * (I.biUnion W').card ≤
      (∑ i ∈ I, (W' i).card) + ∑ i ∈ I, (W' i \ (I.erase i).biUnion W').card := by
  let B : Finset α := I.biUnion W'
  let D : ι → Finset α := fun i ↦ W' i \ (I.erase i).biUnion W'
  have sum_card (F : ι → Finset α) (hF : ∀ i ∈ I, F i ⊆ B) :
      ∑ i ∈ I, (F i).card = ∑ x ∈ B, (I.filter fun i ↦ x ∈ F i).card := by
    have h1 (i : ι) (hi : i ∈ I) : (F i).card = ∑ x ∈ B, if x ∈ F i then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      refine Finset.sum_bij (fun x _ ↦ x) (fun x hx ↦ Finset.mem_filter.mpr ⟨hF i hi hx, hx⟩)
        (fun _ _ _ _ h ↦ h) (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩) fun _ _ ↦ rfl
    calc ∑ i ∈ I, (F i).card
        = ∑ i ∈ I, ∑ x ∈ B, (if x ∈ F i then 1 else 0) := Finset.sum_congr rfl h1
      _ = ∑ x ∈ B, ∑ i ∈ I, (if x ∈ F i then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ B, (I.filter fun i ↦ x ∈ F i).card :=
          Finset.sum_congr rfl fun x _ ↦ (Finset.card_filter _ _).symm
  rw [sum_card W' fun i hi ↦ Finset.subset_biUnion_of_mem W' hi,
    sum_card D fun i hi ↦ sdiff_subset.trans (Finset.subset_biUnion_of_mem W' hi),
    ← Finset.sum_add_distrib, show 2 * B.card = ∑ _x ∈ B, 2 by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
  have hSx_pos : 1 ≤ (I.filter fun j ↦ x ∈ W' j).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hxi⟩⟩
  rcases eq_or_lt_of_le hSx_pos with h1 | _
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1.symm
    have hi₀_mem : i₀ ∈ I.filter fun j ↦ x ∈ W' j := hi₀ ▸ Finset.mem_singleton_self i₀
    have hx_not_other : x ∉ (I.erase i₀).biUnion W' := fun hx_other ↦ by
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx_other
      have hj_mem : j ∈ I.filter fun k ↦ x ∈ W' k :=
        Finset.mem_filter.mpr ⟨Finset.erase_subset _ _ hj, hxj⟩
      rw [hi₀, Finset.mem_singleton] at hj_mem
      exact (Finset.mem_erase.mp hj).1 hj_mem
    have hD_pos : 1 ≤ (I.filter fun j ↦ x ∈ D j).card := Finset.card_pos.mpr ⟨i₀,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi₀_mem).1,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hi₀_mem).2, hx_not_other⟩⟩⟩
    omega
  · omega

/-- **Exact value for `a ≥ k / 2`**: if `a + 2 ≤ k ≤ 2 * a` and
`(a + 5 / 2) * (k - a + 2) - 6 ≤ n`, then `B(J(n, k, a)) = a + 2`. -/
theorem zeroBlockingNumber_generalizedJohnsonGraph_eq_add_two_of_le {n k a : ℕ}
    (hk : a + 2 ≤ k) (hka : k ≤ 2 * a)
    (hn : ((a : ℚ) + 5 / 2) * ((k - a + 2 : ℕ) : ℚ) - 6 ≤ (n : ℚ)) :
    (generalizedJohnsonGraph (Fin n) k a).zeroBlockingNumber = a + 2 := by
  let d : ℕ := k - a
  have hka_eq : k = a + d := by omega
  have ha2 : 2 ≤ a := by omega
  have hn_nat : (2 * a + 5) * (d + 2) ≤ 2 * n + 12 := by
    have hn' : ((a : ℚ) + 5 / 2) * ((d : ℚ) + 2) - 6 ≤ (n : ℚ) := by
      have hdq : ((k - a + 2 : ℕ) : ℚ) = (d : ℚ) + 2 := by
        rw [show k - a = d from rfl]; push_cast; rfl
      rw [← hdq]; exact hn
    exact_mod_cast (show (((2 * a + 5) * (d + 2) : ℕ) : ℚ) ≤ ((2 * n + 12 : ℕ) : ℚ) by
      push_cast; linarith)
  have h2k_lt_n : 2 * k < n := by
    have h1 : 4 * d ≤ 2 * a * d := by nlinarith
    have hexp : (2 * a + 5) * (d + 2) = 2 * a * d + 4 * a + 5 * d + 10 := by ring
    omega
  have hsum_ineq : 2 * d * a + a + k ≤ 2 * (n - (k + d - 1)) := by
    have hmul : (2 * a + 5) * (d + 2) = 2 * d * a + a + k + 2 * (k + d - 1) + 12 := by
      rw [hka_eq]; zify [show 1 ≤ a + d + d by omega]; ring
    omega
  have hub : (generalizedJohnsonGraph (Fin n) k a).zeroBlockingNumber ≤ a + 2 := by
    have hle := zeroBlockingNumber_generalizedJohnsonGraph_le_max_add_two
      (n := n) (k := k) (a := a) (by omega) (by omega) (by omega)
    rwa [max_eq_left (by omega : k - a ≤ a)] at hle
  refine le_antisymm hub (by_contra fun hlt ↦ ?_)
  push Not at hlt
  let G := generalizedJohnsonGraph (Fin n) k a
  have hlt' : (generalizedJohnsonGraph (Fin n) k a).zeroBlockingNumber < a + 2 := hlt
  have hm3 : 3 ≤ (generalizedJohnsonGraph (Fin n) k a).zeroBlockingNumber :=
    three_le_zeroBlockingNumber_generalizedJohnsonGraph (by omega) (by omega) (by omega)
      (by intro h; have := (Prod.ext_iff.mp h).1; omega)
      (by rintro ⟨h1, _⟩; omega) (by rintro ⟨h1, _⟩; omega)
  obtain ⟨W, hW_min, hW_card⟩ := minZeroBlockingSet_finset (a := a) (by omega : k ≤ n)
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  obtain ⟨H, hH_sub, hH_le, hH_hit⟩ := exists_sdiff_hittingSet W hw₁
  obtain ⟨X, hH_X, hX_sub, hX_card⟩ := exists_subset_superset_card_eq
    hH_sub (by omega : H.card ≤ a) (by rw [w₁.2]; omega)
  have hXw_lt : ∀ w ∈ W.erase w₁, (w.1 ∩ X).card ≤ a - 1 := fun w hw ↦ by
    obtain ⟨x, hxH, hxw⟩ := hH_hit w hw
    have hsub : w.1 ∩ X ⊆ X.erase x := fun z hz ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ hxw (h ▸ (Finset.mem_inter.mp hz).1), (Finset.mem_inter.mp hz).2⟩
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (hH_X hxH), hX_card] at hle
  let I : Finset {s : Finset (Fin n) // s.card = k} :=
    (W.erase w₁).filter fun w ↦ (w.1 \ w₁.1).card ≤ 2 * d
  let U : Finset (Fin n) := Finset.univ \ (w₁.1 ∪ I.biUnion fun w ↦ w.1)
  have force_wⱼ : ∀ (Y : Finset (Fin n)), Y.card = d → Disjoint Y w₁.1 →
      ∃ wⱼ ∈ I, (wⱼ.1 ∩ X).card + (Y ∩ wⱼ.1).card = a := by
    intro Y hY_card hY_disj_w₁
    have hXY_disj : Disjoint X Y := hY_disj_w₁.symm.mono_left hX_sub
    let v : {s : Finset (Fin n) // s.card = k} := ⟨X ∪ Y, by
      rw [Finset.card_union_of_disjoint hXY_disj, hX_card, hY_card]; omega⟩
    have hv_w₁ : v.1 ∩ w₁.1 = X := by
      ext z; simp only [v, Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hz, hzw₁⟩ ↦ hz.elim id fun hzY ↦
          absurd hzw₁ (Finset.disjoint_left.mp hY_disj_w₁ hzY),
        fun hzX ↦ ⟨Or.inl hzX, hX_sub hzX⟩⟩
    have hv_adj_w₁ : G.Adj v w₁ :=
      (generalizedJohnsonGraph_adj_iff_of_ne (by omega) v w₁).mpr (by rw [hv_w₁, hX_card])
    have hv_not_W : v ∉ W := fun hvW ↦ by
      obtain ⟨x, hxH, hxv⟩ := hH_hit v (Finset.mem_erase.mpr ⟨G.ne_of_adj hv_adj_w₁, hvW⟩)
      exact hxv (Finset.mem_union_left _ (hH_X hxH))
    obtain ⟨wⱼ, hwⱼ_W, hwⱼ_ne, hwⱼ_adj⟩ := hW_min.forall_exists_adj hv_not_W hw₁ hv_adj_w₁
    have hwⱼ_I : wⱼ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwⱼ_ne, hwⱼ_W⟩, by
      simpa [d] using card_sdiff_le_two_mul_of_common_neighbor hwⱼ_adj.symm hv_adj_w₁.symm⟩
    have hcard_a : (v.1 ∩ wⱼ.1).card = a :=
      (generalizedJohnsonGraph_adj_iff_of_ne (by omega) v wⱼ).mp hwⱼ_adj
    rw [show v.1 = X ∪ Y from rfl, card_union_inter_of_disjoint hXY_disj,
      Finset.inter_comm X wⱼ.1] at hcard_a
    exact ⟨wⱼ, hwⱼ_I, hcard_a⟩
  have hU_card : U.card ≤ d - 1 := by
    by_contra hU_ge; push Not at hU_ge
    obtain ⟨Y, hY_sub, hY_card⟩ := U.exists_subset_card_eq (by omega : d ≤ U.card)
    have hY_disj_w₁ : Disjoint Y w₁.1 := Finset.disjoint_left.mpr fun z hzY hzw₁ ↦
      (Finset.mem_sdiff.mp (hY_sub hzY)).2 (Finset.mem_union_left _ hzw₁)
    obtain ⟨wⱼ, hwⱼ_I, hsum⟩ := force_wⱼ Y hY_card hY_disj_w₁
    have hY_disj_wⱼ : Y ∩ wⱼ.1 = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦
      (Finset.mem_sdiff.mp (hY_sub (Finset.mem_inter.mp hz).1)).2
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨wⱼ, hwⱼ_I, (Finset.mem_inter.mp hz).2⟩))
    have hle := hXw_lt wⱼ (Finset.filter_subset _ _ hwⱼ_I)
    rw [hY_disj_wⱼ, Finset.card_empty] at hsum; omega
  let W' : {s : Finset (Fin n) // s.card = k} → Finset (Fin n) := fun w ↦ w.1 \ w₁.1
  let D : {s : Finset (Fin n) // s.card = k} → Finset (Fin n) :=
    fun w ↦ W' w \ (I.erase w).biUnion W'
  have hunion_eq : w₁.1 ∪ I.biUnion (fun w ↦ w.1) = w₁.1 ∪ I.biUnion W' := by
    ext z; simp only [Finset.mem_union, Finset.mem_biUnion, W', Finset.mem_sdiff]
    exact ⟨fun hz ↦ hz.elim Or.inl fun ⟨w, hw, hzw⟩ ↦
        if hzw₁ : z ∈ w₁.1 then Or.inl hzw₁ else Or.inr ⟨w, hw, hzw, hzw₁⟩,
      fun hz ↦ hz.elim Or.inl fun ⟨w, hw, hzw, _⟩ ↦ Or.inr ⟨w, hw, hzw⟩⟩
  have hdisj_w₁_W' : Disjoint w₁.1 (I.biUnion W') := Finset.disjoint_right.mpr fun z hz ↦
    (Finset.mem_sdiff.mp (Finset.mem_biUnion.mp hz).choose_spec.2).2
  have hbiW'_card : n - (k + d - 1) ≤ (I.biUnion W').card := by
    have hcomp := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (w₁.1 ∪ I.biUnion fun w ↦ w.1))
    change U.card + (w₁.1 ∪ I.biUnion fun w ↦ w.1).card = (Finset.univ : Finset (Fin n)).card
      at hcomp
    rw [hunion_eq, Finset.card_union_of_disjoint hdisj_w₁_W', w₁.2,
      Finset.card_univ, Fintype.card_fin] at hcomp; omega
  have hI_le_a : I.card ≤ a := by
    have hle : I.card ≤ (W.erase w₁).card := Finset.card_filter_le _ _
    rw [Finset.card_erase_of_mem hw₁] at hle; omega
  have hsum_W' : ∑ w ∈ I, (W' w).card ≤ 2 * d * a := by
    calc ∑ w ∈ I, (W' w).card ≤ ∑ _w ∈ I, (2 * d) :=
          Finset.sum_le_sum fun w hw ↦ (Finset.mem_filter.mp hw).2
      _ = I.card * (2 * d) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ a * (2 * d) := Nat.mul_le_mul_right _ hI_le_a
      _ = 2 * d * a := by ring
  have hsum_D : a + k ≤ ∑ w ∈ I, (D w).card := by
    have htwo := two_mul_card_biUnion_le_sum_add_sum_unique I W'
    change 2 * (I.biUnion W').card ≤ (∑ w ∈ I, (W' w).card) + ∑ w ∈ I, (D w).card at htwo
    omega
  have hI_ne : I.Nonempty := by
    by_contra hI_empty
    rw [Finset.not_nonempty_iff_eq_empty.mp hI_empty, Finset.sum_empty] at hsum_D; omega
  obtain ⟨wₐ, hwₐ_I, hwₐ_max⟩ := Finset.exists_max_image I (fun w ↦ (D w).card) hI_ne
  have hD_le_k : ∀ w, (D w).card ≤ k := fun w ↦
    (Finset.card_le_card (sdiff_subset.trans sdiff_subset)).trans_eq w.2
  have hD_wₐ : 3 ≤ (D wₐ).card := by
    by_contra hle2; push Not at hle2
    have hsum2 : ∑ w ∈ I, (D w).card ≤ 2 * a := by
      calc ∑ w ∈ I, (D w).card ≤ ∑ _w ∈ I, 2 :=
            Finset.sum_le_sum fun w hw ↦ by have := hwₐ_max w hw; omega
        _ = I.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ a * 2 := Nat.mul_le_mul_right 2 hI_le_a
        _ = 2 * a := Nat.mul_comm _ _
    omega
  have hex_wᵦ : ∃ wᵦ ∈ I.erase wₐ, 2 ≤ (D wᵦ).card := by
    by_contra hnone; push Not at hnone
    have hsum1 : ∑ w ∈ I, (D w).card ≤ k + (a - 1) := by
      rw [← Finset.add_sum_erase I (fun w ↦ (D w).card) hwₐ_I]
      have hsum_er : ∑ w ∈ I.erase wₐ, (D w).card ≤ I.card - 1 := by
        calc ∑ w ∈ I.erase wₐ, (D w).card ≤ ∑ _w ∈ I.erase wₐ, 1 :=
              Finset.sum_le_sum fun w hw ↦ by have := hnone w hw; omega
          _ = I.card - 1 := by simp [Finset.card_erase_of_mem hwₐ_I]
      have := hD_le_k wₐ; omega
    omega
  obtain ⟨wᵦ, hwᵦ_er, hD_wᵦ⟩ := hex_wᵦ
  have hD_disj : Pairwise fun u v : {w // w ∈ I} ↦ Disjoint (D u.1) (D v.1) := fun u v huv ↦
    Finset.disjoint_left.mpr fun z hzu hzv ↦ (Finset.mem_sdiff.mp hzv).2
      (Finset.mem_biUnion.mpr ⟨u.1, Finset.mem_erase.mpr ⟨fun h ↦ huv (Subtype.ext h), u.2⟩,
        (Finset.mem_sdiff.mp hzu).1⟩)
  have ht2 : d ≤ (∑ u : {w // w ∈ I}, (D u.1).card) - Fintype.card {w // w ∈ I} - 1 := by
    rw [Finset.sum_coe_sort I (fun w ↦ (D w).card), Fintype.card_coe]; omega
  obtain ⟨S, hS_bi, hS_card, hS_ne⟩ := exists_subset_card_eq_and_inter_ne
    (S := fun u : {w // w ∈ I} ↦ D u.1) hD_disj
    (i₁ := ⟨wₐ, hwₐ_I⟩) (i₂ := ⟨wᵦ, Finset.erase_subset _ _ hwᵦ_er⟩)
    (fun h ↦ (Finset.mem_erase.mp hwᵦ_er).1 (congrArg Subtype.val h).symm)
    hD_wₐ hD_wᵦ (fun u ↦ a - (u.1.1 ∩ X).card)
    (fun u ↦ by have := hXw_lt u.1 (Finset.filter_subset _ _ u.2); omega) (by omega : 2 ≤ d) ht2
  have hS_disj_w₁ : Disjoint S w₁.1 := Finset.disjoint_left.mpr fun z hz hzw₁ ↦ by
    obtain ⟨u, _, hzu⟩ := Finset.mem_biUnion.mp (hS_bi hz)
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzu).1).2 hzw₁
  obtain ⟨wⱼ, hwⱼ_I, hsum⟩ := force_wⱼ S hS_card hS_disj_w₁
  have hS_inter_wⱼ : S ∩ wⱼ.1 = S ∩ D wⱼ := by
    ext z; simp only [Finset.mem_inter]
    refine ⟨fun ⟨hzS, hzwⱼ⟩ ↦ ⟨hzS, ?_⟩,
      fun ⟨hzS, hzD⟩ ↦ ⟨hzS, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzD).1).1⟩⟩
    obtain ⟨u, _, hzu⟩ := Finset.mem_biUnion.mp (hS_bi hzS)
    have hzwⱼ' : z ∈ W' wⱼ := Finset.mem_sdiff.mpr
      ⟨hzwⱼ, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzu).1).2⟩
    have hu_eq : u.1 = wⱼ := by_contra fun hne ↦ (Finset.mem_sdiff.mp hzu).2
      (Finset.mem_biUnion.mpr ⟨wⱼ, Finset.mem_erase.mpr ⟨Ne.symm hne, hwⱼ_I⟩, hzwⱼ'⟩)
    rwa [← hu_eq]
  have hle_X := hXw_lt wⱼ (Finset.filter_subset _ _ hwⱼ_I)
  have hne := hS_ne ⟨wⱼ, hwⱼ_I⟩; dsimp only at hne; rw [hS_inter_wⱼ] at hsum; omega

end LargeIntersection

/-! ### 4. Exact Value for `1 ≤ a < k / 2` -/

section SmallIntersection

private lemma exists_unique_neighbor_of_hittingSet {n k a : ℕ} (hak : a < k)
    {W : Finset {s : Finset (Fin n) // s.card = k}}
    (hW_min : (generalizedJohnsonGraph (Fin n) k a).IsMinimumZeroBlockingSet (W : Set _))
    (hW_le : W.card ≤ k - a + 1) (hnW : (W.biUnion (fun w ↦ w.1)).card + (k - a) ≤ n)
    {w₁ : {s : Finset (Fin n) // s.card = k}} (hw₁ : w₁ ∈ W)
    {H : Finset (Fin n)} (hH_sub : H ⊆ w₁.1)
    (hH_hit : ∀ w ∈ W.erase w₁, ∃ x ∈ H, x ∉ w.1)
    {X₀ : Finset (Fin n)} (hX₀_sub : X₀ ⊆ w₁.1 \ H) (hX₀_card : X₀.card = a) :
    ∃ w₂ ∈ W.erase w₁, w₂.1 ∩ w₁.1 = X₀ ∧
      ∀ w ∈ W, (generalizedJohnsonGraph (Fin n) k a).Adj w₂ w ↔ w = w₁ := by
  let good : Finset (Fin n) → Finset {s : Finset (Fin n) // s.card = k} :=
    fun X ↦ (W.erase w₁).filter fun w ↦ a < (w.1 ∩ X).card
  have augment : ∀ (d : ℕ) (X : Finset (Fin n)),
      (W.erase w₁).card - (good X).card = d →
      X ⊆ W.biUnion (fun w ↦ w.1) → X ∩ w₁.1 = X₀ → X.card ≤ a + (good X).card →
      ∃ X' : Finset (Fin n),
        X' ⊆ W.biUnion (fun w ↦ w.1) ∧ X' ∩ w₁.1 = X₀ ∧
        a ≤ X'.card ∧ X'.card ≤ a + (W.erase w₁).card ∧
        ∀ w ∈ W.erase w₁, (w.1 ∩ X').card ≠ a := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro X hd hX_bi hX_inter hX_card
      by_cases hex : ∃ w ∈ W.erase w₁, (w.1 ∩ X).card = a
      · obtain ⟨w, hw, hw_eq⟩ := hex
        obtain ⟨xw, hxw_H, hxw_not_w⟩ := hH_hit w hw
        have hxw_w₁ : xw ∈ w₁.1 := hH_sub hxw_H
        have hxw_not_X₀ : xw ∉ X₀ := fun h ↦ (Finset.mem_sdiff.mp (hX₀_sub h)).2 hxw_H
        have hxw_not_X : xw ∉ X := fun h ↦ hxw_not_X₀ (hX_inter ▸ Finset.mem_inter.mpr ⟨h, hxw_w₁⟩)
        have hX₀_X : X₀ ⊆ X := hX_inter ▸ Finset.inter_subset_left
        have hsub : w.1 ∩ (w₁.1 ∪ X) ⊆ (w₁.1 \ insert xw X₀) ∪ (w.1 ∩ X) := by
          intro z hz; obtain ⟨hzw, hz_un⟩ := Finset.mem_inter.mp hz
          by_cases hzX : z ∈ X
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzw, hzX⟩)
          · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨(Finset.mem_union.mp hz_un).elim id fun h ↦ absurd h hzX, fun hz_ins ↦ ?_⟩)
            rcases Finset.mem_insert.mp hz_ins with rfl | hzX₀
            · exact hxw_not_w hzw
            · exact hzX (hX₀_X hzX₀)
        have hlt_k : (w.1 ∩ (w₁.1 ∪ X)).card < k := by
          have hsdiff := Finset.card_sdiff_add_card_eq_card
            (Finset.insert_subset_iff.mpr ⟨hxw_w₁, hX₀_sub.trans sdiff_subset⟩)
          have hle1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rw [w₁.2, Finset.card_insert_of_notMem hxw_not_X₀, hX₀_card] at hsdiff; omega
        have hnot_sub : ¬ w.1 ⊆ w₁.1 ∪ X := fun hsub_w ↦ by
          rw [Finset.inter_eq_left.mpr hsub_w, w.2] at hlt_k; omega
        obtain ⟨y, hy_w, hy_not⟩ := Finset.not_subset.mp hnot_sub
        have hy_not_w₁ : y ∉ w₁.1 := fun h ↦ hy_not (Finset.mem_union_left _ h)
        have hy_not_X : y ∉ X := fun h ↦ hy_not (Finset.mem_union_right _ h)
        let X₁ : Finset (Fin n) := insert y X
        have hgood_sub : good X ⊆ good X₁ := fun u hu ↦ by
          obtain ⟨hu_er, hu_lt⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨hu_er, lt_of_lt_of_le hu_lt
            (Finset.card_le_card
              (Finset.inter_subset_inter_left (Finset.subset_insert y X) :
                u.1 ∩ X ⊆ u.1 ∩ X₁))⟩
        have hw_not_good : w ∉ good X := fun h ↦ by have := (Finset.mem_filter.mp h).2; omega
        have hw_good₁ : w ∈ good X₁ := by
          refine Finset.mem_filter.mpr ⟨hw, ?_⟩
          have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr
            ⟨Finset.mem_inter.mpr ⟨hy_w, Finset.mem_insert_self _ _⟩,
              (Finset.inter_subset_inter_left (Finset.subset_insert y X) :
                w.1 ∩ X ⊆ w.1 ∩ X₁)⟩)
          rw [Finset.card_insert_of_notMem fun h ↦ hy_not_X (Finset.mem_inter.mp h).2, hw_eq]
            at hle
          change a + 1 ≤ (w.1 ∩ X₁).card at hle
          omega
        have hgood_lt : (good X).card + 1 ≤ (good X₁).card := by
          have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hw_good₁, hgood_sub⟩)
          rwa [Finset.card_insert_of_notMem hw_not_good] at hle
        have hgood₁_le : (good X₁).card ≤ (W.erase w₁).card := Finset.card_filter_le _ _
        have hX₁_bi : X₁ ⊆ W.biUnion (fun u ↦ u.1) := Finset.insert_subset_iff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨w, Finset.erase_subset _ _ hw, hy_w⟩, hX_bi⟩
        have hX₁_inter : X₁ ∩ w₁.1 = X₀ := by
          rw [← hX_inter]; ext z; simp only [X₁, Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hz, hzw₁⟩ ↦ ⟨hz.elim (fun h ↦ absurd (h ▸ hzw₁) hy_not_w₁) id, hzw₁⟩,
            fun ⟨hzX, hzw₁⟩ ↦ ⟨Or.inr hzX, hzw₁⟩⟩
        have hX₁_card : X₁.card ≤ a + (good X₁).card := by
          rw [Finset.card_insert_of_notMem hy_not_X]; omega
        exact ih ((W.erase w₁).card - (good X₁).card) (by omega) X₁ rfl hX₁_bi hX₁_inter hX₁_card
      · push Not at hex
        have hgood_le : (good X).card ≤ (W.erase w₁).card := Finset.card_filter_le _ _
        refine ⟨X, hX_bi, hX_inter,
          hX₀_card ▸ Finset.card_le_card (hX_inter ▸ Finset.inter_subset_left), by omega, hex⟩
  obtain ⟨X', hX'_bi, hX'_inter, ha_X', hX'_le, hX'_ne⟩ := augment
    ((W.erase w₁).card - (good X₀).card) X₀ rfl
    (hX₀_sub.trans (sdiff_subset.trans (Finset.subset_biUnion_of_mem (fun w ↦ w.1) hw₁)))
    (Finset.inter_eq_left.mpr (hX₀_sub.trans sdiff_subset)) (by rw [hX₀_card]; omega)
  have hX'_le_k : X'.card ≤ k := by have := Finset.card_erase_of_mem hw₁; omega
  let U : Finset (Fin n) := Finset.univ \ W.biUnion (fun w ↦ w.1)
  have hU_card : k - X'.card ≤ U.card := by
    have hcomp := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (W.biUnion fun w ↦ w.1))
    change U.card + (W.biUnion fun w ↦ w.1).card = (Finset.univ : Finset (Fin n)).card at hcomp
    rw [Finset.card_univ, Fintype.card_fin] at hcomp; omega
  obtain ⟨Z, hZ_U, hZ_card⟩ := U.exists_subset_card_eq hU_card
  have hZ_disj : ∀ w ∈ W, Disjoint Z w.1 := fun w hw ↦ Finset.disjoint_left.mpr fun z hzZ hzw ↦
    (Finset.mem_sdiff.mp (hZ_U hzZ)).2 (Finset.mem_biUnion.mpr ⟨w, hw, hzw⟩)
  have hX'Z_disj : Disjoint X' Z := Finset.disjoint_left.mpr fun z hzX hzZ ↦
    (Finset.mem_sdiff.mp (hZ_U hzZ)).2 (hX'_bi hzX)
  let w₂ : {s : Finset (Fin n) // s.card = k} := ⟨X' ∪ Z, by
    rw [Finset.card_union_of_disjoint hX'Z_disj, hZ_card]; omega⟩
  have hw₂_inter : ∀ w ∈ W, w₂.1 ∩ w.1 = X' ∩ w.1 := fun w hw ↦ by
    ext z; simp only [w₂, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hz, hzw⟩ ↦ ⟨hz.elim id fun hzZ ↦
        absurd hzw (Finset.disjoint_left.mp (hZ_disj w hw) hzZ), hzw⟩,
      fun ⟨hzX, hzw⟩ ↦ ⟨Or.inl hzX, hzw⟩⟩
  have hw₂_w₁ : w₂.1 ∩ w₁.1 = X₀ := by rw [hw₂_inter w₁ hw₁, hX'_inter]
  have hw₂_adj_w₁ : (generalizedJohnsonGraph (Fin n) k a).Adj w₂ w₁ :=
    (generalizedJohnsonGraph_adj_iff_of_ne hak.ne' w₂ w₁).mpr (by rw [hw₂_w₁, hX₀_card])
  have hw₂_not_adj : ∀ w ∈ W.erase w₁, ¬ (generalizedJohnsonGraph (Fin n) k a).Adj w₂ w :=
    fun w hw hadj ↦ by
      have hcard := (generalizedJohnsonGraph_adj_iff_of_ne hak.ne' w₂ w).mp hadj
      rw [hw₂_inter w (Finset.erase_subset _ _ hw), Finset.inter_comm] at hcard
      exact hX'_ne w hw hcard
  have hw₂_W : w₂ ∈ W := by
    by_contra hw₂_not_W
    obtain ⟨w', hw'_W, hw'_ne, hw'_adj⟩ :=
      hW_min.forall_exists_adj hw₂_not_W hw₁ hw₂_adj_w₁
    exact hw₂_not_adj w' (Finset.mem_erase.mpr ⟨hw'_ne, hw'_W⟩) hw'_adj
  refine ⟨w₂, Finset.mem_erase.mpr ⟨(generalizedJohnsonGraph (Fin n) k a).ne_of_adj hw₂_adj_w₁,
    hw₂_W⟩, hw₂_w₁, fun w hw ↦ ⟨fun hadj ↦ ?_, fun h ↦ h ▸ hw₂_adj_w₁⟩⟩
  by_contra hne; exact hw₂_not_adj w (Finset.mem_erase.mpr ⟨hne, hw⟩) hadj

/-- **Exact value for `1 ≤ a < k / 2`**: if `1 ≤ a`, `2 * a < k`, and `k * (k - a + 2) - a ≤ n`,
then `B(J(n, k, a)) = k - a + 2`. -/
theorem zeroBlockingNumber_generalizedJohnsonGraph_eq_sub_add_two_of_lt {n k a : ℕ}
    (ha : 1 ≤ a) (hka : 2 * a < k) (hn : k * (k - a + 2) - a ≤ n) :
    (generalizedJohnsonGraph (Fin n) k a).zeroBlockingNumber = k - a + 2 := by
  have h2k_lt_n : 2 * k < n := by
    have hmul : 4 * k ≤ k * (k - a + 2) := by
      rw [Nat.mul_comm 4 k]; exact Nat.mul_le_mul_left k (by omega)
    omega
  have hub : (generalizedJohnsonGraph (Fin n) k a).zeroBlockingNumber ≤ k - a + 2 := by
    have hle := zeroBlockingNumber_generalizedJohnsonGraph_le_max_add_two
      (n := n) (k := k) (a := a) ha (by omega) (by omega)
    rwa [max_eq_right (by omega : a ≤ k - a)] at hle
  refine le_antisymm hub (by_contra fun hlt ↦ ?_)
  push Not at hlt
  let G := generalizedJohnsonGraph (Fin n) k a
  have hlt' : (generalizedJohnsonGraph (Fin n) k a).zeroBlockingNumber < k - a + 2 := hlt
  have hm3 : 3 ≤ (generalizedJohnsonGraph (Fin n) k a).zeroBlockingNumber :=
    three_le_zeroBlockingNumber_generalizedJohnsonGraph (by omega) (by omega) (by omega)
      (by intro h; have := (Prod.ext_iff.mp h).2; omega)
      (by rintro ⟨h1, _⟩; omega) (by rintro ⟨h1, _⟩; omega)
  obtain ⟨W, hW_min', hW_card⟩ := minZeroBlockingSet_finset (a := a) (by omega : k ≤ n)
  have hnW : (W.biUnion (fun w ↦ w.1)).card + (k - a) ≤ n := by
    have hbi_le : (W.biUnion (fun w ↦ w.1)).card ≤ W.card * k := by
      calc (W.biUnion (fun w ↦ w.1)).card
          ≤ ∑ w ∈ W, w.1.card := Finset.card_biUnion_le
        _ = ∑ _w ∈ W, k := Finset.sum_congr rfl fun w _ ↦ w.2
        _ = W.card * k := by rw [Finset.sum_const, smul_eq_mul]
    have hmul : W.card * k ≤ (k - a + 1) * k := Nat.mul_le_mul_right k (by omega)
    have hle_prod : a ≤ k * (k - a + 2) := by
      have : k * 2 ≤ k * (k - a + 2) := Nat.mul_le_mul_left k (by omega)
      omega
    have hsplit : (k - a + 1) * k + (k - a) = k * (k - a + 2) - a := by
      zify [show a ≤ k by omega, hle_prod]; ring
    omega
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  obtain ⟨H₀, hH₀_sub, hH₀_le, hH₀_hit⟩ := exists_sdiff_hittingSet W hw₁
  let S_hit : Finset (Finset (Fin n)) :=
    w₁.1.powerset.filter fun H ↦ ∀ w ∈ W.erase w₁, ∃ x ∈ H, x ∉ w.1
  have hH₀_mem : H₀ ∈ S_hit := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hH₀_sub, hH₀_hit⟩
  obtain ⟨W₁', hW₁'_mem, hW₁'_min⟩ := Finset.exists_min_image S_hit Finset.card ⟨H₀, hH₀_mem⟩
  have hW₁'_sub : W₁' ⊆ w₁.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hW₁'_mem).1
  have hW₁'_hit : ∀ w ∈ W.erase w₁, ∃ x ∈ W₁', x ∉ w.1 := (Finset.mem_filter.mp hW₁'_mem).2
  have hW₁'_le : W₁'.card ≤ k - a := by
    have := hW₁'_min H₀ hH₀_mem
    omega
  have hW₁'_ne : W₁'.Nonempty := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hw₁]; omega : 0 < (W.erase w₁).card)
    obtain ⟨x, hx, _⟩ := hW₁'_hit w hw; exact ⟨x, hx⟩
  let W₁'' : Finset (Fin n) := w₁.1 \ W₁'
  have hW₁''_card : W₁''.card + W₁'.card = k := by
    rw [← w₁.2]; exact Finset.card_sdiff_add_card_eq_card hW₁'_sub
  obtain ⟨X₀, hX₀_sub, hX₀_card⟩ := W₁''.exists_subset_card_eq (by omega : a ≤ W₁''.card)
  obtain ⟨w₂, hw₂_er, hw₂_inter, hw₂_adj⟩ := exists_unique_neighbor_of_hittingSet (by omega)
    hW_min' (by omega) hnW hw₁ hW₁'_sub hW₁'_hit hX₀_sub hX₀_card
  have hw₂_W : w₂ ∈ W := Finset.erase_subset _ _ hw₂_er
  obtain ⟨H₂, hH₂_sub, hH₂_le, hH₂_hit⟩ := exists_sdiff_hittingSet W hw₂_W
  have hw₂''_card : a ≤ (w₂.1 \ H₂).card := by
    have := Finset.card_sdiff_add_card_eq_card hH₂_sub; rw [w₂.2] at this; omega
  obtain ⟨Y₀, hY₀_sub, hY₀_card⟩ := (w₂.1 \ H₂).exists_subset_card_eq hw₂''_card
  obtain ⟨u, hu_er, _, hu_adj⟩ := exists_unique_neighbor_of_hittingSet (by omega)
    hW_min' (by omega) hnW hw₂_W hH₂_sub hH₂_hit hY₀_sub hY₀_card
  have hu_eq_w₁ : u = w₁ := (hw₂_adj u (Finset.erase_subset _ _ hu_er)).mp
    ((hu_adj w₂ hw₂_W).mpr rfl).symm
  have hw₁_adj : ∀ w ∈ W, G.Adj w₁ w ↔ w = w₂ := fun w hw ↦ by
    rw [← hu_eq_w₁]; exact hu_adj w hw
  let I : Finset {s : Finset (Fin n) // s.card = k} :=
    (W.erase w₁).filter fun w ↦ (w.1 ∩ W₁').Nonempty
  have hw₂_not_I : w₂ ∉ I := fun hw₂_I ↦ by
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hw₂_I).2
    have hzX₀ : z ∈ X₀ := hw₂_inter ▸ Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hz).1, hW₁'_sub (Finset.mem_inter.mp hz).2⟩
    exact (Finset.mem_sdiff.mp (hX₀_sub hzX₀)).2 (Finset.mem_inter.mp hz).2
  have hW₁'_lt : W₁'.card < k - a := by
    by_cases hI_empty : I = ∅
    · obtain ⟨x₁, hx₁⟩ := hW₁'_ne
      have hsing_mem : {x₁} ∈ S_hit := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (hW₁'_sub hx₁)),
          fun w hw ↦ ⟨x₁, Finset.mem_singleton_self _, fun hxw ↦ by
            have hw_I : w ∈ I := Finset.mem_filter.mpr ⟨hw, ⟨x₁, Finset.mem_inter.mpr ⟨hxw, hx₁⟩⟩⟩
            rw [hI_empty] at hw_I; exact Finset.notMem_empty _ hw_I⟩⟩
      have hle1 := hW₁'_min {x₁} hsing_mem; rw [Finset.card_singleton] at hle1; omega
    · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hI_empty
      let xI : {w // w ∈ I} → Fin n := fun w ↦
        (hW₁'_hit w.1 (Finset.filter_subset _ _ w.2)).choose
      have hxI_spec : ∀ w : {w // w ∈ I}, xI w ∈ W₁' ∧ xI w ∉ w.1.1 := fun w ↦
        (hW₁'_hit w.1 (Finset.filter_subset _ _ w.2)).choose_spec
      let HI : Finset (Fin n) := I.attach.image xI
      have hHI_sub : HI ⊆ W₁' := Finset.image_subset_iff.mpr fun w _ ↦ (hxI_spec w).1
      have hHI_mem : HI ∈ S_hit := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hHI_sub.trans hW₁'_sub),
          fun w hw ↦ ?_⟩
        by_cases hwI : w ∈ I
        · exact ⟨xI ⟨w, hwI⟩, Finset.mem_image_of_mem xI (Finset.mem_attach _ _),
            (hxI_spec ⟨w, hwI⟩).2⟩
        · exact ⟨xI ⟨u₀, hu₀⟩, Finset.mem_image_of_mem xI (Finset.mem_attach _ _), fun hxu₀ ↦
            hwI (Finset.mem_filter.mpr ⟨hw, ⟨_, Finset.mem_inter.mpr
              ⟨hxu₀, (hxI_spec ⟨u₀, hu₀⟩).1⟩⟩⟩)⟩
      have hle_I : W₁'.card ≤ I.card := (hW₁'_min HI hHI_mem).trans
        (Finset.card_image_le.trans_eq (Finset.card_attach))
      have hI_sub_er : I ⊆ (W.erase w₁).erase w₂ := fun w hw ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hw₂_not_I (h ▸ hw), Finset.filter_subset _ _ hw⟩
      have hI_le := Finset.card_le_card hI_sub_er
      rw [Finset.card_erase_of_mem hw₂_er, Finset.card_erase_of_mem hw₁] at hI_le; omega
  have ha1_le : a + 1 ≤ W₁''.card := by omega
  obtain ⟨z, hz⟩ : (W₁'' \ X₀).Nonempty := by
    rw [← Finset.card_pos]; have := Finset.card_sdiff_add_card_eq_card hX₀_sub; omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < X₀.card)
  let X₁ : Finset (Fin n) := insert z (X₀.erase x₀)
  have hz_not_er : z ∉ X₀.erase x₀ := fun h ↦ (Finset.mem_sdiff.mp hz).2 (Finset.erase_subset _ _ h)
  have hX₁_sub : X₁ ⊆ W₁'' := Finset.insert_subset_iff.mpr
    ⟨(Finset.mem_sdiff.mp hz).1, (Finset.erase_subset _ _).trans hX₀_sub⟩
  have hX₁_card : X₁.card = a := by
    rw [Finset.card_insert_of_notMem hz_not_er, Finset.card_erase_of_mem hx₀, hX₀_card]; omega
  have hX₁_ne_X₀ : X₁ ≠ X₀ := fun h ↦ (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_insert_self z _)
  obtain ⟨v, hv_er, hv_inter, hv_adj⟩ := exists_unique_neighbor_of_hittingSet (by omega)
    hW_min' (by omega) hnW hw₁ hW₁'_sub hW₁'_hit hX₁_sub hX₁_card
  have hv_eq_w₂ : v = w₂ := (hw₁_adj v (Finset.erase_subset _ _ hv_er)).mp
    ((hv_adj w₁ hw₁).mpr rfl).symm
  exact hX₁_ne_X₀ (by rw [← hv_inter, hv_eq_w₂, hw₂_inter])

end SmallIntersection

end Papers.arxiv_2508_02125
