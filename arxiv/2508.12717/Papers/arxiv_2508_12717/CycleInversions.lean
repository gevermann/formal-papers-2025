module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shao-Hua Liu, "New $r$-Euler-Mahonian
   Statistics Involving Denert's Statistic", arXiv:2508.12717, https://arxiv.org/abs/2508.12717,
   DOI: https://doi.org/10.37236/15094. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12717.CycleShift
public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

/-!
# Cycle-Shift Inversion Updates and Critical Non-$g$-Gap Excedance Positions

This module establishes block-inversion and cross-inversion update formulas for the forward
value-replacement cycle `τ * (xs ++ [u]).formPerm` and the right-shift cycle
`τ * (xs ++ [u]).reverse.formPerm`, together with the rightmost critical non-$g$-gap
excedance-letter position and value (`maxCriticalNonGGapPos`, `maxCriticalNonGGapVal`), under
standard Lean axioms for `arXiv:2508.12717`
(`New_r_Euler_Mahonian_statistics.tex`).

## Main declarations

* `Papers.arxiv_2508_12717.forwardCycle_apply_of_notMem`,
  `Papers.arxiv_2508_12717.forwardCycle_apply_right`,
  `Papers.arxiv_2508_12717.forwardCycle_apply_getElem_lt`,
  `Papers.arxiv_2508_12717.forwardCycle_apply_getLast`,
  `Papers.arxiv_2508_12717.card_inversions_forwardCycle`,
  `Papers.arxiv_2508_12717.card_crossInversions_left_forwardCycle`,
  `Papers.arxiv_2508_12717.card_crossInversions_right_forwardCycle`: Step 1 forward cycle API.
* `Papers.arxiv_2508_12717.rightShiftCycle_apply_of_notMem`,
  `Papers.arxiv_2508_12717.rightShiftCycle_apply_head`,
  `Papers.arxiv_2508_12717.rightShiftCycle_apply_getElem_succ`,
  `Papers.arxiv_2508_12717.card_inversions_rightShiftCycle`,
  `Papers.arxiv_2508_12717.card_inversions_tail_rightShiftCycle`,
  `Papers.arxiv_2508_12717.card_crossInversions_tail_rightShiftCycle`,
  `Papers.arxiv_2508_12717.card_crossInversions_rightShiftCycle`: Steps 2+3 / i+ii cycle API.
* `Papers.arxiv_2508_12717.IsCriticalNonGGapExcedanceAt`,
  `Papers.arxiv_2508_12717.criticalNonGGapExcedanceSet`,
  `Papers.arxiv_2508_12717.exists_isCriticalNonGGapExcedanceAt`,
  `Papers.arxiv_2508_12717.maxCriticalNonGGapPos`,
  `Papers.arxiv_2508_12717.maxCriticalNonGGapVal`: critical non-$g$-gap excedance machinery.
* `Papers.arxiv_2508_12717.cycleShift_witness`: computational witness on `Fin 5`.

## Source correspondence

- `New_r_Euler_Mahonian_statistics.tex`:
  - `\label{Thm-New-bijection}`, `\label{lemma:Exc-den}`: cycle-shift inversion updates.
  - `\label{lemma:bijection}`, `\label{Thm-bijection-denl}`: critical non-$g$-gap
    excedance-letter positions.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_12717

open Equiv Equiv.Perm

section PairwiseHelpers

private lemma getElem_lt_iff_of_pairwise_lt {α : Type*} [LinearOrder α] {l : List α}
    (h : l.Pairwise (· < ·)) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) :
    l[i] < l[j] ↔ i < j := by
  have hpw := List.pairwise_iff_getElem.mp h
  constructor
  · intro hlt
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hij
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (hpw j i hj hi hji) (lt_asymm hlt)
  · exact fun hij ↦ hpw i j hi hj hij

private lemma card_filter_toFinset_eq {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {k : ℕ} (hk : l.length = k) (P : α → Prop) [DecidablePred P] :
    (l.toFinset.filter P).card =
      (Finset.univ.filter fun i : Fin k ↦ P (l[i.val]'(i.isLt.trans_eq hk.symm))).card := by
  refine (Finset.card_bij
    (s := Finset.univ.filter fun i : Fin k ↦ P (l[i.val]'(i.isLt.trans_eq hk.symm)))
    (fun (i : Fin k) _ ↦ (l[i.val]'(i.isLt.trans_eq hk.symm))) ?_ ?_ ?_).symm
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨List.mem_toFinset.mpr (List.getElem_mem _), hi.2⟩
  · intro i _ j _ heq
    exact Fin.ext ((hl.getElem_inj_iff).mp heq)
  · intro a ha
    rw [Finset.mem_filter, List.mem_toFinset] at ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha.1
    refine ⟨⟨i, hi.trans_eq hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩, rfl⟩

private lemma card_inversions_of_pairwise_lt {α β : Type*} [LinearOrder α] [LinearOrder β]
    {l : List α} (hl : l.Pairwise (· < ·)) {k : ℕ} (hk : l.length = k) (f : α → β) :
    (l.toFinset.inversions f).card =
      (Finset.univ.inversions fun i : Fin k ↦ f (l[i.val]'(i.isLt.trans_eq hk.symm))).card := by
  have hnd : l.Nodup := hl.imp ne_of_lt
  refine (Finset.card_bij
    (s := (Finset.univ.inversions fun i : Fin k ↦ f (l[i.val]'(i.isLt.trans_eq hk.symm))))
    (fun (p : Fin k × Fin k) _ ↦
      (l[p.1.val]'(p.1.isLt.trans_eq hk.symm), l[p.2.val]'(p.2.isLt.trans_eq hk.symm)))
    ?_ ?_ ?_).symm
  · rintro ⟨i, j⟩ hp
    rw [Finset.mem_inversions] at hp ⊢
    refine ⟨List.mem_toFinset.mpr (List.getElem_mem _),
      List.mem_toFinset.mpr (List.getElem_mem _), ?_, hp.2.2.2⟩
    exact (getElem_lt_iff_of_pairwise_lt hl _ _).mpr hp.2.2.1
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (Fin.ext ((hnd.getElem_inj_iff).mp heq.1))
      (Fin.ext ((hnd.getElem_inj_iff).mp heq.2))
  · rintro ⟨a, b⟩ hab
    rw [Finset.mem_inversions, List.mem_toFinset, List.mem_toFinset] at hab
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hab.1
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hab.2.1
    refine ⟨(⟨i, hi.trans_eq hk⟩, ⟨j, hj.trans_eq hk⟩), ?_, rfl⟩
    rw [Finset.mem_inversions]
    exact ⟨Finset.mem_univ _, Finset.mem_univ _,
      (getElem_lt_iff_of_pairwise_lt hl hi hj).mp hab.2.2.1, hab.2.2.2⟩

private lemma crossInversions_eq_filter_product_of_lt {α β : Type*}
    [LinearOrder α] [LinearOrder β] (f : α → β) {s t : Finset α}
    (hst : ∀ x ∈ s, ∀ y ∈ t, x < y) :
    s.crossInversions f t = (s ×ˢ t).filter fun p ↦ f p.2 < f p.1 := by
  ext ⟨a, b⟩
  simp only [Finset.mem_crossInversions_iff, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨ha, hb⟩ | ⟨ha, hb⟩, hab, hfab⟩
    · exact ⟨⟨ha, hb⟩, hfab⟩
    · exact absurd hab (lt_asymm (hst b hb a ha))
  · rintro ⟨⟨ha, hb⟩, hfab⟩
    exact ⟨Or.inl ⟨ha, hb⟩, hst a ha b hb, hfab⟩

private lemma card_crossInversions_eq_sum_card_filter_of_lt {α β : Type*}
    [LinearOrder α] [LinearOrder β] (f : α → β) {s t : Finset α}
    (hst : ∀ x ∈ s, ∀ y ∈ t, x < y) :
    (s.crossInversions f t).card = ∑ y ∈ t, (s.filter fun x ↦ f y < f x).card := by
  rw [crossInversions_eq_filter_product_of_lt f hst, Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.card_filter]

private lemma card_crossInversions_eq_sum_left_card_filter_of_lt {α β : Type*}
    [LinearOrder α] [LinearOrder β] (f : α → β) {s t : Finset α}
    (hst : ∀ x ∈ s, ∀ y ∈ t, x < y) :
    (s.crossInversions f t).card = ∑ x ∈ s, (t.filter fun y ↦ f y < f x).card := by
  rw [crossInversions_eq_filter_product_of_lt f hst, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.card_filter]

end PairwiseHelpers

section ForwardCycle

variable {α : Type*} [LinearOrder α]

/-- Outside `xs ++ [u]`, the forward replacement cycle `τ * (xs ++ [u]).formPerm` agrees with
`τ`. -/
theorem forwardCycle_apply_of_notMem (τ : Perm α) (xs : List α) (u : α) {x : α}
    (hx : x ∉ xs ++ [u]) :
    (τ * (xs ++ [u]).formPerm) x = τ x := by
  rw [Perm.mul_apply, List.formPerm_apply_of_notMem hx]

/-- For `xs ≠ []`, `τ * (xs ++ [u]).formPerm` maps `u` to `τ (xs.head hx)`. -/
theorem forwardCycle_apply_right (τ : Perm α) (xs : List α) (u : α) (hx : xs ≠ []) :
    (τ * (xs ++ [u]).formPerm) u = τ (xs.head hx) := by
  rw [Perm.mul_apply, formPerm_append_singleton_apply_right xs u hx]

/-- When `(xs ++ [u]).Nodup` and `i + 1 < xs.length`, `τ * (xs ++ [u]).formPerm` maps `xs[i]` to
`τ xs[i + 1]`. -/
theorem forwardCycle_apply_getElem_lt (τ : Perm α) (xs : List α) (u : α)
    (hnd : (xs ++ [u]).Nodup) {i : ℕ} (hi : i + 1 < xs.length) :
    (τ * (xs ++ [u]).formPerm) xs[i] = τ xs[i + 1] := by
  rw [Perm.mul_apply, formPerm_append_singleton_apply_lt xs u hnd hi]

/-- When `(xs ++ [u]).Nodup` and `xs ≠ []`, `τ * (xs ++ [u]).formPerm` maps `xs.getLast hx` to
`τ u`. -/
theorem forwardCycle_apply_getLast (τ : Perm α) (xs : List α) (u : α)
    (hnd : (xs ++ [u]).Nodup) (hx : xs ≠ []) :
    (τ * (xs ++ [u]).formPerm) (xs.getLast hx) = τ u := by
  rw [Perm.mul_apply, formPerm_append_singleton_apply_last_xs xs u hnd hx]

private lemma pairwise_lt_map_forwardCycle (τ : Perm α) (xs : List α) (u : α)
    (hnd : (xs ++ [u]).Nodup) (hord : (xs.map τ).Pairwise (· < ·))
    (hlt : ∀ x ∈ xs, τ x < τ u) :
    (xs.map ⇑(τ * (xs ++ [u]).formPerm)).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map]
  have hi1 : i + 1 < xs.length := by omega
  rw [forwardCycle_apply_getElem_lt τ xs u hnd hi1]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hj1 | hj_last
  · rw [forwardCycle_apply_getElem_lt τ xs u hnd hj1]
    have hpw := List.pairwise_iff_getElem.mp hord
    have hlt_map :=
      hpw (i + 1) (j + 1) (by simpa using hi1) (by simpa using hj1) (Nat.succ_lt_succ hij)
    simpa only [List.getElem_map] using hlt_map
  · have hxne : xs ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hj)
    have hlast : xs[j] = xs.getLast hxne := by
      rw [List.getLast_eq_getElem hxne]
      congr 1
      omega
    rw [hlast, forwardCycle_apply_getLast τ xs u hnd hxne]
    exact hlt xs[i + 1] (List.getElem_mem hi1)

/-- **Step 1 intra-block inversion preservation**: if `xs.map τ` is strictly increasing and
`∀ x ∈ xs, τ x < τ u`, then the forward replacement cycle `τ * (xs ++ [u]).formPerm` preserves
the inversion count on `xs.toFinset`. -/
theorem card_inversions_forwardCycle (τ : Perm α) (xs : List α) (u : α)
    (hnd : (xs ++ [u]).Nodup) (hord : (xs.map τ).Pairwise (· < ·))
    (hlt : ∀ x ∈ xs, τ x < τ u) :
    (xs.toFinset.inversions (τ * (xs ++ [u]).formPerm)).card = (xs.toFinset.inversions τ).card := by
  let τ' := τ * (xs ++ [u]).formPerm
  have hord' := pairwise_lt_map_forwardCycle τ xs u hnd hord hlt
  refine Finset.card_inversions_congr_lt fun a ha b hb hab ↦ ?_
  rw [List.mem_toFinset] at ha hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hmap_lt (f : α → α) (hf : (xs.map f).Pairwise (· < ·)) :
      f xs[j] < f xs[i] ↔ j < i := by
    have h1 := getElem_lt_iff_of_pairwise_lt hf (by simpa using hj) (by simpa using hi)
    simpa only [List.getElem_map] using h1
  rw [hmap_lt τ' hord', hmap_lt τ hord]

/-- **Step 1 left-block cross-inversion preservation**: if `A` is disjoint from
`(xs ++ [u]).toFinset` and every `τ a` (`a ∈ A`) is strictly smaller than `τ u` and every `τ x`
(`x ∈ xs`), then `τ * (xs ++ [u]).formPerm` preserves cross-inversions between `A` and
`xs.toFinset`. -/
theorem card_crossInversions_left_forwardCycle (τ : Perm α) (xs : List α) (u : α)
    (hnd : (xs ++ [u]).Nodup) {A : Finset α} (hdisj : Disjoint A (xs ++ [u]).toFinset)
    (hA_xs : ∀ a ∈ A, ∀ x ∈ xs, τ a < τ x) (hA_u : ∀ a ∈ A, τ a < τ u) :
    (A.crossInversions (τ * (xs ++ [u]).formPerm) xs.toFinset).card =
      (A.crossInversions τ xs.toFinset).card := by
  let τ' := τ * (xs ++ [u]).formPerm
  have hA_lt' : ∀ a ∈ A, ∀ x ∈ xs, τ' a < τ' x := by
    intro a ha x hx
    have ha_not : a ∉ xs ++ [u] := fun hm ↦
      Finset.disjoint_left.mp hdisj ha (List.mem_toFinset.mpr hm)
    rw [forwardCycle_apply_of_notMem τ xs u ha_not]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hi1 | hi_last
    · rw [forwardCycle_apply_getElem_lt τ xs u hnd hi1]
      exact hA_xs a ha xs[i + 1] (List.getElem_mem hi1)
    · have hxne : xs ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hi)
      have hlast : xs[i] = xs.getLast hxne := by
        rw [List.getLast_eq_getElem hxne]
        congr 1
        omega
      rw [hlast, forwardCycle_apply_getLast τ xs u hnd hxne]
      exact hA_u a ha
  refine Finset.card_crossInversions_congr_lt ?_ ?_
  · intro a ha x hx _
    rw [List.mem_toFinset] at hx
    exact ⟨fun h ↦ absurd h (lt_asymm (hA_lt' a ha x hx)),
      fun h ↦ absurd h (lt_asymm (hA_xs a ha x hx))⟩
  · intro x hx a ha _
    rw [List.mem_toFinset] at hx
    exact ⟨fun _ ↦ hA_xs a ha x hx, fun _ ↦ hA_lt' a ha x hx⟩

/-- **Step 1 right-block cross-inversion shift**: if `C` is disjoint from `(xs ++ [u]).toFinset`,
lies strictly to the right of `xs` in position, and satisfies `τ (xs.head hx) < τ c < τ u` for
all `c ∈ C`, then `τ * (xs ++ [u]).formPerm` increases cross-inversions between `xs.toFinset`
and `C` by exactly `C.card`. -/
theorem card_crossInversions_right_forwardCycle (τ : Perm α) (xs : List α) (u : α)
    (hx : xs ≠ []) (hnd : (xs ++ [u]).Nodup) {C : Finset α}
    (hdisj : Disjoint C (xs ++ [u]).toFinset) (hxs_C : ∀ x ∈ xs, ∀ c ∈ C, x < c)
    (hhead_C : ∀ c ∈ C, τ (xs.head hx) < τ c) (hC_u : ∀ c ∈ C, τ c < τ u) :
    (xs.toFinset.crossInversions (τ * (xs ++ [u]).formPerm) C).card =
      (xs.toFinset.crossInversions τ C).card + C.card := by
  let τ' := τ * (xs ++ [u]).formPerm
  have hxs_C' : ∀ x ∈ xs.toFinset, ∀ c ∈ C, x < c := fun x hx' ↦
    hxs_C x (List.mem_toFinset.mp hx')
  rw [card_crossInversions_eq_sum_card_filter_of_lt τ' hxs_C',
    card_crossInversions_eq_sum_card_filter_of_lt τ hxs_C',
    show C.card = ∑ _c ∈ C, 1 from (Finset.card_eq_sum_ones C), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc_not : c ∉ xs ++ [u] := fun hm ↦
    Finset.disjoint_left.mp hdisj hc (List.mem_toFinset.mpr hm)
  have hτc : τ' c = τ c := forwardCycle_apply_of_notMem τ xs u hc_not
  have hxs_nd : xs.Nodup := hnd.sublist (List.sublist_append_left xs [u])
  rcases xs with _ | ⟨y, ys⟩
  · exact absurd rfl hx
  · rw [card_filter_toFinset_eq hxs_nd (List.length_cons),
      card_filter_toFinset_eq hxs_nd (List.length_cons),
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have h0 : ¬ τ c < τ (y :: ys)[(0 : Fin (ys.length + 1)).val] := by
      simpa only [Fin.val_zero, List.getElem_cons_zero, List.head_cons] using
        lt_asymm (hhead_C c hc)
    have hlast : τ' c < τ' (y :: ys)[(Fin.last ys.length).val] := by
      have heq : (y :: ys)[(Fin.last ys.length).val] = (y :: ys).getLast hx := by
        rw [List.getLast_eq_getElem hx]
        simp [Fin.val_last]
      rw [hτc, heq, forwardCycle_apply_getLast τ (y :: ys) u hnd hx]
      exact hC_u c hc
    have hsum :
        (∑ j : Fin ys.length,
            if τ' c < τ' (y :: ys)[j.castSucc.val] then 1 else 0) =
          ∑ j : Fin ys.length, if τ c < τ (y :: ys)[j.succ.val] then 1 else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj1 : j.castSucc.val + 1 < (y :: ys).length := by simp
      rw [hτc, forwardCycle_apply_getElem_lt τ (y :: ys) u hnd hj1]
      rfl
    simp only [h0, ↓reduceIte, zero_add, hlast, hsum, add_comm]

end ForwardCycle

section RightShiftCycle

variable {α : Type*} [LinearOrder α]

/-- Outside `xs ++ [u]`, the right-shift cycle `τ * (xs ++ [u]).reverse.formPerm` agrees with
`τ`. -/
theorem rightShiftCycle_apply_of_notMem (τ : Perm α) (xs : List α) (u : α) {x : α}
    (hx : x ∉ xs ++ [u]) :
    (τ * (xs ++ [u]).reverse.formPerm) x = τ x := by
  have hxrev : x ∉ (xs ++ [u]).reverse := by simpa only [List.mem_reverse] using hx
  rw [Perm.mul_apply, List.formPerm_apply_of_notMem hxrev]

/-- The right-shift cycle `τ * (xs ++ [u]).reverse.formPerm` maps the head of `xs ++ [u]` to
`τ u`. -/
theorem rightShiftCycle_apply_head (τ : Perm α) (xs : List α) (u : α)
    (hL : xs ++ [u] ≠ []) :
    (τ * (xs ++ [u]).reverse.formPerm) ((xs ++ [u]).head hL) = τ u := by
  rcases xs with _ | ⟨x, xs'⟩
  · simp
  · change (τ * (x :: (xs' ++ [u])).reverse.formPerm) x = τ u
    rw [Perm.mul_apply, formPerm_reverse_apply_head]
    simp

/-- When `(xs ++ [u]).Nodup` and `i + 1 < (xs ++ [u]).length`, `τ * (xs ++ [u]).reverse.formPerm`
maps `(xs ++ [u])[i + 1]` to `τ (xs ++ [u])[i]`. -/
theorem rightShiftCycle_apply_getElem_succ (τ : Perm α) (xs : List α) (u : α)
    (hnd : (xs ++ [u]).Nodup) {i : ℕ} (hi : i + 1 < (xs ++ [u]).length) :
    (τ * (xs ++ [u]).reverse.formPerm) (xs ++ [u])[i + 1] = τ (xs ++ [u])[i] := by
  rw [Perm.mul_apply, formPerm_reverse_apply_getElem_succ (xs ++ [u]) hnd hi]

private lemma rightShiftCycle_apply_tail_getElem (τ : Perm α) (xs : List α) (u : α)
    (hnd : (xs ++ [u]).Nodup) {i : ℕ} (hi : i < xs.length) :
    (τ * (xs ++ [u]).reverse.formPerm)
        ((xs ++ [u]).tail[i]'(by simpa [List.length_tail] using hi)) =
      τ xs[i] := by
  have hi1 : i + 1 < (xs ++ [u]).length := by simp; omega
  rw [List.getElem_tail, rightShiftCycle_apply_getElem_succ τ xs u hnd hi1,
    List.getElem_append_left hi]

/-- **Steps 2+3 / Steps i+ii tail inversion preservation**: for `(xs ++ [u]).Pairwise (· < ·)`,
the right-shift cycle `τ * (xs ++ [u]).reverse.formPerm` preserves the inversion count from
`xs.toFinset` onto `(xs ++ [u]).tail.toFinset`. -/
theorem card_inversions_tail_rightShiftCycle (τ : Perm α) (xs : List α) (u : α)
    (hsort : (xs ++ [u]).Pairwise (· < ·)) :
    ((xs ++ [u]).tail.toFinset.inversions (τ * (xs ++ [u]).reverse.formPerm)).card =
      (xs.toFinset.inversions τ).card := by
  let L := xs ++ [u]
  let τ' := τ * L.reverse.formPerm
  have hnd : L.Nodup := hsort.imp ne_of_lt
  have hxs_sort : xs.Pairwise (· < ·) := hsort.sublist (List.sublist_append_left xs [u])
  have htail_sort : L.tail.Pairwise (· < ·) := hsort.sublist (List.tail_sublist L)
  have hlen : L.tail.length = xs.length := by simp [L]
  rw [card_inversions_of_pairwise_lt htail_sort hlen τ',
    card_inversions_of_pairwise_lt hxs_sort rfl τ]
  refine Finset.card_inversions_congr_lt fun i _ j _ _ ↦ ?_
  dsimp only [L, τ']
  simp only [rightShiftCycle_apply_tail_getElem τ xs u hnd i.isLt,
    rightShiftCycle_apply_tail_getElem τ xs u hnd j.isLt]

/-- **Case 2 `NEXCL` inversion update**: for `(xs ++ [u]).Pairwise (· < ·)`, the right-shift
cycle `τ * (xs ++ [u]).reverse.formPerm` updates the inversion count on `(xs ++ [u]).toFinset` by
adding `#{x ∈ xs.toFinset | τ x < τ u}`. -/
theorem card_inversions_rightShiftCycle (τ : Perm α) (xs : List α) (u : α)
    (hsort : (xs ++ [u]).Pairwise (· < ·)) :
    ((xs ++ [u]).toFinset.inversions (τ * (xs ++ [u]).reverse.formPerm)).card =
      (xs.toFinset.inversions τ).card + (xs.toFinset.filter fun x ↦ τ x < τ u).card := by
  let L := xs ++ [u]
  let τ' := τ * L.reverse.formPerm
  rcases xs with _ | ⟨x₀, xs'⟩
  · simp [Finset.inversions_singleton]
  · have hnd : L.Nodup := hsort.imp ne_of_lt
    have hcons_nd : (x₀ :: (xs' ++ [u])).Nodup := by simpa [L] using hnd
    have hx₀_not : x₀ ∉ L.tail.toFinset := by
      simp only [L, List.cons_append, List.tail_cons, List.mem_toFinset]
      exact (List.nodup_cons.mp hcons_nd).1
    have htoFin : L.toFinset = insert x₀ L.tail.toFinset := by
      simp [L]
    have hlt_x₀ : ∀ b ∈ L.tail.toFinset, x₀ < b := by
      intro b hb
      rw [List.mem_toFinset] at hb
      exact List.rel_of_pairwise_cons (by simpa [L] using hsort) hb
    have hτ'x₀ : τ' x₀ = τ u := by
      have hL : (x₀ :: xs' ++ [u]) ≠ [] := List.cons_ne_nil x₀ (xs' ++ [u])
      exact rightShiftCycle_apply_head τ (x₀ :: xs') u hL
    have hleft_zero :
        (L.tail.toFinset.filter fun b ↦ b < x₀ ∧ τ' x₀ < τ' b).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb ⟨hbx, _⟩
      exact absurd hbx (lt_asymm (hlt_x₀ b hb))
    have hright_eq :
        (L.tail.toFinset.filter fun b ↦ x₀ < b ∧ τ' b < τ' x₀).card =
          ((x₀ :: xs').toFinset.filter fun x ↦ τ x < τ u).card := by
      have hfilt :
          (L.tail.toFinset.filter fun b ↦ x₀ < b ∧ τ' b < τ' x₀) =
            L.tail.toFinset.filter fun b ↦ τ' b < τ u := by
        refine Finset.filter_congr fun b hb ↦ ?_
        rw [hτ'x₀]
        exact and_iff_right (hlt_x₀ b hb)
      have htail_nd : L.tail.Nodup := hnd.sublist (List.tail_sublist L)
      have hxs_nd : (x₀ :: xs').Nodup := hnd.sublist (List.sublist_append_left (x₀ :: xs') [u])
      have hlen : L.tail.length = (x₀ :: xs').length := by simp [L]
      rw [hfilt, card_filter_toFinset_eq htail_nd hlen, card_filter_toFinset_eq hxs_nd rfl]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [rightShiftCycle_apply_tail_getElem τ (x₀ :: xs') u hnd i.isLt]
    change (L.toFinset.inversions τ').card = _
    rw [htoFin, Finset.card_inversions_insert τ' hx₀_not, hleft_zero, add_zero, hright_eq,
      card_inversions_tail_rightShiftCycle τ (x₀ :: xs') u hsort]

/-- **Case 3 left cross-inversion preservation**: if `A` lies strictly to the left of `xs ++ [u]`
in position, then `τ * (xs ++ [u]).reverse.formPerm` preserves cross-inversions between `A` and
`xs.toFinset` onto `A` and `(xs ++ [u]).tail.toFinset`. -/
theorem card_crossInversions_tail_rightShiftCycle (τ : Perm α) (xs : List α) (u : α)
    (hsort : (xs ++ [u]).Pairwise (· < ·)) {A : Finset α}
    (hAL : ∀ a ∈ A, ∀ x ∈ xs ++ [u], a < x) :
    (A.crossInversions (τ * (xs ++ [u]).reverse.formPerm) (xs ++ [u]).tail.toFinset).card =
      (A.crossInversions τ xs.toFinset).card := by
  let L := xs ++ [u]
  let τ' := τ * L.reverse.formPerm
  have hnd : L.Nodup := hsort.imp ne_of_lt
  have hAtail : ∀ a ∈ A, ∀ y ∈ L.tail.toFinset, a < y := fun a ha y hy ↦
    hAL a ha y (List.mem_of_mem_tail (List.mem_toFinset.mp hy))
  have hAxs : ∀ a ∈ A, ∀ x ∈ xs.toFinset, a < x := fun a ha x hx ↦
    hAL a ha x (List.mem_append_left [u] (List.mem_toFinset.mp hx))
  rw [card_crossInversions_eq_sum_left_card_filter_of_lt τ' hAtail,
    card_crossInversions_eq_sum_left_card_filter_of_lt τ hAxs]
  have htail_nd : L.tail.Nodup := hnd.sublist (List.tail_sublist L)
  have hxs_nd : xs.Nodup := hnd.sublist (List.sublist_append_left xs [u])
  have hlen : L.tail.length = xs.length := by simp [L]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_not : a ∉ L := fun hmem ↦ lt_irrefl a (hAL a ha a hmem)
  have hτ'a : τ' a = τ a := rightShiftCycle_apply_of_notMem τ xs u ha_not
  rw [card_filter_toFinset_eq htail_nd hlen, card_filter_toFinset_eq hxs_nd rfl]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hτ'a]
  rw [rightShiftCycle_apply_tail_getElem τ xs u hnd i.isLt]

/-- **Case 2 left cross-inversion preservation**: if `A` lies strictly to the left of `xs ++ [u]`
in position and `∀ a ∈ A, τ a < τ u`, then `τ * (xs ++ [u]).reverse.formPerm` preserves
cross-inversions between `A` and `xs.toFinset` onto `A` and `(xs ++ [u]).toFinset`. -/
theorem card_crossInversions_rightShiftCycle (τ : Perm α) (xs : List α) (u : α)
    (hsort : (xs ++ [u]).Pairwise (· < ·)) {A : Finset α}
    (hAL : ∀ a ∈ A, ∀ x ∈ xs ++ [u], a < x) (hAu : ∀ a ∈ A, τ a < τ u) :
    (A.crossInversions (τ * (xs ++ [u]).reverse.formPerm) (xs ++ [u]).toFinset).card =
      (A.crossInversions τ xs.toFinset).card := by
  let L := xs ++ [u]
  let τ' := τ * L.reverse.formPerm
  rcases xs with _ | ⟨x₀, xs'⟩
  · have heq : A.crossInversions τ' ([u] : List α).toFinset = ∅ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_crossInversions_iff, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro (⟨ha, hbu⟩ | ⟨hau, hb⟩) hab hlt
      · have hτ'b : τ' b = τ u := by
          rw [hbu]
          simp [τ', L]
        have ha_not : a ∉ ([u] : List α) := fun hmem ↦ lt_irrefl a (hAL a ha a hmem)
        have hτ'a : τ' a = τ a := rightShiftCycle_apply_of_notMem τ [] u ha_not
        rw [hτ'b, hτ'a] at hlt
        exact lt_asymm (hAu a ha) hlt
      · rw [hau] at hab
        exact absurd hab (lt_asymm (hAL b hb u (by simp)))
    have hnil : A.crossInversions τ ([] : List α).toFinset = ∅ := by
      ext ⟨a, b⟩
      simp
    change (A.crossInversions τ' ([u] : List α).toFinset).card =
      (A.crossInversions τ ([] : List α).toFinset).card
    rw [heq, hnil]
  · have htoFin : L.toFinset = insert x₀ L.tail.toFinset := by simp [L]
    have hL : (x₀ :: xs' ++ [u]) ≠ [] := List.cons_ne_nil x₀ (xs' ++ [u])
    have hτ'x₀ : τ' x₀ = τ u := rightShiftCycle_apply_head τ (x₀ :: xs') u hL
    have heq : A.crossInversions τ' L.toFinset = A.crossInversions τ' L.tail.toFinset := by
      ext ⟨a, b⟩
      simp only [Finset.mem_crossInversions_iff, htoFin, Finset.mem_insert]
      constructor
      · rintro ⟨⟨ha, hbx | hb⟩ | ⟨hax | ha, hb⟩, hab, hlt⟩
        · have ha_not : a ∉ L := fun hmem ↦ lt_irrefl a (hAL a ha a hmem)
          rw [hbx, hτ'x₀, rightShiftCycle_apply_of_notMem τ (x₀ :: xs') u ha_not] at hlt
          exact absurd hlt (lt_asymm (hAu a ha))
        · exact ⟨Or.inl ⟨ha, hb⟩, hab, hlt⟩
        · rw [hax] at hab
          exact absurd hab (lt_asymm (hAL b hb x₀ (by simp)))
        · exact ⟨Or.inr ⟨ha, hb⟩, hab, hlt⟩
      · rintro ⟨⟨ha, hb⟩ | ⟨ha, hb⟩, hab, hlt⟩
        · exact ⟨Or.inl ⟨ha, Or.inr hb⟩, hab, hlt⟩
        · exact ⟨Or.inr ⟨Or.inr ha, hb⟩, hab, hlt⟩
    change (A.crossInversions τ' L.toFinset).card = _
    rw [heq]
    exact card_crossInversions_tail_rightShiftCycle τ (x₀ :: xs') u hsort hAL

end RightShiftCycle

/-! ### Critical non-$g$-gap excedance-letter positions -/

section CriticalNonGGap

/-- A position `i : Fin n` is a *critical non-$g$-gap excedance position* of `w : Perm (Fin n)`
if `¬ w.IsRExcedanceAt g i` and every position `j` with `(w i : ℕ) + 1 - g ≤ (j : ℕ)` and
`j < i` satisfies `w.IsRExcedanceAt g j`. -/
def IsCriticalNonGGapExcedanceAt (g : ℕ) {n : ℕ} (w : Perm (Fin n)) (i : Fin n) : Prop :=
  ¬ w.IsRExcedanceAt g i ∧
    ∀ j : Fin n, (w i : ℕ) + 1 - g ≤ (j : ℕ) → j < i → w.IsRExcedanceAt g j

/-- Definitional characterization of `IsCriticalNonGGapExcedanceAt`. -/
theorem isCriticalNonGGapExcedanceAt_iff (g : ℕ) {n : ℕ} (w : Perm (Fin n)) (i : Fin n) :
    IsCriticalNonGGapExcedanceAt g w i ↔
      ¬ w.IsRExcedanceAt g i ∧
        ∀ j : Fin n, (w i : ℕ) + 1 - g ≤ (j : ℕ) → j < i → w.IsRExcedanceAt g j :=
  Iff.rfl

/-- Decidability of `IsCriticalNonGGapExcedanceAt` on `Fin n`. -/
@[instance_reducible]
instance instDecidablePredIsCriticalNonGGapExcedanceAt (g : ℕ) {n : ℕ} (w : Perm (Fin n)) :
    DecidablePred (IsCriticalNonGGapExcedanceAt g w) := fun i ↦
  decidable_of_iff
    (¬ ((i : ℕ) + g ≤ (w i : ℕ)) ∧
      ∀ j : Fin n, (w i : ℕ) + 1 - g ≤ (j : ℕ) → j < i → (j : ℕ) + g ≤ (w j : ℕ))
    (by simp [isCriticalNonGGapExcedanceAt_iff, isRExcedanceAt_iff])

/-- The finset of critical non-$g$-gap excedance positions of `w : Perm (Fin n)`. -/
def criticalNonGGapExcedanceSet (g : ℕ) {n : ℕ} (w : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (IsCriticalNonGGapExcedanceAt g w)

/-- Definitional expansion of `criticalNonGGapExcedanceSet`. -/
lemma criticalNonGGapExcedanceSet_def (g : ℕ) {n : ℕ} (w : Perm (Fin n)) :
    criticalNonGGapExcedanceSet g w = Finset.univ.filter (IsCriticalNonGGapExcedanceAt g w) := rfl

/-- Membership characterization of `criticalNonGGapExcedanceSet`. -/
@[simp, grind =]
theorem mem_criticalNonGGapExcedanceSet_iff (g : ℕ) {n : ℕ} (w : Perm (Fin n)) (i : Fin n) :
    i ∈ criticalNonGGapExcedanceSet g w ↔ IsCriticalNonGGapExcedanceAt g w i := by
  simp [criticalNonGGapExcedanceSet_def]

/-- When `1 ≤ g` and `0 < n`, every permutation `w : Perm (Fin n)` has at least one critical
non-$g$-gap excedance position (namely the leftmost non-$g$-gap excedance position). -/
theorem exists_isCriticalNonGGapExcedanceAt {g : ℕ} (hg : 1 ≤ g) {n : ℕ} (hn : 0 < n)
    (w : Perm (Fin n)) :
    ∃ i : Fin n, IsCriticalNonGGapExcedanceAt g w i := by
  let _ : DecidablePred (w.IsRExcedanceAt g) := instDecidablePredIsRExcedanceAt w g
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ¬ w.IsRExcedanceAt g i
  have hlast : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, isRExcedanceAt_iff]
    have hw : (w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℕ) < n :=
      (w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).isLt
    omega
  have hS : S.Nonempty := ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, hlast⟩
  let i₀ : Fin n := S.min' hS
  refine ⟨i₀, ?_⟩
  rw [isCriticalNonGGapExcedanceAt_iff]
  refine ⟨(Finset.mem_filter.mp (S.min'_mem hS)).2, fun j _ hji ↦ ?_⟩
  by_contra hj
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  exact absurd hji (not_lt_of_ge (S.min'_le j hjS))

/-- For `1 ≤ g` and `0 < n`, `criticalNonGGapExcedanceSet g w` is nonempty. -/
theorem criticalNonGGapExcedanceSet_nonempty {g : ℕ} (hg : 1 ≤ g) {n : ℕ} (hn : 0 < n)
    (w : Perm (Fin n)) :
    (criticalNonGGapExcedanceSet g w).Nonempty := by
  obtain ⟨i, hi⟩ := exists_isCriticalNonGGapExcedanceAt hg hn w
  exact ⟨i, (mem_criticalNonGGapExcedanceSet_iff g w i).mpr hi⟩

/-- The rightmost (largest) critical non-$g$-gap excedance position of `w : Perm (Fin n)`, for
`1 ≤ g` and `0 < n`. -/
def maxCriticalNonGGapPos {g : ℕ} (hg : 1 ≤ g) {n : ℕ} (hn : 0 < n) (w : Perm (Fin n)) : Fin n :=
  (criticalNonGGapExcedanceSet g w).max' (criticalNonGGapExcedanceSet_nonempty hg hn w)

/-- Definitional expansion of `maxCriticalNonGGapPos`. -/
lemma maxCriticalNonGGapPos_def {g : ℕ} (hg : 1 ≤ g) {n : ℕ} (hn : 0 < n) (w : Perm (Fin n)) :
    maxCriticalNonGGapPos hg hn w =
      (criticalNonGGapExcedanceSet g w).max' (criticalNonGGapExcedanceSet_nonempty hg hn w) :=
  rfl

/-- The rightmost critical non-$g$-gap excedance-letter `w (maxCriticalNonGGapPos hg hn w)`. -/
def maxCriticalNonGGapVal {g : ℕ} (hg : 1 ≤ g) {n : ℕ} (hn : 0 < n) (w : Perm (Fin n)) : Fin n :=
  w (maxCriticalNonGGapPos hg hn w)

/-- Definitional expansion of `maxCriticalNonGGapVal`. -/
lemma maxCriticalNonGGapVal_def {g : ℕ} (hg : 1 ≤ g) {n : ℕ} (hn : 0 < n) (w : Perm (Fin n)) :
    maxCriticalNonGGapVal hg hn w = w (maxCriticalNonGGapPos hg hn w) :=
  rfl

/-- `maxCriticalNonGGapPos hg hn w` belongs to `criticalNonGGapExcedanceSet g w`. -/
theorem maxCriticalNonGGapPos_mem {g : ℕ} (hg : 1 ≤ g) {n : ℕ} (hn : 0 < n) (w : Perm (Fin n)) :
    maxCriticalNonGGapPos hg hn w ∈ criticalNonGGapExcedanceSet g w := by
  rw [maxCriticalNonGGapPos_def]
  exact Finset.max'_mem _ _

/-- `maxCriticalNonGGapPos hg hn w` is a critical non-$g$-gap excedance position of `w`. -/
theorem isCritical_maxCriticalNonGGapPos {g : ℕ} (hg : 1 ≤ g) {n : ℕ} (hn : 0 < n)
    (w : Perm (Fin n)) :
    IsCriticalNonGGapExcedanceAt g w (maxCriticalNonGGapPos hg hn w) :=
  (mem_criticalNonGGapExcedanceSet_iff g w _).mp (maxCriticalNonGGapPos_mem hg hn w)

/-- Every critical non-$g$-gap excedance position `i` satisfies `i ≤ maxCriticalNonGGapPos`. -/
theorem le_maxCriticalNonGGapPos_of_isCritical {g : ℕ} (hg : 1 ≤ g) {n : ℕ} (hn : 0 < n)
    (w : Perm (Fin n)) {i : Fin n} (hi : IsCriticalNonGGapExcedanceAt g w i) :
    i ≤ maxCriticalNonGGapPos hg hn w := by
  rw [maxCriticalNonGGapPos_def]
  exact Finset.le_max' _ _ ((mem_criticalNonGGapExcedanceSet_iff g w i).mpr hi)

/-- If `i` is critical and no non-$g$-gap excedance position strictly to the right of `i` is
critical, then `maxCriticalNonGGapPos hg hn w = i`. -/
theorem eq_maxCriticalNonGGapPos_of_forall_gt_not_critical {g : ℕ} (hg : 1 ≤ g) {n : ℕ}
    (hn : 0 < n) (w : Perm (Fin n)) {i : Fin n} (hi : IsCriticalNonGGapExcedanceAt g w i)
    (hgt : ∀ j : Fin n, i < j → ¬ w.IsRExcedanceAt g j → ¬ IsCriticalNonGGapExcedanceAt g w j) :
    maxCriticalNonGGapPos hg hn w = i := by
  refine le_antisymm ?_ (le_maxCriticalNonGGapPos_of_isCritical hg hn w hi)
  refine le_of_not_gt fun him ↦ ?_
  have hm := isCritical_maxCriticalNonGGapPos hg hn w
  exact hgt _ him ((isCriticalNonGGapExcedanceAt_iff g w _).mp hm).1 hm

end CriticalNonGGap

/-! ### Non-vacuity computational witness on `Fin 5` -/

section Witnesses

/-- Concrete computational witness on `Fin 5` exercising `insertMaxPerm (Fin.last 4)`,
`sortedPosList`, `sortedByValPosList`, the forward value-replacement cycle, both Case 2 and
Case 3 right-shift cycles, and `maxCriticalNonGGapPos` / `maxCriticalNonGGapVal` for `g = 1`
and `g = 2`. -/
theorem cycleShift_witness :
    let σ₀ : Perm (Fin 4) := ofWord [1, 3, 2, 0] (by decide)
    let τ : Perm (Fin 5) := insertMaxPerm (Fin.last 4) σ₀
    let τ_fwd : Perm (Fin 5) := τ * (([0, 1] : List (Fin 5)) ++ [4]).formPerm
    let σ_shift : Perm (Fin 5) := ofWord [1, 0, 4, 3, 2] (by decide)
    let τ_shift : Perm (Fin 5) := σ_shift * (([1, 3] : List (Fin 5)) ++ [4]).reverse.formPerm
    let w : Perm (Fin 5) := ofWord [3, 2, 0, 4, 1] (by decide)
    τ 0 = 1 ∧ τ 4 = 4 ∧
      sortedPosList ({2, 4} : Finset (Fin 5)) = [2, 4] ∧
      sortedByValPosList w ({0, 1, 3} : Finset (Fin 5)) = [1, 0, 3] ∧
      ((([0, 1] : List (Fin 5)).toFinset).inversions τ_fwd).card =
        ((([0, 1] : List (Fin 5)).toFinset).inversions τ).card ∧
      ((([0, 1] : List (Fin 5)).toFinset).crossInversions τ_fwd ({2} : Finset (Fin 5))).card =
        ((([0, 1] : List (Fin 5)).toFinset).crossInversions τ ({2} : Finset (Fin 5))).card + 1 ∧
      ((([1, 3] ++ [4] : List (Fin 5)).toFinset).inversions τ_shift).card = 1 ∧
      ((([1, 3] ++ [4] : List (Fin 5)).tail.toFinset).inversions τ_shift).card =
        ((([1, 3] : List (Fin 5)).toFinset).inversions σ_shift).card ∧
      (({0} : Finset (Fin 5)).crossInversions τ_shift
        (([1, 3] ++ [4] : List (Fin 5)).tail.toFinset)).card = 1 ∧
      maxCriticalNonGGapPos (g := 1) (n := 5) (by omega) (by omega) w = 2 ∧
      maxCriticalNonGGapVal (g := 1) (n := 5) (by omega) (by omega) w = 0 ∧
      maxCriticalNonGGapPos (g := 2) (n := 5) (by omega) (by omega) w = 3 ∧
      maxCriticalNonGGapVal (g := 2) (n := 5) (by omega) (by omega) w = 4 := by
  dsimp only
  have hpos : sortedPosList ({2, 4} : Finset (Fin 5)) = [2, 4] := by
    rw [sortedPosList_def, show ({2, 4} : Finset (Fin 5)) = ([2, 4] : List (Fin 5)).toFinset by
      decide]
    exact (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)
  have hval : sortedByValPosList (ofWord [3, 2, 0, 4, 1] (by decide))
      ({0, 1, 3} : Finset (Fin 5)) = [1, 0, 3] := by
    rw [sortedByValPosList_def,
      show Finset.image (⇑(ofWord [3, 2, 0, 4, 1] (by decide))) ({0, 1, 3} : Finset (Fin 5)) =
        ([2, 3, 4] : List (Fin 5)).toFinset by decide,
      (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)]
    decide
  refine ⟨by decide, by decide, hpos, hval, ?_⟩
  simp only [maxCriticalNonGGapPos_def, maxCriticalNonGGapVal_def,
    criticalNonGGapExcedanceSet_def, Finset.inversions_eq_filter, Finset.crossInversions_def]
  decide

end Witnesses

end Papers.arxiv_2508_12717
