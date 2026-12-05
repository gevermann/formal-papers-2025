module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Lovász, "Choquet extension of
   non-monotone submodular setfunctions", arXiv:2504.18873, https://arxiv.org/abs/2504.18873.
   Original paper copyright (c) 2025 László Lovász, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2504_18873.BoundedVariation
public import Mathlib.Analysis.Convex.Function

import Mathlib.Data.Multiset.Basic

/-!
# Bounded Variation, Uncrossing, and Convexity for Submodular Setfunctions

This module proves that every bounded submodular setfunction on a set-algebra `(J, ℬ)` has
bounded variation, establishes its canonical decomposition via `lowerSup`, and characterizes
submodularity of `φ` by subadditivity and convexity of its Choquet extension `choquetExt hℬ φ`.

Starting from a chain `∅ = X₀ ⊆ X₁ ⊆ ⋯ ⊆ Xₙ = Set.univ` in `ℬ`, representing sets via the
disjoint atoms `X_{k+1} \ X_k` allows optimizing over all monotone chains in the generated
finite Boolean algebra that maximize variation first and total sum second. Such an optimal
chain cannot have a local valley, so its variation telescopes to at most
`2 * M - φ Set.univ - φ ∅` whenever `|φ S| ≤ M` on `ℬ` (`totalVariation_le_of_isSubmodularOn`,
`hasBoundedVariationOn_of_isSubmodularOn`).

For a bounded submodular setfunction `φ` with `φ ∅ = 0`, `lowerSup ℬ φ` provides an explicit
monotone-minus-monotone decomposition `choquetExt hℬ φ f = monoChoquet hℬ (lowerSup ℬ φ) f -
monoChoquet hℬ (lowerSup ℬ φ - φ) f` (`choquetExt_eq_lowerSup_decompose`). On nonnegative integer
combinations of indicators, `choquetExt` evaluates linearly along any chain
(`choquetExt_sum_indicator_eq_of_chain`) and satisfies the submodular uncrossing inequality
(`choquetExt_sum_indicator_le`), which by nested indicator approximation yields subadditivity
(`choquetExt_add_le`, `choquetExt_sum_le`) and equivalence between convexity of `choquetExt hℬ φ`
and submodularity of `φ` on `ℬ` (`convexOn_choquetExt_iff_isSubmodularOn`).

## Main declarations

- `Papers.arxiv_2504_18873.totalVariation_le_of_isSubmodularOn`,
  `Papers.arxiv_2504_18873.hasBoundedVariationOn_of_isSubmodularOn`: bounded variation and total
  variation bound for bounded submodular setfunctions on a set-algebra.
- `Papers.arxiv_2504_18873.isMonotoneOn_lowerSup_of_bdd`,
  `Papers.arxiv_2504_18873.isAntitoneOn_sub_lowerSup_of_isSubmodularOn`,
  `Papers.arxiv_2504_18873.choquetExt_eq_lowerSup_decompose`: monotone decomposition of
  bounded submodular setfunctions via `lowerSup`.
- `Papers.arxiv_2504_18873.exists_perm_antitone_of_chain`,
  `Papers.arxiv_2504_18873.choquetExt_sum_indicator_eq_of_chain`,
  `Papers.arxiv_2504_18873.choquetExt_sum_indicator_le`: chain evaluation identity and
  multiset-uncrossing inequality on integer combinations of indicators.
- `Papers.arxiv_2504_18873.choquetExt_add_le`,
  `Papers.arxiv_2504_18873.choquetExt_sum_le`,
  `Papers.arxiv_2504_18873.convexOn_choquetExt`,
  `Papers.arxiv_2504_18873.convexOn_choquetExt_iff_isSubmodularOn`: subadditivity and
  convexity characterization of submodularity.

## Source correspondence

Corresponds to `arXiv:2504.18873` (submitted 2025-04-26), `main.tex` Section 2 (paragraph
"Submodularity and bounded variation") and Section 3 ("Convexity"):
- `THM:SUBMOD-FINVAR`: `totalVariation_le_of_isSubmodularOn`,
  `hasBoundedVariationOn_of_isSubmodularOn`.
- `RE:DECOMPOSE`: `isMonotoneOn_lowerSup_of_bdd`,
  `isAntitoneOn_sub_lowerSup_of_isSubmodularOn`, `choquetExt_eq_lowerSup_decompose`.
- `LEM:SUBMOD-UNCROSS0`, `EQ:FBF`, `EQ:H-GROW`: `exists_perm_antitone_of_chain`,
  `choquetExt_sum_indicator_eq_of_chain`, `choquetExt_sum_indicator_le`.
- `THM:SUBMOD-UNCROSS2`: `choquetExt_add_le`, `choquetExt_sum_le`.
- `COR:SUBMOD-CONV`: `convexOn_choquetExt`, `convexOn_choquetExt_iff_isSubmodularOn`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2504_18873

section SubmodularFiniteVariation

private theorem sum_fin_sub_eq {α : Type*} [AddCommGroup α] :
    ∀ (n : ℕ) (g : Fin (n + 1) → α),
      (∑ i : Fin n, (g i.succ - g i.castSucc)) = g (Fin.last n) - g 0
  | 0, g => by simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_sub_eq n (fun i : Fin (n + 1) ↦ g i.castSucc)
    have h1 : (∑ i : Fin n, (g (Fin.castSucc i).succ - g (Fin.castSucc i).castSucc)) =
        ∑ i : Fin n, (g i.succ.castSucc - g i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [h1, ih, Fin.succ_last, Fin.castSucc_zero]
    abel

private theorem chainVariation_eq_sum {J : Type*} (φ : Set J → ℝ) {n : ℕ}
    (X : Fin (n + 1) → Set J) :
    chainVariation φ X = ∑ i : Fin n, |φ (X i.succ) - φ (X i.castSucc)| :=
  rfl

private def chainAtom {J : Type*} {n : ℕ} (X : Fin (n + 1) → Set J) (k : Fin n) : Set J :=
  X k.succ \ X k.castSucc

private def chainToSet {J : Type*} {n : ℕ} (X : Fin (n + 1) → Set J)
    (S : Finset (Fin n)) : Set J :=
  ⋃ k ∈ S, chainAtom X k

private theorem chainAtom_mem {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) {n : ℕ}
    {X : Fin (n + 1) → Set J} (hX : ∀ i, X i ∈ ℬ) (k : Fin n) :
    chainAtom X k ∈ ℬ :=
  hℬ.sdiff_mem (hX k.succ) (hX k.castSucc)

private theorem chainToSet_mem {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) {n : ℕ}
    {X : Fin (n + 1) → Set J} (hX : ∀ i, X i ∈ ℬ) (S : Finset (Fin n)) :
    chainToSet X S ∈ ℬ :=
  hℬ.biUnion_mem S fun k _ ↦ chainAtom_mem hℬ hX k

private theorem chainToSet_empty {J : Type*} {n : ℕ} (X : Fin (n + 1) → Set J) :
    chainToSet X ∅ = ∅ := by
  simp [chainToSet]

private theorem chainToSet_union {J : Type*} {n : ℕ} (X : Fin (n + 1) → Set J)
    (S T : Finset (Fin n)) :
    chainToSet X (S ∪ T) = chainToSet X S ∪ chainToSet X T := by
  ext x
  simp only [chainToSet, Finset.mem_union, Set.mem_iUnion, exists_prop, Set.mem_union]
  constructor
  · rintro ⟨k, hk | hk, hxk⟩
    · exact Or.inl ⟨k, hk, hxk⟩
    · exact Or.inr ⟨k, hk, hxk⟩
  · rintro (⟨k, hk, hxk⟩ | ⟨k, hk, hxk⟩)
    · exact ⟨k, Or.inl hk, hxk⟩
    · exact ⟨k, Or.inr hk, hxk⟩

private theorem chainAtom_disjoint {J : Type*} {n : ℕ} {X : Fin (n + 1) → Set J}
    (hmono : Monotone X) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    Disjoint (chainAtom X k₁) (chainAtom X k₂) := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ hx₂.2 ?_
    have hle : k₁.succ ≤ k₂.castSucc := Fin.le_def.2 (by simp; omega)
    exact hmono hle hx₁.1
  · refine Set.disjoint_right.2 fun x hx₂ hx₁ ↦ hx₁.2 ?_
    have hle : k₂.succ ≤ k₁.castSucc := Fin.le_def.2 (by simp; omega)
    exact hmono hle hx₂.1

private theorem chainToSet_inter {J : Type*} {n : ℕ} {X : Fin (n + 1) → Set J}
    (hmono : Monotone X) (S T : Finset (Fin n)) :
    chainToSet X (S ∩ T) = chainToSet X S ∩ chainToSet X T := by
  ext x
  simp only [chainToSet, Finset.mem_inter, Set.mem_iUnion, exists_prop, Set.mem_inter_iff]
  constructor
  · rintro ⟨k, ⟨hkS, hkT⟩, hxk⟩
    exact ⟨⟨k, hkS, hxk⟩, ⟨k, hkT, hxk⟩⟩
  · rintro ⟨⟨k₁, hk₁, hxk₁⟩, ⟨k₂, hk₂, hxk₂⟩⟩
    by_cases heq : k₁ = k₂
    · subst heq
      exact ⟨k₁, ⟨hk₁, hk₂⟩, hxk₁⟩
    · exact False.elim ((chainAtom_disjoint hmono heq).notMem_of_mem_left hxk₁ hxk₂)

private theorem chainToSet_eq_chain {J : Type*} {ℬ : Set (Set J)} {n : ℕ}
    {X : Fin (n + 1) → Set J} (hX : IsChainOn ℬ Set.univ X) (i : Fin (n + 1)) :
    X i = chainToSet X (Finset.univ.filter fun k : Fin n ↦ k.castSucc < i) := by
  classical
  ext x
  simp only [chainToSet, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion,
    exists_prop]
  constructor
  · intro hxi
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j : Fin (n + 1) ↦ x ∈ X j
    have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hxi⟩
    let j : Fin (n + 1) := S.min' ⟨i, hiS⟩
    have hjS : j ∈ S := S.min'_mem ⟨i, hiS⟩
    have hxj : x ∈ X j := (Finset.mem_filter.1 hjS).2
    have hji : j ≤ i := S.min'_le i hiS
    have hj0 : j ≠ 0 := by
      intro h0
      rw [h0, hX.zero] at hxj
      exact Set.notMem_empty x hxj
    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
    let k : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hkj : k.castSucc < j := Fin.lt_def.2 (by change j.val - 1 < j.val; omega)
    have hks : k.succ = j := Fin.ext (by simp [k]; omega)
    have hk_not : x ∉ X k.castSucc := by
      intro hx
      have hkS : k.castSucc ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
      exact hkj.not_ge (S.min'_le k.castSucc hkS)
    refine ⟨k, lt_of_lt_of_le hkj hji, ?_⟩
    simpa [chainAtom, hks] using ⟨hxj, hk_not⟩
  · rintro ⟨k, hki, hxk⟩
    have hle : k.succ ≤ i := Fin.le_def.2 (by simp [Fin.lt_def] at hki ⊢; omega)
    exact hX.mono hle hxk.1

private theorem chainToSet_univ {J : Type*} {ℬ : Set (Set J)} {n : ℕ}
    {X : Fin (n + 1) → Set J} (hX : IsChainOn ℬ Set.univ X) :
    chainToSet X Finset.univ = Set.univ := by
  have h := chainToSet_eq_chain hX (Fin.last n)
  rw [hX.last] at h
  have hfilt : (Finset.univ.filter fun k : Fin n ↦ k.castSucc < Fin.last n) = Finset.univ := by
    ext k
    simp [Fin.castSucc_lt_last]
  rw [hfilt] at h
  exact h.symm

private theorem unimodal_chainVariation_le {n : ℕ} (a : Fin (n + 1) → ℝ)
    (hno_valley : ∀ (i : Fin (n + 1)) (hi0 : 0 < i.val) (hin : i.val < n),
      ¬ (a i ≤ a ⟨i.val - 1, by have := i.isLt; omega⟩ ∧ a i ≤ a ⟨i.val + 1, by omega⟩ ∧
          (a i < a ⟨i.val - 1, by have := i.isLt; omega⟩ ∨
            a i < a ⟨i.val + 1, by omega⟩))) :
    ∃ j : Fin (n + 1),
      (∑ k : Fin n, |a k.succ - a k.castSucc|) = 2 * a j - a (Fin.last n) - a 0 := by
  classical
  obtain ⟨j, _, hj_max⟩ := Finset.univ.exists_max_image a Finset.univ_nonempty
  have hleft : ∀ p q : Fin (n + 1), p ≤ q → q ≤ j → a p ≤ a q := by
    intro p q hpq hqj
    by_contra! hqp
    let I : Finset (Fin (n + 1)) := Finset.Icc p j
    have hqI : q ∈ I := Finset.mem_Icc.2 ⟨hpq, hqj⟩
    obtain ⟨m₀, _, hm₀_min⟩ := I.exists_min_image a ⟨q, hqI⟩
    let Mset : Finset (Fin (n + 1)) := I.filter fun k ↦ a k = a m₀
    have hM_ne : Mset.Nonempty := ⟨m₀, Finset.mem_filter.2 ⟨‹m₀ ∈ I›, rfl⟩⟩
    let m : Fin (n + 1) := Mset.min' hM_ne
    have hmM : m ∈ Mset := Mset.min'_mem hM_ne
    have hmI : m ∈ I := (Finset.mem_filter.1 hmM).1
    have hma : a m = a m₀ := (Finset.mem_filter.1 hmM).2
    have hm_min : ∀ k ∈ I, a m ≤ a k := fun k hk ↦ hma ▸ hm₀_min k hk
    have hpm : p < m := by
      refine lt_of_le_of_ne (Finset.mem_Icc.1 hmI).1 fun hpeq ↦ ?_
      have hle : a m ≤ a q := hm_min q hqI
      rw [← hpeq] at hle
      linarith
    have hmj : m < j := by
      refine lt_of_le_of_ne (Finset.mem_Icc.1 hmI).2 fun hmjeq ↦ ?_
      have hle : a m ≤ a q := hm_min q hqI
      have hpj : a p ≤ a j := hj_max p (Finset.mem_univ p)
      rw [hmjeq] at hle
      linarith
    have hm0 : 0 < m.val := by have : p.val < m.val := hpm; omega
    have hmn : m.val < n := by have : m.val < j.val := hmj; have := j.isLt; omega
    let mPrev : Fin (n + 1) := ⟨m.val - 1, by have := m.isLt; omega⟩
    let mNext : Fin (n + 1) := ⟨m.val + 1, by omega⟩
    have hmPrev_I : mPrev ∈ I := Finset.mem_Icc.2
      ⟨Fin.le_def.2 (by dsimp [mPrev]; have : p.val < m.val := hpm; omega),
       Fin.le_def.2 (by dsimp [mPrev]; have : m.val < j.val := hmj; omega)⟩
    have hmNext_I : mNext ∈ I := Finset.mem_Icc.2
      ⟨Fin.le_def.2 (by dsimp [mNext]; have : p.val < m.val := hpm; omega),
       Fin.le_def.2 (by dsimp [mNext]; have : m.val < j.val := hmj; omega)⟩
    have hle_prev : a m ≤ a mPrev := hm_min mPrev hmPrev_I
    have hle_next : a m ≤ a mNext := hm_min mNext hmNext_I
    have hlt_prev : a m < a mPrev := by
      refine lt_of_le_of_ne hle_prev fun heq ↦ ?_
      have hmPrev_M : mPrev ∈ Mset := Finset.mem_filter.2 ⟨hmPrev_I, heq.symm.trans hma⟩
      have hmle : m ≤ mPrev := Mset.min'_le mPrev hmPrev_M
      have hlt : mPrev < m := Fin.lt_def.2 (by dsimp [mPrev]; omega)
      exact hlt.not_ge hmle
    exact hno_valley m hm0 hmn ⟨hle_prev, hle_next, Or.inl hlt_prev⟩
  have hright : ∀ p q : Fin (n + 1), j ≤ p → p ≤ q → a q ≤ a p := by
    intro p q hjp hpq
    by_contra! hpq_lt
    let I : Finset (Fin (n + 1)) := Finset.Icc j q
    have hpI : p ∈ I := Finset.mem_Icc.2 ⟨hjp, hpq⟩
    obtain ⟨m₀, _, hm₀_min⟩ := I.exists_min_image a ⟨p, hpI⟩
    let Mset : Finset (Fin (n + 1)) := I.filter fun k ↦ a k = a m₀
    have hM_ne : Mset.Nonempty := ⟨m₀, Finset.mem_filter.2 ⟨‹m₀ ∈ I›, rfl⟩⟩
    let m : Fin (n + 1) := Mset.max' hM_ne
    have hmM : m ∈ Mset := Mset.max'_mem hM_ne
    have hmI : m ∈ I := (Finset.mem_filter.1 hmM).1
    have hma : a m = a m₀ := (Finset.mem_filter.1 hmM).2
    have hm_min : ∀ k ∈ I, a m ≤ a k := fun k hk ↦ hma ▸ hm₀_min k hk
    have hjm : j < m := by
      refine lt_of_le_of_ne (Finset.mem_Icc.1 hmI).1 fun hjeq ↦ ?_
      have hle : a m ≤ a p := hm_min p hpI
      have hqj : a q ≤ a j := hj_max q (Finset.mem_univ q)
      rw [← hjeq] at hle
      linarith
    have hmq : m < q := by
      refine lt_of_le_of_ne (Finset.mem_Icc.1 hmI).2 fun hqeq ↦ ?_
      have hle : a m ≤ a p := hm_min p hpI
      rw [hqeq] at hle
      linarith
    have hm0 : 0 < m.val := by have : j.val < m.val := hjm; omega
    have hmn : m.val < n := by have : m.val < q.val := hmq; have := q.isLt; omega
    let mPrev : Fin (n + 1) := ⟨m.val - 1, by have := m.isLt; omega⟩
    let mNext : Fin (n + 1) := ⟨m.val + 1, by omega⟩
    have hmPrev_I : mPrev ∈ I := Finset.mem_Icc.2
      ⟨Fin.le_def.2 (by dsimp [mPrev]; have : j.val < m.val := hjm; omega),
       Fin.le_def.2 (by dsimp [mPrev]; have : m.val < q.val := hmq; omega)⟩
    have hmNext_I : mNext ∈ I := Finset.mem_Icc.2
      ⟨Fin.le_def.2 (by dsimp [mNext]; have : j.val < m.val := hjm; omega),
       Fin.le_def.2 (by dsimp [mNext]; have : m.val < q.val := hmq; omega)⟩
    have hle_prev : a m ≤ a mPrev := hm_min mPrev hmPrev_I
    have hle_next : a m ≤ a mNext := hm_min mNext hmNext_I
    have hlt_next : a m < a mNext := by
      refine lt_of_le_of_ne hle_next fun heq ↦ ?_
      have hmNext_M : mNext ∈ Mset := Finset.mem_filter.2 ⟨hmNext_I, heq.symm.trans hma⟩
      have hmle : mNext ≤ m := Mset.le_max' mNext hmNext_M
      have hlt : m < mNext := Fin.lt_def.2 (by simp [mNext])
      exact hlt.not_ge hmle
    exact hno_valley m hm0 hmn ⟨hle_prev, hle_next, Or.inr hlt_next⟩
  refine ⟨j, ?_⟩
  let b : Fin (n + 1) → ℝ := fun i ↦ if i ≤ j then a i else 2 * a j - a i
  have hterm : ∀ k : Fin n, |a k.succ - a k.castSucc| = b k.succ - b k.castSucc := by
    intro k
    rcases le_or_gt k.succ j with hkj | hjk
    · have hk0 : k.castSucc ≤ j := le_trans k.castSucc_le_succ hkj
      have hle : a k.castSucc ≤ a k.succ := hleft k.castSucc k.succ k.castSucc_le_succ hkj
      simp only [b, hkj, hk0, ite_true]
      exact abs_of_nonneg (sub_nonneg.2 hle)
    · have hk0 : j ≤ k.castSucc := Fin.le_def.2 (by simp [Fin.lt_def] at hjk ⊢; omega)
      have hle : a k.succ ≤ a k.castSucc := hright k.castSucc k.succ hk0 k.castSucc_le_succ
      have habs : |a k.succ - a k.castSucc| = a k.castSucc - a k.succ := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
      rw [habs]
      have hns : ¬ k.succ ≤ j := not_le_of_gt hjk
      simp only [b, hns, ↓reduceIte]
      split_ifs with hkc
      · have heq : k.castSucc = j := le_antisymm hkc hk0
        rw [heq]
        ring
      · ring
  have hsum : (∑ k : Fin n, |a k.succ - a k.castSucc|) = b (Fin.last n) - b 0 := by
    simp_rw [hterm]
    exact sum_fin_sub_eq n b
  rw [hsum]
  have hb0 : b 0 = a 0 := by simp [b, Fin.zero_le j]
  have hbn : b (Fin.last n) = 2 * a j - a (Fin.last n) := by
    dsimp [b]
    split_ifs with hnj
    · have heq : j = Fin.last n := le_antisymm (Fin.le_last j) hnj
      rw [heq]
      ring
    · rfl
  rw [hb0, hbn]

/-- Every chain variation on `Set.univ` for a bounded submodular setfunction on a set-algebra
`ℬ` is at most `2 * M - φ Set.univ - φ ∅`. -/
theorem chainVariation_le_of_isSubmodularOn {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} {M : ℝ} (hbdd : ∀ S ∈ ℬ, |φ S| ≤ M) (hsub : IsSubmodularOn ℬ φ)
    {n : ℕ} {X : Fin (n + 1) → Set J} (hX : IsChainOn ℬ Set.univ X) :
    chainVariation φ X ≤ 2 * M - φ Set.univ - φ ∅ := by
  classical
  let 𝒞 : Finset (Fin (n + 1) → Finset (Fin n)) :=
    Finset.univ.filter fun Y ↦ Y 0 = ∅ ∧ Y (Fin.last n) = Finset.univ ∧ Monotone Y
  let Y₀ : Fin (n + 1) → Finset (Fin n) :=
    fun i ↦ Finset.univ.filter fun k : Fin n ↦ k.castSucc < i
  have hY₀_mem : Y₀ ∈ 𝒞 := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · ext k; simp [Y₀]
    · ext k; simp [Y₀, Fin.castSucc_lt_last]
    · intro i₁ i₂ hi k hk
      simp only [Y₀, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_lt_of_le hk hi
  have h𝒞_ne : 𝒞.Nonempty := ⟨Y₀, hY₀_mem⟩
  obtain ⟨Y₁, hY₁, hmax₁⟩ := 𝒞.exists_max_image (fun Y ↦ chainVariation φ (chainToSet X ∘ Y)) h𝒞_ne
  let V : ℝ := chainVariation φ (chainToSet X ∘ Y₁)
  let 𝒞₁ : Finset (Fin (n + 1) → Finset (Fin n)) :=
    𝒞.filter fun Y ↦ chainVariation φ (chainToSet X ∘ Y) = V
  have h𝒞₁_ne : 𝒞₁.Nonempty := ⟨Y₁, Finset.mem_filter.2 ⟨hY₁, rfl⟩⟩
  obtain ⟨Y, hY, hmax₂⟩ :=
    𝒞₁.exists_max_image (fun Y ↦ ∑ i : Fin (n + 1), φ (chainToSet X (Y i))) h𝒞₁_ne
  have hY_𝒞 : Y ∈ 𝒞 := (Finset.mem_filter.1 hY).1
  have hY_var : chainVariation φ (chainToSet X ∘ Y) = V := (Finset.mem_filter.1 hY).2
  have hY_prop := (Finset.mem_filter.1 hY_𝒞).2
  have hY0 : Y 0 = ∅ := hY_prop.1
  have hYlast : Y (Fin.last n) = Finset.univ := hY_prop.2.1
  have hYmono : Monotone Y := hY_prop.2.2
  have hX_le_V : chainVariation φ X ≤ V := by
    have hcomp : chainToSet X ∘ Y₀ = X := funext fun i ↦ (chainToSet_eq_chain hX i).symm
    have hcv : chainVariation φ X = chainVariation φ (chainToSet X ∘ Y₀) := by rw [hcomp]
    rw [hcv]
    exact hmax₁ Y₀ hY₀_mem
  let a : Fin (n + 1) → ℝ := fun i ↦ φ (chainToSet X (Y i))
  have hno_valley : ∀ (i : Fin (n + 1)) (hi0 : 0 < i.val) (hin : i.val < n),
      ¬ (a i ≤ a ⟨i.val - 1, by have := i.isLt; omega⟩ ∧ a i ≤ a ⟨i.val + 1, by omega⟩ ∧
          (a i < a ⟨i.val - 1, by have := i.isLt; omega⟩ ∨
            a i < a ⟨i.val + 1, by omega⟩)) := by
    intro i hi0 hin ⟨hle_prev, hle_next, hstrict⟩
    let iPrev : Fin (n + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
    let iNext : Fin (n + 1) := ⟨i.val + 1, by omega⟩
    let S' : Finset (Fin n) := Y iPrev ∪ (Y iNext \ Y i)
    let Y' : Fin (n + 1) → Finset (Fin n) := Function.update Y i S'
    have h_iPrev_lt : iPrev < i := Fin.lt_def.2 (by dsimp [iPrev]; omega)
    have h_i_lt_iNext : i < iNext := Fin.lt_def.2 (by simp [iNext])
    have hY'0 : Y' 0 = ∅ := by
      have h0i : (0 : Fin (n + 1)) ≠ i := fun h ↦ by
        have := congrArg Fin.val h
        simp at this
        omega
      dsimp [Y']
      rw [Function.update_of_ne h0i, hY0]
    have hY'last : Y' (Fin.last n) = Finset.univ := by
      have hni : Fin.last n ≠ i := fun h ↦ by
        have := congrArg Fin.val h
        simp only [Fin.val_last] at this
        omega
      dsimp [Y']
      rw [Function.update_of_ne hni, hYlast]
    have hY'mono : Monotone Y' := by
      have h_prev_S' : Y iPrev ⊆ S' := Finset.subset_union_left
      have h_S'_next : S' ⊆ Y iNext :=
        Finset.union_subset (hYmono (le_trans h_iPrev_lt.le h_i_lt_iNext.le))
          Finset.sdiff_subset
      intro p q hpq
      dsimp [Y']
      by_cases hpi : p = i <;> by_cases hqi : q = i
      · subst hpi hqi; exact Subset.rfl
      · have hlt : i < q := lt_of_le_of_ne (hpi ▸ hpq) (Ne.symm hqi)
        have h_next_le : iNext ≤ q := Fin.le_def.2 (by
          have : i.val < q.val := hlt
          dsimp [iNext]; omega)
        rw [hpi, Function.update_self, Function.update_of_ne hqi]
        exact h_S'_next.trans (hYmono h_next_le)
      · have hlt : p < i := lt_of_le_of_ne (hqi ▸ hpq) hpi
        have h_le_prev : p ≤ iPrev := Fin.le_def.2 (by
          have : p.val < i.val := hlt
          dsimp [iPrev]; omega)
        rw [hqi, Function.update_of_ne hpi, Function.update_self]
        exact (hYmono h_le_prev).trans h_prev_S'
      · rw [Function.update_of_ne hpi, Function.update_of_ne hqi]
        exact hYmono hpq
    have hY'_mem : Y' ∈ 𝒞 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hY'0, hY'last, hY'mono⟩
    have hun_eq : Y i ∪ S' = Y iNext := by
      ext k
      simp only [S', Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (hk | hk | ⟨hk, _⟩)
        · exact hYmono h_i_lt_iNext.le hk
        · exact hYmono (le_trans h_iPrev_lt.le h_i_lt_iNext.le) hk
        · exact hk
      · intro hk
        by_cases hki : k ∈ Y i
        · exact Or.inl hki
        · exact Or.inr (Or.inr ⟨hk, hki⟩)
    have hin_eq : Y i ∩ S' = Y iPrev := by
      ext k
      simp only [S', Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hki, hk_prev | ⟨_, hnot⟩⟩
        · exact hk_prev
        · exact False.elim (hnot hki)
      · intro hk_prev
        exact ⟨hYmono h_iPrev_lt.le hk_prev, Or.inl hk_prev⟩
    have hsub_step : a iNext + a iPrev ≤ a i + φ (chainToSet X S') := by
      have h1 := hsub (chainToSet_mem hℬ hX.mem (Y i)) (chainToSet_mem hℬ hX.mem S')
      rw [← chainToSet_union, hun_eq, ← chainToSet_inter hX.mono, hin_eq] at h1
      exact h1
    have hlt_S' : a i < φ (chainToSet X S') := by
      rcases hstrict with hlt | hlt <;> linarith
    have hle_prev_S' : a iPrev ≤ φ (chainToSet X S') := by linarith
    have hle_next_S' : a iNext ≤ φ (chainToSet X S') := by linarith
    have hvar_ge : V ≤ chainVariation φ (chainToSet X ∘ Y') := by
      rw [← hY_var, chainVariation_eq_sum, chainVariation_eq_sum]
      let k₁ : Fin n := ⟨i.val - 1, by omega⟩
      let k₂ : Fin n := ⟨i.val, hin⟩
      have hk₁₂ : k₁ ≠ k₂ := fun h ↦ by
        have := congrArg Fin.val h
        simp only [k₁, k₂] at this
        omega
      have hk₁_cast : k₁.castSucc = iPrev := Fin.ext (by simp [k₁, iPrev])
      have hk₁_succ : k₁.succ = i := Fin.ext (by simp [k₁]; omega)
      have hk₂_cast : k₂.castSucc = i := Fin.ext (by simp [k₂])
      have hk₂_succ : k₂.succ = iNext := Fin.ext (by simp [k₂, iNext])
      let P : Finset (Fin n) := {k₁, k₂}
      let fY : Fin n → ℝ := fun k ↦
        |φ (chainToSet X (Y k.succ)) - φ (chainToSet X (Y k.castSucc))|
      let fY' : Fin n → ℝ := fun k ↦
        |φ (chainToSet X (Y' k.succ)) - φ (chainToSet X (Y' k.castSucc))|
      have hsplit1 : (∑ k : Fin n, fY k) =
          (∑ k ∈ Finset.univ \ P, fY k) + ∑ k ∈ P, fY k :=
        (Finset.sum_sdiff (Finset.subset_univ P)).symm
      have hsplit2 : (∑ k : Fin n, fY' k) =
          (∑ k ∈ Finset.univ \ P, fY' k) + ∑ k ∈ P, fY' k :=
        (Finset.sum_sdiff (Finset.subset_univ P)).symm
      have htail : (∑ k ∈ Finset.univ \ P, fY k) = ∑ k ∈ Finset.univ \ P, fY' k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkP : k ∉ P := (Finset.mem_sdiff.1 hk).2
        have hk1 : k ≠ k₁ := fun h ↦ hkP (Finset.mem_insert.2 (Or.inl h))
        have hk2 : k ≠ k₂ := fun h ↦ hkP (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h)))
        have hks : k.succ ≠ i := fun h ↦ hk1 (Fin.ext (by
          have := congrArg Fin.val h
          simp only [Fin.val_succ] at this
          simp [k₁]; omega))
        have hkc : k.castSucc ≠ i := fun h ↦ hk2 (Fin.ext (by
          have := congrArg Fin.val h
          simp only [Fin.val_castSucc] at this
          simp [k₂]; omega))
        simp [fY, fY', Y', Function.update_of_ne hks, Function.update_of_ne hkc]
      have hP_le : (∑ k ∈ P, fY k) ≤ ∑ k ∈ P, fY' k := by
        rw [Finset.sum_pair hk₁₂, Finset.sum_pair hk₁₂]
        have hY'_iPrev : Y' iPrev = Y iPrev := by
          dsimp [Y']
          rw [Function.update_of_ne (ne_of_lt h_iPrev_lt)]
        have hY'_iNext : Y' iNext = Y iNext := by
          dsimp [Y']
          rw [Function.update_of_ne (ne_of_gt h_i_lt_iNext)]
        have hfY1 : fY k₁ = a iPrev - a i := by
          simp only [fY, hk₁_cast, hk₁_succ, a]
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle_prev)]
        have hfY2 : fY k₂ = a iNext - a i := by
          simp only [fY, hk₂_cast, hk₂_succ, a]
          exact abs_of_nonneg (sub_nonneg.2 hle_next)
        have hfY'1 : fY' k₁ = φ (chainToSet X S') - a iPrev := by
          simp only [fY', hk₁_cast, hk₁_succ, hY'_iPrev, Y', Function.update_self, a]
          exact abs_of_nonneg (sub_nonneg.2 hle_prev_S')
        have hfY'2 : fY' k₂ = φ (chainToSet X S') - a iNext := by
          simp only [fY', hk₂_cast, hk₂_succ, hY'_iNext, Y', Function.update_self, a]
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle_next_S')]
        rw [hfY1, hfY2, hfY'1, hfY'2]
        linarith
      change (∑ k : Fin n, fY k) ≤ ∑ k : Fin n, fY' k
      linarith
    have hvar_eq : chainVariation φ (chainToSet X ∘ Y') = V :=
      le_antisymm (hmax₁ Y' hY'_mem) hvar_ge
    have hY'_𝒞₁ : Y' ∈ 𝒞₁ := Finset.mem_filter.2 ⟨hY'_mem, hvar_eq⟩
    have hsum_le : (∑ k : Fin (n + 1), φ (chainToSet X (Y' k))) ≤
        ∑ k : Fin (n + 1), φ (chainToSet X (Y k)) := hmax₂ Y' hY'_𝒞₁
    have hsum_lt : (∑ k : Fin (n + 1), φ (chainToSet X (Y k))) <
        ∑ k : Fin (n + 1), φ (chainToSet X (Y' k)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun k ↦ φ (chainToSet X (Y' k))) (Finset.mem_univ i)]
      have htail : (∑ k ∈ Finset.univ.erase i, φ (chainToSet X (Y' k))) =
          ∑ k ∈ Finset.univ.erase i, φ (chainToSet X (Y k)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        dsimp [Y']
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [htail]
      simp only [Y', Function.update_self]
      change a i + _ < φ (chainToSet X S') + _
      linarith
    linarith
  obtain ⟨j, hj_eq⟩ := unimodal_chainVariation_le a hno_valley
  have hj_mem : chainToSet X (Y j) ∈ ℬ := chainToSet_mem hℬ hX.mem (Y j)
  have haj_le : a j ≤ M := (abs_le.1 (hbdd _ hj_mem)).2
  have ha0 : a 0 = φ ∅ := by
    simp only [a, hY0, chainToSet_empty]
  have halast : a (Fin.last n) = φ Set.univ := by
    simp only [a, hYlast, chainToSet_univ hX]
  have hV_eq : V = 2 * a j - φ Set.univ - φ ∅ := by
    rw [← hY_var, chainVariation_eq_sum]
    simpa [a, ha0, halast] using hj_eq
  linarith

/-- Every bounded submodular setfunction on a set-algebra `ℬ` has bounded variation on `ℬ`. -/
theorem hasBoundedVariationOn_of_isSubmodularOn {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ} (hbdd : ∃ M : ℝ, ∀ S ∈ ℬ, |φ S| ≤ M)
    (hsub : IsSubmodularOn ℬ φ) :
    HasBoundedVariationOn ℬ φ := by
  obtain ⟨M, hM⟩ := hbdd
  exact ⟨2 * M - φ Set.univ - φ ∅,
    fun _ _ hX ↦ chainVariation_le_of_isSubmodularOn hℬ hM hsub hX⟩

/-- Total variation bound for a bounded submodular setfunction on a set-algebra `ℬ`:
`totalVariation ℬ φ ≤ 2 * M - φ Set.univ - φ ∅` whenever `|φ S| ≤ M` on `ℬ`. -/
theorem totalVariation_le_of_isSubmodularOn {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} {M : ℝ} (hbdd : ∀ S ∈ ℬ, |φ S| ≤ M) (hsub : IsSubmodularOn ℬ φ) :
    totalVariation ℬ φ ≤ 2 * M - φ Set.univ - φ ∅ :=
  totalVariation_le hℬ fun _ _ hX ↦ chainVariation_le_of_isSubmodularOn hℬ hbdd hsub hX

end SubmodularFiniteVariation

section LowerSupDecomposition

private theorem bddAbove_lowerSup_image_of_bdd {J : Type*} {ℬ : Set (Set J)} {φ : Set J → ℝ}
    (hbdd : ∃ M : ℝ, ∀ S ∈ ℬ, |φ S| ≤ M) (X : Set J) :
    BddAbove (φ '' {Y ∈ ℬ | Y ⊆ X}) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M, ?_⟩
  rintro _ ⟨Y, ⟨hY, _⟩, rfl⟩
  exact (abs_le.1 (hM Y hY)).2

private theorem le_lowerSup_of_mem_of_bdd {J : Type*} {ℬ : Set (Set J)} {φ : Set J → ℝ}
    (hbdd : ∃ M : ℝ, ∀ S ∈ ℬ, |φ S| ≤ M) {X Y : Set J} (hY : Y ∈ ℬ) (hYX : Y ⊆ X) :
    φ Y ≤ lowerSup ℬ φ X := by
  rw [lowerSup_def]
  exact le_csSup (bddAbove_lowerSup_image_of_bdd hbdd X) ⟨Y, ⟨hY, hYX⟩, rfl⟩

/-- The lower-supremum extension `lowerSup ℬ φ` always agrees with `φ` on `∅`. -/
@[simp] theorem lowerSup_empty {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    (φ : Set J → ℝ) :
    lowerSup ℬ φ ∅ = φ ∅ := by
  rw [lowerSup_def]
  have himg : φ '' {Y ∈ ℬ | Y ⊆ ∅} = {φ ∅} := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.subset_empty_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Y, ⟨_, rfl⟩, rfl⟩
      rfl
    · rintro rfl
      exact ⟨∅, ⟨hℬ.empty_mem, rfl⟩, rfl⟩
  rw [himg, csSup_singleton]

/-- For any bounded setfunction on a set-algebra `ℬ`, `lowerSup ℬ φ` is monotone increasing on
all subsets of `J`. -/
theorem monotone_lowerSup_of_bdd {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hbdd : ∃ M : ℝ, ∀ S ∈ ℬ, |φ S| ≤ M) :
    Monotone (lowerSup ℬ φ) := by
  intro X₁ X₂ hX
  refine lowerSup_le hℬ fun Y hY hYX₁ ↦ ?_
  exact le_lowerSup_of_mem_of_bdd hbdd hY (hYX₁.trans hX)

/-- For any bounded setfunction on a set-algebra `ℬ`, `lowerSup ℬ φ` is monotone increasing on
`ℬ`. -/
theorem isMonotoneOn_lowerSup_of_bdd {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hbdd : ∃ M : ℝ, ∀ S ∈ ℬ, |φ S| ≤ M) :
    IsMonotoneOn ℬ (lowerSup ℬ φ) :=
  fun _ _ _ _ hXY ↦ monotone_lowerSup_of_bdd hℬ hbdd hXY

/-- For a bounded submodular setfunction `φ` on a set-algebra `ℬ`, `φ - lowerSup ℬ φ` is
antitone on `ℬ`. -/
theorem isAntitoneOn_sub_lowerSup_of_isSubmodularOn {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ} (hbdd : ∃ M : ℝ, ∀ S ∈ ℬ, |φ S| ≤ M)
    (hsub : IsSubmodularOn ℬ φ) :
    ∀ ⦃S T : Set J⦄, S ∈ ℬ → T ∈ ℬ → S ⊆ T →
      φ T - lowerSup ℬ φ T ≤ φ S - lowerSup ℬ φ S := by
  intro S T hS hT hST
  have hls : lowerSup ℬ φ S ≤ lowerSup ℬ φ T + φ S - φ T := by
    refine lowerSup_le hℬ fun Y hY hYS ↦ ?_
    let Z : Set J := Y ∪ (T \ S)
    have hZ_mem : Z ∈ ℬ := hℬ.union_mem hY (hℬ.sdiff_mem hT hS)
    have hZ_sub : Z ⊆ T := Set.union_subset (hYS.trans hST) Set.sdiff_subset
    have hZS_un : Z ∪ S = T := by
      ext x
      simp only [Z, Set.mem_union, Set.mem_sdiff]
      constructor
      · rintro ((hxY | ⟨hxT, _⟩) | hxS)
        · exact hST (hYS hxY)
        · exact hxT
        · exact hST hxS
      · intro hxT
        by_cases hxS : x ∈ S
        · exact Or.inr hxS
        · exact Or.inl (Or.inr ⟨hxT, hxS⟩)
    have hZS_in : Z ∩ S = Y := by
      ext x
      simp only [Z, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
      constructor
      · rintro ⟨hxY | ⟨_, hnot⟩, hxS⟩
        · exact hxY
        · exact False.elim (hnot hxS)
      · intro hxY
        exact ⟨Or.inl hxY, hYS hxY⟩
    have hsm := hsub hZ_mem hS
    rw [hZS_un, hZS_in] at hsm
    have hZ_le : φ Z ≤ lowerSup ℬ φ T := le_lowerSup_of_mem_of_bdd hbdd hZ_mem hZ_sub
    linarith
  linarith

/-- For a bounded submodular setfunction `φ` on a set-algebra `ℬ`, `lowerSup ℬ φ - φ` is
monotone increasing on `ℬ`. -/
theorem isMonotoneOn_lowerSup_sub_of_isSubmodularOn {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ} (hbdd : ∃ M : ℝ, ∀ S ∈ ℬ, |φ S| ≤ M)
    (hsub : IsSubmodularOn ℬ φ) :
    IsMonotoneOn ℬ (lowerSup ℬ φ - φ) := by
  intro S T hS hT hST
  have h := isAntitoneOn_sub_lowerSup_of_isSubmodularOn hℬ hbdd hsub hS hT hST
  simp only [Pi.sub_apply]
  linarith

/-- Explicit decomposition of `choquetExt hℬ φ` via `lowerSup ℬ φ` and `lowerSup ℬ φ - φ` when
`φ` is bounded, submodular on `ℬ`, and `φ ∅ = 0`. -/
theorem choquetExt_eq_lowerSup_decompose {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hbdd : ∃ M : ℝ, ∀ S ∈ ℬ, |φ S| ≤ M) (hsub : IsSubmodularOn ℬ φ)
    (hφ0 : φ ∅ = 0) (f : Bd hℬ) :
    choquetExt hℬ φ f =
      monoChoquet hℬ (lowerSup ℬ φ) f - monoChoquet hℬ (lowerSup ℬ φ - φ) f := by
  have hψ : IsMonotoneOn ℬ (lowerSup ℬ φ) := isMonotoneOn_lowerSup_of_bdd hℬ hbdd
  have hν : IsMonotoneOn ℬ (lowerSup ℬ φ - φ) :=
    isMonotoneOn_lowerSup_sub_of_isSubmodularOn hℬ hbdd hsub
  have hψ0 : lowerSup ℬ φ ∅ = 0 := by rw [lowerSup_empty hℬ, hφ0]
  have hν0 : (lowerSup ℬ φ - φ) ∅ = 0 := by simp [hψ0, hφ0]
  exact choquetExt_eq_monoChoquet_sub hℬ hψ hν hψ0 hν0
    (fun S _ ↦ by simp only [Pi.sub_apply]; ring) f

end LowerSupDecomposition

section Uncrossing

private theorem exists_max_of_chain {J : Type*} :
    ∀ {m : ℕ} (H : Fin (m + 1) → Set J), (∀ i j, H i ⊆ H j ∨ H j ⊆ H i) →
      ∃ i₀ : Fin (m + 1), ∀ j : Fin (m + 1), H j ⊆ H i₀
  | 0, _, _ => ⟨0, fun j ↦ by rw [Fin.eq_zero j]⟩
  | m + 1, H, hchain => by
    obtain ⟨i₁, hi₁⟩ := exists_max_of_chain (fun k : Fin (m + 1) ↦ H k.castSucc)
      (fun i j ↦ hchain i.castSucc j.castSucc)
    rcases hchain (Fin.last (m + 1)) i₁.castSucc with hle | hge
    · refine ⟨i₁.castSucc, fun j ↦ ?_⟩
      induction j using Fin.lastCases with
      | last => exact hle
      | cast k => exact hi₁ k
    · refine ⟨Fin.last (m + 1), fun j ↦ ?_⟩
      induction j using Fin.lastCases with
      | last => exact Subset.rfl
      | cast k => exact (hi₁ k).trans hge

/-- Any finite chain of sets `H : Fin m → Set J` can be reindexed into an antitone sequence
`H ∘ σ` via a permutation `σ : Equiv.Perm (Fin m)`. -/
theorem exists_perm_antitone_of_chain {J : Type*} :
    ∀ {m : ℕ} (H : Fin m → Set J), (∀ i j, H i ⊆ H j ∨ H j ⊆ H i) →
      ∃ σ : Equiv.Perm (Fin m), Antitone (H ∘ σ)
  | 0, _, _ => ⟨Equiv.refl (Fin 0), fun i _ _ ↦ i.elim0⟩
  | m + 1, H, hchain => by
    obtain ⟨i₀, hi₀⟩ := exists_max_of_chain H hchain
    let σ₁ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
    let H' : Fin m → Set J := fun k ↦ H (σ₁ k.succ)
    have hchain' : ∀ i j, H' i ⊆ H' j ∨ H' j ⊆ H' i := fun i j ↦ hchain _ _
    obtain ⟨τ, hτ⟩ := exists_perm_antitone_of_chain H' hchain'
    let τ' : Equiv.Perm (Fin (m + 1)) :=
      { toFun := Fin.cases 0 (fun k ↦ (τ k).succ)
        invFun := Fin.cases 0 (fun k ↦ (τ.symm k).succ)
        left_inv := fun i ↦ by
          induction i using Fin.cases with
          | zero => simp
          | succ k => simp
        right_inv := fun i ↦ by
          induction i using Fin.cases with
          | zero => simp
          | succ k => simp }
    refine ⟨τ'.trans σ₁, fun i j hij ↦ ?_⟩
    change H (σ₁ (τ' j)) ⊆ H (σ₁ (τ' i))
    induction i using Fin.cases with
    | zero =>
      have hτ0 : τ' 0 = 0 := by simp [τ']
      rw [hτ0]
      change H (σ₁ (τ' j)) ⊆ H (Equiv.swap 0 i₀ 0)
      rw [Equiv.swap_apply_left]
      exact hi₀ _
    | succ i' =>
      have hj_ne : j ≠ 0 := fun hj0 ↦ by
        rw [hj0] at hij
        exact (Fin.succ_pos i').not_ge hij
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj_ne
      have hij' : i' ≤ j' := Fin.succ_le_succ_iff.1 hij
      simpa [τ'] using hτ hij'

private theorem monoChoquet_sum_indicator_eq_of_antitone {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {μ : Set J → ℝ} (hμ : IsMonotoneOn ℬ μ) (hμ0 : μ ∅ = 0)
    {m : ℕ} {H : Fin m → Set J} (hH : ∀ i, H i ∈ ℬ) (hanti : Antitone H) (a : Fin m → ℕ) :
    monoChoquet hℬ μ (∑ i : Fin m, (a i : ℝ) • Bd.indicator hℬ (H i) (hH i)) =
      ∑ i : Fin m, (a i : ℝ) * μ (H i) := by
  let h : Bd hℬ := ∑ i : Fin m, (a i : ℝ) • Bd.indicator hℬ (H i) (hH i)
  let P : ℕ → ℕ := fun r ↦ ∑ j : Fin m, if (j : ℕ) < r then a j else 0
  have hP0 : P 0 = 0 := by simp [P]
  have hP_step : ∀ (k : ℕ) (hk : k < m), P (k + 1) = P k + a ⟨k, hk⟩ := by
    intro k hk
    dsimp [P]
    have hsplit : (∑ j : Fin m, if (j : ℕ) < k + 1 then a j else 0) =
        ∑ j : Fin m, ((if (j : ℕ) < k then a j else 0) +
          (if j = ⟨k, hk⟩ then a j else 0)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : (j : ℕ) < k
      · have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by
          have := congrArg Fin.val h
          simp at this
          omega
        simp [hjk, Nat.lt_succ_of_lt hjk, hne]
      · by_cases heq : j = ⟨k, hk⟩
        · subst heq
          simp
        · have hnot : ¬ (j : ℕ) < k + 1 := fun hlt ↦ heq (Fin.ext (by simp; omega))
          simp [hjk, hnot, heq]
    rw [hsplit, Finset.sum_add_distrib]
    simp
  have hPm : P m = ∑ j : Fin m, a j := by
    dsimp [P]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.isLt]
  have hh_apply : ∀ x : J,
      h x = ∑ j : Fin m, (a j : ℝ) * (H j).indicator (1 : J → ℝ) x := by
    intro x
    simp [h, Bd.sum_apply, Bd.smul_apply, Bd.indicator_apply]
  have hh_nn : h ∈ bdNonneg hℬ := by
    refine (mem_bdNonneg hℬ h).2 fun x ↦ ?_
    rw [hh_apply]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
    by_cases hx : x ∈ H j <;> simp [hx]
  have hh_norm : ‖h‖ ≤ (P m : ℝ) := by
    refine (Bd.norm_le (Nat.cast_nonneg _)).2 fun x ↦ ?_
    have h0 : 0 ≤ h x := (mem_bdNonneg hℬ h).1 hh_nn x
    rw [abs_of_nonneg h0, hh_apply, hPm, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hx : x ∈ H j <;> simp [hx]
  rw [monoChoquet_of_nonneg hℬ hμ hμ0 hh_nn,
    monoChoquetNonneg_eq_intervalIntegral_of_le hℬ hμ hμ0 h hh_norm]
  have hind : ∀ (k : ℕ), k ≤ m →
      (∫ t in (0 : ℝ)..(P k : ℝ), upperInf ℬ μ {x | t ≤ h x}) =
        ∑ j : Fin m, if (j : ℕ) < k then (a j : ℝ) * μ (H j) else 0 := by
    intro k hk
    induction k with
    | zero =>
      rw [hP0, Nat.cast_zero, intervalIntegral.integral_same]
      simp
    | succ k ih =>
      have hk_lt : k < m := hk
      have hk_le : k ≤ m := Nat.le_of_lt hk_lt
      let i₀ : Fin m := ⟨k, hk_lt⟩
      have hstep := hP_step k hk_lt
      have hint1 := upperInf_superlevel_intervalIntegrable hℬ hμ h 0 (P k : ℝ)
      have hint2 := upperInf_superlevel_intervalIntegrable hℬ hμ h (P k : ℝ) (P (k + 1) : ℝ)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, ih hk_le]
      have hseg : (∫ t in (P k : ℝ)..(P (k + 1) : ℝ), upperInf ℬ μ {x | t ≤ h x}) =
          (a i₀ : ℝ) * μ (H i₀) := by
        by_cases ha0 : a i₀ = 0
        · rw [hstep, ha0, add_zero, intervalIntegral.integral_same, Nat.cast_zero, zero_mul]
        · have hP_le : (P k : ℝ) ≤ (P (k + 1) : ℝ) := by
            exact_mod_cast (by rw [hstep]; omega : P k ≤ P (k + 1))
          rw [intervalIntegral.integral_of_le hP_le]
          have hcongr : Set.EqOn (fun t : ℝ ↦ upperInf ℬ μ {x | t ≤ h x})
              (fun _ ↦ μ (H i₀)) (Set.Ioc (P k : ℝ) (P (k + 1) : ℝ)) := by
            intro t ht
            have hset : {x | t ≤ h x} = H i₀ := by
              ext x
              simp only [Set.mem_ofPred_eq]
              constructor
              · intro htx
                by_contra hx_not
                have hh_le : h x ≤ (P k : ℝ) := by
                  rw [hh_apply]
                  have hsum_le : (∑ j : Fin m, (a j : ℝ) * (H j).indicator (1 : J → ℝ) x) ≤
                      ∑ j : Fin m, if (j : ℕ) < k then (a j : ℝ) else 0 := by
                    refine Finset.sum_le_sum fun j _ ↦ ?_
                    by_cases hjk : (j : ℕ) < k
                    · by_cases hxj : x ∈ H j <;> simp [hjk, hxj]
                    · have hi₀j : i₀ ≤ j := Fin.le_def.2 (by dsimp [i₀]; omega)
                      have hnotj : x ∉ H j := fun hxj ↦ hx_not (hanti hi₀j hxj)
                      simp [hjk, hnotj]
                  have hPcast : (P k : ℝ) = ∑ j : Fin m, if (j : ℕ) < k then (a j : ℝ) else 0 := by
                    simp [P]
                  linarith
                linarith [ht.1]
              · intro hxi
                have hP_le_h : (P (k + 1) : ℝ) ≤ h x := by
                  rw [hh_apply]
                  have hsum_ge : (∑ j : Fin m, if (j : ℕ) < k + 1 then (a j : ℝ) else 0) ≤
                      ∑ j : Fin m, (a j : ℝ) * (H j).indicator (1 : J → ℝ) x := by
                    refine Finset.sum_le_sum fun j _ ↦ ?_
                    by_cases hjk : (j : ℕ) < k + 1
                    · have hji₀ : j ≤ i₀ := Fin.le_def.2 (by dsimp [i₀]; omega)
                      have hxj : x ∈ H j := hanti hji₀ hxi
                      simp [hjk, hxj]
                    · by_cases hxj : x ∈ H j <;> simp [hjk, hxj]
                  have hPcast : (P (k + 1) : ℝ) =
                      ∑ j : Fin m, if (j : ℕ) < k + 1 then (a j : ℝ) else 0 := by
                    simp [P]
                  linarith
                exact ht.2.trans hP_le_h
            dsimp only
            rw [hset, upperInf_eq_of_mem hℬ hμ (hH i₀)]
          rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const,
            Real.volume_real_Ioc_of_le hP_le, smul_eq_mul, hstep, Nat.cast_add]
          ring
      rw [hseg]
      have hsplit : (∑ j : Fin m, if (j : ℕ) < k + 1 then (a j : ℝ) * μ (H j) else 0) =
          (∑ j : Fin m, if (j : ℕ) < k then (a j : ℝ) * μ (H j) else 0) +
            (a i₀ : ℝ) * μ (H i₀) := by
        have hterm : ∀ j : Fin m,
            (if (j : ℕ) < k + 1 then (a j : ℝ) * μ (H j) else 0) =
              (if (j : ℕ) < k then (a j : ℝ) * μ (H j) else 0) +
                (if j = i₀ then (a j : ℝ) * μ (H j) else 0) := by
          intro j
          by_cases hjk : (j : ℕ) < k
          · have hne : j ≠ i₀ := fun h ↦ by
              have := congrArg Fin.val h
              simp only [i₀] at this
              omega
            simp [hjk, Nat.lt_succ_of_lt hjk, hne]
          · by_cases heq : j = i₀
            · subst heq
              simp [i₀]
            · have hnot : ¬ (j : ℕ) < k + 1 := fun hlt ↦ heq (Fin.ext (by dsimp [i₀]; omega))
              simp [hjk, hnot, heq]
        simp_rw [hterm, Finset.sum_add_distrib]
        simp
      rw [hsplit]
  have hres := hind m le_rfl
  have hfilt : (∑ j : Fin m, if (j : ℕ) < m then (a j : ℝ) * μ (H j) else 0) =
      ∑ j : Fin m, (a j : ℝ) * μ (H j) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  rwa [hfilt] at hres

/-- For a monotone setfunction `μ` on a set-algebra `ℬ` with `μ ∅ = 0`, `monoChoquet hℬ μ`
acts linearly on any nonnegative integer combination of indicators of sets forming a chain. -/
theorem monoChoquet_sum_indicator_eq_of_chain {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {μ : Set J → ℝ} (hμ : IsMonotoneOn ℬ μ) (hμ0 : μ ∅ = 0) {m : ℕ} {H : Fin m → Set J}
    (hH : ∀ i, H i ∈ ℬ) (hchain : ∀ i j, H i ⊆ H j ∨ H j ⊆ H i) (a : Fin m → ℕ) :
    monoChoquet hℬ μ (∑ i : Fin m, (a i : ℝ) • Bd.indicator hℬ (H i) (hH i)) =
      ∑ i : Fin m, (a i : ℝ) * μ (H i) := by
  obtain ⟨σ, hanti⟩ := exists_perm_antitone_of_chain H hchain
  have hfun : (∑ i : Fin m, (a i : ℝ) • Bd.indicator hℬ (H i) (hH i)) =
      ∑ i : Fin m, (a (σ i) : ℝ) • Bd.indicator hℬ (H (σ i)) (hH (σ i)) :=
    (Fintype.sum_equiv σ _ _ fun _ ↦ rfl).symm
  have hrhs : (∑ i : Fin m, (a i : ℝ) * μ (H i)) = ∑ i : Fin m, (a (σ i) : ℝ) * μ (H (σ i)) :=
    (Fintype.sum_equiv σ _ _ fun _ ↦ rfl).symm
  rw [hfun, hrhs]
  exact monoChoquet_sum_indicator_eq_of_antitone hℬ hμ hμ0 (fun i ↦ hH (σ i)) hanti (a ∘ σ)

/-- For any setfunction `φ` of bounded variation on a set-algebra `ℬ` with `φ ∅ = 0`,
`choquetExt hℬ φ` acts linearly on any nonnegative integer combination of indicators of sets
forming a chain. -/
theorem choquetExt_sum_indicator_eq_of_chain {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ} (hbv : HasBoundedVariationOn ℬ φ) (hφ0 : φ ∅ = 0)
    {m : ℕ} {H : Fin m → Set J} (hH : ∀ i, H i ∈ ℬ) (hchain : ∀ i j, H i ⊆ H j ∨ H j ⊆ H i)
    (a : Fin m → ℕ) :
    choquetExt hℬ φ (∑ i : Fin m, (a i : ℝ) • Bd.indicator hℬ (H i) (hH i)) =
      ∑ i : Fin m, (a i : ℝ) * φ (H i) := by
  rw [choquetExt_def,
    monoChoquet_sum_indicator_eq_of_chain hℬ (isMonotoneOn_posVarPart hℬ hbv)
      posVarPart_empty hH hchain a,
    monoChoquet_sum_indicator_eq_of_chain hℬ (isMonotoneOn_negVarPart hℬ hbv)
      negVarPart_empty hH hchain a,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, posVarPart_sub_negVarPart hℬ hbv hφ0 (hH i)]

private def atomOf {J : Type*} {m : ℕ} (H : Fin m → Set J) (v : Fin m → Bool) : Set J :=
  ⋂ i : Fin m, if v i then H i else Set.univ \ H i

private def evalSet {J : Type*} {m : ℕ} (H : Fin m → Set J)
    (S : Finset (Fin m → Bool)) : Set J :=
  ⋃ v ∈ S, atomOf H v

private theorem atomOf_mem {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) {m : ℕ}
    {H : Fin m → Set J} (hH : ∀ i, H i ∈ ℬ) (v : Fin m → Bool) :
    atomOf H v ∈ ℬ := by
  have heq : atomOf H v =
      ⋂ i ∈ (Finset.univ : Finset (Fin m)), if v i then H i else Set.univ \ H i := by
    ext x
    simp [atomOf]
  rw [heq]
  refine hℬ.biInter_mem Finset.univ fun i _ ↦ ?_
  cases v i
  · simpa using hℬ.sdiff_mem hℬ.univ_mem (hH i)
  · simpa using hH i

private theorem evalSet_mem {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) {m : ℕ}
    {H : Fin m → Set J} (hH : ∀ i, H i ∈ ℬ) (S : Finset (Fin m → Bool)) :
    evalSet H S ∈ ℬ :=
  hℬ.biUnion_mem S fun v _ ↦ atomOf_mem hℬ hH v

private theorem atomOf_disjoint {J : Type*} {m : ℕ} (H : Fin m → Set J) {v w : Fin m → Bool}
    (hne : v ≠ w) :
    Disjoint (atomOf H v) (atomOf H w) := by
  have hex : ∃ i : Fin m, v i ≠ w i := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  refine Set.disjoint_left.2 fun x hxv hxw ↦ ?_
  have hxi := (Set.mem_iInter.1 hxv) i
  have hxw_i := (Set.mem_iInter.1 hxw) i
  cases hvi : v i <;> cases hwi : w i
  · exact hi (hvi.trans hwi.symm)
  · simp only [hvi, Bool.false_eq_true, ↓reduceIte, Set.mem_sdiff, Set.mem_univ,
      true_and] at hxi
    simp only [hwi, ↓reduceIte] at hxw_i
    exact hxi hxw_i
  · simp only [hvi, ↓reduceIte] at hxi
    simp only [hwi, Bool.false_eq_true, ↓reduceIte, Set.mem_sdiff, Set.mem_univ,
      true_and] at hxw_i
    exact hxw_i hxi
  · exact hi (hvi.trans hwi.symm)

private theorem evalSet_union {J : Type*} {m : ℕ} (H : Fin m → Set J)
    (S T : Finset (Fin m → Bool)) :
    evalSet H (S ∪ T) = evalSet H S ∪ evalSet H T := by
  ext x
  simp only [evalSet, Finset.mem_union, Set.mem_iUnion, exists_prop, Set.mem_union]
  constructor
  · rintro ⟨v, hv | hv, hxv⟩
    · exact Or.inl ⟨v, hv, hxv⟩
    · exact Or.inr ⟨v, hv, hxv⟩
  · rintro (⟨v, hv, hxv⟩ | ⟨v, hv, hxv⟩)
    · exact ⟨v, Or.inl hv, hxv⟩
    · exact ⟨v, Or.inr hv, hxv⟩

private theorem evalSet_inter {J : Type*} {m : ℕ} (H : Fin m → Set J)
    (S T : Finset (Fin m → Bool)) :
    evalSet H (S ∩ T) = evalSet H S ∩ evalSet H T := by
  ext x
  simp only [evalSet, Finset.mem_inter, Set.mem_iUnion, exists_prop, Set.mem_inter_iff]
  constructor
  · rintro ⟨v, ⟨hvS, hvT⟩, hxv⟩
    exact ⟨⟨v, hvS, hxv⟩, ⟨v, hvT, hxv⟩⟩
  · rintro ⟨⟨v, hvS, hxv⟩, ⟨w, hvT, hxw⟩⟩
    by_cases hvw : v = w
    · subst hvw
      exact ⟨v, ⟨hvS, hvT⟩, hxv⟩
    · exact False.elim ((atomOf_disjoint H hvw).notMem_of_mem_left hxv hxw)

private theorem evalSet_mono {J : Type*} {m : ℕ} (H : Fin m → Set J)
    {S T : Finset (Fin m → Bool)} (hST : S ⊆ T) :
    evalSet H S ⊆ evalSet H T := by
  intro x hx
  simp only [evalSet, Set.mem_iUnion, exists_prop] at hx ⊢
  obtain ⟨v, hvS, hxv⟩ := hx
  exact ⟨v, hST hvS, hxv⟩

private theorem mem_evalSet_filter_eq {J : Type*} {m : ℕ} (H : Fin m → Set J) (i : Fin m) :
    H i = evalSet H (Finset.univ.filter fun v : Fin m → Bool ↦ v i = true) := by
  classical
  ext x
  simp only [evalSet, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion,
    exists_prop]
  constructor
  · intro hxi
    let v : Fin m → Bool := fun j ↦ decide (x ∈ H j)
    refine ⟨v, by simp [v, hxi], ?_⟩
    refine Set.mem_iInter.2 fun j ↦ ?_
    by_cases hxj : x ∈ H j
    · simp [v, hxj]
    · simp [v, hxj]
  · rintro ⟨v, hvi, hxv⟩
    have := Set.mem_iInter.1 hxv i
    simpa [hvi] using this

private theorem bd_indicator_evalSet_union_add_inter {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {m : ℕ} {H : Fin m → Set J} (hH : ∀ i, H i ∈ ℬ)
    (S₁ S₂ : Finset (Fin m → Bool)) :
    Bd.indicator hℬ (evalSet H (S₁ ∪ S₂)) (evalSet_mem hℬ hH _) +
        Bd.indicator hℬ (evalSet H (S₁ ∩ S₂)) (evalSet_mem hℬ hH _) =
      Bd.indicator hℬ (evalSet H S₁) (evalSet_mem hℬ hH _) +
        Bd.indicator hℬ (evalSet H S₂) (evalSet_mem hℬ hH _) := by
  ext x
  simp only [Bd.add_apply, Bd.indicator_apply, evalSet_union, evalSet_inter]
  by_cases hx₁ : x ∈ evalSet H S₁ <;> by_cases hx₂ : x ∈ evalSet H S₂ <;> simp [hx₁, hx₂]

private def multisetEnergy {m : ℕ} (ℳ : Multiset (Finset (Fin m → Bool))) : ℕ :=
  (ℳ.map fun S ↦ S.card ^ 2).sum

private theorem multisetEnergy_le {m : ℕ} (ℳ : Multiset (Finset (Fin m → Bool))) :
    multisetEnergy ℳ ≤ ℳ.card * (2 ^ m) ^ 2 := by
  dsimp [multisetEnergy]
  have hle : ∀ S : Finset (Fin m → Bool), S.card ^ 2 ≤ (2 ^ m) ^ 2 := fun S ↦ by
    have hc : S.card ≤ 2 ^ m := by
      calc S.card ≤ Fintype.card (Fin m → Bool) := Finset.card_le_univ S
        _ = 2 ^ m := by simp
    exact Nat.pow_le_pow_left hc 2
  induction ℳ using Multiset.induction with
  | empty => simp
  | cons S ℳ ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
    linarith [hle S, ih]

private theorem card_sq_uncross_lt {α : Type*} [DecidableEq α] {S₁ S₂ : Finset α}
    (h12 : ¬ S₁ ⊆ S₂) (h21 : ¬ S₂ ⊆ S₁) :
    S₁.card ^ 2 + S₂.card ^ 2 < (S₁ ∪ S₂).card ^ 2 + (S₁ ∩ S₂).card ^ 2 := by
  let A : Finset α := S₁ \ S₂
  let B : Finset α := S₂ \ S₁
  let C : Finset α := S₁ ∩ S₂
  have hA_pos : 0 < A.card := (Finset.sdiff_nonempty.2 h12).card_pos
  have hB_pos : 0 < B.card := (Finset.sdiff_nonempty.2 h21).card_pos
  have hc1 : S₁.card = A.card + C.card := by
    change S₁.card = (S₁ \ S₂).card + (S₁ ∩ S₂).card
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter S₁ S₂),
      Finset.sdiff_union_inter]
  have hc2 : S₂.card = B.card + C.card := by
    change S₂.card = (S₂ \ S₁).card + (S₁ ∩ S₂).card
    rw [Finset.inter_comm S₁ S₂,
      ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter S₂ S₁),
      Finset.sdiff_union_inter]
  have hcU : (S₁ ∪ S₂).card = A.card + B.card + C.card := by
    have h1 := Finset.card_union_add_card_inter S₁ S₂
    change (S₁ ∪ S₂).card + C.card = S₁.card + S₂.card at h1
    omega
  have hdiff : S₁.card ^ 2 + S₂.card ^ 2 + 2 * A.card * B.card =
      (S₁ ∪ S₂).card ^ 2 + C.card ^ 2 := by
    rw [hc1, hc2, hcU]
    ring
  have hpos : 0 < 2 * A.card * B.card := by positivity
  change S₁.card ^ 2 + S₂.card ^ 2 < (S₁ ∪ S₂).card ^ 2 + C.card ^ 2
  omega

private theorem multiset_coe_map_sum {α β : Type*} [AddCommMonoid β] (g : α → β) :
    ∀ l : List α, ((l : Multiset α).map g).sum = ∑ i : Fin l.length, g l[i]
  | [] => by simp
  | x :: xs => by
    rw [← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons,
      multiset_coe_map_sum g xs]
    exact (Fin.sum_univ_succ fun i : Fin (xs.length + 1) ↦ g (x :: xs)[i]).symm

private theorem choquetExt_multiset_evalSet_le {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ} (hbv : HasBoundedVariationOn ℬ φ)
    (hsub : IsSubmodularOn ℬ φ) (hφ0 : φ ∅ = 0) {m : ℕ} {H : Fin m → Set J}
    (hH : ∀ i, H i ∈ ℬ) :
    ∀ (d : ℕ) (ℳ : Multiset (Finset (Fin m → Bool))),
      ℳ.card * (2 ^ m) ^ 2 - multisetEnergy ℳ ≤ d →
      choquetExt hℬ φ
          (ℳ.map fun S ↦ Bd.indicator hℬ (evalSet H S) (evalSet_mem hℬ hH S)).sum ≤
        (ℳ.map fun S ↦ φ (evalSet H S)).sum := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro ℳ hd
    by_cases hchain : ∀ S₁ ∈ ℳ, ∀ S₂ ∈ ℳ, S₁ ⊆ S₂ ∨ S₂ ⊆ S₁
    · rcases Quotient.exists_rep ℳ with ⟨l, rfl⟩
      let K : Fin l.length → Set J := fun i ↦ evalSet H l[i]
      have hK : ∀ i, K i ∈ ℬ := fun i ↦ evalSet_mem hℬ hH _
      have hK_chain : ∀ i j, K i ⊆ K j ∨ K j ⊆ K i := fun i j ↦ by
        rcases hchain l[i] (List.getElem_mem _) l[j] (List.getElem_mem _) with h | h
        · exact Or.inl (evalSet_mono H h)
        · exact Or.inr (evalSet_mono H h)
      have hlhs : ((l : Multiset (Finset (Fin m → Bool))).map
          fun S ↦ Bd.indicator hℬ (evalSet H S) (evalSet_mem hℬ hH S)).sum =
          ∑ i : Fin l.length, ((1 : ℕ) : ℝ) • Bd.indicator hℬ (K i) (hK i) := by
        rw [multiset_coe_map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [K]
      have hrhs : ((l : Multiset (Finset (Fin m → Bool))).map fun S ↦ φ (evalSet H S)).sum =
          ∑ i : Fin l.length, ((1 : ℕ) : ℝ) * φ (K i) := by
        rw [multiset_coe_map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [K]
      change choquetExt hℬ φ ((l : Multiset (Finset (Fin m → Bool))).map
          fun S ↦ Bd.indicator hℬ (evalSet H S) (evalSet_mem hℬ hH S)).sum ≤
        ((l : Multiset (Finset (Fin m → Bool))).map fun S ↦ φ (evalSet H S)).sum
      rw [hlhs, hrhs, choquetExt_sum_indicator_eq_of_chain hℬ hbv hφ0 hK hK_chain]
    · push Not at hchain
      obtain ⟨S₁, hS₁, S₂, hS₂, h12, h21⟩ := hchain
      have hne : S₂ ≠ S₁ := fun heq ↦ h12 (heq ▸ Subset.rfl)
      let ℳ₁ : Multiset (Finset (Fin m → Bool)) := ℳ.erase S₁
      have hS₂' : S₂ ∈ ℳ₁ := (Multiset.mem_erase_of_ne hne).2 hS₂
      let ℳ₂ : Multiset (Finset (Fin m → Bool)) := ℳ₁.erase S₂
      have hℳ₁ : ℳ = S₁ ::ₘ ℳ₁ := (Multiset.cons_erase hS₁).symm
      have hℳ₂ : ℳ₁ = S₂ ::ₘ ℳ₂ := (Multiset.cons_erase hS₂').symm
      have hℳ : ℳ = S₁ ::ₘ S₂ ::ₘ ℳ₂ := by rw [hℳ₁, hℳ₂]
      let ℳ' : Multiset (Finset (Fin m → Bool)) := (S₁ ∪ S₂) ::ₘ (S₁ ∩ S₂) ::ₘ ℳ₂
      have hfun_eq :
          (ℳ'.map fun S ↦ Bd.indicator hℬ (evalSet H S) (evalSet_mem hℬ hH S)).sum =
            (ℳ.map fun S ↦ Bd.indicator hℬ (evalSet H S) (evalSet_mem hℬ hH S)).sum := by
        dsimp [ℳ']
        conv_rhs => rw [hℳ]
        simp only [Multiset.map_cons, Multiset.sum_cons, ← add_assoc]
        rw [bd_indicator_evalSet_union_add_inter hℬ hH S₁ S₂]
      have hval_le : (ℳ'.map fun S ↦ φ (evalSet H S)).sum ≤
          (ℳ.map fun S ↦ φ (evalSet H S)).sum := by
        dsimp [ℳ']
        conv_rhs => rw [hℳ]
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have hsm := hsub (evalSet_mem hℬ hH S₁) (evalSet_mem hℬ hH S₂)
        rw [← evalSet_union, ← evalSet_inter] at hsm
        linarith
      have hcard_eq : ℳ'.card = ℳ.card := by
        dsimp [ℳ']
        conv_rhs => rw [hℳ]
        simp
      have henergy_lt : multisetEnergy ℳ < multisetEnergy ℳ' := by
        have h1 : multisetEnergy ℳ = S₁.card ^ 2 + S₂.card ^ 2 + multisetEnergy ℳ₂ := by
          dsimp [multisetEnergy]
          conv_lhs => rw [hℳ]
          simp [add_assoc]
        have h2 : multisetEnergy ℳ' =
            (S₁ ∪ S₂).card ^ 2 + (S₁ ∩ S₂).card ^ 2 + multisetEnergy ℳ₂ := by
          dsimp [multisetEnergy, ℳ']
          simp [add_assoc]
        rw [h1, h2]
        exact Nat.add_lt_add_right (card_sq_uncross_lt h12 h21) _
      have henergy_le' : multisetEnergy ℳ' ≤ ℳ'.card * (2 ^ m) ^ 2 := multisetEnergy_le ℳ'
      rw [hcard_eq] at henergy_le'
      let d' : ℕ := ℳ'.card * (2 ^ m) ^ 2 - multisetEnergy ℳ'
      have hd'_lt : d' < d := by
        have hle_orig : multisetEnergy ℳ ≤ ℳ.card * (2 ^ m) ^ 2 := multisetEnergy_le ℳ
        dsimp [d']
        rw [hcard_eq]
        omega
      have hIH := ih d' hd'_lt ℳ' le_rfl
      rw [hfun_eq] at hIH
      exact hIH.trans hval_le

/-- For a bounded submodular setfunction `φ` on a set-algebra `ℬ` with `φ ∅ = 0`, `choquetExt`
on any nonnegative integer combination of indicators of sets in `ℬ` is bounded above by the
corresponding linear combination of values of `φ`. -/
theorem choquetExt_sum_indicator_le {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hbdd : ∃ M : ℝ, ∀ S ∈ ℬ, |φ S| ≤ M) (hsub : IsSubmodularOn ℬ φ)
    (hφ0 : φ ∅ = 0) {m : ℕ} {H : Fin m → Set J} (hH : ∀ i, H i ∈ ℬ) (a : Fin m → ℕ) :
    choquetExt hℬ φ (∑ i : Fin m, (a i : ℝ) • Bd.indicator hℬ (H i) (hH i)) ≤
      ∑ i : Fin m, (a i : ℝ) * φ (H i) := by
  classical
  have hbv : HasBoundedVariationOn ℬ φ := hasBoundedVariationOn_of_isSubmodularOn hℬ hbdd hsub
  let S_i : Fin m → Finset (Fin m → Bool) :=
    fun i ↦ Finset.univ.filter fun v : Fin m → Bool ↦ v i = true
  let ℳ : Multiset (Finset (Fin m → Bool)) :=
    ∑ i : Fin m, Multiset.replicate (a i) (S_i i)
  have hsum_map_ind : ∀ s : Finset (Fin m),
      ((∑ i ∈ s, Multiset.replicate (a i) (S_i i)).map
          fun S ↦ Bd.indicator hℬ (evalSet H S) (evalSet_mem hℬ hH S)).sum =
        ∑ i ∈ s, (a i : ℝ) • Bd.indicator hℬ (H i) (hH i) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.sum_cons, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_cons]
      congr 1
      rw [Multiset.map_replicate, Multiset.sum_replicate, ← Nat.cast_smul_eq_nsmul ℝ]
      congr 2
      exact (mem_evalSet_filter_eq H i).symm
  have hsum_map_val : ∀ s : Finset (Fin m),
      ((∑ i ∈ s, Multiset.replicate (a i) (S_i i)).map fun S ↦ φ (evalSet H S)).sum =
        ∑ i ∈ s, (a i : ℝ) * φ (H i) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.sum_cons, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_cons]
      congr 1
      rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul,
        ← mem_evalSet_filter_eq H i]
  have hmain := choquetExt_multiset_evalSet_le hℬ hbv hsub hφ0 hH
    (ℳ.card * (2 ^ m) ^ 2 - multisetEnergy ℳ) ℳ le_rfl
  rw [hsum_map_ind Finset.univ, hsum_map_val Finset.univ] at hmain
  exact hmain

end Uncrossing

section SubadditivityAndConvexity

private theorem choquetExt_add_le_of_nonneg {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hbdd : ∃ M : ℝ, ∀ S ∈ ℬ, |φ S| ≤ M) (hsub : IsSubmodularOn ℬ φ)
    (hφ0 : φ ∅ = 0) {f g : Bd hℬ} (hf : f ∈ bdNonneg hℬ) (hg : g ∈ bdNonneg hℬ) :
    choquetExt hℬ φ (f + g) ≤ choquetExt hℬ φ f + choquetExt hℬ φ g := by
  have hbv : HasBoundedVariationOn ℬ φ := hasBoundedVariationOn_of_isSubmodularOn hℬ hbdd hsub
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let K : ℝ := totalVariation ℬ φ + 1
  have hK_pos : 0 < K := by linarith [totalVariation_nonneg ℬ φ]
  have htv_le_K : totalVariation ℬ φ ≤ K := by dsimp [K]; linarith
  let δ : ℝ := ε / (4 * K)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N₁, M₁, C₁, hC₁, hN₁, hanti₁, hf_app⟩ :=
    f.exists_nested_indicator_approx hf hδ_pos
  obtain ⟨N₂, M₂, C₂, hC₂, hN₂, hanti₂, hg_app⟩ :=
    g.exists_nested_indicator_approx hg hδ_pos
  let f₁ : Bd hℬ := (N₁ : ℝ)⁻¹ • ∑ k : Fin M₁, Bd.indicator hℬ (C₁ k) (hC₁ k)
  let g₁ : Bd hℬ := (N₂ : ℝ)⁻¹ • ∑ k : Fin M₂, Bd.indicator hℬ (C₂ k) (hC₂ k)
  let N : ℕ := N₁ * N₂
  have hN_pos : 0 < N := Nat.mul_pos hN₁ hN₂
  have hN₁_pos : (0 : ℝ) < N₁ := Nat.cast_pos.2 hN₁
  have hN₂_pos : (0 : ℝ) < N₂ := Nat.cast_pos.2 hN₂
  have hN_cast_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  let H : Fin (M₁ + M₂) → Set J := Fin.addCases C₁ C₂
  have hH : ∀ k : Fin (M₁ + M₂), H k ∈ ℬ := fun k ↦ by
    induction k using Fin.addCases with
    | left i => simpa [H] using hC₁ i
    | right j => simpa [H] using hC₂ j
  let a : Fin (M₁ + M₂) → ℕ := Fin.addCases (fun _ ↦ N₂) (fun _ ↦ N₁)
  have hfg₁ : f₁ + g₁ =
      (N : ℝ)⁻¹ • ∑ k : Fin (M₁ + M₂), (a k : ℝ) • Bd.indicator hℬ (H k) (hH k) := by
    rw [Fin.sum_univ_add]
    have hleft : (∑ k : Fin M₁, (a (Fin.castAdd M₂ k) : ℝ) •
        Bd.indicator hℬ (H (Fin.castAdd M₂ k)) (hH _)) =
        (N₂ : ℝ) • ∑ k : Fin M₁, Bd.indicator hℬ (C₁ k) (hC₁ k) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [a, H, Fin.addCases_left]
    have hright : (∑ k : Fin M₂, (a (Fin.natAdd M₁ k) : ℝ) •
        Bd.indicator hℬ (H (Fin.natAdd M₁ k)) (hH _)) =
        (N₁ : ℝ) • ∑ k : Fin M₂, Bd.indicator hℬ (C₂ k) (hC₂ k) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [a, H, Fin.addCases_right]
    rw [hleft, hright, smul_add, smul_smul, smul_smul]
    have h1 : (N : ℝ)⁻¹ * (N₂ : ℝ) = (N₁ : ℝ)⁻¹ := by
      simp only [N, Nat.cast_mul]
      field_simp [hN₁_pos.ne', hN₂_pos.ne']
    have h2 : (N : ℝ)⁻¹ * (N₁ : ℝ) = (N₂ : ℝ)⁻¹ := by
      simp only [N, Nat.cast_mul]
      field_simp [hN₁_pos.ne', hN₂_pos.ne']
    rw [h1, h2]
  have hf₁_eq : choquetExt hℬ φ f₁ =
      (N : ℝ)⁻¹ * ∑ k : Fin M₁, (N₂ : ℝ) * φ (C₁ k) := by
    have hchain₁ : ∀ i j : Fin M₁, C₁ i ⊆ C₁ j ∨ C₁ j ⊆ C₁ i := fun i j ↦ by
      rcases le_total i j with hij | hij
      · exact Or.inr (hanti₁ hij)
      · exact Or.inl (hanti₁ hij)
    have hsum₁ : (∑ k : Fin M₁, Bd.indicator hℬ (C₁ k) (hC₁ k)) =
        ∑ k : Fin M₁, ((1 : ℕ) : ℝ) • Bd.indicator hℬ (C₁ k) (hC₁ k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    dsimp [f₁]
    rw [choquetExt_smul_fun_pos hℬ hbv (inv_pos.2 hN₁_pos), hsum₁,
      choquetExt_sum_indicator_eq_of_chain hℬ hbv hφ0 hC₁ hchain₁ (fun _ ↦ 1)]
    simp only [Nat.cast_one, one_mul, ← Finset.mul_sum]
    have hscale : (N₁ : ℝ)⁻¹ = (N : ℝ)⁻¹ * (N₂ : ℝ) := by
      simp only [N, Nat.cast_mul]
      field_simp [hN₁_pos.ne', hN₂_pos.ne']
    rw [hscale, mul_assoc]
  have hg₁_eq : choquetExt hℬ φ g₁ =
      (N : ℝ)⁻¹ * ∑ k : Fin M₂, (N₁ : ℝ) * φ (C₂ k) := by
    have hchain₂ : ∀ i j : Fin M₂, C₂ i ⊆ C₂ j ∨ C₂ j ⊆ C₂ i := fun i j ↦ by
      rcases le_total i j with hij | hij
      · exact Or.inr (hanti₂ hij)
      · exact Or.inl (hanti₂ hij)
    have hsum₂ : (∑ k : Fin M₂, Bd.indicator hℬ (C₂ k) (hC₂ k)) =
        ∑ k : Fin M₂, ((1 : ℕ) : ℝ) • Bd.indicator hℬ (C₂ k) (hC₂ k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    dsimp [g₁]
    rw [choquetExt_smul_fun_pos hℬ hbv (inv_pos.2 hN₂_pos), hsum₂,
      choquetExt_sum_indicator_eq_of_chain hℬ hbv hφ0 hC₂ hchain₂ (fun _ ↦ 1)]
    simp only [Nat.cast_one, one_mul, ← Finset.mul_sum]
    have hscale : (N₂ : ℝ)⁻¹ = (N : ℝ)⁻¹ * (N₁ : ℝ) := by
      simp only [N, Nat.cast_mul]
      field_simp [hN₁_pos.ne', hN₂_pos.ne']
    rw [hscale, mul_assoc]
  have hfg₁_le : choquetExt hℬ φ (f₁ + g₁) ≤ choquetExt hℬ φ f₁ + choquetExt hℬ φ g₁ := by
    rw [hfg₁, choquetExt_smul_fun_pos hℬ hbv (inv_pos.2 hN_cast_pos)]
    have hunc := choquetExt_sum_indicator_le hℬ hbdd hsub hφ0 hH a
    have hmul := mul_le_mul_of_nonneg_left hunc (inv_nonneg.2 hN_cast_pos.le)
    have hsum_split : (∑ k : Fin (M₁ + M₂), (a k : ℝ) * φ (H k)) =
        (∑ k : Fin M₁, (N₂ : ℝ) * φ (C₁ k)) + ∑ k : Fin M₂, (N₁ : ℝ) * φ (C₂ k) := by
      rw [Fin.sum_univ_add]
      simp [a, H]
    rw [hsum_split, mul_add] at hmul
    linarith
  have hlip_fg : choquetExt hℬ φ (f + g) ≤ choquetExt hℬ φ (f₁ + g₁) + 2 * K * δ := by
    have h1 := (abs_le.1 (abs_choquetExt_sub_le_totalVariation hℬ hbv (f + g) (f₁ + g₁))).2
    have hnorm : ‖(f + g) - (f₁ + g₁)‖ ≤ 2 * δ := by
      calc ‖(f + g) - (f₁ + g₁)‖ = ‖(f - f₁) + (g - g₁)‖ := by congr 1; abel
        _ ≤ ‖f - f₁‖ + ‖g - g₁‖ := norm_add_le _ _
        _ = ‖f₁ - f‖ + ‖g₁ - g‖ := by rw [norm_sub_rev f f₁, norm_sub_rev g g₁]
        _ ≤ δ + δ := add_le_add hf_app hg_app
        _ = 2 * δ := by ring
    have h2 : totalVariation ℬ φ * ‖(f + g) - (f₁ + g₁)‖ ≤ K * (2 * δ) :=
      mul_le_mul htv_le_K hnorm (norm_nonneg _) hK_pos.le
    linarith
  have hlip_f : choquetExt hℬ φ f₁ ≤ choquetExt hℬ φ f + K * δ := by
    have h1 := (abs_le.1 (abs_choquetExt_sub_le_totalVariation hℬ hbv f₁ f)).2
    have h2 : totalVariation ℬ φ * ‖f₁ - f‖ ≤ K * δ :=
      mul_le_mul htv_le_K hf_app (norm_nonneg _) hK_pos.le
    linarith
  have hlip_g : choquetExt hℬ φ g₁ ≤ choquetExt hℬ φ g + K * δ := by
    have h1 := (abs_le.1 (abs_choquetExt_sub_le_totalVariation hℬ hbv g₁ g)).2
    have h2 : totalVariation ℬ φ * ‖g₁ - g‖ ≤ K * δ :=
      mul_le_mul htv_le_K hg_app (norm_nonneg _) hK_pos.le
    linarith
  have h4Kδ : 4 * K * δ = ε := by
    dsimp [δ]
    field_simp [hK_pos.ne']
  linarith

/-- For a bounded submodular setfunction `φ` on a set-algebra `ℬ` with `φ ∅ = 0`, `choquetExt hℬ φ`
is subadditive on `Bd hℬ`. -/
theorem choquetExt_add_le {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hbdd : ∃ M : ℝ, ∀ S ∈ ℬ, |φ S| ≤ M) (hsub : IsSubmodularOn ℬ φ)
    (hφ0 : φ ∅ = 0) (f g : Bd hℬ) :
    choquetExt hℬ φ (f + g) ≤ choquetExt hℬ φ f + choquetExt hℬ φ g := by
  have hbv : HasBoundedVariationOn ℬ φ := hasBoundedVariationOn_of_isSubmodularOn hℬ hbdd hsub
  let f' : Bd hℬ := f + Bd.const hℬ ‖f‖
  let g' : Bd hℬ := g + Bd.const hℬ ‖g‖
  have hf' : f' ∈ bdNonneg hℬ := (mem_bdNonneg hℬ f').2 fun x ↦ by
    simp only [f', Bd.add_apply, Bd.const_apply]
    linarith [(abs_le.1 (f.abs_apply_le_norm x)).1]
  have hg' : g' ∈ bdNonneg hℬ := (mem_bdNonneg hℬ g').2 fun x ↦ by
    simp only [g', Bd.add_apply, Bd.const_apply]
    linarith [(abs_le.1 (g.abs_apply_le_norm x)).1]
  have hsum : f' + g' = (f + g) + Bd.const hℬ (‖f‖ + ‖g‖) := by
    ext x
    simp only [f', g', Bd.add_apply, Bd.const_apply]
    ring
  have hineq := choquetExt_add_le_of_nonneg hℬ hbdd hsub hφ0 hf' hg'
  rw [hsum, choquetExt_add_const hℬ hbv hφ0 (f + g) (‖f‖ + ‖g‖),
    choquetExt_add_const hℬ hbv hφ0 f ‖f‖,
    choquetExt_add_const hℬ hbv hφ0 g ‖g‖] at hineq
  linarith

/-- Finite subadditivity of `choquetExt hℬ φ` for a bounded submodular setfunction `φ` on a
set-algebra `ℬ` with `φ ∅ = 0`. -/
theorem choquetExt_sum_le {J ι : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hbdd : ∃ M : ℝ, ∀ S ∈ ℬ, |φ S| ≤ M) (hsub : IsSubmodularOn ℬ φ)
    (hφ0 : φ ∅ = 0) (s : Finset ι) (f : ι → Bd hℬ) :
    choquetExt hℬ φ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, choquetExt hℬ φ (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (choquetExt_add_le hℬ hbdd hsub hφ0 (f a) (∑ i ∈ s, f i)).trans
      (add_le_add le_rfl ih)

/-- For a bounded submodular setfunction `φ` on a set-algebra `ℬ` with `φ ∅ = 0`, `choquetExt hℬ φ`
is convex on `Bd hℬ`. -/
theorem convexOn_choquetExt {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hbdd : ∃ M : ℝ, ∀ S ∈ ℬ, |φ S| ≤ M) (hsub : IsSubmodularOn ℬ φ)
    (hφ0 : φ ∅ = 0) :
    ConvexOn ℝ Set.univ (choquetExt hℬ φ) := by
  have hbv : HasBoundedVariationOn ℬ φ := hasBoundedVariationOn_of_isSubmodularOn hℬ hbdd hsub
  refine ⟨convex_univ, fun f _ g _ a b ha hb _ ↦ ?_⟩
  calc choquetExt hℬ φ (a • f + b • g)
      ≤ choquetExt hℬ φ (a • f) + choquetExt hℬ φ (b • g) :=
        choquetExt_add_le hℬ hbdd hsub hφ0 (a • f) (b • g)
    _ = a • choquetExt hℬ φ f + b • choquetExt hℬ φ g := by
        rw [choquetExt_smul_fun_nonneg hℬ hbv ha f, choquetExt_smul_fun_nonneg hℬ hbv hb g]
        simp only [smul_eq_mul]

/-- Characterization of submodularity by convexity of the Choquet extension:
for a setfunction `φ` of bounded variation on a set-algebra `ℬ` with `φ ∅ = 0`, `choquetExt hℬ φ`
is convex on `Bd hℬ` if and only if `φ` is submodular on `ℬ`. -/
theorem convexOn_choquetExt_iff_isSubmodularOn {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ} (hbv : HasBoundedVariationOn ℬ φ) (hφ0 : φ ∅ = 0) :
    ConvexOn ℝ Set.univ (choquetExt hℬ φ) ↔ IsSubmodularOn ℬ φ := by
  constructor
  · intro hconv S T hS hT
    have hineq := hconv.2 (Set.mem_univ (Bd.indicator hℬ S hS))
      (Set.mem_univ (Bd.indicator hℬ T hT)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hsmul_sum :
        (1 / 2 : ℝ) • Bd.indicator hℬ S hS + (1 / 2 : ℝ) • Bd.indicator hℬ T hT =
          (1 / 2 : ℝ) • (Bd.indicator hℬ S hS + Bd.indicator hℬ T hT) := by
      rw [smul_add]
    have hind_sum :
        Bd.indicator hℬ S hS + Bd.indicator hℬ T hT =
          Bd.indicator hℬ (S ∪ T) (hℬ.union_mem hS hT) +
            Bd.indicator hℬ (S ∩ T) (hℬ.inter_mem hS hT) := by
      ext x
      simp only [Bd.add_apply, Bd.indicator_apply]
      by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT]
    let H : Fin 2 → Set J := fun i ↦ if i = 0 then S ∪ T else S ∩ T
    have hH : ∀ i : Fin 2, H i ∈ ℬ := fun i ↦ by
      fin_cases i
      · simpa [H] using hℬ.union_mem hS hT
      · simpa [H] using hℬ.inter_mem hS hT
    have hchain : ∀ i j : Fin 2, H i ⊆ H j ∨ H j ⊆ H i := fun i j ↦ by
      fin_cases i <;> fin_cases j
      · exact Or.inl Subset.rfl
      · exact Or.inr (Set.inter_subset_left.trans Set.subset_union_left)
      · exact Or.inl (Set.inter_subset_left.trans Set.subset_union_left)
      · exact Or.inl Subset.rfl
    have hpair :
        Bd.indicator hℬ (S ∪ T) (hℬ.union_mem hS hT) +
            Bd.indicator hℬ (S ∩ T) (hℬ.inter_mem hS hT) =
          ∑ i : Fin 2, ((1 : ℕ) : ℝ) • Bd.indicator hℬ (H i) (hH i) := by
      rw [Fin.sum_univ_two]
      simp [H]
    rw [hsmul_sum, hind_sum, hpair,
      choquetExt_smul_fun_pos hℬ hbv (by norm_num : (0 : ℝ) < 1 / 2),
      choquetExt_sum_indicator_eq_of_chain hℬ hbv hφ0 hH hchain (fun _ ↦ 1),
      Fin.sum_univ_two, choquetExt_indicator hℬ hbv hφ0 hS,
      choquetExt_indicator hℬ hbv hφ0 hT] at hineq
    simp only [Nat.cast_one, one_mul, smul_eq_mul, H, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hineq
    linarith
  · intro hsub
    exact convexOn_choquetExt hℬ (hbv.bdd hℬ) hsub hφ0

end SubadditivityAndConvexity

end Papers.arxiv_2504_18873
