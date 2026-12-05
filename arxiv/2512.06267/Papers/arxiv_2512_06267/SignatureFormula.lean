module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seomgeun Shim, "Impartial Avoidance Games
   on Convex Geometries", arXiv:2512.06267, https://arxiv.org/abs/2512.06267v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06267.StructureTheory

/-!
# Structure-Class Signature Formulas for Avoidance Games

This module develops general Nim-number formulas for impartial avoidance games whose maximally
non-generating sets `maxNonGenSets C W` satisfy either pairwise disjointness (used for singletons in
trees) or pairwise disjointness of complements `Set.univ \ M` (used for connected winning sets of
cardinality at least two in trees).

## Main declarations

- `avoidanceNim_eq_zero_of_empty_mem_maxNonGenSets`: `∅ ∈ maxNonGenSets C W` forces Nim-number `0`.
- `avoidanceNim_disjointMaxNonGen`, `avoidanceNim_disjointMaxNonGen_cases`,
  `avoidanceNim_disjointMaxNonGen_or_empty`, `avoidanceNim_disjointMaxNonGen_or_empty_cases`:
  four-branch Nim-number formulas (`0, 0, 1, 2`) for pairwise-disjoint families of maximally
  non-generating sets.
- `injOn_of_maxNonGenSets_disjointCompl`, `intersectionSubsets_eq_image_disjointCompl`,
  `classOptions_iInter_disjointCompl`, `pty_iInter_disjointCompl`, `classNim_iInter_disjointCompl`:
  structure-class recursion and signature invariance for pairwise-disjoint complement families.
- `avoidanceNim_disjointCompl_eq`, `avoidanceNim_disjointCompl_cases`,
  `avoidanceNim_disjointCompl_le_three`: eight-branch `(pty Set.univ, e, o)` Nim-number formula and
  upper bound `≤ 3`.

## Source correspondence

Supports the tree-vertex and tree-edge classifications in Section 5 of `arXiv:2512.06267v1`
(`main.tex` Propositions 31, 32, 38, and 39, and Corollaries 33 and 40).

## Formalization Notes

- For disjoint maximally non-generating families (`e ≥ 1 ∧ o ≥ 1`), the Nim-number is `2` rather
  than `3`, since `Nat.mex {0, 1} = 2`.
- For disjoint-complement families with `pty Set.univ = 1` and `o = e`, the Nim-numbers swap
  `2 ↔ 3` relative to `arXiv:2512.06267v1`: `o % 2 = 1` yields `2` and `o % 2 = 0` yields `3`.
-/

public section

namespace Papers.arxiv_2512_06267

open Set

section MexAndParityHelpers

private noncomputable def setMex (s : Set ℕ) : ℕ := by
  classical
  exact if hs : s.Finite then Nat.mex s hs else 0

private lemma setMex_eq_natMex {s : Set ℕ} (hs : s.Finite) : setMex s = Nat.mex s hs := by
  classical
  simp [setMex, hs]

private lemma mex_eq_of_finite {S : Set ℕ} (hS : S.Finite) {m : ℕ}
    (hm : m ∉ S) (hlt : ∀ k < m, k ∈ S) : setMex S = m :=
  (setMex_eq_natMex hS).trans (Nat.mex_eq_iff.mpr ⟨hm, hlt⟩)

private lemma setMex_singleton_zero : setMex {0} = 1 :=
  mex_eq_of_finite (Set.finite_singleton 0) (by simp) fun k hk ↦ by simp [Nat.lt_one_iff.mp hk]

private lemma setMex_singleton_of_ne_zero {n : ℕ} (hn : n ≠ 0) : setMex {n} = 0 :=
  mex_eq_of_finite (Set.finite_singleton n) (by simp [hn.symm])
    fun k hk ↦ absurd hk (Nat.not_lt_zero k)

private noncomputable def pairStep (p : ℕ) (S : Set (ℕ × ℕ)) : ℕ × ℕ :=
  if p = 0 then
    let z := setMex (Prod.snd '' S)
    (z, setMex (Prod.fst '' S ∪ {z}))
  else
    let w := setMex (Prod.fst '' S)
    (setMex (Prod.snd '' S ∪ {w}), w)

private lemma classNimPair_eq_pairStep {α : Type*} [Finite α] (C : Set (Set α)) (W I : Set α) :
    (classNimZero C W I, classNimOne C W I) = pairStep (pty I)
      ((fun J ↦ (classNimZero C W J, classNimOne C W J)) '' classOptions C W I) := by
  have hrec := thm15_type_recursion C W I
  have hfin1 : ((fun J ↦ classNimOne C W J) '' classOptions C W I).Finite :=
    (Set.toFinite _).image _
  have hfin0 : ((fun J ↦ classNimZero C W J) '' classOptions C W I).Finite :=
    (Set.toFinite _).image _
  rcases pty_eq_zero_or_one I with h | h
  · obtain ⟨hz, ho⟩ := hrec.1 h
    simp only [pairStep, h, ↓reduceIte, Set.image_image, Prod.mk.injEq]
    have h1 : setMex ((fun J ↦ classNimOne C W J) '' classOptions C W I) = classNimZero C W I :=
      (setMex_eq_natMex hfin1).trans hz.symm
    refine ⟨h1.symm, (((setMex_eq_natMex (hfin0.union (Set.finite_singleton _))).trans ?_).trans
      ho.symm).symm⟩
    exact Nat.mex_congr (by rw [h1])
  · obtain ⟨ho, hz⟩ := hrec.2 h
    simp only [pairStep, h, one_ne_zero, ↓reduceIte, Set.image_image, Prod.mk.injEq]
    have h1 : setMex ((fun J ↦ classNimZero C W J) '' classOptions C W I) = classNimOne C W I :=
      (setMex_eq_natMex hfin0).trans ho.symm
    refine ⟨(((setMex_eq_natMex (hfin1.union (Set.finite_singleton _))).trans ?_).trans
      hz.symm).symm, h1.symm⟩
    exact Nat.mex_congr (by rw [h1])

private lemma classNim_terminal_pair {α : Type*} [Finite α] {C : Set (Set α)} {W M : Set α}
    (hM : M ∈ maxNonGenSets C W) :
    (classNimZero C W M, classNimOne C W M) = if pty M = 0 then (0, 1) else (1, 0) := by
  have hterm := lem17_terminal_classType (classOptions_eq_empty_of_mem_maxNonGenSets hM)
  rw [classType_def] at hterm
  by_cases hp : pty M = 0 <;> simp only [hp, ↓reduceIte] at hterm ⊢ <;>
    exact Prod.ext ((Prod.mk.injEq _ _ _ _).mp ((Prod.mk.injEq _ _ _ _).mp hterm).2).1
      ((Prod.mk.injEq _ _ _ _).mp ((Prod.mk.injEq _ _ _ _).mp hterm).2).2

private lemma pairStep_swap {p : ℕ} (hp : p = 0 ∨ p = 1) (S : Set (ℕ × ℕ)) :
    pairStep (1 - p) (Prod.swap '' S) = (pairStep p S).swap := by
  have hfst : Prod.fst '' (Prod.swap '' S) = Prod.snd '' S := by ext x; simp [Set.image_image]
  have hsnd : Prod.snd '' (Prod.swap '' S) = Prod.fst '' S := by ext x; simp [Set.image_image]
  rcases hp with rfl | rfl <;> simp [pairStep, hfst, hsnd]

private lemma pairStep_one_eq (S : Set (ℕ × ℕ)) :
    pairStep 1 S = (pairStep 0 (Prod.swap '' S)).swap := by
  have hfst : Prod.fst '' (Prod.swap '' S) = Prod.snd '' S := by ext x; simp [Set.image_image]
  have hsnd : Prod.snd '' (Prod.swap '' S) = Prod.fst '' S := by ext x; simp [Set.image_image]
  simp [pairStep, hfst, hsnd]

private lemma pairStep_singleton_10 {p : ℕ} (hp : p = 0 ∨ p = 1) :
    pairStep p {(1, 0)} = (1, 0) := by
  rcases hp with rfl | rfl <;>
    simp only [pairStep, one_ne_zero, ↓reduceIte, Set.image_singleton]
  · rw [setMex_singleton_zero, Set.union_self, setMex_singleton_of_ne_zero one_ne_zero]
  · rw [setMex_singleton_of_ne_zero one_ne_zero, Set.union_self, setMex_singleton_zero]

private lemma pairStep_singleton_01 {p : ℕ} (hp : p = 0 ∨ p = 1) :
    pairStep p {(0, 1)} = (0, 1) := by
  rcases hp with rfl | rfl <;>
    simp only [pairStep, one_ne_zero, ↓reduceIte, Set.image_singleton]
  · rw [setMex_singleton_of_ne_zero one_ne_zero, Set.union_self, setMex_singleton_zero]
  · rw [setMex_singleton_zero, Set.union_self, setMex_singleton_of_ne_zero one_ne_zero]

private lemma pairStep_zero_pair {a b c d : ℕ} (m₁ m₂ : ℕ)
    (h1a : m₁ ≠ b ∧ m₁ ≠ d) (h1b : ∀ k < m₁, k = b ∨ k = d)
    (h2a : m₂ ≠ a ∧ m₂ ≠ c ∧ m₂ ≠ m₁) (h2b : ∀ k < m₂, k = a ∨ k = c ∨ k = m₁) :
    pairStep 0 {(a, b), (c, d)} = (m₁, m₂) := by
  simp only [pairStep, ↓reduceIte, Set.image_pair]
  have h1 : setMex ({b, d} : Set ℕ) = m₁ :=
    mex_eq_of_finite (Set.toFinite _) (by simp [h1a]) (fun k hk ↦ by simpa using h1b k hk)
  have h2 : setMex ({a, c} ∪ {m₁} : Set ℕ) = m₂ :=
    mex_eq_of_finite (Set.toFinite _) (by simp [h2a])
      (fun k hk ↦ by rcases h2b k hk with rfl | rfl | rfl <;> simp)
  rw [h1, h2]

private lemma pairStep_one_pair {a b c d : ℕ} (m₁ m₂ : ℕ)
    (h1a : m₂ ≠ a ∧ m₂ ≠ c) (h1b : ∀ k < m₂, k = a ∨ k = c)
    (h2a : m₁ ≠ b ∧ m₁ ≠ d ∧ m₁ ≠ m₂) (h2b : ∀ k < m₁, k = b ∨ k = d ∨ k = m₂) :
    pairStep 1 {(a, b), (c, d)} = (m₁, m₂) := by
  simp only [pairStep_one_eq, Set.image_pair, Prod.swap_prod_mk]
  rw [pairStep_zero_pair m₂ m₁ h1a h1b h2a h2b, Prod.swap_prod_mk]

private lemma card_filter_pty_add {α β : Type*} (f : β → Set α) (A : Finset β) :
    (A.filter fun b ↦ pty (f b) = 0).card + (A.filter fun b ↦ pty (f b) = 1).card = A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.filter_insert, Finset.filter_insert, Finset.card_insert_of_notMem ha]
    rcases pty_eq_zero_or_one (f a) with h | h
    · simp only [h, ↓reduceIte, zero_ne_one]
      rw [Finset.card_insert_of_notMem (by simp [ha])]; omega
    · simp only [h, one_ne_zero, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [ha])]; omega

private lemma pty_image_cases {α β γ : Type*} (f : β → Set α) {A : Finset β}
    (hAne : A.Nonempty) (v0 v1 : γ) :
    (fun a ↦ if pty (f a) = 0 then v0 else v1) '' ↑A =
      if (A.filter fun a ↦ pty (f a) = 1).card = 0 then {v0}
      else if (A.filter fun a ↦ pty (f a) = 0).card = 0 then {v1} else {v0, v1} := by
  classical
  set e := (A.filter fun a ↦ pty (f a) = 0).card
  set o := (A.filter fun a ↦ pty (f a) = 1).card
  by_cases ho0 : o = 0
  · have hAll : ∀ a ∈ A, pty (f a) = 0 := fun a ha ↦
      (pty_eq_zero_or_one (f a)).resolve_right fun h ↦ by
        have hpos : 0 < o := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, h⟩⟩
        omega
    ext p; simp only [ho0, ↓reduceIte, Set.mem_image, Finset.mem_coe, Set.mem_singleton_iff]
    exact ⟨fun ⟨a, ha, hEq⟩ ↦ by simpa [hAll a ha] using hEq.symm,
      fun hEq ↦ let ⟨a, ha⟩ := hAne; ⟨a, ha, by simp [hAll a ha, hEq]⟩⟩
  · by_cases he0 : e = 0
    · have hAll : ∀ a ∈ A, pty (f a) = 1 := fun a ha ↦
        (pty_eq_zero_or_one (f a)).resolve_left fun h ↦ by
          have hpos : 0 < e := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, h⟩⟩
          omega
      ext p; simp only [ho0, he0, ↓reduceIte, Set.mem_image, Finset.mem_coe, Set.mem_singleton_iff]
      exact ⟨fun ⟨a, ha, hEq⟩ ↦ by simpa [hAll a ha] using hEq.symm,
        fun hEq ↦ let ⟨a, ha⟩ := hAne; ⟨a, ha, by simp [hAll a ha, hEq]⟩⟩
    · obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero he0)
      obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ho0)
      rw [Finset.mem_filter] at ha0 ha1
      ext p; simp only [ho0, he0, ↓reduceIte, Set.mem_image, Finset.mem_coe, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨a, ha, hEq⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hp : pty (f a) = 0
        · left; simpa [hp] using hEq.symm
        · right; simpa [hp] using hEq.symm
      · rcases h with rfl | rfl
        · exact ⟨a0, ha0.1, by simp [ha0.2]⟩
        · exact ⟨a1, ha1.1, by simp [ha1.2]⟩

private lemma four_branch_of_ite {n e o : ℕ}
    (h : n = if o = 0 then 0 else if e = 0 then 1 else 2) :
    (e = 0 ∧ o = 0 → n = 0) ∧ (1 ≤ e ∧ o = 0 → n = 0) ∧
    (e = 0 ∧ 1 ≤ o → n = 1) ∧ (1 ≤ e ∧ 1 ≤ o → n = 2) :=
  ⟨fun ⟨_, ho⟩ ↦ by rw [h]; split_ifs; omega,
   fun ⟨_, ho⟩ ↦ by rw [h]; split_ifs; omega,
   fun ⟨he, ho⟩ ↦ by rw [h]; split_ifs <;> omega,
   fun ⟨he, ho⟩ ↦ by rw [h]; split_ifs <;> omega⟩

end MexAndParityHelpers

section DisjointMaxNonGen

variable {α β : Type*}

/-- If `∅ ∈ maxNonGenSets C W`, then `∅` is terminal and `Set.avoidanceNim C W = 0`. -/
theorem avoidanceNim_eq_zero_of_empty_mem_maxNonGenSets [Finite α]
    {C : Set (Set α)} {W : Set α} (h0 : (∅ : Set α) ∈ maxNonGenSets C W) :
    Set.avoidanceNim C W = 0 := by
  rw [avoidanceNim_eq_classNimZero_frattini (mem_maxNonGenSets_iff.mp h0).1]
  have hfratt : frattiniSubset C W = ∅ :=
    Set.eq_empty_of_subset_empty (by rw [frattiniSubset_def]; exact Set.sInter_subset_of_mem h0)
  have hterm := lem17_terminal_classType (classOptions_eq_empty_of_mem_maxNonGenSets h0)
  simp only [pty_empty, ↓reduceIte, classType_def] at hterm
  rw [hfratt]
  exact ((Prod.mk.injEq _ _ _ _).mp ((Prod.mk.injEq _ _ _ _).mp hterm).2).1

private lemma nonempty_of_mem_disjointMaxNonGen {C : Set (Set α)} {W : Set α}
    (B : Finset β) (M : β → Set α) (hInj : Set.InjOn M ↑B)
    (hMax : maxNonGenSets C W = M '' ↑B)
    (hB2 : 2 ≤ B.card) {b : β} (hb : b ∈ B) : (M b).Nonempty := by
  obtain ⟨b', hb', hne⟩ := Finset.exists_mem_ne hB2 b
  by_contra hEmpty
  have hMbEmpty : M b = ∅ := Set.not_nonempty_iff_eq_empty.mp hEmpty
  have hMbMem : M b ∈ maxNonGenSets C W := hMax ▸ ⟨b, hb, rfl⟩
  have hMb'Mem : M b' ∈ maxNonGenSets C W := hMax ▸ ⟨b', hb', rfl⟩
  have hNe : M b ≠ M b' := fun hEq ↦ hne (hInj.eq_iff hb hb' |>.mp hEq).symm
  have hng := (mem_maxNonGenSets_iff.mp hMb'Mem).1
  rw [isNonGenerating_iff] at hng
  exact hng (isGenerating_iff.mp
    ((mem_maxNonGenSets_iff.mp hMbMem).2 _ ((hMbEmpty ▸ Set.empty_subset _).ssubset_of_ne hNe)))

private lemma unique_mem_disjointMaxNonGen {C : Set (Set α)} {W : Set α}
    (B : Finset β) (M : β → Set α)
    (hMax : maxNonGenSets C W = M '' ↑B)
    (hDisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (M b₁) (M b₂))
    {b : β} (hb : b ∈ B) {x : α} (hx : x ∈ M b) :
    {N ∈ maxNonGenSets C W | {x} ⊆ N} = {M b} := by
  ext N
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨hN, hxN⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · rw [hMax] at hN
    obtain ⟨b', hb', rfl⟩ := hN
    by_cases hbb' : b = b'
    · subst hbb'; rfl
    · exact absurd (hxN rfl) (Set.disjoint_left.mp (hDisj b hb b' hb' hbb') hx)
  · subst hEq
    exact ⟨hMax ▸ ⟨b, hb, rfl⟩, Set.singleton_subset_iff.mpr hx⟩

/-- When `2 ≤ B.card` and `maxNonGenSets C W = M '' ↑B` is pairwise disjoint, the Frattini
subset is `∅` and `classOptions C W ∅` equals `M '' ↑B`. -/
theorem classOptions_empty_of_disjointMaxNonGen [Finite α] {C : Set (Set α)} {W : Set α}
    (B : Finset β) (M : β → Set α) (hInj : Set.InjOn M ↑B)
    (hMax : maxNonGenSets C W = M '' ↑B)
    (hDisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (M b₁) (M b₂)) (hB2 : 2 ≤ B.card) :
    frattiniSubset C W = ∅ ∧ classOptions C W ∅ = M '' ↑B := by
  obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  have hfratt : frattiniSubset C W = ∅ := by
    rw [frattiniSubset_def, Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Set.mem_sInter] at hx
    exact Set.disjoint_left.mp (hDisj b₁ hb₁ b₂ hb₂ hne)
      (hx (M b₁) (hMax ▸ ⟨b₁, hb₁, rfl⟩)) (hx (M b₂) (hMax ▸ ⟨b₂, hb₂, rfl⟩))
  refine ⟨hfratt, ?_⟩
  ext J
  rw [mem_classOptions_iff]
  refine ⟨fun ⟨_, _, x, _, hng, hJ⟩ ↦ ?_, ?_⟩
  · obtain ⟨N, hN, hxN⟩ := exists_maxNonGenSet_superset hng
    rw [hMax] at hN
    obtain ⟨b, hb, rfl⟩ := hN
    have hxMb : x ∈ M b := hxN (Set.mem_insert x ∅)
    rw [hJ, ceiling_def, insert_empty_eq, unique_mem_disjointMaxNonGen B M hMax hDisj hb hxMb,
      Set.sInter_singleton]
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨x, hxMb⟩ := nonempty_of_mem_disjointMaxNonGen B M hInj hMax hB2 hb
    have hMbMax : M b ∈ maxNonGenSets C W := hMax ▸ ⟨b, hb, rfl⟩
    refine ⟨mem_intersectionSubsets_iff.mpr ⟨{M b}, Set.singleton_nonempty _,
      Set.singleton_subset_iff.mpr hMbMax, (Set.sInter_singleton _).symm⟩,
      Set.nonempty_iff_ne_empty.mp ⟨x, hxMb⟩, x, Set.notMem_empty x, ?_, ?_⟩
    · exact (mem_maxNonGenSets_iff.mp hMbMax).1.subset (Set.insert_subset hxMb (Set.empty_subset _))
    · rw [ceiling_def, insert_empty_eq, unique_mem_disjointMaxNonGen B M hMax hDisj hb hxMb,
        Set.sInter_singleton]

/-- When `2 ≤ B.card` and `maxNonGenSets C W = M '' ↑B` is pairwise disjoint, the root Nim-pair
`(classNimZero C W ∅, classNimOne C W ∅)` depends only on whether the even- and odd-parity counts
`e` and `o` are zero. -/
theorem classType_empty_of_disjointMaxNonGen [Finite α] {C : Set (Set α)} {W : Set α}
    (B : Finset β) (M : β → Set α) (hInj : Set.InjOn M ↑B)
    (hMax : maxNonGenSets C W = M '' ↑B)
    (hDisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (M b₁) (M b₂)) (hB2 : 2 ≤ B.card) :
    let e := (B.filter fun b ↦ pty (M b) = 0).card
    let o := (B.filter fun b ↦ pty (M b) = 1).card
    (classNimZero C W ∅, classNimOne C W ∅) =
      if o = 0 then (0, 1) else if e = 0 then (1, 0) else (2, 3) := by
  classical
  dsimp only
  have hopt := (classOptions_empty_of_disjointMaxNonGen B M hInj hMax hDisj hB2).2
  have hImg : (fun J ↦ (classNimZero C W J, classNimOne C W J)) '' classOptions C W ∅ =
      (fun b ↦ if pty (M b) = 0 then (0, 1) else (1, 0)) '' ↑B := by
    rw [hopt, Set.image_image]
    ext p; simp only [Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨b, hb, hEq⟩ ↦ ⟨b, hb, (classNim_terminal_pair (hMax ▸ ⟨b, hb,
      rfl⟩)).symm.trans hEq⟩,
      fun ⟨b, hb, hEq⟩ ↦ ⟨b, hb, (classNim_terminal_pair (hMax ▸ ⟨b, hb, rfl⟩)).trans hEq⟩⟩
  rw [classNimPair_eq_pairStep C W ∅, pty_empty, hImg,
    pty_image_cases M (Finset.card_pos.mp (by omega)) (0, 1) (1, 0)]
  split_ifs with ho0 he0
  · exact pairStep_singleton_01 (Or.inl rfl)
  · exact pairStep_singleton_10 (Or.inl rfl)
  · rw [Set.pair_comm]
    exact pairStep_zero_pair 2 3 (by omega) (fun _ _ ↦ by omega) (by omega) (fun _ _ ↦ by omega)

/-- Nim-number formula when `∅` is non-generating and `maxNonGenSets C W = M '' ↑B` is an
injective pairwise-disjoint family indexed by `B : Finset β`. -/
theorem avoidanceNim_disjointMaxNonGen [Finite α] {C : Set (Set α)} {W : Set α}
    (h0 : IsNonGenerating C W ∅) (B : Finset β) (M : β → Set α) (hInj : Set.InjOn M ↑B)
    (hMax : maxNonGenSets C W = M '' ↑B)
    (hDisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (M b₁) (M b₂)) :
    let e := (B.filter fun b ↦ pty (M b) = 0).card
    let o := (B.filter fun b ↦ pty (M b) = 1).card
    Set.avoidanceNim C W = if o = 0 then 0 else if e = 0 then 1 else 2 := by
  dsimp only
  rcases Nat.lt_trichotomy B.card 1 with hB0 | hB1 | hB2
  · obtain ⟨N, hN, _⟩ := exists_maxNonGenSet_superset h0
    rw [hMax, (Finset.card_eq_zero (s := B)).mp (by omega), Finset.coe_empty, Set.image_empty] at hN
    exact absurd hN (Set.notMem_empty N)
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB1
    have hfratt : frattiniSubset C W = M b := by
      rw [frattiniSubset_def, hMax, Finset.coe_singleton, Set.image_singleton, Set.sInter_singleton]
    have htp := congrArg Prod.fst
      (classNim_terminal_pair (hMax ▸ ⟨b, Finset.mem_singleton_self b, rfl⟩ :
        M b ∈ maxNonGenSets C W))
    dsimp only at htp
    rw [avoidanceNim_eq_classNimZero_frattini h0, hfratt, htp]
    rcases pty_eq_zero_or_one (M b) with h | h <;>
      simp [Finset.filter_singleton, h]
  · have hopt := classOptions_empty_of_disjointMaxNonGen B M hInj hMax hDisj hB2
    have hz := congrArg Prod.fst (classType_empty_of_disjointMaxNonGen B M hInj hMax hDisj hB2)
    rw [avoidanceNim_eq_classNimZero_frattini h0, hopt.1]
    dsimp only at hz ⊢; rw [hz]; split_ifs <;> rfl

/-- Four-branch form of `avoidanceNim_disjointMaxNonGen`. -/
theorem avoidanceNim_disjointMaxNonGen_cases [Finite α] {C : Set (Set α)} {W : Set α}
    (h0 : IsNonGenerating C W ∅) (B : Finset β) (M : β → Set α) (hInj : Set.InjOn M ↑B)
    (hMax : maxNonGenSets C W = M '' ↑B)
    (hDisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (M b₁) (M b₂)) :
    let e := (B.filter fun b ↦ pty (M b) = 0).card
    let o := (B.filter fun b ↦ pty (M b) = 1).card
    (e = 0 ∧ o = 0 → Set.avoidanceNim C W = 0) ∧
    (1 ≤ e ∧ o = 0 → Set.avoidanceNim C W = 0) ∧
    (e = 0 ∧ 1 ≤ o → Set.avoidanceNim C W = 1) ∧
    (1 ≤ e ∧ 1 ≤ o → Set.avoidanceNim C W = 2) :=
  four_branch_of_ite (avoidanceNim_disjointMaxNonGen h0 B M hInj hMax hDisj)

/-- Combined Nim-number formula for disjoint families `M` on `B` allowing the empty-index case
`B = ∅` where `maxNonGenSets C W = {∅}`. -/
theorem avoidanceNim_disjointMaxNonGen_or_empty [Finite α] {C : Set (Set α)} {W : Set α}
    (h0 : IsNonGenerating C W ∅) (B : Finset β) (M : β → Set α) (hInj : Set.InjOn M ↑B)
    (hMaxEmpty : B = ∅ → maxNonGenSets C W = {∅})
    (hMaxNe : B.Nonempty → maxNonGenSets C W = M '' ↑B)
    (hDisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (M b₁) (M b₂)) :
    let e := (B.filter fun b ↦ pty (M b) = 0).card
    let o := (B.filter fun b ↦ pty (M b) = 1).card
    Set.avoidanceNim C W = if o = 0 then 0 else if e = 0 then 1 else 2 := by
  by_cases hB : B = ∅
  · have hmem : (∅ : Set α) ∈ maxNonGenSets C W := by rw [hMaxEmpty hB]; rfl
    simp [hB, avoidanceNim_eq_zero_of_empty_mem_maxNonGenSets hmem]
  · exact avoidanceNim_disjointMaxNonGen h0 B M hInj
      (hMaxNe (Finset.nonempty_iff_ne_empty.mpr hB)) hDisj

/-- Four-branch form of `avoidanceNim_disjointMaxNonGen_or_empty`. -/
theorem avoidanceNim_disjointMaxNonGen_or_empty_cases [Finite α] {C : Set (Set α)} {W : Set α}
    (h0 : IsNonGenerating C W ∅) (B : Finset β) (M : β → Set α) (hInj : Set.InjOn M ↑B)
    (hMaxEmpty : B = ∅ → maxNonGenSets C W = {∅})
    (hMaxNe : B.Nonempty → maxNonGenSets C W = M '' ↑B)
    (hDisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (M b₁) (M b₂)) :
    let e := (B.filter fun b ↦ pty (M b) = 0).card
    let o := (B.filter fun b ↦ pty (M b) = 1).card
    (e = 0 ∧ o = 0 → Set.avoidanceNim C W = 0) ∧
    (1 ≤ e ∧ o = 0 → Set.avoidanceNim C W = 0) ∧
    (e = 0 ∧ 1 ≤ o → Set.avoidanceNim C W = 1) ∧
    (1 ≤ e ∧ 1 ≤ o → Set.avoidanceNim C W = 2) :=
  four_branch_of_ite (avoidanceNim_disjointMaxNonGen_or_empty h0 B M hInj hMaxEmpty hMaxNe hDisj)

end DisjointMaxNonGen

section DisjointCompl

variable {α β : Type*}

private lemma sdiff_nonempty_of_mem_maxNonGenSets {C : Set (Set α)} {W M₀ : Set α}
    (hM₀ : M₀ ∈ maxNonGenSets C W) : (Set.univ \ M₀).Nonempty := by
  by_contra hEmpty
  have hUniv : M₀ = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ by_contra fun hx ↦ hEmpty ⟨x, Set.mem_univ x, hx⟩
  have hGen : IsGenerating C W M₀ := by
    rw [hUniv, isGenerating_iff]
    exact (Set.subset_univ W).trans (Set.subset_convexityHull C Set.univ)
  have hng := (mem_maxNonGenSets_iff.mp hM₀).1
  rw [isNonGenerating_iff] at hng
  exact hng (isGenerating_iff.mp hGen)

/-- When `maxNonGenSets C W = M '' ↑B` has pairwise disjoint complements `Set.univ \ M b`, the
map `M` is injective on `B`. -/
theorem injOn_of_maxNonGenSets_disjointCompl {C : Set (Set α)} {W : Set α}
    (B : Finset β) (M : β → Set α) (hMax : maxNonGenSets C W = M '' ↑B)
    (hDisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (Set.univ \ M b₁) (Set.univ \ M b₂)) :
    Set.InjOn M ↑B := by
  intro b₁ hb₁ b₂ hb₂ hEq
  by_contra hne
  have hD := hDisj b₁ hb₁ b₂ hb₂ hne
  rw [← hEq] at hD
  obtain ⟨x, hx⟩ := sdiff_nonempty_of_mem_maxNonGenSets (hMax ▸ ⟨b₁, hb₁, rfl⟩ :
    M b₁ ∈ maxNonGenSets C W)
  exact Set.disjoint_left.mp hD hx hx

private lemma sdiff_subset_of_ne_disjointCompl
    (B : Finset β) (M : β → Set α)
    (hDisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (Set.univ \ M b₁) (Set.univ \ M b₂))
    {b₁ b₂ : β} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hne : b₁ ≠ b₂) :
    Set.univ \ M b₁ ⊆ M b₂ := fun x ⟨_, hx1⟩ ↦ by
  by_contra hx2
  exact Set.disjoint_left.mp (hDisj b₁ hb₁ b₂ hb₂ hne) ⟨Set.mem_univ x, hx1⟩ ⟨Set.mem_univ x, hx2⟩

private lemma iInter_subset_iff_disjointCompl {C : Set (Set α)} {W : Set α}
    (B : Finset β) (M : β → Set α) (hMax : maxNonGenSets C W = M '' ↑B)
    (hDisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (Set.univ \ M b₁) (Set.univ \ M b₂))
    {A : Finset β} (hAB : A ⊆ B) {b : β} (hb : b ∈ B) :
    (⋂ a ∈ A, M a) ⊆ M b ↔ b ∈ A := by
  refine ⟨fun hSub ↦ by_contra fun hbA ↦ ?_, fun hbA _ hx ↦ Set.mem_iInter₂.mp hx b hbA⟩
  obtain ⟨x, hx⟩ := sdiff_nonempty_of_mem_maxNonGenSets (hMax ▸ ⟨b, hb, rfl⟩ :
    M b ∈ maxNonGenSets C W)
  have hxA : x ∈ ⋂ a ∈ A, M a := Set.mem_iInter₂.mpr fun a ha ↦
    sdiff_subset_of_ne_disjointCompl B M hDisj hb (hAB ha) (fun hEq ↦ hbA (hEq ▸ ha)) hx
  exact hx.2 (hSub hxA)

private lemma iInter_inj_disjointCompl {C : Set (Set α)} {W : Set α}
    (B : Finset β) (M : β → Set α) (hMax : maxNonGenSets C W = M '' ↑B)
    (hDisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (Set.univ \ M b₁) (Set.univ \ M b₂))
    {A₁ A₂ : Finset β} (hA₁ : A₁ ⊆ B) (hA₂ : A₂ ⊆ B)
    (hEq : (⋂ a ∈ A₁, M a) = (⋂ a ∈ A₂, M a)) : A₁ = A₂ := by
  ext b
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · have hbB : b ∈ B := hA₁ hb
    rw [← iInter_subset_iff_disjointCompl B M hMax hDisj hA₂ hbB, ← hEq]
    exact (iInter_subset_iff_disjointCompl B M hMax hDisj hA₁ hbB).mpr hb
  · have hbB : b ∈ B := hA₂ hb
    rw [← iInter_subset_iff_disjointCompl B M hMax hDisj hA₁ hbB, hEq]
    exact (iInter_subset_iff_disjointCompl B M hMax hDisj hA₂ hbB).mpr hb

/-- When `maxNonGenSets C W = M '' ↑B`, the collection `intersectionSubsets C W` consists
precisely of the intersections `⋂ b ∈ A, M b` over nonempty `A ⊆ B`. -/
theorem intersectionSubsets_eq_image_disjointCompl {C : Set (Set α)} {W : Set α}
    (B : Finset β) (M : β → Set α) (hMax : maxNonGenSets C W = M '' ↑B) :
    intersectionSubsets C W =
      (fun A : Finset β ↦ ⋂ b ∈ A, M b) '' {A : Finset β | A.Nonempty ∧ A ⊆ B} := by
  classical
  ext I
  rw [mem_intersectionSubsets_iff, Set.mem_image]
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨𝒩, h𝒩ne, h𝒩sub, hI⟩ ↦ ?_, ?_⟩
  · refine ⟨B.filter fun b ↦ M b ∈ 𝒩, ⟨?_, Finset.filter_subset _ B⟩, ?_⟩
    · obtain ⟨N, hN⟩ := h𝒩ne
      have hNmax : N ∈ maxNonGenSets C W := h𝒩sub hN
      rw [hMax] at hNmax
      obtain ⟨b, hb, rfl⟩ := hNmax
      exact ⟨b, Finset.mem_filter.mpr ⟨hb, hN⟩⟩
    · ext x
      simp only [hI, Set.mem_iInter, Finset.mem_filter, Set.mem_sInter]
      refine ⟨fun hx N hN ↦ ?_, fun hx b ⟨_, hb𝒩⟩ ↦ hx (M b) hb𝒩⟩
      have hNmax : N ∈ maxNonGenSets C W := h𝒩sub hN
      rw [hMax] at hNmax
      obtain ⟨b, hb, rfl⟩ := hNmax
      exact hx b ⟨hb, hN⟩
  · rintro ⟨A, ⟨⟨b₀, hb₀⟩, hAB⟩, rfl⟩
    refine ⟨M '' ↑A, ⟨M b₀, b₀, hb₀, rfl⟩, ?_, ?_⟩
    · intro N ⟨b, hb, hEq⟩
      rw [hMax]
      exact ⟨b, hAB hb, hEq⟩
    · ext x
      simp only [Set.mem_iInter, Set.mem_sInter, Set.mem_image, Finset.mem_coe,
        forall_exists_index, and_imp]
      exact ⟨fun hx N b hb hEq ↦ hEq ▸ hx b hb, fun hx b hb ↦ hx (M b) b hb rfl⟩

/-- Structure-class options from `⋂ b ∈ A, M b` for a nonempty `A ⊆ B`: empty when `A.card = 1`,
and the image of `fun a ↦ ⋂ b ∈ (A : Set β) \ {a}, M b` over `a ∈ A` when `2 ≤ A.card`. -/
theorem classOptions_iInter_disjointCompl {C : Set (Set α)} {W : Set α}
    (B : Finset β) (M : β → Set α) (hMax : maxNonGenSets C W = M '' ↑B)
    (hDisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (Set.univ \ M b₁) (Set.univ \ M b₂))
    {A : Finset β} (hAB : A ⊆ B) :
    (A.card = 1 → classOptions C W (⋂ b ∈ A, M b) = ∅) ∧
    (2 ≤ A.card →
      classOptions C W (⋂ b ∈ A, M b) = (fun a ↦ ⋂ b ∈ (A : Set β) \ {a}, M b) '' ↑A) := by
  classical
  have hEraseEq : ∀ a, (⋂ b ∈ A.erase a, M b) = ⋂ b ∈ (A : Set β) \ {a}, M b := fun a ↦ by
    ext x; simp [Finset.mem_erase, and_comm]
  refine ⟨fun hA1 ↦ ?_, fun hA2 ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
    have haB : a ∈ B := hAB (Finset.mem_singleton_self a)
    have hMa : (⋂ b ∈ ({a} : Finset β), M b) = M a := by ext x; simp
    rw [hMa]
    exact classOptions_eq_empty_of_mem_maxNonGenSets (hMax ▸ ⟨a, haB, rfl⟩)
  · set M_A : Set α := ⋂ b ∈ A, M b
    have hStep : ∀ {a : β} (_ha : a ∈ A) {x : α}, x ∈ Set.univ \ M a →
        x ∉ M_A ∧ IsNonGenerating C W (insert x M_A) ∧
          ceiling C W (insert x M_A) = (⋂ b ∈ A.erase a, M b) := by
      intro a ha x hx
      have hxMA : x ∉ M_A := fun hxM ↦ hx.2 (Set.mem_iInter₂.mp hxM a ha)
      have hSubIff : ∀ b ∈ B, insert x M_A ⊆ M b ↔ b ∈ A.erase a := fun b hbB ↦ by
        refine ⟨fun hSub ↦ Finset.mem_erase.mpr ⟨fun hba ↦ hx.2 (hSub (Set.mem_insert x M_A) |>
          fun h ↦ hba ▸ h), ?_⟩, fun hbE ↦ ?_⟩
        · rw [← iInter_subset_iff_disjointCompl B M hMax hDisj hAB hbB]
          exact (Set.subset_insert x M_A).trans hSub
        · obtain ⟨hne, hbA⟩ := Finset.mem_erase.mp hbE
          exact Set.insert_subset
            (sdiff_subset_of_ne_disjointCompl B M hDisj (hAB ha) hbB hne.symm hx)
            (Set.biInter_subset_of_mem hbA)
      have hEraseNe : (A.erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
      obtain ⟨b0, hb0⟩ := hEraseNe
      have hNg : IsNonGenerating C W (insert x M_A) :=
        (mem_maxNonGenSets_iff.mp (hMax ▸ ⟨b0, hAB (Finset.erase_subset _ _ hb0), rfl⟩)).1.subset
          ((hSubIff b0 (hAB (Finset.erase_subset _ _ hb0))).mpr hb0)
      have hCeil : ceiling C W (insert x M_A) = ⋂ b ∈ A.erase a, M b := by
        rw [ceiling_def]
        ext y
        simp only [Set.mem_sInter, Set.mem_ofPred_eq, Set.mem_iInter₂]
        refine ⟨fun hy b hbE ↦ hy (M b) ⟨hMax ▸ ⟨b, hAB (Finset.erase_subset _ _ hbE), rfl⟩,
          (hSubIff b (hAB (Finset.erase_subset _ _ hbE))).mpr hbE⟩, fun hy N ⟨hN, hSub⟩ ↦ ?_⟩
        rw [hMax] at hN
        obtain ⟨b, hbB, rfl⟩ := hN
        exact hy b ((hSubIff b hbB).mp hSub)
      exact ⟨hxMA, hNg, hCeil⟩
    ext J
    rw [mem_classOptions_iff]
    refine ⟨fun ⟨_, _, x, hxMA, _, hJ⟩ ↦ ?_, ?_⟩
    · have hEx : ∃ a ∈ A, x ∈ Set.univ \ M a := by
        by_contra hAll
        push Not at hAll
        exact hxMA (Set.mem_iInter₂.mpr fun a ha ↦
          by_contra fun hxa ↦ hAll a ha ⟨Set.mem_univ x, hxa⟩)
      obtain ⟨a, ha, hx⟩ := hEx
      refine ⟨a, ha, ?_⟩
      exact (hEraseEq a).symm.trans ((hStep ha hx).2.2.symm.trans hJ.symm)
    · rintro ⟨a, ha, rfl⟩
      have haB : a ∈ B := hAB ha
      obtain ⟨x, hx⟩ := sdiff_nonempty_of_mem_maxNonGenSets (hMax ▸ ⟨a, haB, rfl⟩ :
        M a ∈ maxNonGenSets C W)
      obtain ⟨hxMA, hNg, hCeil⟩ := hStep ha hx
      have hEraseNe : (A.erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
      have hJmem : (⋂ b ∈ A.erase a, M b) ∈ intersectionSubsets C W := by
        rw [intersectionSubsets_eq_image_disjointCompl B M hMax]
        exact ⟨A.erase a, ⟨hEraseNe, (Finset.erase_subset _ _).trans hAB⟩, rfl⟩
      have hJne : (⋂ b ∈ A.erase a, M b) ≠ M_A := fun hEq ↦ by
        have hSet := iInter_inj_disjointCompl B M hMax hDisj
          ((Finset.erase_subset _ _).trans hAB) hAB hEq
        have hNot : a ∉ A.erase a := Finset.notMem_erase a A
        rw [hSet] at hNot
        exact hNot ha
      dsimp only
      rw [← hEraseEq a]
      exact ⟨hJmem, hJne, x, hxMA, hNg, hCeil.symm⟩

/-- Parity formula for `⋂ b ∈ A, M b` in terms of `pty Set.univ` and the odd-complement count. -/
theorem pty_iInter_disjointCompl [Finite α]
    (B : Finset β) (M : β → Set α)
    (hDisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (Set.univ \ M b₁) (Set.univ \ M b₂))
    {A : Finset β} (hAB : A ⊆ B) :
    pty (⋂ b ∈ A, M b) =
      (pty (Set.univ : Set α) + (A.filter fun b ↦ pty (Set.univ \ M b) = 1).card) % 2 := by
  classical
  have hUnion : (⋃ b ∈ A, (Set.univ \ M b)).ncard % 2 =
      (A.filter fun b ↦ pty (Set.univ \ M b) = 1).card % 2 := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have haB : a ∈ B := hAB (Finset.mem_insert_self a s)
      have hsB : s ⊆ B := (Finset.subset_insert a s).trans hAB
      have ih' := ih hsB
      have hDisjU : Disjoint (Set.univ \ M a) (⋃ b ∈ s, (Set.univ \ M b)) :=
        Set.disjoint_iUnion₂_right.mpr fun b hb ↦
          hDisj a haB b (hsB hb) (ne_of_mem_of_not_mem hb ha).symm
      rw [Finset.set_biUnion_insert, Set.ncard_union_eq hDisjU (Set.toFinite _) (Set.toFinite _),
        Finset.filter_insert]
      rcases pty_eq_zero_or_one (Set.univ \ M a) with h | h
      · have hm : (Set.univ \ M a).ncard % 2 = 0 := by simpa [pty_def] using h
        simp only [h, zero_ne_one, ↓reduceIte]
        rw [Nat.add_mod, hm, ih']; omega
      · have hm : (Set.univ \ M a).ncard % 2 = 1 := by simpa [pty_def] using h
        simp only [h, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp [ha]), Nat.add_mod, hm, ih']; omega
  have hCompl : (⋂ b ∈ A, M b) = Set.univ \ ⋃ b ∈ A, (Set.univ \ M b) := by
    ext x; simp
  set U := ⋃ b ∈ A, (Set.univ \ M b)
  have hPart : (Set.univ \ U).ncard + U.ncard = (Set.univ : Set α).ncard := by
    rw [← Set.ncard_union_eq disjoint_sdiff_self_left (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_of_subset (Set.subset_univ U)]
  rw [hCompl, pty_def, pty_def]
  omega

private def sigPair (pS e o : ℕ) : ℕ × ℕ :=
  if pS = 0 then
    if e < o then (1, 0) else if o < e then (0, 1) else if o % 2 = 1 then (3, 2) else (2, 3)
  else
    if e < o then (0, 1) else if o < e then (1, 0) else if o % 2 = 1 then (2, 3) else (3, 2)

private lemma sigPair_one_swap (e o : ℕ) : sigPair 1 e o = (sigPair 0 e o).swap := by
  simp only [sigPair, one_ne_zero, ↓reduceIte]; split_ifs <;> rfl

private lemma sigPair_zero_lt {e o : ℕ} (h : e < o) : sigPair 0 e o = (1, 0) := by
  simp [sigPair, h]

private lemma sigPair_zero_gt {e o : ℕ} (h : o < e) : sigPair 0 e o = (0, 1) := by
  simp only [sigPair, ↓reduceIte]; split_ifs <;> first | rfl | omega

private lemma sigPair_zero_eq_odd {e o : ℕ} (he : e = o) (ho : o % 2 = 1) :
    sigPair 0 e o = (3, 2) := by
  simp only [sigPair, ↓reduceIte, he, Nat.lt_irrefl, ho]

private lemma sigPair_zero_eq_even {e o : ℕ} (he : e = o) (ho : o % 2 = 0) :
    sigPair 0 e o = (2, 3) := by
  simp only [sigPair, ↓reduceIte, he, Nat.lt_irrefl, ho, zero_ne_one]

private lemma sigPair_zero_step {e o : ℕ} (heo : 2 ≤ e + o) :
    sigPair 0 e o = pairStep ((0 + o) % 2)
      (if o = 0 then {sigPair 0 (e - 1) 0}
       else if e = 0 then {sigPair 0 0 (o - 1)}
       else {sigPair 0 (e - 1) o, sigPair 0 e (o - 1)}) := by
  by_cases ho0 : o = 0
  · subst ho0
    simp only [↓reduceIte, sigPair_zero_gt (by omega : 0 < e),
      sigPair_zero_gt (by omega : 0 < e - 1), show (0 + 0) % 2 = 0 by decide,
      pairStep_singleton_01 (Or.inl rfl)]
  · by_cases he0 : e = 0
    · subst he0
      have hp : (0 + o) % 2 = 0 ∨ (0 + o) % 2 = 1 := by omega
      simp only [ho0, ↓reduceIte, sigPair_zero_lt (by omega : 0 < o),
        sigPair_zero_lt (by omega : 0 < o - 1), pairStep_singleton_10 hp]
    · simp only [ho0, he0, ↓reduceIte]
      by_cases h1 : e + 2 ≤ o
      · have hp : (0 + o) % 2 = 0 ∨ (0 + o) % 2 = 1 := by omega
        rw [sigPair_zero_lt (by omega), sigPair_zero_lt (by omega), sigPair_zero_lt (by omega),
          Set.pair_eq_singleton, pairStep_singleton_10 hp]
      · by_cases h2 : o = e + 1
        · rcases Nat.mod_two_eq_zero_or_one e with he2 | he2
          · rw [sigPair_zero_lt (by omega), sigPair_zero_lt (by omega),
              sigPair_zero_eq_even (by omega) (by omega), show (0 + o) % 2 = 1 by omega]
            symm; refine pairStep_one_pair 1 0 ?_ ?_ ?_ ?_ <;> (try intro _ _) <;> omega
          · rw [sigPair_zero_lt (by omega), sigPair_zero_lt (by omega),
              sigPair_zero_eq_odd (by omega) (by omega), show (0 + o) % 2 = 0 by omega]
            symm; refine pairStep_zero_pair 1 0 ?_ ?_ ?_ ?_ <;> (try intro _ _) <;> omega
        · by_cases h3 : o = e
          · rcases Nat.mod_two_eq_zero_or_one o with ho2 | ho2
            · rw [sigPair_zero_eq_even h3.symm ho2, sigPair_zero_lt (by omega),
                sigPair_zero_gt (by omega), show (0 + o) % 2 = 0 by omega]
              symm; refine pairStep_zero_pair 2 3 ?_ ?_ ?_ ?_ <;> (try intro _ _) <;> omega
            · rw [sigPair_zero_eq_odd h3.symm ho2, sigPair_zero_lt (by omega),
                sigPair_zero_gt (by omega), show (0 + o) % 2 = 1 by omega]
              symm; refine pairStep_one_pair 3 2 ?_ ?_ ?_ ?_ <;> (try intro _ _) <;> omega
          · by_cases h4 : e = o + 1
            · rcases Nat.mod_two_eq_zero_or_one o with ho2 | ho2
              · rw [sigPair_zero_gt (by omega), sigPair_zero_eq_even (by omega) ho2,
                  sigPair_zero_gt (by omega), show (0 + o) % 2 = 0 by omega]
                symm; refine pairStep_zero_pair 0 1 ?_ ?_ ?_ ?_ <;> (try intro _ _) <;> omega
              · rw [sigPair_zero_gt (by omega), sigPair_zero_eq_odd (by omega) ho2,
                  sigPair_zero_gt (by omega), show (0 + o) % 2 = 1 by omega]
                symm; refine pairStep_one_pair 0 1 ?_ ?_ ?_ ?_ <;> (try intro _ _) <;> omega
            · have hp : (0 + o) % 2 = 0 ∨ (0 + o) % 2 = 1 := by omega
              rw [sigPair_zero_gt (by omega), sigPair_zero_gt (by omega),
                sigPair_zero_gt (by omega), Set.pair_eq_singleton, pairStep_singleton_01 hp]

private lemma sigPair_eq_pairStep {pS e o : ℕ} (hpS : pS = 0 ∨ pS = 1) (heo : 2 ≤ e + o)
    {S : Set (ℕ × ℕ)}
    (hS : S = if o = 0 then {sigPair pS (e - 1) 0}
      else if e = 0 then {sigPair pS 0 (o - 1)}
      else {sigPair pS (e - 1) o, sigPair pS e (o - 1)}) :
    sigPair pS e o = pairStep ((pS + o) % 2) S := by
  subst hS
  rcases hpS with rfl | rfl
  · exact sigPair_zero_step heo
  · have hp0 : (0 + o) % 2 = 0 ∨ (0 + o) % 2 = 1 := by omega
    have hmod : (1 + o) % 2 = 1 - (0 + o) % 2 := by omega
    rw [sigPair_one_swap, sigPair_zero_step heo, hmod, ← pairStep_swap hp0]
    congr 1; split_ifs <;> simp [sigPair_one_swap]

/-- For every nonempty `A ⊆ B`, the structure-class Nim-pair `(classNimZero, classNimOne)` at
`⋂ b ∈ A, M b` depends only on `pty Set.univ` and the signature `(e A, o A)`. -/
theorem classNim_iInter_disjointCompl [Finite α] {C : Set (Set α)} {W : Set α}
    (B : Finset β) (M : β → Set α) (hMax : maxNonGenSets C W = M '' ↑B)
    (hDisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (Set.univ \ M b₁) (Set.univ \ M b₂))
    {A : Finset β} (hAne : A.Nonempty) (hAB : A ⊆ B) :
    let e := (A.filter fun b ↦ pty (Set.univ \ M b) = 0).card
    let o := (A.filter fun b ↦ pty (Set.univ \ M b) = 1).card
    (classNimZero C W (⋂ b ∈ A, M b), classNimOne C W (⋂ b ∈ A, M b)) =
      if pty (Set.univ : Set α) = 0 then
        if e < o then (1, 0) else if o < e then (0, 1)
          else if o % 2 = 1 then (3, 2) else (2, 3)
      else
        if e < o then (0, 1) else if o < e then (1, 0)
          else if o % 2 = 1 then (2, 3) else (3, 2) := by
  classical
  dsimp only
  change (classNimZero C W (⋂ b ∈ A, M b), classNimOne C W (⋂ b ∈ A, M b)) =
    sigPair (pty (Set.univ : Set α)) (A.filter fun b ↦ pty (Set.univ \ M b) = 0).card
      (A.filter fun b ↦ pty (Set.univ \ M b) = 1).card
  induction hN : A.card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    have hptyMA := pty_iInter_disjointCompl B M hDisj hAB
    have hOpt := classOptions_iInter_disjointCompl B M hMax hDisj hAB
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · exfalso; have := Finset.card_pos.mpr hAne; omega
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hN
      have hMa : (⋂ b ∈ ({a} : Finset β), M b) = M a := by ext x; simp
      have htp := classNim_terminal_pair (hMax ▸ ⟨a, hAB (Finset.mem_singleton_self a), rfl⟩ :
        M a ∈ maxNonGenSets C W)
      rw [hMa] at hptyMA
      rw [hptyMA] at htp
      rcases pty_eq_zero_or_one (Set.univ : Set α) with hpS | hpS <;>
        rcases pty_eq_zero_or_one (Set.univ \ M a) with hpV | hpV <;>
        simp [htp, sigPair, hpS, hpV, Finset.filter_singleton]
    · set eA := (A.filter fun b ↦ pty (Set.univ \ M b) = 0).card
      set oA := (A.filter fun b ↦ pty (Set.univ \ M b) = 1).card
      have heo : eA + oA = A.card := card_filter_pty_add (fun b ↦ Set.univ \ M b) A
      have hErase : ∀ a ∈ A, (classNimZero C W (⋂ b ∈ (A : Set β) \ {a}, M b),
          classNimOne C W (⋂ b ∈ (A : Set β) \ {a}, M b)) =
          if pty (Set.univ \ M a) = 0 then sigPair (pty (Set.univ : Set α)) (eA - 1) oA
          else sigPair (pty (Set.univ : Set α)) eA (oA - 1) := fun a ha ↦ by
        have hEq : (⋂ b ∈ (A : Set β) \ {a}, M b) = ⋂ b ∈ A.erase a, M b := by
          ext x; simp [Finset.mem_erase, and_comm]
        have hAne' : (A.erase a).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
        rw [hEq, ih _ (by rw [Finset.card_erase_of_mem ha, ← hN]; omega) hAne'
          ((Finset.erase_subset _ _).trans hAB) rfl]
        have hf0 : ((A.erase a).filter fun b ↦ pty (Set.univ \ M b) = 0) =
            (A.filter fun b ↦ pty (Set.univ \ M b) = 0).erase a := by ext b; simp [and_assoc]
        have hf1 : ((A.erase a).filter fun b ↦ pty (Set.univ \ M b) = 1) =
            (A.filter fun b ↦ pty (Set.univ \ M b) = 1).erase a := by ext b; simp [and_assoc]
        rw [hf0, hf1]
        rcases pty_eq_zero_or_one (Set.univ \ M a) with hp | hp
        · simp only [hp, ↓reduceIte]
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, hp⟩),
            Finset.erase_eq_of_notMem (by simp [hp])]
        · simp only [hp, one_ne_zero, ↓reduceIte]
          rw [Finset.erase_eq_of_notMem (by simp [hp]),
            Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, hp⟩)]
      have hS_eq : ((fun J ↦ (classNimZero C W J, classNimOne C W J)) ''
          classOptions C W (⋂ b ∈ A, M b)) =
          (fun a ↦ if pty (Set.univ \ M a) = 0 then sigPair (pty (Set.univ : Set α)) (eA - 1) oA
            else sigPair (pty (Set.univ : Set α)) eA (oA - 1)) '' ↑A := by
        rw [hOpt.2 (by omega), Set.image_image]
        ext p; simp only [Set.mem_image, Finset.mem_coe]
        exact ⟨fun ⟨a, ha, hEq⟩ ↦ ⟨a, ha, (hErase a ha).symm.trans hEq⟩,
          fun ⟨a, ha, hEq⟩ ↦ ⟨a, ha, (hErase a ha).trans hEq⟩⟩
      have hS_eq2 : ((fun J ↦ (classNimZero C W J, classNimOne C W J)) ''
          classOptions C W (⋂ b ∈ A, M b)) =
          if oA = 0 then {sigPair (pty (Set.univ : Set α)) (eA - 1) 0}
          else if eA = 0 then {sigPair (pty (Set.univ : Set α)) 0 (oA - 1)}
          else {sigPair (pty (Set.univ : Set α)) (eA - 1) oA,
            sigPair (pty (Set.univ : Set α)) eA (oA - 1)} := by
        rw [hS_eq.trans (pty_image_cases (fun b ↦ Set.univ \ M b) hAne
          (sigPair (pty (Set.univ : Set α)) (eA - 1) oA)
          (sigPair (pty (Set.univ : Set α)) eA (oA - 1)))]
        split_ifs with ho0 he0
        · rw [show oA = 0 from ho0]
        · rw [show eA = 0 from he0]
        · rfl
      rw [classNimPair_eq_pairStep C W (⋂ b ∈ A, M b), hptyMA]
      exact (sigPair_eq_pairStep (pty_eq_zero_or_one Set.univ) (by omega) hS_eq2).symm

/-- Closed-form Nim-number formula for a nonempty family `maxNonGenSets C W = M '' ↑B` with
pairwise disjoint complements `Set.univ \ M b`. -/
theorem avoidanceNim_disjointCompl_eq [Finite α] {C : Set (Set α)} {W : Set α}
    (B : Finset β) (hB : B.Nonempty) (M : β → Set α) (hMax : maxNonGenSets C W = M '' ↑B)
    (hDisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (Set.univ \ M b₁) (Set.univ \ M b₂)) :
    let e := (B.filter fun b ↦ pty (Set.univ \ M b) = 0).card
    let o := (B.filter fun b ↦ pty (Set.univ \ M b) = 1).card
    Set.avoidanceNim C W =
      if pty (Set.univ : Set α) = 0 then
        if e < o then 1 else if o < e then 0 else if o % 2 = 1 then 3 else 2
      else
        if e < o then 0 else if o < e then 1 else if o % 2 = 1 then 2 else 3 := by
  have ⟨b₀, hb₀⟩ := hB
  have hMb0 : M b₀ ∈ maxNonGenSets C W := hMax ▸ ⟨b₀, hb₀, rfl⟩
  have h0 : IsNonGenerating C W ∅ := (mem_maxNonGenSets_iff.mp hMb0).1.subset (Set.empty_subset _)
  have hfratt : frattiniSubset C W = ⋂ b ∈ B, M b := by
    rw [frattiniSubset_def, hMax]
    ext x; simp
  have hcn := classNim_iInter_disjointCompl B M hMax hDisj hB (Finset.Subset.refl B)
  rw [avoidanceNim_eq_classNimZero_frattini h0, hfratt]
  have hz := congrArg Prod.fst hcn
  dsimp only at hz ⊢
  rw [hz]
  split_ifs <;> rfl

/-- Eight-branch signature formula for a nonempty family `maxNonGenSets C W = M '' ↑B` with
pairwise disjoint complements `Set.univ \ M b` (with `2 ↔ 3` swapped when `pty Set.univ = 1` and
`o = e`). -/
theorem avoidanceNim_disjointCompl_cases [Finite α] {C : Set (Set α)} {W : Set α}
    (B : Finset β) (hB : B.Nonempty) (M : β → Set α) (hMax : maxNonGenSets C W = M '' ↑B)
    (hDisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (Set.univ \ M b₁) (Set.univ \ M b₂)) :
    let e := (B.filter fun b ↦ pty (Set.univ \ M b) = 0).card
    let o := (B.filter fun b ↦ pty (Set.univ \ M b) = 1).card
    (pty (Set.univ : Set α) = 0 →
      (o > e → Set.avoidanceNim C W = 1) ∧
      (o < e → Set.avoidanceNim C W = 0) ∧
      (o = e ∧ o % 2 = 1 → Set.avoidanceNim C W = 3) ∧
      (o = e ∧ o % 2 = 0 → Set.avoidanceNim C W = 2)) ∧
    (pty (Set.univ : Set α) = 1 →
      (o > e → Set.avoidanceNim C W = 0) ∧
      (o < e → Set.avoidanceNim C W = 1) ∧
      (o = e ∧ o % 2 = 1 → Set.avoidanceNim C W = 2) ∧
      (o = e ∧ o % 2 = 0 → Set.avoidanceNim C W = 3)) := by
  have h := avoidanceNim_disjointCompl_eq B hB M hMax hDisj
  dsimp only at h ⊢
  refine ⟨fun hp0 ↦ ⟨?_, ?_, ?_, ?_⟩, fun hp1 ↦ ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    intro hc <;> rw [h] <;> split_ifs <;> omega

/-- Every disjoint-complement game has Nim-number at most `3`. -/
theorem avoidanceNim_disjointCompl_le_three [Finite α] {C : Set (Set α)} {W : Set α}
    (B : Finset β) (hB : B.Nonempty) (M : β → Set α) (hMax : maxNonGenSets C W = M '' ↑B)
    (hDisj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (Set.univ \ M b₁) (Set.univ \ M b₂)) :
    Set.avoidanceNim C W ≤ 3 := by
  rw [avoidanceNim_disjointCompl_eq B hB M hMax hDisj]
  split_ifs <;> omega

end DisjointCompl

end Papers.arxiv_2512_06267
