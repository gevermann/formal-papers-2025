module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Zhiyi Liu, Lihua Feng,
   Yongtao Li, "Two results on set families: Sturdiness and intersection", arXiv:2508.19723,
   https://arxiv.org/abs/2508.19723 (DOI: https://doi.org/10.1016/j.jcta.2025.106153).
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19723.ReductionLemma

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Extremal Separated Families and Fiber Counting

Extremal separated families $\mathcal{F}_0, \mathcal{G}_0, \mathcal{F}_a, \mathcal{G}_a$,
separated fiber weights $\omega_1, \omega_2$, and exact fiber counting under the reduction map
$A(H)$ from Sections 1.2 and 3.3 of Yongjiang Wu, Zhiyi Liu, Lihua Feng, and Yongtao Li,
*Two results on set families: Sturdiness and intersection* (`arXiv:2508.19723`,
`Frankl_sProblem.tex`).

## Main declarations

- **Extremal separated families (`Papers.arxiv_2508_19723`)**:
  `sepFamZeroLeft`, `sepFamZeroRight`, `sepFamLeft`, `sepFamRight`, `sepWeightNat`, `sepWeight`,
  `sepWeightNat_succ_le`, `sepWeight_isNonincreasingWeight`, `familyWeightNat`,
  `familyWeight_natCast`.
- **Fiber counting**:
  `card_separatedPowerset_filter_minBlockIndices_eq`, `card_separated_le_familyWeight`,
  `card_sepFamZeroLeft`, `card_sepFamZeroRight`, `card_sepFamLeft`, `card_sepFamRight`.

## Source correspondence

- `Frankl_sProblem.tex` Section 1.2 (`lines 213–220`): extremal separated families
  $\mathcal{F}_0, \mathcal{G}_0, \mathcal{F}_a, \mathcal{G}_a$.
- `Frankl_sProblem.tex` Section 3.3 (`lines 635–658`): fiber weights $\omega_1, \omega_2$ and
  fiber upper bounds for separated families.

## Formalization Notes

None for the fiber-counting identities in this module.
-/

public section

namespace Papers.arxiv_2508_19723

open Finset

section FiberCounting

/-- The left extremal separated family $\mathcal{F}_0 = \{F \in \mathcal{H}(n, k, \ell) \mid
|F \cap \{v_0, \dots, v_{\ell'-1}\}| \ge t\}$. -/
def sepFamZeroLeft {α : Type*} [Fintype α] [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (ℓ ℓ' t : ℕ) : Finset (Finset α) :=
  (separatedPowerset P ℓ).filter fun F ↦
    t ≤ #(F ∩ (finInitialSegment k ℓ').image (P.minElem hn))

/-- Definitional unfolding of `sepFamZeroLeft`. -/
lemma sepFamZeroLeft_def {α : Type*} [Fintype α] [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (ℓ ℓ' t : ℕ) :
    sepFamZeroLeft P hn ℓ ℓ' t = (separatedPowerset P ℓ).filter fun F ↦
      t ≤ #(F ∩ (finInitialSegment k ℓ').image (P.minElem hn)) := by rfl

/-- Membership characterization for `sepFamZeroLeft`. -/
@[simp, grind =] lemma mem_sepFamZeroLeft {α : Type*} [Fintype α] [LinearOrder α]
    {k n : ℕ} {P : BlockPartition α k n} {hn : 1 ≤ n} {ℓ ℓ' t : ℕ} {F : Finset α} :
    F ∈ sepFamZeroLeft P hn ℓ ℓ' t ↔
      F ∈ separatedPowerset P ℓ ∧ t ≤ #(F ∩ (finInitialSegment k ℓ').image (P.minElem hn)) :=
  mem_filter

/-- The right extremal singleton family $\mathcal{G}_0 = \{\{v_0, \dots, v_{\ell'-1}\}\}$. -/
def sepFamZeroRight {α : Type*} [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (ℓ' : ℕ) : Finset (Finset α) :=
  {(finInitialSegment k ℓ').image (P.minElem hn)}

/-- Definitional unfolding of `sepFamZeroRight`. -/
lemma sepFamZeroRight_def {α : Type*} [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (ℓ' : ℕ) :
    sepFamZeroRight P hn ℓ' = {(finInitialSegment k ℓ').image (P.minElem hn)} := by rfl

/-- Membership characterization for `sepFamZeroRight`. -/
@[simp, grind =] lemma mem_sepFamZeroRight {α : Type*} [LinearOrder α] {k n : ℕ}
    {P : BlockPartition α k n} {hn : 1 ≤ n} {ℓ' : ℕ} {G : Finset α} :
    G ∈ sepFamZeroRight P hn ℓ' ↔ G = (finInitialSegment k ℓ').image (P.minElem hn) :=
  mem_singleton

/-- The left extremal separated family $\mathcal{F}_a = \{F \in \mathcal{H}(n, k, \ell) \mid
\{v_0, \dots, v_{a-1}\} \subseteq F\}$. -/
def sepFamLeft {α : Type*} [Fintype α] [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (ℓ a : ℕ) : Finset (Finset α) :=
  (separatedPowerset P ℓ).filter fun F ↦ (finInitialSegment k a).image (P.minElem hn) ⊆ F

/-- Definitional unfolding of `sepFamLeft`. -/
lemma sepFamLeft_def {α : Type*} [Fintype α] [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (ℓ a : ℕ) :
    sepFamLeft P hn ℓ a =
      (separatedPowerset P ℓ).filter fun F ↦
        (finInitialSegment k a).image (P.minElem hn) ⊆ F := by rfl

/-- Membership characterization for `sepFamLeft`. -/
@[simp, grind =] lemma mem_sepFamLeft {α : Type*} [Fintype α] [LinearOrder α]
    {k n : ℕ} {P : BlockPartition α k n} {hn : 1 ≤ n} {ℓ a : ℕ} {F : Finset α} :
    F ∈ sepFamLeft P hn ℓ a ↔
      F ∈ separatedPowerset P ℓ ∧ (finInitialSegment k a).image (P.minElem hn) ⊆ F :=
  mem_filter

/-- The right extremal separated family $\mathcal{G}_a = \{G \in \mathcal{H}(n, k, \ell') \mid
|G \cap \{v_0, \dots, v_{a-1}\}| \ge t\}$. -/
def sepFamRight {α : Type*} [Fintype α] [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (ℓ' t a : ℕ) : Finset (Finset α) :=
  (separatedPowerset P ℓ').filter fun G ↦
    t ≤ #(G ∩ (finInitialSegment k a).image (P.minElem hn))

/-- Definitional unfolding of `sepFamRight`. -/
lemma sepFamRight_def {α : Type*} [Fintype α] [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (ℓ' t a : ℕ) :
    sepFamRight P hn ℓ' t a = (separatedPowerset P ℓ').filter fun G ↦
      t ≤ #(G ∩ (finInitialSegment k a).image (P.minElem hn)) := by rfl

/-- Membership characterization for `sepFamRight`. -/
@[simp, grind =] lemma mem_sepFamRight {α : Type*} [Fintype α] [LinearOrder α]
    {k n : ℕ} {P : BlockPartition α k n} {hn : 1 ≤ n} {ℓ' t a : ℕ} {G : Finset α} :
    G ∈ sepFamRight P hn ℓ' t a ↔
      G ∈ separatedPowerset P ℓ' ∧ t ≤ #(G ∩ (finInitialSegment k a).image (P.minElem hn)) :=
  mem_filter

/-- Separated fiber weight $\omega_{k, n, \ell}(j) = \binom{k - j}{\ell - j} (n - 1)^{\ell - j}$
as a natural number (evaluated on $0 \le j \le \ell \le k$, where $\ell - j$ is exact). -/
def sepWeightNat (k n ℓ j : ℕ) : ℕ :=
  Nat.choose (k - j) (ℓ - j) * (n - 1) ^ (ℓ - j)

/-- Definitional unfolding of `sepWeightNat`. -/
lemma sepWeightNat_def (k n ℓ j : ℕ) :
    sepWeightNat k n ℓ j = Nat.choose (k - j) (ℓ - j) * (n - 1) ^ (ℓ - j) := by rfl

/-- Real-valued separated fiber weight $\omega(j) = \binom{k - j}{\ell - j}
(n - 1)^{\ell - j}$. -/
def sepWeight (k n ℓ j : ℕ) : ℝ :=
  (sepWeightNat k n ℓ j : ℝ)

/-- Definitional unfolding of `sepWeight`. -/
lemma sepWeight_def (k n ℓ j : ℕ) :
    sepWeight k n ℓ j = (sepWeightNat k n ℓ j : ℝ) := by rfl

/-- Natural-number separated fiber weight $\omega_{k, n, \ell}(j)$ is nonincreasing in $j$ when
$n \ge 2$ and $\ell \le k$. -/
lemma sepWeightNat_succ_le (k n ℓ j : ℕ) (hn : 2 ≤ n) (hℓk : ℓ ≤ k) :
    sepWeightNat k n ℓ (j + 1) ≤ sepWeightNat k n ℓ j := by
  by_cases hj : j ≤ ℓ
  · by_cases hj_eq : j = ℓ
    · rw [hj_eq]
      have hsub : ℓ - (ℓ + 1) = 0 := by omega
      simp [sepWeightNat_def, hsub]
    · have hj_lt : j < ℓ := lt_of_le_of_ne hj hj_eq
      have h1 : k - j = (k - (j + 1)) + 1 := by omega
      have h2 : ℓ - j = (ℓ - (j + 1)) + 1 := by omega
      have hchoose : Nat.choose (k - (j + 1)) (ℓ - (j + 1)) ≤ Nat.choose (k - j) (ℓ - j) := by
        rw [h1, h2, Nat.choose_succ_succ]
        exact Nat.le_add_right _ _
      have hpow : (n - 1) ^ (ℓ - (j + 1)) ≤ (n - 1) ^ (ℓ - j) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.mul_le_mul hchoose hpow
  · have hsub1 : ℓ - (j + 1) = 0 := by omega
    have hsub2 : ℓ - j = 0 := by omega
    simp [sepWeightNat_def, hsub1, hsub2]

/-- Separated fiber weight `sepWeight k n ℓ` satisfies `IsNonincreasingWeight k` when $n \ge 2$
and $\ell \le k$. -/
lemma sepWeight_isNonincreasingWeight {k n ℓ : ℕ} (hn : 2 ≤ n) (hℓk : ℓ ≤ k) :
    IsNonincreasingWeight k (sepWeight k n ℓ) := by
  refine isNonincreasingWeight_iff.mpr ⟨fun i _ ↦ ?_, fun i j hij _ ↦ ?_⟩
  · rw [sepWeight_def]; exact Nat.cast_nonneg _
  · have hnat : ∀ d : ℕ, sepWeightNat k n ℓ (i + d) ≤ sepWeightNat k n ℓ i := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        exact (sepWeightNat_succ_le k n ℓ (i + d) hn hℓk).trans ih
    have hle := hnat (j - i)
    rw [Nat.add_sub_cancel' hij] at hle
    rw [sepWeight_def, sepWeight_def]
    exact Nat.cast_le.mpr hle

/-- Natural-number total weight of a `Finset (Finset (Fin k))`. -/
def familyWeightNat {k : ℕ} (ω : ℕ → ℕ) (𝒞 : Finset (Finset (Fin k))) : ℕ :=
  ∑ A ∈ 𝒞, ω #A

/-- Definitional unfolding of `familyWeightNat`. -/
lemma familyWeightNat_def {k : ℕ} (ω : ℕ → ℕ) (𝒞 : Finset (Finset (Fin k))) :
    familyWeightNat ω 𝒞 = ∑ A ∈ 𝒞, ω #A := by rfl

/-- Real-cast identity between `familyWeight` and `familyWeightNat`. -/
lemma familyWeight_natCast {k : ℕ} (ω : ℕ → ℕ) (𝒞 : Finset (Finset (Fin k))) :
    familyWeight (fun j ↦ (ω j : ℝ)) 𝒞 = (familyWeightNat ω 𝒞 : ℝ) := by
  rw [familyWeight_def, familyWeightNat_def]
  induction 𝒞 using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma card_separatedPowerset_fiber_aux {α : Type*} [Fintype α] [LinearOrder α]
    {k n ℓ : ℕ} (P : BlockPartition α k n) (hn : 1 ≤ n) (S : Finset (Fin k)) (hS : #S ≤ ℓ) :
    #((separatedPowerset P ℓ).filter fun H ↦ minBlockIndices P hn H = S) =
      sepWeightNat k n ℓ #S := by
  let rest := Finset.univ \ S
  let choices (T : Finset (Fin k)) :=
    (T.pi fun i ↦ (P.block i).erase (P.minElem hn i)).image fun f ↦
      S.image (P.minElem hn) ∪ T.attach.image fun x ↦ f x.1 x.2
  let fiberSet := (rest.powersetCard (ℓ - #S)).biUnion choices
  have hdisj_choices : ∀ T₁ ∈ rest.powersetCard (ℓ - #S),
      ∀ T₂ ∈ rest.powersetCard (ℓ - #S), T₁ ≠ T₂ → Disjoint (choices T₁) (choices T₂) := by
    intro T₁ hT₁ T₂ hT₂ hne
    rw [Finset.disjoint_left]
    intro H hH₁ hH₂
    rcases mem_image.mp hH₁ with ⟨f₁, hf₁, rfl⟩
    rcases mem_image.mp hH₂ with ⟨f₂, hf₂, hEq⟩
    have hT₁sub : T₁ ⊆ rest := (mem_powersetCard.mp hT₁).1
    have hT₂sub : T₂ ⊆ rest := (mem_powersetCard.mp hT₂).1
    have hT_eq : T₁ = T₂ := by
      ext i
      constructor
      · intro hi₁
        have hfx : f₁ i hi₁ ∈ (P.block i).erase (P.minElem hn i) :=
          (mem_pi.mp hf₁) i hi₁
        have hf_in_rhs : f₁ i hi₁ ∈ S.image (P.minElem hn) ∪
            T₂.attach.image fun x ↦ f₂ x.1 x.2 :=
          hEq ▸ mem_union_right _ (mem_image.mpr ⟨⟨i, hi₁⟩, mem_attach _ _, rfl⟩)
        rcases mem_union.mp hf_in_rhs with hS_mem | hT₂_mem
        · rcases mem_image.mp hS_mem with ⟨j, hjS, hmin_eq⟩
          have hmin_block : P.minElem hn j ∈ P.block i := hmin_eq ▸ mem_of_mem_erase hfx
          exact False.elim ((mem_sdiff.mp (hT₁sub hi₁)).2
            (((P.minElem_mem_block_iff hn).mp hmin_block) ▸ hjS))
        · rcases mem_image.mp hT₂_mem with ⟨⟨j, hj₂⟩, _, hfx_eq⟩
          have hfx_block : f₁ i hi₁ ∈ P.block i := mem_of_mem_erase hfx
          have hf₂_block : f₂ j hj₂ ∈ P.block j := mem_of_mem_erase ((mem_pi.mp hf₂) j hj₂)
          have hin_both : f₂ j hj₂ ∈ P.block i := hfx_eq ▸ hfx_block
          by_cases hij : i = j
          · exact hij ▸ hj₂
          · exact False.elim (Finset.disjoint_left.mp (P.pairwiseDisjoint hij) hin_both hf₂_block)
      · intro hi₂
        have hfx : f₂ i hi₂ ∈ (P.block i).erase (P.minElem hn i) :=
          (mem_pi.mp hf₂) i hi₂
        have hf_in_lhs : f₂ i hi₂ ∈ S.image (P.minElem hn) ∪
            T₁.attach.image fun x ↦ f₁ x.1 x.2 :=
          hEq.symm ▸ mem_union_right _ (mem_image.mpr ⟨⟨i, hi₂⟩, mem_attach _ _, rfl⟩)
        rcases mem_union.mp hf_in_lhs with hS_mem | hT₁_mem
        · rcases mem_image.mp hS_mem with ⟨j, hjS, hmin_eq⟩
          have hmin_block : P.minElem hn j ∈ P.block i := hmin_eq ▸ mem_of_mem_erase hfx
          exact False.elim ((mem_sdiff.mp (hT₂sub hi₂)).2
            (((P.minElem_mem_block_iff hn).mp hmin_block) ▸ hjS))
        · rcases mem_image.mp hT₁_mem with ⟨⟨j, hj₁⟩, _, hfx_eq⟩
          have hfx_block : f₂ i hi₂ ∈ P.block i := mem_of_mem_erase hfx
          have hf₁_block : f₁ j hj₁ ∈ P.block j := mem_of_mem_erase ((mem_pi.mp hf₁) j hj₁)
          have hin_both : f₁ j hj₁ ∈ P.block i := hfx_eq ▸ hfx_block
          by_cases hij : i = j
          · exact hij ▸ hj₁
          · exact False.elim (Finset.disjoint_left.mp (P.pairwiseDisjoint hij) hin_both hf₁_block)
    exact hne hT_eq
  have hcard_choices : ∀ T ∈ rest.powersetCard (ℓ - #S),
      #(choices T) = (n - 1) ^ (ℓ - #S) := by
    intro T hT
    have hTsub : T ⊆ rest := (mem_powersetCard.mp hT).1
    have hTcard : #T = ℓ - #S := (mem_powersetCard.mp hT).2
    have hinj : Set.InjOn
        (fun f ↦ S.image (P.minElem hn) ∪ T.attach.image fun x ↦ f x.1 x.2)
        (T.pi fun i ↦ (P.block i).erase (P.minElem hn i) : Set (∀ i ∈ T, α)) := by
      intro f₁ hf₁ f₂ hf₂ hEq
      ext i hi
      have h1 : f₁ i hi ∈ (P.block i).erase (P.minElem hn i) :=
        (mem_pi.mp (mem_coe.mp hf₁)) i hi
      have h1_mem : f₁ i hi ∈ S.image (P.minElem hn) ∪
          T.attach.image fun x ↦ f₂ x.1 x.2 := by
        have h1_lhs : f₁ i hi ∈
            (fun f ↦ S.image (P.minElem hn) ∪ T.attach.image fun x ↦ f x.1 x.2) f₁ :=
          mem_union_right _ (mem_image.mpr ⟨⟨i, hi⟩, mem_attach _ _, rfl⟩)
        rw [hEq] at h1_lhs
        exact h1_lhs
      rcases mem_union.mp h1_mem with hS_mem | hT_mem
      · rcases mem_image.mp hS_mem with ⟨j, hjS, hmin_eq⟩
        have hmin_block : P.minElem hn j ∈ P.block i := hmin_eq ▸ mem_of_mem_erase h1
        exact False.elim ((mem_sdiff.mp (hTsub hi)).2
          (((P.minElem_mem_block_iff hn).mp hmin_block) ▸ hjS))
      · rcases mem_image.mp hT_mem with ⟨⟨j, hj⟩, _, hfx_eq⟩
        have h2 : f₂ j hj ∈ (P.block j).erase (P.minElem hn j) :=
          (mem_pi.mp (mem_coe.mp hf₂)) j hj
        have h2_block : f₂ j hj ∈ P.block i := hfx_eq ▸ mem_of_mem_erase h1
        have hij : i = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (P.pairwiseDisjoint hne) h2_block (mem_of_mem_erase h2)
        subst hij
        exact hfx_eq.symm
    have hcard_pi_T : #(T.pi fun i ↦ (P.block i).erase (P.minElem hn i)) =
        ∏ i ∈ T, #((P.block i).erase (P.minElem hn i)) := by
      let S (i : Fin k) := (P.block i).erase (P.minElem hn i)
      let e : {f : ∀ i ∈ T, α // f ∈ T.pi S} ≃ ∀ i : T, {x : α // x ∈ S i.1} :=
        { toFun := fun f i ↦ ⟨f.1 i.1 i.2, (mem_pi.mp f.2) i.1 i.2⟩
          invFun := fun g ↦ ⟨fun i hi ↦ (g ⟨i, hi⟩).1, mem_pi.mpr fun i hi ↦ (g ⟨i, hi⟩).2⟩
          left_inv := fun ⟨f, hf⟩ ↦ rfl
          right_inv := fun g ↦ rfl }
      rw [← Fintype.card_coe (T.pi S), Fintype.card_congr e, Fintype.card_pi]
      simp_rw [Fintype.card_coe]
      exact Finset.prod_coe_sort T fun i ↦ #(S i)
    rw [card_image_of_injOn hinj, hcard_pi_T]
    have hprod : ∏ i ∈ T, #((P.block i).erase (P.minElem hn i)) = ∏ _i ∈ T, (n - 1) := by
      refine prod_congr rfl fun i _ ↦ ?_
      rw [card_erase_of_mem (P.minElem_mem hn i), P.card_block i]
    rw [hprod, prod_const, hTcard]
  have hset_eq : ((separatedPowerset P ℓ).filter fun H ↦ minBlockIndices P hn H = S) =
      fiberSet := by
    ext H
    rw [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hHsep, rfl⟩
      rcases mem_separatedPowerset.mp hHsep with ⟨hHcard, hHblock⟩
      let T : Finset (Fin k) :=
        Finset.univ.filter fun i ↦ (H ∩ P.block i).Nonempty ∧ i ∉ minBlockIndices P hn H
      have hTsub : T ⊆ rest := fun i hi ↦ mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hi).2.2⟩
      have hdisj_ST : Disjoint (minBlockIndices P hn H) T := Finset.disjoint_left.mpr
        fun i hiS hiT ↦ (mem_filter.mp hiT).2.2 hiS
      have hblock_card_min : ∀ i ∈ minBlockIndices P hn H, #(H ∩ P.block i) = 1 := fun i hi ↦ by
        rw [mem_minBlockIndices.mp hi, card_singleton]
      have hblock_card_T : ∀ i ∈ T, #(H ∩ P.block i) = 1 := fun i hi ↦ by
        rcases (mem_filter.mp hi).2 with ⟨hne, _⟩
        exact le_antisymm (hHblock i) (card_pos.mpr hne)
      have hH_split : H =
          (minBlockIndices P hn H).biUnion (fun i ↦ H ∩ P.block i) ∪
            T.biUnion (fun i ↦ H ∩ P.block i) := by
        ext x
        rw [mem_union, mem_biUnion, mem_biUnion]
        constructor
        · intro hx
          obtain ⟨i, hi_block, _⟩ := P.exists_unique_block_of_mem x
          by_cases hiS : i ∈ minBlockIndices P hn H
          · exact Or.inl ⟨i, hiS, mem_inter.mpr ⟨hx, hi_block⟩⟩
          · exact Or.inr ⟨i, mem_filter.mpr ⟨mem_univ _, ⟨x, mem_inter.mpr ⟨hx, hi_block⟩⟩, hiS⟩,
              mem_inter.mpr ⟨hx, hi_block⟩⟩
        · rintro (⟨i, _, hxi⟩ | ⟨i, _, hxi⟩) <;> exact (mem_inter.mp hxi).1
      have hH_card_sum : #H = #(minBlockIndices P hn H) + #T := by
        have hdisj_un : Disjoint ((minBlockIndices P hn H).biUnion fun i ↦ H ∩ P.block i)
            (T.biUnion fun i ↦ H ∩ P.block i) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases mem_biUnion.mp hx1 with ⟨i, hi1, hxi1⟩
          rcases mem_biUnion.mp hx2 with ⟨j, hi2, hxi2⟩
          have hij : i ≠ j := fun hEq ↦ Finset.disjoint_left.mp hdisj_ST hi1 (hEq ▸ hi2)
          exact Finset.disjoint_left.mp (P.pairwiseDisjoint hij)
            (mem_inter.mp hxi1).2 (mem_inter.mp hxi2).2
        have hdisj_pair : ∀ (U : Finset (Fin k)),
            Set.PairwiseDisjoint (U : Set (Fin k)) fun i ↦ H ∩ P.block i := fun U i _ j _ hij ↦
          (P.pairwiseDisjoint hij).mono inter_subset_right inter_subset_right
        conv_lhs => rw [hH_split]
        rw [card_union_of_disjoint hdisj_un, card_biUnion (hdisj_pair _),
          card_biUnion (hdisj_pair _)]
        rw [sum_congr rfl fun i hi ↦ hblock_card_min i hi,
          sum_congr rfl fun i hi ↦ hblock_card_T i hi]
        simp
      have hTcard : #T = ℓ - #(minBlockIndices P hn H) := by omega
      have hchoice_exists : ∀ i ∈ T, ∃ y ∈ (P.block i).erase (P.minElem hn i),
          H ∩ P.block i = {y} := fun i hi ↦ by
        obtain ⟨y, hy⟩ := (mem_filter.mp hi).2.1
        have hEq : H ∩ P.block i = {y} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr hy) (by simpa using hHblock i)).symm
        have hy_ne : y ≠ P.minElem hn i := fun hEq' ↦
          (mem_filter.mp hi).2.2 (mem_minBlockIndices.mpr (by rw [hEq, hEq']))
        exact ⟨y, mem_erase.mpr ⟨hy_ne, (mem_inter.mp hy).2⟩, hEq⟩
      choose f hf_mem hf_eq using hchoice_exists
      refine ⟨T, mem_powersetCard.mpr ⟨hTsub, hTcard⟩, mem_image.mpr ⟨f, mem_pi.mpr hf_mem, ?_⟩⟩
      ext x
      rw [mem_union, mem_image, mem_image]
      constructor
      · rintro (⟨i, hiS, rfl⟩ | ⟨⟨i, hiT⟩, _, rfl⟩)
        · have hm : P.minElem hn i ∈ H ∩ P.block i :=
            (mem_minBlockIndices.mp hiS) ▸ mem_singleton_self _
          exact (mem_inter.mp hm).1
        · have hm : f i hiT ∈ H ∩ P.block i := (hf_eq i hiT) ▸ mem_singleton_self _
          exact (mem_inter.mp hm).1
      · intro hx
        obtain ⟨i, hi_block, _⟩ := P.exists_unique_block_of_mem x
        by_cases hiS : i ∈ minBlockIndices P hn H
        · have hmem_int : x ∈ H ∩ P.block i := mem_inter.mpr ⟨hx, hi_block⟩
          rw [mem_minBlockIndices.mp hiS, mem_singleton] at hmem_int
          exact Or.inl ⟨i, hiS, hmem_int.symm⟩
        · have hiT : i ∈ T := mem_filter.mpr ⟨mem_univ _, ⟨x, mem_inter.mpr ⟨hx, hi_block⟩⟩, hiS⟩
          have hmem_int : x ∈ H ∩ P.block i := mem_inter.mpr ⟨hx, hi_block⟩
          rw [hf_eq i hiT, mem_singleton] at hmem_int
          exact Or.inr ⟨⟨i, hiT⟩, mem_attach _ _, hmem_int.symm⟩
    · rintro ⟨T, hT, hHchoice⟩
      have hTsub : T ⊆ rest := (mem_powersetCard.mp hT).1
      have hTcard : #T = ℓ - #S := (mem_powersetCard.mp hT).2
      rcases mem_image.mp hHchoice with ⟨f, hf, rfl⟩
      have hS_inj : Set.InjOn (P.minElem hn) (S : Set (Fin k)) := (P.minElem_injective hn).injOn
      have hT_inj : Set.InjOn (fun x : {i // i ∈ T} ↦ f x.1 x.2)
          (T.attach : Set {i // i ∈ T}) := by
        rintro ⟨i, hi⟩ _ ⟨j, hj⟩ _ hEq
        dsimp only at hEq
        have h1 : f i hi ∈ P.block i := mem_of_mem_erase ((mem_pi.mp hf) i hi)
        have h2 : f j hj ∈ P.block j := mem_of_mem_erase ((mem_pi.mp hf) j hj)
        by_cases hij : i = j
        · subst hij; rfl
        · rw [← hEq] at h2
          exact False.elim (Finset.disjoint_left.mp (P.pairwiseDisjoint hij) h1 h2)
      have hdisj_parts : Disjoint (S.image (P.minElem hn))
          (T.attach.image fun x ↦ f x.1 x.2) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases mem_image.mp hx1 with ⟨i, hiS, rfl⟩
        rcases mem_image.mp hx2 with ⟨⟨j, hjT⟩, _, hEq⟩
        have h1 : f j hjT ∈ P.block j := mem_of_mem_erase ((mem_pi.mp hf) j hjT)
        have hij : i = j := (P.minElem_mem_block_iff hn).mp (hEq ▸ h1)
        exact (mem_sdiff.mp (hTsub hjT)).2 (hij ▸ hiS)
      have hcard_H : #(S.image (P.minElem hn) ∪ T.attach.image fun x ↦ f x.1 x.2) = ℓ := by
        rw [card_union_of_disjoint hdisj_parts, card_image_of_injOn hS_inj,
          card_image_of_injOn hT_inj, card_attach, hTcard]
        omega
      have hblock_H : ∀ i : Fin k,
          #((S.image (P.minElem hn) ∪ T.attach.image fun x ↦ f x.1 x.2) ∩ P.block i) ≤ 1 := by
        intro i
        rw [union_inter_distrib_right]
        by_cases hiS : i ∈ S
        · have hleft : S.image (P.minElem hn) ∩ P.block i = {P.minElem hn i} := by
            ext x
            simp only [mem_inter, mem_image, mem_singleton]
            constructor
            · rintro ⟨⟨j, _, rfl⟩, hx_block⟩
              rw [(P.minElem_mem_block_iff hn).mp hx_block]
            · rintro rfl
              exact ⟨⟨i, hiS, rfl⟩, P.minElem_mem hn i⟩
          have hright : (T.attach.image fun x ↦ f x.1 x.2) ∩ P.block i = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            intro x hx
            rcases mem_inter.mp hx with ⟨hximg, hxblock⟩
            rcases mem_image.mp hximg with ⟨⟨j, hjT⟩, _, rfl⟩
            have hf_block : f j hjT ∈ P.block j := mem_of_mem_erase ((mem_pi.mp hf) j hjT)
            have hij : j ≠ i := fun hEq ↦ (mem_sdiff.mp (hTsub hjT)).2 (hEq ▸ hiS)
            exact Finset.disjoint_left.mp (P.pairwiseDisjoint hij) hf_block hxblock
          rw [hleft, hright, union_empty, card_singleton]
        · have hleft : S.image (P.minElem hn) ∩ P.block i = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            intro x hx
            rcases mem_inter.mp hx with ⟨hximg, hxblock⟩
            rcases mem_image.mp hximg with ⟨j, hjS, rfl⟩
            exact hiS ((P.minElem_mem_block_iff hn).mp hxblock ▸ hjS)
          rw [hleft, empty_union]
          by_cases hiT : i ∈ T
          · have hright : (T.attach.image fun x ↦ f x.1 x.2) ∩ P.block i = {f i hiT} := by
              ext x
              simp only [mem_inter, mem_image, mem_attach, true_and, mem_singleton]
              constructor
              · rintro ⟨⟨⟨j, hjT⟩, rfl⟩, hxblock⟩
                have hf_block : f j hjT ∈ P.block j := mem_of_mem_erase ((mem_pi.mp hf) j hjT)
                have hij : j = i := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (P.pairwiseDisjoint hne) hf_block hxblock
                subst hij; rfl
              · rintro rfl
                exact ⟨⟨⟨i, hiT⟩, rfl⟩, mem_of_mem_erase ((mem_pi.mp hf) i hiT)⟩
            rw [hright, card_singleton]
          · have hright : (T.attach.image fun x ↦ f x.1 x.2) ∩ P.block i = ∅ := by
              rw [eq_empty_iff_forall_notMem]
              intro x hx
              rcases mem_inter.mp hx with ⟨hximg, hxblock⟩
              rcases mem_image.mp hximg with ⟨⟨j, hjT⟩, _, rfl⟩
              have hf_block : f j hjT ∈ P.block j := mem_of_mem_erase ((mem_pi.mp hf) j hjT)
              have hij : j ≠ i := fun hEq ↦ hiT (hEq ▸ hjT)
              exact Finset.disjoint_left.mp (P.pairwiseDisjoint hij) hf_block hxblock
            rw [hright, card_empty]
            exact Nat.zero_le _
      have hHsep : (S.image (P.minElem hn) ∪ T.attach.image fun x ↦ f x.1 x.2) ∈
          separatedPowerset P ℓ := mem_separatedPowerset.mpr ⟨hcard_H, hblock_H⟩
      refine ⟨hHsep, ?_⟩
      ext i
      rw [mem_minBlockIndices_iff_minElem_mem hHsep, mem_union]
      constructor
      · rintro (hS_mem | hT_mem)
        · rcases mem_image.mp hS_mem with ⟨j, hjS, hEq⟩
          exact (P.minElem_injective hn hEq) ▸ hjS
        · rcases mem_image.mp hT_mem with ⟨⟨j, hjT⟩, _, hEq⟩
          dsimp only at hEq
          have hf_mem_er := (mem_pi.mp hf) j hjT
          have hf_block : f j hjT ∈ P.block j := mem_of_mem_erase hf_mem_er
          have hij : i = j := (P.minElem_mem_block_iff hn).mp (hEq ▸ hf_block)
          subst hij
          exact False.elim ((mem_erase.mp hf_mem_er).1 hEq)
      · intro hiS
        exact Or.inl (mem_image.mpr ⟨i, hiS, rfl⟩)
  rw [hset_eq]
  change #((rest.powersetCard (ℓ - #S)).biUnion choices) = _
  rw [card_biUnion (fun T₁ hT₁ T₂ hT₂ hne ↦ hdisj_choices T₁ hT₁ T₂ hT₂ hne)]
  rw [sum_congr rfl hcard_choices, sum_const, card_powersetCard]
  have hrest_card : #rest = k - #S := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
  rw [hrest_card, smul_eq_mul, sepWeightNat_def]

/-- Exact fiber count for `minBlockIndices`: for every $S \subseteq \mathrm{Fin}\,k$ with
$|S| \le \ell$, the number of sets $H \in \mathcal{H}(n, k, \ell)$ with $A(H) = S$ equals
$\binom{k - |S|}{\ell - |S|}(n - 1)^{\ell - |S|}$. -/
theorem card_separatedPowerset_filter_minBlockIndices_eq {α : Type*} [Fintype α] [LinearOrder α]
    {k n ℓ : ℕ} (P : BlockPartition α k n) (hn : 1 ≤ n) {S : Finset (Fin k)} (hS : #S ≤ ℓ) :
    #((separatedPowerset P ℓ).filter fun H ↦ minBlockIndices P hn H = S) =
      sepWeightNat k n ℓ #S :=
  card_separatedPowerset_fiber_aux P hn S hS

/-- General fiber upper bound: for any separated family $\mathcal{F} \subseteq
\mathcal{H}(n, k, \ell)$,
$$
|\mathcal{F}| \le \sum_{A \in \mathcal{A}(\mathcal{F})} \binom{k - |A|}{\ell - |A|}
(n - 1)^{\ell - |A|}.
$$ -/
theorem card_separated_le_familyWeight {α : Type*} [Fintype α] [LinearOrder α]
    {k n ℓ : ℕ} (P : BlockPartition α k n) (hn : 1 ≤ n) {ℱ : Finset (Finset α)}
    (hℱ : ℱ ⊆ separatedPowerset P ℓ) :
    #ℱ ≤ familyWeightNat (sepWeightNat k n ℓ) (minBlockIndicesFamily P hn ℱ) := by
  have hfib : ℱ.card = ∑ S ∈ minBlockIndicesFamily P hn ℱ,
      #(ℱ.filter fun H ↦ minBlockIndices P hn H = S) := by
    rw [← card_biUnion]
    · congr 1
      ext H
      simp only [mem_biUnion, mem_minBlockIndicesFamily, mem_filter]
      exact ⟨fun hH ↦ ⟨minBlockIndices P hn H, ⟨H, hH, rfl⟩, hH, rfl⟩,
        fun ⟨_, _, hH, _⟩ ↦ hH⟩
    · intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro H h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hfib, familyWeightNat_def]
  refine Finset.sum_le_sum fun S hS ↦ ?_
  rcases mem_minBlockIndicesFamily.mp hS with ⟨H, hH, rfl⟩
  have hsub : (ℱ.filter fun F ↦ minBlockIndices P hn F = minBlockIndices P hn H) ⊆
      ((separatedPowerset P ℓ).filter fun F ↦
        minBlockIndices P hn F = minBlockIndices P hn H) :=
    filter_subset_filter _ hℱ
  exact (card_le_card hsub).trans_eq (card_separatedPowerset_filter_minBlockIndices_eq P hn
    ((card_minBlockIndices_le P hn H).trans (mem_separatedPowerset.mp (hℱ hH)).1.le))

private lemma card_separated_filter_minBlockIndices_pred {α : Type*} [Fintype α] [LinearOrder α]
    {k n ℓ : ℕ} (P : BlockPartition α k n) (hn : 1 ≤ n)
    (Q : Finset (Fin k) → Prop) [DecidablePred Q] :
    #((separatedPowerset P ℓ).filter fun F ↦ Q (minBlockIndices P hn F)) =
      familyWeightNat (sepWeightNat k n ℓ) ((powersetCardLe ℓ Finset.univ).filter Q) := by
  let 𝒞 := (powersetCardLe ℓ Finset.univ).filter Q
  have hpart : ((separatedPowerset P ℓ).filter fun F ↦ Q (minBlockIndices P hn F)) =
      𝒞.biUnion fun S ↦ (separatedPowerset P ℓ).filter fun F ↦ minBlockIndices P hn F = S := by
    ext F
    rw [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hFsep, hQF⟩
      refine ⟨minBlockIndices P hn F, mem_filter.mpr ⟨mem_powersetCardLe.mpr ⟨subset_univ _,
        (card_minBlockIndices_le P hn F).trans (mem_separatedPowerset.mp hFsep).1.le⟩, hQF⟩,
        mem_filter.mpr ⟨hFsep, rfl⟩⟩
    · rintro ⟨S, hS, hF⟩
      rcases mem_filter.mp hF with ⟨hFsep, rfl⟩
      exact ⟨hFsep, (mem_filter.mp hS).2⟩
  have hdisj : Set.PairwiseDisjoint (𝒞 : Set (Finset (Fin k)))
      fun S ↦ (separatedPowerset P ℓ).filter fun F ↦ minBlockIndices P hn F = S := by
    intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro F hF₁ hF₂
    exact hne ((mem_filter.mp hF₁).2.symm.trans (mem_filter.mp hF₂).2)
  rw [hpart, card_biUnion hdisj, familyWeightNat_def]
  refine sum_congr rfl fun S hS ↦ ?_
  exact card_separatedPowerset_filter_minBlockIndices_eq P hn
    (mem_powersetCardLe.mp (mem_filter.mp hS).1).2

/-- Exact cardinality of `sepFamZeroLeft`: $|\mathcal{F}_0| = \omega_1(\mathcal{K}_k(\ell', \ell,
t))$. -/
theorem card_sepFamZeroLeft {α : Type*} [Fintype α] [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (ℓ ℓ' t : ℕ) :
    #(sepFamZeroLeft P hn ℓ ℓ' t) =
      familyWeightNat (sepWeightNat k n ℓ) (intersectPrefix k ℓ' ℓ t) := by
  have hrew : sepFamZeroLeft P hn ℓ ℓ' t =
      (separatedPowerset P ℓ).filter fun F ↦
        t ≤ #(minBlockIndices P hn F ∩ finInitialSegment k ℓ') := by
    ext F
    rw [mem_sepFamZeroLeft, mem_filter]
    refine and_congr_right fun hFsep ↦ ?_
    have hEq : #(F ∩ (finInitialSegment k ℓ').image (P.minElem hn)) =
        #(minBlockIndices P hn F ∩ finInitialSegment k ℓ') := by
      have hset : F ∩ (finInitialSegment k ℓ').image (P.minElem hn) =
          (minBlockIndices P hn F ∩ finInitialSegment k ℓ').image (P.minElem hn) := by
        ext x
        simp only [mem_inter, mem_image, mem_minBlockIndices_iff_minElem_mem hFsep]
        exact ⟨fun ⟨hxF, i, hi, hEq⟩ ↦ ⟨i, ⟨hEq ▸ hxF, hi⟩, hEq⟩,
          fun ⟨i, ⟨hiF, hi⟩, hEq⟩ ↦ ⟨hEq ▸ hiF, i, hi, hEq⟩⟩
      rw [hset, card_image_of_injective _ (P.minElem_injective hn)]
    rw [hEq]
  rw [hrew, intersectPrefix_def]
  exact card_separated_filter_minBlockIndices_pred P hn fun S ↦ t ≤ #(S ∩ finInitialSegment k ℓ')

/-- Exact cardinality of `sepFamZeroRight` when $\ell' \le k$: $|\mathcal{G}_0| = 1 =
\omega_2(\mathcal{S}_k(\ell', \ell'))$. -/
theorem card_sepFamZeroRight {α : Type*} [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) {ℓ' : ℕ} (hℓ'k : ℓ' ≤ k) :
    #(sepFamZeroRight P hn ℓ') = 1 ∧
      familyWeightNat (sepWeightNat k n ℓ') (containPrefix k ℓ' ℓ') = 1 := by
  refine ⟨card_singleton _, ?_⟩
  have hS_eq : containPrefix k ℓ' ℓ' = {finInitialSegment k ℓ'} := by
    ext S
    rw [mem_containPrefix, mem_singleton]
    constructor
    · rintro ⟨hcard, hsub⟩
      have hseg : #(finInitialSegment k ℓ') = ℓ' := card_finInitialSegment_of_le hℓ'k
      exact (eq_of_subset_of_card_le hsub (by omega)).symm
    · rintro rfl
      exact ⟨(card_finInitialSegment_of_le hℓ'k).le, Subset.rfl⟩
  rw [hS_eq, familyWeightNat_def, sum_singleton, card_finInitialSegment_of_le hℓ'k,
    sepWeightNat_def, Nat.sub_self, Nat.choose_zero_right, pow_zero, mul_one]

/-- Exact cardinality of `sepFamLeft`: $|\mathcal{F}_a| = \omega_1(\mathcal{S}_k(a, \ell))$. -/
theorem card_sepFamLeft {α : Type*} [Fintype α] [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (ℓ a : ℕ) :
    #(sepFamLeft P hn ℓ a) =
      familyWeightNat (sepWeightNat k n ℓ) (containPrefix k a ℓ) := by
  have hrew : sepFamLeft P hn ℓ a =
      (separatedPowerset P ℓ).filter fun F ↦ finInitialSegment k a ⊆ minBlockIndices P hn F := by
    ext F
    rw [mem_sepFamLeft, mem_filter]
    refine and_congr_right fun hFsep ↦ ?_
    constructor
    · intro hsub i hi
      exact (mem_minBlockIndices_iff_minElem_mem hFsep).mpr
        (hsub (mem_image.mpr ⟨i, hi, rfl⟩))
    · intro hsub x hx
      rcases mem_image.mp hx with ⟨i, hi, rfl⟩
      exact (mem_minBlockIndices_iff_minElem_mem hFsep).mp (hsub hi)
  rw [hrew, containPrefix_def]
  exact card_separated_filter_minBlockIndices_pred P hn fun S ↦ finInitialSegment k a ⊆ S

/-- Exact cardinality of `sepFamRight`: $|\mathcal{G}_a| = \omega_2(\mathcal{K}_k(a, \ell',
t))$. -/
theorem card_sepFamRight {α : Type*} [Fintype α] [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (ℓ' t a : ℕ) :
    #(sepFamRight P hn ℓ' t a) =
      familyWeightNat (sepWeightNat k n ℓ') (intersectPrefix k a ℓ' t) := by
  have hrew : sepFamRight P hn ℓ' t a =
      (separatedPowerset P ℓ').filter fun G ↦
        t ≤ #(minBlockIndices P hn G ∩ finInitialSegment k a) := by
    ext G
    rw [mem_sepFamRight, mem_filter]
    refine and_congr_right fun hGsep ↦ ?_
    have hEq : #(G ∩ (finInitialSegment k a).image (P.minElem hn)) =
        #(minBlockIndices P hn G ∩ finInitialSegment k a) := by
      have hset : G ∩ (finInitialSegment k a).image (P.minElem hn) =
          (minBlockIndices P hn G ∩ finInitialSegment k a).image (P.minElem hn) := by
        ext x
        simp only [mem_inter, mem_image, mem_minBlockIndices_iff_minElem_mem hGsep]
        exact ⟨fun ⟨hxG, i, hi, hEq⟩ ↦ ⟨i, ⟨hEq ▸ hxG, hi⟩, hEq⟩,
          fun ⟨i, ⟨hiG, hi⟩, hEq⟩ ↦ ⟨hEq ▸ hiG, i, hi, hEq⟩⟩
      rw [hset, card_image_of_injective _ (P.minElem_injective hn)]
    rw [hEq]
  rw [hrew, intersectPrefix_def]
  exact card_separated_filter_minBlockIndices_pred P hn fun S ↦ t ≤ #(S ∩ finInitialSegment k a)

end FiberCounting

end Papers.arxiv_2508_19723
