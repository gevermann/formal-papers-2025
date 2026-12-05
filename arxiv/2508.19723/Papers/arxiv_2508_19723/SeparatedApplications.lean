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

public import Papers.arxiv_2508_19723.SeparatedFamilies

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Separated Families: Theorem `\label{F23}`, Example `\label{ex1}`, and Counterexamples

Formalization of the remaining Section 1.2 results and Section 3.3 proof-step counterexamples from
Yongjiang Wu, Zhiyi Liu, Lihua Feng, and Yongtao Li, *Two results on set families: Sturdiness and
intersection* (`arXiv:2508.19723`, `Frankl_sProblem.tex`).

## Main declarations

- **Section 3.3 proof-step counterexamples (`README.md#formalization-notes`)**:
  `sepWeight_not_le_at_3_2_3_2`, `fPrefixWeight_gt_succ_at_3_2_3_2_1`,
  `fPrefixWeight_lt_gPrefixWeight_at_3_2_3_2_1`.
- **Theorem `\label{F23}` (Frankl–Liu–Wang–Yang, $n > 3\ell$)**:
  `sepFamZeroLeftPrime`, `sepFamZeroLeft_one_eq_prime`,
  `card_sepFamZeroLeft_add_sepFamZeroRight_one`, `card_add_le_separated_of_gt_three_mul`.
- **Example `\label{ex1}` and negative answer to Problem `\label{p1}`**:
  `example_ex1_two_three_three_two`, `example_ex1_two_four_four_two`,
  `not_problem_p1_universal`.

## Source correspondence

- `Frankl_sProblem.tex` Section 3.3 (`lines 672–679`): intermediate proof-step counterexamples at
  $(n, k, \ell, \ell', t) = (2, 3, 3, 2, 1)$.
- `Frankl_sProblem.tex` Section 1.2 (`lines 192–208`): Theorem `\label{F23}` (binomial sum
  identity and $n > 3\ell$ bound) and negative resolution of Problem `\label{p1}`.
- `Frankl_sProblem.tex` Section 1.2 (`lines 231–251`): Example `\label{ex1}`.

## Formalization Notes

- In `Frankl_sProblem.tex` Section 3.3 (`lines 672–679`), the proof of Theorem `\label{t3}` claims
  $\omega_1(j + t) \ge \omega_2(j + t)$, monotonicity $f(a + 1) \ge f(a)$ on $[t, \ell' - 1]$, and
  $f(a) \ge g(a)$ on $[t, \ell']$, all of which fail at $(n, k, \ell, \ell', t) = (2, 3, 3, 2, 1)$.
  `Papers.arxiv_2508_19723.SeparatedFamilies` proves the sharp Theorem `\label{t3}` via a
  discrete-convexity repair.
-/

public section

namespace Papers.arxiv_2508_19723

open Finset

/-! ### 1. Closed-form counting helpers and Section 3.3 intermediate proof-step counterexamples -/

section CountingHelpers

private lemma card_filter_inter_initSeg_nonempty {k a : ℕ} (hak : a ≤ k) (j : ℕ) :
    #((Finset.univ.powersetCard j).filter fun S : Finset (Fin k) ↦
      (S ∩ finInitialSegment k a).Nonempty) =
      k.choose j - (k - a).choose j := by
  let A : Finset (Finset (Fin k)) := Finset.univ.powersetCard j
  let Pset := A.filter fun S : Finset (Fin k) ↦ (S ∩ finInitialSegment k a).Nonempty
  let Qset := A.filter fun S : Finset (Fin k) ↦ ¬ (S ∩ finInitialSegment k a).Nonempty
  have hpart : Pset.card + Qset.card = A.card :=
    Finset.card_filter_add_card_filter_not
      (fun S : Finset (Fin k) ↦ (S ∩ finInitialSegment k a).Nonempty)
  have hQ_eq : Qset = (Finset.univ \ finInitialSegment k a).powersetCard j := by
    ext S
    simp only [Qset, A, mem_filter, mem_powersetCard, subset_univ, true_and,
      not_nonempty_iff_eq_empty]
    constructor
    · rintro ⟨hScard, hdisj⟩
      refine ⟨fun x hx ↦ mem_sdiff.mpr ⟨mem_univ _, fun hx_seg ↦ ?_⟩, hScard⟩
      have hx_in : x ∈ S ∩ finInitialSegment k a := mem_inter.mpr ⟨hx, hx_seg⟩
      rw [hdisj] at hx_in
      exact notMem_empty x hx_in
    · rintro ⟨hSsub, hScard⟩
      refine ⟨hScard, eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
      rcases mem_inter.mp hx with ⟨hxS, hx_seg⟩
      exact (mem_sdiff.mp (hSsub hxS)).2 hx_seg
  have hQcard : Qset.card = (k - a).choose j := by
    rw [hQ_eq, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, card_finInitialSegment_of_le hak]
  have hAcard : A.card = k.choose j := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  change Pset.card = k.choose j - (k - a).choose j
  omega

private lemma familyWeightNat_intersectPrefix_one {k n ℓ ℓ' : ℕ} (hℓ'k : ℓ' ≤ k) :
    familyWeightNat (sepWeightNat k n ℓ) (intersectPrefix k ℓ' ℓ 1) =
      ∑ j ∈ Icc 1 ℓ, (k.choose j - (k - ℓ').choose j) * sepWeightNat k n ℓ j := by
  let D := intersectPrefix k ℓ' ℓ 1
  have hdisj : Set.PairwiseDisjoint (Icc 1 ℓ : Set ℕ) fun j ↦
      D.filter fun S : Finset (Fin k) ↦ #S = j := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hD_eq : intersectPrefix k ℓ' ℓ 1 =
      (Icc 1 ℓ).biUnion fun j ↦ D.filter fun S : Finset (Fin k) ↦ #S = j := by
    ext S
    simp only [D, mem_biUnion, mem_Icc, mem_filter]
    constructor
    · intro hS
      rcases mem_intersectPrefix.mp hS with ⟨hScard, hSinter⟩
      have hpos : 1 ≤ #S := hSinter.trans (card_le_card inter_subset_left)
      exact ⟨#S, ⟨hpos, hScard⟩, hS, rfl⟩
    · rintro ⟨_, _, hS, _⟩
      exact hS
  rw [familyWeightNat_def]
  conv_lhs => rw [hD_eq, sum_biUnion hdisj]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjℓ : j ≤ ℓ := (mem_Icc.mp hj).2
  have hconst : ∀ S ∈ D.filter (fun S : Finset (Fin k) ↦ #S = j),
      sepWeightNat k n ℓ #S = sepWeightNat k n ℓ j := fun S hS ↦ by rw [(mem_filter.mp hS).2]
  rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
  have hfilt_eq : D.filter (fun S : Finset (Fin k) ↦ #S = j) =
      (Finset.univ.powersetCard j).filter fun S : Finset (Fin k) ↦
        (S ∩ finInitialSegment k ℓ').Nonempty := by
    ext S
    simp only [D, mem_filter, mem_intersectPrefix, mem_powersetCard, subset_univ, true_and,
      Finset.one_le_card]
    constructor
    · rintro ⟨⟨_, hne⟩, rfl⟩; exact ⟨rfl, hne⟩
    · rintro ⟨rfl, hne⟩; exact ⟨⟨hjℓ, hne⟩, rfl⟩
  rw [hfilt_eq, card_filter_inter_initSeg_nonempty hℓ'k j]

private lemma card_containPrefix_eq_choose {k a ℓ : ℕ} (ha : a ≤ ℓ) (hℓk : ℓ ≤ k) :
    ∀ j ∈ Iic (ℓ - a),
      #((containPrefix k a ℓ).filter fun S : Finset (Fin k) ↦ #S = j + a) =
        (k - a).choose j := by
  intro j hj
  have hj_le : j ≤ ℓ - a := mem_Iic.mp hj
  let rest := Finset.univ \ finInitialSegment k a
  have himg : ((containPrefix k a ℓ).filter fun S : Finset (Fin k) ↦ #S = j + a) =
      (rest.powersetCard j).image (fun T ↦ finInitialSegment k a ∪ T) := by
    ext S
    rw [mem_filter, mem_containPrefix, mem_image]
    constructor
    · rintro ⟨⟨_, hinit⟩, hScard⟩
      let T := S \ finInitialSegment k a
      have hS_eq : S = finInitialSegment k a ∪ T := (union_sdiff_of_subset hinit).symm
      have hTcard : #T = j := by
        have hdisj : Disjoint (finInitialSegment k a) T := disjoint_sdiff_self_right
        have h1 := congrArg Finset.card hS_eq
        rw [card_union_of_disjoint hdisj, card_finInitialSegment_of_le (ha.trans hℓk)] at h1
        omega
      refine ⟨T, mem_powersetCard.mpr ⟨fun x hx ↦ mem_sdiff.mpr ⟨mem_univ _,
        (mem_sdiff.mp hx).2⟩, hTcard⟩, hS_eq.symm⟩
    · rintro ⟨T, hT, rfl⟩
      rcases mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have hdisj : Disjoint (finInitialSegment k a) T := Finset.disjoint_left.mpr fun x hx hxT ↦
        (mem_sdiff.mp (hTsub hxT)).2 hx
      have hcard : #(finInitialSegment k a ∪ T) = j + a := by
        rw [card_union_of_disjoint hdisj, card_finInitialSegment_of_le (ha.trans hℓk),
          hTcard, add_comm]
      exact ⟨⟨by omega, subset_union_left⟩, hcard⟩
  have hinj : Set.InjOn (fun T ↦ finInitialSegment k a ∪ T)
      (rest.powersetCard j : Set (Finset (Fin k))) := by
    intro T₁ hT₁ T₂ hT₂ hEq
    have hT₁sub : T₁ ⊆ rest := (mem_powersetCard.mp (mem_coe.mp hT₁)).1
    have hT₂sub : T₂ ⊆ rest := (mem_powersetCard.mp (mem_coe.mp hT₂)).1
    have h1 := congrArg (· \ finInitialSegment k a) hEq
    dsimp only at h1
    have hs1 : (finInitialSegment k a ∪ T₁) \ finInitialSegment k a = T₁ := by
      ext x
      simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨hx, hn⟩ ↦ hx.elim (fun h ↦ (hn h).elim) id,
        fun hx ↦ ⟨Or.inr hx, (mem_sdiff.mp (hT₁sub hx)).2⟩⟩
    have hs2 : (finInitialSegment k a ∪ T₂) \ finInitialSegment k a = T₂ := by
      ext x
      simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨hx, hn⟩ ↦ hx.elim (fun h ↦ (hn h).elim) id,
        fun hx ↦ ⟨Or.inr hx, (mem_sdiff.mp (hT₂sub hx)).2⟩⟩
    rwa [hs1, hs2] at h1
  rw [himg, card_image_of_injOn hinj, card_powersetCard,
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_finInitialSegment_of_le (ha.trans hℓk)]

private lemma familyWeightNat_containPrefix_eq_sum {k n a ℓ : ℕ} (ha : a ≤ ℓ) (hℓk : ℓ ≤ k) :
    familyWeightNat (sepWeightNat k n ℓ) (containPrefix k a ℓ) =
      ∑ j ∈ Iic (ℓ - a), (k - a).choose j * sepWeightNat k n ℓ (j + a) := by
  let D := containPrefix k a ℓ
  have hD_eq : containPrefix k a ℓ =
      (Iic (ℓ - a)).biUnion fun j ↦ D.filter fun S : Finset (Fin k) ↦ #S = j + a := by
    ext S
    simp only [D, mem_biUnion, mem_Iic, mem_filter]
    constructor
    · intro hS
      rcases mem_containPrefix.mp hS with ⟨hScard, hSinit⟩
      have hge : a ≤ #S := (card_finInitialSegment_of_le (ha.trans hℓk)).symm ▸ card_le_card hSinit
      exact ⟨#S - a, by omega, hS, (Nat.sub_add_cancel hge).symm⟩
    · rintro ⟨_, _, hS, _⟩
      exact hS
  have hdisj : Set.PairwiseDisjoint (Iic (ℓ - a) : Set ℕ) fun j ↦
      D.filter fun S : Finset (Fin k) ↦ #S = j + a := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h1 h2
    have hm1 := (mem_filter.mp h1).2
    have hm2 := (mem_filter.mp h2).2
    omega
  rw [familyWeightNat_def]
  conv_lhs => rw [hD_eq, sum_biUnion hdisj]
  refine sum_congr rfl fun j hj ↦ ?_
  have hconst : ∀ S ∈ D.filter (fun S : Finset (Fin k) ↦ #S = j + a),
      sepWeightNat k n ℓ #S = sepWeightNat k n ℓ (j + a) := fun S hS ↦ by
    rw [(mem_filter.mp hS).2]
  rw [sum_congr rfl hconst, sum_const, card_containPrefix_eq_choose ha hℓk j hj, smul_eq_mul]

private lemma choose_mul_choose_eq_choose_mul_choose {k a ℓ j : ℕ} (hj : j ≤ ℓ - a) :
    (k - a).choose j * (k - (j + a)).choose (ℓ - (j + a)) =
      (k - a).choose (ℓ - a) * (ℓ - a).choose j := by
  have h1 := Nat.choose_mul (n := k - a) (k := ℓ - a) (s := j) (by omega)
  have hsub1 : k - a - j = k - (j + a) := by omega
  have hsub2 : ℓ - a - j = ℓ - (j + a) := by omega
  rw [hsub1, hsub2] at h1
  exact h1.symm

private lemma sum_choose_mul_pow_eq_add_pow (m x : ℕ) :
    ∑ j ∈ Iic m, m.choose j * x ^ (m - j) = (x + 1) ^ m := by
  have h1 : (1 + x) ^ m = ∑ j ∈ range (m + 1), 1 ^ j * x ^ (m - j) * m.choose j :=
    add_pow 1 x m
  rw [add_comm 1 x, Nat.range_succ_eq_Iic] at h1
  rw [h1]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, one_mul, mul_comm]

private lemma familyWeightNat_containPrefix_closed {k n a ℓ : ℕ} (hn : 1 ≤ n) (ha : a ≤ ℓ)
    (hℓk : ℓ ≤ k) :
    familyWeightNat (sepWeightNat k n ℓ) (containPrefix k a ℓ) =
      (k - a).choose (ℓ - a) * n ^ (ℓ - a) := by
  rw [familyWeightNat_containPrefix_eq_sum ha hℓk]
  have hterm : ∀ j ∈ Iic (ℓ - a),
      (k - a).choose j * sepWeightNat k n ℓ (j + a) =
        (k - a).choose (ℓ - a) * ((ℓ - a).choose j * (n - 1) ^ (ℓ - a - j)) := by
    intro j hj
    have hj_le : j ≤ ℓ - a := mem_Iic.mp hj
    rw [sepWeightNat_def, ← mul_assoc, choose_mul_choose_eq_choose_mul_choose hj_le]
    have hsub : ℓ - (j + a) = ℓ - a - j := by omega
    rw [hsub, mul_assoc]
  rw [sum_congr rfl hterm, ← mul_sum, sum_choose_mul_pow_eq_add_pow, Nat.sub_add_cancel hn]

end CountingHelpers

section ErrataCounterexamples

/-- Counterexample showing that $\omega_1(1) < \omega_2(1)$ is possible under $n \ge 2$ and
$k \ge \ell \ge \ell' \ge t \ge 1$: at $(n, k, \ell, \ell', t) = (2, 3, 3, 2, 1)$,
$\omega_1(1) = 1 < 2 = \omega_2(1)$. -/
theorem sepWeight_not_le_at_3_2_3_2 :
    sepWeightNat 3 2 3 1 < sepWeightNat 3 2 2 1 ∧
      sepWeight 3 2 3 1 < sepWeight 3 2 2 1 := by
  constructor
  · rw [sepWeightNat_def, sepWeightNat_def]; decide
  · norm_num [sepWeight_def, sepWeightNat_def]

/-- Counterexample showing that $f(a + 1) < f(a)$ is possible for $a \in [t, \ell' - 1]$: at
$(n, k, \ell, \ell', t) = (2, 3, 3, 2, 1)$ and $a = 1$, $f(2) = 7 < 8 = f(1)$. -/
theorem fPrefixWeight_gt_succ_at_3_2_3_2_1 :
    fPrefixWeight 3 2 3 2 1 2 < fPrefixWeight 3 2 3 2 1 1 ∧
      fPrefixWeight 3 2 3 2 1 2 = 7 ∧ fPrefixWeight 3 2 3 2 1 1 = 8 := by
  have hf2 : fPrefixWeight 3 2 3 2 1 2 = 7 := by
    rw [fPrefixWeight_def, familyWeightNat_intersectPrefix_one (by omega),
      familyWeightNat_containPrefix_closed (by omega) (by omega) (by omega)]
    simp only [sepWeightNat_def]
    decide
  have hf1 : fPrefixWeight 3 2 3 2 1 1 = 8 := by
    rw [fPrefixWeight_def, familyWeightNat_intersectPrefix_one (by omega),
      familyWeightNat_containPrefix_closed (by omega) (by omega) (by omega)]
    simp only [sepWeightNat_def]
    decide
  exact ⟨by omega, hf2, hf1⟩

/-- Counterexample showing that $f(a) < g(a)$ is possible for $a \in [t, \ell']$: at
$(n, k, \ell, \ell', t) = (2, 3, 3, 2, 1)$ and $a = 2$, $f(2) = 7 < 9 = g(2)$. -/
theorem fPrefixWeight_lt_gPrefixWeight_at_3_2_3_2_1 :
    fPrefixWeight 3 2 3 2 1 2 < gPrefixWeight 3 2 3 2 1 2 ∧
      fPrefixWeight 3 2 3 2 1 2 = 7 ∧ gPrefixWeight 3 2 3 2 1 2 = 9 := by
  have hf2 : fPrefixWeight 3 2 3 2 1 2 = 7 := fPrefixWeight_gt_succ_at_3_2_3_2_1.2.1
  have hg2 : gPrefixWeight 3 2 3 2 1 2 = 9 := by
    rw [gPrefixWeight_def,
      familyWeightNat_containPrefix_closed (by omega) (by omega) (by omega),
      familyWeightNat_intersectPrefix_one (by omega)]
    simp only [sepWeightNat_def]
    decide
  exact ⟨by omega, hf2, hg2⟩

end ErrataCounterexamples

/-! ### 2. Closed-form size formula and large-block bound ($n > 3\ell$) -/

section TheoremF23

/-- Left extremal family $\mathcal{F}_0' = \{F \in \mathcal{H}(n, k, \ell) \mid
F \cap \{v_0, \dots, v_{\ell'-1}\} \neq \emptyset\}$ for cross-intersecting separated
families. -/
def sepFamZeroLeftPrime {α : Type*} [Fintype α] [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (ℓ ℓ' : ℕ) : Finset (Finset α) :=
  (separatedPowerset P ℓ).filter fun F ↦
    (F ∩ (finInitialSegment k ℓ').image (P.minElem hn)).Nonempty

/-- Definitional unfolding of `sepFamZeroLeftPrime`. -/
lemma sepFamZeroLeftPrime_def {α : Type*} [Fintype α] [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (ℓ ℓ' : ℕ) :
    sepFamZeroLeftPrime P hn ℓ ℓ' = (separatedPowerset P ℓ).filter fun F ↦
      (F ∩ (finInitialSegment k ℓ').image (P.minElem hn)).Nonempty := by rfl

/-- Membership characterization for `sepFamZeroLeftPrime`. -/
@[simp, grind =] lemma mem_sepFamZeroLeftPrime {α : Type*} [Fintype α] [LinearOrder α]
    {k n : ℕ} {P : BlockPartition α k n} {hn : 1 ≤ n} {ℓ ℓ' : ℕ} {F : Finset α} :
    F ∈ sepFamZeroLeftPrime P hn ℓ ℓ' ↔
      F ∈ separatedPowerset P ℓ ∧ (F ∩ (finInitialSegment k ℓ').image (P.minElem hn)).Nonempty :=
  mem_filter

/-- When $t = 1$, $\mathcal{F}_0$ coincides with $\mathcal{F}_0'$. -/
lemma sepFamZeroLeft_one_eq_prime {α : Type*} [Fintype α] [LinearOrder α]
    {k n : ℕ} (P : BlockPartition α k n) (hn : 1 ≤ n) (ℓ ℓ' : ℕ) :
    sepFamZeroLeft P hn ℓ ℓ' 1 = sepFamZeroLeftPrime P hn ℓ ℓ' := by
  ext F
  simp only [mem_sepFamZeroLeft, mem_sepFamZeroLeftPrime, Finset.one_le_card]

/-- Closed-form binomial sum formula for $|\mathcal{F}_0'| + |\mathcal{G}_0'|$ when $n \ge 1$
and $\ell' \le k$. -/
theorem card_sepFamZeroLeft_add_sepFamZeroRight_one {α : Type*} [Fintype α] [LinearOrder α]
    {k n : ℕ} (P : BlockPartition α k n) (hn : 1 ≤ n) {ℓ ℓ' : ℕ} (hℓ'k : ℓ' ≤ k) :
    #(sepFamZeroLeftPrime P hn ℓ ℓ') + #(sepFamZeroRight P hn ℓ') =
      (∑ j ∈ Icc 1 ℓ, (k.choose j - (k - ℓ').choose j) *
        (k - j).choose (ℓ - j) * (n - 1) ^ (ℓ - j)) + 1 := by
  rw [← sepFamZeroLeft_one_eq_prime, card_sepFamZeroLeft, (card_sepFamZeroRight P hn hℓ'k).1,
    familyWeightNat_intersectPrefix_one hℓ'k]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sepWeightNat_def, mul_assoc]

private lemma bernoulli_nat_pow_bound (n r : ℕ) (hr : r ≤ n) :
    (n - r) * n ^ r ≤ n * (n - 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ihr =>
    have hr' : r ≤ n := by omega
    have hih := ihr hr'
    have hmul : (n - (r + 1)) * n ≤ (n - r) * (n - 1) := by
      have h1 : (n - r) * (n - 1) + (n - r) = (n - r) * n := by
        cases n with
        | zero => simp at hr
        | succ n' => simp [Nat.mul_succ]
      have h2 : (n - (r + 1)) * n + n = (n - r) * n := by
        have hnr : n - r = (n - (r + 1)) + 1 := by omega
        rw [hnr, add_mul, one_mul]
      omega
    calc (n - (r + 1)) * n ^ (r + 1)
        = (n - (r + 1)) * (n * n ^ r) := by rw [pow_succ']
      _ = ((n - (r + 1)) * n) * n ^ r := by ring
      _ ≤ ((n - r) * (n - 1)) * n ^ r := Nat.mul_le_mul_right _ hmul
      _ = ((n - r) * n ^ r) * (n - 1) := by ring
      _ ≤ (n * (n - 1) ^ r) * (n - 1) := Nat.mul_le_mul_right _ hih
      _ = n * (n - 1) ^ (r + 1) := by rw [pow_succ']; ring

private lemma two_mul_pow_le_three_mul_pow_sub_one {m n : ℕ} (h : 3 * m ≤ n - 1) :
    2 * n ^ m ≤ 3 * (n - 1) ^ m := by
  by_cases hn0 : n = 0
  · subst hn0
    have hm0 : m = 0 := by omega
    subst hm0
    simp
  · have hm : m ≤ n := by omega
    have hbern := bernoulli_nat_pow_bound n m hm
    have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hnm : 2 * n ≤ 3 * (n - m) := by omega
    have h1 : 2 * n * n ^ m ≤ 3 * ((n - m) * n ^ m) := by
      calc 2 * n * n ^ m ≤ (3 * (n - m)) * n ^ m := Nat.mul_le_mul_right _ hnm
        _ = 3 * ((n - m) * n ^ m) := by ring
    have h2 : 3 * ((n - m) * n ^ m) ≤ 3 * (n * (n - 1) ^ m) := Nat.mul_le_mul_left 3 hbern
    have h3 : 2 * n ^ m * n ≤ 3 * (n - 1) ^ m * n := by
      calc 2 * n ^ m * n = 2 * n * n ^ m := by ring
        _ ≤ 3 * (n * (n - 1) ^ m) := h1.trans h2
        _ = 3 * (n - 1) ^ m * n := by ring
    exact Nat.le_of_mul_le_mul_right h3 hn_pos

private lemma choose_add_le_choose_add {s r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    (r₁ + s).choose r₁ ≤ (r₂ + s).choose r₂ := by
  have hrec : ∀ d : ℕ, (r₁ + s).choose r₁ ≤ ((r₁ + d) + s).choose (r₁ + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      refine ih.trans ?_
      have heq1 : r₁ + (d + 1) + s = (r₁ + d + s) + 1 := by omega
      have heq2 : r₁ + (d + 1) = (r₁ + d) + 1 := by omega
      rw [heq1, heq2, Nat.choose_succ_succ]
      exact Nat.le_add_right _ _
  have hfin := hrec (r₂ - r₁)
  rwa [Nat.add_sub_cancel' h] at hfin

private lemma familyWeightNat_intersectPrefix_le_mul {k n a ℓ' : ℕ} (hn : 1 ≤ n)
    (hℓ'2 : 1 ≤ ℓ') (hak : a ≤ k) (hℓ'k : ℓ' ≤ k) :
    familyWeightNat (sepWeightNat k n ℓ') (intersectPrefix k a ℓ' 1) ≤
      a * (k - 1).choose (ℓ' - 1) * n ^ (ℓ' - 1) := by
  have hsum_split : familyWeightNat (sepWeightNat k n ℓ') (intersectPrefix k a ℓ' 1) =
      ∑ j ∈ Icc 1 ℓ', (k.choose j - (k - a).choose j) * sepWeightNat k n ℓ' j :=
    familyWeightNat_intersectPrefix_one hak
  have hsub_choose : ∀ j ∈ Icc 1 ℓ',
      k.choose j - (k - a).choose j ≤
        ∑ i ∈ range a, (k - i - 1).choose (j - 1) := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hstep : ∀ m : ℕ, m ≤ k →
        k.choose j - (k - m).choose j ≤ ∑ i ∈ range m, (k - i - 1).choose (j - 1) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have hm' := ihm (by omega)
        rw [Finset.sum_range_succ]
        have hk_id : (k - m).choose j =
            (k - m - 1).choose j + (k - m - 1).choose (j - 1) := by
          have hk1 : k - m = (k - m - 1) + 1 := by omega
          have hj_id : j = (j - 1) + 1 := (Nat.sub_add_cancel hj1).symm
          have hch := Nat.choose_succ_succ' (k - m - 1) (j - 1)
          rw [← hk1, ← hj_id] at hch
          omega
        have hch_le : (k - (m + 1)).choose j = (k - m - 1).choose j := by congr 1
        omega
    exact hstep a hak
  have hterm_le : ∀ j ∈ Icc 1 ℓ',
      (k.choose j - (k - a).choose j) * sepWeightNat k n ℓ' j ≤
        a * ((k - 1).choose (j - 1) * sepWeightNat k n ℓ' j) := by
    intro j hj
    have h1 := hsub_choose j hj
    have h2 : ∑ i ∈ range a, (k - i - 1).choose (j - 1) ≤ a * (k - 1).choose (j - 1) := by
      calc ∑ i ∈ range a, (k - i - 1).choose (j - 1)
          ≤ ∑ _i ∈ range a, (k - 1).choose (j - 1) := by
            refine sum_le_sum fun i _ ↦ Nat.choose_le_choose _ (by omega)
        _ = a * (k - 1).choose (j - 1) := by rw [sum_const, card_range, smul_eq_mul]
    calc (k.choose j - (k - a).choose j) * sepWeightNat k n ℓ' j
        ≤ (a * (k - 1).choose (j - 1)) * sepWeightNat k n ℓ' j :=
          Nat.mul_le_mul_right _ (h1.trans h2)
      _ = a * ((k - 1).choose (j - 1) * sepWeightNat k n ℓ' j) := by ring
  have hreidx : ∑ j ∈ Icc 1 ℓ', (k - 1).choose (j - 1) * sepWeightNat k n ℓ' j =
      ∑ r ∈ Iic (ℓ' - 1), (k - 1).choose r * sepWeightNat k n ℓ' (r + 1) := by
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      exact mem_Iic.mpr (by have := mem_Icc.mp hj; omega)
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1 := (mem_Icc.mp hj₁).1
      have h2 := (mem_Icc.mp hj₂).1
      omega
    · intro r hr
      exact ⟨r + 1, mem_Icc.mpr ⟨by omega, by have := mem_Iic.mp hr; omega⟩, Nat.add_sub_cancel r 1⟩
    · intro j hj
      rw [Nat.sub_add_cancel (mem_Icc.mp hj).1]
  have hchoose_prod : ∀ r ∈ Iic (ℓ' - 1),
      (k - 1).choose r * sepWeightNat k n ℓ' (r + 1) =
        (k - 1).choose (ℓ' - 1) * ((ℓ' - 1).choose r * (n - 1) ^ (ℓ' - 1 - r)) := by
    intro r hr
    have hr_le : r ≤ ℓ' - 1 := mem_Iic.mp hr
    rw [sepWeightNat_def, ← mul_assoc]
    have hmul := Nat.choose_mul (n := k - 1) (k := ℓ' - 1) (s := r) (by omega)
    have h1 : k - 1 - r = k - (r + 1) := by omega
    have h2 : ℓ' - 1 - r = ℓ' - (r + 1) := by omega
    rw [h1, h2] at hmul
    rw [← hmul, h2, mul_assoc]
  have hbinom : ∑ r ∈ Iic (ℓ' - 1), (ℓ' - 1).choose r * (n - 1) ^ (ℓ' - 1 - r) = n ^ (ℓ' - 1) := by
    rw [sum_choose_mul_pow_eq_add_pow, Nat.sub_add_cancel hn]
  calc familyWeightNat (sepWeightNat k n ℓ') (intersectPrefix k a ℓ' 1)
      = ∑ j ∈ Icc 1 ℓ', (k.choose j - (k - a).choose j) * sepWeightNat k n ℓ' j := hsum_split
    _ ≤ ∑ j ∈ Icc 1 ℓ', a * ((k - 1).choose (j - 1) * sepWeightNat k n ℓ' j) :=
        sum_le_sum hterm_le
    _ = a * ∑ j ∈ Icc 1 ℓ', (k - 1).choose (j - 1) * sepWeightNat k n ℓ' j := by rw [← mul_sum]
    _ = a * ∑ r ∈ Iic (ℓ' - 1), (k - 1).choose r * sepWeightNat k n ℓ' (r + 1) := by rw [hreidx]
    _ = a * ∑ r ∈ Iic (ℓ' - 1),
          (k - 1).choose (ℓ' - 1) * ((ℓ' - 1).choose r * (n - 1) ^ (ℓ' - 1 - r)) := by
        rw [sum_congr rfl hchoose_prod]
    _ = a * ((k - 1).choose (ℓ' - 1) * n ^ (ℓ' - 1)) := by rw [← mul_sum, hbinom]
    _ = a * (k - 1).choose (ℓ' - 1) * n ^ (ℓ' - 1) := by ring

private lemma three_mul_choose_le_mul_pow {ℓ ℓ' : ℕ} (hℓ'2 : 2 ≤ ℓ') (hℓ'ℓ : ℓ' + 1 ≤ ℓ) :
    3 * ℓ * (ℓ - 1).choose (ℓ' - 1) ≤ ℓ' * (3 * ℓ) ^ (ℓ - ℓ') := by
  suffices h : ∀ d : ℕ, ∀ m : ℕ, 1 ≤ d → 2 ≤ m → m + d = ℓ →
      3 * ℓ * (ℓ - 1).choose (m - 1) ≤ m * (3 * ℓ) ^ d by
    exact h (ℓ - ℓ') ℓ' (by omega) hℓ'2 (by omega)
  intro d
  induction d with
  | zero => intro _ h1; omega
  | succ d ih =>
    intro m _ hm2 hsum
    cases d with
    | zero =>
      have hm1 : m = ℓ - 1 := by omega
      have hℓ3 : 3 ≤ ℓ := by omega
      have hch : (ℓ - 1).choose (ℓ - 2) = ℓ - 1 := by
        have h1 : ℓ - 1 = (ℓ - 2) + 1 := by omega
        rw [h1, Nat.choose_succ_self_right]
      rw [hm1, Nat.zero_add, pow_one]
      have heq : (ℓ - 1 - 1) = ℓ - 2 := by omega
      rw [heq, hch]
      ring_nf; rfl
    | succ d' =>
      have ih' := ih (m + 1) (by omega) (by omega) (by omega)
      have hch_id : (ℓ - (m + 1) + 1) * (ℓ - 1).choose (m - 1) =
          m * (ℓ - 1).choose m := by
        have h1 := Nat.choose_succ_right_eq (ℓ - 1) (m - 1)
        have h2 : m - 1 + 1 = m := by omega
        have h3 : ℓ - 1 - (m - 1) = ℓ - m := by omega
        have h4 : ℓ - (m + 1) + 1 = ℓ - m := by omega
        rw [h2, h3] at h1
        rw [h4]
        calc (ℓ - m) * (ℓ - 1).choose (m - 1)
            = (ℓ - 1).choose (m - 1) * (ℓ - m) := mul_comm _ _
          _ = (ℓ - 1).choose m * m := h1.symm
          _ = m * (ℓ - 1).choose m := mul_comm _ _
      have hdiff_ge : 1 ≤ ℓ - (m + 1) + 1 := by omega
      have hmul_le : 3 * ℓ * (ℓ - 1).choose (m - 1) ≤
          (ℓ - (m + 1) + 1) * (3 * ℓ * (ℓ - 1).choose (m - 1)) :=
        Nat.le_mul_of_pos_left _ hdiff_ge
      have h3m : m + 1 ≤ 3 * ℓ := by omega
      have hsub_m : m + 1 - 1 = m := by omega
      rw [hsub_m] at ih'
      calc 3 * ℓ * (ℓ - 1).choose (m - 1)
          ≤ (ℓ - (m + 1) + 1) * (3 * ℓ * (ℓ - 1).choose (m - 1)) := hmul_le
        _ = m * (3 * ℓ * (ℓ - 1).choose m) := by
          calc (ℓ - (m + 1) + 1) * (3 * ℓ * (ℓ - 1).choose (m - 1))
              = 3 * ℓ * ((ℓ - (m + 1) + 1) * (ℓ - 1).choose (m - 1)) := by ring
            _ = 3 * ℓ * (m * (ℓ - 1).choose m) := by rw [hch_id]
            _ = m * (3 * ℓ * (ℓ - 1).choose m) := by ring
        _ ≤ m * ((m + 1) * (3 * ℓ) ^ (d' + 1)) := Nat.mul_le_mul_left m ih'
        _ ≤ m * ((3 * ℓ) * (3 * ℓ) ^ (d' + 1)) :=
          Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ h3m)
        _ = m * (3 * ℓ) ^ (d' + 1 + 1) := by rw [pow_succ']; ring

private lemma gPrefixWeight_le_sepFamZero_of_gt_three_mul {k n ℓ ℓ' a : ℕ}
    (h3 : 3 * ℓ < n) (hk : ℓ ≤ k) (hℓ'2 : 2 ≤ ℓ') (ha1 : ℓ' + 1 ≤ a) (haℓ : a ≤ ℓ) :
    gPrefixWeight k n ℓ ℓ' 1 a ≤
      familyWeightNat (sepWeightNat k n ℓ) (intersectPrefix k ℓ' ℓ 1) := by
  have hn1 : 1 ≤ n := by omega
  have hℓ'k : ℓ' ≤ k := by omega
  have hg_cont : familyWeightNat (sepWeightNat k n ℓ) (containPrefix k a ℓ) =
      (k - a).choose (ℓ - a) * n ^ (ℓ - a) :=
    familyWeightNat_containPrefix_closed hn1 haℓ hk
  have hg_int : familyWeightNat (sepWeightNat k n ℓ') (intersectPrefix k a ℓ' 1) ≤
      a * (k - 1).choose (ℓ' - 1) * n ^ (ℓ' - 1) :=
    familyWeightNat_intersectPrefix_le_mul hn1 (by omega) (haℓ.trans hk) hℓ'k
  have hj1_term : ℓ' * (k - 1).choose (ℓ - 1) * (n - 1) ^ (ℓ - 1) ≤
      familyWeightNat (sepWeightNat k n ℓ) (intersectPrefix k ℓ' ℓ 1) := by
    rw [familyWeightNat_intersectPrefix_one hℓ'k]
    have h1_mem : 1 ∈ Icc 1 ℓ := mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle := Finset.single_le_sum (f := fun j ↦
        (k.choose j - (k - ℓ').choose j) * sepWeightNat k n ℓ j)
      (fun _ _ ↦ Nat.zero_le _) h1_mem
    refine le_trans ?_ hle
    rw [Nat.choose_one_right, Nat.choose_one_right, sepWeightNat_def]
    have hsub : k - (k - ℓ') = ℓ' := by omega
    rw [hsub, mul_assoc]
  have hchoose_c : (k - a).choose (ℓ - a) ≤ (k - 1).choose (ℓ - 1) := by
    have h1 : k - a = (ℓ - a) + (k - ℓ) := by omega
    have h2 : k - 1 = (ℓ - 1) + (k - ℓ) := by omega
    rw [h1, h2]
    exact choose_add_le_choose_add (by omega)
  have hpow_c : 2 * n ^ (ℓ - a) ≤ (n - 1) ^ (ℓ - 1) := by
    have hbern := two_mul_pow_le_three_mul_pow_sub_one (m := ℓ - a) (n := n) (by omega)
    have h3_le : 3 ≤ (n - 1) ^ 2 := by
      have hn10 : 10 ≤ n := by omega
      calc 3 ≤ 9 * 9 := by omega
        _ ≤ (n - 1) * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (n - 1) ^ 2 := by ring
    have hpow_le : (n - 1) ^ (ℓ - a) * 3 ≤ (n - 1) ^ (ℓ - 1) := by
      have hℓ_sub : ℓ - 1 = (ℓ - a) + (a - 1) := by omega
      have ha_sub : 2 ≤ a - 1 := by omega
      rw [hℓ_sub, pow_add]
      refine Nat.mul_le_mul_left _ (h3_le.trans (Nat.pow_le_pow_right (by omega) ha_sub))
    calc 2 * n ^ (ℓ - a) ≤ 3 * (n - 1) ^ (ℓ - a) := hbern
      _ = (n - 1) ^ (ℓ - a) * 3 := by ring
      _ ≤ (n - 1) ^ (ℓ - 1) := hpow_le
  have hpart1 : 2 * ((k - a).choose (ℓ - a) * n ^ (ℓ - a)) ≤
      ℓ' * (k - 1).choose (ℓ - 1) * (n - 1) ^ (ℓ - 1) := by
    calc 2 * ((k - a).choose (ℓ - a) * n ^ (ℓ - a))
        = (k - a).choose (ℓ - a) * (2 * n ^ (ℓ - a)) := by ring
      _ ≤ (k - 1).choose (ℓ - 1) * (n - 1) ^ (ℓ - 1) := Nat.mul_le_mul hchoose_c hpow_c
      _ ≤ ℓ' * ((k - 1).choose (ℓ - 1) * (n - 1) ^ (ℓ - 1)) := Nat.le_mul_of_pos_left _ (by omega)
      _ = ℓ' * (k - 1).choose (ℓ - 1) * (n - 1) ^ (ℓ - 1) := by ring
  have hchoose_mul : (k - 1).choose (ℓ' - 1) * (k - ℓ').choose (ℓ - ℓ') =
      (k - 1).choose (ℓ - 1) * (ℓ - 1).choose (ℓ' - 1) := by
    have h := Nat.choose_mul (n := k - 1) (k := ℓ - 1) (s := ℓ' - 1) (by omega)
    have h1 : k - 1 - (ℓ' - 1) = k - ℓ' := by omega
    have h2 : ℓ - 1 - (ℓ' - 1) = ℓ - ℓ' := by omega
    rw [h1, h2] at h
    exact h.symm
  have hpos_tail : 1 ≤ (k - ℓ').choose (ℓ - ℓ') :=
    Nat.choose_pos (by omega)
  have hchoose_i : (k - 1).choose (ℓ' - 1) ≤
      (k - 1).choose (ℓ - 1) * (ℓ - 1).choose (ℓ' - 1) := by
    calc (k - 1).choose (ℓ' - 1)
        = (k - 1).choose (ℓ' - 1) * 1 := (mul_one _).symm
      _ ≤ (k - 1).choose (ℓ' - 1) * (k - ℓ').choose (ℓ - ℓ') :=
          Nat.mul_le_mul_left _ hpos_tail
      _ = (k - 1).choose (ℓ - 1) * (ℓ - 1).choose (ℓ' - 1) := hchoose_mul
  have hbern_i : 2 * n ^ (ℓ' - 1) ≤ 3 * (n - 1) ^ (ℓ' - 1) :=
    two_mul_pow_le_three_mul_pow_sub_one (m := ℓ' - 1) (n := n) (by omega)
  have hpow_diff : (3 * ℓ) ^ (ℓ - ℓ') ≤ (n - 1) ^ (ℓ - ℓ') :=
    Nat.pow_le_pow_left (by omega) _
  have hthree_ch := three_mul_choose_le_mul_pow hℓ'2 (by omega : ℓ' + 1 ≤ ℓ)
  have hpart2 : 2 * (a * (k - 1).choose (ℓ' - 1) * n ^ (ℓ' - 1)) ≤
      ℓ' * (k - 1).choose (ℓ - 1) * (n - 1) ^ (ℓ - 1) := by
    have hℓ_sub : ℓ - 1 = (ℓ - ℓ') + (ℓ' - 1) := by omega
    calc 2 * (a * (k - 1).choose (ℓ' - 1) * n ^ (ℓ' - 1))
        ≤ 2 * (ℓ * ((k - 1).choose (ℓ - 1) * (ℓ - 1).choose (ℓ' - 1)) * n ^ (ℓ' - 1)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul haℓ hchoose_i))
      _ = (k - 1).choose (ℓ - 1) * (ℓ * (ℓ - 1).choose (ℓ' - 1) * (2 * n ^ (ℓ' - 1))) := by ring
      _ ≤ (k - 1).choose (ℓ - 1) * (ℓ * (ℓ - 1).choose (ℓ' - 1) * (3 * (n - 1) ^ (ℓ' - 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbern_i)
      _ = (k - 1).choose (ℓ - 1) * ((3 * ℓ * (ℓ - 1).choose (ℓ' - 1)) * (n - 1) ^ (ℓ' - 1)) := by
          ring
      _ ≤ (k - 1).choose (ℓ - 1) * ((ℓ' * (3 * ℓ) ^ (ℓ - ℓ')) * (n - 1) ^ (ℓ' - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hthree_ch)
      _ ≤ (k - 1).choose (ℓ - 1) * ((ℓ' * (n - 1) ^ (ℓ - ℓ')) * (n - 1) ^ (ℓ' - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_diff))
      _ = ℓ' * (k - 1).choose (ℓ - 1) * ((n - 1) ^ (ℓ - ℓ') * (n - 1) ^ (ℓ' - 1)) := by ring
      _ = ℓ' * (k - 1).choose (ℓ - 1) * (n - 1) ^ (ℓ - 1) := by rw [← pow_add, ← hℓ_sub]
  rw [gPrefixWeight_def]
  rw [hg_cont]
  omega

/-- Upper bound for cross-intersecting separated families when $n > 3\ell$: for
$k \ge \ell \ge \ell' \ge 2$ and any nonempty cross-intersecting ($t = 1$) separated families
$\mathcal{F} \subseteq \mathcal{H}(n, k, \ell)$ and
$\mathcal{G} \subseteq \mathcal{H}(n, k, \ell')$,
$|\mathcal{F}| + |\mathcal{G}| \le |\mathcal{F}_0'| + |\mathcal{G}_0'|$. -/
theorem card_add_le_separated_of_gt_three_mul {α : Type*} [Fintype α] [LinearOrder α]
    {k n ℓ ℓ' : ℕ} (P : BlockPartition α k n) (h3 : 3 * ℓ < n) (hℓk : ℓ ≤ k)
    (hℓ'ℓ : ℓ' ≤ ℓ) (hℓ'2 : 2 ≤ ℓ') {ℱ 𝒢 : Finset (Finset α)} (hℱne : ℱ.Nonempty)
    (h𝒢ne : 𝒢.Nonempty) (hℱsub : ℱ ⊆ separatedPowerset P ℓ)
    (h𝒢sub : 𝒢 ⊆ separatedPowerset P ℓ')
    (hcross : IsCrossTIntersecting 1 (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ #(sepFamZeroLeftPrime P (by omega) ℓ ℓ') + #(sepFamZeroRight P (by omega) ℓ') := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have ht3 := card_add_le_max_separated P hn2 le_rfl (by omega : 1 ≤ ℓ') hℓ'ℓ hℓk
    hℱne h𝒢ne hℱsub h𝒢sub hcross
  have hsup_le : ((Icc (ℓ' + 1) ℓ).sup fun a ↦
      #(sepFamLeft P hn1 ℓ a) + #(sepFamRight P hn1 ℓ' 1 a)) ≤
      #(sepFamZeroLeft P hn1 ℓ ℓ' 1) + #(sepFamZeroRight P hn1 ℓ') := by
    refine Finset.sup_le fun a ha ↦ ?_
    rcases mem_Icc.mp ha with ⟨ha1, haℓ⟩
    have hcard_a : #(sepFamLeft P hn1 ℓ a) + #(sepFamRight P hn1 ℓ' 1 a) =
        gPrefixWeight k n ℓ ℓ' 1 a := by
      rw [gPrefixWeight_def]
      rw [card_sepFamLeft, card_sepFamRight]
    have hcard_0 : #(sepFamZeroLeft P hn1 ℓ ℓ' 1) + #(sepFamZeroRight P hn1 ℓ') =
        familyWeightNat (sepWeightNat k n ℓ) (intersectPrefix k ℓ' ℓ 1) + 1 := by
      rw [card_sepFamZeroLeft, (card_sepFamZeroRight P hn1 (hℓ'ℓ.trans hℓk)).1]
    rw [hcard_a, hcard_0]
    exact (gPrefixWeight_le_sepFamZero_of_gt_three_mul h3 hℓk hℓ'2 ha1 haℓ).trans (Nat.le_succ _)
  rw [← sepFamZeroLeft_one_eq_prime]
  exact ht3.trans (max_le le_rfl hsup_le)

end TheoremF23

/-! ### 3. Explicit counterexamples and negative answer to Problem `\label{p1}` -/

section ExampleAndProblemP1

private lemma sepFamLeft_isCrossTIntersecting {α : Type*} [Fintype α] [LinearOrder α]
    {k n : ℕ} (P : BlockPartition α k n) (hn : 1 ≤ n) (ℓ ℓ' t a : ℕ) :
    IsCrossTIntersecting t (sepFamLeft P hn ℓ a : Set (Finset α))
      (sepFamRight P hn ℓ' t a : Set (Finset α)) := by
  rw [isCrossTIntersecting_iff]
  intro F hF G hG
  have hFa := (mem_sepFamLeft.mp (mem_coe.mp hF)).2
  have hGa := (mem_sepFamRight.mp (mem_coe.mp hG)).2
  refine hGa.trans (card_le_card fun x hx ↦ ?_)
  rcases mem_inter.mp hx with ⟨hxG, hximg⟩
  exact mem_inter.mpr ⟨hFa hximg, hxG⟩

private lemma card_sepFamLeft_add_sepFamRight_one {α : Type*} [Fintype α] [LinearOrder α]
    {k n : ℕ} (P : BlockPartition α k n) (hn : 1 ≤ n) {ℓ ℓ' a : ℕ}
    (haℓ : a ≤ ℓ) (hℓk : ℓ ≤ k) (hak : a ≤ k) :
    #(sepFamLeft P hn ℓ a) + #(sepFamRight P hn ℓ' 1 a) =
      (k - a).choose (ℓ - a) * n ^ (ℓ - a) +
        ∑ j ∈ Icc 1 ℓ', (k.choose j - (k - a).choose j) *
          (k - j).choose (ℓ' - j) * (n - 1) ^ (ℓ' - j) := by
  rw [card_sepFamLeft, card_sepFamRight, familyWeightNat_containPrefix_closed hn haℓ hℓk,
    familyWeightNat_intersectPrefix_one hak]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sepWeightNat_def, mul_assoc]

private lemma minElem_initSeg_mem_sepFamLeft (k n : ℕ) (hn : 1 ≤ n) {ℓ : ℕ} (hℓk : ℓ ≤ k) :
    (finInitialSegment k ℓ).image ((finBlockPartition k n).minElem hn) ∈
      sepFamLeft (finBlockPartition k n) hn ℓ ℓ := by
  refine mem_sepFamLeft.mpr ⟨mem_separatedPowerset.mpr ⟨?_, fun i ↦ ?_⟩, Subset.rfl⟩
  · rw [card_image_of_injective _ ((finBlockPartition k n).minElem_injective hn),
      card_finInitialSegment_of_le hℓk]
  · refine card_le_one.mpr fun x hx y hy ↦ ?_
    rcases mem_inter.mp hx with ⟨hximg, hxblock⟩
    rcases mem_inter.mp hy with ⟨hyimg, hyblock⟩
    rcases mem_image.mp hximg with ⟨ix, _, rfl⟩
    rcases mem_image.mp hyimg with ⟨iy, _, rfl⟩
    have hix : ix = i := ((finBlockPartition k n).minElem_mem_block_iff hn).mp hxblock
    have hiy : iy = i := ((finBlockPartition k n).minElem_mem_block_iff hn).mp hyblock
    rw [hix, hiy]

private lemma minElem_initSeg_mem_sepFamRight (k n : ℕ) (hn : 1 ≤ n) {ℓ' ℓ : ℕ} (hℓ'1 : 1 ≤ ℓ')
    (hℓ'ℓ : ℓ' ≤ ℓ) (hℓk : ℓ ≤ k) :
    (finInitialSegment k ℓ').image ((finBlockPartition k n).minElem hn) ∈
      sepFamRight (finBlockPartition k n) hn ℓ' 1 ℓ := by
  refine mem_sepFamRight.mpr ⟨mem_separatedPowerset.mpr ⟨?_, fun i ↦ ?_⟩, ?_⟩
  · rw [card_image_of_injective _ ((finBlockPartition k n).minElem_injective hn),
      card_finInitialSegment_of_le (hℓ'ℓ.trans hℓk)]
  · refine card_le_one.mpr fun x hx y hy ↦ ?_
    rcases mem_inter.mp hx with ⟨hximg, hxblock⟩
    rcases mem_inter.mp hy with ⟨hyimg, hyblock⟩
    rcases mem_image.mp hximg with ⟨ix, _, rfl⟩
    rcases mem_image.mp hyimg with ⟨iy, _, rfl⟩
    have hix : ix = i := ((finBlockPartition k n).minElem_mem_block_iff hn).mp hxblock
    have hiy : iy = i := ((finBlockPartition k n).minElem_mem_block_iff hn).mp hyblock
    rw [hix, hiy]
  · have hsub : finInitialSegment k ℓ' ⊆ finInitialSegment k ℓ := finInitialSegment_mono hℓ'ℓ
    have himg : (finInitialSegment k ℓ').image ((finBlockPartition k n).minElem hn) ⊆
        (finInitialSegment k ℓ).image ((finBlockPartition k n).minElem hn) := by
      intro x hx
      rcases mem_image.mp hx with ⟨i, hi, rfl⟩
      exact mem_image.mpr ⟨i, hsub hi, rfl⟩
    rw [inter_eq_left.mpr himg,
      card_image_of_injective _ ((finBlockPartition k n).minElem_injective hn),
      card_finInitialSegment_of_le (hℓ'ℓ.trans hℓk)]
    exact hℓ'1

/-- Explicit witness at $(n, k, \ell, \ell') = (2, 3, 3, 2)$ and $t = 1$:
$|\mathcal{F}_0| + |\mathcal{G}_0| = 7$ and $|\mathcal{F}_3| + |\mathcal{G}_3| = 10$, while
$\mathcal{F}_3$ and $\mathcal{G}_3$ are nonempty cross-intersecting separated families. -/
theorem example_ex1_two_three_three_two :
    #(sepFamZeroLeft (finBlockPartition 3 2) (by omega) 3 2 1) +
        #(sepFamZeroRight (finBlockPartition 3 2) (by omega) 2) = 7 ∧
      #(sepFamLeft (finBlockPartition 3 2) (by omega) 3 3) +
        #(sepFamRight (finBlockPartition 3 2) (by omega) 2 1 3) = 10 ∧
      (sepFamLeft (finBlockPartition 3 2) (by omega) 3 3).Nonempty ∧
      (sepFamRight (finBlockPartition 3 2) (by omega) 2 1 3).Nonempty ∧
      IsCrossTIntersecting 1
        (sepFamLeft (finBlockPartition 3 2) (by omega) 3 3 : Set (Finset (Fin (3 * 2))))
        (sepFamRight (finBlockPartition 3 2) (by omega) 2 1 3 : Set (Finset (Fin (3 * 2)))) := by
  have hn : (1 : ℕ) ≤ 2 := by omega
  have h0 : #(sepFamZeroLeft (finBlockPartition 3 2) hn 3 2 1) +
      #(sepFamZeroRight (finBlockPartition 3 2) hn 2) = 7 := by
    rw [sepFamZeroLeft_one_eq_prime,
      card_sepFamZeroLeft_add_sepFamZeroRight_one (finBlockPartition 3 2) hn (by omega)]
    decide
  have h3 : #(sepFamLeft (finBlockPartition 3 2) hn 3 3) +
      #(sepFamRight (finBlockPartition 3 2) hn 2 1 3) = 10 := by
    rw [card_sepFamLeft_add_sepFamRight_one (finBlockPartition 3 2) hn
      (by omega) (by omega) (by omega)]
    decide
  exact ⟨h0, h3, ⟨_, minElem_initSeg_mem_sepFamLeft 3 2 hn le_rfl⟩,
    ⟨_, minElem_initSeg_mem_sepFamRight 3 2 hn (by omega) (by omega) le_rfl⟩,
    sepFamLeft_isCrossTIntersecting (finBlockPartition 3 2) hn 3 2 1 3⟩

/-- Explicit witness at $(n, k, \ell, \ell') = (2, 4, 4, 2)$ and $t = 1$:
$|\mathcal{F}_0| + |\mathcal{G}_0| = 13 < 19 = |\mathcal{F}_4| + |\mathcal{G}_4|$, with
$\mathcal{F}_4$ and $\mathcal{G}_4$ nonempty cross-intersecting separated families. -/
theorem example_ex1_two_four_four_two :
    #(sepFamZeroLeft (finBlockPartition 4 2) (by omega) 4 2 1) +
        #(sepFamZeroRight (finBlockPartition 4 2) (by omega) 2) = 13 ∧
      #(sepFamLeft (finBlockPartition 4 2) (by omega) 4 4) +
        #(sepFamRight (finBlockPartition 4 2) (by omega) 2 1 4) = 19 ∧
      (sepFamLeft (finBlockPartition 4 2) (by omega) 4 4).Nonempty ∧
      (sepFamRight (finBlockPartition 4 2) (by omega) 2 1 4).Nonempty ∧
      IsCrossTIntersecting 1
        (sepFamLeft (finBlockPartition 4 2) (by omega) 4 4 : Set (Finset (Fin (4 * 2))))
        (sepFamRight (finBlockPartition 4 2) (by omega) 2 1 4 : Set (Finset (Fin (4 * 2)))) := by
  have hn : (1 : ℕ) ≤ 2 := by omega
  have h0 : #(sepFamZeroLeft (finBlockPartition 4 2) hn 4 2 1) +
      #(sepFamZeroRight (finBlockPartition 4 2) hn 2) = 13 := by
    rw [sepFamZeroLeft_one_eq_prime,
      card_sepFamZeroLeft_add_sepFamZeroRight_one (finBlockPartition 4 2) hn (by omega)]
    decide
  have h4 : #(sepFamLeft (finBlockPartition 4 2) hn 4 4) +
      #(sepFamRight (finBlockPartition 4 2) hn 2 1 4) = 19 := by
    rw [card_sepFamLeft_add_sepFamRight_one (finBlockPartition 4 2) hn
      (by omega) (by omega) (by omega)]
    decide
  exact ⟨h0, h4, ⟨_, minElem_initSeg_mem_sepFamLeft 4 2 hn le_rfl⟩,
    ⟨_, minElem_initSeg_mem_sepFamRight 4 2 hn (by omega) (by omega) le_rfl⟩,
    sepFamLeft_isCrossTIntersecting (finBlockPartition 4 2) hn 4 2 1 4⟩

/-- The bound $|\mathcal{F}| + |\mathcal{G}| \le |\mathcal{F}_0'| + |\mathcal{G}_0'|$ for
nonempty cross-intersecting separated families does not hold universally for all $n \ge 2$ and
$k \ge \ell \ge \ell' \ge 1$. -/
theorem not_problem_p1_universal :
    ¬ (∀ (k n ℓ ℓ' : ℕ) (hn : 2 ≤ n),
      1 ≤ ℓ' → ℓ' ≤ ℓ → ℓ ≤ k →
      ∀ (P : BlockPartition (Fin (k * n)) k n) (ℱ 𝒢 : Finset (Finset (Fin (k * n)))),
      ℱ.Nonempty → 𝒢.Nonempty → ℱ ⊆ separatedPowerset P ℓ → 𝒢 ⊆ separatedPowerset P ℓ' →
      IsCrossTIntersecting 1 (ℱ : Set (Finset (Fin (k * n))))
        (𝒢 : Set (Finset (Fin (k * n)))) →
      #ℱ + #𝒢 ≤
        #(sepFamZeroLeftPrime P (by omega) ℓ ℓ') + #(sepFamZeroRight P (by omega) ℓ')) := by
  intro hall
  obtain ⟨h0, h3, hFne, hGne, hcross⟩ := example_ex1_two_three_three_two
  have hn1 : (1 : ℕ) ≤ 2 := by omega
  have hle := hall 3 2 3 2 (by omega) (by omega) (by omega) (by omega) (finBlockPartition 3 2)
    (sepFamLeft (finBlockPartition 3 2) hn1 3 3)
    (sepFamRight (finBlockPartition 3 2) hn1 2 1 3)
    hFne hGne (by rw [sepFamLeft_def]; exact filter_subset _ _)
    (by rw [sepFamRight_def]; exact filter_subset _ _) hcross
  rw [← sepFamZeroLeft_one_eq_prime] at hle
  omega

end ExampleAndProblemP1

end Papers.arxiv_2508_19723
