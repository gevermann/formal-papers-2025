module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Aledo, Concepción Domínguez, Juan
   de Dios Jaime-Alcántara, Mercedes Landete, "An optimization-based approach to ranking
   aggregation with weak order outputs", arXiv:2511.19345, https://arxiv.org/abs/2511.19345.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_2511_19345.SubsetBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Branch-and-Bound Optimality and Uniqueness Verifiers

This module provides computable bitmask branch-and-bound DFS verifiers and soundness proofs for
fixed-`p` OBOP (`checkPBucketBnB`), prescribed-bucket-size OBOP (`checkSizesBnB`), and balanced
half-proportion cumulative prefix-fairness OBOP (`checkFairBnB`, certifying both lower bounds and
exact uniqueness of optimal bucket-mask sequences).

## Main declarations

* `Papers.arxiv_2511_19345.checkPBucketBnB`,
  `Papers.arxiv_2511_19345.pBucket_obopDist_ge_of_checkBnB`.
* `Papers.arxiv_2511_19345.checkSizesBnB`,
  `Papers.arxiv_2511_19345.sizes_obopDist_ge_of_checkBnB`.
* `Papers.arxiv_2511_19345.isPrefixHalfFair`,
  `Papers.arxiv_2511_19345.checkFairBnB`,
  `Papers.arxiv_2511_19345.fair_obopDist_ge_of_checkBnB`,
  `Papers.arxiv_2511_19345.fair_unique_of_checkBnB`.

## Source correspondence

* Supports exact verification of illustrative instances (`ex:ejemplo_2`, `ex:ejemplo_8`,
  `ex:ejemplo_B`) in `arXiv:2511.19345`, `main.tex`.

## Formalization Notes

None in this verification helper module.
-/

namespace Papers.arxiv_2511_19345

open scoped BigOperators Finset

public section

/-! ### Fixed-`p` Branch-and-Bound Verifier -/

/-- Branch-and-bound DFS verifying fixed-`p` lower bound `target`:
recurses over remaining buckets `remBuckets` with current prefix mask `pref`, remaining items
`rem`, and accumulated cost `cost`. -/
@[expose] def checkPBucketBnBAux (n : ℕ) (M : Fin n → Fin n → ℕ) (target : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, rem, _ => rem != 0
  | 1, pref, rem, cost =>
    if rem == 0 then true
    else decide (target ≤ cost + maskInternal n M rem + maskCross n M pref rem)
  | remB + 2, pref, rem, cost =>
    if decide (target ≤ cost + maskCross n M pref rem + maskPairLB n M rem) then true
    else
      (submasks n rem).all fun sub ↦
        if sub == 0 then true
        else
          let rem2 := rem - sub
          if maskPopcount n rem2 < remB + 1 then true
          else
            let nc := cost + maskInternal n M sub + maskCross n M pref sub
            if decide (target ≤ nc + maskCross n M (pref + sub) rem2 + maskPairLB n M rem2) then
              true
            else checkPBucketBnBAux n M target (remB + 1) (pref + sub) rem2 nc

/-- Top-level fixed-`p` branch-and-bound lower bound verifier. -/
@[expose] def checkPBucketBnB {n : ℕ} (M : Fin n → Fin n → ℕ) (p target : ℕ) : Bool :=
  checkPBucketBnBAux n M target p 0 (2 ^ n - 1) 0

theorem checkPBucketBnBAux_zero_def (n : ℕ) (M : Fin n → Fin n → ℕ) (target pref rem cost : ℕ) :
    checkPBucketBnBAux n M target 0 pref rem cost = (rem != 0) := by rfl

theorem checkPBucketBnBAux_one_def (n : ℕ) (M : Fin n → Fin n → ℕ) (target pref rem cost : ℕ) :
    checkPBucketBnBAux n M target 1 pref rem cost =
      (if rem == 0 then true
      else decide (target ≤ cost + maskInternal n M rem + maskCross n M pref rem)) := by rfl

theorem checkPBucketBnBAux_succ_succ_def (n : ℕ) (M : Fin n → Fin n → ℕ)
    (target remB pref rem cost : ℕ) :
    checkPBucketBnBAux n M target (remB + 2) pref rem cost =
      (if decide (target ≤ cost + maskCross n M pref rem + maskPairLB n M rem) then true
      else
        (submasks n rem).all fun sub ↦
          if sub == 0 then true
          else
            let rem2 := rem - sub
            if maskPopcount n rem2 < remB + 1 then true
            else
              let nc := cost + maskInternal n M sub + maskCross n M pref sub
              if decide (target ≤ nc + maskCross n M (pref + sub) rem2 + maskPairLB n M rem2)
                then true
              else checkPBucketBnBAux n M target (remB + 1) (pref + sub) rem2 nc) := by
  rfl

theorem checkPBucketBnB_def {n : ℕ} (M : Fin n → Fin n → ℕ) (p target : ℕ) :
    checkPBucketBnB M p target = checkPBucketBnBAux n M target p 0 (2 ^ n - 1) 0 := by rfl

private lemma finsetMask_ne_zero_of_nonempty {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    finsetMask S ≠ 0 := by
  rcases hS with ⟨r₀, hr₀⟩
  intro h0
  have ht : (finsetMask S).testBit r₀.1 = true := (testBit_finsetMask S r₀).2 hr₀
  rw [h0] at ht
  simp at ht

private def bnbPref {n : ℕ} (B : BucketOrder n) (k0 : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun r : Fin n ↦ (B.bucketIdx r : ℕ) < k0

private def bnbRem {n : ℕ} (B : BucketOrder n) (k0 : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun r : Fin n ↦ k0 ≤ (B.bucketIdx r : ℕ)

private noncomputable def bnbCost {n : ℕ} (M : Fin n → Fin n → ℕ) (B : BucketOrder n)
    (k0 : ℕ) : ℕ :=
  ∑ u ∈ Finset.univ.filter fun u : Fin B.numBuckets ↦ u.1 < k0,
    (maskInternal n M (finsetMask (B.buckets u)) +
     maskCross n M (finsetMask (Finset.univ.filter fun r ↦ B.bucketIdx r < u))
       (finsetMask (B.buckets u)))

private lemma bnb_natCost_split {n : ℕ} {M : Fin n → Fin n → ℕ} (hM : IsNatPairOrder M)
    (B : BucketOrder n) (k0 : ℕ) :
    natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) =
      bnbCost M B k0 +
      (∑ u ∈ Finset.univ.filter fun u : Fin B.numBuckets ↦ k0 ≤ u.1,
        (maskInternal n M (finsetMask (B.buckets u)) +
         maskCross n M (finsetMask (Finset.univ.filter fun r ↦ B.bucketIdx r < u))
           (finsetMask (B.buckets u)))) := by
  rw [natCostOfIdx_eq_prefix_sum hM B]
  have hdisj : Disjoint (Finset.univ.filter fun u : Fin B.numBuckets ↦ u.1 < k0)
      (Finset.univ.filter fun u : Fin B.numBuckets ↦ k0 ≤ u.1) :=
    Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ by omega
  have hunion : (Finset.univ.filter fun u : Fin B.numBuckets ↦ u.1 < k0) ∪
      (Finset.univ.filter fun u : Fin B.numBuckets ↦ k0 ≤ u.1) = Finset.univ := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  dsimp only [bnbCost]
  rw [← Finset.sum_union hdisj, hunion]

private lemma bnb_natCost_ge_prefix_lb {n : ℕ} {M : Fin n → Fin n → ℕ} (hM : IsNatPairOrder M)
    (B : BucketOrder n) (k0 : ℕ) :
    bnbCost M B k0 + maskCross n M (finsetMask (bnbPref B k0)) (finsetMask (bnbRem B k0)) +
      maskPairLB n M (finsetMask (bnbRem B k0)) ≤
      natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) := by
  have hsuf := prefix_suffix_cost_ge hM B k0
  rw [bnb_natCost_split hM B k0]
  dsimp only [bnbCost, bnbPref, bnbRem] at hsuf ⊢
  omega

private lemma bnb_last_bucket_split {n : ℕ} {M : Fin n → Fin n → ℕ} (hM : IsNatPairOrder M)
    (B : BucketOrder n) {k0 : ℕ} (hk0 : k0 + 1 = B.numBuckets) :
    bnbRem B k0 = B.buckets ⟨k0, by omega⟩ ∧
    natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) =
      bnbCost M B k0 +
      (maskInternal n M (finsetMask (bnbRem B k0)) +
       maskCross n M (finsetMask (bnbPref B k0)) (finsetMask (bnbRem B k0))) := by
  let uk0 : Fin B.numBuckets := ⟨k0, by omega⟩
  have hR_eq : bnbRem B k0 = B.buckets uk0 := by
    ext r; simp only [bnbRem, Finset.mem_filter, Finset.mem_univ, true_and,
      B.mem_buckets_iff_bucketIdx_eq, Fin.ext_iff]
    have hlt := (B.bucketIdx r).2; dsimp [uk0]; omega
  have hP_eq : bnbPref B k0 = Finset.univ.filter fun r ↦ B.bucketIdx r < uk0 := by
    ext r; simp only [bnbPref, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; rfl
  refine ⟨hR_eq, ?_⟩
  rw [natCostOfIdx_eq_prefix_sum hM B]
  have huniv_eq : (Finset.univ : Finset (Fin B.numBuckets)) =
      Finset.univ.filter (fun u : Fin B.numBuckets ↦ u.1 < k0) ∪ {uk0} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      Finset.mem_singleton, true_and, true_iff, Fin.ext_iff]
    have hlt := u.2; dsimp [uk0]; omega
  have hdisj : Disjoint (Finset.univ.filter fun u : Fin B.numBuckets ↦ u.1 < k0) {uk0} :=
    Finset.disjoint_singleton_right.2 (by simp [uk0])
  dsimp only [bnbCost]
  conv_lhs =>
    rw [huniv_eq, Finset.sum_union hdisj, Finset.sum_singleton, ← hR_eq, ← hP_eq]

private lemma bnb_step_masks_and_cost {n : ℕ} (M : Fin n → Fin n → ℕ) (B : BucketOrder n)
    {k0 : ℕ} (hk0 : k0 < B.numBuckets) :
    let uk0 : Fin B.numBuckets := ⟨k0, hk0⟩
    let subSet := B.buckets uk0
    subSet ⊆ bnbRem B k0 ∧
    finsetMask subSet ∈ submasks n (finsetMask (bnbRem B k0)) ∧
    finsetMask subSet ≠ 0 ∧
    finsetMask (bnbPref B k0) + finsetMask subSet = finsetMask (bnbPref B (k0 + 1)) ∧
    finsetMask (bnbRem B k0) - finsetMask subSet = finsetMask (bnbRem B (k0 + 1)) ∧
    bnbCost M B k0 + maskInternal n M (finsetMask subSet) +
      maskCross n M (finsetMask (bnbPref B k0)) (finsetMask subSet) =
      bnbCost M B (k0 + 1) := by
  intro uk0 subSet
  have hsub_R : subSet ⊆ bnbRem B k0 := fun r hr ↦ by
    have hr_eq := (B.mem_buckets_iff_bucketIdx_eq r uk0).1 hr
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hr_eq]⟩
  have hdisj_P : Disjoint (bnbPref B k0) subSet := Finset.disjoint_left.2 fun r hr1 hr2 ↦ by
    simp only [bnbPref, Finset.mem_filter, Finset.mem_univ, true_and] at hr1
    have := (B.mem_buckets_iff_bucketIdx_eq r uk0).1 hr2
    rw [this] at hr1; exact Nat.lt_irrefl k0 hr1
  have hP_union : bnbPref B k0 ∪ subSet = bnbPref B (k0 + 1) := by
    ext r; simp only [Finset.mem_union, bnbPref, subSet, Finset.mem_filter, Finset.mem_univ,
      true_and, B.mem_buckets_iff_bucketIdx_eq, Fin.ext_iff]; dsimp [uk0]; omega
  have hdisj_R' : Disjoint (bnbRem B (k0 + 1)) subSet :=
      Finset.disjoint_left.2 fun r hr1 hr2 ↦ by
    simp only [bnbRem, Finset.mem_filter, Finset.mem_univ, true_and] at hr1
    have := (B.mem_buckets_iff_bucketIdx_eq r uk0).1 hr2
    rw [this] at hr1; dsimp [uk0] at hr1; omega
  have hR_union : bnbRem B (k0 + 1) ∪ subSet = bnbRem B k0 := by
    ext r; simp only [Finset.mem_union, bnbRem, subSet, Finset.mem_filter, Finset.mem_univ,
      true_and, B.mem_buckets_iff_bucketIdx_eq, Fin.ext_iff]; dsimp [uk0]; omega
  have huniv_eq : (Finset.univ.filter fun u : Fin B.numBuckets ↦ u.1 < k0 + 1) =
      (Finset.univ.filter fun u : Fin B.numBuckets ↦ u.1 < k0) ∪ {uk0} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Fin.ext_iff]; dsimp [uk0]; omega
  have hdisj_k0 : Disjoint (Finset.univ.filter fun u : Fin B.numBuckets ↦ u.1 < k0) {uk0} :=
    Finset.disjoint_singleton_right.2 (by simp [uk0])
  have hP_eq : bnbPref B k0 = Finset.univ.filter fun r ↦ B.bucketIdx r < uk0 := by
    ext r; simp only [bnbPref, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; rfl
  refine ⟨hsub_R, mem_submasks_of_subset hsub_R,
    finsetMask_ne_zero_of_nonempty (B.nonempty_bucket uk0), ?_, ?_, ?_⟩
  · rw [← finsetMask_disjUnion (bnbPref B k0) subSet hdisj_P, hP_union]
  · have hadd := finsetMask_disjUnion (bnbRem B (k0 + 1)) subSet hdisj_R'
    rw [hR_union] at hadd; omega
  · dsimp only [bnbCost]
    rw [huniv_eq, Finset.sum_union hdisj_k0, Finset.sum_singleton, ← hP_eq]
    dsimp [subSet]; omega

private lemma init_bnb_masks {n : ℕ} (M : Fin n → Fin n → ℕ) (B : BucketOrder n) :
    finsetMask (bnbPref B 0) = 0 ∧
    finsetMask (bnbRem B 0) = 2 ^ n - 1 ∧
    bnbCost M B 0 = 0 := by
  have hP0 : bnbPref B 0 = ∅ := by ext r; simp [bnbPref]
  have hR0 : bnbRem B 0 = Finset.univ := by ext r; simp [bnbRem]
  refine ⟨?_, ?_, by simp [bnbCost]⟩
  · rw [hP0, finsetMask_empty]
  · rw [hR0, finsetMask_univ]

private lemma pBucket_bnb_step {n : ℕ} {M : Fin n → Fin n → ℕ} (hM : IsNatPairOrder M)
    (target : ℕ) {B : BucketOrder n} (k0 remB : ℕ) (hk0 : k0 + remB = B.numBuckets) :
    checkPBucketBnBAux n M target remB (finsetMask (bnbPref B k0))
        (finsetMask (bnbRem B k0)) (bnbCost M B k0) = true →
      target ≤ natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) := by
  classical
  induction remB generalizing k0 with
  | zero =>
    intro hchk
    have hR_empty : bnbRem B k0 = ∅ := by
      ext r; simp only [bnbRem, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_le]
      have hlt := (B.bucketIdx r).2; omega
    dsimp only [checkPBucketBnBAux] at hchk
    rw [hR_empty, finsetMask_empty] at hchk
    simp at hchk
  | succ remB ih =>
    cases remB with
    | zero =>
      intro hchk
      dsimp only [checkPBucketBnBAux] at hchk
      rcases bnb_last_bucket_split hM B (by omega : k0 + 1 = B.numBuckets) with
        ⟨hR_eq, hcost_eq⟩
      have hR_ne : (bnbRem B k0).Nonempty := by
        rw [hR_eq]; exact B.nonempty_bucket ⟨k0, by omega⟩
      have hrm_nz : finsetMask (bnbRem B k0) ≠ 0 := finsetMask_ne_zero_of_nonempty hR_ne
      rw [ite_eq_right (by simp [hrm_nz])] at hchk
      have hle := of_decide_eq_true hchk
      rw [hcost_eq]; omega
    | succ m =>
      intro hchk
      dsimp only [checkPBucketBnBAux] at hchk
      by_cases hprune : target ≤ bnbCost M B k0 +
          maskCross n M (finsetMask (bnbPref B k0)) (finsetMask (bnbRem B k0)) +
          maskPairLB n M (finsetMask (bnbRem B k0))
      · exact le_trans hprune (bnb_natCost_ge_prefix_lb hM B k0)
      · have hnd : ¬ decide (target ≤ bnbCost M B k0 +
            maskCross n M (finsetMask (bnbPref B k0)) (finsetMask (bnbRem B k0)) +
            maskPairLB n M (finsetMask (bnbRem B k0))) = true :=
          fun h ↦ hprune (of_decide_eq_true h)
        rw [ite_eq_right hnd] at hchk
        have hk_lt : k0 < B.numBuckets := by omega
        rcases bnb_step_masks_and_cost M B hk_lt with
          ⟨_, hmem_sub, hsub_ne0, hmask_P', hmask_R', hcost'⟩
        have hstep := List.all_eq_true.1 hchk (finsetMask (B.buckets ⟨k0, hk_lt⟩)) hmem_sub
        rw [ite_eq_right (by simp [hsub_ne0])] at hstep
        have hR'_ge : m + 1 ≤ #(bnbRem B (k0 + 1)) := by
          have hunion_rem :
              (Finset.univ.filter fun u : Fin B.numBuckets ↦ k0 + 1 ≤ u.1).biUnion
                B.buckets = bnbRem B (k0 + 1) := by
            ext r; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
              B.mem_buckets_iff_bucketIdx_eq, bnbRem]
            exact ⟨fun ⟨u, hu, hru⟩ ↦ hru ▸ hu, fun hr ↦ ⟨B.bucketIdx r, hr, rfl⟩⟩
          have hcard_R' : #(bnbRem B (k0 + 1)) =
              ∑ u ∈ Finset.univ.filter (fun u : Fin B.numBuckets ↦ k0 + 1 ≤ u.1),
                #(B.buckets u) := by
            rw [← hunion_rem]
            exact Finset.card_biUnion fun u _ v _ huv ↦ B.pairwise_disjoint huv
          have hbij :
              (Finset.univ.filter fun u : Fin B.numBuckets ↦ k0 + 1 ≤ u.1).card = m + 1 := by
            have hiso : (Finset.univ.filter fun u : Fin B.numBuckets ↦ k0 + 1 ≤ u.1) =
                Finset.univ.image (fun j : Fin (m + 1) ↦ ⟨k0 + 1 + j.1, by omega⟩) := by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_image, Fin.ext_iff]
              refine ⟨fun hu ↦ ⟨⟨u.1 - (k0 + 1), by omega⟩, by dsimp; omega⟩,
                fun ⟨j, hj⟩ ↦ by omega⟩
            rw [hiso, Finset.card_image_of_injective _ (fun a b h ↦ by
              have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)),
              Finset.card_univ, Fintype.card_fin]
          calc m + 1 = ∑ _u ∈ Finset.univ.filter
                (fun u : Fin B.numBuckets ↦ k0 + 1 ≤ u.1), 1 := by
                  simp only [Finset.sum_const, smul_eq_mul, mul_one, hbij]
            _ ≤ #(bnbRem B (k0 + 1)) := by
                rw [hcard_R']
                exact Finset.sum_le_sum fun u _ ↦ Finset.card_pos.2 (B.nonempty_bucket u)
        have hnlt : ¬ maskPopcount n
            (finsetMask (bnbRem B k0) - finsetMask (B.buckets ⟨k0, hk_lt⟩)) < m + 1 := by
          rw [hmask_R', maskPopcount_finsetMask]; omega
        rw [ite_eq_right hnlt, hmask_P', hmask_R', hcost'] at hstep
        by_cases hprune2 : target ≤ bnbCost M B (k0 + 1) +
            maskCross n M (finsetMask (bnbPref B (k0 + 1))) (finsetMask (bnbRem B (k0 + 1))) +
            maskPairLB n M (finsetMask (bnbRem B (k0 + 1)))
        · exact le_trans hprune2 (bnb_natCost_ge_prefix_lb hM B (k0 + 1))
        · have hnd2 : ¬ decide (target ≤ bnbCost M B (k0 + 1) +
              maskCross n M (finsetMask (bnbPref B (k0 + 1))) (finsetMask (bnbRem B (k0 + 1))) +
              maskPairLB n M (finsetMask (bnbRem B (k0 + 1)))) = true :=
            fun h ↦ hprune2 (of_decide_eq_true h)
          rw [ite_eq_right hnd2] at hstep
          exact ih (k0 + 1) (by omega) hstep

/-- Soundness of `checkPBucketBnB`: every `B : BucketOrder n` with `B.numBuckets = p` satisfies
`target / 100 ≤ obopDist B.bucketMatrix (scaledMatrix M)`. -/
theorem pBucket_obopDist_ge_of_checkBnB {n : ℕ} {M : Fin n → Fin n → ℕ}
    (hM : IsNatPairOrder M) {p target : ℕ} (hc : checkPBucketBnB M p target = true)
    {B : BucketOrder n} (hnum : B.numBuckets = p) :
    (target : ℝ) / 100 ≤ obopDist B.bucketMatrix (scaledMatrix M) := by
  rcases init_bnb_masks M B with ⟨hP0, hR0, hcost0⟩
  have hstep := pBucket_bnb_step hM target (B := B) 0 p (by omega)
  rw [hP0, hR0, hcost0] at hstep
  have hfinal := hstep hc
  rw [obopDist_bucketMatrix_scaledMatrix_eq hM, div_le_div_iff_of_pos_right (by norm_num)]
  exact_mod_cast hfinal

/-! ### Prescribed-Bucket-Sizes Branch-and-Bound Verifier -/

/-- Branch-and-bound DFS verifying prescribed-bucket-size lower bound `target` over
`sizes : List ℕ`. -/
@[expose] def checkSizesBnBAux (n : ℕ) (M : Fin n → Fin n → ℕ) (target : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → Bool
  | _, rem, _, [] => rem != 0
  | pref, rem, cost, [sz] =>
    if maskPopcount n rem != sz then true
    else decide (target ≤ cost + maskInternal n M rem + maskCross n M pref rem)
  | pref, rem, cost, sz :: rest =>
    if decide (target ≤ cost + maskCross n M pref rem + maskPairLB n M rem) then true
    else
      (submasks n rem).all fun sub ↦
        if maskPopcount n sub != sz then true
        else
          let rem2 := rem - sub
          let nc := cost + maskInternal n M sub + maskCross n M pref sub
          if decide (target ≤ nc + maskCross n M (pref + sub) rem2 + maskPairLB n M rem2) then
            true
          else checkSizesBnBAux n M target (pref + sub) rem2 nc rest

/-- Top-level prescribed-size branch-and-bound verifier. -/
@[expose] def checkSizesBnB {n : ℕ} (M : Fin n → Fin n → ℕ) (sizes : List ℕ) (target : ℕ) : Bool :=
  checkSizesBnBAux n M target 0 (2 ^ n - 1) 0 sizes

theorem checkSizesBnBAux_nil_def (n : ℕ) (M : Fin n → Fin n → ℕ) (target pref rem cost : ℕ) :
    checkSizesBnBAux n M target pref rem cost [] = (rem != 0) := by rfl

theorem checkSizesBnBAux_singleton_def (n : ℕ) (M : Fin n → Fin n → ℕ)
    (target pref rem cost sz : ℕ) :
    checkSizesBnBAux n M target pref rem cost [sz] =
      (if maskPopcount n rem != sz then true
      else decide (target ≤ cost + maskInternal n M rem + maskCross n M pref rem)) := by rfl

theorem checkSizesBnBAux_cons_cons_def (n : ℕ) (M : Fin n → Fin n → ℕ)
    (target pref rem cost sz sz2 : ℕ) (rest : List ℕ) :
    checkSizesBnBAux n M target pref rem cost (sz :: sz2 :: rest) =
      (if decide (target ≤ cost + maskCross n M pref rem + maskPairLB n M rem) then true
      else
        (submasks n rem).all fun sub ↦
          if maskPopcount n sub != sz then true
          else
            let rem2 := rem - sub
            let nc := cost + maskInternal n M sub + maskCross n M pref sub
            if decide (target ≤ nc + maskCross n M (pref + sub) rem2 + maskPairLB n M rem2)
              then true
            else checkSizesBnBAux n M target (pref + sub) rem2 nc (sz2 :: rest)) := by rfl

theorem checkSizesBnB_def {n : ℕ} (M : Fin n → Fin n → ℕ) (sizes : List ℕ) (target : ℕ) :
    checkSizesBnB M sizes target = checkSizesBnBAux n M target 0 (2 ^ n - 1) 0 sizes := by rfl

private lemma sizes_bnb_step {n : ℕ} {M : Fin n → Fin n → ℕ} (hM : IsNatPairOrder M)
    (target : ℕ) {B : BucketOrder n} (k0 : ℕ) (sizes : List ℕ)
    (hmatch : sizes = (List.finRange (B.numBuckets - k0)).map fun j ↦
      #(B.buckets ⟨k0 + j.1, by omega⟩)) :
    checkSizesBnBAux n M target (finsetMask (bnbPref B k0))
        (finsetMask (bnbRem B k0)) (bnbCost M B k0) sizes = true →
      target ≤ natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) := by
  classical
  induction sizes generalizing k0 with
  | nil =>
    intro hchk
    have hk_ge : B.numBuckets ≤ k0 := by
      have hlen := congrArg List.length hmatch
      simp at hlen; omega
    have hR_empty : bnbRem B k0 = ∅ := by
      ext r; simp only [bnbRem, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_le]
      have hlt := (B.bucketIdx r).2; omega
    dsimp only [checkSizesBnBAux] at hchk
    rw [hR_empty, finsetMask_empty] at hchk; simp at hchk
  | cons sz rest ih =>
    cases rest with
    | nil =>
      intro hchk
      have hlen : B.numBuckets - k0 = 1 := by
        have h := congrArg List.length hmatch
        simpa using h.symm
      have hsz : sz = #(B.buckets ⟨k0, by omega⟩) := by
        have hget := List.getElem_of_eq hmatch (i := 0) (by simp)
        simp only [List.getElem_cons_zero, List.getElem_map, List.getElem_finRange,
          Fin.val_cast] at hget
        simpa using hget
      rcases bnb_last_bucket_split hM B (by omega : k0 + 1 = B.numBuckets) with
        ⟨hR_eq, hcost_eq⟩
      have hpop : maskPopcount n (finsetMask (bnbRem B k0)) = sz := by
        rw [maskPopcount_finsetMask, hR_eq, hsz]
      dsimp only [checkSizesBnBAux] at hchk
      rw [ite_eq_right (by simp [hpop])] at hchk
      have hle := of_decide_eq_true hchk
      rw [hcost_eq]; omega
    | cons sz2 rest2 =>
      intro hchk
      have hlen : 2 ≤ B.numBuckets - k0 := by
        have h := congrArg List.length hmatch
        simp only [List.length_cons, List.length_map, List.length_finRange] at h
        omega
      let uk0 : Fin B.numBuckets := ⟨k0, by omega⟩
      have hsplit_list : sz :: (sz2 :: rest2) = #(B.buckets uk0) ::
          ((List.finRange (B.numBuckets - (k0 + 1))).map fun j ↦
            #(B.buckets ⟨(k0 + 1) + j.1, by omega⟩)) := by
        rw [hmatch]
        refine List.ext_getElem (by simp; omega) fun idx h1' h2' ↦ ?_
        cases idx with
        | zero => simp [uk0]
        | succ m =>
          simp only [List.getElem_map, List.getElem_finRange, List.getElem_cons_succ, Fin.val_cast]
          congr 3; omega
      have hsz_eq : sz = #(B.buckets uk0) := (List.cons.inj hsplit_list).1
      have hrest_eq : (sz2 :: rest2) = (List.finRange (B.numBuckets - (k0 + 1))).map
          fun j ↦ #(B.buckets ⟨(k0 + 1) + j.1, by omega⟩) := (List.cons.inj hsplit_list).2
      dsimp only [checkSizesBnBAux] at hchk
      by_cases hprune : target ≤ bnbCost M B k0 +
          maskCross n M (finsetMask (bnbPref B k0)) (finsetMask (bnbRem B k0)) +
          maskPairLB n M (finsetMask (bnbRem B k0))
      · exact le_trans hprune (bnb_natCost_ge_prefix_lb hM B k0)
      · have hnd : ¬ decide (target ≤ bnbCost M B k0 +
            maskCross n M (finsetMask (bnbPref B k0)) (finsetMask (bnbRem B k0)) +
            maskPairLB n M (finsetMask (bnbRem B k0))) = true :=
          fun h ↦ hprune (of_decide_eq_true h)
        rw [ite_eq_right hnd] at hchk
        have hk_lt : k0 < B.numBuckets := by omega
        rcases bnb_step_masks_and_cost M B hk_lt with
          ⟨_, hmem_sub, _, hmask_P', hmask_R', hcost'⟩
        have hstep := List.all_eq_true.1 hchk (finsetMask (B.buckets ⟨k0, hk_lt⟩)) hmem_sub
        have hpop_sub : maskPopcount n (finsetMask (B.buckets ⟨k0, hk_lt⟩)) = sz := by
          rw [maskPopcount_finsetMask, hsz_eq]
        rw [ite_eq_right (by simp [hpop_sub]), hmask_P', hmask_R', hcost'] at hstep
        by_cases hprune2 : target ≤ bnbCost M B (k0 + 1) +
            maskCross n M (finsetMask (bnbPref B (k0 + 1))) (finsetMask (bnbRem B (k0 + 1))) +
            maskPairLB n M (finsetMask (bnbRem B (k0 + 1)))
        · exact le_trans hprune2 (bnb_natCost_ge_prefix_lb hM B (k0 + 1))
        · have hnd2 : ¬ decide (target ≤ bnbCost M B (k0 + 1) +
              maskCross n M (finsetMask (bnbPref B (k0 + 1))) (finsetMask (bnbRem B (k0 + 1))) +
              maskPairLB n M (finsetMask (bnbRem B (k0 + 1)))) = true :=
            fun h ↦ hprune2 (of_decide_eq_true h)
          rw [ite_eq_right hnd2] at hstep
          exact ih (k0 + 1) hrest_eq hstep

/-- Soundness of `checkSizesBnB`: every `B : BucketOrder n` with `B.toComposition.blocks = sizes`
satisfies `target / 100 ≤ obopDist B.bucketMatrix (scaledMatrix M)`. -/
theorem sizes_obopDist_ge_of_checkBnB {n : ℕ} {M : Fin n → Fin n → ℕ}
    (hM : IsNatPairOrder M) {sizes : List ℕ} {target : ℕ}
    (hc : checkSizesBnB M sizes target = true)
    {B : BucketOrder n} (hblocks : B.toComposition.blocks = sizes) :
    (target : ℝ) / 100 ≤ obopDist B.bucketMatrix (scaledMatrix M) := by
  rcases init_bnb_masks M B with ⟨hP0, hR0, hcost0⟩
  have hmatch : sizes = (List.finRange (B.numBuckets - 0)).map fun j ↦
      #(B.buckets ⟨0 + j.1, by omega⟩) := by
    rw [← hblocks, B.blocks_toComposition]
    refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
    congr 2; simp
  have hstep := sizes_bnb_step hM target 0 sizes hmatch
  rw [hP0, hR0, hcost0] at hstep
  have hfinal := hstep hc
  rw [obopDist_bucketMatrix_scaledMatrix_eq hM, div_le_div_iff_of_pos_right (by norm_num)]
  exact_mod_cast hfinal

/-! ### Half-Proportion Fair OBOP Branch-and-Bound Optimality and Uniqueness Verifier -/

/-- Bitwise prefix-fairness predicate for balanced 2-group fairness (`λ = μ = 1/2`): checks
`2 * |pref ∩ G₁| ≤ |pref| + 1 ∧ |pref| ≤ 2 * |pref ∩ G₁| + 1`. -/
@[expose] def isPrefixHalfFair (n g1Mask pref : ℕ) : Bool :=
  let t := maskPopcount n pref
  let c := maskPopcount n (pref &&& g1Mask)
  decide (2 * c ≤ t + 1 ∧ t ≤ 2 * c + 1)

theorem isPrefixHalfFair_def (n g1Mask pref : ℕ) :
    isPrefixHalfFair n g1Mask pref =
      let t := maskPopcount n pref
      let c := maskPopcount n (pref &&& g1Mask)
      decide (2 * c ≤ t + 1 ∧ t ≤ 2 * c + 1) := by rfl

/-- Branch-and-bound DFS verifying half-proportion fairness lower bound `target` AND optional unique
optimal sequence `expectedSeq : List ℕ` (when `cost ≤ target`). Started with `fuel = n + 1` in
`checkFairBnB` so every valid bucket sequence terminates inside the `fuel + 1` branch. -/
@[expose] def checkFairBnBAux (n : ℕ) (M : Fin n → Fin n → ℕ) (g1Mask target : ℕ)
    (expected : Option (List ℕ)) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, pref, rem, cost, revSeq =>
    if rem == 0 then
      match expected with
      | none => decide (target ≤ cost)
      | some expSeq =>
        if cost < target then false
        else if cost == target then revSeq.reverse == expSeq
        else true
    else
      if decide (target < cost + maskCross n M pref rem + maskPairLB n M rem) then true
      else if (expected == none) &&
          decide (target ≤ cost + maskCross n M pref rem + maskPairLB n M rem) then true
      else
        (submasks n rem).all fun sub ↦
          if sub == 0 then true
          else
            let np := pref + sub
            if !isPrefixHalfFair n g1Mask np then true
            else
              let rem2 := rem - sub
              let nc := cost + maskInternal n M sub + maskCross n M pref sub
              if decide (target < nc + maskCross n M np rem2 + maskPairLB n M rem2) then true
              else if (expected == none) &&
                  decide (target ≤ nc + maskCross n M np rem2 + maskPairLB n M rem2) then true
              else checkFairBnBAux n M g1Mask target expected fuel np rem2 nc (sub :: revSeq)

/-- Top-level half-proportion Fair OBOP branch-and-bound verifier (`fuel = n + 1`). -/
@[expose] def checkFairBnB {n : ℕ} (M : Fin n → Fin n → ℕ) (g1Mask target : ℕ)
    (expected : Option (List ℕ)) : Bool :=
  checkFairBnBAux n M g1Mask target expected (n + 1) 0 (2 ^ n - 1) 0 []

theorem checkFairBnBAux_zero_def (n : ℕ) (M : Fin n → Fin n → ℕ) (g1Mask target : ℕ)
    (expected : Option (List ℕ)) (pref rem cost : ℕ) (revSeq : List ℕ) :
    checkFairBnBAux n M g1Mask target expected 0 pref rem cost revSeq = false := by rfl

theorem checkFairBnBAux_succ_def (n : ℕ) (M : Fin n → Fin n → ℕ) (g1Mask target : ℕ)
    (expected : Option (List ℕ)) (fuel pref rem cost : ℕ) (revSeq : List ℕ) :
    checkFairBnBAux n M g1Mask target expected (fuel + 1) pref rem cost revSeq =
      (if rem == 0 then
        match expected with
        | none => decide (target ≤ cost)
        | some expSeq =>
          if cost < target then false
          else if cost == target then revSeq.reverse == expSeq
          else true
      else
        if decide (target < cost + maskCross n M pref rem + maskPairLB n M rem) then true
        else if (expected == none) &&
            decide (target ≤ cost + maskCross n M pref rem + maskPairLB n M rem) then true
        else
          (submasks n rem).all fun sub ↦
            if sub == 0 then true
            else
              let np := pref + sub
              if !isPrefixHalfFair n g1Mask np then true
              else
                let rem2 := rem - sub
                let nc := cost + maskInternal n M sub + maskCross n M pref sub
                if decide (target < nc + maskCross n M np rem2 + maskPairLB n M rem2) then true
                else if (expected == none) &&
                    decide (target ≤ nc + maskCross n M np rem2 + maskPairLB n M rem2) then true
                else
                  checkFairBnBAux n M g1Mask target expected fuel np rem2 nc (sub :: revSeq)) := by
  rfl

theorem checkFairBnB_def {n : ℕ} (M : Fin n → Fin n → ℕ) (g1Mask target : ℕ)
    (expected : Option (List ℕ)) :
    checkFairBnB M g1Mask target expected =
      checkFairBnBAux n M g1Mask target expected (n + 1) 0 (2 ^ n - 1) 0 [] := by rfl

private lemma maskPopcount_and_finsetMask {n : ℕ} (P G1 : Finset (Fin n)) :
    maskPopcount n (finsetMask P &&& finsetMask G1) = #(P ∩ G1) := by
  have heq : finsetMask P &&& finsetMask G1 = finsetMask (P ∩ G1) := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and]
    by_cases hj : j < n
    · let i : Fin n := ⟨j, hj⟩
      change ((finsetMask P).testBit i.1 && (finsetMask G1).testBit i.1) =
        (finsetMask (P ∩ G1)).testBit i.1
      by_cases hi : i ∈ P ∩ G1
      · have h1 : (finsetMask P).testBit i.1 = true :=
          (testBit_finsetMask P i).2 (Finset.mem_inter.1 hi).1
        have h2 : (finsetMask G1).testBit i.1 = true :=
          (testBit_finsetMask G1 i).2 (Finset.mem_inter.1 hi).2
        have h3 : (finsetMask (P ∩ G1)).testBit i.1 = true :=
          (testBit_finsetMask (P ∩ G1) i).2 hi
        simp [h1, h2, h3]
      · have h3 : (finsetMask (P ∩ G1)).testBit i.1 = false := by
          rw [Bool.eq_false_iff, ne_eq, testBit_finsetMask]; exact hi
        have hf : ((finsetMask P).testBit i.1 && (finsetMask G1).testBit i.1) = false := by
          rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, testBit_finsetMask, testBit_finsetMask]
          simpa [Finset.mem_inter] using hi
        simp [hf, h3]
    · have hzero : ∀ S : Finset (Fin n), (finsetMask S).testBit j = false := fun S ↦ by
        rw [Bool.eq_false_iff, ne_eq, finsetMask_def, testBit_sum_pow2, decide_eq_true_eq]
        rintro ⟨i, _, hi⟩; omega
      simp [hzero P, hzero G1, hzero (P ∩ G1)]
  rw [heq, maskPopcount_finsetMask]

private lemma isPrefixHalfFair_of_half {n : ℕ} {G : Fin 2 → Finset (Fin n)}
    {B : BucketOrder n} (hfair : B.HasPrefixFairness G (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2))
    (k0 : ℕ) (hk0 : k0 ≤ B.numBuckets) (hkn : B.numBuckets ≤ n) :
    isPrefixHalfFair n (finsetMask (G 0)) (finsetMask (bnbPref B k0)) = true := by
  dsimp only [isPrefixHalfFair]
  rw [maskPopcount_finsetMask, maskPopcount_and_finsetMask, decide_eq_true_eq]
  cases k0 with
  | zero =>
    have hP0 : bnbPref B 0 = ∅ := by ext r; simp [bnbPref]
    simp [hP0]
  | succ m =>
    have hm_lt : m < n := by omega
    let ℓ : Fin n := ⟨m, hm_lt⟩
    set P := bnbPref B (m + 1)
    have hP_eq : P = B.prefixItems ℓ := by
      ext r; simp only [P, bnbPref, BucketOrder.prefixItems_def, Finset.mem_filter,
        Finset.mem_univ, true_and]; dsimp [ℓ]; omega
    have hb := (BucketOrder.hasPrefixFairness_iff.1 hfair) 0 ℓ
    rw [← hP_eq] at hb
    have hlo : ⌊(1 / 2 : ℝ) * (#P : ℝ)⌋ ≤ (#(P ∩ G 0) : ℤ) := hb.1
    have hhi : (#(P ∩ G 0) : ℤ) ≤ ⌈(1 / 2 : ℝ) * (#P : ℝ)⌉ := hb.2
    rw [Int.floor_le_iff] at hlo
    rw [Int.le_ceil_iff] at hhi
    have h1 : (1 / 2 : ℝ) * (#P : ℝ) < (#(P ∩ G 0) : ℝ) + 1 := by exact_mod_cast hlo
    have h2 : (#(P ∩ G 0) : ℝ) - 1 < (1 / 2 : ℝ) * (#P : ℝ) := by exact_mod_cast hhi
    have hc1 : 2 * #(P ∩ G 0) ≤ #P + 1 := by
      have : (2 * (#(P ∩ G 0) : ℝ)) < (#P : ℝ) + 2 := by linarith
      have : (2 * #(P ∩ G 0) : ℕ) < #P + 2 := by exact_mod_cast this
      omega
    have hc2 : #P ≤ 2 * #(P ∩ G 0) + 1 := by
      have : (#P : ℝ) < 2 * (#(P ∩ G 0) : ℝ) + 2 := by linarith
      have : (#P : ℕ) < 2 * #(P ∩ G 0) + 2 := by exact_mod_cast this
      omega
    exact ⟨hc1, hc2⟩

private lemma fair_bnb_step {n : ℕ} {M : Fin n → Fin n → ℕ} (hM : IsNatPairOrder M)
    (G : Fin 2 → Finset (Fin n)) (target : ℕ) (expected : Option (List ℕ))
    {B : BucketOrder n} (hfair : B.HasPrefixFairness G (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2))
    (k0 fuel : ℕ) (hk0 : k0 ≤ B.numBuckets) (hfuel : B.numBuckets - k0 < fuel) :
    let revSeq := ((List.finRange k0).map fun j ↦
      finsetMask (B.buckets ⟨j.1, by omega⟩)).reverse
    checkFairBnBAux n M (finsetMask (G 0)) target expected fuel (finsetMask (bnbPref B k0))
        (finsetMask (bnbRem B k0)) (bnbCost M B k0) revSeq = true →
      target ≤ natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) ∧
      (∀ expSeq, expected = some expSeq →
        natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) ≤ target →
          ((List.finRange B.numBuckets).map fun u ↦ finsetMask (B.buckets u)) = expSeq) := by
  classical
  induction fuel generalizing k0 with
  | zero => omega
  | succ fuel ih =>
    intro revSeq hchk
    dsimp only [checkFairBnBAux] at hchk
    by_cases hk_eq : k0 = B.numBuckets
    · subst hk_eq
      have hR0 : bnbRem B B.numBuckets = ∅ := by
        ext r; simp only [bnbRem, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_le]; exact (B.bucketIdx r).2
      have hrm0 : finsetMask (bnbRem B B.numBuckets) = 0 := by rw [hR0, finsetMask_empty]
      rw [ite_eq_left (by simp [hrm0])] at hchk
      have hcost_eq : bnbCost M B B.numBuckets =
          natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) := by
        rw [natCostOfIdx_eq_prefix_sum hM B]
        dsimp only [bnbCost]
        refine Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl
      have hseq_eq : revSeq.reverse =
          (List.finRange B.numBuckets).map fun u ↦ finsetMask (B.buckets u) := by
        dsimp only [revSeq]; rw [List.reverse_reverse]
      cases expected with
      | none =>
        have hle := of_decide_eq_true hchk
        exact ⟨hcost_eq ▸ hle, fun _ h _ ↦ by cases h⟩
      | some expSeq =>
        dsimp only at hchk
        by_cases hlt : bnbCost M B B.numBuckets < target
        · rw [ite_eq_left hlt] at hchk; simp at hchk
        · have hge : target ≤ bnbCost M B B.numBuckets := Nat.le_of_not_lt hlt
          rw [ite_eq_right hlt] at hchk
          refine ⟨hcost_eq ▸ hge, fun es hes hcost_le ↦ ?_⟩
          cases hes
          have heq_ct : bnbCost M B B.numBuckets = target :=
            le_antisymm (hcost_eq.symm ▸ hcost_le) hge
          rw [ite_eq_left (beq_iff_eq.2 heq_ct), beq_iff_eq] at hchk
          exact hseq_eq.symm.trans hchk
    · have hk_lt : k0 < B.numBuckets := lt_of_le_of_ne hk0 hk_eq
      let uk0 : Fin B.numBuckets := ⟨k0, hk_lt⟩
      have hR_ne : (bnbRem B k0).Nonempty := by
        rcases B.nonempty_bucket uk0 with ⟨r₀, hr₀⟩
        refine ⟨r₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
        have := (B.mem_buckets_iff_bucketIdx_eq r₀ uk0).1 hr₀
        rw [this]
      have hrm_nz : finsetMask (bnbRem B k0) ≠ 0 := finsetMask_ne_zero_of_nonempty hR_ne
      rw [ite_eq_right (by simp [hrm_nz])] at hchk
      have hlb_nat := bnb_natCost_ge_prefix_lb hM B k0
      by_cases hgt_lb : target < bnbCost M B k0 +
          maskCross n M (finsetMask (bnbPref B k0)) (finsetMask (bnbRem B k0)) +
          maskPairLB n M (finsetMask (bnbRem B k0))
      · exact ⟨by omega, fun _ _ hcost_le ↦
          absurd (lt_of_lt_of_le hgt_lb hlb_nat) (not_lt.2 hcost_le)⟩
      · have hnd1 : ¬ decide (target < bnbCost M B k0 +
            maskCross n M (finsetMask (bnbPref B k0)) (finsetMask (bnbRem B k0)) +
            maskPairLB n M (finsetMask (bnbRem B k0))) = true :=
          fun h ↦ hgt_lb (of_decide_eq_true h)
        rw [ite_eq_right hnd1] at hchk
        by_cases hnone_ge : (expected == none) = true ∧
            target ≤ bnbCost M B k0 +
              maskCross n M (finsetMask (bnbPref B k0)) (finsetMask (bnbRem B k0)) +
              maskPairLB n M (finsetMask (bnbRem B k0))
        · have hex_none : expected = none := by simpa using hnone_ge.1
          exact ⟨by omega, fun _ hes _ ↦ by cases hex_none; cases hes⟩
        · have hnd2 : ¬ ((expected == none) &&
              decide (target ≤ bnbCost M B k0 +
                maskCross n M (finsetMask (bnbPref B k0)) (finsetMask (bnbRem B k0)) +
                maskPairLB n M (finsetMask (bnbRem B k0)))) = true := by
            intro h; rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact hnone_ge h
          rw [ite_eq_right hnd2] at hchk
          rcases bnb_step_masks_and_cost M B hk_lt with
            ⟨_, hmem_sub, hsub_ne0, hmask_P', hmask_R', hcost'⟩
          have hstep := List.all_eq_true.1 hchk (finsetMask (B.buckets uk0)) hmem_sub
          rw [ite_eq_right (by simpa [uk0] using hsub_ne0), hmask_P'] at hstep
          have hfair_P' := isPrefixHalfFair_of_half hfair (k0 + 1) hk_lt B.numBuckets_le
          rw [ite_eq_right (by simpa using hfair_P'), hmask_R', hcost'] at hstep
          have hlb2 := bnb_natCost_ge_prefix_lb hM B (k0 + 1)
          by_cases hgt_lb2 : target < bnbCost M B (k0 + 1) +
              maskCross n M (finsetMask (bnbPref B (k0 + 1))) (finsetMask (bnbRem B (k0 + 1))) +
              maskPairLB n M (finsetMask (bnbRem B (k0 + 1)))
          · exact ⟨by omega, fun _ _ hcost_le ↦
              absurd (lt_of_lt_of_le hgt_lb2 hlb2) (not_lt.2 hcost_le)⟩
          · have hnd3 : ¬ decide (target < bnbCost M B (k0 + 1) +
                maskCross n M (finsetMask (bnbPref B (k0 + 1)))
                  (finsetMask (bnbRem B (k0 + 1))) +
                maskPairLB n M (finsetMask (bnbRem B (k0 + 1)))) = true :=
              fun h ↦ hgt_lb2 (of_decide_eq_true h)
            rw [ite_eq_right hnd3] at hstep
            by_cases hnone_ge2 : (expected == none) = true ∧
                target ≤ bnbCost M B (k0 + 1) +
                  maskCross n M (finsetMask (bnbPref B (k0 + 1)))
                    (finsetMask (bnbRem B (k0 + 1))) +
                  maskPairLB n M (finsetMask (bnbRem B (k0 + 1)))
            · have hex_none : expected = none := by simpa using hnone_ge2.1
              exact ⟨by omega, fun _ hes _ ↦ by cases hex_none; cases hes⟩
            · have hnd4 : ¬ ((expected == none) &&
                  decide (target ≤ bnbCost M B (k0 + 1) +
                    maskCross n M (finsetMask (bnbPref B (k0 + 1)))
                      (finsetMask (bnbRem B (k0 + 1))) +
                    maskPairLB n M (finsetMask (bnbRem B (k0 + 1))))) = true := by
                intro h; rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact hnone_ge2 h
              rw [ite_eq_right hnd4] at hstep
              have hrev_eq : finsetMask (B.buckets uk0) :: revSeq =
                  ((List.finRange (k0 + 1)).map fun j ↦
                    finsetMask (B.buckets ⟨j.1, by omega⟩)).reverse := by
                dsimp only [revSeq]
                have hm : (List.finRange (k0 + 1)).map
                    (fun j ↦ finsetMask (B.buckets ⟨j.1, by omega⟩)) =
                    ((List.finRange k0).map fun j ↦
                      finsetMask (B.buckets ⟨j.1, by omega⟩)) ++
                    [finsetMask (B.buckets uk0)] := by
                  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using h1)) with
                    hilt | rfl
                  · rw [List.getElem_append_left (by simpa using hilt)]
                    simp [List.getElem_map, List.getElem_finRange]
                  · rw [List.getElem_append_right (by simp)]
                    simp [List.getElem_finRange, uk0]
                rw [hm, List.reverse_append]
                rfl
              rw [hrev_eq] at hstep
              exact ih (k0 + 1) (by omega) (by omega) hstep

/-- Lower-bound soundness of `checkFairBnB`: every bucket order `B` satisfying balanced
half-proportion prefix fairness has `target / 100 ≤ obopDist B.bucketMatrix (scaledMatrix M)`. -/
theorem fair_obopDist_ge_of_checkBnB {n : ℕ} {M : Fin n → Fin n → ℕ}
    (hM : IsNatPairOrder M) {G : Fin 2 → Finset (Fin n)} {target : ℕ}
    {expected : Option (List ℕ)}
    (hc : checkFairBnB M (finsetMask (G 0)) target expected = true)
    {B : BucketOrder n} (hfair : B.HasPrefixFairness G (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2)) :
    (target : ℝ) / 100 ≤ obopDist B.bucketMatrix (scaledMatrix M) := by
  rcases init_bnb_masks M B with ⟨hP0, hR0, hcost0⟩
  have hfuel : B.numBuckets - 0 < n + 1 := Nat.lt_succ_of_le (by simpa using B.numBuckets_le)
  have hstep := fair_bnb_step hM G target expected hfair 0 (n + 1) (Nat.zero_le _) hfuel
  dsimp only at hstep
  rw [hP0, hR0, hcost0, List.finRange_zero, List.map_nil, List.reverse_nil] at hstep
  have hfinal := (hstep hc).1
  rw [obopDist_bucketMatrix_scaledMatrix_eq hM, div_le_div_iff_of_pos_right (by norm_num)]
  exact_mod_cast hfinal

/-- Uniqueness soundness of `checkFairBnB`: when `expected = some expSeq`, every half-proportion
fair bucket order `B` attaining `obopDist ≤ target / 100` has bucket-mask list `expSeq`. -/
theorem fair_unique_of_checkBnB {n : ℕ} {M : Fin n → Fin n → ℕ}
    (hM : IsNatPairOrder M) {G : Fin 2 → Finset (Fin n)} {target : ℕ} {expSeq : List ℕ}
    (hc : checkFairBnB M (finsetMask (G 0)) target (some expSeq) = true)
    {B : BucketOrder n} (hfair : B.HasPrefixFairness G (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2))
    (hle : obopDist B.bucketMatrix (scaledMatrix M) ≤ (target : ℝ) / 100) :
    ((List.finRange B.numBuckets).map fun u ↦ finsetMask (B.buckets u)) = expSeq := by
  rcases init_bnb_masks M B with ⟨hP0, hR0, hcost0⟩
  have hfuel : B.numBuckets - 0 < n + 1 := Nat.lt_succ_of_le (by simpa using B.numBuckets_le)
  have hstep := fair_bnb_step hM G target (some expSeq) hfair 0 (n + 1) (Nat.zero_le _) hfuel
  dsimp only at hstep
  rw [hP0, hR0, hcost0, List.finRange_zero, List.map_nil, List.reverse_nil] at hstep
  rw [obopDist_bucketMatrix_scaledMatrix_eq hM, div_le_div_iff_of_pos_right (by norm_num)] at hle
  have hle_nat : natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) ≤ target := by exact_mod_cast hle
  exact (hstep hc).2 expSeq rfl hle_nat

/-- Recovers equality `B₁ = B₂` from identical bucket-mask lists
`(List.finRange B.numBuckets).map (fun u ↦ finsetMask (B.buckets u))`. -/
theorem BucketOrder.eq_of_finsetMask_map_eq {n : ℕ} {B₁ B₂ : BucketOrder n}
    (h : ((List.finRange B₁.numBuckets).map fun u ↦ finsetMask (B₁.buckets u)) =
         ((List.finRange B₂.numBuckets).map fun u ↦ finsetMask (B₂.buckets u))) :
    B₁ = B₂ := by
  have hnum : B₁.numBuckets = B₂.numBuckets := by
    simpa using congrArg List.length h
  refine BucketOrder.ext hnum fun u hu₁ hu₂ ↦ ?_
  have hget := List.getElem_of_eq h (i := u) (by simp [hu₁])
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk] at hget
  exact finsetMask_eq_of_eq_testBit hget

end

end Papers.arxiv_2511_19345
