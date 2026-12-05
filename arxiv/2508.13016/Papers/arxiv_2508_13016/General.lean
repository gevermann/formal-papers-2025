module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Marchwicki, Błażej Żmija, "Bounded
   ranges of cardinal functions", arXiv:2508.13016, https://arxiv.org/abs/2508.13016. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13016.AchievementTopology

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Set.Infinite

/-!
# General Properties of Cardinal Ranges

This module formalizes the general results from Sections 1 and 2 of Jacek Marchwicki and Błażej
Żmija's *Bounded ranges of cardinal functions* (`arXiv:2508.13016`), inside
`namespace Papers.arxiv_2508_13016`:

1. **Section 1 remarks**: `one_mem_of_mem_RClass`, `singleton_one_mem_FClass`,
   `singleton_one_notMem_IClass`, `singleton_one_notMem_CvClass`, and `singleton_one_mem_CClass`.
2. **Multiplication of families (Section 2)**: `mulFamily_FClass_FClass`,
   `mulFamily_FClass_CClass`, `mulFamily_FClass_CvClass`, `mulFamily_FClass_IClass`, and the open
   problem `ProblemRClassMulClosed`.
3. **Repeated terms and inserting `2` (Section 2)**: `max_ge_four_of_repeated_term`,
   `mem_insert_two_of_mem_FClass`, `mem_insert_two_of_mem_IClass`,
   `mem_insert_two_of_mem_I1Class`, `mem_insert_two_of_mem_CClass`,
   `mem_insert_two_of_mem_CvClass`, and `mem_insert_two_of_mem_JClass`.
4. **Separated double-prepend bound**: `cardinalFun_consSeq_consSeq_le_of_gt`.

## Main declarations

- `Papers.arxiv_2508_13016.one_mem_of_mem_RClass`
- `Papers.arxiv_2508_13016.singleton_one_mem_CClass`
- `Papers.arxiv_2508_13016.singleton_one_notMem_IClass`
- `Papers.arxiv_2508_13016.singleton_one_notMem_CvClass`
- `Papers.arxiv_2508_13016.mulFamily_FClass_FClass`
- `Papers.arxiv_2508_13016.mulFamily_FClass_CClass`
- `Papers.arxiv_2508_13016.mulFamily_FClass_CvClass`
- `Papers.arxiv_2508_13016.mulFamily_FClass_IClass`
- `Papers.arxiv_2508_13016.ProblemRClassMulClosed`
- `Papers.arxiv_2508_13016.max_ge_four_of_repeated_term`
- `Papers.arxiv_2508_13016.mem_insert_two_of_mem_JClass`
- `Papers.arxiv_2508_13016.cardinalFun_consSeq_consSeq_le_of_gt`

## Source correspondence

- `arXiv:2508.13016`, Section 1 (`1 ∈ M`, `{1} ∈ C \ (I ∪ Cv)`), Section 2 (`dolozskonczony`,
  Problem on `R · R = R`, `powtorzonywyraz`, `M ∪ {2} ∈ J`).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Cardinal

namespace Papers.arxiv_2508_13016

/-! ### Section 1 remarks: `1 ∈ M` and `{1} ∈ C \ (I ∪ Cv)` -/

/-- Every set in `RClass` contains `1`. -/
theorem one_mem_of_mem_RClass {M : Set Cardinal} (hM : M ∈ RClass) :
    (1 : Cardinal) ∈ M := by
  simp only [mem_RClass_iff, mem_IClass_iff, mem_CvClass_iff, mem_CClass_iff, mem_FClass_iff]
    at hM
  rcases hM with ⟨x, hx0, hxs, _, rfl⟩ | ⟨x, hx0, hxs, _, rfl⟩ | ⟨x, hx0, hxs, _, rfl⟩ |
    ⟨x, hx0, hxs, _, rfl⟩ <;> exact one_mem_cardinalRange hx0 hxs

/-- `{1}` belongs to `FClass`. -/
theorem singleton_one_mem_FClass : ({1} : Set Cardinal) ∈ FClass := by
  rw [mem_FClass_iff]
  refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, summable_zero, ?_, ?_⟩
  · have : achievementSet (fun _ : ℕ ↦ (0 : ℝ)) = {0} := by
      ext t
      simp only [mem_achievementSet_iff, mem_singleton_iff]
      constructor
      · rintro ⟨ε, rfl⟩; rw [subsum_def]; simp
      · rintro rfl; exact ⟨fun _ ↦ false, subsum_const_false _⟩
    rw [this]
    exact Set.finite_singleton 0
  · ext c
    simp only [mem_cardinalRange_iff, mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨ε, hε⟩ := (mem_achievementSet_iff).mp ht
      have hsub : subsum (fun _ : ℕ ↦ (0 : ℝ)) ε = 0 := by rw [subsum_def]; simp
      rw [← hε, hsub, cardinalFun_zero_eq_one (fun _ ↦ le_rfl) summable_zero]
    · rintro rfl
      exact ⟨0, zero_mem_achievementSet _, cardinalFun_zero_eq_one (fun _ ↦ le_rfl) summable_zero⟩

/-- `{1}` does not belong to `IClass`. -/
theorem singleton_one_notMem_IClass : ({1} : Set Cardinal) ∉ IClass := by
  rw [mem_IClass_iff]
  rintro ⟨x, hx0, hxs, hI, hrng⟩
  rw [isFiniteUnionIntervals_def] at hI
  obtain ⟨s, hs_ne, hs_lt, hA⟩ := hI
  obtain ⟨p, hp⟩ := hs_ne
  have hsub : Set.Icc p.1 p.2 ⊆ achievementSet x := by
    rw [hA]; exact Set.subset_biUnion_of_mem (u := fun q : ℝ × ℝ ↦ Set.Icc q.1 q.2) hp
  have hC := isCantorSet_of_cardinalRange_eq_singleton hxs
    ((Set.Icc_infinite (hs_lt p hp)).mono hsub) hrng
  exact no_Icc_of_isCantorSet hC (hs_lt p hp) hsub

/-- `{1}` does not belong to `CvClass`. -/
theorem singleton_one_notMem_CvClass : ({1} : Set Cardinal) ∉ CvClass := by
  rw [mem_CvClass_iff]
  rintro ⟨x, hx0, hxs, hCv, hrng⟩
  rw [isCantorval_def] at hCv
  obtain ⟨u, hu⟩ := hCv.2.2.2.1
  have hopen : IsOpen (interior (achievementSet x)) := isOpen_interior
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen u hu
  have hsub : Set.Icc (u - r / 2) (u + r / 2) ⊆ achievementSet x := fun t ht ↦
    interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]))
  have hC := isCantorSet_of_cardinalRange_eq_singleton hxs
    ((Set.Icc_infinite (by linarith)).mono hsub) hrng
  exact no_Icc_of_isCantorSet hC (by linarith) hsub

/-- `{1}` belongs to `CClass` (realized by `n ↦ 1 / 3 ^ (n + 1)`). -/
theorem singleton_one_mem_CClass : ({1} : Set Cardinal) ∈ CClass := by
  let x : ℕ → ℝ := fun n ↦ 1 / (3 : ℝ) ^ (n + 1)
  have hx0 : ∀ n, 0 ≤ x n := fun n ↦ by positivity
  have hxs : Summable x := by
    have hs := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
    refine (hs.mul_left (1 / 3)).congr fun n ↦ ?_
    simp [x, pow_succ', mul_comm]
  have htail : ∀ n, tailSum x n < x n := fun n ↦ by
    rw [tailSum_def]
    have hgeom : (∑' k, x (n + k + 1)) = (1 / 2) * x n := by
      have hs : (∑' k, (1 / 3 : ℝ) ^ k) = 3 / 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have heq : (fun k ↦ x (n + k + 1)) = fun k ↦ (x n / 3) * (1 / 3 : ℝ) ^ k := by
        ext k; simp only [x, pow_add, pow_one, one_div_pow]; ring
      rw [heq, tsum_mul_left, hs]
      ring
    rw [hgeom]
    have hxpos : 0 < x n := by positivity
    linarith
  have hinj : Function.Injective (subsum x) := by
    intro ε₁ ε₂ heq
    by_contra hne
    have hne_val : ∃ n : ℕ, ε₁ ⟨n, (hx0 n).lt_of_ne' (by positivity) |>.ne'⟩ ≠
        ε₂ ⟨n, (hx0 n).lt_of_ne' (by positivity) |>.ne'⟩ := by
      by_contra hall
      push Not at hall
      apply hne
      ext ⟨n, hn⟩
      exact hall n
    classical
    let k := Nat.find hne_val
    have hk_lt : ∀ i < k, ε₁ ⟨i, by positivity⟩ = ε₂ ⟨i, by positivity⟩ :=
      fun i hi ↦ not_not.mp (Nat.find_min hne_val hi)
    have hk_ne := Nat.find_spec hne_val
    have hdiff_tail : ∀ (η₁ η₂ : {n : ℕ // x n ≠ 0} → Bool),
        (∀ i < k, ∀ hi, η₁ ⟨i, hi⟩ = η₂ ⟨i, hi⟩) → η₁ ⟨k, by positivity⟩ = true →
        η₂ ⟨k, by positivity⟩ = false → subsum x η₂ < subsum x η₁ := by
      intro η₁ η₂ hagree h1 h2
      let eIdx : {n : ℕ // x n ≠ 0} ≃ ℕ :=
        ⟨fun i ↦ i.1, fun n ↦ ⟨n, by positivity⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      have hsum1 : subsum x η₁ = ∑' n : ℕ, if η₁ ⟨n, by positivity⟩ then x n else 0 := by
        rw [subsum_def, ← eIdx.symm.tsum_eq]; rfl
      have hsum2 : subsum x η₂ = ∑' n : ℕ, if η₂ ⟨n, by positivity⟩ then x n else 0 := by
        rw [subsum_def, ← eIdx.symm.tsum_eq]; rfl
      have hsumm1 : Summable (fun n ↦ if η₁ ⟨n, by positivity⟩ then x n else 0) :=
        hxs.of_nonneg_of_le (fun n ↦ by split_ifs <;> simp [hx0])
          (fun n ↦ by split_ifs <;> simp [hx0])
      have hsumm2 : Summable (fun n ↦ if η₂ ⟨n, by positivity⟩ then x n else 0) :=
        hxs.of_nonneg_of_le (fun n ↦ by split_ifs <;> simp [hx0])
          (fun n ↦ by split_ifs <;> simp [hx0])
      rw [hsum1, hsum2, ← hsumm1.sum_add_tsum_nat_add (k + 1),
        ← hsumm2.sum_add_tsum_nat_add (k + 1)]
      have hpref : ∑ i ∈ Finset.range (k + 1), (if η₁ ⟨i, by positivity⟩ then x i else 0) =
          (∑ i ∈ Finset.range k, (if η₁ ⟨i, by positivity⟩ then x i else 0)) + x k := by
        rw [Finset.sum_range_succ, h1]; simp
      have hpref2 : ∑ i ∈ Finset.range (k + 1), (if η₂ ⟨i, by positivity⟩ then x i else 0) =
          (∑ i ∈ Finset.range k, (if η₁ ⟨i, by positivity⟩ then x i else 0)) := by
        rw [Finset.sum_range_succ, h2]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hagree i (Finset.mem_range.mp hi) (by positivity)]
      have htail_le : ∑' m, (if η₂ ⟨m + (k + 1), by positivity⟩ then x (m + (k + 1)) else 0) ≤
          tailSum x k := by
        rw [tailSum_def]
        refine (summable_nat_add_iff (k + 1) |>.mpr hsumm2).tsum_le_tsum (fun m ↦ ?_)
          (summable_nat_add_iff (k + 1) |>.mpr hxs) |>.trans_eq ?_
        · split_ifs <;> simp [hx0]
        · exact tsum_congr fun m ↦ by ring_nf
      have htail_nonneg : 0 ≤ ∑' m, (if η₁ ⟨m + (k + 1), by positivity⟩ then
          x (m + (k + 1)) else 0) := tsum_nonneg fun m ↦ by split_ifs <;> simp [hx0]
      linarith [htail k]
    cases h1 : ε₁ ⟨k, by positivity⟩ <;> cases h2 : ε₂ ⟨k, by positivity⟩
    · exact hk_ne (h1.trans h2.symm)
    · exact (hdiff_tail ε₂ ε₁ (fun i hi _ ↦ (hk_lt i hi).symm) h2 h1).ne heq
    · exact (hdiff_tail ε₁ ε₂ (fun i hi _ ↦ hk_lt i hi) h1 h2).ne heq.symm
    · exact hk_ne (h1.trans h2.symm)
  have hrng : cardinalRange x = {1} := by
    ext c
    simp only [mem_cardinalRange_iff, mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨ε, rfl⟩ := (mem_achievementSet_iff).mp ht
      rw [cardinalFun_def, Cardinal.eq_one_iff_unique]
      exact ⟨⟨fun ⟨ε₁, h1⟩ ⟨ε₂, h2⟩ ↦ Subtype.ext (hinj (h1.trans h2.symm))⟩, ⟨ε, rfl⟩⟩
    · rintro rfl
      exact ⟨0, zero_mem_achievementSet x, cardinalFun_zero_eq_one hx0 hxs⟩
  have hinfA : (achievementSet x).Infinite := by
    have : Infinite {n : ℕ // x n ≠ 0} :=
      Infinite.of_injective (fun n ↦ ⟨n, by positivity⟩) fun _ _ h ↦ congrArg Subtype.val h
    rw [achievementSet_def]
    exact Set.infinite_range_of_injective hinj
  rw [mem_CClass_iff]
  exact ⟨x, hx0, hxs, isCantorSet_of_cardinalRange_eq_singleton hxs hinfA hrng, hrng⟩

/-! ### Multiplication by `FClass` -/

private lemma exists_nonzero_fin_of_finite_achievementSet {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n)
    (hxs : Summable x) (hfin : (achievementSet x).Finite) :
    ∃ (k : ℕ) (v : Fin k → ℝ),
      (∀ i, 0 < v i) ∧ cardinalRange (extendFin v) = cardinalRange x := by
  classical
  have hfin_supp : {n : ℕ | x n ≠ 0}.Finite := by
    by_contra hinf
    obtain ⟨y, hy_pos, _, _, hyA, _⟩ := exists_antitone_pos_rearrangement hx0 hxs hinf
    let s : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.range k, y n
    have hs_strict : StrictMono s := strictMono_nat_of_lt_succ fun k ↦ by
      simp only [s, Finset.sum_range_succ, lt_add_iff_pos_right]
      exact hy_pos k
    have hs_mem : ∀ k, s k ∈ achievementSet y := fun k ↦ by
      rw [mem_achievementSet_iff]
      refine ⟨fun i ↦ decide (i.1 < k), ?_⟩
      rw [subsum_def]
      have h1 : (∑' i : {n : ℕ // y n ≠ 0}, if decide (i.1 < k) then y i.1 else 0) =
          ∑' n : ℕ, if n < k then y n else 0 := by
        have hsub : (∑' i : {n : ℕ // y n ≠ 0}, if decide (i.1 < k) then y i.1 else 0) =
            ∑' n : ℕ, if n < k ∧ y n ≠ 0 then y n else 0 := by
          rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | y n ≠ 0})]
          · refine tsum_congr fun i ↦ ?_
            by_cases hi : i.1 < k <;> simp [hi, i.2]
          · intro n hn
            simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hn
            exact hn.1.2
        rw [hsub]
        refine tsum_congr fun n ↦ ?_
        simp [(hy_pos n).ne']
      rw [h1]
      exact (tsum_eq_sum (s := Finset.range k) fun n hn ↦ by
        simp only [Finset.mem_range, not_lt] at hn; simp [not_lt.mpr hn]).trans
        (Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn])
    have hinf_y : (achievementSet y).Infinite :=
      (Set.infinite_range_of_injective hs_strict.injective).mono (Set.range_subset_iff.mpr hs_mem)
    rw [hyA] at hinf_y
    exact hinf_y hfin
  let F : Finset ℕ := hfin_supp.toFinset
  let eF : Fin F.card ≃ F := F.equivFin.symm
  let v : Fin F.card → ℝ := fun i ↦ x (eF i).1
  have hv_pos : ∀ i, 0 < v i := fun i ↦ by
    have hmem : (eF i).1 ∈ {n : ℕ | x n ≠ 0} := hfin_supp.mem_toFinset.mp (eF i).2
    exact lt_of_le_of_ne (hx0 _) (Ne.symm hmem)
  let eIdx : {n : ℕ // extendFin v n ≠ 0} ≃ {n : ℕ // x n ≠ 0} :=
    { toFun := fun ⟨n, hn⟩ ↦
        ⟨(eF ⟨n, by by_contra hge; exact hn (extendFin_ge v (not_lt.mp hge))⟩).1,
          hfin_supp.mem_toFinset.mp (eF _).2⟩
      invFun := fun ⟨n, hn⟩ ↦
        ⟨(F.equivFin ⟨n, hfin_supp.mem_toFinset.mpr hn⟩).1, by
          simp only [ne_eq]
          have hlt : (F.equivFin ⟨n, hfin_supp.mem_toFinset.mpr hn⟩).1 < F.card :=
            (F.equivFin ⟨n, hfin_supp.mem_toFinset.mpr hn⟩).2
          rw [extendFin_lt v hlt]
          have : eF (F.equivFin ⟨n, hfin_supp.mem_toFinset.mpr hn⟩) =
              ⟨n, hfin_supp.mem_toFinset.mpr hn⟩ := F.equivFin.symm_apply_apply _
          change x (eF _).1 ≠ 0
          rw [this]
          exact hn⟩
      left_inv := fun ⟨n, hn⟩ ↦ by
        ext1
        have hlt : n < F.card := by by_contra hge; exact hn (extendFin_ge v (not_lt.mp hge))
        exact congrArg Fin.val (F.equivFin.apply_symm_apply ⟨n, hlt⟩)
      right_inv := fun ⟨n, hn⟩ ↦ by
        ext1
        change (eF ⟨(F.equivFin ⟨n, hfin_supp.mem_toFinset.mpr hn⟩).1, _⟩).1 = n
        rw [Fin.eta]
        exact congrArg Subtype.val
          (F.equivFin.symm_apply_apply ⟨n, hfin_supp.mem_toFinset.mpr hn⟩) }
  refine ⟨F.card, v, hv_pos, cardinalRange_rearrange eIdx fun ⟨n, hn⟩ ↦ ?_⟩
  have hlt : n < F.card := by by_contra hge; exact hn (extendFin_ge v (not_lt.mp hge))
  rw [extendFin_lt v hlt]
  rfl

private lemma min_gap_finite_set (S : Finset ℝ) (hS : 2 ≤ S.card) :
    ∃ δ > 0, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ |a - b| := by
  classical
  let diffs : Finset ℝ :=
    ((S.product S).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ |p.1 - p.2|
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hS)
  have hne : diffs.Nonempty := ⟨|a - b|, Finset.mem_image.mpr
    ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩⟩
  refine ⟨diffs.min' hne, ?_, fun u hu v hv huv ↦ Finset.min'_le diffs _ (Finset.mem_image.mpr
    ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩, rfl⟩)⟩
  obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp (Finset.min'_mem diffs hne)
  have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  rw [← hp_eq]
  exact abs_pos.mpr (sub_ne_zero.mpr hp_ne)

private lemma mulFamily_FClass_aux {A B : Set Cardinal} (hB : B ∈ FClass)
    {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n) (hxs : Summable x) (hxR : cardinalRange x = A) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (a : ℝ), (∀ i, 0 < w i) ∧ 0 < a ∧
      (∀ t₁ ∈ achievementSet (extendFin (fun i ↦ a * w i)),
        ∀ t₂ ∈ achievementSet (extendFin (fun i ↦ a * w i)),
        t₁ ≠ t₂ → ∑' n, x n < |t₁ - t₂|) ∧
      cardinalRange (prependFin (fun i ↦ a * w i) x) = mulSet B A ∧
      achievementSet (prependFin (fun i ↦ a * w i) x) =
        ⋃ σ ∈ achievementSet (extendFin (fun i ↦ a * w i)), (σ + ·) '' achievementSet x := by
  classical
  rw [mem_FClass_iff] at hB
  obtain ⟨y, hy0, hys, hyfin, hyR⟩ := hB
  obtain ⟨k, w, hw_pos, hwR⟩ := exists_nonzero_fin_of_finite_achievementSet hy0 hys hyfin
  have hfin_w : (achievementSet (extendFin w)).Finite := finite_achievementSet_extendFin w
  let S_w : Finset ℝ := hfin_w.toFinset
  have hS_nonneg : 0 ≤ ∑' n, x n := tsum_nonneg hx0
  have hex_a : ∃ a > (0 : ℝ), ∀ t₁ ∈ S_w, ∀ t₂ ∈ S_w, t₁ ≠ t₂ → ∑' n, x n < a * |t₁ - t₂| := by
    by_cases hcard : 2 ≤ S_w.card
    · obtain ⟨δ, hδ, hgap⟩ := min_gap_finite_set S_w hcard
      refine ⟨(∑' n, x n + 1) / δ + 1, by positivity, fun t₁ ht₁ t₂ ht₂ hne ↦ ?_⟩
      have h1 : δ ≤ |t₁ - t₂| := hgap t₁ ht₁ t₂ ht₂ hne
      have ha_pos : (∑' n, x n + 1) / δ < (∑' n, x n + 1) / δ + 1 := lt_add_one _
      calc
        ∑' n, x n < ∑' n, x n + 1 := lt_add_one _
        _ = ((∑' n, x n + 1) / δ) * δ := by field_simp
        _ ≤ ((∑' n, x n + 1) / δ + 1) * |t₁ - t₂| := by gcongr
    · refine ⟨1, zero_lt_one, fun t₁ ht₁ t₂ ht₂ hne ↦ ?_⟩
      exfalso
      have hlt : S_w.card ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hcard)
      exact hne (Finset.card_le_one.mp hlt t₁ ht₁ t₂ ht₂)
  obtain ⟨a, ha_pos, ha_gap⟩ := hex_a
  let av : Fin k → ℝ := fun i ↦ a * w i
  have hav_pos : ∀ i, 0 < av i := fun i ↦ mul_pos ha_pos (hw_pos i)
  have hA_smul : achievementSet (extendFin av) = (a * ·) '' achievementSet (extendFin w) := by
    have heq : extendFin av = fun n ↦ a * extendFin w n := by
      ext n
      by_cases hn : n < k
      · simp [av, hn]
      · rw [extendFin_ge _ (not_lt.mp hn), extendFin_ge _ (not_lt.mp hn), mul_zero]
    rw [heq, achievementSet_smul ha_pos.ne']
  have hsep : ∀ t₁ ∈ achievementSet (extendFin av), ∀ t₂ ∈ achievementSet (extendFin av),
      t₁ ≠ t₂ → ∑' n, x n < |t₁ - t₂| := by
    rw [hA_smul]
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne
    have hsne : s₁ ≠ s₂ := fun h ↦ hne (by rw [h])
    have hmul : |a * s₁ - a * s₂| = a * |s₁ - s₂| := by
      rw [← mul_sub, abs_mul, abs_of_pos ha_pos]
    rw [hmul]
    exact ha_gap s₁ (hfin_w.mem_toFinset.mpr hs₁) s₂ (hfin_w.mem_toFinset.mpr hs₂) hsne
  have hcard_prepend : ∀ σ ∈ achievementSet (extendFin av), ∀ t ∈ achievementSet x,
      cardinalFun (prependFin av x) (σ + t) =
        cardinalFun (extendFin av) σ * cardinalFun x t := by
    intro σ hσ t ht
    rw [cardinalFun_prependFin (fun i ↦ (hav_pos i).ne') hxs (σ + t)]
    have heq_sum : (∑ ε : Fin k → Bool,
        cardinalFun x (σ + t - ∑ i : Fin k, if ε i then av i else 0)) =
        ∑ ε : Fin k → Bool,
          if (∑ i : Fin k, if ε i then av i else 0) = σ then cardinalFun x t else 0 := by
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      let τ := ∑ i : Fin k, if ε i then av i else 0
      have hτ_mem : τ ∈ achievementSet (extendFin av) := by
        rw [achievementSet_extendFin (fun i ↦ (hav_pos i).ne')]
        exact ⟨ε, rfl⟩
      by_cases hτσ : τ = σ
      · simp [τ, hτσ]
      · have hτσ' : (∑ i : Fin k, if ε i then av i else 0) ≠ σ := hτσ
        simp only [hτσ', ↓reduceIte]
        refine cardinalFun_eq_zero_of_notMem fun hmem ↦ ?_
        have hsub_range := achievementSet_subset_Icc hx0 hxs hmem
        have ht_range := achievementSet_subset_Icc hx0 hxs ht
        have hgap_st := hsep τ hτ_mem σ hσ hτσ
        have hle : |σ - τ| ≤ ∑' n, x n := by
          rw [abs_le]
          constructor <;> linarith [hsub_range.1, hsub_range.2, ht_range.1, ht_range.2]
        rw [abs_sub_comm] at hgap_st
        linarith
    rw [heq_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      cardinalFun_extendFin (fun i ↦ (hav_pos i).ne') σ]
    congr 1
    rw [Cardinal.mk_fintype, Fintype.card_subtype]
  have hA_prepend : achievementSet (prependFin av x) =
      ⋃ σ ∈ achievementSet (extendFin av), (σ + ·) '' achievementSet x := by
    rw [achievementSet_prependFin (fun i ↦ (hav_pos i).ne') hxs]
    ext y
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨ε, t, ht, rfl⟩
      refine ⟨∑ i : Fin k, if ε i then av i else 0, ?_, t, ht, rfl⟩
      rw [achievementSet_extendFin (fun i ↦ (hav_pos i).ne')]
      exact ⟨ε, rfl⟩
    · rintro ⟨σ, hσ, t, ht, rfl⟩
      rw [achievementSet_extendFin (fun i ↦ (hav_pos i).ne')] at hσ
      obtain ⟨ε, rfl⟩ := hσ
      exact ⟨ε, t, ht, rfl⟩
  have hR_av : cardinalRange (extendFin av) = B := by
    have heq : extendFin av = fun n ↦ a * extendFin w n := by
      ext n
      by_cases hn : n < k
      · simp [av, hn]
      · rw [extendFin_ge _ (not_lt.mp hn), extendFin_ge _ (not_lt.mp hn), mul_zero]
    rw [heq, cardinalRange_smul ha_pos.ne', hwR, hyR]
  refine ⟨k, w, a, hw_pos, ha_pos, hsep, ?_, hA_prepend⟩
  ext c
  change c ∈ cardinalRange (prependFin av x) ↔ c ∈ mulSet B A
  simp only [mem_cardinalRange_iff, hA_prepend, Set.mem_iUnion, Set.mem_image, mem_mulSet_iff]
  constructor
  · rintro ⟨y, ⟨σ, hσ, t, ht, rfl⟩, rfl⟩
    rw [hcard_prepend σ hσ t ht]
    refine ⟨cardinalFun (extendFin av) σ, ?_, cardinalFun x t, ?_, rfl⟩
    · rw [← hR_av]; exact mem_cardinalRange_iff.mpr ⟨σ, hσ, rfl⟩
    · rw [← hxR]; exact mem_cardinalRange_iff.mpr ⟨t, ht, rfl⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, rfl⟩
    rw [← hR_av, mem_cardinalRange_iff] at hc₁
    rw [← hxR, mem_cardinalRange_iff] at hc₂
    obtain ⟨σ, hσ, rfl⟩ := hc₁
    obtain ⟨t, ht, rfl⟩ := hc₂
    exact ⟨σ + t, ⟨σ, hσ, t, ht, rfl⟩, hcard_prepend σ hσ t ht⟩

private lemma mulFamily_FClass_right_subset {F : Set (Set Cardinal)} :
    F ⊆ mulFamily FClass F := fun A hA ↦ by
  rw [mem_mulFamily_iff]
  exact ⟨{1}, singleton_one_mem_FClass, A, hA, (singleton_one_mulSet A).symm⟩

/-- `FClass · FClass = FClass`. -/
theorem mulFamily_FClass_FClass : mulFamily FClass FClass = FClass := by
  refine subset_antisymm ?_ mulFamily_FClass_right_subset
  intro M hM
  rw [mem_mulFamily_iff] at hM
  obtain ⟨B, hB, A, hA, rfl⟩ := hM
  rw [mem_FClass_iff] at hA ⊢
  obtain ⟨x, hx0, hxs, hxfin, hxR⟩ := hA
  obtain ⟨k, w, a, hw_pos, ha_pos, _, hR, hA_eq⟩ := mulFamily_FClass_aux hB hx0 hxs hxR
  let av : Fin k → ℝ := fun i ↦ a * w i
  refine ⟨prependFin av x, fun n ↦ by
    by_cases hn : n < k
    · simp only [prependFin_lt _ _ hn]; exact (mul_pos ha_pos (hw_pos _)).le
    · simp only [prependFin_ge _ _ (not_lt.mp hn)]; exact hx0 _,
    summable_prependFin av hxs, ?_, hR⟩
  rw [hA_eq]
  exact (finite_achievementSet_extendFin av).biUnion fun _ _ ↦ hxfin.image _

/-- `FClass · CClass = CClass`. -/
theorem mulFamily_FClass_CClass : mulFamily FClass CClass = CClass := by
  refine subset_antisymm ?_ mulFamily_FClass_right_subset
  intro M hM
  rw [mem_mulFamily_iff] at hM
  obtain ⟨B, hB, A, hA, rfl⟩ := hM
  rw [mem_CClass_iff] at hA ⊢
  obtain ⟨x, hx0, hxs, hxC, hxR⟩ := hA
  obtain ⟨k, w, a, hw_pos, ha_pos, _, hR, hA_eq⟩ := mulFamily_FClass_aux hB hx0 hxs hxR
  let av : Fin k → ℝ := fun i ↦ a * w i
  have hfin_av : (achievementSet (extendFin av)).Finite := finite_achievementSet_extendFin av
  have hne_av : hfin_av.toFinset.Nonempty :=
    ⟨0, hfin_av.mem_toFinset.mpr (zero_mem_achievementSet _)⟩
  refine ⟨prependFin av x, fun n ↦ by
    by_cases hn : n < k
    · simp only [prependFin_lt _ _ hn]; exact (mul_pos ha_pos (hw_pos _)).le
    · simp only [prependFin_ge _ _ (not_lt.mp hn)]; exact hx0 _,
    summable_prependFin av hxs, ?_, hR⟩
  rw [hA_eq]
  have hbi_eq : (⋃ σ ∈ achievementSet (extendFin av), (σ + ·) '' achievementSet x) =
      ⋃ σ ∈ hfin_av.toFinset, (σ + ·) '' achievementSet x := by
    ext t; simp [hfin_av.mem_toFinset]
  rw [hbi_eq]
  exact isCantorSet_iUnion_translate hxC hfin_av.toFinset hne_av

/-- `FClass · CvClass = CvClass`. -/
theorem mulFamily_FClass_CvClass : mulFamily FClass CvClass = CvClass := by
  refine subset_antisymm ?_ mulFamily_FClass_right_subset
  intro M hM
  rw [mem_mulFamily_iff] at hM
  obtain ⟨B, hB, A, hA, rfl⟩ := hM
  rw [mem_CvClass_iff] at hA ⊢
  obtain ⟨x, hx0, hxs, hxCv, hxR⟩ := hA
  obtain ⟨k, w, a, hw_pos, ha_pos, hsep, hR, hA_eq⟩ := mulFamily_FClass_aux hB hx0 hxs hxR
  let av : Fin k → ℝ := fun i ↦ a * w i
  have hfin_av : (achievementSet (extendFin av)).Finite := finite_achievementSet_extendFin av
  have hne_av : hfin_av.toFinset.Nonempty :=
    ⟨0, hfin_av.mem_toFinset.mpr (zero_mem_achievementSet _)⟩
  refine ⟨prependFin av x, fun n ↦ by
    by_cases hn : n < k
    · simp only [prependFin_lt _ _ hn]; exact (mul_pos ha_pos (hw_pos _)).le
    · simp only [prependFin_ge _ _ (not_lt.mp hn)]; exact hx0 _,
    summable_prependFin av hxs, ?_, hR⟩
  rw [hA_eq]
  have hbi_eq : (⋃ σ ∈ achievementSet (extendFin av), (σ + ·) '' achievementSet x) =
      ⋃ σ ∈ hfin_av.toFinset, (σ + ·) '' achievementSet x := by
    ext t; simp [hfin_av.mem_toFinset]
  rw [hbi_eq]
  refine isCantorval_iUnion_separated_translate hxCv (achievementSet_subset_Icc hx0 hxs)
    hfin_av.toFinset hne_av fun f₁ hf₁ f₂ hf₂ hlt ↦ ?_
  have hf₁' := hfin_av.mem_toFinset.mp hf₁
  have hf₂' := hfin_av.mem_toFinset.mp hf₂
  have hgap := hsep f₁ hf₁' f₂ hf₂' hlt.ne
  rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hgap
  linarith

/-- `FClass · IClass = IClass`. -/
theorem mulFamily_FClass_IClass : mulFamily FClass IClass = IClass := by
  refine subset_antisymm ?_ mulFamily_FClass_right_subset
  intro M hM
  rw [mem_mulFamily_iff] at hM
  obtain ⟨B, hB, A, hA, rfl⟩ := hM
  rw [mem_IClass_iff] at hA ⊢
  obtain ⟨x, hx0, hxs, hI, hxR⟩ := hA
  rw [isFiniteUnionIntervals_def] at hI
  obtain ⟨s, hs_ne, hs_lt, hs_eq⟩ := hI
  obtain ⟨k, w, a, hw_pos, ha_pos, _, hR, hA_eq⟩ := mulFamily_FClass_aux hB hx0 hxs hxR
  let av : Fin k → ℝ := fun i ↦ a * w i
  have hfin_av : (achievementSet (extendFin av)).Finite := finite_achievementSet_extendFin av
  let S_av : Finset ℝ := hfin_av.toFinset
  let prodS : Finset (ℝ × ℝ) := (S_av ×ˢ s).image fun p ↦ (p.1 + p.2.1, p.1 + p.2.2)
  refine ⟨prependFin av x, fun n ↦ by
    by_cases hn : n < k
    · simp only [prependFin_lt _ _ hn]; exact (mul_pos ha_pos (hw_pos _)).le
    · simp only [prependFin_ge _ _ (not_lt.mp hn)]; exact hx0 _,
    summable_prependFin av hxs, ?_, hR⟩
  rw [isFiniteUnionIntervals_def]
  refine ⟨prodS, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hs_ne
    exact ⟨(0 + p.1, 0 + p.2), Finset.mem_image.mpr ⟨(0, p), Finset.mem_product.mpr
      ⟨hfin_av.mem_toFinset.mpr (zero_mem_achievementSet _), hp⟩, rfl⟩⟩
  · intro q hq
    obtain ⟨⟨σ, p⟩, hmem, rfl⟩ := Finset.mem_image.mp hq
    have hp_mem := (Finset.mem_product.mp hmem).2
    linarith [hs_lt p hp_mem]
  · rw [hA_eq, hs_eq]
    ext t
    simp only [prodS, S_av, Set.mem_iUnion, Set.mem_image, Finset.mem_image, Finset.mem_product,
      hfin_av.mem_toFinset, Set.mem_Icc]
    constructor
    · rintro ⟨σ, hσ, y, ⟨p, hp, hy⟩, rfl⟩
      exact ⟨(σ + p.1, σ + p.2), ⟨(σ, p), ⟨hσ, hp⟩, rfl⟩,
        ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    · rintro ⟨q, ⟨⟨σ, p⟩, ⟨hσ, hp⟩, rfl⟩, ht⟩
      exact ⟨σ, hσ, t - σ, ⟨p, hp, by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩

/-- Whether `RClass` is closed under elementwise set-family multiplication. -/
def ProblemRClassMulClosed : Prop :=
  mulFamily RClass RClass = RClass

/-! ### Repeated terms -/

/-- If `achievementSet x` is neither a Cantor set nor finite, and `x k = x (k + 1)` for some `k`,
then `cardinalRange x` contains a cardinal at least `4`. -/
theorem max_ge_four_of_repeated_term {x : ℕ → ℝ} (hx : IsPositiveAntitone x)
    (hnotC : ¬ IsCantorSet (achievementSet x)) (hnotF : ¬ (achievementSet x).Finite)
    {k : ℕ} (hk : x k = x (k + 1)) :
    ∃ c ∈ cardinalRange x, (4 : Cardinal) ≤ c := by
  let y := tailSeq (k + 2) x
  have hy0 : ∀ n, 0 ≤ y n := fun n ↦ by simp only [y, tailSeq_apply]; exact hx.nonneg _
  have hys : Summable y := summable_tailSeq hx.summable
  let v : Fin (k + 2) → ℝ := fun i ↦ x i.1
  have hv_ne : ∀ i, v i ≠ 0 := fun i ↦ hx.ne_zero i.1
  have hpx : prependFin v y = x := by
    ext n
    by_cases hn : n < k + 2
    · simp [prependFin_lt, v, hn]
    · rw [prependFin_ge _ _ (not_lt.mp hn)]
      simp only [y, tailSeq_apply]
      congr 1; omega
  have hnotF_y : ¬ (achievementSet y).Finite := by
    intro hfin
    rw [← hpx, achievementSet_prependFin hv_ne hys] at hnotF
    exact hnotF (Set.finite_iUnion fun _ ↦ hfin.image _)
  have hnotC_y : ¬ IsCantorSet (achievementSet y) := by
    intro hCy
    let S_v : Finset ℝ := (Finset.univ : Finset (Fin (k + 2) → Bool)).image
      fun ε ↦ ∑ i : Fin (k + 2), if ε i then v i else 0
    have hA_eq : achievementSet x = ⋃ σ ∈ S_v, (σ + ·) '' achievementSet y := by
      rw [← hpx, achievementSet_prependFin hv_ne hys]
      ext t
      simp only [S_v, Set.mem_iUnion, Set.mem_image, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨ε, s, hs, rfl⟩
        exact ⟨_, ⟨ε, rfl⟩, s, hs, rfl⟩
      · rintro ⟨σ, ⟨ε, rfl⟩, s, hs, rfl⟩
        exact ⟨ε, s, hs, rfl⟩
    rw [hA_eq] at hnotC
    exact hnotC
      (isCantorSet_iUnion_translate hCy S_v (Finset.image_nonempty.mpr Finset.univ_nonempty))
  have hex_ge2 : ∃ t₀ ∈ achievementSet y, (2 : Cardinal) ≤ cardinalFun y t₀ := by
    by_contra hlt2
    push Not at hlt2
    have hrng_y : cardinalRange y = {1} := by
      ext c
      simp only [mem_cardinalRange_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have h1 : 1 ≤ cardinalFun y t := one_le_cardinalFun_of_mem ht
        have hlt : cardinalFun y t < 2 := hlt2 t ht
        have h2_lt : (2 : Cardinal) < ℵ₀ := by simp
        obtain ⟨n, _, hn_eq⟩ | hinf | hcont := cardinalFun_mem_range_values hys ht
        · have hle1 : cardinalFun y t ≤ 1 := by
            rw [hn_eq]
            have hn2 : n < 2 := by exact_mod_cast (hn_eq ▸ hlt)
            exact_mod_cast Nat.le_of_lt_succ hn2
          exact le_antisymm hle1 h1
        · exact absurd (hinf ▸ hlt) (not_lt_of_ge h2_lt.le)
        · exact absurd (hcont ▸ hlt)
            (not_lt_of_ge (h2_lt.trans Cardinal.aleph0_lt_continuum).le)
      · rintro rfl
        exact ⟨0, zero_mem_achievementSet y, cardinalFun_zero_eq_one hy0 hys⟩
    exact hnotC_y
      (isCantorSet_of_cardinalRange_eq_singleton hys (Set.not_finite.mp hnotF_y) hrng_y)
  obtain ⟨t₀, ht₀, ht₀_ge2⟩ := hex_ge2
  refine ⟨cardinalFun x (x k + t₀), mem_cardinalRange_iff.mpr ⟨x k + t₀, ?_, rfl⟩, ?_⟩
  · nth_rw 1 [← hpx]
    rw [achievementSet_prependFin hv_ne hys, Set.mem_iUnion]
    let ε₁ : Fin (k + 2) → Bool := fun i ↦ decide (i.1 = k)
    refine ⟨ε₁, t₀, ht₀, ?_⟩
    simp only [ε₁]
    rw [Finset.sum_eq_single ⟨k, by omega⟩]
    · simp [v]
    · intro b _ hb
      have hb' : b.1 ≠ k := fun h ↦ hb (Fin.ext h)
      simp [hb']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · nth_rw 1 [← hpx]
    rw [cardinalFun_prependFin hv_ne hys (x k + t₀)]
    let ε₁ : Fin (k + 2) → Bool := fun i ↦ decide (i.1 = k)
    let ε₂ : Fin (k + 2) → Bool := fun i ↦ decide (i.1 = k + 1)
    have hne12 : ε₁ ≠ ε₂ := fun h ↦ by
      have h0 := congrFun h ⟨k, by omega⟩
      simp [ε₁, ε₂] at h0
    have hsum1 : (∑ i : Fin (k + 2), if ε₁ i then v i else 0) = x k := by
      rw [Finset.sum_eq_single ⟨k, by omega⟩]
      · simp [ε₁, v]
      · intro b _ hb
        have hb' : b.1 ≠ k := fun h ↦ hb (Fin.ext h)
        simp [ε₁, hb']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hsum2 : (∑ i : Fin (k + 2), if ε₂ i then v i else 0) = x k := by
      rw [Finset.sum_eq_single ⟨k + 1, by omega⟩]
      · simp [ε₂, v, hk]
      · intro b _ hb
        have hb' : b.1 ≠ k + 1 := fun h ↦ hb (Fin.ext h)
        simp [ε₂, hb']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hsum_le : (∑ ε ∈ ({ε₁, ε₂} : Finset (Fin (k + 2) → Bool)),
        cardinalFun y (x k + t₀ - ∑ i : Fin (k + 2), if ε i then v i else 0)) ≤
        ∑ ε : Fin (k + 2) → Bool,
          cardinalFun y (x k + t₀ - ∑ i : Fin (k + 2), if ε i then v i else 0) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le
    rw [Finset.sum_pair hne12, hsum1, hsum2, add_sub_cancel_left] at hsum_le
    calc
      (4 : Cardinal) = 2 + 2 := by norm_num
      _ ≤ cardinalFun y t₀ + cardinalFun y t₀ := add_le_add ht₀_ge2 ht₀_ge2
      _ ≤ _ := hsum_le

/-! ### Inserting `2` into any range class -/

private lemma cardinalRange_consSeq_tsum {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n) (hxs : Summable x)
    (hS : 0 < ∑' n, x n) :
    cardinalRange (consSeq (∑' n, x n) x) = cardinalRange x ∪ {2} := by
  let S := ∑' n, x n
  ext c
  simp only [mem_cardinalRange_iff, Set.mem_union, Set.mem_singleton_iff]
  have hA : achievementSet (consSeq S x) = achievementSet x ∪ (S + ·) '' achievementSet x :=
    achievementSet_consSeq hS.ne' hxs
  have hcf : ∀ t, cardinalFun (consSeq S x) t = cardinalFun x t + cardinalFun x (t - S) :=
    cardinalFun_consSeq hS.ne' hxs
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hcf t]
    rcases lt_trichotomy t S with hlt | rfl | hgt
    · have h0 : cardinalFun x (t - S) = 0 := cardinalFun_eq_zero_of_notMem fun hm ↦ by
        have := (achievementSet_subset_Icc hx0 hxs hm).1
        linarith
      rw [h0, add_zero]
      left
      rw [hA] at ht
      rcases ht with ht1 | ⟨u, hu, rfl⟩
      · exact ⟨t, ht1, rfl⟩
      · exfalso; linarith [(achievementSet_subset_Icc hx0 hxs hu).1]
    · right
      rw [sub_self, cardinalFun_tsum_eq_one hx0 hxs, cardinalFun_zero_eq_one hx0 hxs]
      norm_num
    · have h0 : cardinalFun x t = 0 := cardinalFun_eq_zero_of_notMem fun hm ↦ by
        have := (achievementSet_subset_Icc hx0 hxs hm).2
        linarith
      rw [h0, zero_add]
      left
      rw [hA] at ht
      rcases ht with ht1 | ⟨u, hu, rfl⟩
      · exfalso; linarith [(achievementSet_subset_Icc hx0 hxs ht1).2]
      · refine ⟨u, hu, ?_⟩
        simp [add_sub_cancel_left]
  · rintro (⟨t, ht, rfl⟩ | rfl)
    · rcases eq_or_lt_of_le (achievementSet_subset_Icc hx0 hxs ht).2 with rfl | ht_lt
      · refine ⟨2 * S, ?_, ?_⟩
        · rw [hA]; right; exact ⟨S, ht, by ring⟩
        · have h0 : cardinalFun x (2 * S) = 0 := cardinalFun_eq_zero_of_notMem fun hm ↦ by
            have := (achievementSet_subset_Icc hx0 hxs hm).2
            linarith
          rw [hcf, h0, zero_add, show 2 * S - S = S by ring]
      · refine ⟨t, ?_, ?_⟩
        · rw [hA]; exact Or.inl ht
        · have h0 : cardinalFun x (t - S) = 0 := cardinalFun_eq_zero_of_notMem fun hm ↦ by
            have := (achievementSet_subset_Icc hx0 hxs hm).1
            linarith
          rw [hcf, h0, add_zero]
    · refine ⟨S, ?_, ?_⟩
      · rw [hA]; exact Or.inl (tsum_mem_achievementSet x)
      · rw [hcf, sub_self, cardinalFun_tsum_eq_one hx0 hxs, cardinalFun_zero_eq_one hx0 hxs]
        norm_num

/-- `FClass` is closed under inserting `2`. -/
theorem mem_insert_two_of_mem_FClass {M : Set Cardinal} (hM : M ∈ FClass) :
    M ∪ {2} ∈ FClass := by
  by_cases h2 : (2 : Cardinal) ∈ M
  · rwa [Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr h2)]
  rw [mem_FClass_iff] at hM ⊢
  obtain ⟨x, hx0, hxs, hxfin, rfl⟩ := hM
  by_cases hS : 0 < ∑' n, x n
  · refine ⟨consSeq (∑' n, x n) x, fun n ↦ ?_, summable_consSeq_iff.mpr hxs, ?_,
      cardinalRange_consSeq_tsum hx0 hxs hS⟩
    · cases n with
      | zero => simp [hS.le]
      | succ k => simp [hx0 k]
    · rw [achievementSet_consSeq hS.ne' hxs]
      exact hxfin.union (hxfin.image _)
  · have hxzero : ∀ n, x n = 0 := fun n ↦ by
      by_contra hn
      have hpos : 0 < x n := lt_of_le_of_ne (hx0 n) (Ne.symm hn)
      have hle : x n ≤ ∑' k, x k := hxs.le_tsum n fun k _ ↦ hx0 k
      linarith
    have hR1 : cardinalRange x = {1} := by
      ext c
      simp only [mem_cardinalRange_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨ε, rfl⟩ := (mem_achievementSet_iff).mp ht
        have hsub0 : subsum x ε = 0 := by rw [subsum_def]; simp [hxzero]
        rw [hsub0, cardinalFun_zero_eq_one hx0 hxs]
      · rintro rfl
        exact ⟨0, zero_mem_achievementSet x, cardinalFun_zero_eq_one hx0 hxs⟩
    rw [hR1]
    let x₁ := extendFin (![1] : Fin 1 → ℝ)
    have hx₁0 : ∀ n, 0 ≤ x₁ n := fun n ↦ by
      by_cases hn : n < 1
      · have h0 : n = 0 := by omega
        subst h0; simp [x₁]
      · simp [x₁, extendFin_ge _ (not_lt.mp hn)]
    have hx₁s : Summable x₁ := summable_extendFin _
    have hx₁_tsum : ∑' n, x₁ n = 1 := by simp [x₁, tsum_extendFin]
    have hx₁_fin : (achievementSet x₁).Finite := finite_achievementSet_extendFin _
    have hx₁_ne : ∀ i : Fin 1, (![1] : Fin 1 → ℝ) i ≠ 0 := fun i ↦ by fin_cases i; norm_num
    have hx₁_R : cardinalRange x₁ = {1} := by
      ext c
      simp only [mem_cardinalRange_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [cardinalFun_extendFin hx₁_ne, Cardinal.eq_one_iff_unique]
        rw [achievementSet_extendFin hx₁_ne, Set.mem_range] at ht
        obtain ⟨ε, rfl⟩ := ht
        refine ⟨⟨fun ⟨η₁, h₁⟩ ⟨η₂, h₂⟩ ↦ Subtype.ext ?_⟩, ⟨ε, rfl⟩⟩
        have heq := h₁.trans h₂.symm
        simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero] at heq
        ext i; fin_cases i
        cases hη₁ : η₁ 0 <;> cases hη₂ : η₂ 0 <;> simp_all
      · rintro rfl
        exact ⟨0, zero_mem_achievementSet x₁, cardinalFun_zero_eq_one hx₁0 hx₁s⟩
    refine ⟨consSeq 1 x₁, fun n ↦ ?_, summable_consSeq_iff.mpr hx₁s, ?_, ?_⟩
    · cases n with
      | zero => simp
      | succ k => simp [hx₁0 k]
    · rw [achievementSet_consSeq one_ne_zero hx₁s]
      exact hx₁_fin.union (hx₁_fin.image _)
    · rw [← hx₁_tsum, cardinalRange_consSeq_tsum hx₁0 hx₁s (hx₁_tsum.symm ▸ zero_lt_one), hx₁_R]

/-- `IClass` is closed under inserting `2`. -/
theorem mem_insert_two_of_mem_IClass {M : Set Cardinal} (hM : M ∈ IClass) :
    M ∪ {2} ∈ IClass := by
  by_cases h2 : (2 : Cardinal) ∈ M
  · rwa [Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr h2)]
  rw [mem_IClass_iff] at hM ⊢
  obtain ⟨x, hx0, hxs, hI, rfl⟩ := hM
  rw [isFiniteUnionIntervals_def] at hI
  obtain ⟨s, hs_ne, hs_lt, hs_eq⟩ := hI
  have hS : 0 < ∑' n, x n := by
    obtain ⟨p, hp⟩ := hs_ne
    have hp_sub : Set.Icc p.1 p.2 ⊆ Set.Icc 0 (∑' n, x n) := by
      have : Set.Icc p.1 p.2 ⊆ achievementSet x := by
        rw [hs_eq]; exact Set.subset_biUnion_of_mem (u := fun q : ℝ × ℝ ↦ Set.Icc q.1 q.2) hp
      exact this.trans (achievementSet_subset_Icc hx0 hxs)
    have hmem := hp_sub ⟨le_rfl, (hs_lt p hp).le⟩
    have hmem2 := hp_sub ⟨(hs_lt p hp).le, le_rfl⟩
    linarith [hmem.1, hmem2.2, hs_lt p hp]
  let S := ∑' n, x n
  refine ⟨consSeq S x, fun n ↦ ?_, summable_consSeq_iff.mpr hxs, ?_,
    cardinalRange_consSeq_tsum hx0 hxs hS⟩
  · cases n with
    | zero => simp [S, hS.le]
    | succ k => simp [hx0 k]
  · rw [isFiniteUnionIntervals_def]
    let s' := s ∪ s.image fun p ↦ (S + p.1, S + p.2)
    refine ⟨s', hs_ne.mono Finset.subset_union_left, fun p hp ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact hs_lt p hp
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        linarith [hs_lt q hq]
    · rw [achievementSet_consSeq hS.ne' hxs, hs_eq]
      ext t
      simp only [s', Set.mem_union, Set.mem_image, Set.mem_iUnion, Finset.mem_union,
        Finset.mem_image, Set.mem_Icc]
      constructor
      · rintro (⟨p, hp, ht⟩ | ⟨y, ⟨p, hp, hy⟩, rfl⟩)
        · exact ⟨p, Or.inl hp, ht⟩
        · exact ⟨(S + p.1, S + p.2), Or.inr ⟨p, hp, rfl⟩,
            ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      · rintro ⟨q, hq | ⟨p, hp, rfl⟩, ht⟩
        · exact Or.inl ⟨q, hq, ht⟩
        · exact Or.inr ⟨t - S, ⟨p, hp, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, by ring⟩

/-- `I1Class` is closed under inserting `2`. -/
theorem mem_insert_two_of_mem_I1Class {M : Set Cardinal} (hM : M ∈ I1Class) :
    M ∪ {2} ∈ I1Class := by
  by_cases h2 : (2 : Cardinal) ∈ M
  · rwa [Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr h2)]
  rw [mem_I1Class_iff] at hM ⊢
  obtain ⟨x, hx0, hxs, hI, rfl⟩ := hM
  have hA := achievementSet_eq_Icc_of_isSingleInterval hx0 hxs hI
  have hS : 0 < ∑' n, x n := by
    rw [isSingleInterval_def] at hI
    obtain ⟨a, b, hab, heq⟩ := hI
    rw [heq] at hA
    have ha : a ∈ Set.Icc 0 (∑' n, x n) := hA ▸ ⟨le_rfl, hab.le⟩
    have hb : b ∈ Set.Icc 0 (∑' n, x n) := hA ▸ ⟨hab.le, le_rfl⟩
    linarith [ha.1, hb.2]
  let S := ∑' n, x n
  refine ⟨consSeq S x, fun n ↦ ?_, summable_consSeq_iff.mpr hxs, ?_,
    cardinalRange_consSeq_tsum hx0 hxs hS⟩
  · cases n with
    | zero => simp [S, hS.le]
    | succ k => simp [hx0 k]
  · rw [achievementSet_consSeq hS.ne' hxs, hA, isSingleInterval_def]
    refine ⟨0, 2 * S, by linarith, ?_⟩
    ext t
    simp only [Set.mem_union, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨y, ⟨h0, h1⟩, rfl⟩)
      · exact ⟨h0, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h2S⟩
      rcases le_or_gt t S with htS | hSt
      · exact Or.inl ⟨h0, htS⟩
      · exact Or.inr ⟨t - S, ⟨by linarith, by linarith⟩, by ring⟩

/-- `CClass` is closed under inserting `2`. -/
theorem mem_insert_two_of_mem_CClass {M : Set Cardinal} (hM : M ∈ CClass) :
    M ∪ {2} ∈ CClass := by
  by_cases h2 : (2 : Cardinal) ∈ M
  · rwa [Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr h2)]
  rw [mem_CClass_iff] at hM ⊢
  obtain ⟨x, hx0, hxs, hC, rfl⟩ := hM
  have hS : 0 < ∑' n, x n := by
    by_contra hle
    have hS0 : ∑' n, x n ≤ 0 := le_of_not_gt hle
    have hsub : achievementSet x ⊆ Set.Icc 0 0 :=
      (achievementSet_subset_Icc hx0 hxs).trans (Set.Icc_subset_Icc_right hS0)
    have hfin : (achievementSet x).Finite := (Set.finite_singleton 0).subset fun t ht ↦ by
      have := hsub ht
      exact le_antisymm this.2 this.1
    rw [isCantorSet_def] at hC
    obtain ⟨e⟩ := hC
    have hunc : ¬ (achievementSet x).Countable := by
      intro hcnt
      have : Countable (achievementSet x) := hcnt.to_subtype
      have : Countable cantorSet := Countable.of_equiv _ e.toEquiv
      have hcb : Countable (ℕ → Bool) :=
        Countable.of_equiv _ cantorSetHomeomorphNatToBool.toEquiv
      have hle' : #(ℕ → Bool) ≤ ℵ₀ := Cardinal.mk_le_aleph0
      have hcon : #(ℕ → Bool) = 𝔠 := by
        rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]
        simp
      rw [hcon] at hle'
      exact hle'.not_gt Cardinal.aleph0_lt_continuum
    exact hunc hfin.countable
  let S := ∑' n, x n
  refine ⟨consSeq S x, fun n ↦ ?_, summable_consSeq_iff.mpr hxs, ?_,
    cardinalRange_consSeq_tsum hx0 hxs hS⟩
  · cases n with
    | zero => simp [S, hS.le]
    | succ k => simp [hx0 k]
  · rw [achievementSet_consSeq hS.ne' hxs]
    exact isCantorSet_union_self_add hC (achievementSet_subset_Icc hx0 hxs)

/-- `CvClass` is closed under inserting `2`. -/
theorem mem_insert_two_of_mem_CvClass {M : Set Cardinal} (hM : M ∈ CvClass) :
    M ∪ {2} ∈ CvClass := by
  by_cases h2 : (2 : Cardinal) ∈ M
  · rwa [Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr h2)]
  rw [mem_CvClass_iff] at hM ⊢
  obtain ⟨x, hx0, hxs, hCv, rfl⟩ := hM
  have hCv' := (isCantorval_def _).mp hCv
  have hS : 0 < ∑' n, x n := by
    obtain ⟨u, hu⟩ := hCv'.2.2.2.1
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
    have hm1 : u - r / 2 ∈ achievementSet x := interior_subset
      (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
    have hm2 : u + r / 2 ∈ achievementSet x := interior_subset
      (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
    have h1 := (achievementSet_subset_Icc hx0 hxs hm1).1
    have h2' := (achievementSet_subset_Icc hx0 hxs hm2).2
    linarith
  let S := ∑' n, x n
  refine ⟨consSeq S x, fun n ↦ ?_, summable_consSeq_iff.mpr hxs, ?_,
    cardinalRange_consSeq_tsum hx0 hxs hS⟩
  · cases n with
    | zero => simp [S, hS.le]
    | succ k => simp [hx0 k]
  · rw [achievementSet_consSeq hS.ne' hxs]
    exact isCantorval_union_self_add hCv (achievementSet_subset_Icc hx0 hxs)
      (zero_mem_achievementSet x) (tsum_mem_achievementSet x)

/-- Each of `FClass`, `IClass`, `I1Class`, `CClass`, and `CvClass` is closed under inserting
`2`. -/
theorem mem_insert_two_of_mem_JClass {J : Set (Set Cardinal)}
    (hJ : J = FClass ∨ J = IClass ∨ J = I1Class ∨ J = CClass ∨ J = CvClass)
    {M : Set Cardinal} (hM : M ∈ J) : M ∪ {2} ∈ J := by
  rcases hJ with rfl | rfl | rfl | rfl | rfl
  · exact mem_insert_two_of_mem_FClass hM
  · exact mem_insert_two_of_mem_IClass hM
  · exact mem_insert_two_of_mem_I1Class hM
  · exact mem_insert_two_of_mem_CClass hM
  · exact mem_insert_two_of_mem_CvClass hM

/-! ### Separated double-prepend bound -/

/-- If `z + w > ∑' n, x n` and `z, w ≠ 0`, prepending `z` and `w` to `x` multiplies any upper
bound `B` on `cardinalFun x` by at most `3`. -/
theorem cardinalFun_consSeq_consSeq_le_of_gt {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n) (hxs : Summable x)
    {z w : ℝ} (hz : z ≠ 0) (hw : w ≠ 0) (hgt : ∑' n, x n < z + w)
    {B : Cardinal} (hB : ∀ t, cardinalFun x t ≤ B) (t : ℝ) :
    cardinalFun (consSeq z (consSeq w x)) t ≤ 3 * B := by
  rw [cardinalFun_consSeq hz (summable_consSeq_iff.mpr hxs) t,
    cardinalFun_consSeq hw hxs t, cardinalFun_consSeq hw hxs (t - z)]
  have h13 : cardinalFun x t + cardinalFun x (t - z - w) ≤ B := by
    by_cases ht : t ∈ achievementSet x
    · have hnot : t - z - w ∉ achievementSet x := fun hmem ↦ by
        have h1 := (achievementSet_subset_Icc hx0 hxs ht).2
        have h2 := (achievementSet_subset_Icc hx0 hxs hmem).1
        linarith
      rw [cardinalFun_eq_zero_of_notMem hnot, add_zero]
      exact hB t
    · rw [cardinalFun_eq_zero_of_notMem ht, zero_add]
      exact hB (t - z - w)
  calc
    cardinalFun x t + cardinalFun x (t - w) + (cardinalFun x (t - z) + cardinalFun x (t - z - w))
      = (cardinalFun x t + cardinalFun x (t - z - w)) +
          (cardinalFun x (t - w) + cardinalFun x (t - z)) := by ring
    _ ≤ B + (B + B) := add_le_add h13 (add_le_add (hB _) (hB _))
    _ = 3 * B := by ring

end Papers.arxiv_2508_13016
