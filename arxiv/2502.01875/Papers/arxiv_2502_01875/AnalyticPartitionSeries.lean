module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "On a formula of the $q$-series $_{2k+4}\phi_{2k+3}$ and its applications", arXiv:2502.01875
   (v1), https://arxiv.org/abs/2502.01875. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Overpartition.Basic
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Analytic Partition Generating Functions on the Open Unit Disk

Analytic ($\lVert q \rVert < 1$) generating-function foundations for partitions into distinct parts
at least `r` (weighted by $\varepsilon^{\ell(\lambda)}$), partitions into distinct parts, and
unrestricted partitions, supporting Definitions 1--3 of George E. Andrews and Mohamed El Bachraoui,
*On a formula of the $q$-series ${}_{2k+4}\phi_{2k+3}$ and its applications*
(`main.tex`, arXiv:2502.01875v1, lines 162--226).

## Main declarations

* Partitions into distinct parts $\ge r$: `Papers.arxiv_2502_01875.distinctsGe`,
  `Papers.arxiv_2502_01875.distinctsGeFinset`,
  `Papers.arxiv_2502_01875.distinctWithMinWeight`,
  `Papers.arxiv_2502_01875.distinctWithMinWeight_eq_sum_finset`,
  `Papers.arxiv_2502_01875.summable_distinctsGe_norm`,
  `Papers.arxiv_2502_01875.sum_range_distinctsGe_le_exp`,
  `Papers.arxiv_2502_01875.summable_norm_distinctWithMin_weight`,
  `Papers.arxiv_2502_01875.hasSum_distinctWithMin_weight`, and
  `Papers.arxiv_2502_01875.tsum_distinctWithMin_weight`.
* Euler's distinct-part generating function:
  `Papers.arxiv_2502_01875.summable_norm_distincts_card`,
  `Papers.arxiv_2502_01875.hasSum_distincts_card`, and
  `Papers.arxiv_2502_01875.tsum_distincts_card`.
* Euler's unrestricted partition generating function:
  `Papers.arxiv_2502_01875.summable_norm_partition_card`,
  `Papers.arxiv_2502_01875.hasSum_partition_card`, and
  `Papers.arxiv_2502_01875.tsum_partition_card`.

## Source correspondence

* `main.tex`, Section 1: analytic
  generating-function bridges for lines 166--187 and Definition 3 (`\label{def A}`, lines
  198--226).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2502_01875

open TauCeti (qPochhammer qPochhammerInf qPochhammer_def qPochhammer_zero qPochhammer_succ
  qPochhammer_pos tendsto_qPochhammer qPochhammerInf_ne_zero_of_norm_lt_one)
open Nat.Partition (distincts restricted)

/-! ### Partitions into distinct parts $\ge r$ and weighted generating series -/

section DistinctMinWeight

/-- Partitions of `n` into distinct parts all at least `r`. -/
@[expose] def distinctsGe (r n : ℕ) : Finset (Nat.Partition n) :=
  (distincts n).filter fun p ↦ ∀ a ∈ p.parts, r ≤ a

/-- Defining formula for `Papers.arxiv_2502_01875.distinctsGe`. -/
theorem distinctsGe_def (r n : ℕ) :
    distinctsGe r n = (distincts n).filter fun p ↦ ∀ a ∈ p.parts, r ≤ a := rfl

/-- Membership characterization for `Papers.arxiv_2502_01875.distinctsGe`. -/
@[simp, grind =] theorem mem_distinctsGe {r n : ℕ} {p : Nat.Partition n} :
    p ∈ distinctsGe r n ↔ p.parts.Nodup ∧ ∀ a ∈ p.parts, r ≤ a := by
  simp [distinctsGe_def, distincts]

/-- For `r = 1`, `distinctsGe 1 n` coincides with `distincts n`. -/
theorem distinctsGe_one_eq_distincts (n : ℕ) : distinctsGe 1 n = distincts n := by
  ext p
  simp only [mem_distinctsGe, distincts, Finset.mem_filter, Finset.mem_univ, true_and,
    and_iff_left_iff_imp]
  exact fun _ _ ha ↦ p.parts_pos ha

/-- Weighted count $\sum_{\lambda \in \mathcal{D}_{\ge r}(n)} \varepsilon^{\ell(\lambda)}$. -/
@[expose] noncomputable def distinctWithMinWeight (r : ℕ) (ε : ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ distinctsGe r n, ε ^ p.parts.card

/-- Defining formula for `Papers.arxiv_2502_01875.distinctWithMinWeight`. -/
theorem distinctWithMinWeight_def (r : ℕ) (ε : ℂ) (n : ℕ) :
    distinctWithMinWeight r ε n = ∑ p ∈ distinctsGe r n, ε ^ p.parts.card := rfl

/-- At `ε = 1`, `distinctWithMinWeight r 1 n` equals `(distinctsGe r n).card`. -/
@[simp] theorem distinctWithMinWeight_one (r n : ℕ) :
    distinctWithMinWeight r 1 n = ((distinctsGe r n).card : ℂ) := by
  simp [distinctWithMinWeight_def]

/-- Finite subsets of `Finset.Icc r n` whose elements sum to `n`. -/
@[expose] def distinctsGeFinset (r n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc r n).powerset.filter fun T ↦ ∑ a ∈ T, a = n

/-- Defining formula for `Papers.arxiv_2502_01875.distinctsGeFinset`. -/
theorem distinctsGeFinset_def (r n : ℕ) :
    distinctsGeFinset r n = (Finset.Icc r n).powerset.filter fun T ↦ ∑ a ∈ T, a = n := rfl

/-- Membership characterization for `Papers.arxiv_2502_01875.distinctsGeFinset`. -/
@[simp, grind =] theorem mem_distinctsGeFinset {r n : ℕ} {T : Finset ℕ} :
    T ∈ distinctsGeFinset r n ↔ (∀ a ∈ T, r ≤ a ∧ a ≤ n) ∧ ∑ a ∈ T, a = n := by
  simp [distinctsGeFinset_def, Finset.subset_iff]

/-- Equality between `distinctWithMinWeight r ε n` and the subset sum over `distinctsGeFinset r n`
when `1 ≤ r`. -/
theorem distinctWithMinWeight_eq_sum_finset {r : ℕ} (hr : 1 ≤ r) (ε : ℂ) (n : ℕ) :
    distinctWithMinWeight r ε n = ∑ T ∈ distinctsGeFinset r n, ε ^ T.card := by
  rw [distinctWithMinWeight_def]
  refine Finset.sum_bij (fun p _ ↦ p.parts.toFinset)
    (fun p hp ↦ mem_distinctsGeFinset.mpr ⟨fun a ha ↦ ⟨(mem_distinctsGe.mp hp).2 a
      (Multiset.mem_toFinset.mp ha), (Multiset.le_sum_of_mem (Multiset.mem_toFinset.mp
      ha)).trans_eq p.parts_sum⟩, by rw [Finset.sum, Multiset.map_id', Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (mem_distinctsGe.mp hp).1, p.parts_sum]⟩)
    (fun p hp q hq h ↦ Nat.Partition.ext <| by
      rw [← Multiset.dedup_eq_self.mpr (mem_distinctsGe.mp hp).1,
        ← Multiset.dedup_eq_self.mpr (mem_distinctsGe.mp hq).1]
      exact congrArg Finset.val h)
    (fun T hT ↦ have hm := mem_distinctsGeFinset.mp hT
      ⟨⟨T.val, fun {a} ha ↦ lt_of_lt_of_le hr (hm.1 a ha).1,
        by have h := hm.2; rwa [Finset.sum, Multiset.map_id'] at h⟩,
        mem_distinctsGe.mpr ⟨T.nodup, fun a ha ↦ (hm.1 a ha).1⟩, Finset.val_toFinset T⟩)
    fun p hp ↦ by rw [Multiset.toFinset_card_of_nodup (mem_distinctsGe.mp hp).1]

/-- Cardinality equality `(distinctsGe r n).card = (distinctsGeFinset r n).card` when `1 ≤ r`. -/
theorem distinctsGe_card_eq {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (distinctsGe r n).card = (distinctsGeFinset r n).card := by
  simpa [distinctWithMinWeight_one] using distinctWithMinWeight_eq_sum_finset hr (1 : ℂ) n

/-- Norm bound `‖distinctWithMinWeight r ε n‖ ≤ (distinctsGe r n).card` when `‖ε‖ ≤ 1`. -/
theorem norm_distinctWithMinWeight_le {r : ℕ} {ε : ℂ} (hε : ‖ε‖ ≤ 1) (n : ℕ) :
    ‖distinctWithMinWeight r ε n‖ ≤ ((distinctsGe r n).card : ℝ) := by
  rw [distinctWithMinWeight_def]
  exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦
    norm_pow ε _ ▸ pow_le_one₀ (norm_nonneg ε) hε).trans_eq (by simp)

private lemma prod_one_add_ico_split {r : ℕ} (hr : 1 ≤ r) (ε q : ℂ) (N : ℕ) :
    (∏ k ∈ Finset.range N, (1 + ε * q ^ (r + k))) -
        ∑ n ∈ Finset.range N, distinctWithMinWeight r ε n * q ^ n =
      ∑ T ∈ (Finset.Ico r (r + N)).powerset.filter (fun T ↦ N ≤ ∑ a ∈ T, a),
        ε ^ T.card * q ^ (∑ a ∈ T, a) := by
  let S := (Finset.Ico r (r + N)).powerset
  have hprod : (∏ k ∈ Finset.range N, (1 + ε * q ^ (r + k))) =
      ∑ T ∈ S, ε ^ T.card * q ^ (∑ a ∈ T, a) := by
    have hico : (∏ k ∈ Finset.range N, (1 + ε * q ^ (r + k))) =
        ∏ a ∈ Finset.Ico r (r + N), (1 + ε * q ^ a) := Finset.prod_bij (fun k _ ↦ r + k)
      (fun _ hk ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega) (fun a ha ↦ ⟨a - r, Finset.mem_range.mpr
        (by have := Finset.mem_Ico.mp ha; omega), by have := Finset.mem_Ico.mp ha; omega⟩)
      (fun _ _ ↦ rfl)
    rw [hico, Finset.prod_one_add]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun T ↦ ∑ a ∈ T, a < N)
    (fun T ↦ ε ^ T.card * q ^ (∑ a ∈ T, a))).symm
  simp only [not_lt] at hsplit
  have hfib : (∑ T ∈ S.filter (fun T ↦ ∑ a ∈ T, a < N), ε ^ T.card * q ^ (∑ a ∈ T, a)) =
      ∑ n ∈ Finset.range N, distinctWithMinWeight r ε n * q ^ n := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range N) (g := fun T ↦ ∑ a ∈ T, a)
      (fun _ hT ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hT).2)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' := Finset.mem_range.mp hn
    have hfilt : (S.filter (fun T ↦ ∑ a ∈ T, a < N)).filter (fun T ↦ ∑ a ∈ T, a = n) =
        distinctsGeFinset r n := by
      ext T
      simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_Ico,
        mem_distinctsGeFinset]
      exact ⟨fun ⟨⟨hT, _⟩, hs⟩ ↦ ⟨fun a ha ↦ ⟨(hT ha).1, hs ▸ Finset.single_le_sum
        (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) ha⟩, hs⟩, fun ⟨hT, hs⟩ ↦
        ⟨⟨fun a ha ↦ ⟨(hT a ha).1, lt_of_le_of_lt (hT a ha).2 (by omega)⟩, hs ▸ hn'⟩, hs⟩⟩
    rw [hfilt, distinctWithMinWeight_eq_sum_finset hr, Finset.sum_mul]
    exact Finset.sum_congr rfl fun T hT ↦ by rw [(mem_distinctsGeFinset.mp hT).2]
  rw [hprod, hsplit, hfib, add_sub_cancel_left]

private lemma prod_one_add_le_exp_geom {q : ℂ} (hq : ‖q‖ < 1) {e : ℕ → ℕ}
    (he : ∀ k : ℕ, k ≤ e k) (N : ℕ) :
    (∏ k ∈ Finset.range N, (1 + ‖q‖ ^ e k)) ≤ Real.exp (1 / (1 - ‖q‖)) := by
  have hq0 := norm_nonneg q
  have hsub : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  refine ((Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ by
    simpa [add_comm] using Real.add_one_le_exp (‖q‖ ^ e k)).trans_eq
    (Real.exp_sum _ _).symm).trans (Real.exp_le_exp.mpr <| ((Finset.sum_le_sum fun k _ ↦
      pow_le_pow_of_le_one hq0 hq.le (he k)).trans_eq (by
      rw [geom_sum_eq hq.ne N, ← neg_div_neg_eq, neg_sub, neg_sub])).trans
      (by gcongr; linarith [pow_nonneg hq0 N]))

/-- Partial-sum exponential upper bound for `(distinctsGe r n).card * ‖q‖ ^ n` when `1 ≤ r` and
`‖q‖ < 1`. -/
theorem sum_range_distinctsGe_le_exp {r : ℕ} (hr : 1 ≤ r) {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, ((distinctsGe r n).card : ℝ) * ‖q‖ ^ n) ≤
      Real.exp (1 / (1 - ‖q‖)) := by
  have hreal : (∏ k ∈ Finset.range N, (1 + ‖q‖ ^ (r + k))) = (∑ n ∈ Finset.range N,
      ((distinctsGe r n).card : ℝ) * ‖q‖ ^ n) + ∑ T ∈ (Finset.Ico r (r + N)).powerset.filter
      (fun T ↦ N ≤ ∑ a ∈ T, a), ‖q‖ ^ ∑ a ∈ T, a := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [distinctWithMinWeight_one, one_mul, one_pow, add_comm] using
      eq_add_of_sub_eq (prod_one_add_ico_split hr (1 : ℂ) (‖q‖ : ℂ) N)
  exact ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)).trans_eq
    hreal.symm).trans (prod_one_add_le_exp_geom hq (fun k ↦ by omega) N)

/-- Summability of `fun n ↦ ((distinctsGe r n).card : ℝ) * ‖q‖ ^ n` when `1 ≤ r` and
`‖q‖ < 1`. -/
theorem summable_distinctsGe_norm {r : ℕ} (hr : 1 ≤ r) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ((distinctsGe r n).card : ℝ) * ‖q‖ ^ n :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (sum_range_distinctsGe_le_exp hr hq)

/-- Absolute summability of `distinctWithMinWeight r ε n * q ^ n` for `1 ≤ r`, `‖ε‖ ≤ 1`,
and `‖q‖ < 1`. -/
theorem summable_norm_distinctWithMin_weight {r : ℕ} (hr : 1 ≤ r) {ε q : ℂ} (hε : ‖ε‖ ≤ 1)
    (hq : ‖q‖ < 1) : Summable fun n : ℕ ↦ ‖distinctWithMinWeight r ε n * q ^ n‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (norm_distinctWithMinWeight_le hε n)
      (pow_nonneg (norm_nonneg q) n)) (summable_distinctsGe_norm hr hq)

/-- Analytic generating function (`HasSum` form) for partitions into distinct parts $\ge r$
with weight $\varepsilon$ per part: $\sum_{n = 0}^\infty \left(\sum_{\lambda \in
\mathcal{D}_{\ge r}(n)} \varepsilon^{\ell(\lambda)}\right) q^n = (-\varepsilon q^r; q)_\infty$. -/
theorem hasSum_distinctWithMin_weight {r : ℕ} (hr : 1 ≤ r) {ε q : ℂ} (hε : ‖ε‖ ≤ 1)
    (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ distinctWithMinWeight r ε n * q ^ n) (qPochhammerInf (-ε * q ^ r) q) := by
  let f : ℕ → ℝ := fun n ↦ ((distinctsGe r n).card : ℝ) * ‖q‖ ^ n
  have hc : Summable f := summable_distinctsGe_norm hr hq
  rw [hasSum_iff_tendsto_nat_of_summable_norm (summable_norm_distinctWithMin_weight hr hε hq)]
  have hP : Filter.Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 + ε * q ^ (r + k)))
      Filter.atTop (nhds (qPochhammerInf (-ε * q ^ r) q)) :=
    (tendsto_qPochhammer hq (-ε * q ^ r)).congr fun N ↦ by
      rw [qPochhammer_def]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [pow_add]; ring
  have hdiff : ∀ N : ℕ, ‖(∏ k ∈ Finset.range N, (1 + ε * q ^ (r + k))) -
      ∑ n ∈ Finset.range N, distinctWithMinWeight r ε n * q ^ n‖ ≤
      (∑' n : ℕ, f n) - ∑ n ∈ Finset.range N, f n := fun N ↦ by
    rw [prod_one_add_ico_split hr ε q N]
    let S := (Finset.Ico r (r + N)).powerset.filter (fun T ↦ N ≤ ∑ a ∈ T, a)
    let M : ℕ := ∑ a ∈ Finset.Ico r (r + N), a
    have h1 : ‖∑ T ∈ S, ε ^ T.card * q ^ (∑ a ∈ T, a)‖ ≤ ∑ T ∈ S, ‖q‖ ^ (∑ a ∈ T, a) :=
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun T _ ↦ by
        rw [norm_mul, norm_pow, norm_pow]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg ε) hε)
    have h2 : (∑ T ∈ S, ‖q‖ ^ (∑ a ∈ T, a)) ≤ ∑ n ∈ Finset.Icc N M, f n := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc N M) (g := fun T ↦ ∑ a ∈ T, a)
        (fun _ hT ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hT).2,
          Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)⟩)]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hsub : S.filter (fun T ↦ ∑ a ∈ T, a = n) ⊆ distinctsGeFinset r n := fun T hT ↦ by
        obtain ⟨hT1, rfl⟩ := Finset.mem_filter.mp hT
        exact mem_distinctsGeFinset.mpr ⟨fun a ha ↦
          ⟨(Finset.mem_Ico.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1 ha)).1,
            Finset.single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) ha⟩, rfl⟩
      exact (Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2]).trans_le
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul, ← distinctsGe_card_eq hr n]))
    have hle := hc.sum_le_tsum (Finset.range N ∪ Finset.Icc N M) fun _ _ ↦ by positivity
    rw [Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      not_le_of_gt (Finset.mem_range.mp h1) (Finset.mem_Icc.mp h2).1)] at hle
    exact h1.trans (h2.trans (by linarith))
  simpa using hP.sub (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    hdiff (by simpa using (tendsto_const_nhds (x := ∑' n, f n)).sub hc.hasSum.tendsto_sum_nat)))

/-- Analytic generating function (`tsum` form) for partitions into distinct parts $\ge r$ with
weight $\varepsilon$ per part. -/
theorem tsum_distinctWithMin_weight {r : ℕ} (hr : 1 ≤ r) {ε q : ℂ} (hε : ‖ε‖ ≤ 1) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, distinctWithMinWeight r ε n * q ^ n) = qPochhammerInf (-ε * q ^ r) q :=
  (hasSum_distinctWithMin_weight hr hε hq).tsum_eq

end DistinctMinWeight

/-! ### Euler's analytic generating functions for distinct and unrestricted partitions -/

section EulerGeneratingFunctions

/-- Absolute summability of `(distincts n).card * q ^ n` for `‖q‖ < 1`. -/
theorem summable_norm_distincts_card {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖((distincts n).card : ℂ) * q ^ n‖ :=
  (summable_norm_distinctWithMin_weight le_rfl (ε := 1) (by norm_num) hq).congr fun n ↦ by
    rw [distinctWithMinWeight_one, distinctsGe_one_eq_distincts]

/-- Euler's analytic generating function (`HasSum` form) for partitions into distinct parts:
$\sum_{n = 0}^\infty \mathrm{card}(\mathrm{distincts}(n))\, q^n = (-q; q)_\infty$. -/
theorem hasSum_distincts_card {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((distincts n).card : ℂ) * q ^ n) (qPochhammerInf (-q) q) := by
  simpa only [distinctWithMinWeight_one, distinctsGe_one_eq_distincts, neg_one_mul, pow_one] using
    hasSum_distinctWithMin_weight le_rfl (ε := 1) (by norm_num) hq

/-- Euler's analytic generating function (`tsum` form) for partitions into distinct parts. -/
theorem tsum_distincts_card {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((distincts n).card : ℂ) * q ^ n) = qPochhammerInf (-q) q :=
  (hasSum_distincts_card hq).tsum_eq

private lemma hasSum_cauchy_antidiagonal {𝕜 : Type*} [NormedCommRing 𝕜] [CompleteSpace 𝕜]
    {f g : ℕ → 𝕜} {A B : 𝕜} (hf_n : Summable fun n ↦ ‖f n‖) (hf : HasSum f A)
    (hg_n : Summable fun n ↦ ‖g n‖) (hg : HasSum g B) :
    (Summable fun n ↦ ‖∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2‖) ∧
      HasSum (fun n ↦ ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) (A * B) :=
  ⟨summable_norm_sum_mul_antidiagonal_of_summable_norm hf_n hg_n,
    hf.tsum_eq ▸ hg.tsum_eq ▸ (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_n hg_n
      ▸ (summable_norm_sum_mul_antidiagonal_of_summable_norm hf_n hg_n).of_norm.hasSum)⟩

private def restrictedLe (N n : ℕ) : Finset (Nat.Partition n) := restricted n (· ≤ N)

private lemma mem_restrictedLe {N n : ℕ} {p : Nat.Partition n} :
    p ∈ restrictedLe N n ↔ ∀ a ∈ p.parts, a ≤ N := by simp [restrictedLe, restricted]

private lemma restrictedLe_eq_univ_of_le {N n : ℕ} (hn : n ≤ N) :
    restrictedLe N n = Finset.univ := Finset.eq_univ_iff_forall.mpr fun p ↦
  mem_restrictedLe.mpr fun _ ha ↦ (Multiset.le_sum_of_mem ha).trans (p.parts_sum.trans_le hn)

private lemma sum_range_restrictedLe_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N M : ℕ) :
    (∑ n ∈ Finset.range M, ((restrictedLe N n).card : ℝ) * r ^ n) ≤ (qPochhammer r r N)⁻¹ := by
  induction N with
  | zero => rw [qPochhammer_zero, inv_one]; cases M with | zero => simp | succ m =>
    have h0 : ∀ n : ℕ, (restrictedLe 0 (n + 1)).card = 0 := fun n ↦ Finset.card_eq_zero.mpr <|
      Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        have hnil : p.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦ by
          have := p.parts_pos ha; have := mem_restrictedLe.mp hp a ha; omega
        have := p.parts_sum; rw [hnil, Multiset.sum_zero] at this; omega
    simp [Finset.sum_range_succ', restrictedLe_eq_univ_of_le le_rfl, h0]
  | succ N ih =>
    have hrec : ∀ n : ℕ, (restrictedLe (N + 1) n).card ≤ (restrictedLe N n).card +
        if N + 1 ≤ n then (restrictedLe (N + 1) (n - (N + 1))).card else 0 := fun n ↦ by
      rw [← Finset.card_filter_add_card_filter_not (s := restrictedLe (N + 1) n)
          (N + 1 ∉ ·.parts), Finset.filter_congr (s := restrictedLe (N + 1) n)
          (p := fun p ↦ ¬ N + 1 ∉ p.parts) (q := (N + 1 ∈ ·.parts)) fun _ _ ↦ not_not]
      refine add_le_add (Finset.card_le_card fun p hp ↦ mem_restrictedLe.mpr fun a ha ↦
        Nat.lt_succ_iff.mp (lt_of_le_of_ne (mem_restrictedLe.mp (Finset.mem_filter.mp hp).1 a ha)
          fun h ↦ (Finset.mem_filter.mp hp).2 (by rw [Nat.succ_eq_add_one] at h; rwa [← h])))
        ?_
      split_ifs with hn
      · rw [← Fintype.card_coe ((restrictedLe (N + 1) n).filter (N + 1 ∈ ·.parts)),
          ← Fintype.card_coe (restrictedLe (N + 1) (n - (N + 1)))]
        let f : {p // p ∈ (restrictedLe (N + 1) n).filter (N + 1 ∈ ·.parts)} →
            {q // q ∈ restrictedLe (N + 1) (n - (N + 1))} := fun ⟨p, hp⟩ ↦
          ⟨⟨p.parts.erase (N + 1), fun ha ↦ p.parts_pos (Multiset.mem_of_mem_erase ha), by
            have hadd := congrArg Multiset.sum (Multiset.cons_erase (Finset.mem_filter.mp hp).2)
            rw [Multiset.sum_cons, p.parts_sum] at hadd; omega⟩, mem_restrictedLe.mpr fun a ha ↦
            mem_restrictedLe.mp (Finset.mem_filter.mp hp).1 a (Multiset.mem_of_mem_erase ha)⟩
        refine Fintype.card_le_of_injective f fun ⟨p, hp⟩ ⟨q, hq⟩ h ↦ Subtype.ext <|
          Nat.Partition.ext <| by
            have hparts : p.parts.erase (N + 1) = q.parts.erase (N + 1) := congrArg (·.1.parts) h
            rw [← Multiset.cons_erase (Finset.mem_filter.mp hp).2,
              ← Multiset.cons_erase (Finset.mem_filter.mp hq).2, hparts]
      · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro p hp
        have := (Multiset.le_sum_of_mem (Finset.mem_filter.mp hp).2).trans_eq p.parts_sum; omega
    have hsum1 : (∑ n ∈ Finset.range M, ((restrictedLe (N + 1) n).card : ℝ) * r ^ n) ≤
        (∑ n ∈ Finset.range M, ((restrictedLe N n).card : ℝ) * r ^ n) + ∑ n ∈ Finset.range M,
          (if N + 1 ≤ n then ((restrictedLe (N + 1) (n - (N + 1))).card : ℝ) else 0) * r ^ n := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun n _ ↦ by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrec n) (pow_nonneg hr0 n)
    have hshift : (∑ n ∈ Finset.range M, (if N + 1 ≤ n then
        ((restrictedLe (N + 1) (n - (N + 1))).card : ℝ) else 0) * r ^ n) ≤
        r ^ (N + 1) * ∑ k ∈ Finset.range M, ((restrictedLe (N + 1) k).card : ℝ) * r ^ k := by
      simp only [ite_mul, zero_mul]
      rw [← Finset.sum_filter, show (Finset.range M).filter
        (N + 1 ≤ ·) = Finset.Ico (N + 1) M from by ext n; simp [and_comm],
        Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      exact (Finset.sum_congr rfl fun k _ ↦ by rw [add_tsub_cancel_left, pow_add]; ring).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ by
          positivity)
    rw [qPochhammer_succ, mul_inv, ← pow_succ', mul_comm, inv_mul_eq_div,
      le_div_iff₀ (sub_pos.mpr (pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero N))), mul_sub, mul_one,
      mul_comm _ (r ^ (N + 1))]
    linarith

/-- Absolute summability of `Fintype.card (Nat.Partition n) * q ^ n` for `‖q‖ < 1`. -/
theorem summable_norm_partition_card {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(Fintype.card (Nat.Partition n) : ℂ) * q ^ n‖ := by
  have hr_real : ‖‖q‖‖ < 1 := by simpa using hq
  have hr0 := norm_nonneg q
  have hpos_inf : 0 < qPochhammerInf ‖q‖ ‖q‖ := lt_of_le_of_ne (ge_of_tendsto (tendsto_qPochhammer
    hr_real ‖q‖) (Filter.Eventually.of_forall fun m ↦ (qPochhammer_pos hq hr0 hq.le m).le))
    (qPochhammerInf_ne_zero_of_norm_lt_one hr_real hr_real).symm
  have hanti : Antitone (qPochhammer ‖q‖ ‖q‖) := antitone_nat_of_succ_le fun m ↦ by
    rw [qPochhammer_succ]
    exact mul_le_of_le_one_right (qPochhammer_pos hq hr0 hq.le m).le
      (by linarith [mul_nonneg hr0 (pow_nonneg hr0 m)])
  refine summable_of_sum_range_le (c := (qPochhammerInf ‖q‖ ‖q‖)⁻¹) (fun _ ↦ norm_nonneg _)
    fun N ↦ ((Finset.sum_congr rfl fun n hn ↦ by rw [norm_mul, Complex.norm_natCast, norm_pow,
      restrictedLe_eq_univ_of_le (Nat.le_of_lt (Finset.mem_range.mp hn)), Finset.card_univ]
    ).trans_le (sum_range_restrictedLe_le hr0 hq N N)).trans (inv_anti₀ hpos_inf (le_of_tendsto
      (tendsto_qPochhammer hr_real ‖q‖) ((Filter.eventually_ge_atTop N).mono
        fun _ hm ↦ hanti hm)))

/-- Euler's analytic generating function (`HasSum` form) for unrestricted partitions:
$\sum_{n = 0}^\infty p(n)\, q^n = (q; q)_\infty^{-1}$ for $\lVert q \rVert < 1$. -/
theorem hasSum_partition_card {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℂ) * q ^ n) (qPochhammerInf q q)⁻¹ := by
  have hp_norm := summable_norm_partition_card hq
  have hp_sum := hp_norm.of_norm.hasSum
  let e : ℕ → ℂ := fun m ↦
    ∑ k ∈ (Finset.Icc (-(m : ℤ)) m).filter (pentagonal · = m), (k.negOnePow : ℂ)
  have he_norm : Summable fun m : ℕ ↦ ‖e m * q ^ m‖ := by
    have hbd : Summable fun m : ℕ ↦ (2 * (m : ℝ) + 1) * ‖q‖ ^ m :=
      (((summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖‖q‖‖ < 1 by simpa using hq)).mul_left
        2).add (summable_geometric_of_lt_one (norm_nonneg q) hq)).congr fun m ↦ by simp; ring
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hbd
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (((norm_sum_le _ _).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k _ ↦ by
        rw [Int.cast_negOnePow, norm_zpow, norm_neg, norm_one, one_zpow]).trans_eq
        (by simp)).trans ((Nat.cast_le.mpr (Finset.card_filter_le (Finset.Icc (-(m : ℤ)) m)
        (pentagonal · = m))).trans_eq (by
      rw [Int.card_Icc, show (m : ℤ) + 1 - -↑m = ((2 * m + 1 : ℕ) : ℤ) by omega,
        Int.toNat_natCast]
      push_cast; ring))) (by positivity)
  have he_sum : HasSum (fun m : ℕ ↦ e m * q ^ m) (qPochhammerInf q q) := by
    let f : ℤ → ℂ := fun k ↦ (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2)
    have hf_eq : ∀ k : ℤ, f k = (k.negOnePow : ℂ) * q ^ pentagonal k := fun k ↦ by
      have hnn : 0 ≤ k * (3 * k - 1) / 2 := Int.ediv_nonneg (by rcases lt_trichotomy k 0 with
        hk | rfl | hk <;> [nlinarith; norm_num; nlinarith]) (by norm_num)
      dsimp [f]; rw [pentagonal_def, ← zpow_natCast, Int.toNat_of_nonneg hnn, Int.cast_negOnePow]
    have hf_norm : Summable fun k : ℤ ↦ ‖f k‖ := by
      have hnat : Summable fun k : ℤ ↦ ‖q‖ ^ k.natAbs := summable_int_iff_summable_nat_and_neg.mpr
        ⟨by simpa using summable_geometric_of_lt_one (norm_nonneg q) hq,
          by simpa using summable_geometric_of_lt_one (norm_nonneg q) hq⟩
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        simpa [hf_eq] using pow_le_pow_of_le_one (norm_nonneg q) hq.le
          (natAbs_le_of_pentagonal_le le_rfl)) hnat
    refine ((Equiv.sigmaFiberEquiv pentagonal).hasSum_iff.mpr
      ((QCalculus.tsum_pentagonal_eq_qPochhammerInf hq).symm ▸
        hf_norm.of_norm.hasSum)).sigma fun m ↦ ?_
    have hfin : HasSum (fun k : ℤ ↦ if pentagonal k = m then f k else 0) (e m * q ^ m) := by
      rw [show e m * q ^ m = ∑ k ∈ (Finset.Icc (-(m : ℤ)) m).filter (pentagonal · = m),
          if pentagonal k = m then f k else 0 from by
        dsimp only [e]; rw [Finset.sum_mul]; symm; exact Finset.sum_congr rfl fun k hk ↦ by
          have hkm := (Finset.mem_filter.mp hk).2
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hkm), hf_eq, hkm]]
      exact hasSum_sum_of_ne_finset_zero fun k hk ↦ ite_eq_right_iff.mpr fun hkm ↦ False.elim <|
        hk (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (neg_le_and_le_of_pentagonal_le hkm.le),
          hkm⟩)
    exact (hasSum_subtype_iff_indicator (s := {k | pentagonal k = m})).mpr
      (hfin.congr_fun fun k ↦ by by_cases hkm : pentagonal k = m <;> simp [hkm])
  obtain ⟨_, hconv⟩ := hasSum_cauchy_antidiagonal hp_norm hp_sum he_norm he_sum
  have hterm : ∀ n : ℕ, (if n = 0 then (1 : ℂ) else 0) = ∑ kl ∈ Finset.antidiagonal n,
      ((Fintype.card (Nat.Partition kl.1) : ℂ) * q ^ kl.1) * (e kl.2 * q ^ kl.2) := fun n ↦ by
    have heq : (∑ kl ∈ Finset.antidiagonal n, ((Fintype.card (Nat.Partition kl.1) : ℂ) *
        q ^ kl.1) * (e kl.2 * q ^ kl.2)) = (∑ kl ∈ Finset.antidiagonal n,
          (Fintype.card (Nat.Partition kl.1) : ℂ) * e kl.2) * q ^ n := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun kl hkl ↦ by
        rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
    have hfib : (∑ kl ∈ Finset.antidiagonal n, (Fintype.card (Nat.Partition kl.1) : ℂ) * e kl.2) =
        ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (pentagonal · ≤ n),
          (k.negOnePow : ℂ) * (Fintype.card (Nat.Partition (n - pentagonal k)) : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.Icc (-(n : ℤ)) n).filter
        (pentagonal · ≤ n)) (t := Finset.antidiagonal n) (g := fun k ↦ (n - pentagonal k,
        pentagonal k)) (fun k hk ↦ Finset.mem_antidiagonal.mpr
          (Nat.sub_add_cancel (Finset.mem_filter.mp hk).2))]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      have hkl' := Finset.mem_antidiagonal.mp hkl
      have hfilt : ((Finset.Icc (-(n : ℤ)) n).filter (pentagonal · ≤ n)).filter
          (fun k ↦ (n - pentagonal k, pentagonal k) = kl) =
          (Finset.Icc (-(kl.2 : ℤ)) kl.2).filter (pentagonal · = kl.2) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Prod.ext_iff]
        exact ⟨fun ⟨_, _, h2⟩ ↦ ⟨neg_le_and_le_of_pentagonal_le h2.le, h2⟩, fun ⟨_, h2⟩ ↦
          ⟨⟨neg_le_and_le_of_pentagonal_le (h2 ▸ by omega), h2 ▸ by omega⟩, by omega, h2⟩⟩
      dsimp only [e]; rw [hfilt, Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
        have h2 := (Finset.mem_filter.mp hk).2; rw [show kl.1 = n - pentagonal k by omega]; ring
    have hpent := congrArg (Int.cast (R := ℂ)) (Nat.Partition.sum_Icc_pentagonal_card_partition n)
    push_cast at hpent; rw [heq, hfib, hpent]; split_ifs with hn <;> simp [hn]
  have hone := (hconv.congr_fun hterm).unique (hasSum_ite_eq 0 (1 : ℂ))
  rwa [eq_inv_of_mul_eq_one_left hone] at hp_sum

/-- Euler's analytic generating function (`tsum` form) for unrestricted partitions. -/
theorem tsum_partition_card {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℂ) * q ^ n) = (qPochhammerInf q q)⁻¹ :=
  (hasSum_partition_card hq).tsum_eq

end EulerGeneratingFunctions

end Papers.arxiv_2502_01875
