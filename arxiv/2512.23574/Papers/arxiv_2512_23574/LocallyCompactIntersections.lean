module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Intersections of
   sumsets in additive number theory", arXiv:2512.23574 (v3), https://arxiv.org/abs/2512.23574,
   DOI: https://doi.org/10.1017/S0004972726101270. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetIntersection

/-!
# Intersections of Sumsets in Locally Compact Abelian Groups

This module formalizes Section 3 (*Intersections of sumsets in locally compact groups*,
lines 578–694) of Melvyn B. Nathanson, *Intersections of sumsets in additive number theory*,
`arXiv:2512.23574v3` (`Intersections_of_sumsets.tex`).

## Overview

In general additive semigroups and discrete groups such as `ℤ`, `h`-fold sumsets need not commute
with countable intersections of decreasing sequences of subsets. Section 3 of `arXiv:2512.23574v3`
establishes that compactness restores exact commutation in Hausdorff locally compact abelian
groups, specializes the result to finite-dimensional Euclidean spaces `ℝ^d`, and deduces Haar
measure continuity for iterated sumsets of decreasing compact sequences.

We formalize all theorems of Section 3 together with hypothesis-sharpness and intended-domain
non-vacuity witnesses:

1. **Locally compact abelian sumset intersections**: `thm7_lca_iterAdd_iInter_eq` proves
   `Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q)` for every `h : ℕ+` whenever `A_q : ℕ+ → Set G`
   is an antitone sequence of compact subsets of a Hausdorff locally compact topological abelian
   group `G` with `⋂ q, A_q q = A`, accompanied by `thm7_non_hausdorff_sharpness` (showing
   `[T2Space G]` is essential on `(ℤ, ⊤)`) and `thm7_nonempty_witness_real` on `ℝ`.
2. **Euclidean specialization**: `thm8_euclidean_iterAdd_iInter_eq` specializes the commutation
   identity to `EuclideanSpace ℝ (Fin d)` for arbitrary dimension `d : ℕ`, accompanied by the
   planar closed-disk witness `thm8_euclidean_closedBall_witness` in `EuclideanSpace ℝ (Fin 2)`.
3. **Haar measure continuity and automatic monotonicity**: `antitone_of_measure_iterAdd` and
   `antitone_of_measureReal_iterAdd` show that `Antitone θq` is an automatic consequence of
   `Antitone A_q` and the measure assignments `μ (Set.iterAdd h (A_q q)) = θq q`, while
   `thm9_haar_measure_iterAdd_iInter_eq` and `thm9_haar_measureReal_iterAdd_iInter_eq` establish
   `μ (Set.iterAdd h A) = θ` and `μ.real (Set.iterAdd h A) = θ` without requiring `Antitone θq` as
   an extra hypothesis, witnessed on `(ℝ, MeasureTheory.volume)` by `thm9_haar_witness_real`.

## Main declarations

* `Papers.arxiv_2512_23574.thm7_lca_iterAdd_iInter_eq`: commutation of `Set.iterAdd h` with
  intersections of antitone sequences of compact sets in Hausdorff locally compact abelian groups.
* `Papers.arxiv_2512_23574.thm7_non_hausdorff_sharpness`: non-Hausdorff counterexample on
  `(ℤ, ⊤)` showing `[T2Space G]` cannot be dropped even when `[LocallyCompactSpace G]` holds.
* `Papers.arxiv_2512_23574.thm7_nonempty_witness_real`: concrete nonempty compact-interval
  witness `A_q q = [0, 1 + 1 / q]` with intersection `[0, 1]` in `ℝ`.
* `Papers.arxiv_2512_23574.thm8_euclidean_iterAdd_iInter_eq`: commutation of `Set.iterAdd h`
  with intersections of antitone sequences of compact subsets of `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2512_23574.thm8_euclidean_closedBall_witness`: genuine nonempty planar
  closed-ball witness in `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2512_23574.antitone_of_measure_iterAdd`,
  `Papers.arxiv_2512_23574.antitone_of_measureReal_iterAdd`: automatic monotonicity
  `Antitone θq` of iterated-sumset measures for antitone sequences of sets.
* `Papers.arxiv_2512_23574.thm9_haar_measure_iterAdd_iInter_eq`,
  `Papers.arxiv_2512_23574.thm9_haar_measureReal_iterAdd_iInter_eq`: Haar-measure continuity
  `μ (Set.iterAdd h A) = θ` and `μ.real (Set.iterAdd h A) = θ` for intersections of antitone
  compact sequences in Hausdorff locally compact abelian groups.
* `Papers.arxiv_2512_23574.thm9_haar_witness_real`: joint non-vacuity witness on
  `(ℝ, MeasureTheory.volume)` verifying Haar-measure convergence and `Antitone θq`.

## Source correspondence

* `Intersections_of_sumsets.tex`:
  - Theorem 7 (lines 580–649):
    `Papers.arxiv_2512_23574.thm7_lca_iterAdd_iInter_eq`,
    `Papers.arxiv_2512_23574.thm7_non_hausdorff_sharpness`,
    `Papers.arxiv_2512_23574.thm7_nonempty_witness_real`.
  - Theorem 8 (lines 654–665):
    `Papers.arxiv_2512_23574.thm8_euclidean_iterAdd_iInter_eq`,
    `Papers.arxiv_2512_23574.thm8_euclidean_closedBall_witness`.
  - Theorem 9 (lines 669–692):
    `Papers.arxiv_2512_23574.antitone_of_measure_iterAdd`,
    `Papers.arxiv_2512_23574.antitone_of_measureReal_iterAdd`,
    `Papers.arxiv_2512_23574.thm9_haar_measure_iterAdd_iInter_eq`,
    `Papers.arxiv_2512_23574.thm9_haar_measureReal_iterAdd_iInter_eq`,
    `Papers.arxiv_2512_23574.thm9_haar_witness_real`.
-/

public section

namespace Papers.arxiv_2512_23574

open Filter MeasureTheory
open scoped Pointwise Topology NNReal ENNReal

/-! ### 1. Sumset Intersections in Locally Compact Abelian Groups -/

/-- In any Hausdorff locally compact topological abelian group `G`, if `A_q : ℕ+ → Set G` is an
antitone sequence of compact subsets with intersection `⋂ q, A_q q = A`, then the `h`-fold sumset
commutes with the intersection (`Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q)`) for every positive
integer `h : ℕ+`. -/
theorem thm7_lca_iterAdd_iInter_eq {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] {A : Set G}
    {A_q : ℕ+ → Set G} (hanti : Antitone A_q) (hcomp : ∀ q, IsCompact (A_q q))
    (hinter : ⋂ q, A_q q = A) :
    ∀ h : ℕ+, Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q) := by
  intro h
  refine Set.Subset.antisymm (hinter ▸ Set.iterAdd_iInter_subset A_q h) fun x hx ↦ ?_
  rw [Set.mem_iInter] at hx
  have hrep : ∀ q : ℕ+, ∃ f : Fin h → G, (∀ i, f i ∈ A_q q) ∧ ∑ i, f i = x :=
    fun q ↦ Set.mem_iterAdd_iff_exists_fin_sum.mp (hx q)
  choose fq hfq_mem hfq_sum using hrep
  let U : Ultrafilter ℕ+ := Ultrafilter.of atTop
  let F : Ultrafilter (Fin h → G) := U.map fq
  have hF_prin : (F : Filter (Fin h → G)) ≤ Filter.principal (Set.univ.pi fun _ ↦ A_q 1) := by
    rw [Filter.le_principal_iff]
    exact Filter.mem_map.mpr (Filter.mem_of_superset Filter.univ_mem fun q _ i _ ↦
      hanti one_le (hfq_mem q i))
  obtain ⟨g, -, hg_nhds⟩ :=
    (isCompact_univ_pi fun _ : Fin h ↦ hcomp 1).ultrafilter_le_nhds F hF_prin
  have hsum_cont : Continuous (fun v : Fin h → G ↦ ∑ i, v i) := by
    have hfn : (fun v : Fin h → G ↦ ∑ i, v i) = Set.tupleAdd :=
      funext fun v ↦ (Set.tupleAdd_eq_sum v).symm
    rw [hfn]
    exact Set.continuous_tupleAdd
  have hsum_lim1 : Tendsto (fun q ↦ ∑ i, fq q i) (U : Filter ℕ+) (𝓝 (∑ i, g i)) :=
    (hsum_cont.tendsto g).mono_left hg_nhds
  have hsum_lim2 : Tendsto (fun q ↦ ∑ i, fq q i) (U : Filter ℕ+) (𝓝 x) := by
    simpa only [hfq_sum] using tendsto_const_nhds
  have hg_sum : ∑ i, g i = x := tendsto_nhds_unique hsum_lim1 hsum_lim2
  refine Set.mem_iterAdd_iff_exists_fin_sum.mpr ⟨g, fun i ↦ ?_, hg_sum⟩
  by_contra hgi_notA
  have hA_closed : IsClosed A := hinter ▸ isClosed_iInter fun q ↦ (hcomp q).isClosed
  have hAc_nhds : Aᶜ ∈ 𝓝 (g i) := hA_closed.isOpen_compl.mem_nhds hgi_notA
  obtain ⟨K, hK_nhds, hK_sub, hK_comp⟩ := LocallyCompactSpace.local_compact_nhds (g i) Aᶜ hAc_nhds
  have hgi_lim : Tendsto (fun q ↦ fq q i) (U : Filter ℕ+) (𝓝 (g i)) :=
    ((continuous_apply i).tendsto g).mono_left hg_nhds
  have hfq_K : {q : ℕ+ | fq q i ∈ K} ∈ (U : Filter ℕ+) := hgi_lim hK_nhds
  let C : ℕ → Set G := fun n ↦ K ∩ A_q (Nat.succPNat n)
  have hC_anti : ∀ n, C (n + 1) ⊆ C n := fun n y ⟨hyK, hyA⟩ ↦
    ⟨hyK, hanti (Nat.succPNat_le_succPNat.mpr (Nat.le_succ n)) hyA⟩
  have hC_ne : ∀ n, (C n).Nonempty := by
    intro n
    have hge : {q : ℕ+ | Nat.succPNat n ≤ q} ∈ (U : Filter ℕ+) :=
      Ultrafilter.of_le atTop (Filter.mem_atTop (Nat.succPNat n))
    obtain ⟨q₁, hq₁K, hq₁ge⟩ := Filter.nonempty_of_mem (Filter.inter_mem hfq_K hge)
    exact ⟨fq q₁ i, hq₁K, hanti hq₁ge (hfq_mem q₁ i)⟩
  have hC_comp0 : IsCompact (C 0) := hK_comp.inter_right (hcomp (Nat.succPNat 0)).isClosed
  have hC_closed : ∀ n, IsClosed (C n) := fun n ↦
    hK_comp.isClosed.inter (hcomp (Nat.succPNat n)).isClosed
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hC_anti hC_ne hC_comp0 hC_closed
  rw [Set.mem_iInter] at hy
  have hyA : y ∈ A := hinter ▸ Set.mem_iInter.mpr fun q ↦ by
    have hm := (hy q.natPred).2
    rwa [PNat.succPNat_natPred] at hm
  exact hK_sub (hy 0).1 hyA

/-- Sharpness of `[T2Space G]` in `thm7_lca_iterAdd_iInter_eq`: equipping `ℤ` with the indiscrete
topology `⊤` yields a non-Hausdorff locally compact topological abelian group and an antitone
sequence of nonempty compact subsets whose `2`-fold sumset fails to commute with the intersection.
-/
theorem thm7_non_hausdorff_sharpness :
    @IsTopologicalAddGroup ℤ ⊤ _ ∧ @LocallyCompactSpace ℤ ⊤ ∧ ¬ @T2Space ℤ ⊤ ∧
      ∃ A_q : ℕ+ → Set ℤ, Antitone A_q ∧ (∀ q, (A_q q).Nonempty ∧ @IsCompact ℤ ⊤ (A_q q)) ∧
        Set.iterAdd 2 (⋂ q, A_q q) ≠ ⋂ q, Set.iterAdd 2 (A_q q) := by
  obtain ⟨A_q, hcont_add, hanti, hcomp, hne⟩ := Set.exists_antitone_isCompact_top_iterAdd_iInter_ne
  have htop_grp : @IsTopologicalAddGroup ℤ ⊤ _ :=
    @IsTopologicalAddGroup.mk ℤ ⊤ _ hcont_add (@ContinuousNeg.mk ℤ ⊤ _ (@continuous_top ℤ ℤ _ ⊤))
  have huniv_comp : @IsCompact ℤ ⊤ Set.univ := by
    intro f hf _
    refine ⟨0, trivial, ?_⟩
    have hnhds : @nhds ℤ ⊤ 0 = ⊤ := by
      rw [eq_top_iff]
      intro U hU
      rw [@mem_nhds_iff ℤ ⊤] at hU
      obtain ⟨V, hVU, hVo, hxV⟩ := hU
      rcases (@TopologicalSpace.isOpen_top_iff ℤ V).mp hVo with rfl | rfl
      · exact absurd hxV (Set.notMem_empty 0)
      · exact Filter.mem_top.mpr (Set.eq_univ_of_univ_subset hVU)
    simpa [ClusterPt, hnhds] using hf
  have hloc_comp : @LocallyCompactSpace ℤ ⊤ := by
    refine @LocallyCompactSpace.mk ℤ ⊤ fun x N hN ↦
      ⟨Set.univ, @Filter.univ_mem _ (@nhds ℤ ⊤ x), ?_, huniv_comp⟩
    rw [@mem_nhds_iff ℤ ⊤] at hN
    obtain ⟨V, hVN, hVo, hxV⟩ := hN
    rcases (@TopologicalSpace.isOpen_top_iff ℤ V).mp hVo with rfl | rfl
    · exact absurd hxV (Set.notMem_empty x)
    · exact hVN
  have hnot_t2 : ¬ @T2Space ℤ ⊤ := by
    intro ht2
    obtain ⟨U, V, hUo, _, h0U, h1V, hdisj⟩ := @T2Space.t2 ℤ ⊤ ht2 0 1 zero_ne_one
    rcases (@TopologicalSpace.isOpen_top_iff ℤ U).mp hUo with rfl | rfl
    · exact Set.notMem_empty 0 h0U
    · exact Set.disjoint_iff.mp hdisj ⟨trivial, h1V⟩
  refine ⟨htop_grp, hloc_comp, hnot_t2, A_q, hanti, fun q ↦ ⟨?_, hcomp q⟩, hne⟩
  by_contra hq_emp
  rw [Set.not_nonempty_iff_eq_empty] at hq_emp
  have hinter_emp : (⋂ r, A_q r) = ∅ :=
    Set.eq_empty_of_subset (Set.iInter_subset A_q q) hq_emp
  have hsum_emp : (⋂ r, Set.iterAdd 2 (A_q r)) = ∅ := by
    refine Set.eq_empty_of_subset (Set.iInter_subset (fun r ↦ Set.iterAdd 2 (A_q r)) q) ?_
    rw [hq_emp, Set.iterAdd_empty]
  apply hne
  rw [hinter_emp, Set.iterAdd_empty, hsum_emp]

/-- Concrete nonempty intended-domain witness for `thm7_lca_iterAdd_iInter_eq` on `ℝ`: the
shrinking compact intervals `A_q q = [0, 1 + 1 / q]` are nonempty, compact, and antitone with
nonempty intersection `A = [0, 1]`, and `Set.iterAdd h [0, 1] = ⋂ q, Set.iterAdd h (A_q q)` holds
for every `h : ℕ+`. -/
theorem thm7_nonempty_witness_real :
    let A_q : ℕ+ → Set ℝ := fun q ↦ Set.Icc 0 (1 + (q : ℝ)⁻¹)
    (Set.Icc (0 : ℝ) 1).Nonempty ∧
      (∀ q, (A_q q).Nonempty ∧ IsCompact (A_q q)) ∧
      Antitone A_q ∧
      (⋂ q, A_q q) = Set.Icc (0 : ℝ) 1 ∧
      ∀ h : ℕ+, Set.iterAdd h (Set.Icc (0 : ℝ) 1) = ⋂ q, Set.iterAdd h (A_q q) := by
  intro A_q
  obtain ⟨hanti, hcomp, hinter, -, -, -⟩ := MeasureTheory.volume_iterAdd_iInter_Icc_zero_witness 1
  have hA_ne : (Set.Icc (0 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr zero_le_one
  have hAq_ne : ∀ q : ℕ+, (A_q q).Nonempty ∧ IsCompact (A_q q) := fun q ↦
    ⟨Set.nonempty_Icc.mpr (by positivity), hcomp q⟩
  exact ⟨hA_ne, hAq_ne, hanti, hinter, thm7_lca_iterAdd_iInter_eq hanti hcomp hinter⟩

/-! ### 2. Euclidean Specialization (`ℝ^d`) -/

/-- For any dimension `d : ℕ` and any antitone sequence `A_q : ℕ+ → Set (EuclideanSpace ℝ (Fin d))`
of compact subsets of `ℝ^d` with intersection `⋂ q, A_q q = A`, the `h`-fold sumset commutes with
the intersection (`Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q)`) for every `h : ℕ+`. -/
theorem thm8_euclidean_iterAdd_iInter_eq {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    {A_q : ℕ+ → Set (EuclideanSpace ℝ (Fin d))} (hanti : Antitone A_q)
    (hcomp : ∀ q, IsCompact (A_q q)) (hinter : ⋂ q, A_q q = A) :
    ∀ h : ℕ+, Set.iterAdd h A = ⋂ q, Set.iterAdd h (A_q q) :=
  thm7_lca_iterAdd_iInter_eq hanti hcomp hinter

/-- Genuine higher-dimensional intended-domain witness in `EuclideanSpace ℝ (Fin 2)`: the closed
disks `A_q q = Metric.closedBall 0 (1 + 1 / q)` are nonempty, compact, and antitone with nonempty
intersection `Metric.closedBall 0 1`, and `Set.iterAdd h (Metric.closedBall 0 1)` equals
`⋂ q, Set.iterAdd h (A_q q)` for all `h : ℕ+`. -/
theorem thm8_euclidean_closedBall_witness :
    let A_q : ℕ+ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun q ↦ Metric.closedBall 0 (1 + (q : ℝ)⁻¹)
    (∀ q, (A_q q).Nonempty ∧ IsCompact (A_q q)) ∧
      (⋂ q, A_q q) = Metric.closedBall 0 1 ∧
      (⋂ q, A_q q).Nonempty ∧
      Antitone A_q ∧
      ∀ h : ℕ+, Set.iterAdd h (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        ⋂ q, Set.iterAdd h (A_q q) := by
  intro A_q
  have hne_comp : ∀ q, (A_q q).Nonempty ∧ IsCompact (A_q q) := fun q ↦
    ⟨Metric.nonempty_closedBall.mpr (by positivity), isCompact_closedBall 0 (1 + (q : ℝ)⁻¹)⟩
  have hanti : Antitone A_q := by
    intro p q hpq
    apply Metric.closedBall_subset_closedBall
    have hpq' : (p : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hpq
    have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.pos
    linarith [inv_anti₀ hppos hpq']
  have hinter : (⋂ q, A_q q) = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp only [A_q, Set.mem_iInter, Metric.mem_closedBall]
    refine ⟨fun hx ↦ ?_, fun hx q ↦ le_add_of_le_of_nonneg hx (by positivity)⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    have hle := hx ⟨n + 1, Nat.succ_pos n⟩
    have hinv : ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ)⁻¹ = 1 / ((n : ℝ) + 1) := by
      rw [one_div]
      norm_cast
    have hle' : dist x 0 ≤ 1 + 1 / ((n : ℝ) + 1) := hinv ▸ hle
    linarith
  have hinter_ne : (⋂ q, A_q q).Nonempty := by
    rw [hinter]
    exact Metric.nonempty_closedBall.mpr zero_le_one
  exact ⟨hne_comp, hinter, hinter_ne, hanti,
    thm8_euclidean_iterAdd_iInter_eq hanti (fun q ↦ (hne_comp q).2) hinter⟩

/-! ### 3. Haar Measure Continuity for Intersections of Sumsets -/

/-- If `A_q : ℕ+ → Set G` is antitone and `μ (Set.iterAdd h (A_q q)) = (θq q : ℝ≥0∞)` for a
measure `μ` on an additive measurable magma `G`, then `θq` is automatically antitone. -/
theorem antitone_of_measure_iterAdd {G : Type*} [Add G] [MeasurableSpace G] (μ : Measure G)
    {h : ℕ+} {θq : ℕ+ → ℝ≥0} {A_q : ℕ+ → Set G} (hanti : Antitone A_q)
    (hmeas : ∀ q, μ (Set.iterAdd h (A_q q)) = (θq q : ℝ≥0∞)) : Antitone θq := by
  intro p q hpq
  rw [← ENNReal.coe_le_coe, ← hmeas q, ← hmeas p]
  exact measure_mono (Set.iterAdd_mono h (hanti hpq))

/-- Real-valued Haar-measure counterpart of `antitone_of_measure_iterAdd`: if `A_q` is an antitone
sequence of compact sets in a topological abelian group with additive Haar measure `μ` and
`μ.real (Set.iterAdd h (A_q q)) = θq q` for all `q`, then `θq` is antitone. -/
theorem antitone_of_measureReal_iterAdd {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    {h : ℕ+} {θq : ℕ+ → ℝ≥0} {A_q : ℕ+ → Set G} (hanti : Antitone A_q)
    (hcomp : ∀ q, IsCompact (A_q q))
    (hmeas : ∀ q, μ.real (Set.iterAdd h (A_q q)) = (θq q : ℝ)) : Antitone θq := by
  intro p q hpq
  rw [← NNReal.coe_le_coe, ← hmeas q, ← hmeas p]
  exact ENNReal.toReal_mono (((hcomp p).iterAdd h).measure_lt_top.ne)
    (measure_mono (Set.iterAdd_mono h (hanti hpq)))

/-- For any additive Haar measure `μ` on a Borel Hausdorff locally compact topological abelian
group `G`, if `A_q : ℕ+ → Set G` is an antitone sequence of compact sets with `⋂ q, A_q q = A`
whose `h`-fold sumsets satisfy `μ (Set.iterAdd h (A_q q)) = θq q` with `θq → θ`, then
`μ (Set.iterAdd h A) = θ` and `μ.real (Set.iterAdd h A) = θ`. -/
theorem thm9_haar_measure_iterAdd_iInter_eq {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure] {h : ℕ+} {θ : ℝ≥0} {θq : ℕ+ → ℝ≥0}
    (htend : Tendsto θq atTop (𝓝 θ)) {A : Set G} {A_q : ℕ+ → Set G} (hanti : Antitone A_q)
    (hcomp : ∀ q, IsCompact (A_q q)) (hinter : ⋂ q, A_q q = A)
    (hmeas : ∀ q, μ (Set.iterAdd h (A_q q)) = (θq q : ℝ≥0∞)) :
    μ (Set.iterAdd h A) = (θ : ℝ≥0∞) ∧ μ.real (Set.iterAdd h A) = (θ : ℝ) := by
  rw [thm7_lca_iterAdd_iInter_eq hanti hcomp hinter h]
  have hS_anti : Antitone (fun q ↦ Set.iterAdd h (A_q q)) :=
    fun _ _ hpq ↦ Set.iterAdd_mono h (hanti hpq)
  have hS_meas : ∀ q, NullMeasurableSet (Set.iterAdd h (A_q q)) μ := fun q ↦
    ((hcomp q).iterAdd h).isClosed.measurableSet.nullMeasurableSet
  have hS_fin : ∃ q, μ (Set.iterAdd h (A_q q)) ≠ ∞ :=
    ⟨1, ((hcomp 1).iterAdd h).measure_lt_top.ne⟩
  have hlim1 : Tendsto (fun q ↦ μ (Set.iterAdd h (A_q q))) atTop
      (𝓝 (μ (⋂ q, Set.iterAdd h (A_q q)))) :=
    tendsto_measure_iInter_atTop hS_meas hS_anti hS_fin
  have hlim2 : Tendsto (fun q ↦ μ (Set.iterAdd h (A_q q))) atTop (𝓝 (θ : ℝ≥0∞)) := by
    simpa only [hmeas, Function.comp_def] using
      ENNReal.continuous_coe.continuousAt.tendsto.comp htend
  have heq : μ (⋂ q, Set.iterAdd h (A_q q)) = (θ : ℝ≥0∞) := tendsto_nhds_unique hlim1 hlim2
  refine ⟨heq, ?_⟩
  rw [Measure.real, heq, ENNReal.coe_toReal]

/-- Real-valued Haar-measure formulation of `thm9_haar_measure_iterAdd_iInter_eq`: if
`μ.real (Set.iterAdd h (A_q q)) = θq q` for an antitone sequence of compact sets `A_q` with
`⋂ q, A_q q = A` and `θq → θ`, then `μ (Set.iterAdd h A) = θ` and `μ.real (Set.iterAdd h A) = θ`. -/
theorem thm9_haar_measureReal_iterAdd_iInter_eq {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure] {h : ℕ+} {θ : ℝ≥0} {θq : ℕ+ → ℝ≥0}
    (htend : Tendsto θq atTop (𝓝 θ)) {A : Set G} {A_q : ℕ+ → Set G} (hanti : Antitone A_q)
    (hcomp : ∀ q, IsCompact (A_q q)) (hinter : ⋂ q, A_q q = A)
    (hmeas : ∀ q, μ.real (Set.iterAdd h (A_q q)) = (θq q : ℝ)) :
    μ (Set.iterAdd h A) = (θ : ℝ≥0∞) ∧ μ.real (Set.iterAdd h A) = (θ : ℝ) := by
  refine thm9_haar_measure_iterAdd_iInter_eq μ htend hanti hcomp hinter fun q ↦ ?_
  have hfin : μ (Set.iterAdd h (A_q q)) ≠ ⊤ := ((hcomp q).iterAdd h).measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin, ← Measure.real, hmeas q, ENNReal.ofReal_coe_nnreal]

/-- Joint non-vacuity witness on `(ℝ, MeasureTheory.volume)` for
`thm9_haar_measure_iterAdd_iInter_eq` and `antitone_of_measure_iterAdd`: for
`A_q q = [0, 1 + 1 / q]` and `θq q = h * (1 + 1 / q)`, Lebesgue measure is an additive Haar
measure, `θq` is antitone and converges to `h`, `volume (Set.iterAdd h (A_q q)) = θq q`, and
`volume (Set.iterAdd h [0, 1]) = h`. -/
theorem thm9_haar_witness_real (h : ℕ+) :
    let A_q : ℕ+ → Set ℝ := fun q ↦ Set.Icc 0 (1 + (q : ℝ)⁻¹)
    let θq : ℕ+ → ℝ≥0 := fun q ↦ ⟨(h : ℝ) * (1 + (q : ℝ)⁻¹), by positivity⟩
    (volume : Measure ℝ).IsAddHaarMeasure ∧
      Antitone A_q ∧
      (∀ q, (A_q q).Nonempty ∧ IsCompact (A_q q)) ∧
      (⋂ q, A_q q) = Set.Icc (0 : ℝ) 1 ∧
      Antitone θq ∧
      Tendsto θq atTop (𝓝 (h : ℝ≥0)) ∧
      (∀ q, volume (Set.iterAdd h (A_q q)) = (θq q : ℝ≥0∞)) ∧
      volume (Set.iterAdd h (Set.Icc (0 : ℝ) 1)) = (h : ℝ≥0∞) ∧
      volume.real (Set.iterAdd h (Set.Icc (0 : ℝ) 1)) = (h : ℝ) := by
  intro A_q θq
  obtain ⟨hanti, hcomp, hinter, -, -, -⟩ :=
    MeasureTheory.volume_iterAdd_iInter_Icc_zero_witness h
  have hAq_ne : ∀ q, (A_q q).Nonempty ∧ IsCompact (A_q q) := fun q ↦
    ⟨Set.nonempty_Icc.mpr (by positivity), hcomp q⟩
  have hmeas : ∀ q, volume (Set.iterAdd h (A_q q)) = (θq q : ℝ≥0∞) := by
    intro q
    rw [Set.iterAdd_Icc_zero h (by positivity), Real.volume_Icc, sub_zero,
      ENNReal.ofReal_eq_coe_nnreal]
    rfl
  have hθ_anti : Antitone θq := antitone_of_measure_iterAdd volume hanti hmeas
  have htend : Tendsto θq atTop (𝓝 (h : ℝ≥0)) := by
    rw [← NNReal.tendsto_coe]
    have hval : Tendsto (fun q : ℕ+ ↦ (q : ℕ)) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun n ↦
        ⟨Nat.succPNat n, fun q hq ↦ by
          rw [← PNat.coe_le_coe, Nat.succPNat_coe] at hq
          omega⟩
    have hinv : Tendsto (fun q : ℕ+ ↦ (q : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hval)
    have hlim : Tendsto (fun q : ℕ+ ↦ (h : ℝ) * (1 + (q : ℝ)⁻¹)) atTop (𝓝 ((h : ℝ) * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hinv)
    have hlim' : Tendsto (fun q : ℕ+ ↦ (h : ℝ) * (1 + (q : ℝ)⁻¹)) atTop
        (𝓝 (((h : ℕ) : ℝ≥0) : ℝ)) := by
      simpa only [add_zero, mul_one, NNReal.coe_natCast] using hlim
    exact hlim'
  obtain ⟨hvol, hreal⟩ :=
    thm9_haar_measure_iterAdd_iInter_eq volume htend hanti hcomp hinter hmeas
  exact ⟨inferInstance, hanti, hAq_ne, hinter, hθ_anti, htend, hmeas, hvol, hreal⟩

end Papers.arxiv_2512_23574
