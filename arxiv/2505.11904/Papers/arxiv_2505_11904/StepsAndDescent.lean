module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Mahon, Mirella Lapata, "K*-Means: A
   Parameter-free Clustering Algorithm", arXiv:2505.11904 (v1),
   https://arxiv.org/abs/2505.11904v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11904.MDLObjective

/-!
# Algorithm Steps and Monotone MDL Descent for $k^*$-Means

Formalizes the four per-cycle operations of $k^*$-means (`assign`, `update`, `maybe-split`, and
`maybe-merge`) from Section 3.2 (Algorithms 1–3) and the monotone
MDL descent lemmas of Appendix C of Mahon and Lapata (`arXiv:2505.11904v1`).

## Main declarations

- `Papers.arxiv_2505_11904.voronoiPartition`: `Finpartition S` induced by a cluster assignment
  map `assign : κ → Finset κ`.
- `Papers.arxiv_2505_11904.voronoiCentroidMap`: canonical centroid table mapping each nonempty
  Voronoi cell `voronoiCluster S assign A` to `μ A`.
- `Papers.arxiv_2505_11904.mdlStateCost_voronoiPartition_le`,
  `mdlStateCost_voronoiPartition_lt_of_reassigned`: **Lemma 1**, proving monotone decrease of
  the MDL cost on each `assign`
  step and strict decrease whenever at least one point is reassigned under strict tie-breaking.
- `Papers.arxiv_2505_11904.mdlStateCost_update_le`,
  `mdlStateCost_update_lt_of_ne`: **Lemma 2**, proving monotone decrease of the MDL cost on each
  `update`
  step and strict decrease whenever at least one cluster centroid changes.
- `Papers.arxiv_2505_11904.mdlObjective_lloydStep_le`,
  `Papers.arxiv_2505_11904.mdlObjective_lloydStep_lt_of_ne`: combined `assign` + `update` Lloyd
  descent on `mdlObjective`.
- `Papers.arxiv_2505_11904.splitPart`, `Papers.arxiv_2505_11904.splitPart_mdlObjective_sub`:
  exact partition split operator and exact MDL objective difference formula.
- `Papers.arxiv_2505_11904.mergeParts`, `Papers.arxiv_2505_11904.mergeParts_mdlObjective_sub`:
  exact partition merge operator and exact MDL objective difference formula.
- `Papers.arxiv_2505_11904.IsMaybeSplitStep`, `Papers.arxiv_2505_11904.IsMaybeMergeStep`,
  `Papers.arxiv_2505_11904.IsMaybeSplitStep.mdlObjective_lt_of_ne`,
  `Papers.arxiv_2505_11904.IsMaybeMergeStep.mdlObjective_lt_of_ne`: MDL-decreasing `maybe-split`
  and `maybe-merge` transition relations.

## Source correspondence (`main.tex`, `arXiv:2505.11904v1`)

- Section 3.2, Algorithm 1:
  `voronoiPartition`, `splitPart`, `mergeParts`, `IsMaybeSplitStep`, `IsMaybeMergeStep`.
- Section 3.2.1 & Algorithm 2: `splitPart_mdlObjective_sub`.
- Section 3.2.2 & Algorithm 3: `mergeParts_mdlObjective_sub`.
- Appendix C Lemma 1: `mdlStateCost_voronoiPartition_le`,
  `mdlStateCost_voronoiPartition_lt_of_reassigned`.
- Appendix C Lemma 2: `mdlStateCost_update_le`,
  `mdlStateCost_update_lt_of_ne`.

## Formalization Notes
See `README.md#formalization-notes` for discrepancies between the heuristic cost-change
approximations in Section 3.2.1/3.2.2 and Algorithms 2–3 versus the exact MDL objective difference
used in Appendix C.
-/

public section

namespace Papers.arxiv_2505_11904

open ProbabilityTheory

section VoronoiAssign

variable {κ α : Type*} [DecidableEq κ] [DecidableEq α]

/-- The `Finpartition S` formed by the nonempty assignment fibers `voronoiCluster S assign c`
for `c ∈ S.image assign`. -/
@[expose, nolint defsWithUnderscore]
def voronoiPartition (S : Finset κ) (assign : κ → α) : Finpartition S :=
  Finpartition.ofExistsUnique
    ((S.image assign).image (voronoiCluster S assign))
    (fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨c, _, rfl⟩
      exact Finset.filter_subset _ S)
    (fun y hy ↦ by
      refine ⟨voronoiCluster S assign (assign y),
        ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy),
          (mem_voronoiCluster_iff S assign (assign y) y).mpr ⟨hy, rfl⟩⟩, ?_⟩
      rintro t ⟨ht, hyt⟩
      rcases Finset.mem_image.mp ht with ⟨c, _, rfl⟩
      rw [(mem_voronoiCluster_iff S assign c y).mp hyt |>.2])
    (fun hemp ↦ by
      rcases Finset.mem_image.mp hemp with ⟨c, hc, hvc⟩
      rcases Finset.mem_image.mp hc with ⟨y, hy, rfl⟩
      have hymem : y ∈ voronoiCluster S assign (assign y) :=
        (mem_voronoiCluster_iff S assign (assign y) y).mpr ⟨hy, rfl⟩
      rw [hvc] at hymem
      exact Finset.notMem_empty y hymem)

/-- Characterization of the parts of `voronoiPartition S assign`. -/
lemma voronoiPartition_parts (S : Finset κ) (assign : κ → α) :
    (voronoiPartition S assign).parts = (S.image assign).image (voronoiCluster S assign) := rfl

omit [DecidableEq κ] in
/-- `voronoiCluster S assign` is injective on `S.image assign`, since every fiber of a point in
`S` is nonempty and determines its label uniquely. -/
lemma voronoiCluster_injOn_image (S : Finset κ) (assign : κ → α) :
    Set.InjOn (voronoiCluster S assign) (S.image assign : Set α) := by
  intro c₁ hc₁ c₂ hc₂ heq
  rcases Finset.mem_image.mp hc₁ with ⟨y, hy, rfl⟩
  have hymem : y ∈ voronoiCluster S assign (assign y) :=
    (mem_voronoiCluster_iff S assign (assign y) y).mpr ⟨hy, rfl⟩
  rw [heq, mem_voronoiCluster_iff] at hymem
  exact hymem.2

/-- The number of parts in `voronoiPartition S assign` equals `(S.image assign).card`. -/
theorem voronoiPartition_parts_card (S : Finset κ) (assign : κ → α) :
    (voronoiPartition S assign).parts.card = (S.image assign).card := by
  rw [voronoiPartition_parts, Finset.card_image_of_injOn (voronoiCluster_injOn_image S assign)]

/-- When `assign` maps every element of `S` into `C`, `voronoiPartition S assign` has at most
`C.card` clusters. -/
theorem voronoiPartition_parts_card_le {S : Finset κ} {C : Finset α} {assign : κ → α}
    (hassign : ∀ y ∈ S, assign y ∈ C) :
    (voronoiPartition S assign).parts.card ≤ C.card := by
  rw [voronoiPartition_parts_card]
  exact Finset.card_le_card (Finset.image_subset_iff.mpr hassign)

/-- If every point of `S` is assigned to its existing cluster `P.part y`, then
`voronoiPartition S P.part = P`. -/
theorem voronoiPartition_part_eq_self (S : Finset κ) (P : Finpartition S) :
    voronoiPartition S P.part = P := by
  apply Finpartition.ext
  ext A
  simp only [voronoiPartition_parts, Finset.mem_image]
  constructor
  · rintro ⟨B, ⟨y, hy, rfl⟩, rfl⟩
    have hcell : voronoiCluster S P.part (P.part y) = P.part y := by
      ext z
      rw [mem_voronoiCluster_iff]
      refine ⟨fun hz ↦ hz.2 ▸ P.mem_part_self.mpr hz.1, fun hz ↦ ?_⟩
      have hzS : z ∈ S := P.part_subset y hz
      obtain ⟨C, _, huniq⟩ := P.existsUnique_mem hzS
      have h1 := huniq (P.part z) ⟨P.part_mem.mpr hzS, P.mem_part_self.mpr hzS⟩
      have h2 := huniq (P.part y) ⟨P.part_mem.mpr hy, hz⟩
      exact ⟨hzS, h1.trans h2.symm⟩
    rw [hcell]
    exact P.part_mem.mpr hy
  · intro hA
    obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hA
    have hyS : y ∈ S := P.subset hA hy
    obtain ⟨C, _, huniq⟩ := P.existsUnique_mem hyS
    have hpart : P.part y = A :=
      (huniq (P.part y) ⟨P.part_mem.mpr hyS, P.mem_part_self.mpr hyS⟩).trans
        (huniq A ⟨hA, hy⟩).symm
    refine ⟨A, ⟨y, hyS, hpart⟩, ?_⟩
    ext z
    rw [mem_voronoiCluster_iff]
    refine ⟨fun hz ↦ hz.2 ▸ P.mem_part_self.mpr hz.1, fun hz ↦ ?_⟩
    have hzS : z ∈ S := P.subset hA hz
    obtain ⟨D, _, huniq'⟩ := P.existsUnique_mem hzS
    exact ⟨hzS, (huniq' (P.part z) ⟨P.part_mem.mpr hzS, P.mem_part_self.mpr hzS⟩).trans
      (huniq' A ⟨hA, hz⟩).symm⟩

/-- If `voronoiPartition S assign ≠ P`, then at least one point `y ∈ S` was reassigned
(`assign y ≠ P.part y`). -/
theorem exists_reassigned_of_voronoiPartition_ne {S : Finset κ} {P : Finpartition S}
    {assign : κ → Finset κ} (hne : voronoiPartition S assign ≠ P) :
    ∃ y ∈ S, assign y ≠ P.part y := by
  by_contra hall
  push Not at hall
  apply hne
  have heq : voronoiPartition S assign = voronoiPartition S P.part := by
    apply Finpartition.ext
    ext A
    simp only [voronoiPartition_parts, Finset.mem_image]
    constructor
    · rintro ⟨B, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨P.part y, ⟨y, hy, rfl⟩, ?_⟩
      ext z
      simp only [mem_voronoiCluster_iff]
      refine ⟨fun ⟨hz, hza⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, hzp⟩ ↦ ⟨hz, ?_⟩⟩
      · rw [hall z hz, hall y hy, hza]
      · rw [← hall z hz, ← hall y hy, hzp]
    · rintro ⟨B, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨assign y, ⟨y, hy, rfl⟩, ?_⟩
      ext z
      simp only [mem_voronoiCluster_iff]
      refine ⟨fun ⟨hz, hzp⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, hza⟩ ↦ ⟨hz, ?_⟩⟩
      · rw [← hall z hz, ← hall y hy, hzp]
      · rw [hall z hz, hall y hy, hza]
  exact heq.trans (voronoiPartition_part_eq_self S P)

end VoronoiAssign

section Lemma1AndLemma2

variable {κ E : Type*} [DecidableEq κ] [NormedAddCommGroup E]

/-- Canonical centroid table for the cells of `voronoiPartition S assign`, assigning `μ (assign y)`
to the cell `voronoiCluster S assign (assign y)` containing `y`. -/
@[nolint defsWithUnderscore]
noncomputable def voronoiCentroidMap (assign : κ → Finset κ) (μ : Finset κ → E)
    (B : Finset κ) : E :=
  if h : B.Nonempty then μ (assign h.choose) else 0

/-- On every nonempty cell `voronoiCluster S assign c`, `voronoiCentroidMap` evaluates to `μ c`. -/
lemma voronoiCentroidMap_voronoiCluster {S : Finset κ} {assign : κ → Finset κ}
    {μ : Finset κ → E} {c : Finset κ} (hc : c ∈ S.image assign) :
    voronoiCentroidMap assign μ (voronoiCluster S assign c) = μ c := by
  rcases Finset.mem_image.mp hc with ⟨y, hy, rfl⟩
  have hne : (voronoiCluster S assign (assign y)).Nonempty :=
    ⟨y, (mem_voronoiCluster_iff S assign (assign y) y).mpr ⟨hy, rfl⟩⟩
  rw [voronoiCentroidMap, dite_eq_left_of_eq_true (eq_true hne)]
  have hmem := (mem_voronoiCluster_iff S assign (assign y) hne.choose).mp hne.choose_spec
  rw [hmem.2]

/-- `partitionWCSS` over `(voronoiPartition S assign).parts` with `voronoiCentroidMap` equals
the pointwise sum $\sum_{y \in S} \|x_y - \mu(\mathrm{assign}(y))\|^2$. -/
private lemma partitionWCSS_voronoiPartition_eq_sum (S : Finset κ) (assign : κ → Finset κ)
    (x : κ → E) (μ : Finset κ → E) :
    partitionWCSS (voronoiPartition S assign).parts id x (voronoiCentroidMap assign μ) =
      ∑ y ∈ S, ‖x y - μ (assign y)‖ ^ 2 := by
  have hpart := isClusterPartition_of_finpartition (voronoiPartition S assign)
  have hV := isClusterPartition_voronoiCluster (S := S) (C := S.image assign)
    (fun y hy ↦ Finset.mem_image_of_mem assign hy)
  rw [partitionWCSS_apply, voronoiPartition_parts,
    Finset.sum_image (fun c₁ hc₁ c₂ hc₂ h ↦ voronoiCluster_injOn_image S assign hc₁ hc₂ h),
    hV.sum_biUnion (fun y ↦ ‖x y - μ (assign y)‖ ^ 2)]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [id_eq, clusterWCSS_apply, voronoiCentroidMap_voronoiCluster hc]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [(mem_voronoiCluster_iff S assign c y).mp hy |>.2]

/-- `partitionWCSS` over `P.parts` with `μ` equals the pointwise sum
$\sum_{y \in S} \|x_y - \mu(P.\mathrm{part}\;y)\|^2$. -/
private lemma partitionWCSS_eq_sum_part {S : Finset κ} (P : Finpartition S)
    (x : κ → E) (μ : Finset κ → E) :
    partitionWCSS P.parts id x μ = ∑ y ∈ S, ‖x y - μ (P.part y)‖ ^ 2 := by
  have hpart := isClusterPartition_of_finpartition P
  rw [hpart.sum_biUnion (fun y ↦ ‖x y - μ (P.part y)‖ ^ 2), partitionWCSS_apply]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [id_eq, clusterWCSS_apply]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hyS : y ∈ S := P.subset hA hy
  obtain ⟨B, _, huniq⟩ := P.existsUnique_mem hyS
  have hpy : P.part y = A :=
    (huniq (P.part y) ⟨P.part_mem.mpr hyS, P.mem_part_self.mpr hyS⟩).trans
      (huniq A ⟨hA, hy⟩).symm
  rw [hpy]

/-- Monotonicity of model + index costs when the number of clusters satisfies `1 ≤ k' ≤ k` and
`0 ≤ d * m`. -/
private lemma model_add_index_cost_le {S : Finset κ} {P' P : Finpartition S}
    {d : ℕ} {m : ℝ} (hdm : 0 ≤ (d : ℝ) * m) (hcard : P'.parts.card ≤ P.parts.card) :
    mdlModelCost d m P' + mdlIndexCost P' ≤ mdlModelCost d m P + mdlIndexCost P := by
  rw [mdlModelCost_def, mdlModelCost_def, mdlIndexCost_def, mdlIndexCost_def]
  have hcard_real : (P'.parts.card : ℝ) ≤ (P.parts.card : ℝ) := Nat.cast_le.mpr hcard
  have hmodel : (P'.parts.card : ℝ) * (d : ℝ) * m ≤ (P.parts.card : ℝ) * (d : ℝ) * m := by
    calc (P'.parts.card : ℝ) * (d : ℝ) * m
        = (P'.parts.card : ℝ) * ((d : ℝ) * m) := by ring
      _ ≤ (P.parts.card : ℝ) * ((d : ℝ) * m) :=
          mul_le_mul_of_nonneg_right hcard_real hdm
      _ = (P.parts.card : ℝ) * (d : ℝ) * m := by ring
  have hidx : (S.card : ℝ) * Real.log (P'.parts.card : ℝ) ≤
      (S.card : ℝ) * Real.log (P.parts.card : ℝ) := by
    by_cases hS : S = ∅
    · subst hS; simp
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      have hP'ne : P'.parts.Nonempty := P'.parts_nonempty hSne.ne_empty
      have hpos : (0 : ℝ) < (P'.parts.card : ℝ) := Nat.cast_pos.mpr hP'ne.card_pos
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hcard_real) (Nat.cast_nonneg _)
  linarith

/-- **Appendix C, Lemma 1 (monotone part)**: at each `assign`
step mapping every `y ∈ S` to a nearest cluster in `P.parts`, the MDL state cost either decreases
or remains unchanged. -/
theorem mdlStateCost_voronoiPartition_le {d : ℕ} {m : ℝ} (hdm : 0 ≤ (d : ℝ) * m)
    {S : Finset κ} (P : Finpartition S) {assign : κ → Finset κ}
    (hassign : ∀ y ∈ S, assign y ∈ P.parts) (x : κ → E) (μ : Finset κ → E)
    (hvor : ∀ y ∈ S, ∀ A ∈ P.parts, ‖x y - μ (assign y)‖ ≤ ‖x y - μ A‖) :
    mdlStateCost d m S x (voronoiPartition S assign) (voronoiCentroidMap assign μ) ≤
      mdlStateCost d m S x P μ := by
  rw [mdlStateCost_def, mdlStateCost_def, partitionWCSS_voronoiPartition_eq_sum,
    partitionWCSS_eq_sum_part]
  have hmi := model_add_index_cost_le hdm (voronoiPartition_parts_card_le hassign)
  have hwcss : ∑ y ∈ S, ‖x y - μ (assign y)‖ ^ 2 ≤ ∑ y ∈ S, ‖x y - μ (P.part y)‖ ^ 2 := by
    refine Finset.sum_le_sum fun y hy ↦ ?_
    exact sq_le_sq'
      (by linarith [norm_nonneg (x y - μ (assign y)), norm_nonneg (x y - μ (P.part y))])
      (hvor y hy (P.part y) (P.part_mem.mpr hy))
  linarith

/-- **Appendix C, Lemma 1 (strict decrease part)**: if `assign`
breaks distance ties in favor of the current cluster `P.part y` and at least one point `y ∈ S`
is reassigned (`assign y ≠ P.part y`), then the MDL state cost strictly decreases. -/
theorem mdlStateCost_voronoiPartition_lt_of_reassigned {d : ℕ} {m : ℝ} (hdm : 0 ≤ (d : ℝ) * m)
    {S : Finset κ} (P : Finpartition S) {assign : κ → Finset κ}
    (hassign : ∀ y ∈ S, assign y ∈ P.parts) (x : κ → E) (μ : Finset κ → E)
    (hvor : ∀ y ∈ S, ∀ A ∈ P.parts, ‖x y - μ (assign y)‖ ≤ ‖x y - μ A‖)
    (htie : ∀ y ∈ S, assign y ≠ P.part y → ‖x y - μ (assign y)‖ < ‖x y - μ (P.part y)‖)
    (hre : ∃ y ∈ S, assign y ≠ P.part y) :
    mdlStateCost d m S x (voronoiPartition S assign) (voronoiCentroidMap assign μ) <
      mdlStateCost d m S x P μ := by
  rw [mdlStateCost_def, mdlStateCost_def, partitionWCSS_voronoiPartition_eq_sum,
    partitionWCSS_eq_sum_part]
  have hmi := model_add_index_cost_le hdm (voronoiPartition_parts_card_le hassign)
  have hwcss : ∑ y ∈ S, ‖x y - μ (assign y)‖ ^ 2 < ∑ y ∈ S, ‖x y - μ (P.part y)‖ ^ 2 := by
    refine Finset.sum_lt_sum (fun y hy ↦ ?_) ?_
    · exact sq_le_sq'
        (by linarith [norm_nonneg (x y - μ (assign y)), norm_nonneg (x y - μ (P.part y))])
        (hvor y hy (P.part y) (P.part_mem.mpr hy))
    · obtain ⟨y₀, hy₀, hne₀⟩ := hre
      refine ⟨y₀, hy₀, ?_⟩
      exact sq_lt_sq'
        (by linarith [norm_nonneg (x y₀ - μ (assign y₀)), htie y₀ hy₀ hne₀])
        (htie y₀ hy₀ hne₀)
  linarith

/-- **Appendix C, Lemma 2**: updating cluster centroids to
their empirical cluster means monotonically decreases `mdlStateCost`, and strictly decreases
`mdlStateCost` whenever at least one cluster centroid changes. -/
theorem mdlStateCost_update_le [InnerProductSpace ℝ E] (d : ℕ) (m : ℝ) (S : Finset κ)
    (x : κ → E) (P : Finpartition S) (μ : Finset κ → E) :
    mdlStateCost d m S x P (fun A ↦ A.centroid ℝ x) ≤ mdlStateCost d m S x P μ := by
  rw [← mdlObjective_eq_mdlStateCost_centroid]
  exact mdlObjective_le_mdlStateCost d m S x P μ

/-- Strict-decrease counterpart of **Lemma 2**: if any cluster
`A ∈ P.parts` has `μ A ≠ A.centroid ℝ x`, updating centroids strictly reduces `mdlStateCost`. -/
theorem mdlStateCost_update_lt_of_ne [InnerProductSpace ℝ E] (d : ℕ) (m : ℝ) (S : Finset κ)
    (x : κ → E) (P : Finpartition S) (μ : Finset κ → E)
    (hne : ∃ A ∈ P.parts, μ A ≠ A.centroid ℝ x) :
    mdlStateCost d m S x P (fun A ↦ A.centroid ℝ x) < mdlStateCost d m S x P μ := by
  have hle := mdlStateCost_update_le d m S x P μ
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [← mdlObjective_eq_mdlStateCost_centroid, mdlObjective_eq_mdlStateCost_iff] at heq
  obtain ⟨A, hA, hneA⟩ := hne
  exact hneA (heq A hA)

/-- Combined Lloyd (`assign` + `update`) monotone descent on `mdlObjective`: assigning points
to nearest empirical centroids and recomputing centroids never increases `mdlObjective`. -/
theorem mdlObjective_lloydStep_le [InnerProductSpace ℝ E] {d : ℕ} {m : ℝ}
    (hdm : 0 ≤ (d : ℝ) * m) {S : Finset κ} (P : Finpartition S) {assign : κ → Finset κ}
    (hassign : ∀ y ∈ S, assign y ∈ P.parts) (x : κ → E)
    (hvor : ∀ y ∈ S, ∀ A ∈ P.parts,
      ‖x y - (assign y).centroid ℝ x‖ ≤ ‖x y - A.centroid ℝ x‖) :
    mdlObjective d m S x (voronoiPartition S assign) ≤ mdlObjective d m S x P := by
  calc mdlObjective d m S x (voronoiPartition S assign)
      ≤ mdlStateCost d m S x (voronoiPartition S assign)
          (voronoiCentroidMap assign (fun A ↦ A.centroid ℝ x)) :=
        mdlObjective_le_mdlStateCost d m S x (voronoiPartition S assign) _
    _ ≤ mdlStateCost d m S x P (fun A ↦ A.centroid ℝ x) :=
        mdlStateCost_voronoiPartition_le hdm P hassign x (fun A ↦ A.centroid ℝ x) hvor
    _ = mdlObjective d m S x P :=
        (mdlObjective_eq_mdlStateCost_centroid d m S x P).symm

/-- Combined Lloyd (`assign` + `update`) strict descent on `mdlObjective`: whenever the
resulting partition differs from `P` under strict tie-breaking, `mdlObjective` strictly decreases.
-/
theorem mdlObjective_lloydStep_lt_of_ne [InnerProductSpace ℝ E] {d : ℕ} {m : ℝ}
    (hdm : 0 ≤ (d : ℝ) * m) {S : Finset κ} (P : Finpartition S) {assign : κ → Finset κ}
    (hassign : ∀ y ∈ S, assign y ∈ P.parts) (x : κ → E)
    (hvor : ∀ y ∈ S, ∀ A ∈ P.parts,
      ‖x y - (assign y).centroid ℝ x‖ ≤ ‖x y - A.centroid ℝ x‖)
    (htie : ∀ y ∈ S, assign y ≠ P.part y →
      ‖x y - (assign y).centroid ℝ x‖ < ‖x y - (P.part y).centroid ℝ x‖)
    (hne : voronoiPartition S assign ≠ P) :
    mdlObjective d m S x (voronoiPartition S assign) < mdlObjective d m S x P := by
  calc mdlObjective d m S x (voronoiPartition S assign)
      ≤ mdlStateCost d m S x (voronoiPartition S assign)
          (voronoiCentroidMap assign (fun A ↦ A.centroid ℝ x)) :=
        mdlObjective_le_mdlStateCost d m S x (voronoiPartition S assign) _
    _ < mdlStateCost d m S x P (fun A ↦ A.centroid ℝ x) :=
        mdlStateCost_voronoiPartition_lt_of_reassigned hdm P hassign x
          (fun A ↦ A.centroid ℝ x) hvor htie
          (exists_reassigned_of_voronoiPartition_ne hne)
    _ = mdlObjective d m S x P :=
        (mdlObjective_eq_mdlStateCost_centroid d m S x P).symm

end Lemma1AndLemma2

section SplitAndMerge

variable {κ : Type*} [DecidableEq κ]

/-- Split a cluster `A ∈ P.parts` into two nonempty disjoint subclusters `A₁, A₂` with
`A₁ ∪ A₂ = A`, producing a valid `Finpartition S` with `P.parts.card + 1` clusters. -/
@[expose, nolint defsWithUnderscore]
def splitPart {S : Finset κ} (P : Finpartition S) {A A₁ A₂ : Finset κ}
    (hA : A ∈ P.parts) (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty)
    (hdisj : Disjoint A₁ A₂) (hunion : A₁ ∪ A₂ = A) : Finpartition S :=
  Finpartition.ofExistsUnique
    (insert A₁ (insert A₂ (P.parts.erase A)))
    (fun B hB ↦ by
      simp only [Finset.mem_insert, Finset.mem_erase] at hB
      rcases hB with rfl | rfl | ⟨_, hBP⟩
      · exact Finset.Subset.trans (hunion ▸ Finset.subset_union_left) (P.subset hA)
      · exact Finset.Subset.trans (hunion ▸ Finset.subset_union_right) (P.subset hA)
      · exact P.subset hBP)
    (fun y hy ↦ by
      by_cases hyA : y ∈ A
      · have hy12 : y ∈ A₁ ∪ A₂ := hunion.symm ▸ hyA
        rcases Finset.mem_union.mp hy12 with hy1 | hy2
        · refine ⟨A₁, ⟨Finset.mem_insert_self _ _, hy1⟩, ?_⟩
          rintro B ⟨hB, hyB⟩
          simp only [Finset.mem_insert, Finset.mem_erase] at hB
          rcases hB with rfl | rfl | ⟨hneA, hBP⟩
          · rfl
          · exact False.elim (Finset.disjoint_left.mp hdisj hy1 hyB)
          · exact False.elim (hneA (P.eq_of_mem_parts hBP hA hyB hyA))
        · refine ⟨A₂, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hy2⟩, ?_⟩
          rintro B ⟨hB, hyB⟩
          simp only [Finset.mem_insert, Finset.mem_erase] at hB
          rcases hB with rfl | rfl | ⟨hneA, hBP⟩
          · exact False.elim (Finset.disjoint_left.mp hdisj hyB hy2)
          · rfl
          · exact False.elim (hneA (P.eq_of_mem_parts hBP hA hyB hyA))
      · obtain ⟨B₀, hB₀, hyB₀⟩ := P.exists_mem hy
        have hneA : B₀ ≠ A := fun heq ↦ hyA (heq ▸ hyB₀)
        refine ⟨B₀, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hneA, hB₀⟩)), hyB₀⟩, ?_⟩
        rintro B ⟨hB, hyB⟩
        simp only [Finset.mem_insert, Finset.mem_erase] at hB
        rcases hB with rfl | rfl | ⟨_, hBP⟩
        · exact False.elim (hyA (hunion ▸ Finset.mem_union.mpr (Or.inl hyB)))
        · exact False.elim (hyA (hunion ▸ Finset.mem_union.mpr (Or.inr hyB)))
        · exact P.eq_of_mem_parts hBP hB₀ hyB hyB₀)
    (fun hemp ↦ by
      simp only [Finset.mem_insert, Finset.mem_erase] at hemp
      rcases hemp with rfl | rfl | ⟨_, hBP⟩
      · exact h₁.ne_empty rfl
      · exact h₂.ne_empty rfl
      · exact P.empty_notMem_parts hBP)

/-- Parts of `splitPart` are `insert A₁ (insert A₂ (P.parts.erase A))`. -/
lemma splitPart_parts {S : Finset κ} (P : Finpartition S) {A A₁ A₂ : Finset κ}
    (hA : A ∈ P.parts) (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty)
    (hdisj : Disjoint A₁ A₂) (hunion : A₁ ∪ A₂ = A) :
    (splitPart P hA h₁ h₂ hdisj hunion).parts = insert A₁ (insert A₂ (P.parts.erase A)) := rfl

private lemma split_parts_notMem {S : Finset κ} (P : Finpartition S) {A A₁ A₂ : Finset κ}
    (hA : A ∈ P.parts) (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty)
    (hdisj : Disjoint A₁ A₂) (hunion : A₁ ∪ A₂ = A) :
    A₁ ≠ A₂ ∧ A₂ ∉ P.parts.erase A ∧ A₁ ∉ insert A₂ (P.parts.erase A) := by
  have h12 : A₁ ≠ A₂ := fun heq ↦ by
    obtain ⟨y, hy⟩ := h₁
    exact Finset.disjoint_left.mp hdisj hy (heq ▸ hy)
  have h2not : A₂ ∉ P.parts.erase A := by
    intro hmem
    obtain ⟨hneA, h2P⟩ := Finset.mem_erase.mp hmem
    obtain ⟨y, hy⟩ := h₂
    exact hneA (P.eq_of_mem_parts h2P hA hy (hunion ▸ Finset.mem_union.mpr (Or.inr hy)))
  have h1not : A₁ ∉ insert A₂ (P.parts.erase A) := by
    rw [Finset.mem_insert]
    rintro (rfl | hmem)
    · exact h12 rfl
    · obtain ⟨hneA, h1P⟩ := Finset.mem_erase.mp hmem
      obtain ⟨y, hy⟩ := h₁
      exact hneA (P.eq_of_mem_parts h1P hA hy (hunion ▸ Finset.mem_union.mpr (Or.inl hy)))
  exact ⟨h12, h2not, h1not⟩

/-- Splitting a cluster increases the cluster count by `1`. -/
theorem splitPart_parts_card {S : Finset κ} (P : Finpartition S) {A A₁ A₂ : Finset κ}
    (hA : A ∈ P.parts) (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty)
    (hdisj : Disjoint A₁ A₂) (hunion : A₁ ∪ A₂ = A) :
    (splitPart P hA h₁ h₂ hdisj hunion).parts.card = P.parts.card + 1 := by
  obtain ⟨_, h2not, h1not⟩ := split_parts_notMem P hA h₁ h₂ hdisj hunion
  rw [splitPart_parts, Finset.card_insert_of_notMem h1not, Finset.card_insert_of_notMem h2not,
    Finset.card_erase_of_mem hA]
  have hpos : 1 ≤ P.parts.card := Finset.card_pos.mpr ⟨A, hA⟩
  omega

/-- Exact change in `totalSumSq` under `splitPart`. -/
theorem splitPart_totalSumSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset κ} (P : Finpartition S) {A A₁ A₂ : Finset κ}
    (hA : A ∈ P.parts) (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty)
    (hdisj : Disjoint A₁ A₂) (hunion : A₁ ∪ A₂ = A) (x : κ → E) :
    totalSumSq (splitPart P hA h₁ h₂ hdisj hunion) x =
      totalSumSq P x - clusterSumSq A x + clusterSumSq A₁ x + clusterSumSq A₂ x := by
  obtain ⟨_, h2not, h1not⟩ := split_parts_notMem P hA h₁ h₂ hdisj hunion
  rw [totalSumSq_def, totalSumSq_def, splitPart_parts, Finset.sum_insert h1not,
    Finset.sum_insert h2not, ← Finset.sum_erase_add P.parts (fun B ↦ clusterSumSq B x) hA]
  ring

/-- **Exact Split MDL Cost Difference (Section 3.2.1 & Algorithm 2)**: splitting cluster `A` into
`(A₁, A₂)` changes `mdlObjective` by
$$dm + |S|\bigl(\log(k+1) - \log k\bigr) - \frac{1}{2}\bigl(Q(A) - (Q(A_1) + Q(A_2))\bigr).$$ -/
theorem splitPart_mdlObjective_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : ℕ) (m : ℝ) {S : Finset κ} (P : Finpartition S) {A A₁ A₂ : Finset κ}
    (hA : A ∈ P.parts) (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty)
    (hdisj : Disjoint A₁ A₂) (hunion : A₁ ∪ A₂ = A) (x : κ → E) :
    mdlObjective d m S x (splitPart P hA h₁ h₂ hdisj hunion) - mdlObjective d m S x P =
      (d : ℝ) * m +
        (S.card : ℝ) *
          (Real.log ((P.parts.card + 1 : ℕ) : ℝ) - Real.log (P.parts.card : ℝ)) -
        (clusterSumSq A x - (clusterSumSq A₁ x + clusterSumSq A₂ x)) / 2 := by
  rw [mdlObjective_def, mdlObjective_def, mdlModelCost_def, mdlModelCost_def,
    mdlIndexCost_def, mdlIndexCost_def, mdlResidualCost_def, mdlResidualCost_def,
    splitPart_parts_card, splitPart_totalSumSq, Nat.cast_add, Nat.cast_one]
  ring

/-- Merge two distinct clusters `A₁ ≠ A₂` in `P.parts` into `A₁ ∪ A₂`, producing a valid
`Finpartition S` with `P.parts.card - 1` clusters. -/
@[expose, nolint defsWithUnderscore]
def mergeParts {S : Finset κ} (P : Finpartition S) {A₁ A₂ : Finset κ}
    (h₁ : A₁ ∈ P.parts) (h₂ : A₂ ∈ P.parts) (_hne : A₁ ≠ A₂) : Finpartition S :=
  Finpartition.ofExistsUnique
    (insert (A₁ ∪ A₂) ((P.parts.erase A₁).erase A₂))
    (fun B hB ↦ by
      simp only [Finset.mem_insert, Finset.mem_erase] at hB
      rcases hB with rfl | ⟨_, _, hBP⟩
      · exact Finset.union_subset (P.subset h₁) (P.subset h₂)
      · exact P.subset hBP)
    (fun y hy ↦ by
      by_cases hy12 : y ∈ A₁ ∪ A₂
      · refine ⟨A₁ ∪ A₂, ⟨Finset.mem_insert_self _ _, hy12⟩, ?_⟩
        rintro B ⟨hB, hyB⟩
        simp only [Finset.mem_insert, Finset.mem_erase] at hB
        rcases hB with rfl | ⟨hne2, hne1, hBP⟩
        · rfl
        · rcases Finset.mem_union.mp hy12 with hy1 | hy2
          · exact False.elim (hne1 (P.eq_of_mem_parts hBP h₁ hyB hy1))
          · exact False.elim (hne2 (P.eq_of_mem_parts hBP h₂ hyB hy2))
      · obtain ⟨B₀, hB₀, hyB₀⟩ := P.exists_mem hy
        have hne1 : B₀ ≠ A₁ := fun heq ↦
          hy12 (Finset.mem_union.mpr (Or.inl (heq ▸ hyB₀)))
        have hne2 : B₀ ≠ A₂ := fun heq ↦
          hy12 (Finset.mem_union.mpr (Or.inr (heq ▸ hyB₀)))
        refine ⟨B₀, ⟨Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hB₀⟩⟩), hyB₀⟩, ?_⟩
        rintro B ⟨hB, hyB⟩
        simp only [Finset.mem_insert, Finset.mem_erase] at hB
        rcases hB with rfl | ⟨_, _, hBP⟩
        · exact False.elim (hy12 hyB)
        · exact P.eq_of_mem_parts hBP hB₀ hyB hyB₀)
    (fun hemp ↦ by
      simp only [Finset.mem_insert, Finset.mem_erase] at hemp
      rcases hemp with heq | ⟨_, _, hBP⟩
      · obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts h₁
        have hyu : y ∈ A₁ ∪ A₂ := Finset.mem_union.mpr (Or.inl hy)
        rw [← heq] at hyu
        exact Finset.notMem_empty y hyu
      · exact P.empty_notMem_parts hBP)

/-- Parts of `mergeParts` are `insert (A₁ ∪ A₂) ((P.parts.erase A₁).erase A₂)`. -/
lemma mergeParts_parts {S : Finset κ} (P : Finpartition S) {A₁ A₂ : Finset κ}
    (h₁ : A₁ ∈ P.parts) (h₂ : A₂ ∈ P.parts) (hne : A₁ ≠ A₂) :
    (mergeParts P h₁ h₂ hne).parts = insert (A₁ ∪ A₂) ((P.parts.erase A₁).erase A₂) := rfl

private lemma merge_union_notMem {S : Finset κ} (P : Finpartition S) {A₁ A₂ : Finset κ}
    (h₁ : A₁ ∈ P.parts) :
    A₁ ∪ A₂ ∉ (P.parts.erase A₁).erase A₂ := by
  intro hmem
  obtain ⟨_, hmem1⟩ := Finset.mem_erase.mp hmem
  obtain ⟨hne1, huP⟩ := Finset.mem_erase.mp hmem1
  obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts h₁
  exact hne1 (P.eq_of_mem_parts huP h₁ (Finset.mem_union.mpr (Or.inl hy)) hy)

/-- Merging two distinct clusters decreases the cluster count by `1`. -/
theorem mergeParts_parts_card {S : Finset κ} (P : Finpartition S) {A₁ A₂ : Finset κ}
    (h₁ : A₁ ∈ P.parts) (h₂ : A₂ ∈ P.parts) (hne : A₁ ≠ A₂) :
    (mergeParts P h₁ h₂ hne).parts.card = P.parts.card - 1 := by
  have hunot := merge_union_notMem (A₂ := A₂) P h₁
  have h2mem : A₂ ∈ P.parts.erase A₁ := Finset.mem_erase.mpr ⟨hne.symm, h₂⟩
  rw [mergeParts_parts, Finset.card_insert_of_notMem hunot, Finset.card_erase_of_mem h2mem,
    Finset.card_erase_of_mem h₁]
  have htwo : 2 ≤ P.parts.card :=
    Finset.one_lt_card.mpr ⟨A₁, h₁, A₂, h₂, hne⟩
  omega

/-- Exact change in `totalSumSq` under `mergeParts`. -/
theorem mergeParts_totalSumSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset κ} (P : Finpartition S) {A₁ A₂ : Finset κ}
    (h₁ : A₁ ∈ P.parts) (h₂ : A₂ ∈ P.parts) (hne : A₁ ≠ A₂) (x : κ → E) :
    totalSumSq (mergeParts P h₁ h₂ hne) x =
      totalSumSq P x - clusterSumSq A₁ x - clusterSumSq A₂ x + clusterSumSq (A₁ ∪ A₂) x := by
  have hunot := merge_union_notMem (A₂ := A₂) P h₁
  have h2mem : A₂ ∈ P.parts.erase A₁ := Finset.mem_erase.mpr ⟨hne.symm, h₂⟩
  rw [totalSumSq_def, totalSumSq_def, mergeParts_parts, Finset.sum_insert hunot,
    ← Finset.sum_erase_add P.parts (fun B ↦ clusterSumSq B x) h₁,
    ← Finset.sum_erase_add (P.parts.erase A₁) (fun B ↦ clusterSumSq B x) h2mem]
  ring

/-- **Exact Merge MDL Cost Difference (Section 3.2.2 & Algorithm 3)**: merging distinct clusters
`A₁, A₂` into `A₁ ∪ A₂` changes `mdlObjective` by
$$-dm - |S|\bigl(\log k - \log(k-1)\bigr)
  + \frac{1}{2}\bigl(Q(A_1 \cup A_2) - (Q(A_1) + Q(A_2))\bigr).$$
-/
theorem mergeParts_mdlObjective_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : ℕ) (m : ℝ) {S : Finset κ} (P : Finpartition S) {A₁ A₂ : Finset κ}
    (h₁ : A₁ ∈ P.parts) (h₂ : A₂ ∈ P.parts) (hne : A₁ ≠ A₂) (x : κ → E) :
    mdlObjective d m S x (mergeParts P h₁ h₂ hne) - mdlObjective d m S x P =
      -((d : ℝ) * m) -
        (S.card : ℝ) *
          (Real.log (P.parts.card : ℝ) - Real.log ((P.parts.card - 1 : ℕ) : ℝ)) +
        (clusterSumSq (A₁ ∪ A₂) x - (clusterSumSq A₁ x + clusterSumSq A₂ x)) / 2 := by
  rw [mdlObjective_def, mdlObjective_def, mdlModelCost_def, mdlModelCost_def,
    mdlIndexCost_def, mdlIndexCost_def, mdlResidualCost_def, mdlResidualCost_def,
    mergeParts_parts_card, mergeParts_totalSumSq]
  have htwo : 2 ≤ P.parts.card := Finset.one_lt_card.mpr ⟨A₁, h₁, A₂, h₂, hne⟩
  have hcast : ((P.parts.card - 1 : ℕ) : ℝ) = (P.parts.card : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ P.parts.card), Nat.cast_one]
  rw [hcast]
  ring

/-- Valid `maybe-split` step: either leaves `P` unchanged (`P' = P`) or splits a cluster of `P`
into two nonempty disjoint subclusters with strictly smaller `mdlObjective`. -/
@[expose, nolint defsWithUnderscore]
def IsMaybeSplitStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : ℕ) (m : ℝ) (S : Finset κ) (x : κ → E) (P P' : Finpartition S) : Prop :=
  P' = P ∨ ∃ (A A₁ A₂ : Finset κ) (hA : A ∈ P.parts) (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty)
    (hdisj : Disjoint A₁ A₂) (hunion : A₁ ∪ A₂ = A),
    P' = splitPart P hA h₁ h₂ hdisj hunion ∧ mdlObjective d m S x P' < mdlObjective d m S x P

/-- Any `maybe-split` transition monotonically decreases `mdlObjective`. -/
theorem IsMaybeSplitStep.mdlObjective_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} {m : ℝ} {S : Finset κ} {x : κ → E}
    {P P' : Finpartition S} (h : IsMaybeSplitStep d m S x P P') :
    mdlObjective d m S x P' ≤ mdlObjective d m S x P := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, _, _, hlt⟩
  · exact le_rfl
  · exact hlt.le

/-- Any non-trivial `maybe-split` transition (`P' ≠ P`) strictly decreases `mdlObjective`. -/
theorem IsMaybeSplitStep.mdlObjective_lt_of_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} {m : ℝ} {S : Finset κ} {x : κ → E}
    {P P' : Finpartition S} (h : IsMaybeSplitStep d m S x P P') (hne : P' ≠ P) :
    mdlObjective d m S x P' < mdlObjective d m S x P := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, _, _, hlt⟩
  · exact absurd rfl hne
  · exact hlt

/-- Valid `maybe-merge` step: either leaves `P` unchanged (`P' = P`) or merges two distinct
clusters of `P` with strictly smaller `mdlObjective`. -/
@[expose, nolint defsWithUnderscore]
def IsMaybeMergeStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : ℕ) (m : ℝ) (S : Finset κ) (x : κ → E) (P P' : Finpartition S) : Prop :=
  P' = P ∨ ∃ (A₁ A₂ : Finset κ) (h₁ : A₁ ∈ P.parts) (h₂ : A₂ ∈ P.parts) (hne : A₁ ≠ A₂),
    P' = mergeParts P h₁ h₂ hne ∧ mdlObjective d m S x P' < mdlObjective d m S x P

/-- Any `maybe-merge` transition monotonically decreases `mdlObjective`. -/
theorem IsMaybeMergeStep.mdlObjective_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} {m : ℝ} {S : Finset κ} {x : κ → E}
    {P P' : Finpartition S} (h : IsMaybeMergeStep d m S x P P') :
    mdlObjective d m S x P' ≤ mdlObjective d m S x P := by
  rcases h with rfl | ⟨_, _, _, _, _, _, hlt⟩
  · exact le_rfl
  · exact hlt.le

/-- Any non-trivial `maybe-merge` transition (`P' ≠ P`) strictly decreases `mdlObjective`. -/
theorem IsMaybeMergeStep.mdlObjective_lt_of_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} {m : ℝ} {S : Finset κ} {x : κ → E}
    {P P' : Finpartition S} (h : IsMaybeMergeStep d m S x P P') (hne : P' ≠ P) :
    mdlObjective d m S x P' < mdlObjective d m S x P := by
  rcases h with rfl | ⟨_, _, _, _, _, _, hlt⟩
  · exact absurd rfl hne
  · exact hlt

end SplitAndMerge

end Papers.arxiv_2505_11904
