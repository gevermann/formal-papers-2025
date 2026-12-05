module

public import Papers.arxiv_2501_18406.ConcurrentRays

/-!
# Ordinary Points on Three Concurrent Planar Lines

This module completes the formalization of Section 2 of Jan Florek, *On Dirac and Motzkin problem
in discrete geometry* (`arXiv:2501.18406v1`). Building on the canonical six-ray normalization,
dihedral symmetries, ordinary-line criteria, and inductive deletion construction from
`Papers.arxiv_2501_18406.ConcurrentRays`, we prove that every finite non-collinear point set
$\mathcal{X}$ distributed on three concurrent lines passing through a common point $A$ in a real
affine plane contains an ordinary point (equivalently, satisfies
$t_{\mathbb{R}}(\mathcal{X}) \ge \lceil |\mathcal{X}| / 2 \rceil$):

1. **Three non-successive open rays (`isOrdinaryPoint_or_of_subset_nonSuccessiveRays`)**: if
   $\mathcal{X} \subseteq p_1 \cup r_1 \cup q_2 \cup \{0\}$ contains $P_1 \in p_1$ and
   $R_1 \in r_1$, then either $P_1$ or $R_1$ is an ordinary point of $\mathcal{X}$.
2. **Two successive open rays (`isOrdinaryPoint_or_of_closest_stdRay_zero_one`)**: if $P_1 \in p_1$
   and $Q_1 \in q_1$ are the points of $\mathcal{X}$ on two successive hit open rays closest to $0$,
   strong induction on $|\mathcal{X}|$ across the degenerate unspanned-axis subcases, the crossing
   cases ($a$) and ($b$) (splitting on whether $\mathcal{X} \cap (0, B)$ is empty or has $k > 0$
   points), and the parallel case ($c$) establishes that $P_1$ or $Q_1$ is an ordinary point of
   $\mathcal{X}$.
3. **Coordinate-free and Euclidean main theorems and incident-line-number corollaries**: combining
   affine normalization and the cyclic ray dichotomy yields existence of an ordinary point and the
   lower bound $\lceil |\mathcal{X}| / 2 \rceil \le t_{\mathbb{R}}(\mathcal{X})$ both in arbitrary
   two-dimensional real affine spaces and in `EuclideanSpace ℝ (Fin 2)`.
4. **Concrete non-vacuity witnesses**: explicit $6$-point ($0 \notin \mathcal{X}$) and $7$-point
   ($0 \in \mathcal{X}$) non-collinear configurations on three pairwise distinct concurrent lines
   verifying joint satisfiability of all hypotheses.

## Main declarations

- **Non-successive and successive half-line theorems**:
  `Papers.arxiv_2501_18406.AffineSubspace.isOrdinaryPoint_or_of_subset_nonSuccessiveRays`,
  `Papers.arxiv_2501_18406.AffineSubspace.isOrdinaryPoint_or_of_closest_stdRay_zero_one`.
- **Ordinary-point existence on three concurrent lines**:
  `AffineSubspace.exists_isOrdinaryPoint_of_subset_three_concurrent_lines_of_finrank_two`,
  `Papers.arxiv_2501_18406.AffineSubspace.exists_isOrdinaryPoint_of_subset_three_concurrent_lines`.
- **Maximum incident-line-number corollaries**:
  `AffineSubspace.ceil_half_card_le_maxIncidentLines_of_subset_three_concurrent_lines`
  and
  `ceil_half_card_le_maxIncidentLines_of_subset_three_concurrent_lines_of_finrank_two`.
- **Concrete non-vacuity witnesses**:
  `Papers.arxiv_2501_18406.AffineSubspace.exists_three_concurrent_lines_witness_notMem_center`,
  `Papers.arxiv_2501_18406.AffineSubspace.exists_three_concurrent_lines_witness_mem_center`.

## Source correspondence

Corresponds to Jan Florek, `arXiv:2501.18406v1`:
- Section 2 (Theorem 1):
  `Papers.arxiv_2501_18406.AffineSubspace.isOrdinaryPoint_or_of_subset_nonSuccessiveRays`,
  `Papers.arxiv_2501_18406.AffineSubspace.isOrdinaryPoint_or_of_closest_stdRay_zero_one`,
  `AffineSubspace.exists_isOrdinaryPoint_of_subset_three_concurrent_lines_of_finrank_two`,
  `Papers.arxiv_2501_18406.AffineSubspace.exists_isOrdinaryPoint_of_subset_three_concurrent_lines`.
- Abstract and Section 1 incident-line-number formulation:
  `AffineSubspace.ceil_half_card_le_maxIncidentLines_of_subset_three_concurrent_lines`
  and
  `ceil_half_card_le_maxIncidentLines_of_subset_three_concurrent_lines_of_finrank_two`.
-/

public section

namespace Papers.arxiv_2501_18406

namespace AffineSubspace

open _root_.AffineSubspace

/-! ### 1. Counting and Ray-Geometry Helpers -/

section Helpers

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma mem_stdLineP_of_mem_stdRay_zero {x : E2} (hx : x ∈ stdRay 0) : x ∈ stdLineP :=
  mem_stdLineP_iff.mpr (mem_stdRay_zero_iff.mp hx).2

private lemma notMem_stdLineQ_of_mem_stdRay_zero {x : E2} (hx : x ∈ stdRay 0) : x ∉ stdLineQ := by
  rw [mem_stdLineQ_iff]; linarith [(mem_stdRay_zero_iff.mp hx).1]

private lemma notMem_stdLineR_of_mem_stdRay_zero {x : E2} (hx : x ∈ stdRay 0) : x ∉ stdLineR := by
  obtain ⟨hx0, hx1⟩ := mem_stdRay_zero_iff.mp hx
  rw [mem_stdLineR_iff]; linarith

private lemma mem_stdLineQ_of_mem_stdRay_one {x : E2} (hx : x ∈ stdRay 1) : x ∈ stdLineQ :=
  mem_stdLineQ_iff.mpr (mem_stdRay_one_iff.mp hx).1

private lemma notMem_stdLineP_of_mem_stdRay_one {x : E2} (hx : x ∈ stdRay 1) : x ∉ stdLineP := by
  rw [mem_stdLineP_iff]; linarith [(mem_stdRay_one_iff.mp hx).2]

private lemma notMem_stdLineR_of_mem_stdRay_one {x : E2} (hx : x ∈ stdRay 1) : x ∉ stdLineR := by
  obtain ⟨hx0, hx1⟩ := mem_stdRay_one_iff.mp hx
  rw [mem_stdLineR_iff]; linarith

private lemma image_affineSpan_subset_incidentSpannedLines [DecidableEq (AffineSubspace ℝ E2)]
    {𝒳 S : Finset E2} {P : E2} (hP : P ∈ 𝒳) (hS_sub : S ⊆ 𝒳) (hP_notS : P ∉ S) :
    S.image (fun Y ↦ line[ℝ, P, Y]) ⊆ incidentSpannedLines ℝ 𝒳 P := by
  intro ℓ hℓ
  obtain ⟨Y, hYS, rfl⟩ := Finset.mem_image.mp hℓ
  exact mem_incidentSpannedLines_iff.mpr
    ⟨affineSpan_pair_mem_spannedLines hP (hS_sub hYS) (fun h ↦ hP_notS (h ▸ hYS)),
      left_mem_affineSpan_pair ℝ P Y⟩

private lemma card_le_incidentLineCount_of_injOn {𝒳 S : Finset E2} {P : E2}
    (hP : P ∈ 𝒳) (hS_sub : S ⊆ 𝒳) (hP_notS : P ∉ S)
    (hinj : Set.InjOn (fun Y ↦ line[ℝ, P, Y]) (S : Set E2)) :
    S.card ≤ incidentLineCount ℝ 𝒳 P := by
  classical
  rw [incidentLineCount_def, ← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card (image_affineSpan_subset_incidentSpannedLines hP hS_sub hP_notS)

private lemma card_add_one_le_incidentLineCount_of_injOn {𝒳 S : Finset E2} {P : E2}
    {ℓ₀ : AffineSubspace ℝ E2} (hP : P ∈ 𝒳) (hS_sub : S ⊆ 𝒳) (hP_notS : P ∉ S)
    (hinj : Set.InjOn (fun Y ↦ line[ℝ, P, Y]) (S : Set E2))
    (hℓ₀ : ℓ₀ ∈ incidentSpannedLines ℝ 𝒳 P) (hne₀ : ∀ Y ∈ S, line[ℝ, P, Y] ≠ ℓ₀) :
    S.card + 1 ≤ incidentLineCount ℝ 𝒳 P := by
  classical
  let ℐ := S.image (fun Y ↦ line[ℝ, P, Y])
  have hnot₀ : ℓ₀ ∉ ℐ := by
    simp only [ℐ, Finset.mem_image, not_exists, not_and]
    exact fun Y hYS hEq ↦ hne₀ Y hYS hEq
  have hsub : insert ℓ₀ ℐ ⊆ incidentSpannedLines ℝ 𝒳 P :=
    Finset.insert_subset hℓ₀ (image_affineSpan_subset_incidentSpannedLines hP hS_sub hP_notS)
  rw [incidentLineCount_def]
  calc S.card + 1 = ℐ.card + 1 := by rw [Finset.card_image_of_injOn hinj]
    _ = (insert ℓ₀ ℐ).card := (Finset.card_insert_of_notMem hnot₀).symm
    _ ≤ (incidentSpannedLines ℝ 𝒳 P).card := Finset.card_le_card hsub

private lemma card_add_two_le_incidentLineCount_of_injOn {𝒳 S : Finset E2} {P : E2}
    {ℓ₀ ℓ₁ : AffineSubspace ℝ E2} (hP : P ∈ 𝒳) (hS_sub : S ⊆ 𝒳) (hP_notS : P ∉ S)
    (hinj : Set.InjOn (fun Y ↦ line[ℝ, P, Y]) (S : Set E2))
    (hℓ₀ : ℓ₀ ∈ incidentSpannedLines ℝ 𝒳 P) (hℓ₁ : ℓ₁ ∈ incidentSpannedLines ℝ 𝒳 P)
    (hℓ₀₁ : ℓ₀ ≠ ℓ₁) (hne₀ : ∀ Y ∈ S, line[ℝ, P, Y] ≠ ℓ₀)
    (hne₁ : ∀ Y ∈ S, line[ℝ, P, Y] ≠ ℓ₁) :
    S.card + 2 ≤ incidentLineCount ℝ 𝒳 P := by
  classical
  let ℐ := S.image (fun Y ↦ line[ℝ, P, Y])
  have hnot₁ : ℓ₁ ∉ ℐ := by
    simp only [ℐ, Finset.mem_image, not_exists, not_and]
    exact fun Y hYS hEq ↦ hne₁ Y hYS hEq
  have hnot₀ : ℓ₀ ∉ insert ℓ₁ ℐ := by
    simp only [Finset.mem_insert, ℐ, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨hℓ₀₁, fun Y hYS hEq ↦ hne₀ Y hYS hEq⟩
  have hsub : insert ℓ₀ (insert ℓ₁ ℐ) ⊆ incidentSpannedLines ℝ 𝒳 P :=
    Finset.insert_subset hℓ₀ (Finset.insert_subset hℓ₁
      (image_affineSpan_subset_incidentSpannedLines hP hS_sub hP_notS))
  rw [incidentLineCount_def]
  calc S.card + 2 = ℐ.card + 1 + 1 := by rw [Finset.card_image_of_injOn hinj]
    _ = (insert ℓ₁ ℐ).card + 1 := by rw [Finset.card_insert_of_notMem hnot₁]
    _ = (insert ℓ₀ (insert ℓ₁ ℐ)).card := (Finset.card_insert_of_notMem hnot₀).symm
    _ ≤ (incidentSpannedLines ℝ 𝒳 P).card := Finset.card_le_card hsub

private lemma injOn_affineSpan_pair_of_line_or_ordinary {𝒳 S : Finset E2}
    {m : AffineSubspace ℝ E2} (hm : m.IsAffineLine) {P : E2}
    (hP𝒳 : P ∈ 𝒳) (hPm : P ∉ m) (hS_sub : S ⊆ 𝒳) (hP_notS : P ∉ S)
    (hor : ∀ Y ∈ S, Y ∈ m ∨ (line[ℝ, P, Y]).IsOrdinaryLine 𝒳) :
    Set.InjOn (fun Y ↦ line[ℝ, P, Y]) (S : Set E2) := by
  intro Y₁ hY₁S Y₂ hY₂S hEq; dsimp only at hEq
  have hPY₁ : P ≠ Y₁ := fun h ↦ hP_notS (h ▸ hY₁S)
  have hPY₂ : P ≠ Y₂ := fun h ↦ hP_notS (h ▸ hY₂S)
  rcases hor Y₁ hY₁S with hY₁m | hord₁
  · rcases hor Y₂ hY₂S with hY₂m | hord₂
    · exact hm.injOn_affineSpan_pair_of_notMem hPm hY₁m hY₂m hEq
    · have hmem : Y₁ ∈ line[ℝ, P, Y₂] := hEq ▸ right_mem_affineSpan_pair ℝ P Y₁
      exact ((isOrdinaryLine_affineSpan_pair_iff hP𝒳 (hS_sub hY₂S) hPY₂).mp hord₂
        Y₁ (hS_sub hY₁S) hmem).resolve_left hPY₁.symm
  · have hmem : Y₂ ∈ line[ℝ, P, Y₁] := hEq.symm ▸ right_mem_affineSpan_pair ℝ P Y₂
    exact (((isOrdinaryLine_affineSpan_pair_iff hP𝒳 (hS_sub hY₁S) hPY₁).mp hord₁
      Y₂ (hS_sub hY₂S) hmem).resolve_left hPY₂.symm).symm

end Helpers

/-! ### 2. Ordinary Points on Three Non-Successive Open Rays -/

section NonSuccessiveRays

/-- If a finite point set `𝒳` in `EuclideanSpace ℝ (Fin 2)` lies inside three pairwise
non-successive open rays together with the origin (`stdRay 0 ∪ stdRay 2 ∪ stdRay 4 ∪ {0}`) and
contains `P₁ ∈ stdRay 0` and `R₁ ∈ stdRay 2`, then either `P₁` or `R₁` is an ordinary point of
`𝒳`. -/
theorem isOrdinaryPoint_or_of_subset_nonSuccessiveRays
    {𝒳 : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆ stdRay 0 ∪ stdRay 2 ∪ stdRay 4 ∪ {0})
    {P₁ R₁ : EuclideanSpace ℝ (Fin 2)}
    (hP₁𝒳 : P₁ ∈ 𝒳) (hP₁ : P₁ ∈ stdRay 0)
    (hR₁𝒳 : R₁ ∈ 𝒳) (hR₁ : R₁ ∈ stdRay 2) :
    IsOrdinaryPoint ℝ 𝒳 P₁ ∨ IsOrdinaryPoint ℝ 𝒳 R₁ := by
  classical
  let 𝒜 := 𝒳.filter (· ∈ stdRay 0)
  let ℬ := 𝒳.filter (· ∉ stdRay 0)
  have hpart : 𝒜.card + ℬ.card = 𝒳.card := Finset.card_filter_add_card_filter_not _
  by_cases h𝒜 : (𝒳.card + 1) / 2 ≤ 𝒜.card
  · right
    have hR₁_notP : R₁ ∉ stdLineP := by
      rw [mem_stdLineP_iff]; linarith [(mem_stdRay_two_iff.mp hR₁).2]
    have h𝒜_sub : 𝒜 ⊆ 𝒳.filter (· ∈ stdLineP) := fun x hx ↦ by
      obtain ⟨hx𝒳, hx0⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx𝒳, mem_stdLineP_of_mem_stdRay_zero hx0⟩
    exact isOrdinaryPoint_iff_div.mpr ⟨hR₁𝒳, h𝒜.trans ((Finset.card_le_card h𝒜_sub).trans
      (isAffineLine_stdLineP.card_filter_le_incidentLineCount hR₁𝒳 hR₁_notP))⟩
  · left
    have hℬ : (𝒳.card + 1) / 2 ≤ ℬ.card := by omega
    have hP₁_notℬ : P₁ ∉ ℬ := fun h ↦ (Finset.mem_filter.mp h).2 hP₁
    have hzero_of_memP : ∀ Y ∈ ℬ, Y ∈ stdLineP → Y = 0 := fun Y hY hYP ↦ by
      obtain ⟨hY𝒳, hY_not0⟩ := Finset.mem_filter.mp hY
      have hY1 : Y 1 = 0 := mem_stdLineP_iff.mp hYP
      rcases hsub hY𝒳 with ((h | h) | h) | rfl
      · exact (hY_not0 h).elim
      · linarith [(mem_stdRay_two_iff.mp h).2]
      · linarith [(mem_stdRay_four_iff.mp h).2]
      · rfl
    have hinj : Set.InjOn (fun Y ↦ line[ℝ, P₁, Y]) (ℬ : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro Y₁ hY₁ℬ Y₂ hY₂ℬ hEq; dsimp only at hEq; by_contra hY₁₂
      have hY₁𝒳 : Y₁ ∈ 𝒳 := (Finset.mem_filter.mp hY₁ℬ).1
      have hY₂𝒳 : Y₂ ∈ 𝒳 := (Finset.mem_filter.mp hY₂ℬ).1
      have hP₁Y₁ : P₁ ≠ Y₁ := fun h ↦ hP₁_notℬ (h ▸ hY₁ℬ)
      have hP₁Y₂ : P₁ ≠ Y₂ := fun h ↦ hP₁_notℬ (h ▸ hY₂ℬ)
      let ℓ := line[ℝ, P₁, Y₁]
      have hℓ : ℓ ∈ spannedLines ℝ 𝒳 := affineSpan_pair_mem_spannedLines hP₁𝒳 hY₁𝒳 hP₁Y₁
      have hP₁ℓ : P₁ ∈ ℓ := left_mem_affineSpan_pair ℝ P₁ Y₁
      have hY₁ℓ : Y₁ ∈ ℓ := right_mem_affineSpan_pair ℝ P₁ Y₁
      have hY₂ℓ : Y₂ ∈ ℓ := by
        rw [show ℓ = line[ℝ, P₁, Y₂] from hEq]; exact right_mem_affineSpan_pair ℝ P₁ Y₂
      by_cases hℓP : ℓ = stdLineP
      · exact hY₁₂ ((hzero_of_memP Y₁ hY₁ℬ (hℓP ▸ hY₁ℓ)).trans
          (hzero_of_memP Y₂ hY₂ℬ (hℓP ▸ hY₂ℓ)).symm)
      · have hℓQ : ℓ ≠ stdLineQ := fun h ↦ notMem_stdLineQ_of_mem_stdRay_zero hP₁ (h ▸ hP₁ℓ)
        have hℓR : ℓ ≠ stdLineR := fun h ↦ notMem_stdLineR_of_mem_stdRay_zero hP₁ (h ▸ hP₁ℓ)
        have hord := isOrdinaryLine_of_subset_nonSuccessiveRays hsub hℓ hℓP hℓQ hℓR
        rcases hord.eq_or_eq_of_mem hP₁𝒳 hY₁𝒳 hP₁Y₁ hP₁ℓ hY₁ℓ hY₂𝒳 hY₂ℓ with rfl | rfl
        · exact hP₁Y₂ rfl
        · exact hY₁₂ rfl
    exact isOrdinaryPoint_iff_div.mpr ⟨hP₁𝒳,
      hℬ.trans (card_le_incidentLineCount_of_injOn hP₁𝒳 (Finset.filter_subset _ _) hP₁_notℬ hinj)⟩

end NonSuccessiveRays

/-! ### 3. Successive Open Rays: Degenerate, Crossing, and Parallel Cases -/

section SuccessiveRays

private abbrev E2' := EuclideanSpace ℝ (Fin 2)

private lemma eq_of_mem_line_of_notMem_spannedLines {𝒳 : Finset E2'}
    {m : AffineSubspace ℝ E2'} (hm : m.IsAffineLine) (hm_not : m ∉ spannedLines ℝ 𝒳)
    {P X : E2'} (hP𝒳 : P ∈ 𝒳) (hPm : P ∈ m) (hX𝒳 : X ∈ 𝒳) (hXm : X ∈ m) :
    X = P := by
  by_contra hXP
  exact hm_not (hm.eq_affineSpan_pair hXP hXm hPm ▸ affineSpan_pair_mem_spannedLines hX𝒳 hP𝒳 hXP)

private lemma isOrdinaryPoint_of_both_notMem_spannedLines {𝒳 : Finset E2'}
    (hnc : ¬ Collinear ℝ (𝒳 : Set E2'))
    (hsub : (𝒳 : Set E2') ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR)
    {P₁ Q₁ : E2'} (hP₁𝒳 : P₁ ∈ 𝒳) (hP₁ : P₁ ∈ stdRay 0)
    (hQ₁𝒳 : Q₁ ∈ 𝒳) (hQ₁ : Q₁ ∈ stdRay 1)
    (hp_not : stdLineP ∉ spannedLines ℝ 𝒳) (hq_not : stdLineQ ∉ spannedLines ℝ 𝒳) :
    IsOrdinaryPoint ℝ 𝒳 P₁ := by
  classical
  have hcard3 : 3 ≤ 𝒳.card := three_le_card_of_not_collinear hnc
  by_cases hle3 : 𝒳.card ≤ 3
  · have hdeg := two_le_incidentLineCount_of_not_collinear hnc hP₁𝒳
    exact isOrdinaryPoint_iff_le_two_mul.mpr ⟨hP₁𝒳, by omega⟩
  · let 𝒳_r := 𝒳.filter (· ∈ stdLineR)
    have herase_sub : (𝒳.erase P₁).erase Q₁ ⊆ 𝒳_r := fun X hX ↦ by
      obtain ⟨hXQ₁, hX'⟩ := Finset.mem_erase.mp hX
      obtain ⟨hXP₁, hX𝒳⟩ := Finset.mem_erase.mp hX'
      rcases hsub hX𝒳 with (hXP | hXQ) | hXR
      · exact (hXP₁ (eq_of_mem_line_of_notMem_spannedLines isAffineLine_stdLineP hp_not hP₁𝒳
          (mem_stdLineP_of_mem_stdRay_zero hP₁) hX𝒳 hXP)).elim
      · exact (hXQ₁ (eq_of_mem_line_of_notMem_spannedLines isAffineLine_stdLineQ hq_not hQ₁𝒳
          (mem_stdLineQ_of_mem_stdRay_one hQ₁) hX𝒳 hXQ)).elim
      · exact Finset.mem_filter.mpr ⟨hX𝒳, hXR⟩
    have hPQ : Q₁ ≠ P₁ := fun h ↦ notMem_stdLineQ_of_mem_stdRay_zero hP₁
      (h ▸ mem_stdLineQ_of_mem_stdRay_one hQ₁)
    have hQ₁_mem_erase : Q₁ ∈ 𝒳.erase P₁ := Finset.mem_erase.mpr ⟨hPQ, hQ₁𝒳⟩
    have hcard_erase : ((𝒳.erase P₁).erase Q₁).card = 𝒳.card - 2 := by
      rw [Finset.card_erase_of_mem hQ₁_mem_erase, Finset.card_erase_of_mem hP₁𝒳]; omega
    have hfan := isAffineLine_stdLineR.card_filter_le_incidentLineCount hP₁𝒳
      (notMem_stdLineR_of_mem_stdRay_zero hP₁)
    have hr_le : 𝒳.card - 2 ≤ incidentLineCount ℝ 𝒳 P₁ :=
      (hcard_erase ▸ Finset.card_le_card herase_sub).trans hfan
    exact isOrdinaryPoint_iff_div.mpr ⟨hP₁𝒳, by omega⟩

private lemma isOrdinaryPoint_or_of_stdLineQ_mem_stdLineP_notMem {𝒳 : Finset E2'}
    (hsub : (𝒳 : Set E2') ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR)
    {P₁ Q₁ : E2'} (hP₁𝒳 : P₁ ∈ 𝒳) (hP₁ : P₁ ∈ stdRay 0)
    (hQ₁𝒳 : Q₁ ∈ 𝒳) (hQ₁ : Q₁ ∈ stdRay 1)
    (hq_sp : stdLineQ ∈ spannedLines ℝ 𝒳) (hp_not : stdLineP ∉ spannedLines ℝ 𝒳) :
    IsOrdinaryPoint ℝ 𝒳 P₁ ∨ IsOrdinaryPoint ℝ 𝒳 Q₁ := by
  classical
  have hP₁P : P₁ ∈ stdLineP := mem_stdLineP_of_mem_stdRay_zero hP₁
  have h0_not : (0 : E2') ∉ 𝒳 := fun h0𝒳 ↦ ne_zero_of_mem_stdRay hP₁
    (eq_of_mem_line_of_notMem_spannedLines isAffineLine_stdLineP hp_not
      hP₁𝒳 hP₁P h0𝒳 (by simp)).symm
  let 𝒳_p := 𝒳.filter (· ∈ stdLineP)
  let 𝒳_q := 𝒳.filter (· ∈ stdLineQ)
  let 𝒳_r := 𝒳.filter (· ∈ stdLineR)
  have h𝒳_p_eq : 𝒳_p = {P₁} := by
    ext X; simp only [𝒳_p, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hX𝒳, hXP⟩ ↦
      eq_of_mem_line_of_notMem_spannedLines isAffineLine_stdLineP hp_not hP₁𝒳 hP₁P hX𝒳 hXP,
      fun h ↦ h ▸ ⟨hP₁𝒳, hP₁P⟩⟩
  have hdisj_pq : Disjoint 𝒳_p 𝒳_q := Finset.disjoint_left.mpr fun X hXP hXQ ↦ h0_not <| by
    have h0 : X = 0 := Set.mem_singleton_iff.mp (inter_stdLineP_stdLineQ ▸
      Set.mem_inter (Finset.mem_filter.mp hXP).2 (Finset.mem_filter.mp hXQ).2)
    exact h0 ▸ (Finset.mem_filter.mp hXP).1
  have hdisj_pqr : Disjoint (𝒳_p ∪ 𝒳_q) 𝒳_r := Finset.disjoint_left.mpr fun X hXPQ hXR ↦
    h0_not <| by
      obtain ⟨hX𝒳, hXR'⟩ := Finset.mem_filter.mp hXR
      rcases Finset.mem_union.mp hXPQ with hXP | hXQ
      · have h0 : X = 0 := Set.mem_singleton_iff.mp (inter_stdLineP_stdLineR ▸
          Set.mem_inter (Finset.mem_filter.mp hXP).2 hXR')
        exact h0 ▸ hX𝒳
      · have h0 : X = 0 := Set.mem_singleton_iff.mp (inter_stdLineQ_stdLineR ▸
          Set.mem_inter (Finset.mem_filter.mp hXQ).2 hXR')
        exact h0 ▸ hX𝒳
  have hunion : 𝒳_p ∪ 𝒳_q ∪ 𝒳_r = 𝒳 := by
    ext X; simp only [𝒳_p, 𝒳_q, 𝒳_r, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ ?_, fun hX𝒳 ↦ ?_⟩
    · rcases h with (⟨hX, _⟩ | ⟨hX, _⟩) | ⟨hX, _⟩ <;> exact hX
    · rcases hsub hX𝒳 with (hP | hQ) | hR
      · exact Or.inl (Or.inl ⟨hX𝒳, hP⟩)
      · exact Or.inl (Or.inr ⟨hX𝒳, hQ⟩)
      · exact Or.inr ⟨hX𝒳, hR⟩
  have hcard_sum : 𝒳.card = 1 + 𝒳_q.card + 𝒳_r.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj_pqr,
      Finset.card_union_of_disjoint hdisj_pq, h𝒳_p_eq, Finset.card_singleton]
  by_cases hbc : 𝒳_q.card = 𝒳_r.card
  · right
    have hQ₁_notR := notMem_stdLineR_of_mem_stdRay_one hQ₁
    have hQ₁_not𝒳r : Q₁ ∉ 𝒳_r := fun h ↦ hQ₁_notR (Finset.mem_filter.mp h).2
    have hinj : Set.InjOn (fun S ↦ line[ℝ, Q₁, S]) (𝒳_r : Set E2') :=
      (isAffineLine_stdLineR.injOn_affineSpan_pair_of_notMem hQ₁_notR).mono
        fun S hS ↦ (Finset.mem_filter.mp hS).2
    have hQ_inc : stdLineQ ∈ incidentSpannedLines ℝ 𝒳 Q₁ :=
      mem_incidentSpannedLines_iff.mpr ⟨hq_sp, mem_stdLineQ_of_mem_stdRay_one hQ₁⟩
    have hneQ : ∀ S ∈ 𝒳_r, line[ℝ, Q₁, S] ≠ stdLineQ := fun S hS hEq ↦ h0_not <| by
      obtain ⟨hS𝒳, hSR⟩ := Finset.mem_filter.mp hS
      have hSQ : S ∈ stdLineQ := hEq ▸ right_mem_affineSpan_pair ℝ Q₁ S
      have h0 : S = 0 := Set.mem_singleton_iff.mp (inter_stdLineQ_stdLineR ▸ Set.mem_inter hSQ hSR)
      exact h0 ▸ hS𝒳
    have hdeg : 𝒳_r.card + 1 ≤ incidentLineCount ℝ 𝒳 Q₁ :=
      card_add_one_le_incidentLineCount_of_injOn hQ₁𝒳 (Finset.filter_subset _ _)
        hQ₁_not𝒳r hinj hQ_inc hneQ
    exact isOrdinaryPoint_iff_div.mpr ⟨hQ₁𝒳, by omega⟩
  · left
    rcases Nat.lt_or_gt_of_ne hbc with hlt | hgt
    · have hfan : 𝒳_r.card ≤ incidentLineCount ℝ 𝒳 P₁ :=
        isAffineLine_stdLineR.card_filter_le_incidentLineCount hP₁𝒳
          (notMem_stdLineR_of_mem_stdRay_zero hP₁)
      exact isOrdinaryPoint_iff_div.mpr ⟨hP₁𝒳, by omega⟩
    · have hfan : 𝒳_q.card ≤ incidentLineCount ℝ 𝒳 P₁ :=
        isAffineLine_stdLineQ.card_filter_le_incidentLineCount hP₁𝒳
          (notMem_stdLineQ_of_mem_stdRay_zero hP₁)
      exact isOrdinaryPoint_iff_div.mpr ⟨hP₁𝒳, by omega⟩

private lemma map_swapPQ_closest_props {𝒳 : Finset E2'}
    (hsub : (𝒳 : Set E2') ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR)
    {P₁ Q₁ : E2'} (hP₁𝒳 : P₁ ∈ 𝒳) (hP₁ : P₁ ∈ stdRay 0)
    (hdisjP : Disjoint (𝒳 : Set E2') (openSegment ℝ 0 P₁))
    (hQ₁𝒳 : Q₁ ∈ 𝒳) (hQ₁ : Q₁ ∈ stdRay 1)
    (hdisjQ : Disjoint (𝒳 : Set E2') (openSegment ℝ 0 Q₁)) :
    let 𝒴 := 𝒳.map swapPQ.toEquiv.toEmbedding
    (𝒴 : Set E2') ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR ∧
      swapPQ Q₁ ∈ 𝒴 ∧ swapPQ Q₁ ∈ stdRay 0 ∧
      Disjoint (𝒴 : Set E2') (openSegment ℝ 0 (swapPQ Q₁)) ∧
      swapPQ P₁ ∈ 𝒴 ∧ swapPQ P₁ ∈ stdRay 1 ∧
      Disjoint (𝒴 : Set E2') (openSegment ℝ 0 (swapPQ P₁)) ∧
      ((IsOrdinaryPoint ℝ 𝒴 (swapPQ Q₁) ∨ IsOrdinaryPoint ℝ 𝒴 (swapPQ P₁)) →
        (IsOrdinaryPoint ℝ 𝒳 P₁ ∨ IsOrdinaryPoint ℝ 𝒳 Q₁)) := by
  intro 𝒴
  have hsub𝒴 : (𝒴 : Set E2') ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR := by
    rw [Finset.coe_map, Equiv.coe_toEmbedding, ← image_swapPQ_stdConcurrentLines]
    exact Set.image_mono hsub
  have hdisj_seg : ∀ {X : E2'}, Disjoint (𝒳 : Set E2') (openSegment ℝ 0 X) →
      Disjoint (𝒴 : Set E2') (openSegment ℝ 0 (swapPQ X)) := fun {X} hdisj ↦ by
    have hseg : openSegment ℝ 0 (swapPQ X) = swapPQ '' openSegment ℝ 0 X := by
      simpa only [AffineEquiv.coe_toAffineMap, swapPQ_zero] using
        (image_openSegment ℝ swapPQ.toAffineMap 0 X).symm
    rw [Finset.coe_map, Equiv.coe_toEmbedding, hseg]
    exact Set.disjoint_image_of_injective swapPQ.injective hdisj
  refine ⟨hsub𝒴, Finset.mem_map_of_mem _ hQ₁𝒳, ?_, hdisj_seg hdisjQ,
    Finset.mem_map_of_mem _ hP₁𝒳, ?_, hdisj_seg hdisjP, ?_⟩
  · rw [← image_swapPQ_stdRay_one]; exact ⟨Q₁, hQ₁, rfl⟩
  · rw [← image_swapPQ_stdRay_zero]; exact ⟨P₁, hP₁, rfl⟩
  · intro hor; simp only [𝒴, isOrdinaryPoint_map_affineEquiv_iff] at hor; exact hor.symm

private lemma isOrdinaryPoint_or_of_stdLineP_mem_stdLineQ_notMem {𝒳 : Finset E2'}
    (hsub : (𝒳 : Set E2') ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR)
    {P₁ Q₁ : E2'} (hP₁𝒳 : P₁ ∈ 𝒳) (hP₁ : P₁ ∈ stdRay 0)
    (hQ₁𝒳 : Q₁ ∈ 𝒳) (hQ₁ : Q₁ ∈ stdRay 1)
    (hp_sp : stdLineP ∈ spannedLines ℝ 𝒳) (hq_not : stdLineQ ∉ spannedLines ℝ 𝒳) :
    IsOrdinaryPoint ℝ 𝒳 P₁ ∨ IsOrdinaryPoint ℝ 𝒳 Q₁ := by
  let 𝒴 := 𝒳.map swapPQ.toEquiv.toEmbedding
  have hsub𝒴 : (𝒴 : Set E2') ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR := by
    rw [Finset.coe_map, Equiv.coe_toEmbedding, ← image_swapPQ_stdConcurrentLines]
    exact Set.image_mono hsub
  have hQ₁' : swapPQ Q₁ ∈ stdRay 0 := by rw [← image_swapPQ_stdRay_one]; exact ⟨Q₁, hQ₁, rfl⟩
  have hP₁' : swapPQ P₁ ∈ stdRay 1 := by rw [← image_swapPQ_stdRay_zero]; exact ⟨P₁, hP₁, rfl⟩
  have hq_sp𝒴 : stdLineQ ∈ spannedLines ℝ 𝒴 := by
    rwa [← map_swapPQ_stdLineP, mem_spannedLines_map_affineEquiv_iff]
  have hp_not𝒴 : stdLineP ∉ spannedLines ℝ 𝒴 := by
    rwa [← map_swapPQ_stdLineQ, mem_spannedLines_map_affineEquiv_iff]
  have hQ₁𝒴 : swapPQ Q₁ ∈ 𝒴 := Finset.mem_map_of_mem _ hQ₁𝒳
  have hP₁𝒴 : swapPQ P₁ ∈ 𝒴 := Finset.mem_map_of_mem _ hP₁𝒳
  have hor := isOrdinaryPoint_or_of_stdLineQ_mem_stdLineP_notMem hsub𝒴
    hQ₁𝒴 hQ₁' hP₁𝒴 hP₁' hq_sp𝒴 hp_not𝒴
  simp only [𝒴, isOrdinaryPoint_map_affineEquiv_iff] at hor
  exact hor.symm

private lemma isOrdinaryPoint_or_caseA_disjoint {𝒳 : Finset E2'}
    (hsub : (𝒳 : Set E2') ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR)
    (hp_sp : stdLineP ∈ spannedLines ℝ 𝒳) (hq_sp : stdLineQ ∈ spannedLines ℝ 𝒳)
    {P₁ Q₁ B : E2'} (hP₁𝒳 : P₁ ∈ 𝒳) (hP₁ : P₁ ∈ stdRay 0)
    (hdisjP : Disjoint (𝒳 : Set E2') (openSegment ℝ 0 P₁))
    (hQ₁𝒳 : Q₁ ∈ 𝒳) (hQ₁ : Q₁ ∈ stdRay 1) (hlt : Q₁ 1 < P₁ 0)
    (hB_ray : B ∈ stdRay 2) (hB_line : B ∈ line[ℝ, P₁, Q₁])
    (hdisjB : Disjoint (𝒳 : Set E2') (openSegment ℝ 0 B)) :
    IsOrdinaryPoint ℝ 𝒳 P₁ ∨ IsOrdinaryPoint ℝ 𝒳 Q₁ := by
  classical
  let ℛ := 𝒳.filter (fun S ↦ S ≠ 0 ∧ S ≠ B ∧ S ≠ P₁ ∧ S ≠ Q₁)
  let ℛ_q := ℛ.filter (· ∈ stdLineQ)
  let ℛ_pr := ℛ.filter (· ∉ stdLineQ)
  have hℛ_part : ℛ_q.card + ℛ_pr.card = ℛ.card := Finset.card_filter_add_card_filter_not _
  have h𝒳_cov : 𝒳 ⊆ ℛ ∪ {0, B, P₁, Q₁} := fun S hS𝒳 ↦ by
    by_cases hcond : S ≠ 0 ∧ S ≠ B ∧ S ≠ P₁ ∧ S ≠ Q₁
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS𝒳, hcond⟩)
    · simp only [not_and_or, not_not] at hcond
      refine Finset.mem_union_right _ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have h4_le : ({0, B, P₁, Q₁} : Finset E2').card ≤ 4 := by
    calc ({0, B, P₁, Q₁} : Finset E2').card
        ≤ ({B, P₁, Q₁} : Finset E2').card + 1 := Finset.card_insert_le _ _
      _ ≤ ({P₁, Q₁} : Finset E2').card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({Q₁} : Finset E2').card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  have hcard_le : 𝒳.card ≤ ℛ_q.card + ℛ_pr.card + 4 := by
    have h1 := (Finset.card_le_card h𝒳_cov).trans (Finset.card_union_le _ _)
    omega
  have hP₁_notQ := notMem_stdLineQ_of_mem_stdRay_zero hP₁
  have hQ₁_notP := notMem_stdLineP_of_mem_stdRay_one hQ₁
  have hPQ : P₁ ≠ Q₁ := fun h ↦ hP₁_notQ (h ▸ mem_stdLineQ_of_mem_stdRay_one hQ₁)
  have hPQ_sp : line[ℝ, P₁, Q₁] ∈ spannedLines ℝ 𝒳 :=
    affineSpan_pair_mem_spannedLines hP₁𝒳 hQ₁𝒳 hPQ
  by_cases hbranch : 𝒳.card ≤ 4 + 2 * ℛ_q.card
  · left
    have hℛq_sub : ℛ_q ⊆ 𝒳 := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hP₁_notℛq : P₁ ∉ ℛ_q := fun h ↦ hP₁_notQ (Finset.mem_filter.mp h).2
    have hinj : Set.InjOn (fun Y ↦ line[ℝ, P₁, Y]) (ℛ_q : Set E2') :=
      (isAffineLine_stdLineQ.injOn_affineSpan_pair_of_notMem hP₁_notQ).mono
        fun Y hY ↦ (Finset.mem_filter.mp hY).2
    have hℓ₀ : stdLineP ∈ incidentSpannedLines ℝ 𝒳 P₁ :=
      mem_incidentSpannedLines_iff.mpr ⟨hp_sp, mem_stdLineP_of_mem_stdRay_zero hP₁⟩
    have hℓ₁ : line[ℝ, P₁, Q₁] ∈ incidentSpannedLines ℝ 𝒳 P₁ :=
      mem_incidentSpannedLines_iff.mpr ⟨hPQ_sp, left_mem_affineSpan_pair ℝ P₁ Q₁⟩
    have hℓ₀₁ : stdLineP ≠ line[ℝ, P₁, Q₁] := fun hEq ↦
      hQ₁_notP (hEq.symm ▸ right_mem_affineSpan_pair ℝ P₁ Q₁)
    have hne₀ : ∀ Y ∈ ℛ_q, line[ℝ, P₁, Y] ≠ stdLineP := fun Y hY hEq ↦ by
      obtain ⟨hYℛ, hYQ⟩ := Finset.mem_filter.mp hY
      have hYP : Y ∈ stdLineP := hEq ▸ right_mem_affineSpan_pair ℝ P₁ Y
      exact (Finset.mem_filter.mp hYℛ).2.1
        (Set.mem_singleton_iff.mp (inter_stdLineP_stdLineQ ▸ Set.mem_inter hYP hYQ))
    have hne₁ : ∀ Y ∈ ℛ_q, line[ℝ, P₁, Y] ≠ line[ℝ, P₁, Q₁] := fun Y hY hEq ↦ by
      obtain ⟨hYℛ, hYQ⟩ := Finset.mem_filter.mp hY
      obtain ⟨-, -, -, -, hYQ₁⟩ := Finset.mem_filter.mp hYℛ
      exact hYQ₁ (isAffineLine_stdLineQ.injOn_affineSpan_pair_of_notMem hP₁_notQ hYQ
        (mem_stdLineQ_of_mem_stdRay_one hQ₁) hEq)
    have hdeg := card_add_two_le_incidentLineCount_of_injOn hP₁𝒳 hℛq_sub hP₁_notℛq hinj
      hℓ₀ hℓ₁ hℓ₀₁ hne₀ hne₁
    exact isOrdinaryPoint_iff_le_two_mul.mpr ⟨hP₁𝒳, by omega⟩
  · right
    have hbranch₂ : 𝒳.card ≤ 4 + 2 * ℛ_pr.card := by omega
    have hℛpr_sub : ℛ_pr ⊆ 𝒳 := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hQ₁_notℛpr : Q₁ ∉ ℛ_pr := fun h ↦
      (Finset.mem_filter.mp h).2 (mem_stdLineQ_of_mem_stdRay_one hQ₁)
    have hcaseA : ∀ S ∈ ℛ_pr, (line[ℝ, Q₁, S]).IsOrdinaryLine 𝒳 ∧
        line[ℝ, Q₁, S] ≠ stdLineQ ∧ line[ℝ, Q₁, S] ≠ line[ℝ, P₁, Q₁] := fun S hS ↦ by
      obtain ⟨hSℛ, hS_notQ⟩ := Finset.mem_filter.mp hS
      obtain ⟨hS𝒳, hS0, hSB, hSP₁, _⟩ := Finset.mem_filter.mp hSℛ
      have hSPR : S ∈ (stdLineP : Set E2') ∪ stdLineR :=
        (hsub hS𝒳).elim (fun h ↦ h.elim Or.inl fun hSQ ↦ (hS_notQ hSQ).elim) Or.inr
      exact isOrdinaryLine_caseA_of_disjoint_openSegment hsub hP₁ hQ₁𝒳 hQ₁ hlt hB_line hB_ray
        hdisjP hdisjB hS𝒳 hSPR hS0 hSP₁ hSB
    have hinj : Set.InjOn (fun S ↦ line[ℝ, Q₁, S]) (ℛ_pr : Set E2') :=
      injOn_affineSpan_pair_of_line_or_ordinary isAffineLine_stdLineP hQ₁𝒳 hQ₁_notP
        hℛpr_sub hQ₁_notℛpr fun S hS ↦ Or.inr (hcaseA S hS).1
    have hℓ₀ : stdLineQ ∈ incidentSpannedLines ℝ 𝒳 Q₁ :=
      mem_incidentSpannedLines_iff.mpr ⟨hq_sp, mem_stdLineQ_of_mem_stdRay_one hQ₁⟩
    have hℓ₁ : line[ℝ, P₁, Q₁] ∈ incidentSpannedLines ℝ 𝒳 Q₁ :=
      mem_incidentSpannedLines_iff.mpr ⟨hPQ_sp, right_mem_affineSpan_pair ℝ P₁ Q₁⟩
    have hℓ₀₁ : stdLineQ ≠ line[ℝ, P₁, Q₁] := fun hEq ↦
      hP₁_notQ (hEq.symm ▸ left_mem_affineSpan_pair ℝ P₁ Q₁)
    have hdeg := card_add_two_le_incidentLineCount_of_injOn hQ₁𝒳 hℛpr_sub hQ₁_notℛpr hinj
      hℓ₀ hℓ₁ hℓ₀₁ (fun S hS ↦ (hcaseA S hS).2.1) (fun S hS ↦ (hcaseA S hS).2.2)
    exact isOrdinaryPoint_iff_le_two_mul.mpr ⟨hQ₁𝒳, by omega⟩

private lemma exists_reduced_ordinary_transfer_caseA {𝒳 : Finset E2'}
    (hsub : (𝒳 : Set E2') ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR)
    (hq_sp : stdLineQ ∈ spannedLines ℝ 𝒳)
    {P₁ Q₁ B : E2'} (hP₁𝒳 : P₁ ∈ 𝒳) (hP₁ : P₁ ∈ stdRay 0)
    (hdisjP : Disjoint (𝒳 : Set E2') (openSegment ℝ 0 P₁))
    (hQ₁𝒳 : Q₁ ∈ 𝒳) (hQ₁ : Q₁ ∈ stdRay 1)
    (hdisjQ : Disjoint (𝒳 : Set E2') (openSegment ℝ 0 Q₁))
    (hlt : Q₁ 1 < P₁ 0) (hB_ray : B ∈ stdRay 2) (hB_line : B ∈ line[ℝ, P₁, Q₁])
    (hk_pos : 0 < Set.ncard ((𝒳 : Set E2') ∩ openSegment ℝ 0 B)) :
    ∃ 𝒳' : Finset E2',
      𝒳'.card < 𝒳.card ∧
      ¬ Collinear ℝ (𝒳' : Set E2') ∧
      (𝒳' : Set E2') ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR ∧
      P₁ ∈ 𝒳' ∧ Disjoint (𝒳' : Set E2') (openSegment ℝ 0 P₁) ∧
      Q₁ ∈ 𝒳' ∧ Disjoint (𝒳' : Set E2') (openSegment ℝ 0 Q₁) ∧
      ((IsOrdinaryPoint ℝ 𝒳' P₁ ∨ IsOrdinaryPoint ℝ 𝒳' Q₁) →
        (IsOrdinaryPoint ℝ 𝒳 P₁ ∨ IsOrdinaryPoint ℝ 𝒳 Q₁)) := by
  obtain ⟨𝒳', h𝒳'_sub, h𝒳'_lines, hP₁𝒳', hQ_sub, hcard_bound, hcard_lt, hdegP₁, hdegQ₁⟩ :=
    exists_reduced_finset_caseA hsub hP₁𝒳 hP₁ hQ₁𝒳 hQ₁ hlt hB_line hB_ray hdisjQ
  have hQ₁𝒳' : Q₁ ∈ 𝒳' := hQ_sub Q₁ hQ₁𝒳 (mem_stdLineQ_of_mem_stdRay_one hQ₁)
  have hnc' : ¬ Collinear ℝ (𝒳' : Set E2') := fun hcol' ↦ by
    obtain ⟨u, hu𝒳, v, hv𝒳, huv, hEqQ⟩ := mem_spannedLines_iff.mp hq_sp
    have hu' : u ∈ (𝒳' : Set E2') := hQ_sub u hu𝒳 (hEqQ ▸ left_mem_affineSpan_pair ℝ u v)
    have hv' : v ∈ (𝒳' : Set E2') := hQ_sub v hv𝒳 (hEqQ ▸ right_mem_affineSpan_pair ℝ u v)
    have hP₁_in : P₁ ∈ line[ℝ, u, v] := hcol'.mem_affineSpan_of_mem_of_ne hu' hv' hP₁𝒳' huv
    exact notMem_stdLineQ_of_mem_stdRay_zero hP₁ (hEqQ ▸ hP₁_in)
  refine ⟨𝒳', hcard_lt hk_pos, hnc', h𝒳'_lines, hP₁𝒳',
    hdisjP.mono_left (Finset.coe_subset.mpr h𝒳'_sub), hQ₁𝒳',
    hdisjQ.mono_left (Finset.coe_subset.mpr h𝒳'_sub), ?_⟩
  rintro (hordP | hordQ)
  · left
    rw [isOrdinaryPoint_iff_le_two_mul] at hordP ⊢
    exact ⟨hP₁𝒳, by omega⟩
  · right
    rw [isOrdinaryPoint_iff_le_two_mul] at hordQ ⊢
    exact ⟨hQ₁𝒳, by omega⟩

private lemma isOrdinaryPoint_or_caseC {𝒳 : Finset E2'}
    (hsub : (𝒳 : Set E2') ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR)
    (hp_sp : stdLineP ∈ spannedLines ℝ 𝒳) (hq_sp : stdLineQ ∈ spannedLines ℝ 𝒳)
    {P₁ Q₁ : E2'} (hP₁𝒳 : P₁ ∈ 𝒳) (hP₁ : P₁ ∈ stdRay 0)
    (hdisjP : Disjoint (𝒳 : Set E2') (openSegment ℝ 0 P₁))
    (hQ₁𝒳 : Q₁ ∈ 𝒳) (hQ₁ : Q₁ ∈ stdRay 1)
    (hdisjQ : Disjoint (𝒳 : Set E2') (openSegment ℝ 0 Q₁))
    (heq : P₁ 0 = Q₁ 1) :
    IsOrdinaryPoint ℝ 𝒳 P₁ ∨ IsOrdinaryPoint ℝ 𝒳 Q₁ := by
  classical
  let 𝒳₀ := 𝒳.erase 0
  let 𝒰₁ := 𝒳₀.filter (fun S ↦ S ∈ (stdLineQ : Set E2') ∪ stdRay 2)
  let 𝒰₂ := 𝒳₀.filter (fun S ↦ S ∈ (stdLineP : Set E2') ∪ stdRay 5)
  have h𝒳_le : 𝒳.card ≤ 𝒳₀.card + 1 := by
    dsimp only [𝒳₀]
    by_cases h0 : (0 : E2') ∈ 𝒳
    · exact (Finset.card_erase_add_one h0).ge
    · rw [Finset.erase_eq_of_notMem h0]; omega
  have h𝒳₀_cov : 𝒳₀ ⊆ 𝒰₁ ∪ 𝒰₂ := fun S hS₀ ↦ by
    obtain ⟨hS_ne0, hS𝒳⟩ := Finset.mem_erase.mp hS₀
    rcases hsub hS𝒳 with (hSP | hSQ) | hSR
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS₀, Or.inl hSP⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS₀, Or.inl hSQ⟩)
    · have hSR' : S ∈ ({0} : Set E2') ∪ stdRay 2 ∪ stdRay 5 := coe_stdLineR_eq ▸ hSR
      rcases hSR' with (rfl | hS2) | hS5
      · exact (hS_ne0 rfl).elim
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS₀, Or.inr hS2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS₀, Or.inr hS5⟩)
  have hcard_cov : 𝒳₀.card ≤ 𝒰₁.card + 𝒰₂.card :=
    (Finset.card_le_card h𝒳₀_cov).trans (Finset.card_union_le _ _)
  by_cases hbranch : 𝒳.card ≤ 2 * (𝒰₁.card + 1)
  · left
    have hP₁_notQ := notMem_stdLineQ_of_mem_stdRay_zero hP₁
    have h𝒰₁_sub : 𝒰₁ ⊆ 𝒳 := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have hP₁_not𝒰₁ : P₁ ∉ 𝒰₁ := fun h ↦ by
      rcases (Finset.mem_filter.mp h).2 with hPQ | hP2
      · exact hP₁_notQ hPQ
      · exact Set.disjoint_left.mp (disjoint_stdRay (by decide : (0 : Fin 6) ≠ 2)) hP₁ hP2
    have hinj : Set.InjOn (fun S ↦ line[ℝ, P₁, S]) (𝒰₁ : Set E2') :=
      injOn_affineSpan_pair_of_line_or_ordinary isAffineLine_stdLineQ hP₁𝒳 hP₁_notQ
        h𝒰₁_sub hP₁_not𝒰₁ fun S hS ↦
          (Finset.mem_filter.mp hS).2.imp_right fun hS2 ↦
            isOrdinaryLine_caseC_stdRay_two hsub hP₁𝒳 hP₁ hQ₁ heq hdisjQ (h𝒰₁_sub hS) hS2
    have hℓ₀ : stdLineP ∈ incidentSpannedLines ℝ 𝒳 P₁ :=
      mem_incidentSpannedLines_iff.mpr ⟨hp_sp, mem_stdLineP_of_mem_stdRay_zero hP₁⟩
    have hne₀ : ∀ S ∈ 𝒰₁, line[ℝ, P₁, S] ≠ stdLineP := fun S hS hEq ↦ by
      obtain ⟨hS₀, hS_mem⟩ := Finset.mem_filter.mp hS
      have hSP : S ∈ stdLineP := hEq ▸ right_mem_affineSpan_pair ℝ P₁ S
      rcases hS_mem with hSQ | hS2
      · exact (Finset.mem_erase.mp hS₀).1
          (Set.mem_singleton_iff.mp (inter_stdLineP_stdLineQ ▸ Set.mem_inter hSP hSQ))
      · have hS1 := mem_stdLineP_iff.mp hSP; linarith [(mem_stdRay_two_iff.mp hS2).2]
    have hdeg := card_add_one_le_incidentLineCount_of_injOn hP₁𝒳 h𝒰₁_sub hP₁_not𝒰₁ hinj hℓ₀ hne₀
    exact isOrdinaryPoint_iff_le_two_mul.mpr ⟨hP₁𝒳, by omega⟩
  · right
    have hbranch₂ : 𝒳.card ≤ 2 * (𝒰₂.card + 1) := by omega
    have hQ₁_notP := notMem_stdLineP_of_mem_stdRay_one hQ₁
    have h𝒰₂_sub : 𝒰₂ ⊆ 𝒳 := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have hQ₁_not𝒰₂ : Q₁ ∉ 𝒰₂ := fun h ↦ by
      rcases (Finset.mem_filter.mp h).2 with hQP | hQ5
      · exact hQ₁_notP hQP
      · exact Set.disjoint_left.mp (disjoint_stdRay (by decide : (1 : Fin 6) ≠ 5)) hQ₁ hQ5
    have hinj : Set.InjOn (fun S ↦ line[ℝ, Q₁, S]) (𝒰₂ : Set E2') :=
      injOn_affineSpan_pair_of_line_or_ordinary isAffineLine_stdLineP hQ₁𝒳 hQ₁_notP
        h𝒰₂_sub hQ₁_not𝒰₂ fun S hS ↦
          (Finset.mem_filter.mp hS).2.imp_right fun hS5 ↦
            isOrdinaryLine_caseC_stdRay_five hsub hP₁ hQ₁𝒳 hQ₁ heq hdisjP (h𝒰₂_sub hS) hS5
    have hℓ₀ : stdLineQ ∈ incidentSpannedLines ℝ 𝒳 Q₁ :=
      mem_incidentSpannedLines_iff.mpr ⟨hq_sp, mem_stdLineQ_of_mem_stdRay_one hQ₁⟩
    have hne₀ : ∀ S ∈ 𝒰₂, line[ℝ, Q₁, S] ≠ stdLineQ := fun S hS hEq ↦ by
      obtain ⟨hS₀, hS_mem⟩ := Finset.mem_filter.mp hS
      have hSQ : S ∈ stdLineQ := hEq ▸ right_mem_affineSpan_pair ℝ Q₁ S
      rcases hS_mem with hSP | hS5
      · exact (Finset.mem_erase.mp hS₀).1
          (Set.mem_singleton_iff.mp (inter_stdLineP_stdLineQ ▸ Set.mem_inter hSP hSQ))
      · obtain ⟨hsum, hS1_neg⟩ := mem_stdRay_five_iff.mp hS5
        have hS0 := mem_stdLineQ_iff.mp hSQ; linarith
    have hdeg := card_add_one_le_incidentLineCount_of_injOn hQ₁𝒳 h𝒰₂_sub hQ₁_not𝒰₂ hinj hℓ₀ hne₀
    exact isOrdinaryPoint_iff_le_two_mul.mpr ⟨hQ₁𝒳, by omega⟩

private lemma disjoint_of_ncard_inter_eq_zero {𝒳 : Finset E2'} {S : Set E2'}
    (h : Set.ncard ((𝒳 : Set E2') ∩ S) = 0) : Disjoint (𝒳 : Set E2') S :=
  Set.disjoint_iff_inter_eq_empty.mpr ((Set.ncard_eq_zero (𝒳.finite_toSet.inter_of_left _)).mp h)

/-- If a finite non-collinear point set `𝒳` in `EuclideanSpace ℝ (Fin 2)` lies on
`stdLineP ∪ stdLineQ ∪ stdLineR` and `P₁ ∈ stdRay 0`, `Q₁ ∈ stdRay 1` are the points of `𝒳` on two
successive open rays closest to `0`, then either `P₁` or `Q₁` is an ordinary point of `𝒳`. -/
theorem isOrdinaryPoint_or_of_closest_stdRay_zero_one
    {𝒳 : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))))
    (hsub : (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR)
    {P₁ Q₁ : EuclideanSpace ℝ (Fin 2)}
    (hP₁𝒳 : P₁ ∈ 𝒳) (hP₁ : P₁ ∈ stdRay 0)
    (hdisjP : Disjoint (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) (openSegment ℝ 0 P₁))
    (hQ₁𝒳 : Q₁ ∈ 𝒳) (hQ₁ : Q₁ ∈ stdRay 1)
    (hdisjQ : Disjoint (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) (openSegment ℝ 0 Q₁)) :
    IsOrdinaryPoint ℝ 𝒳 P₁ ∨ IsOrdinaryPoint ℝ 𝒳 Q₁ := by
  have hmain : ∀ (n : ℕ) (𝒳 : Finset E2') (P₁ Q₁ : E2'), 𝒳.card = n →
      ¬ Collinear ℝ (𝒳 : Set E2') →
      (𝒳 : Set E2') ⊆ (stdLineP : Set _) ∪ stdLineQ ∪ stdLineR →
      P₁ ∈ 𝒳 → P₁ ∈ stdRay 0 → Disjoint (𝒳 : Set E2') (openSegment ℝ 0 P₁) →
      Q₁ ∈ 𝒳 → Q₁ ∈ stdRay 1 → Disjoint (𝒳 : Set E2') (openSegment ℝ 0 Q₁) →
      IsOrdinaryPoint ℝ 𝒳 P₁ ∨ IsOrdinaryPoint ℝ 𝒳 Q₁ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro 𝒳 P₁ Q₁ hcard hnc hsub hP₁𝒳 hP₁ hdisjP hQ₁𝒳 hQ₁ hdisjQ
      by_cases hp_sp : stdLineP ∈ spannedLines ℝ 𝒳
      · by_cases hq_sp : stdLineQ ∈ spannedLines ℝ 𝒳
        · rcases lt_trichotomy (Q₁ 1) (P₁ 0) with hlt | heq | hgt
          · obtain ⟨B, hB_ray, hB_line, -⟩ := exists_inter_stdRay_two_of_lt hP₁ hQ₁ hlt
            by_cases hk0 : Set.ncard ((𝒳 : Set E2') ∩ openSegment ℝ 0 B) = 0
            · exact isOrdinaryPoint_or_caseA_disjoint hsub hp_sp hq_sp hP₁𝒳 hP₁ hdisjP
                hQ₁𝒳 hQ₁ hlt hB_ray hB_line (disjoint_of_ncard_inter_eq_zero hk0)
            · obtain ⟨𝒳', hlt_card, hnc', hsub', hP₁', hdisjP', hQ₁', hdisjQ', htr⟩ :=
                exists_reduced_ordinary_transfer_caseA hsub hq_sp hP₁𝒳 hP₁ hdisjP hQ₁𝒳 hQ₁
                  hdisjQ hlt hB_ray hB_line (Nat.pos_of_ne_zero hk0)
              exact htr (ih 𝒳'.card (hcard ▸ hlt_card) 𝒳' P₁ Q₁ rfl hnc' hsub'
                hP₁' hP₁ hdisjP' hQ₁' hQ₁ hdisjQ')
          · exact isOrdinaryPoint_or_caseC hsub hp_sp hq_sp hP₁𝒳 hP₁ hdisjP
              hQ₁𝒳 hQ₁ hdisjQ heq.symm
          · obtain ⟨hsub𝒴, hQ₁𝒴, hQ₁', hdisjQ', hP₁𝒴, hP₁', hdisjP', hback⟩ :=
              map_swapPQ_closest_props hsub hP₁𝒳 hP₁ hdisjP hQ₁𝒳 hQ₁ hdisjQ
            let 𝒴 := 𝒳.map swapPQ.toEquiv.toEmbedding
            have hp_sp𝒴 : stdLineP ∈ spannedLines ℝ 𝒴 := by
              rwa [← map_swapPQ_stdLineQ, mem_spannedLines_map_affineEquiv_iff]
            have hq_sp𝒴 : stdLineQ ∈ spannedLines ℝ 𝒴 := by
              rwa [← map_swapPQ_stdLineP, mem_spannedLines_map_affineEquiv_iff]
            have hlt' : (swapPQ P₁) 1 < (swapPQ Q₁) 0 := by simpa using hgt
            obtain ⟨B, hB_ray, hB_line, -⟩ := exists_inter_stdRay_two_of_lt hQ₁' hP₁' hlt'
            by_cases hk0 : Set.ncard ((𝒴 : Set E2') ∩ openSegment ℝ 0 B) = 0
            · exact hback (isOrdinaryPoint_or_caseA_disjoint hsub𝒴 hp_sp𝒴 hq_sp𝒴 hQ₁𝒴 hQ₁'
                hdisjQ' hP₁𝒴 hP₁' hlt' hB_ray hB_line (disjoint_of_ncard_inter_eq_zero hk0))
            · obtain ⟨𝒴', hlt_card, hnc', hsub', hQ₁'', hdisjQ'', hP₁'', hdisjP'', htr⟩ :=
                exists_reduced_ordinary_transfer_caseA hsub𝒴 hq_sp𝒴 hQ₁𝒴 hQ₁' hdisjQ' hP₁𝒴
                  hP₁' hdisjP' hlt' hB_ray hB_line (Nat.pos_of_ne_zero hk0)
              have hlt_n : 𝒴'.card < n := by
                have hcard𝒴 : 𝒴.card = n := by dsimp only [𝒴]; rw [Finset.card_map, hcard]
                exact hcard𝒴 ▸ hlt_card
              exact hback (htr (ih 𝒴'.card hlt_n 𝒴' (swapPQ Q₁) (swapPQ P₁) rfl hnc' hsub'
                hQ₁'' hQ₁' hdisjQ'' hP₁'' hP₁' hdisjP''))
        · exact isOrdinaryPoint_or_of_stdLineP_mem_stdLineQ_notMem hsub hP₁𝒳 hP₁
            hQ₁𝒳 hQ₁ hp_sp hq_sp
      · by_cases hq_sp : stdLineQ ∈ spannedLines ℝ 𝒳
        · exact isOrdinaryPoint_or_of_stdLineQ_mem_stdLineP_notMem hsub hP₁𝒳 hP₁
            hQ₁𝒳 hQ₁ hq_sp hp_sp
        · exact Or.inl (isOrdinaryPoint_of_both_notMem_spannedLines hnc hsub hP₁𝒳 hP₁
            hQ₁𝒳 hQ₁ hp_sp hq_sp)
  exact hmain 𝒳.card 𝒳 P₁ Q₁ rfl hnc hsub hP₁𝒳 hP₁ hdisjP hQ₁𝒳 hQ₁ hdisjQ

end SuccessiveRays

/-! ### 4. Ordinary Points and Maximum Incident-Line Numbers on Three Concurrent Lines -/

section MainTheorems

/-- Coordinate-free planar main theorem: in any two-dimensional real affine space `E`
(`Module.finrank ℝ V = 2`), every finite non-collinear point set `𝒳` distributed on three affine
lines `p`, `q`, `r` passing through a common point `A` contains an ordinary point. -/
theorem exists_isOrdinaryPoint_of_subset_three_concurrent_lines_of_finrank_two
    {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V E]
    (hdim : Module.finrank ℝ V = 2)
    {𝒳 : Finset E} (hnc : ¬ Collinear ℝ (𝒳 : Set E))
    {p q r : AffineSubspace ℝ E}
    (hp : p.IsAffineLine) (hq : q.IsAffineLine) (hr : r.IsAffineLine)
    {A : E} (hAp : A ∈ p) (hAq : A ∈ q) (hAr : A ∈ r)
    (hsub : (𝒳 : Set E) ⊆ (p : Set E) ∪ (q : Set E) ∪ (r : Set E)) :
    ∃ P, IsOrdinaryPoint ℝ 𝒳 P := by
  obtain ⟨Φ, -, hsubΦ, hncΦ⟩ :=
    exists_affineEquiv_subset_stdConcurrentLines hdim hp hq hr hAp hAq hAr hsub hnc
  let 𝒳₁ := 𝒳.map Φ.toEquiv.toEmbedding
  obtain ⟨Ψ, -, hsubΨ, hncΨ, hdich⟩ := exists_affineEquiv_nonSuccessive_or_successive hncΦ hsubΦ
  let 𝒴 := 𝒳₁.map Ψ.toEquiv.toEmbedding
  have ⟨Q, hQ⟩ : ∃ Q, IsOrdinaryPoint ℝ 𝒴 Q := by
    rcases hdich with ⟨hsub_nonSucc, ⟨P₁, hP₁𝒴, hP₁⟩, ⟨R₁, hR₁𝒴, hR₁⟩⟩ | ⟨h0_ne, h1_ne⟩
    · rcases isOrdinaryPoint_or_of_subset_nonSuccessiveRays hsub_nonSucc hP₁𝒴 hP₁ hR₁𝒴 hR₁ with
          hP₁_ord | hR₁_ord
      · exact ⟨P₁, hP₁_ord⟩
      · exact ⟨R₁, hR₁_ord⟩
    · rw [stdRay_def] at h0_ne h1_ne
      obtain ⟨P₁, ⟨hP₁𝒴, hP₁, hdisjP⟩, -⟩ :=
        existsUnique_closest_mem_openRayFrom (stdDirVec_ne_zero 0) h0_ne
      obtain ⟨Q₁, ⟨hQ₁𝒴, hQ₁, hdisjQ⟩, -⟩ :=
        existsUnique_closest_mem_openRayFrom (stdDirVec_ne_zero 1) h1_ne
      rw [← stdRay_def] at hP₁ hQ₁
      rcases isOrdinaryPoint_or_of_closest_stdRay_zero_one hncΨ hsubΨ hP₁𝒴 hP₁ hdisjP
          hQ₁𝒴 hQ₁ hdisjQ with hP₁_ord | hQ₁_ord
      · exact ⟨P₁, hP₁_ord⟩
      · exact ⟨Q₁, hQ₁_ord⟩
  refine ⟨Φ.symm (Ψ.symm Q), ?_⟩
  have hQ' : IsOrdinaryPoint ℝ 𝒴 (Ψ (Φ (Φ.symm (Ψ.symm Q)))) := by simpa using hQ
  rwa [isOrdinaryPoint_map_affineEquiv_iff, isOrdinaryPoint_map_affineEquiv_iff] at hQ'

/-- Every finite non-collinear point set `𝒳` in `EuclideanSpace ℝ (Fin 2)` distributed on three
affine lines `p`, `q`, `r` passing through a common point `A` (`A` is not required to belong to
`𝒳`) contains an ordinary point. -/
theorem exists_isOrdinaryPoint_of_subset_three_concurrent_lines
    {𝒳 : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))))
    {p q r : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hp : p.IsAffineLine) (hq : q.IsAffineLine) (hr : r.IsAffineLine)
    {A : EuclideanSpace ℝ (Fin 2)} (hAp : A ∈ p) (hAq : A ∈ q) (hAr : A ∈ r)
    (hsub : (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (p : Set (EuclideanSpace ℝ (Fin 2))) ∪ (q : Set _) ∪ (r : Set _)) :
    ∃ P, IsOrdinaryPoint ℝ 𝒳 P :=
  exists_isOrdinaryPoint_of_subset_three_concurrent_lines_of_finrank_two
    (by simp [finrank_euclideanSpace]) hnc hp hq hr hAp hAq hAr hsub

/-- Coordinate-free incident-line-number bound: in any two-dimensional real affine space `E`
(`Module.finrank ℝ V = 2`), every finite non-collinear point set `𝒳` distributed on three affine
lines `p`, `q`, `r` passing through a common point `A` satisfies
`⌈(𝒳.card : ℝ) / 2⌉₊ ≤ maxIncidentLines ℝ 𝒳`. -/
theorem ceil_half_card_le_maxIncidentLines_of_subset_three_concurrent_lines_of_finrank_two
    {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V E]
    (hdim : Module.finrank ℝ V = 2)
    {𝒳 : Finset E} (hnc : ¬ Collinear ℝ (𝒳 : Set E))
    {p q r : AffineSubspace ℝ E}
    (hp : p.IsAffineLine) (hq : q.IsAffineLine) (hr : r.IsAffineLine)
    {A : E} (hAp : A ∈ p) (hAq : A ∈ q) (hAr : A ∈ r)
    (hsub : (𝒳 : Set E) ⊆ (p : Set E) ∪ (q : Set E) ∪ (r : Set E)) :
    ⌈(𝒳.card : ℝ) / 2⌉₊ ≤ maxIncidentLines ℝ 𝒳 := by
  obtain ⟨P, hP⟩ := exists_isOrdinaryPoint_of_subset_three_concurrent_lines_of_finrank_two
    hdim hnc hp hq hr hAp hAq hAr hsub
  exact hP.ceil_le_maxIncidentLines

/-- Incident-line-number bound in `EuclideanSpace ℝ (Fin 2)`: every finite non-collinear point set
`𝒳` distributed on three affine lines `p`, `q`, `r` passing through a common point `A` satisfies
`⌈(𝒳.card : ℝ) / 2⌉₊ ≤ maxIncidentLines ℝ 𝒳`. -/
theorem ceil_half_card_le_maxIncidentLines_of_subset_three_concurrent_lines
    {𝒳 : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))))
    {p q r : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hp : p.IsAffineLine) (hq : q.IsAffineLine) (hr : r.IsAffineLine)
    {A : EuclideanSpace ℝ (Fin 2)} (hAp : A ∈ p) (hAq : A ∈ q) (hAr : A ∈ r)
    (hsub : (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (p : Set (EuclideanSpace ℝ (Fin 2))) ∪ (q : Set _) ∪ (r : Set _)) :
    ⌈(𝒳.card : ℝ) / 2⌉₊ ≤ maxIncidentLines ℝ 𝒳 := by
  obtain ⟨P, hP⟩ :=
    exists_isOrdinaryPoint_of_subset_three_concurrent_lines hnc hp hq hr hAp hAq hAr hsub
  exact hP.ceil_le_maxIncidentLines

end MainTheorems

/-! ### 5. Concrete Concurrent-Line Witnesses -/

section Witnesses

private lemma stdDirVec_injective : Function.Injective stdDirVec := by
  intro i j h
  have hi : stdDirVec i ∈ stdRay i := by
    rw [stdRay_def, mem_openRayFrom_iff]; exact ⟨1, one_pos, by simp⟩
  have hj : stdDirVec i ∈ stdRay j := by
    rw [h, stdRay_def, mem_openRayFrom_iff]; exact ⟨1, one_pos, by simp⟩
  by_contra hij
  exact Set.disjoint_left.mp (disjoint_stdRay hij) hi hj

private lemma stdDirVec_mem_stdConcurrentLines (i : Fin 6) :
    stdDirVec i ∈
      (stdLineP : Set (EuclideanSpace ℝ (Fin 2))) ∪ (stdLineQ : Set _) ∪ (stdLineR : Set _) := by
  fin_cases i
  · exact Or.inl (Or.inl (by simp))
  · exact Or.inl (Or.inr (by simp))
  · exact Or.inr (by simp)
  · exact Or.inl (Or.inl (by simp))
  · exact Or.inl (Or.inr (by simp))
  · exact Or.inr (by simp)

private lemma not_collinear_six_stdDirVec :
    ¬ Collinear ℝ ((Finset.univ.image stdDirVec : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  have h0_mem : stdDirVec 0 ∈
      ((Finset.univ.image stdDirVec : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem stdDirVec (Finset.mem_univ 0))
  have h3_mem : stdDirVec 3 ∈
      ((Finset.univ.image stdDirVec : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem stdDirVec (Finset.mem_univ 3))
  have h1_mem : stdDirVec 1 ∈
      ((Finset.univ.image stdDirVec : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem stdDirVec (Finset.mem_univ 1))
  have h03 : stdDirVec 0 ≠ stdDirVec 3 := stdDirVec_injective.ne (by decide)
  have hline : stdLineP = line[ℝ, stdDirVec 0, stdDirVec 3] :=
    isAffineLine_stdLineP.eq_affineSpan_pair h03 (by simp) (by simp)
  have h1_in : stdDirVec 1 ∈ stdLineP :=
    hline ▸ hcol.mem_affineSpan_of_mem_of_ne h0_mem h3_mem h1_mem h03
  have h1_zero := mem_stdLineP_iff.mp h1_in
  simp at h1_zero

private lemma stdConcurrentLines_mem_spannedLines_of_subset
    {𝒳 : Finset (EuclideanSpace ℝ (Fin 2))} (h : Finset.univ.image stdDirVec ⊆ 𝒳) :
    stdLineP ∈ spannedLines ℝ 𝒳 ∧ stdLineQ ∈ spannedLines ℝ 𝒳 ∧ stdLineR ∈ spannedLines ℝ 𝒳 := by
  have hmem : ∀ i : Fin 6, stdDirVec i ∈ 𝒳 := fun i ↦
    h (Finset.mem_image_of_mem stdDirVec (Finset.mem_univ i))
  have h03 : stdDirVec 0 ≠ stdDirVec 3 := stdDirVec_injective.ne (by decide)
  have h14 : stdDirVec 1 ≠ stdDirVec 4 := stdDirVec_injective.ne (by decide)
  have h25 : stdDirVec 2 ≠ stdDirVec 5 := stdDirVec_injective.ne (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [isAffineLine_stdLineP.eq_affineSpan_pair h03 (by simp) (by simp)]
    exact affineSpan_pair_mem_spannedLines (hmem 0) (hmem 3) h03
  · rw [isAffineLine_stdLineQ.eq_affineSpan_pair h14 (by simp) (by simp)]
    exact affineSpan_pair_mem_spannedLines (hmem 1) (hmem 4) h14
  · rw [isAffineLine_stdLineR.eq_affineSpan_pair h25 (by simp) (by simp)]
    exact affineSpan_pair_mem_spannedLines (hmem 2) (hmem 5) h25

/-- Explicit $6$-point non-collinear configuration in `EuclideanSpace ℝ (Fin 2)` distributed on
three pairwise distinct concurrent lines `stdLineP`, `stdLineQ`, `stdLineR` through `0` (`2` points
on each line, with `0 ∉ 𝒳`), jointly satisfying every hypothesis of
`exists_isOrdinaryPoint_of_subset_three_concurrent_lines`. -/
theorem exists_three_concurrent_lines_witness_notMem_center :
    ∃ (𝒳 : Finset (EuclideanSpace ℝ (Fin 2)))
      (p q r : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
      (A : EuclideanSpace ℝ (Fin 2)),
      𝒳.card = 6 ∧
      ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      p.IsAffineLine ∧ q.IsAffineLine ∧ r.IsAffineLine ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      A ∈ p ∧ A ∈ q ∧ A ∈ r ∧ A ∉ 𝒳 ∧
      p ∈ spannedLines ℝ 𝒳 ∧ q ∈ spannedLines ℝ 𝒳 ∧ r ∈ spannedLines ℝ 𝒳 ∧
      (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (p : Set _) ∪ (q : Set _) ∪ (r : Set _) ∧
      (∃ P, IsOrdinaryPoint ℝ 𝒳 P) ∧
      3 ≤ maxIncidentLines ℝ 𝒳 := by
  classical
  let 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image stdDirVec
  have hcard : 𝒳.card = 6 := by
    rw [Finset.card_image_of_injective _ stdDirVec_injective, Finset.card_fin]
  have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ 𝒳 := by
    simp only [𝒳, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i ↦ stdDirVec_ne_zero i
  have hsub : (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (stdLineP : Set _) ∪ (stdLineQ : Set _) ∪ (stdLineR : Set _) := by
    intro x hx
    simp only [𝒳, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨i, rfl⟩ := hx; exact stdDirVec_mem_stdConcurrentLines i
  obtain ⟨hp_sp, hq_sp, hr_sp⟩ := stdConcurrentLines_mem_spannedLines_of_subset Finset.Subset.rfl
  have hA : (0 : EuclideanSpace ℝ (Fin 2)) ∈ stdLineP ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ stdLineQ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ stdLineR := ⟨by simp, by simp, by simp⟩
  have hord := exists_isOrdinaryPoint_of_subset_three_concurrent_lines
    not_collinear_six_stdDirVec isAffineLine_stdLineP isAffineLine_stdLineQ isAffineLine_stdLineR
    hA.1 hA.2.1 hA.2.2 hsub
  have hmax := ceil_half_card_le_maxIncidentLines_of_subset_three_concurrent_lines
    not_collinear_six_stdDirVec isAffineLine_stdLineP isAffineLine_stdLineQ isAffineLine_stdLineR
    hA.1 hA.2.1 hA.2.2 hsub
  have hceil : ⌈(𝒳.card : ℝ) / 2⌉₊ = 3 := by
    rw [hcard, Nat.ceil_eq_iff (by omega)]; push_cast; constructor <;> norm_num
  exact ⟨𝒳, stdLineP, stdLineQ, stdLineR, 0, hcard, not_collinear_six_stdDirVec,
    isAffineLine_stdLineP, isAffineLine_stdLineQ, isAffineLine_stdLineR,
    stdLineP_ne_stdLineQ, stdLineP_ne_stdLineR, stdLineQ_ne_stdLineR,
    hA.1, hA.2.1, hA.2.2, h0_not, hp_sp, hq_sp, hr_sp, hsub, hord, hceil ▸ hmax⟩

/-- Explicit $7$-point non-collinear configuration in `EuclideanSpace ℝ (Fin 2)` distributed on
three pairwise distinct concurrent lines `stdLineP`, `stdLineQ`, `stdLineR` through `0` with
`0 ∈ 𝒳`, jointly satisfying every hypothesis of
`exists_isOrdinaryPoint_of_subset_three_concurrent_lines`. -/
theorem exists_three_concurrent_lines_witness_mem_center :
    ∃ (𝒳 : Finset (EuclideanSpace ℝ (Fin 2)))
      (p q r : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
      (A : EuclideanSpace ℝ (Fin 2)),
      𝒳.card = 7 ∧
      ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      p.IsAffineLine ∧ q.IsAffineLine ∧ r.IsAffineLine ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      A ∈ p ∧ A ∈ q ∧ A ∈ r ∧ A ∈ 𝒳 ∧
      p ∈ spannedLines ℝ 𝒳 ∧ q ∈ spannedLines ℝ 𝒳 ∧ r ∈ spannedLines ℝ 𝒳 ∧
      (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (p : Set _) ∪ (q : Set _) ∪ (r : Set _) ∧
      (∃ P, IsOrdinaryPoint ℝ 𝒳 P) ∧
      4 ≤ maxIncidentLines ℝ 𝒳 := by
  classical
  let 𝒳₆ : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image stdDirVec
  let 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)) := insert 0 𝒳₆
  have h0_not₆ : (0 : EuclideanSpace ℝ (Fin 2)) ∉ 𝒳₆ := by
    simp only [𝒳₆, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i ↦ stdDirVec_ne_zero i
  have hcard : 𝒳.card = 7 := by
    rw [Finset.card_insert_of_notMem h0_not₆,
      Finset.card_image_of_injective _ stdDirVec_injective, Finset.card_fin]
  have hnc : ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) := fun hcol ↦
    not_collinear_six_stdDirVec
      (hcol.subset (Finset.coe_subset.mpr (Finset.subset_insert 0 𝒳₆)))
  have hA : (0 : EuclideanSpace ℝ (Fin 2)) ∈ stdLineP ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ stdLineQ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ stdLineR := ⟨by simp, by simp, by simp⟩
  have hsub : (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (stdLineP : Set _) ∪ (stdLineQ : Set _) ∪ (stdLineR : Set _) := by
    intro x hx; simp only [𝒳, Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx₆
    · exact Or.inl (Or.inl hA.1)
    · simp only [𝒳₆, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx₆
      obtain ⟨i, rfl⟩ := hx₆; exact stdDirVec_mem_stdConcurrentLines i
  obtain ⟨hp_sp, hq_sp, hr_sp⟩ :=
    stdConcurrentLines_mem_spannedLines_of_subset (Finset.subset_insert 0 𝒳₆)
  have hord := exists_isOrdinaryPoint_of_subset_three_concurrent_lines
    hnc isAffineLine_stdLineP isAffineLine_stdLineQ isAffineLine_stdLineR hA.1 hA.2.1 hA.2.2 hsub
  have hmax := ceil_half_card_le_maxIncidentLines_of_subset_three_concurrent_lines
    hnc isAffineLine_stdLineP isAffineLine_stdLineQ isAffineLine_stdLineR hA.1 hA.2.1 hA.2.2 hsub
  have hceil : ⌈(𝒳.card : ℝ) / 2⌉₊ = 4 := by
    rw [hcard, Nat.ceil_eq_iff (by omega)]; push_cast; constructor <;> norm_num
  exact ⟨𝒳, stdLineP, stdLineQ, stdLineR, 0, hcard, hnc,
    isAffineLine_stdLineP, isAffineLine_stdLineQ, isAffineLine_stdLineR,
    stdLineP_ne_stdLineQ, stdLineP_ne_stdLineR, stdLineQ_ne_stdLineR,
    hA.1, hA.2.1, hA.2.2, Finset.mem_insert_self 0 𝒳₆, hp_sp, hq_sp, hr_sp, hsub, hord,
    hceil ▸ hmax⟩

end Witnesses

end AffineSubspace

end Papers.arxiv_2501_18406
