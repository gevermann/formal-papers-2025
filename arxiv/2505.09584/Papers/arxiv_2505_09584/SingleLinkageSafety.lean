module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelby Cox, John Sabol, Roan Talbut, Ruriko
   Yoshida, "Tropical Fermat-Weber Points over Spaces of $M$-Ultrametrics", arXiv:2505.09584v1,
   https://arxiv.org/abs/2505.09584v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.SingleLinkage
public import Papers.arxiv_2505_09584.AttesonUpperBounds
public import Papers.arxiv_2505_09584.PhylogeneticTrees

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Linkage Ultrametric, Buneman Realization, and Safety Radius

This module constructs the subdominant ultrametric `singleLinkageMatrix` and its canonical Buneman
equidistant phylogenetic tree realization `ultrametricToTree`, and proves the sharp single-linkage
safety-radius theorems (`hasEquidistantHeightGapSafetyRadius_singleLinkage_half`,
`hasEquidistantBranchSafetyRadius_singleLinkage_one`,
`isGreatest_equidistantHeightGapSafetyRadius_singleLinkage`,
`isGreatest_equidistantBranchSafetyRadius_singleLinkage`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_09584.singleLinkageMatrix`, `Papers.arxiv_2505_09584.ultrametricToTree`,
  `Papers.arxiv_2505_09584.singleLinkageReconstruction`: subdominant single-linkage
  ultrametric, Buneman equidistant realization, and single-linkage tree reconstruction.
- `Papers.arxiv_2505_09584.not_hasTreeSafetyRadius_singleLinkage_half`,
  `Papers.arxiv_2505_09584.hasEquidistantHeightGapSafetyRadius_singleLinkage_half`,
  `Papers.arxiv_2505_09584.hasEquidistantBranchSafetyRadius_singleLinkage_one`,
  `Papers.arxiv_2505_09584.isGreatest_equidistantHeightGapSafetyRadius_singleLinkage`,
  `Papers.arxiv_2505_09584.isGreatest_equidistantBranchSafetyRadius_singleLinkage`: sharp
  single-linkage safety-radius theorems and unrestricted rooted-tree counterexample.

## Source correspondence

- Section 2.1 (`prototype.tex`, lines 223–244):
  `singleLinkageMatrix`, `ultrametricToTree`, `singleLinkageReconstruction`,
  `hasEquidistantHeightGapSafetyRadius_singleLinkage_half`,
  `hasEquidistantBranchSafetyRadius_singleLinkage_one`,
  `isGreatest_equidistantHeightGapSafetyRadius_singleLinkage`,
  `isGreatest_equidistantBranchSafetyRadius_singleLinkage`.

## Formalization Notes

- Over unrestricted binary rooted trees ($p \ge 3$), distinct rooted topologies can induce the
  same leaf-to-leaf path metric, refuting $s = 1/2$ without `IsEquidistant`
  (`not_hasTreeSafetyRadius_singleLinkage_half`).
- On equidistant binary rooted trees ($p \ge 3$), shortening or extending an internal edge of
  length $l(e)$ shifts inter-clade leaf-to-leaf distances by $2 l(e)$, so the sharp
  single-linkage safety radius is $1/2$ in cluster-gap units $2 \min_{e \in E^\circ(T)} l(e)$ and
  $1$ in branch-length units $\min_{e \in E^\circ(T)} l(e)$.
-/

public section

namespace Papers.arxiv_2505_09584

section SingleLinkageMatrix
variable {p : ℕ}

/-- The subdominant single-linkage ultrametric matrix $D^* \in \mathcal{U}_p$ of a dissimilarity
matrix $D \in \mathcal{D}_p$, given by `ProbabilityTheory.ultrametricDist Finset.univ`. -/
noncomputable def singleLinkageMatrix (D : DissimilarityMatrix p) : DissimilarityMatrix p where
  entry i j := ProbabilityTheory.ultrametricDist Finset.univ (fun a b ↦ D a b) i j
  nonneg i j := ProbabilityTheory.ultrametricDist_nonneg (fun a _ b _ ↦ D.apply_nonneg a b) i j
  diag_zero i := ProbabilityTheory.ultrametricDist_self Finset.univ (fun a b ↦ D a b) i
  symm i j := ProbabilityTheory.ultrametricDist_symm (fun a _ b _ ↦ D.apply_symm a b) i j

@[simp]
theorem singleLinkageMatrix_apply (D : DissimilarityMatrix p) (i j : Fin p) :
    singleLinkageMatrix D i j =
      ProbabilityTheory.ultrametricDist Finset.univ (fun a b ↦ D a b) i j := by rfl

/-- The single-linkage matrix `singleLinkageMatrix D` is always an ultrametric. -/
theorem isUltrametricMatrix_singleLinkageMatrix (D : DissimilarityMatrix p) :
    IsUltrametricMatrix (singleLinkageMatrix D) :=
  (isUltrametricMatrix_iff_le_max _).mpr fun i j k ↦
    ProbabilityTheory.ultrametricDist_le_max (fun a _ b _ ↦ D.apply_nonneg a b)
      (Finset.mem_univ i) (Finset.mem_univ j) (Finset.mem_univ k)

/-- Entrywise sub-dominance `singleLinkageMatrix D i j ≤ D i j`. -/
theorem singleLinkageMatrix_le (D : DissimilarityMatrix p) (i j : Fin p) :
    singleLinkageMatrix D i j ≤ D i j := by
  by_cases hij : i = j
  · subst hij; simp
  · exact ProbabilityTheory.ultrametricDist_le_of_ne (fun a b ↦ D a b)
      (Finset.mem_univ i) (Finset.mem_univ j) hij

/-- Maximal sub-ultrametricity: any ultrametric $U \le D$ satisfies $U \le D^*$. -/
theorem le_singleLinkageMatrix {D U : DissimilarityMatrix p} (hU : IsUltrametricMatrix U)
    (hle : ∀ i j : Fin p, U i j ≤ D i j) (i j : Fin p) :
    U i j ≤ singleLinkageMatrix D i j :=
  ProbabilityTheory.le_ultrametricDist (fun a _ ↦ by simp)
    (fun a _ b _ _ ↦ hle a b)
    (fun a _ b _ c _ ↦ (isUltrametricMatrix_iff_le_max U).mp hU a b c)
    (Finset.mem_univ i) (Finset.mem_univ j)

/-- Non-expansiveness of single-linkage projection relative to any ultrametric $D_1$:
$\|D_1 - D_2^*\|_\infty \le \|D_1 - D_2\|_\infty$. -/
theorem linfDist_singleLinkageMatrix_le {D₁ D₂ : DissimilarityMatrix p}
    (hU : IsUltrametricMatrix D₁) :
    linfDist D₁ (singleLinkageMatrix D₂) ≤ linfDist D₁ D₂ := by
  let δ := linfDist D₁ D₂
  have hδ : 0 ≤ δ := linfDist_nonneg D₁ D₂
  rw [linfDist_le_iff hδ]; intro i j
  have h_upper : singleLinkageMatrix D₂ i j ≤ D₁ i j + δ := by
    have h1 := singleLinkageMatrix_le D₂ i j
    have h2 := (abs_le.mp (abs_sub_le_linfDist D₁ D₂ i j)).1
    linarith
  have hf_diag : ∀ a ∈ (Finset.univ : Finset (Fin p)), D₁ a a - δ ≤ 0 := fun a _ ↦ by
    rw [D₁.apply_self]; linarith
  have hf_le : ∀ a ∈ (Finset.univ : Finset (Fin p)),
      ∀ b ∈ (Finset.univ : Finset (Fin p)), a ≠ b → D₁ a b - δ ≤ D₂ a b := fun a _ b _ _ ↦ by
    linarith [(abs_le.mp (abs_sub_le_linfDist D₁ D₂ a b)).2]
  have hf_ultra : ∀ a ∈ (Finset.univ : Finset (Fin p)),
      ∀ b ∈ (Finset.univ : Finset (Fin p)), ∀ c ∈ (Finset.univ : Finset (Fin p)),
        D₁ a c - δ ≤ max (D₁ a b - δ) (D₁ b c - δ) := fun a _ b _ c _ ↦ by
    have hu := (isUltrametricMatrix_iff_le_max D₁).mp hU a b c
    rcases le_max_iff.mp hu with h1 | h2
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  have h_lower : D₁ i j - δ ≤ singleLinkageMatrix D₂ i j :=
    ProbabilityTheory.le_ultrametricDist hf_diag hf_le hf_ultra
      (Finset.mem_univ i) (Finset.mem_univ j)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SingleLinkageMatrix

section BunemanRealization
variable {p : ℕ}

private noncomputable def starPhyloTree (p : ℕ) : RootedPhyloTree p :=
  let r₀ : Fin (1 + p) := ⟨0, by omega⟩
  let par : Fin (1 + p) → Fin (1 + p) := fun _ ↦ r₀
  let rk : Fin (1 + p) → ℕ := fun v ↦ if v.1 = 0 then 0 else 1
  have hrk : ∀ v : Fin (1 + p), v ≠ r₀ → rk (par v) < rk v := fun v hv ↦ by
    have hv0 : v.1 ≠ 0 := fun h ↦ hv (Fin.ext h)
    change rk r₀ < rk v; dsimp [rk, r₀]; split_ifs <;> omega
  { numVertices := 1 + p
    graph := parentGraph r₀ par
    isTree := isTree_parentGraph r₀ par rk hrk
    root := r₀
    leaf := ⟨fun i ↦ ⟨1 + i.1, by omega⟩, fun i j h ↦
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
    root_not_leaf := by
      rintro ⟨i, hi⟩
      have hval : (⟨1 + i.1, by omega⟩ : Fin (1 + p)).1 = r₀.1 := congrArg Fin.val hi
      dsimp [r₀] at hval; omega
    ncard_neighborSet_leaf := fun i ↦ by
      have hne : (⟨1 + i.1, by omega⟩ : Fin (1 + p)) ≠ r₀ := fun h ↦ by
        have hval : 1 + i.1 = 0 := congrArg Fin.val h
        omega
      change ((parentGraph r₀ par).neighborSet ⟨1 + i.1, by omega⟩).ncard = 1
      rw [parentGraph_ncard_neighborSet_of_ne hrk hne]
      have hemp : {v : Fin (1 + p) | v ≠ r₀ ∧ par v = ⟨1 + i.1, by omega⟩} = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ h; have hval : 0 = 1 + i.1 := congrArg Fin.val h; omega
      rw [hemp, Set.ncard_empty]
    two_le_ncard_neighborSet_root := fun hp ↦ by
      rw [parentGraph_neighborSet_root hrk]
      have hset : {v : Fin (1 + p) | v ≠ r₀ ∧ par v = r₀} = {v : Fin (1 + p) | v ≠ r₀} := by
        ext; simp [par]
      rw [hset]
      have hsub : ({⟨1, by omega⟩, ⟨2, by omega⟩} : Set (Fin (1 + p))) ⊆
          {v : Fin (1 + p) | v ≠ r₀} := by
        rintro v (rfl | rfl) <;> intro h <;> have := congrArg Fin.val h <;> dsimp [r₀] at this <;>
          omega
      have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
      rwa [Set.ncard_insert_of_notMem (by simp [Fin.ext_iff]), Set.ncard_singleton] at hcard
    three_le_ncard_neighborSet_internal := fun v hv hleaf ↦ by
      exfalso; have hv0 : v.1 ≠ 0 := fun h ↦ hv (Fin.ext h)
      exact hleaf ⟨⟨v.1 - 1, by omega⟩, Fin.ext (by
        change 1 + (v.1 - 1) = v.1; omega)⟩
    edgeWeight := fun _ ↦ 0
    edgeWeight_nonneg := fun _ _ ↦ le_rfl }

private lemma starPhyloTree_isEquidistant : (starPhyloTree p).IsEquidistant := by
  refine ⟨0, fun i ↦ ?_⟩
  rw [RootedPhyloTree.pathDist_def]
  exact List.sum_eq_zero fun x hx ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl

private noncomputable def closedBall (D : DissimilarityMatrix p) (i : Fin p) (r : ℝ) :
    Finset (Fin p) :=
  @Finset.filter (Fin p) (fun j ↦ D i j ≤ r) (fun _ ↦ Classical.propDecidable _) Finset.univ

private lemma mem_closedBall {D : DissimilarityMatrix p} {i : Fin p} {r : ℝ} {j : Fin p} :
    j ∈ closedBall D i r ↔ D i j ≤ r := by
  rw [closedBall, @Finset.mem_filter]; simp

private lemma self_mem_closedBall {D : DissimilarityMatrix p} {i : Fin p} {r : ℝ} (hr : 0 ≤ r) :
    i ∈ closedBall D i r := mem_closedBall.mpr (by simpa using hr)

private lemma closedBall_eq_of_mem {D : DissimilarityMatrix p} (hU : IsUltrametricMatrix D)
    {i k : Fin p} {r : ℝ} (hk : k ∈ closedBall D i r) :
    closedBall D k r = closedBall D i r := by
  have hik : D i k ≤ r := mem_closedBall.mp hk
  have hu := (isUltrametricMatrix_iff_le_max D).mp hU
  ext j; simp only [mem_closedBall]
  exact ⟨fun hkj ↦ (hu i k j).trans (max_le hik hkj),
    fun hij ↦ (hu k i j).trans (max_le (by rwa [D.apply_symm k i]) hij)⟩

private lemma closedBall_laminar {D : DissimilarityMatrix p} (hU : IsUltrametricMatrix D)
    {i₁ i₂ : Fin p} {r₁ r₂ : ℝ} (hne : (closedBall D i₁ r₁ ∩ closedBall D i₂ r₂).Nonempty) :
    closedBall D i₁ r₁ ⊆ closedBall D i₂ r₂ ∨ closedBall D i₂ r₂ ⊆ closedBall D i₁ r₁ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
  rw [← closedBall_eq_of_mem hU hx₁, ← closedBall_eq_of_mem hU hx₂]
  rcases le_total r₁ r₂ with h | h
  · exact Or.inl fun j hj ↦ mem_closedBall.mpr ((mem_closedBall.mp hj).trans h)
  · exact Or.inr fun j hj ↦ mem_closedBall.mpr ((mem_closedBall.mp hj).trans h)

private noncomputable def cladeDiam (D : DissimilarityMatrix p) (C : Finset (Fin p)) : ℝ :=
  if hC : C.Nonempty then C.sup' hC (fun a ↦ C.sup' hC (fun b ↦ D a b)) else 0

private lemma le_cladeDiam {D : DissimilarityMatrix p} {C : Finset (Fin p)} {a b : Fin p}
    (ha : a ∈ C) (hb : b ∈ C) : D a b ≤ cladeDiam D C := by
  have hne : C.Nonempty := ⟨a, ha⟩
  rw [cladeDiam]; split_ifs
  exact (Finset.le_sup' (D a) hb).trans (Finset.le_sup' (fun x ↦ C.sup' hne (fun y ↦ D x y)) ha)

private lemma cladeDiam_le {D : DissimilarityMatrix p} {C : Finset (Fin p)} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a ∈ C, ∀ b ∈ C, D a b ≤ r) : cladeDiam D C ≤ r := by
  rw [cladeDiam]; split_ifs
  · exact Finset.sup'_le _ _ fun a ha ↦ Finset.sup'_le _ _ fun b hb ↦ h a ha b hb
  · exact hr

private lemma cladeDiam_nonneg (D : DissimilarityMatrix p) (C : Finset (Fin p)) :
    0 ≤ cladeDiam D C := by
  by_cases hne : C.Nonempty
  · obtain ⟨a, ha⟩ := hne
    exact (D.apply_nonneg a a).trans (le_cladeDiam ha ha)
  · rw [cladeDiam]; split_ifs; exact le_rfl

private lemma cladeDiam_mono {D : DissimilarityMatrix p} {C₁ C₂ : Finset (Fin p)}
    (hsub : C₁ ⊆ C₂) : cladeDiam D C₁ ≤ cladeDiam D C₂ :=
  cladeDiam_le (cladeDiam_nonneg D C₂) fun _ ha _ hb ↦ le_cladeDiam (hsub ha) (hsub hb)

private lemma cladeDiam_closedBall_eq {D : DissimilarityMatrix p} (hU : IsUltrametricMatrix D)
    {i j : Fin p} : cladeDiam D (closedBall D i (D i j)) = D i j := by
  refine le_antisymm (cladeDiam_le (D.apply_nonneg i j) fun a ha b hb ↦ ?_)
    (le_cladeDiam (self_mem_closedBall (D.apply_nonneg i j)) (mem_closedBall.mpr le_rfl))
  have hua : D a i ≤ D i j := by rw [D.apply_symm a i]; exact mem_closedBall.mp ha
  have hub : D i b ≤ D i j := mem_closedBall.mp hb
  exact ((isUltrametricMatrix_iff_le_max D).mp hU a i b).trans (max_le hua hub)

private lemma cladeDiam_lt_of_ssubset {D : DissimilarityMatrix p} (hU : IsUltrametricMatrix D)
    {C₁ C₂ : Finset (Fin p)} (hsub : C₁ ⊂ C₂)
    (h₁ : ∃ i ∈ C₁, ∃ r : ℝ, 0 ≤ r ∧ C₁ = closedBall D i r) :
    cladeDiam D C₁ < cladeDiam D C₂ := by
  obtain ⟨i, hi, r, hr, rfl⟩ := h₁
  obtain ⟨j, hj₂, hj₁⟩ := Finset.exists_of_ssubset hsub
  have hlt : r < D i j := by
    by_contra hle; push Not at hle; exact hj₁ (mem_closedBall.mpr hle)
  have hdiam₁ : cladeDiam D (closedBall D i r) ≤ r :=
    cladeDiam_le hr fun a ha b hb ↦ by
      have hua : D a i ≤ r := by rw [D.apply_symm a i]; exact mem_closedBall.mp ha
      have hub : D i b ≤ r := mem_closedBall.mp hb
      exact ((isUltrametricMatrix_iff_le_max D).mp hU a i b).trans (max_le hua hub)
  exact hdiam₁.trans_lt (hlt.trans_le (le_cladeDiam (hsub.subset hi) hj₂))

private noncomputable def ultraClades (D : DissimilarityMatrix p) : Finset (Finset (Fin p)) :=
  @Finset.filter (Finset (Fin p))
    (fun C ↦ 2 ≤ C.card ∧ ∃ i ∈ C, ∃ r : ℝ, 0 ≤ r ∧ C = closedBall D i r)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

private lemma mem_ultraClades {D : DissimilarityMatrix p} {C : Finset (Fin p)} :
    C ∈ ultraClades D ↔ 2 ≤ C.card ∧ ∃ i ∈ C, ∃ r : ℝ, 0 ≤ r ∧ C = closedBall D i r := by
  rw [ultraClades, @Finset.mem_filter]; simp

private lemma univ_mem_ultraClades (hp : 2 ≤ p) (D : DissimilarityMatrix p) :
    (Finset.univ : Finset (Fin p)) ∈ ultraClades D := by
  rw [mem_ultraClades]
  refine ⟨by rw [Finset.card_fin]; exact hp, ⟨0, by omega⟩, Finset.mem_univ _,
    cladeDiam D Finset.univ, cladeDiam_nonneg D _, ?_⟩
  ext j; simp [mem_closedBall, le_cladeDiam]

private lemma ultraClades_laminar {D : DissimilarityMatrix p} (hU : IsUltrametricMatrix D)
    {C₁ C₂ : Finset (Fin p)} (h₁ : C₁ ∈ ultraClades D) (h₂ : C₂ ∈ ultraClades D)
    (hne : (C₁ ∩ C₂).Nonempty) : C₁ ⊆ C₂ ∨ C₂ ⊆ C₁ := by
  obtain ⟨-, i₁, -, r₁, -, rfl⟩ := mem_ultraClades.mp h₁
  obtain ⟨-, i₂, -, r₂, -, rfl⟩ := mem_ultraClades.mp h₂
  exact closedBall_laminar hU hne

private noncomputable def cladeMap {D : DissimilarityMatrix p} :
    {C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p → Finset (Fin p)
  | Sum.inl C => C.1
  | Sum.inr i => {i}

private lemma cladeMap_nonempty {D : DissimilarityMatrix p}
    (x : {C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p) : (cladeMap x).Nonempty := by
  rcases x with ⟨C, hC⟩ | i
  · have hpos : 0 < C.card := by have := (mem_ultraClades.mp hC).1; omega
    exact Finset.card_pos.mp hpos
  · exact Finset.singleton_nonempty i

private lemma cladeMap_injective {D : DissimilarityMatrix p} :
    Function.Injective (cladeMap (D := D)) := by
  rintro (⟨C₁, h₁⟩ | i₁) (⟨C₂, h₂⟩ | i₂) h
  · dsimp [cladeMap] at h; subst h; rfl
  · exfalso; have h1 := (mem_ultraClades.mp h₁).1
    have h1' : C₁.card = ({i₂} : Finset (Fin p)).card := congrArg Finset.card h
    rw [Finset.card_singleton] at h1'; omega
  · exfalso; have h2 := (mem_ultraClades.mp h₂).1
    have h2' : ({i₁} : Finset (Fin p)).card = C₂.card := congrArg Finset.card h
    rw [Finset.card_singleton] at h2'; omega
  · dsimp [cladeMap] at h; rw [Finset.singleton_injective h]

private lemma cladeMap_ssubset_univ (hp : 2 ≤ p) {D : DissimilarityMatrix p}
    {x : {C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p}
    (hx : x ≠ Sum.inl ⟨Finset.univ, univ_mem_ultraClades hp D⟩) :
    cladeMap x ⊂ Finset.univ := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ hx ?_⟩
  apply cladeMap_injective; exact heq

private noncomputable def ultraStrictSupersets (D : DissimilarityMatrix p)
    (x : {C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p) : Finset (Finset (Fin p)) :=
  @Finset.filter (Finset (Fin p)) (fun Q ↦ cladeMap x ⊂ Q)
    (fun _ ↦ Classical.propDecidable _) (ultraClades D)

private lemma mem_ultraStrictSupersets {D : DissimilarityMatrix p}
    {x : {C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p} {Q : Finset (Fin p)} :
    Q ∈ ultraStrictSupersets D x ↔ Q ∈ ultraClades D ∧ cladeMap x ⊂ Q := by
  rw [ultraStrictSupersets, @Finset.mem_filter]

private lemma ultraStrictSupersets_nonempty (hp : 2 ≤ p) (D : DissimilarityMatrix p)
    {x : {C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p}
    (hx : x ≠ Sum.inl ⟨Finset.univ, univ_mem_ultraClades hp D⟩) :
    (ultraStrictSupersets D x).Nonempty :=
  ⟨Finset.univ, mem_ultraStrictSupersets.mpr
    ⟨univ_mem_ultraClades hp D, cladeMap_ssubset_univ hp hx⟩⟩

private noncomputable def ultraPar (hp : 2 ≤ p) (D : DissimilarityMatrix p)
    (x : {C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p) :
    {C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p :=
  if hx : x = Sum.inl ⟨Finset.univ, univ_mem_ultraClades hp D⟩ then x
  else
    let hex := Finset.exists_min_image (ultraStrictSupersets D x) Finset.card
      (ultraStrictSupersets_nonempty hp D hx)
    Sum.inl ⟨Classical.choose hex, (mem_ultraStrictSupersets.mp (Classical.choose_spec hex).1).1⟩

private lemma ultraPar_spec (hp : 2 ≤ p) {D : DissimilarityMatrix p} (hU : IsUltrametricMatrix D)
    {x : {C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p}
    (hx : x ≠ Sum.inl ⟨Finset.univ, univ_mem_ultraClades hp D⟩) :
    ∃ P : {C : Finset (Fin p) // C ∈ ultraClades D},
      ultraPar hp D x = Sum.inl P ∧ cladeMap x ⊂ P.1 ∧
        ∀ Q ∈ ultraClades D, cladeMap x ⊂ Q → P.1 ⊆ Q := by
  classical
  have hex := Finset.exists_min_image (ultraStrictSupersets D x) Finset.card
    (ultraStrictSupersets_nonempty hp D hx)
  set P₀ := Classical.choose hex
  have hP₀ := Classical.choose_spec hex
  have hP₀_mem := mem_ultraStrictSupersets.mp hP₀.1
  refine ⟨⟨P₀, hP₀_mem.1⟩, ?_, hP₀_mem.2, fun Q hQ hxQ ↦ ?_⟩
  · dsimp [ultraPar]; split_ifs with h <;> [exact absurd h hx; rfl]
  · obtain ⟨z, hz⟩ := cladeMap_nonempty x
    have hne : (P₀ ∩ Q).Nonempty := ⟨z, Finset.mem_inter.mpr
      ⟨hP₀_mem.2.subset hz, hxQ.subset hz⟩⟩
    rcases ultraClades_laminar hU hP₀_mem.1 hQ hne with hPQ | hQP
    · exact hPQ
    · have hcard := hP₀.2 Q (mem_ultraStrictSupersets.mpr ⟨hQ, hxQ⟩)
      exact (Finset.eq_of_subset_of_card_le hQP hcard).symm.subset

private lemma ultraPar_eq_inl_iff (hp : 2 ≤ p) {D : DissimilarityMatrix p}
    (hU : IsUltrametricMatrix D)
    {x : {C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p}
    {C : {C : Finset (Fin p) // C ∈ ultraClades D}}
    (hx : x ≠ Sum.inl ⟨Finset.univ, univ_mem_ultraClades hp D⟩) :
    ultraPar hp D x = Sum.inl C ↔
      cladeMap x ⊂ C.1 ∧ ∀ Q ∈ ultraClades D, cladeMap x ⊂ Q → C.1 ⊆ Q := by
  constructor
  · intro h
    obtain ⟨P, hP, hsub, hmin⟩ := ultraPar_spec hp hU hx
    rw [hP] at h
    obtain rfl := Sum.inl.inj h
    exact ⟨hsub, hmin⟩
  · rintro ⟨hsub, hmin⟩
    obtain ⟨P, hP, hsubP, hminP⟩ := ultraPar_spec hp hU hx
    rw [hP]; congr 1; apply Subtype.ext
    exact Finset.Subset.antisymm (hminP C.1 C.2 hsub) (hmin P.1 P.2 hsubP)

private noncomputable def ultraRk {D : DissimilarityMatrix p}
    (x : {C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p) : ℕ :=
  p - (cladeMap x).card

private lemma ultra_hrk (hp : 2 ≤ p) (D : DissimilarityMatrix p) (hU : IsUltrametricMatrix D)
    (v : {C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p)
    (hv : v ≠ Sum.inl ⟨Finset.univ, univ_mem_ultraClades hp D⟩) :
    ultraRk (ultraPar hp D v) < ultraRk v := by
  obtain ⟨P, hP, hsub, -⟩ := ultraPar_spec hp hU hv
  rw [hP]; change p - P.1.card < p - (cladeMap v).card
  have hlt : (cladeMap v).card < P.1.card := Finset.card_lt_card hsub
  have hle : P.1.card ≤ p := by simpa [Finset.card_fin] using Finset.card_le_univ P.1
  omega

private lemma mem_clade_exists_child (hp : 2 ≤ p) {D : DissimilarityMatrix p}
    (hU : IsUltrametricMatrix D) {C : {C : Finset (Fin p) // C ∈ ultraClades D}} {i : Fin p}
    (hi : i ∈ C.1) :
    ∃ x : {C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p,
      x ≠ Sum.inl ⟨Finset.univ, univ_mem_ultraClades hp D⟩ ∧
        ultraPar hp D x = Sum.inl C ∧ i ∈ cladeMap x := by
  classical
  let S : Finset (Finset (Fin p)) :=
    (ultraClades D).filter (fun Q ↦ i ∈ Q ∧ Q ⊂ C.1)
  by_cases hS : S.Nonempty
  · obtain ⟨Q₀, hQ₀, hmax⟩ := Finset.exists_max_image S Finset.card hS
    have hQ₀' := Finset.mem_filter.mp hQ₀
    have hne : (Sum.inl ⟨Q₀, hQ₀'.1⟩ : {C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p) ≠
        Sum.inl ⟨Finset.univ, univ_mem_ultraClades hp D⟩ := by
      intro heq
      have heq' : Q₀ = Finset.univ := congrArg (fun z : _ ↦ z.1) (Sum.inl.inj heq)
      have hss := hQ₀'.2.2; rw [heq'] at hss
      exact hss.ne (Finset.eq_univ_of_forall fun z ↦ hss.subset (Finset.mem_univ z)).symm
    refine ⟨Sum.inl ⟨Q₀, hQ₀'.1⟩, hne, (ultraPar_eq_inl_iff hp hU hne).mpr ⟨hQ₀'.2.2, ?_⟩,
      hQ₀'.2.1⟩
    intro R hR hQ₀R
    have hne_CR : (C.1 ∩ R).Nonempty :=
      ⟨i, Finset.mem_inter.mpr ⟨hi, hQ₀R.subset hQ₀'.2.1⟩⟩
    rcases ultraClades_laminar hU C.2 hR hne_CR with hCR | hRC
    · exact hCR
    · by_cases heq : R = C.1
      · exact heq.symm.subset
      · exfalso
        have hss : R ⊂ C.1 := Finset.ssubset_iff_subset_ne.mpr ⟨hRC, heq⟩
        have hR_mem : R ∈ S := Finset.mem_filter.mpr ⟨hR, hQ₀R.subset hQ₀'.2.1, hss⟩
        have hle := hmax R hR_mem
        exact hQ₀R.ne (Finset.eq_of_subset_of_card_le hQ₀R.subset hle)
  · have hne : (Sum.inr i : {C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p) ≠
        Sum.inl ⟨Finset.univ, univ_mem_ultraClades hp D⟩ := by simp
    refine ⟨Sum.inr i, hne, (ultraPar_eq_inl_iff hp hU hne).mpr ⟨?_, fun R hR hsub ↦ ?_⟩,
      by simp [cladeMap]⟩
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hi, fun heq ↦ ?_⟩
      have hc := (mem_ultraClades.mp C.2).1
      have hcard : ({i} : Finset (Fin p)).card = C.1.card := congrArg Finset.card heq
      rw [Finset.card_singleton] at hcard; omega
    · have hiR : i ∈ R := hsub.subset (by simp [cladeMap])
      have hne_CR : (C.1 ∩ R).Nonempty := ⟨i, Finset.mem_inter.mpr ⟨hi, hiR⟩⟩
      rcases ultraClades_laminar hU C.2 hR hne_CR with hCR | hRC
      · exact hCR
      · by_cases heq : R = C.1
        · exact heq.symm.subset
        · exfalso; apply hS; refine ⟨R, Finset.mem_filter.mpr ⟨hR, hiR, ?_⟩⟩
          exact Finset.ssubset_iff_subset_ne.mpr ⟨hRC, heq⟩

private lemma ultra_two_le_children (hp : 2 ≤ p) {D : DissimilarityMatrix p}
    (hU : IsUltrametricMatrix D) (C : {C : Finset (Fin p) // C ∈ ultraClades D}) :
    2 ≤ {x : {C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p |
      x ≠ Sum.inl ⟨Finset.univ, univ_mem_ultraClades hp D⟩ ∧
        ultraPar hp D x = Sum.inl C}.ncard := by
  have hc : 2 ≤ C.1.card := (mem_ultraClades.mp C.2).1
  have hpos : 0 < C.1.card := by omega
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp hpos
  obtain ⟨x₁, hx₁_ne, hx₁_par, hi₁_x⟩ := mem_clade_exists_child hp hU hi₁
  have hx₁_sub : cladeMap x₁ ⊂ C.1 :=
    ((ultraPar_eq_inl_iff hp hU hx₁_ne).mp hx₁_par).1
  obtain ⟨i₂, hi₂, hi₂_not⟩ := Finset.exists_of_ssubset hx₁_sub
  obtain ⟨x₂, hx₂_ne, hx₂_par, hi₂_x⟩ := mem_clade_exists_child hp hU hi₂
  have hne : x₁ ≠ x₂ := fun h ↦ hi₂_not (h ▸ hi₂_x)
  have hsub : ({x₁, x₂} : Set ({C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p)) ⊆
      {x | x ≠ Sum.inl ⟨Finset.univ, univ_mem_ultraClades hp D⟩ ∧
        ultraPar hp D x = Sum.inl C} := by
    rintro x (rfl | rfl)
    · exact ⟨hx₁_ne, hx₁_par⟩
    · exact ⟨hx₂_ne, hx₂_par⟩
  have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_insert_of_notMem (by simpa using hne), Set.ncard_singleton] at hcard

private abbrev UltraVert (D : DissimilarityMatrix p) : Type :=
  {C : Finset (Fin p) // C ∈ ultraClades D} ⊕ Fin p

private noncomputable abbrev ultraEquiv (D : DissimilarityMatrix p) :
    UltraVert D ≃ Fin (Fintype.card (UltraVert D)) :=
  Fintype.equivFin (UltraVert D)

private def ultraRoot (hp : 2 ≤ p) (D : DissimilarityMatrix p) : UltraVert D :=
  Sum.inl ⟨Finset.univ, univ_mem_ultraClades hp D⟩

private noncomputable def ultraParFin (hp : 2 ≤ p) (D : DissimilarityMatrix p) :
    Fin (Fintype.card (UltraVert D)) → Fin (Fintype.card (UltraVert D)) :=
  fun u ↦ ultraEquiv D (ultraPar hp D ((ultraEquiv D).symm u))

private noncomputable def ultraRkFin (D : DissimilarityMatrix p) :
    Fin (Fintype.card (UltraVert D)) → ℕ :=
  fun u ↦ ultraRk ((ultraEquiv D).symm u)

private lemma ultra_hrkFin (hp : 2 ≤ p) (D : DissimilarityMatrix p) (hU : IsUltrametricMatrix D)
    (u : Fin (Fintype.card (UltraVert D))) (hu : u ≠ ultraEquiv D (ultraRoot hp D)) :
    ultraRkFin D (ultraParFin hp D u) < ultraRkFin D u := by
  dsimp [ultraRkFin, ultraParFin]; rw [(ultraEquiv D).symm_apply_apply]
  exact ultra_hrk hp D hU ((ultraEquiv D).symm u) fun h ↦
    hu ((ultraEquiv D).symm.injective (by simpa [ultraRoot] using h))

private noncomputable def bunemanDepth {D : DissimilarityMatrix p} (x : UltraVert D) : ℝ :=
  (cladeDiam D Finset.univ - cladeDiam D (cladeMap x)) / 2

private lemma bunemanDepth_mono (hp : 2 ≤ p) {D : DissimilarityMatrix p}
    (hU : IsUltrametricMatrix D) (x : UltraVert D) (hx : x ≠ ultraRoot hp D) :
    bunemanDepth (ultraPar hp D x) ≤ bunemanDepth x := by
  obtain ⟨P, hP, hsub, -⟩ := ultraPar_spec hp hU hx
  rw [hP]
  have hmono : cladeDiam D (cladeMap x) ≤ cladeDiam D P.1 := cladeDiam_mono hsub.subset
  dsimp [bunemanDepth]
  change (cladeDiam D Finset.univ - cladeDiam D P.1) / 2 ≤
    (cladeDiam D Finset.univ - cladeDiam D (cladeMap x)) / 2
  linarith

private noncomputable def bunemanTree (hp : 2 ≤ p) {D : DissimilarityMatrix p}
    (hU : IsUltrametricMatrix D) : RootedPhyloTree p :=
  { numVertices := Fintype.card (UltraVert D)
    graph := parentGraph (ultraEquiv D (ultraRoot hp D)) (ultraParFin hp D)
    isTree := isTree_parentGraph (ultraEquiv D (ultraRoot hp D)) (ultraParFin hp D)
      (ultraRkFin D) (ultra_hrkFin hp D hU)
    root := ultraEquiv D (ultraRoot hp D)
    leaf := ⟨fun i ↦ ultraEquiv D (Sum.inr i),
      fun _ _ h ↦ Sum.inr.inj ((ultraEquiv D).injective h)⟩
    root_not_leaf := by
      rintro ⟨i, hi⟩
      have := (ultraEquiv D).injective hi
      cases this
    ncard_neighborSet_leaf := fun i ↦ by
      have hne : ultraEquiv D (Sum.inr i) ≠ ultraEquiv D (ultraRoot hp D) :=
        fun h ↦ by cases (ultraEquiv D).injective h
      change ((parentGraph (ultraEquiv D (ultraRoot hp D)) (ultraParFin hp D)).neighborSet
        (ultraEquiv D (Sum.inr i))).ncard = 1
      rw [parentGraph_ncard_neighborSet_of_ne (ultra_hrkFin hp D hU) hne]
      have hemp : {v : Fin (Fintype.card (UltraVert D)) |
          v ≠ ultraEquiv D (ultraRoot hp D) ∧
            ultraParFin hp D v = ultraEquiv D (Sum.inr i)} = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hv hpar
        have hv' : (ultraEquiv D).symm v ≠ ultraRoot hp D :=
          fun h ↦ hv ((ultraEquiv D).symm.injective (by simpa [ultraRoot] using h))
        obtain ⟨P, hP, -⟩ := ultraPar_spec hp hU hv'
        have h' : ultraPar hp D ((ultraEquiv D).symm v) = Sum.inr i :=
          (ultraEquiv D).injective hpar
        rw [hP] at h'; cases h'
      rw [hemp, Set.ncard_empty]
    two_le_ncard_neighborSet_root := fun _ ↦ by
      rw [parentGraph_neighborSet_root (ultra_hrkFin hp D hU)]
      have himg : {v : Fin (Fintype.card (UltraVert D)) |
          v ≠ ultraEquiv D (ultraRoot hp D) ∧
            ultraParFin hp D v = ultraEquiv D (ultraRoot hp D)} =
          ultraEquiv D '' {x : UltraVert D |
            x ≠ ultraRoot hp D ∧ ultraPar hp D x = ultraRoot hp D} := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_image]
        refine ⟨fun ⟨hv, hp⟩ ↦ ⟨(ultraEquiv D).symm v,
          ⟨fun h ↦ hv ((ultraEquiv D).symm.injective (by simpa [ultraRoot] using h)),
           (ultraEquiv D).injective hp⟩, (ultraEquiv D).apply_symm_apply v⟩,
          fun ⟨x, ⟨hx, hpx⟩, hxv⟩ ↦ ?_⟩
        subst hxv; exact ⟨fun h ↦ hx ((ultraEquiv D).injective h), by
          change ultraEquiv D (ultraPar hp D ((ultraEquiv D).symm (ultraEquiv D x))) =
            ultraEquiv D (ultraRoot hp D)
          rw [(ultraEquiv D).symm_apply_apply, hpx]⟩
      rw [himg, Set.ncard_image_of_injective _ (ultraEquiv D).injective]
      exact ultra_two_le_children hp hU ⟨Finset.univ, univ_mem_ultraClades hp D⟩
    three_le_ncard_neighborSet_internal := fun v hv hleaf ↦ by
      rcases hx : (ultraEquiv D).symm v with C | i
      · rw [parentGraph_ncard_neighborSet_of_ne (ultra_hrkFin hp D hU) hv]
        have himg : {u : Fin (Fintype.card (UltraVert D)) |
            u ≠ ultraEquiv D (ultraRoot hp D) ∧ ultraParFin hp D u = v} =
            ultraEquiv D '' {x : UltraVert D |
              x ≠ ultraRoot hp D ∧ ultraPar hp D x = Sum.inl C} := by
          ext u; simp only [Set.mem_ofPred_eq, Set.mem_image]
          refine ⟨fun ⟨hu, hpu⟩ ↦ ⟨(ultraEquiv D).symm u,
            ⟨fun h ↦ hu ((ultraEquiv D).symm.injective (by simpa [ultraRoot] using h)),
             by have h1 : ultraPar hp D ((ultraEquiv D).symm u) = (ultraEquiv D).symm v :=
                  (ultraEquiv D).injective (by simpa [ultraParFin] using hpu)
                exact h1.trans hx⟩, (ultraEquiv D).apply_symm_apply u⟩,
            fun ⟨x, ⟨hx', hpx⟩, hxu⟩ ↦ ?_⟩
          subst hxu; exact ⟨fun h ↦ hx' ((ultraEquiv D).injective h), by
            change ultraEquiv D (ultraPar hp D ((ultraEquiv D).symm (ultraEquiv D x))) = v
            rw [(ultraEquiv D).symm_apply_apply, hpx, ← hx, (ultraEquiv D).apply_symm_apply]⟩
        rw [himg, Set.ncard_image_of_injective _ (ultraEquiv D).injective]
        have h2 : 2 ≤ {x : UltraVert D |
            x ≠ ultraRoot hp D ∧ ultraPar hp D x = Sum.inl C}.ncard :=
          ultra_two_le_children hp hU C
        omega
      · exfalso; exact hleaf ⟨i, by
          change ultraEquiv D (Sum.inr i) = v; rw [← hx, (ultraEquiv D).apply_symm_apply]⟩
    edgeWeight := potWeight (fun u ↦ bunemanDepth ((ultraEquiv D).symm u))
    edgeWeight_nonneg := fun e _ ↦ potWeight_nonneg _ e }

private lemma bunemanTree_isAncestor_iff (hp : 2 ≤ p) {D : DissimilarityMatrix p}
    (hU : IsUltrametricMatrix D) (x y : UltraVert D) :
    (bunemanTree hp hU).isTree.IsAncestor (bunemanTree hp hU).root
        (ultraEquiv D x) (ultraEquiv D y) ↔ cladeMap y ⊆ cladeMap x := by
  have hmain : ∀ n : ℕ, ∀ y : UltraVert D, ultraRk y = n →
      ((bunemanTree hp hU).isTree.IsAncestor (bunemanTree hp hU).root
          (ultraEquiv D x) (ultraEquiv D y) ↔ cladeMap y ⊆ cladeMap x) := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hyn
      by_cases hy : y = ultraRoot hp D
      · subst hy
        change (isTree_parentGraph (ultraEquiv D (ultraRoot hp D)) (ultraParFin hp D)
            (ultraRkFin D) (ultra_hrkFin hp D hU)).IsAncestor
            (ultraEquiv D (ultraRoot hp D)) (ultraEquiv D x)
            (ultraEquiv D (ultraRoot hp D)) ↔ _
        rw [SimpleGraph.IsTree.isAncestor_root_iff]
        refine ⟨fun h ↦ by rw [(ultraEquiv D).injective h], fun hsub ↦ ?_⟩
        have heq : x = ultraRoot hp D := by
          apply cladeMap_injective
          exact Finset.Subset.antisymm (Finset.subset_univ _)
            (by simpa [cladeMap, ultraRoot] using hsub)
        rw [heq]
      · have hneF : ultraEquiv D y ≠ ultraEquiv D (ultraRoot hp D) :=
          fun h ↦ hy ((ultraEquiv D).injective h)
        have hpar_ne : ultraEquiv D (ultraPar hp D y) ≠ ultraEquiv D (ultraRoot hp D) →
            True := fun _ ↦ trivial
        have hpar_eq : ultraParFin hp D (ultraEquiv D y) = ultraEquiv D (ultraPar hp D y) := by
          dsimp [ultraParFin]; rw [(ultraEquiv D).symm_apply_apply]
        have hparF_eq :
            (bunemanTree hp hU).isTree.treeParent (bunemanTree hp hU).root (ultraEquiv D y) =
              ultraEquiv D (ultraPar hp D y) := by
          change (isTree_parentGraph (ultraEquiv D (ultraRoot hp D)) (ultraParFin hp D)
            (ultraRkFin D) (ultra_hrkFin hp D hU)).treeParent
            (ultraEquiv D (ultraRoot hp D)) (ultraEquiv D y) = _
          rw [SimpleGraph.IsTree.treeParent_eq_iff _ hneF, SimpleGraph.IsTree.isChild_def]
          have hadj : (parentGraph (ultraEquiv D (ultraRoot hp D)) (ultraParFin hp D)).Adj
              (ultraEquiv D (ultraPar hp D y)) (ultraEquiv D y) :=
            (parentGraph_adj_iff (ultra_hrkFin hp D hU)).mpr (Or.inr ⟨hneF, hpar_eq⟩)
          refine ⟨hadj, ?_⟩
          rw [parentGraph_isAncestor_iff (ultra_hrkFin hp D hU),
            parentCanonWalk_eq_concat _ _ _ (ultra_hrkFin hp D hU) hneF,
            SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton, hpar_eq]
          left
          exact (parentCanonWalk (ultraEquiv D (ultraRoot hp D)) (ultraParFin hp D)
            (ultraRkFin D) (ultra_hrkFin hp D hU)
            (ultraEquiv D (ultraPar hp D y))).1.end_mem_support
        have hanc := (bunemanTree hp hU).isTree.isAncestor_iff_eq_or_isAncestor_treeParent
          (o := (bunemanTree hp hU).root) (u := ultraEquiv D x) hneF
        rw [hanc, hparF_eq]
        have ih' := ih (ultraRk (ultraPar hp D y)) (hyn ▸ ultra_hrk hp D hU y hy)
          (ultraPar hp D y) rfl
        rw [ih']
        obtain ⟨P, hP, hsubP, hminP⟩ := ultraPar_spec hp hU hy
        rw [hP]
        constructor
        · rintro (heq | hsub_xy)
          · rw [(ultraEquiv D).injective heq]
          · have hsub_yx' : cladeMap y ⊆ P.1 := hsubP.subset
            have hsub_P' : (P.1 : Finset (Fin p)) ⊆ cladeMap x := hsub_xy
            exact hsub_yx'.trans hsub_P'
        · intro hsub_yx
          by_cases hxy : x = y
          · exact Or.inl (by rw [hxy])
          · right
            rcases x with ⟨Cx, hCx⟩ | ix
            · have hss : cladeMap y ⊂ Cx := Finset.ssubset_iff_subset_ne.mpr
                ⟨hsub_yx, fun h ↦ hxy (by apply cladeMap_injective; exact h.symm)⟩
              exact hminP Cx hCx hss
            · exfalso
              have hcard := Finset.card_le_card hsub_yx
              rcases y with ⟨Cy, hCy⟩ | iy
              · have hc := (mem_ultraClades.mp hCy).1
                change Cy.card ≤ ({ix} : Finset (Fin p)).card at hcard
                rw [Finset.card_singleton] at hcard; omega
              · apply hxy; congr 1
                have heq : ({iy} : Finset (Fin p)) = {ix} :=
                  Finset.eq_of_subset_of_card_le hsub_yx (by simp)
                exact (Finset.singleton_injective heq).symm
  exact hmain (ultraRk y) y rfl

private lemma bunemanTree_descendantLeaves_inl (hp : 2 ≤ p) {D : DissimilarityMatrix p}
    (hU : IsUltrametricMatrix D) (C : {C : Finset (Fin p) // C ∈ ultraClades D}) :
    (bunemanTree hp hU).descendantLeaves (ultraEquiv D (Sum.inl C)) = C.1 := by
  ext i
  have hmem := RootedPhyloTree.mem_descendantLeaves_iff (bunemanTree hp hU)
    (ultraEquiv D (Sum.inl C)) i
  change i ∈ (bunemanTree hp hU).descendantLeaves (ultraEquiv D (Sum.inl C)) ↔ i ∈ C.1
  rw [hmem]
  change (bunemanTree hp hU).isTree.IsAncestor (bunemanTree hp hU).root
    (ultraEquiv D (Sum.inl C)) (ultraEquiv D (Sum.inr i)) ↔ _
  rw [bunemanTree_isAncestor_iff hp hU (Sum.inl C) (Sum.inr i)]
  simp [cladeMap]

private lemma bunemanTree_pathDist_eq (hp : 2 ≤ p) {D : DissimilarityMatrix p}
    (hU : IsUltrametricMatrix D) (x : UltraVert D) :
    (bunemanTree hp hU).pathDist (bunemanTree hp hU).root (ultraEquiv D x) = bunemanDepth x := by
  have hdr : bunemanDepth ((ultraEquiv D).symm (ultraEquiv D (ultraRoot hp D))) = 0 := by
    rw [(ultraEquiv D).symm_apply_apply]; simp [bunemanDepth, cladeMap, ultraRoot]
  have hd : ∀ v : Fin (Fintype.card (UltraVert D)), v ≠ ultraEquiv D (ultraRoot hp D) →
      bunemanDepth ((ultraEquiv D).symm (ultraParFin hp D v)) ≤
        bunemanDepth ((ultraEquiv D).symm v) := fun v hv ↦ by
    dsimp [ultraParFin]; rw [(ultraEquiv D).symm_apply_apply]
    exact bunemanDepth_mono hp hU ((ultraEquiv D).symm v) fun h ↦
      hv ((ultraEquiv D).symm.injective (by simpa [ultraRoot] using h))
  change treePathDist (isTree_parentGraph (ultraEquiv D (ultraRoot hp D)) (ultraParFin hp D)
    (ultraRkFin D) (ultra_hrkFin hp D hU))
    (potWeight (fun u ↦ bunemanDepth ((ultraEquiv D).symm u)))
    (ultraEquiv D (ultraRoot hp D)) (ultraEquiv D x) = _
  rw [parentGraph_pathDist_root (ultra_hrkFin hp D hU) hdr hd,
    (ultraEquiv D).symm_apply_apply]

private lemma bunemanTree_isEquidistant (hp : 2 ≤ p) {D : DissimilarityMatrix p}
    (hU : IsUltrametricMatrix D) : (bunemanTree hp hU).IsEquidistant := by
  refine ⟨cladeDiam D Finset.univ / 2, fun i ↦ ?_⟩
  change (bunemanTree hp hU).pathDist (bunemanTree hp hU).root (ultraEquiv D (Sum.inr i)) = _
  rw [bunemanTree_pathDist_eq hp hU]
  have hdiam_s : cladeDiam D ({i} : Finset (Fin p)) = 0 :=
    le_antisymm (cladeDiam_le le_rfl fun a ha b hb ↦ by
      simp only [Finset.mem_singleton] at ha hb; subst ha hb; simp) (cladeDiam_nonneg D _)
  simp [bunemanDepth, cladeMap, hdiam_s]

private lemma bunemanTree_internalEdges_pos (hp : 2 ≤ p) {D : DissimilarityMatrix p}
    (hU : IsUltrametricMatrix D) {e : Sym2 (Fin (bunemanTree hp hU).numVertices)}
    (he : e ∈ (bunemanTree hp hU).internalEdges) :
    0 < (bunemanTree hp hU).edgeWeight e := by
  have hedg : e ∈ (bunemanTree hp hU).graph.edgeSet := he.1
  have hnoleaf : ∀ i : Fin p, (bunemanTree hp hU).leaf i ∉ e := he.2
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at hedg
    let u' : Fin (Fintype.card (UltraVert D)) := u
    let v' : Fin (Fintype.card (UltraVert D)) := v
    have hu_noleaf : u ∉ Set.range (bunemanTree hp hU).leaf := fun ⟨i, hi⟩ ↦
      hnoleaf i (by simp [hi])
    have hv_noleaf : v ∉ Set.range (bunemanTree hp hU).leaf := fun ⟨i, hi⟩ ↦
      hnoleaf i (by simp [hi])
    change (parentGraph (ultraEquiv D (ultraRoot hp D)) (ultraParFin hp D)).Adj u' v' at hedg
    have hpot : (bunemanTree hp hU).edgeWeight s(u, v) =
        potWeight (fun x ↦ bunemanDepth ((ultraEquiv D).symm x)) s(u', v') := rfl
    rw [hpot, potWeight_mk, abs_pos, sub_ne_zero]
    rcases hx : (ultraEquiv D).symm u' with Cu | iu
    · rcases hy : (ultraEquiv D).symm v' with Cv | iv
      · rcases (parentGraph_adj_iff (ultra_hrkFin hp D hU)).mp hedg with ⟨hu0, hpu⟩ | ⟨hv0, hpv⟩
        · have hu' : (Sum.inl Cu : UltraVert D) ≠ ultraRoot hp D :=
            fun h ↦ hu0 (by
              apply (ultraEquiv D).symm.injective
              rw [(ultraEquiv D).symm_apply_apply, hx, h])
          obtain ⟨P, hP, hsub, -⟩ := ultraPar_spec hp hU hu'
          have hvP : v' = ultraEquiv D (Sum.inl P) := by
            rw [← hpu]; dsimp [ultraParFin]; rw [hx, hP]
          have hCvP : Cv = P := Sum.inl.inj (by rw [← hy, hvP, (ultraEquiv D).symm_apply_apply])
          have hlt := cladeDiam_lt_of_ssubset hU (hCvP ▸ hsub) (mem_ultraClades.mp Cu.2).2
          dsimp [bunemanDepth, cladeMap]; linarith
        · have hv' : (Sum.inl Cv : UltraVert D) ≠ ultraRoot hp D :=
            fun h ↦ hv0 (by
              apply (ultraEquiv D).symm.injective
              rw [(ultraEquiv D).symm_apply_apply, hy, h])
          obtain ⟨P, hP, hsub, -⟩ := ultraPar_spec hp hU hv'
          have huP : u' = ultraEquiv D (Sum.inl P) := by
            rw [← hpv]; dsimp [ultraParFin]; rw [hy, hP]
          have hCuP : Cu = P := Sum.inl.inj (by rw [← hx, huP, (ultraEquiv D).symm_apply_apply])
          have hlt := cladeDiam_lt_of_ssubset hU (hCuP ▸ hsub) (mem_ultraClades.mp Cv.2).2
          dsimp [bunemanDepth, cladeMap]; linarith
      · exfalso; exact hv_noleaf ⟨iv, by
          change ultraEquiv D (Sum.inr iv) = v'
          rw [← hy, (ultraEquiv D).apply_symm_apply]⟩
    · exfalso; exact hu_noleaf ⟨iu, by
        change ultraEquiv D (Sum.inr iu) = u'
        rw [← hx, (ultraEquiv D).apply_symm_apply]⟩

private lemma bunemanTree_treeMetric_eq (hp : 2 ≤ p) {D : DissimilarityMatrix p}
    (hU : IsUltrametricMatrix D) : (bunemanTree hp hU).treeMetric = D := by
  have h₀_eq : ∀ i : Fin p,
      (bunemanTree hp hU).pathDist (bunemanTree hp hU).root ((bunemanTree hp hU).leaf i) =
        cladeDiam D Finset.univ / 2 := fun i ↦ by
    change (bunemanTree hp hU).pathDist (bunemanTree hp hU).root (ultraEquiv D (Sum.inr i)) = _
    rw [bunemanTree_pathDist_eq hp hU]
    have hdiam_s : cladeDiam D ({i} : Finset (Fin p)) = 0 :=
      le_antisymm (cladeDiam_le le_rfl fun a ha b hb ↦ by
        simp only [Finset.mem_singleton] at ha hb; subst ha hb; simp) (cladeDiam_nonneg D _)
    simp [bunemanDepth, cladeMap, hdiam_s]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · let B : Finset (Fin p) := closedBall D i (D i j)
    have hiB : i ∈ B := self_mem_closedBall (D.apply_nonneg i j)
    have hjB : j ∈ B := mem_closedBall.mpr le_rfl
    have hB_card : 2 ≤ B.card :=
      (Finset.card_pair hij) ▸ Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨hiB, Finset.singleton_subset_iff.mpr hjB⟩)
    have hB_mem : B ∈ ultraClades D := mem_ultraClades.mpr
      ⟨hB_card, i, hiB, D i j, D.apply_nonneg i j, rfl⟩
    let bNode : {C : Finset (Fin p) // C ∈ ultraClades D} := ⟨B, hB_mem⟩
    have hlca : (bunemanTree hp hU).lca ((bunemanTree hp hU).leaf i) ((bunemanTree hp hU).leaf j) =
        ultraEquiv D (Sum.inl bNode) := by
      apply (bunemanTree hp hU).isTree.isAncestor_antisymm
      · let l' : Fin (Fintype.card (UltraVert D)) :=
          (bunemanTree hp hU).lca ((bunemanTree hp hU).leaf i) ((bunemanTree hp hU).leaf j)
        have hl_anc_i := (bunemanTree hp hU).lca_isAncestor_left
          ((bunemanTree hp hU).leaf i) ((bunemanTree hp hU).leaf j)
        have hl_anc_j := (bunemanTree hp hU).lca_isAncestor_right
          ((bunemanTree hp hU).leaf i) ((bunemanTree hp hU).leaf j)
        change (bunemanTree hp hU).isTree.IsAncestor (bunemanTree hp hU).root l'
          ((bunemanTree hp hU).leaf i) at hl_anc_i
        change (bunemanTree hp hU).isTree.IsAncestor (bunemanTree hp hU).root l'
          ((bunemanTree hp hU).leaf j) at hl_anc_j
        have hl_eq : l' = ultraEquiv D ((ultraEquiv D).symm l') :=
          ((ultraEquiv D).apply_symm_apply l').symm
        change (bunemanTree hp hU).isTree.IsAncestor (bunemanTree hp hU).root l'
          (ultraEquiv D (Sum.inl bNode))
        rw [hl_eq] at hl_anc_i hl_anc_j ⊢
        rw [bunemanTree_isAncestor_iff hp hU]
        have hi_sub : cladeMap (Sum.inr i) ⊆ cladeMap ((ultraEquiv D).symm l') :=
          (bunemanTree_isAncestor_iff hp hU _ _).mp hl_anc_i
        have hj_sub : cladeMap (Sum.inr j) ⊆ cladeMap ((ultraEquiv D).symm l') :=
          (bunemanTree_isAncestor_iff hp hU _ _).mp hl_anc_j
        have hi_cl : i ∈ cladeMap ((ultraEquiv D).symm l') := hi_sub (by simp [cladeMap])
        have hj_cl : j ∈ cladeMap ((ultraEquiv D).symm l') := hj_sub (by simp [cladeMap])
        rcases hz : (ultraEquiv D).symm l' with Cl | kl
        · obtain ⟨-, x, -, r, -, hCr⟩ := mem_ultraClades.mp Cl.2
          have hiC : i ∈ Cl.1 := by simpa [hz, cladeMap] using hi_cl
          have hjC : j ∈ Cl.1 := by simpa [hz, cladeMap] using hj_cl
          rw [hCr] at hiC hjC
          intro z hzB
          have hiz : D i z ≤ D i j := mem_closedBall.mp hzB
          have hxi : D x i ≤ r := mem_closedBall.mp hiC
          have hxj : D x j ≤ r := mem_closedBall.mp hjC
          have hij_r : D i j ≤ r :=
            ((isUltrametricMatrix_iff_le_max D).mp hU i x j).trans
              (max_le (by rwa [D.apply_symm i x]) hxj)
          have hxz : D x z ≤ r := ((isUltrametricMatrix_iff_le_max D).mp hU x i z).trans
            (max_le hxi (hiz.trans hij_r))
          simpa [hz, cladeMap, hCr, mem_closedBall] using hxz
        · exfalso
          simp only [hz, cladeMap, Finset.mem_singleton] at hi_cl hj_cl
          exact hij (hi_cl.trans hj_cl.symm)
      · refine ((bunemanTree hp hU).isAncestor_lca_iff _ _ _).mpr ⟨?_, ?_⟩
        · change (bunemanTree hp hU).isTree.IsAncestor (bunemanTree hp hU).root
            (ultraEquiv D (Sum.inl bNode)) (ultraEquiv D (Sum.inr i))
          rw [bunemanTree_isAncestor_iff hp hU]; simp [cladeMap, bNode, hiB]
        · change (bunemanTree hp hU).isTree.IsAncestor (bunemanTree hp hU).root
            (ultraEquiv D (Sum.inl bNode)) (ultraEquiv D (Sum.inr j))
          rw [bunemanTree_isAncestor_iff hp hU]; simp [cladeMap, bNode, hjB]
    have hlca_dist : (bunemanTree hp hU).pathDist (bunemanTree hp hU).root
        ((bunemanTree hp hU).lca ((bunemanTree hp hU).leaf i) ((bunemanTree hp hU).leaf j)) =
        (cladeDiam D Finset.univ - D i j) / 2 := by
      rw [hlca, bunemanTree_pathDist_eq hp hU]
      simp [bunemanDepth, cladeMap, bNode, B, cladeDiam_closedBall_eq hU]
    rw [RootedPhyloTree.treeMetric_apply,
      (bunemanTree hp hU).pathDist_eq_add_sub_two_mul_lca, h₀_eq i, h₀_eq j, hlca_dist]
    linarith

/-- Buneman equidistant tree realization of a dissimilarity matrix $D$: for $p \ge 2$ and
ultrametric $D$, returns the canonical equidistant tree on non-singleton ultrametric balls whose
tree metric is $D$; otherwise returns the equidistant star tree on `Fin p`. -/
noncomputable def ultrametricToTree (D : DissimilarityMatrix p) : RootedPhyloTree p :=
  @dite (RootedPhyloTree p) (2 ≤ p ∧ IsUltrametricMatrix D) (Classical.propDecidable _)
    (fun h ↦ bunemanTree h.1 h.2) (fun _ ↦ starPhyloTree p)

/-- `ultrametricToTree D` is always equidistant. -/
theorem isEquidistant_ultrametricToTree (D : DissimilarityMatrix p) :
    (ultrametricToTree D).IsEquidistant := by
  rw [ultrametricToTree]; split_ifs with h
  · exact bunemanTree_isEquidistant h.1 h.2
  · exact starPhyloTree_isEquidistant

/-- When $p \ge 2$ and $D$ is ultrametric, `ultrametricToTree D` realizes $D$ exactly as its tree
metric and has strictly positive weights on all internal edges. -/
theorem treeMetric_ultrametricToTree (hp : 2 ≤ p) {D : DissimilarityMatrix p}
    (hU : IsUltrametricMatrix D) :
    (ultrametricToTree D).treeMetric = D ∧
      ∀ e ∈ (ultrametricToTree D).internalEdges, 0 < (ultrametricToTree D).edgeWeight e := by
  have hcond : 2 ≤ p ∧ IsUltrametricMatrix D := ⟨hp, hU⟩
  have heq : ultrametricToTree D = bunemanTree hp hU := by
    rw [ultrametricToTree]; split_ifs; rfl
  rw [heq]
  exact ⟨bunemanTree_treeMetric_eq hp hU, fun e he ↦ bunemanTree_internalEdges_pos hp hU he⟩

/-- Single-linkage phylogenetic tree reconstruction method $\phi_{\mathrm{SL}}(D)$: applies the
subdominant ultrametric `singleLinkageMatrix` and realizes it via `ultrametricToTree`. -/
noncomputable def singleLinkageReconstruction (D : DissimilarityMatrix p) : RootedPhyloTree p :=
  ultrametricToTree (singleLinkageMatrix D)

theorem singleLinkageReconstruction_def (D : DissimilarityMatrix p) :
    singleLinkageReconstruction D = ultrametricToTree (singleLinkageMatrix D) := by rfl

/-- When $p \ge 2$, the tree metric of `singleLinkageReconstruction D` equals
`singleLinkageMatrix D`. -/
theorem treeMetric_singleLinkageReconstruction (hp : 2 ≤ p) (D : DissimilarityMatrix p) :
    (singleLinkageReconstruction D).treeMetric = singleLinkageMatrix D :=
  (treeMetric_ultrametricToTree hp (isUltrametricMatrix_singleLinkageMatrix D)).1

/-- On unrestricted binary rooted phylogenetic trees ($p \ge 3$), single-linkage does NOT have
safety radius $1/2$ (and in fact any method has safety radius $\le 0$). -/
theorem not_hasTreeSafetyRadius_singleLinkage_half {p : ℕ} (hp : 3 ≤ p) :
    ¬ HasTreeSafetyRadius (singleLinkageReconstruction (p := p)) (1 / 2) := fun h ↦ by
  have := tree_safety_radius_le_zero hp h; norm_num at this

private lemma pathDist_sub_pathDist_ge_of_strict_ancestor_binary {T : RootedPhyloTree p}
    (u v : Fin T.numVertices) (huv : T.isTree.IsAncestor T.root u v)
    (hne : u ≠ v) (hv : v ∉ Set.range T.leaf) :
    T.minInternalEdgeWeight ≤ T.pathDist T.root v - T.pathDist T.root u := by
  obtain ⟨c, ⟨huc, hcv⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child
    (o := T.root) (u := u) (v := v)).mp ⟨huv, hne.symm⟩
  have hu_noleaf : u ∉ Set.range T.leaf := fun ⟨k, hk⟩ ↦ T.not_isChild_leaf k c (hk ▸ huc)
  have hc_dist : T.pathDist T.root c = T.pathDist T.root u + T.edgeWeight s(u, c) :=
    T.pathDist_child huc
  have hcv_dist : T.pathDist T.root c ≤ T.pathDist T.root v := T.pathDist_le_of_isAncestor hcv
  by_cases hc_leaf : c ∈ Set.range T.leaf
  · obtain ⟨k, rfl⟩ := hc_leaf
    have hkv : T.leaf k = v := by
      by_contra hne'
      obtain ⟨c', ⟨hc', -⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child
        (o := T.root) (u := T.leaf k) (v := v)).mp ⟨hcv, fun h ↦ hne' h.symm⟩
      exact T.not_isChild_leaf k c' hc'
    exact absurd ⟨k, hkv⟩ hv
  · have hedg : s(u, c) ∈ T.internalEdges := by
      rw [RootedPhyloTree.mem_internalEdges_iff]
      refine ⟨?_, fun k hmem ↦ ?_⟩
      · rw [SimpleGraph.mem_edgeSet]; exact huc.adj
      · rw [Sym2.mem_iff] at hmem; rcases hmem with rfl | rfl
        · exact hu_noleaf ⟨k, rfl⟩
        · exact hc_leaf ⟨k, rfl⟩
    have hmin := T.minInternalEdgeWeight_le hedg
    linarith

private lemma equidistant_heightGap_clades_eq {p : ℕ} (hp : 3 ≤ p)
    {T : RootedPhyloTree p} (hbin : T.IsBinary) (heq : T.IsEquidistant)
    {D : DissimilarityMatrix p} (hdist : linfDist T.treeMetric D < T.minInternalEdgeWeight) :
    {C | C ∈ ultraClades (singleLinkageMatrix D)} =
      {C | ∃ u ∉ Set.range T.leaf, T.descendantLeaves u = C} := by
  classical
  let Dsl := singleLinkageMatrix D
  let m := T.minInternalEdgeWeight
  obtain ⟨hT, hhT⟩ := heq
  let δ := linfDist T.treeMetric Dsl
  have hδ : δ < m :=
    (linfDist_singleLinkageMatrix_le
      (RootedPhyloTree.IsEquidistant.isUltrametricMatrix_treeMetric ⟨hT, hhT⟩)).trans_lt hdist
  have hδ_nonneg : 0 ≤ δ := linfDist_nonneg T.treeMetric Dsl
  have hp2 : 2 ≤ p := by omega
  have hform : ∀ a b : Fin p,
      T.treeMetric a b = 2 * hT - 2 * T.pathDist T.root (T.lca (T.leaf a) (T.leaf b)) :=
    fun a b ↦ by
      rw [RootedPhyloTree.treeMetric_apply, T.pathDist_eq_add_sub_two_mul_lca, hhT a, hhT b]; ring
  have hdiff_bound : ∀ a b : Fin p, |T.treeMetric a b - Dsl a b| ≤ δ :=
    fun a b ↦ abs_sub_le_linfDist T.treeMetric Dsl a b
  have hexists_pair : ∀ u ∉ Set.range T.leaf,
      ∃ a b : Fin p, a ∈ T.descendantLeaves u ∧ b ∈ T.descendantLeaves u ∧
        T.lca (T.leaf a) (T.leaf b) = u := fun u hu ↦ by
    have hlt : 1 < (T.isTree.children T.root u).ncard := by
      have := T.two_le_ncard_children_of_not_leaf hp2 hu; omega
    obtain ⟨c₁, hc₁⟩ := Set.nonempty_of_ncard_ne_zero (s := T.isTree.children T.root u) (by omega)
    obtain ⟨c₂, hc₂, hne⟩ := Set.exists_ne_of_one_lt_ncard hlt c₁
    obtain ⟨a, ha⟩ := T.descendantLeaves_nonempty hp2 c₁
    obtain ⟨b, hb⟩ := T.descendantLeaves_nonempty hp2 c₂
    rw [T.mem_descendantLeaves_iff] at ha hb
    refine ⟨a, b,
      (T.mem_descendantLeaves_iff u a).mpr (T.isTree.isAncestor_trans hc₁.isAncestor ha),
      (T.mem_descendantLeaves_iff u b).mpr (T.isTree.isAncestor_trans hc₂.isAncestor hb), ?_⟩
    apply T.isTree.isAncestor_antisymm (o := T.root)
    · set l := T.lca (T.leaf a) (T.leaf b)
      have hla := T.lca_isAncestor_left (T.leaf a) (T.leaf b)
      have hlb := T.lca_isAncestor_right (T.leaf a) (T.leaf b)
      have hua : T.isTree.IsAncestor T.root u (T.leaf a) :=
        T.isTree.isAncestor_trans hc₁.isAncestor ha
      have hub : T.isTree.IsAncestor T.root u (T.leaf b) :=
        T.isTree.isAncestor_trans hc₂.isAncestor hb
      have hlu : T.isTree.IsAncestor T.root u l :=
        (T.isAncestor_lca_iff (T.leaf a) (T.leaf b) u).mpr ⟨hua, hub⟩
      by_contra hne_lu
      have hne' : l ≠ u := fun h ↦ hne_lu (by rw [h]; exact T.isTree.isAncestor_refl T.root u)
      obtain ⟨c', ⟨huc', hlc'⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child
        (o := T.root) (u := u) (v := l)).mp ⟨hlu, hne'⟩
      have ha_c' : T.leaf a ∈ T.isTree.sector T.root c' :=
        T.isTree.isAncestor_trans hlc' hla
      have hb_c' : T.leaf b ∈ T.isTree.sector T.root c' :=
        T.isTree.isAncestor_trans hlc' hlb
      by_cases hc'1 : c' = c₁
      · subst hc'1; exact Set.disjoint_left.mp
          (T.isTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hne.symm) hb_c' hb
      · exact Set.disjoint_left.mp
          (T.isTree.disjoint_sector_of_isChild_ne huc' hc₁ hc'1) ha_c' ha
    · exact (T.isAncestor_lca_iff (T.leaf a) (T.leaf b) u).mpr
        ⟨T.isTree.isAncestor_trans hc₁.isAncestor ha,
         T.isTree.isAncestor_trans hc₂.isAncestor hb⟩
  have hclade_of_nonleaf : ∀ u ∉ Set.range T.leaf,
      T.descendantLeaves u ∈ ultraClades (singleLinkageMatrix D) := fun u hu ↦ by
    obtain ⟨a, -, ha_u, -, -⟩ := hexists_pair u hu
    rw [mem_ultraClades]
    refine ⟨(T.two_le_card_descendantLeaves_iff hp2 u).mpr hu, a, ha_u,
      2 * hT - 2 * T.pathDist T.root u + δ, by
        have hle := T.pathDist_le_of_isAncestor ((T.mem_descendantLeaves_iff u a).mp ha_u)
        rw [hhT a] at hle; linarith, ?_⟩
    ext b; rw [mem_closedBall]; constructor
    · intro hb_u
      have hlca_anc : T.isTree.IsAncestor T.root u (T.lca (T.leaf a) (T.leaf b)) :=
        (T.isAncestor_lca_iff (T.leaf a) (T.leaf b) u).mpr
          ⟨(T.mem_descendantLeaves_iff u a).mp ha_u,
           (T.mem_descendantLeaves_iff u b).mp hb_u⟩
      have hdist_le := T.pathDist_le_of_isAncestor hlca_anc
      have htm : T.treeMetric a b ≤ 2 * hT - 2 * T.pathDist T.root u := by
        rw [hform a b]; linarith
      have hdab := (abs_le.mp (hdiff_bound a b)).1
      change Dsl a b ≤ _; linarith
    · intro hb_ball
      by_contra hb_not
      let w := T.lca (T.leaf a) (T.leaf b)
      have hw_u : T.isTree.IsAncestor T.root w u := by
        have hwa : T.isTree.IsAncestor T.root w (T.leaf a) :=
          T.lca_isAncestor_left (T.leaf a) (T.leaf b)
        have hua : T.isTree.IsAncestor T.root u (T.leaf a) :=
          (T.mem_descendantLeaves_iff u a).mp ha_u
        rcases isAncestor_total_of_isAncestor T.isTree hwa hua with hwu | huw
        · exact hwu
        · exfalso; exact hb_not ((T.mem_descendantLeaves_iff u b).mpr
            (T.isTree.isAncestor_trans huw (T.lca_isAncestor_right (T.leaf a) (T.leaf b))))
      have hw_ne_u : w ≠ u := by
        intro hweq; apply hb_not
        exact (T.mem_descendantLeaves_iff u b).mpr
          (hweq ▸ T.lca_isAncestor_right (T.leaf a) (T.leaf b))
      have hgap := pathDist_sub_pathDist_ge_of_strict_ancestor_binary w u hw_u hw_ne_u hu
      have htm : 2 * hT - 2 * T.pathDist T.root u + 2 * m ≤ T.treeMetric a b := by
        rw [hform a b]; linarith
      have hdab := (abs_le.mp (hdiff_bound a b)).2
      change Dsl a b ≤ 2 * hT - 2 * T.pathDist T.root u + δ at hb_ball
      linarith
  ext C; simp only [Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨u, hu, hC⟩ ↦ hC ▸ hclade_of_nonleaf u hu⟩
  intro hC
  obtain ⟨hC_card, x, _, r, hr, rfl⟩ := mem_ultraClades.mp hC
  let u := Finset.univ.filter
    (fun v : Fin T.numVertices ↦ closedBall Dsl x r ⊆ T.descendantLeaves v)
  have hroot_mem : T.root ∈ u := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun z _ ↦ by simp⟩
  obtain ⟨w, hw_mem, hw_max⟩ :=
    Finset.exists_max_image u (T.graph.dist T.root) ⟨T.root, hroot_mem⟩
  have hsub_w : closedBall Dsl x r ⊆ T.descendantLeaves w := (Finset.mem_filter.mp hw_mem).2
  have hsub_w' : closedBall (singleLinkageMatrix D) x r ⊆ T.descendantLeaves w := hsub_w
  have hw_noleaf : w ∉ Set.range T.leaf := by
    rintro ⟨k, rfl⟩
    have hcard := Finset.card_le_card hsub_w'
    rw [RootedPhyloTree.descendantLeaves_leaf, Finset.card_singleton] at hcard; omega
  obtain ⟨c₁, c₂, hc₁₂, hc_set⟩ :=
    Set.ncard_eq_two.mp (T.ncard_children_eq_two_of_isBinary hbin hw_noleaf)
  have hc₁ : T.isTree.IsChild T.root w c₁ := by
    change c₁ ∈ T.isTree.children T.root w; rw [hc_set]; simp
  have hc₂ : T.isTree.IsChild T.root w c₂ := by
    change c₂ ∈ T.isTree.children T.root w; rw [hc_set]; simp
  have hnot_c₁ : ¬ closedBall Dsl x r ⊆ T.descendantLeaves c₁ := fun hsub₁ ↦ by
    have hle := hw_max c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub₁⟩)
    have hlen := hc₁.vertexLength_eq
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlen; omega
  have hnot_c₂ : ¬ closedBall Dsl x r ⊆ T.descendantLeaves c₂ := fun hsub₂ ↦ by
    have hle := hw_max c₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub₂⟩)
    have hlen := hc₂.vertexLength_eq
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlen; omega
  have h_split :
      ∀ z ∈ closedBall Dsl x r, z ∈ T.descendantLeaves c₁ ∨ z ∈ T.descendantLeaves c₂ := by
    intro z hz
    have hz_w := (T.mem_descendantLeaves_iff w z).mp (hsub_w hz)
    have hz_ne_w : T.leaf z ≠ w := fun h ↦ hw_noleaf ⟨z, h⟩
    obtain ⟨c, ⟨hwc, hzc⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child
      (o := T.root) (u := w) (v := T.leaf z)).mp ⟨hz_w, hz_ne_w⟩
    have hc_mem : c ∈ ({c₁, c₂} : Set (Fin T.numVertices)) := hc_set ▸ hwc
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hc_mem
    rcases hc_mem with h | h
    · rw [h] at hzc; exact Or.inl ((T.mem_descendantLeaves_iff c₁ z).mpr hzc)
    · rw [h] at hzc; exact Or.inr ((T.mem_descendantLeaves_iff c₂ z).mpr hzc)
  obtain ⟨a, ha_ball, ha_c₁⟩ : ∃ a ∈ closedBall Dsl x r, a ∈ T.descendantLeaves c₁ := by
    by_contra hnone; push Not at hnone
    apply hnot_c₂; intro z hz
    rcases h_split z hz with hz₁ | hz₂
    · exact absurd hz₁ (hnone z hz)
    · exact hz₂
  obtain ⟨b, hb_ball, hb_c₂⟩ : ∃ b ∈ closedBall Dsl x r, b ∈ T.descendantLeaves c₂ := by
    by_contra hnone; push Not at hnone
    apply hnot_c₁; intro z hz
    rcases h_split z hz with hz₁ | hz₂
    · exact hz₁
    · exact absurd hz₂ (hnone z hz)
  have hlca_ab : T.lca (T.leaf a) (T.leaf b) = w := by
    apply T.isTree.isAncestor_antisymm (o := T.root)
    · set l := T.lca (T.leaf a) (T.leaf b)
      have hla := T.lca_isAncestor_left (T.leaf a) (T.leaf b)
      have hlb := T.lca_isAncestor_right (T.leaf a) (T.leaf b)
      have hwa := T.isTree.isAncestor_trans hc₁.isAncestor
        ((T.mem_descendantLeaves_iff c₁ a).mp ha_c₁)
      have hwb := T.isTree.isAncestor_trans hc₂.isAncestor
        ((T.mem_descendantLeaves_iff c₂ b).mp hb_c₂)
      have hwl := (T.isAncestor_lca_iff (T.leaf a) (T.leaf b) w).mpr ⟨hwa, hwb⟩
      by_contra hne_lw
      have hne' : l ≠ w := fun h ↦ hne_lw (by rw [h]; exact T.isTree.isAncestor_refl T.root w)
      obtain ⟨c', ⟨hwc', hlc'⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child
        (o := T.root) (u := w) (v := l)).mp ⟨hwl, hne'⟩
      have ha_c' : T.leaf a ∈ T.isTree.sector T.root c' := T.isTree.isAncestor_trans hlc' hla
      have hb_c' : T.leaf b ∈ T.isTree.sector T.root c' := T.isTree.isAncestor_trans hlc' hlb
      by_cases hc'1 : c' = c₁
      · subst hc'1; exact Set.disjoint_left.mp
          (T.isTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hc₁₂) hb_c'
          ((T.mem_descendantLeaves_iff c₂ b).mp hb_c₂)
      · exact Set.disjoint_left.mp
          (T.isTree.disjoint_sector_of_isChild_ne hwc' hc₁ hc'1) ha_c'
          ((T.mem_descendantLeaves_iff c₁ a).mp ha_c₁)
    · exact (T.isAncestor_lca_iff (T.leaf a) (T.leaf b) w).mpr
        ⟨T.isTree.isAncestor_trans hc₁.isAncestor ((T.mem_descendantLeaves_iff c₁ a).mp ha_c₁),
         T.isTree.isAncestor_trans hc₂.isAncestor ((T.mem_descendantLeaves_iff c₂ b).mp hb_c₂)⟩
  have hDab_le : Dsl a b ≤ r := by
    have hxa : Dsl x a ≤ r := mem_closedBall.mp ha_ball
    have hxb : Dsl x b ≤ r := mem_closedBall.mp hb_ball
    exact ((isUltrametricMatrix_iff_le_max Dsl).mp
      (isUltrametricMatrix_singleLinkageMatrix D) a x b).trans
      (max_le (by rwa [Dsl.apply_symm a x]) hxb)
  have hr_ge : 2 * hT - 2 * T.pathDist T.root w - δ ≤ r := by
    have htm : T.treeMetric a b = 2 * hT - 2 * T.pathDist T.root w := by
      rw [hform a b, hlca_ab]
    have hdab' : T.treeMetric a b - Dsl a b ≤ δ := (abs_le.mp (hdiff_bound a b)).2
    have hDab' : Dsl a b ≤ r := hDab_le
    linarith
  have hsub_child : ∀ c : Fin T.numVertices, T.isTree.IsChild T.root w c →
      ∀ z₀ ∈ closedBall Dsl x r, z₀ ∈ T.descendantLeaves c →
        T.descendantLeaves c ⊆ closedBall Dsl x r := fun c hwc z₀ hz₀_ball hz₀_c y hy_c ↦ by
    rw [mem_closedBall]
    have hu_ultra := (isUltrametricMatrix_iff_le_max Dsl).mp
      (isUltrametricMatrix_singleLinkageMatrix D)
    have hxz₀ : Dsl x z₀ ≤ r := mem_closedBall.mp hz₀_ball
    refine (hu_ultra x z₀ y).trans (max_le hxz₀ ?_)
    by_cases hc_leaf : c ∈ Set.range T.leaf
    · obtain ⟨k, rfl⟩ := hc_leaf
      rw [RootedPhyloTree.descendantLeaves_leaf, Finset.mem_singleton] at hz₀_c hy_c
      rw [hz₀_c, hy_c, Dsl.apply_self]; exact hr
    · have hedg : s(w, c) ∈ T.internalEdges := by
        rw [RootedPhyloTree.mem_internalEdges_iff]; refine ⟨?_, fun k hk ↦ ?_⟩
        · rw [SimpleGraph.mem_edgeSet]; exact hwc.adj
        · rw [Sym2.mem_iff] at hk; rcases hk with rfl | rfl
          · exact hw_noleaf ⟨k, rfl⟩
          · exact hc_leaf ⟨k, rfl⟩
      have hm_le : m ≤ T.pathDist T.root c - T.pathDist T.root w := by
        have h1 := T.pathDist_child hwc
        have h2 := T.minInternalEdgeWeight_le hedg
        linarith
      have hlca_anc : T.isTree.IsAncestor T.root c (T.lca (T.leaf z₀) (T.leaf y)) :=
        (T.isAncestor_lca_iff (T.leaf z₀) (T.leaf y) c).mpr
          ⟨(T.mem_descendantLeaves_iff c z₀).mp hz₀_c, (T.mem_descendantLeaves_iff c y).mp hy_c⟩
      have hdist_le := T.pathDist_le_of_isAncestor hlca_anc
      have htm_zy : T.treeMetric z₀ y ≤ 2 * hT - 2 * T.pathDist T.root w - 2 * m := by
        rw [hform z₀ y]; linarith
      have hdzy := (abs_le.mp (hdiff_bound z₀ y)).1
      linarith
  refine ⟨w, hw_noleaf, Finset.Subset.antisymm ?_ hsub_w⟩
  intro y hy_w
  have hy_w' := (T.mem_descendantLeaves_iff w y).mp hy_w
  have hy_ne_w : T.leaf y ≠ w := fun h ↦ hw_noleaf ⟨y, h⟩
  obtain ⟨c, ⟨hwc, hyc⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child
    (o := T.root) (u := w) (v := T.leaf y)).mp ⟨hy_w', hy_ne_w⟩
  have hc_mem : c ∈ ({c₁, c₂} : Set (Fin T.numVertices)) := hc_set ▸ hwc
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hc_mem
  rcases hc_mem with h | h
  · rw [h] at hyc
    exact hsub_child c₁ hc₁ a ha_ball ha_c₁ ((T.mem_descendantLeaves_iff c₁ y).mpr hyc)
  · rw [h] at hyc
    exact hsub_child c₂ hc₂ b hb_ball hb_c₂ ((T.mem_descendantLeaves_iff c₂ y).mpr hyc)

/-- **Single-linkage equidistant safety radius (cluster-gap units)**: for every binary
equidistant tree $T$ and every $D \in \mathcal{D}_p$ with
$\|D_T - D\|_\infty < \frac{1}{2} \cdot (2 \min_{e \in E^\circ(T)} l(e))$,
`singleLinkageReconstruction D` recovers the topology of $T$. -/
theorem hasEquidistantHeightGapSafetyRadius_singleLinkage_half {p : ℕ} :
    HasEquidistantHeightGapSafetyRadius (singleLinkageReconstruction (p := p)) (1 / 2) := by
  intro T hbin heq D hdist
  by_cases hne : T.internalEdges.Nonempty
  · have hp3 : 3 ≤ p := T.three_le_of_isBinary_of_internalEdges_nonempty hbin hne
    have hp2 : 2 ≤ p := by omega
    have hdist' : linfDist T.treeMetric D < T.minInternalEdgeWeight := by linarith
    have hclades := equidistant_heightGap_clades_eq hp3 hbin heq hdist'
    have hrec_clades : {C | ∃ u ∉ Set.range (singleLinkageReconstruction D).leaf,
        (singleLinkageReconstruction D).descendantLeaves u = C} =
        {C | ∃ u ∉ Set.range T.leaf, T.descendantLeaves u = C} := by
      rw [← hclades]
      ext C; simp only [Set.mem_ofPred_eq]
      have hcond : 2 ≤ p ∧ IsUltrametricMatrix (singleLinkageMatrix D) :=
        ⟨hp2, isUltrametricMatrix_singleLinkageMatrix D⟩
      have heq_tree : singleLinkageReconstruction D =
          bunemanTree hp2 (isUltrametricMatrix_singleLinkageMatrix D) := by
        rw [singleLinkageReconstruction_def, ultrametricToTree]; split_ifs; rfl
      rw [heq_tree]
      constructor
      · rintro ⟨u, hu, rfl⟩
        let u' : Fin (Fintype.card (UltraVert (singleLinkageMatrix D))) := u
        rcases hx : (ultraEquiv (singleLinkageMatrix D)).symm u' with C₀ | i
        · have hu_eq : u = ultraEquiv (singleLinkageMatrix D) (Sum.inl C₀) := by
            change u' = _; rw [← hx, (ultraEquiv (singleLinkageMatrix D)).apply_symm_apply]
          rw [hu_eq, bunemanTree_descendantLeaves_inl hp2
            (isUltrametricMatrix_singleLinkageMatrix D) C₀]
          exact C₀.2
        · exfalso; exact hu ⟨i, by
            change ultraEquiv (singleLinkageMatrix D) (Sum.inr i) = u'
            rw [← hx, (ultraEquiv (singleLinkageMatrix D)).apply_symm_apply]⟩
      · intro hC
        refine ⟨ultraEquiv (singleLinkageMatrix D) (Sum.inl ⟨C, hC⟩), ?_, ?_⟩
        · rintro ⟨i, hi⟩; cases (ultraEquiv (singleLinkageMatrix D)).injective hi
        · exact bunemanTree_descendantLeaves_inl hp2
            (isUltrametricMatrix_singleLinkageMatrix D) ⟨C, hC⟩
    exact sameTopology_of_nonleaf_descendantLeaves_eq hp2 hrec_clades
  · exfalso
    have hz : T.minInternalEdgeWeight = 0 := T.minInternalEdgeWeight_eq_zero_of_not_nonempty hne
    rw [hz] at hdist
    linarith [linfDist_nonneg T.treeMetric D]

/-- **Single-linkage equidistant safety radius (branch-length units)**: in internal-edge length
units $\min_{e \in E^\circ(T)} l(e)$, single-linkage has safety radius $1$. -/
theorem hasEquidistantBranchSafetyRadius_singleLinkage_one {p : ℕ} :
    HasEquidistantBranchSafetyRadius (singleLinkageReconstruction (p := p)) 1 :=
  fun T hbin heq D hd ↦
    hasEquidistantHeightGapSafetyRadius_singleLinkage_half T hbin heq D (by linarith)

/-- For every $p \ge 3$, the sharp maximum safety radius of single-linkage on equidistant binary
trees in cluster-gap units $2 \min_{e \in E^\circ(T)} l(e)$ is `1 / 2`. -/
theorem isGreatest_equidistantHeightGapSafetyRadius_singleLinkage {p : ℕ} (hp : 3 ≤ p) :
    IsGreatest
      {s : ℝ | HasEquidistantHeightGapSafetyRadius (singleLinkageReconstruction (p := p)) s}
      (1 / 2) :=
  ⟨hasEquidistantHeightGapSafetyRadius_singleLinkage_half,
   fun _ hs ↦ equidistant_heightGap_safety_radius_le_half hp hs⟩

/-- For every $p \ge 3$, the sharp maximum safety radius of single-linkage on equidistant binary
trees in branch-length units $\min_{e \in E^\circ(T)} l(e)$ is `1` (strictly exceeding `1 / 2`). -/
theorem isGreatest_equidistantBranchSafetyRadius_singleLinkage {p : ℕ} (hp : 3 ≤ p) :
    IsGreatest
      {s : ℝ | HasEquidistantBranchSafetyRadius (singleLinkageReconstruction (p := p)) s} 1 :=
  ⟨hasEquidistantBranchSafetyRadius_singleLinkage_one,
   fun _ hs ↦ equidistant_branch_safety_radius_le_one hp hs⟩

end BunemanRealization

end Papers.arxiv_2505_09584
