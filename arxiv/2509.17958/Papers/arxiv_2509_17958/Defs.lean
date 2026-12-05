module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edyta Bartnicka, "Tops of graphs of projective codes", arXiv:2509.17958 (v1),
https://arxiv.org/abs/2509.17958v1. Original paper copyright (c) 2025 Edyta Bartnicka, licensed
under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.InformationTheory.Coding.ResidualGriesmer
public import PaperLib.LinearAlgebra.Grassmannian.Graph

/-!
# Definitions for Graphs of Projective Codes and Dual Hyperplane Subcodes

This module defines the canonical Grassmannian and coding-theoretic objects studied in Edyta
Bartnicka, *Tops of graphs of projective codes* (`arXiv:2509.17958v1`):

1. Generator-matrix column criteria for full-length (non-degenerate) and projective linear codes
   (`isFullLength_iff_col_ne_zero`, `isProjective_iff_col_ne_zero`,
   `linearIndependent_row_of_isGeneratorMatrix_of_finrank_eq`).
2. The Grassmannian loci `nondegenCodes` and `projCodes` ($\Pi(n, k)_q$), the induced projective
   code graph `projCodeGraph` ($\Pi[n, k]_q$), the restricted stars `projStarSet`
   ($[S\rangle_k^\Pi$), restricted tops `projTopSet` ($\langle U]_k^\Pi$), and non-degenerate tops
   `nondegenTopSet` ($\langle U]_k^c$), together with cliques (`IsProjClique`), maximal cliques
   (`IsMaximalProjClique`), stars (`IsProjStar`), and tops (`IsProjTop`) of $\Pi[n, k]_q$.
3. The dual exclusion sets `nondegenDualSet` ($W$) and `projDualSet` ($Y$) in $F^{k + 1}$ and the
   hyperplane subcodes `codeHyperplane M w` ($C(w) \le U$) associated with a generator matrix $M$ of
   a $(k + 1)$-dimensional code $U \le F^n$.

## Main declarations

* `Papers.arxiv_2509_17958.isFullLength_iff_col_ne_zero`,
  `Papers.arxiv_2509_17958.isProjective_iff_col_ne_zero`,
  `Papers.arxiv_2509_17958.linearIndependent_row_of_isGeneratorMatrix_of_finrank_eq`
* `Papers.arxiv_2509_17958.nondegenCodes`, `Papers.arxiv_2509_17958.projCodes`,
  `Papers.arxiv_2509_17958.projCodeGraph`, `Papers.arxiv_2509_17958.projStarSet`,
  `Papers.arxiv_2509_17958.projTopSet`, `Papers.arxiv_2509_17958.nondegenTopSet`
* `Papers.arxiv_2509_17958.IsProjClique`, `Papers.arxiv_2509_17958.IsMaximalProjClique`,
  `Papers.arxiv_2509_17958.IsProjStar`, `Papers.arxiv_2509_17958.IsProjTop`,
  `Papers.arxiv_2509_17958.isMaximalProjClique_iff_maximal_projCodeGraph`
* `Papers.arxiv_2509_17958.nondegenDualSet`, `Papers.arxiv_2509_17958.projDualSet`,
  `Papers.arxiv_2509_17958.codeHyperplane`, `Papers.arxiv_2509_17958.finrank_codeHyperplane`,
  `Papers.arxiv_2509_17958.codeHyperplane_eq_codeHyperplane_iff`,
  `Papers.arxiv_2509_17958.exists_ne_zero_codeHyperplane_eq`

## Source correspondence

Formalizes Section 1 (lines 46–50), Section 2 (lines 58–85), and the foundational definitions of
Section 3 (lines 98–104) of `Tops_of_graphs_of_projective_codes.tex` (`arXiv:2509.17958v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_17958

open Grassmannian Matrix TauCeti TauCeti.LinearCode

/-! ### 1. Generator-matrix column criteria -/

section GeneratorColumnCriteria

variable {F ι ρ : Type*} [Field F] [Fintype ρ]

/-- A linear code with generator matrix `G` has full length (is non-degenerate) if and only if
every column of `G` is nonzero. -/
theorem isFullLength_iff_col_ne_zero {C : LinearCode F ι} {G : Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) :
    C.IsFullLength ↔ ∀ i : ι, G.col i ≠ 0 := by
  rw [LinearCode.isFullLength_iff, ← (isGeneratorMatrix_def C G).mp hG]
  refine forall_congr' fun i ↦ ⟨fun ⟨c, hc, hci⟩ hcol ↦ ?_, fun hcol ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
    exact hci (by rw [Matrix.vecMul_apply, hcol, dotProduct_zero])
  · obtain ⟨r, hr⟩ := Function.ne_iff.mp hcol
    exact ⟨G.row r, G.row_mem_generatedBy r, hr⟩

/-- A linear code with generator matrix `G` is projective if and only if every column of `G` is
nonzero and no two distinct columns of `G` are scalar multiples of one another. -/
theorem isProjective_iff_col_ne_zero {C : LinearCode F ι} {G : Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) :
    C.IsProjective ↔
      (∀ i : ι, G.col i ≠ 0) ∧ ∀ i j : ι, i ≠ j → ∀ a : F, G.col i ≠ a • G.col j := by
  rw [LinearCode.isProjective_iff, isFullLength_iff_col_ne_zero hG,
    ← (isGeneratorMatrix_def C G).mp hG]
  refine and_congr_right fun _ ↦ forall₃_congr fun i j _ ↦ not_exists.trans <|
    forall_congr' fun a ↦ not_congr ⟨fun h ↦ funext fun r ↦ h (G.row r) (G.row_mem_generatedBy r),
      fun hcol c hc ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
  rw [Matrix.vecMul_apply, Matrix.vecMul_apply, hcol, dotProduct_smul, smul_eq_mul]

/-- If `G : Matrix ρ ι F` generates a linear code `C` of dimension `Fintype.card ρ`, then the rows
of `G` are linearly independent over `F`. -/
theorem linearIndependent_row_of_isGeneratorMatrix_of_finrank_eq {C : LinearCode F ι}
    {G : Matrix ρ ι F} (hG : C.IsGeneratorMatrix G) (hdim : Module.finrank F C = Fintype.card ρ) :
    LinearIndependent F G.row := by
  rw [← (isGeneratorMatrix_def C G).mp hG, Matrix.generatedBy_eq_span_rows] at hdim
  exact linearIndependent_iff_card_eq_finrank_span.mpr hdim.symm

end GeneratorColumnCriteria

/-! ### 2. Projective code loci, induced graph, restricted stars/tops, and cliques -/

section CodeGraphDefs

/-- The set of $k$-dimensional full-length (non-degenerate) linear codes in $F^n$, viewed as a
subset of $\mathrm{Gr}_F(k, F^n)$. -/
def nondegenCodes (F : Type*) [Field F] (n k : ℕ) : Set (Grassmannian F k (Fin n → F)) :=
  {K | IsFullLength K.submodule}

/-- Definitional unfolding of `nondegenCodes`. -/
theorem nondegenCodes_def (F : Type*) [Field F] (n k : ℕ) :
    nondegenCodes F n k = {K | IsFullLength K.submodule} := by rfl

@[simp, grind =]
theorem mem_nondegenCodes_iff {F : Type*} [Field F] {n k : ℕ}
    {K : Grassmannian F k (Fin n → F)} :
    K ∈ nondegenCodes F n k ↔ IsFullLength K.submodule := by rfl

/-- The set $\Pi(n, k)$ of $k$-dimensional projective linear codes in $F^n$, viewed as a subset of
$\mathrm{Gr}_F(k, F^n)$. -/
def projCodes (F : Type*) [Field F] (n k : ℕ) : Set (Grassmannian F k (Fin n → F)) :=
  {K | IsProjective K.submodule}

/-- Definitional unfolding of `projCodes`. -/
theorem projCodes_def (F : Type*) [Field F] (n k : ℕ) :
    projCodes F n k = {K | IsProjective K.submodule} := by rfl

@[simp, grind =]
theorem mem_projCodes_iff {F : Type*} [Field F] {n k : ℕ}
    {K : Grassmannian F k (Fin n → F)} :
    K ∈ projCodes F n k ↔ IsProjective K.submodule := by rfl

/-- Every projective $k$-dimensional linear code in $F^n$ is non-degenerate. -/
theorem projCodes_subset_nondegenCodes {F : Type*} [Field F] {n k : ℕ} :
    projCodes F n k ⊆ nondegenCodes F n k :=
  fun _ hK ↦ (mem_projCodes_iff.mp hK).isFullLength

/-- If an ambient linear code `U` is not projective, then no $k$-dimensional subcode contained in
`U` can belong to `projCodes F n k`. -/
theorem notMem_projCodes_of_le_of_not_isProjective {F : Type*} [Field F] {n k : ℕ}
    {U : LinearCode F (Fin n)} {K : Grassmannian F k (Fin n → F)}
    (hKU : K.submodule ≤ U) (hU : ¬ U.IsProjective) :
    K ∉ projCodes F n k :=
  fun hK ↦ hU ((mem_projCodes_iff.mp hK).mono hKU)

/-- If an ambient linear code `U` is not projective, then the set of $k$-dimensional projective
codes contained in `U` is empty. -/
theorem setOf_le_and_projCodes_eq_empty_of_not_isProjective {F : Type*} [Field F] {n k : ℕ}
    {U : LinearCode F (Fin n)} (hU : ¬ U.IsProjective) :
    {K : Grassmannian F k (Fin n → F) | K.submodule ≤ U ∧ K ∈ projCodes F n k} = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨hKU, hK⟩ ↦
    notMem_projCodes_of_le_of_not_isProjective hKU hU hK

/-- The graph $\Pi[n, k]_F$ of $k$-dimensional projective linear codes in $F^n$, defined as the
subgraph of `Grassmannian.grassmannGraph` induced on `projCodes F n k`. -/
def projCodeGraph (F : Type*) [Field F] (n k : ℕ) : SimpleGraph (projCodes F n k) :=
  (grassmannGraph F k (Fin n → F)).induce (projCodes F n k)

/-- Definitional unfolding of `projCodeGraph`. -/
theorem projCodeGraph_def (F : Type*) [Field F] (n k : ℕ) :
    projCodeGraph F n k = (grassmannGraph F k (Fin n → F)).induce (projCodes F n k) := by rfl

/-- Two projective codes in `projCodeGraph` are adjacent if and only if their underlying
Grassmannian points are adjacent in `Grassmannian.grassmannGraph`. -/
@[simp, grind =]
theorem projCodeGraph_adj {F : Type*} [Field F] {n k : ℕ} {C₁ C₂ : projCodes F n k} :
    (projCodeGraph F n k).Adj C₁ C₂ ↔ (grassmannGraph F k (Fin n → F)).Adj C₁.1 C₂.1 := by rfl

/-- The restricted star $[S\rangle_k^\Pi := [S\rangle_k \cap \Pi(n, k)$ consisting of all
$k$-dimensional projective codes in $F^n$ containing $S$. -/
def projStarSet (F : Type*) [Field F] (n k : ℕ) (S : Submodule F (Fin n → F)) :
    Set (Grassmannian F k (Fin n → F)) :=
  starSet k S ∩ projCodes F n k

/-- Definitional unfolding of `projStarSet`. -/
theorem projStarSet_def (F : Type*) [Field F] (n k : ℕ) (S : Submodule F (Fin n → F)) :
    projStarSet F n k S = starSet k S ∩ projCodes F n k := by rfl

@[simp, grind =]
theorem mem_projStarSet_iff {F : Type*} [Field F] {n k : ℕ} {S : Submodule F (Fin n → F)}
    {K : Grassmannian F k (Fin n → F)} :
    K ∈ projStarSet F n k S ↔ S ≤ K.submodule ∧ K ∈ projCodes F n k := by
  rw [projStarSet_def, Set.mem_inter_iff, mem_starSet_iff]

/-- Every restricted star $[S\rangle_k^\Pi$ is contained in the ambient star $[S\rangle_k$. -/
theorem projStarSet_subset_starSet {F : Type*} [Field F] {n k : ℕ}
    {S : Submodule F (Fin n → F)} :
    projStarSet F n k S ⊆ starSet k S :=
  Set.inter_subset_left

/-- Every restricted star $[S\rangle_k^\Pi$ is contained in `projCodes F n k`. -/
theorem projStarSet_subset_projCodes {F : Type*} [Field F] {n k : ℕ}
    {S : Submodule F (Fin n → F)} :
    projStarSet F n k S ⊆ projCodes F n k :=
  Set.inter_subset_right

/-- The restricted top $\langle U]_k^\Pi := \langle U]_k \cap \Pi(n, k)$ consisting of all
$k$-dimensional projective codes in $F^n$ contained in $U$. -/
def projTopSet (F : Type*) [Field F] (n k : ℕ) (U : Submodule F (Fin n → F)) :
    Set (Grassmannian F k (Fin n → F)) :=
  topSet k U ∩ projCodes F n k

/-- Definitional unfolding of `projTopSet`. -/
theorem projTopSet_def (F : Type*) [Field F] (n k : ℕ) (U : Submodule F (Fin n → F)) :
    projTopSet F n k U = topSet k U ∩ projCodes F n k := by rfl

@[simp, grind =]
theorem mem_projTopSet_iff {F : Type*} [Field F] {n k : ℕ} {U : Submodule F (Fin n → F)}
    {K : Grassmannian F k (Fin n → F)} :
    K ∈ projTopSet F n k U ↔ K.submodule ≤ U ∧ K ∈ projCodes F n k := by
  rw [projTopSet_def, Set.mem_inter_iff, mem_topSet_iff]

/-- Every restricted top $\langle U]_k^\Pi$ is contained in the ambient top $\langle U]_k$. -/
theorem projTopSet_subset_topSet {F : Type*} [Field F] {n k : ℕ}
    {U : Submodule F (Fin n → F)} :
    projTopSet F n k U ⊆ topSet k U :=
  Set.inter_subset_left

/-- Every restricted top $\langle U]_k^\Pi$ is contained in `projCodes F n k`. -/
theorem projTopSet_subset_projCodes {F : Type*} [Field F] {n k : ℕ}
    {U : Submodule F (Fin n → F)} :
    projTopSet F n k U ⊆ projCodes F n k :=
  Set.inter_subset_right

/-- If a subspace $U \le F^n$ is not a projective code, then its restricted top
$\langle U]_k^\Pi$ is empty. -/
theorem projTopSet_eq_empty_of_not_isProjective {F : Type*} [Field F] {n k : ℕ}
    {U : Submodule F (Fin n → F)} (hU : ¬ IsProjective U) :
    projTopSet F n k U = ∅ := by
  rw [← setOf_le_and_projCodes_eq_empty_of_not_isProjective (k := k) hU]
  ext K
  simp

/-- The restricted non-degenerate top $\langle U]_k^c := \langle U]_k \cap \mathcal{C}(n, k)$
consisting of all $k$-dimensional full-length (non-degenerate) linear codes in $F^n$ contained in
$U$. -/
def nondegenTopSet (F : Type*) [Field F] (n k : ℕ) (U : Submodule F (Fin n → F)) :
    Set (Grassmannian F k (Fin n → F)) :=
  topSet k U ∩ nondegenCodes F n k

/-- Definitional unfolding of `nondegenTopSet`. -/
theorem nondegenTopSet_def (F : Type*) [Field F] (n k : ℕ) (U : Submodule F (Fin n → F)) :
    nondegenTopSet F n k U = topSet k U ∩ nondegenCodes F n k := by rfl

@[simp, grind =]
theorem mem_nondegenTopSet_iff {F : Type*} [Field F] {n k : ℕ} {U : Submodule F (Fin n → F)}
    {K : Grassmannian F k (Fin n → F)} :
    K ∈ nondegenTopSet F n k U ↔ K.submodule ≤ U ∧ K ∈ nondegenCodes F n k := by
  rw [nondegenTopSet_def, Set.mem_inter_iff, mem_topSet_iff]

/-- Every projective code in $\langle U]_k^\Pi$ belongs to the non-degenerate top
$\langle U]_k^c$. -/
theorem projTopSet_subset_nondegenTopSet {F : Type*} [Field F] {n k : ℕ}
    {U : Submodule F (Fin n → F)} :
    projTopSet F n k U ⊆ nondegenTopSet F n k U :=
  Set.inter_subset_inter_right _ projCodes_subset_nondegenCodes

/-- A subset $C \subseteq \mathrm{Gr}_F(k, F^n)$ is a nonempty clique of the projective code graph
$\Pi[n, k]_F$ if it is nonempty, consists of projective codes, and is a clique in
`Grassmannian.grassmannGraph`. -/
def IsProjClique (F : Type*) [Field F] (n k : ℕ) (C : Set (Grassmannian F k (Fin n → F))) : Prop :=
  C.Nonempty ∧ C ⊆ projCodes F n k ∧ (grassmannGraph F k (Fin n → F)).IsClique C

/-- Definitional unfolding of `IsProjClique`. -/
theorem isProjClique_def (F : Type*) [Field F] (n k : ℕ)
    (C : Set (Grassmannian F k (Fin n → F))) :
    IsProjClique F n k C =
      (C.Nonempty ∧ C ⊆ projCodes F n k ∧ (grassmannGraph F k (Fin n → F)).IsClique C) := by rfl

@[simp, grind =]
theorem isProjClique_iff {F : Type*} [Field F] {n k : ℕ}
    {C : Set (Grassmannian F k (Fin n → F))} :
    IsProjClique F n k C ↔
      C.Nonempty ∧ C ⊆ projCodes F n k ∧ (grassmannGraph F k (Fin n → F)).IsClique C := by rfl

/-- Every clique of $\Pi[n, k]_F$ (`IsProjClique`) is a clique of the ambient Grassmann graph
$\Gamma_k(F^n)$. -/
theorem IsProjClique.isClique {F : Type*} [Field F] {n k : ℕ}
    {C : Set (Grassmannian F k (Fin n → F))} (hC : IsProjClique F n k C) :
    (grassmannGraph F k (Fin n → F)).IsClique C :=
  (isProjClique_iff.mp hC).2.2

/-- For a subset $C \subseteq \Pi(n, k)$, its preimage in `projCodes F n k` is a clique of
`projCodeGraph` if and only if $C$ is a clique of `Grassmannian.grassmannGraph`. -/
theorem isClique_preimage_projCodeGraph_iff {F : Type*} [Field F] {n k : ℕ}
    {C : Set (Grassmannian F k (Fin n → F))} (hC : C ⊆ projCodes F n k) :
    (projCodeGraph F n k).IsClique (Subtype.val ⁻¹' C) ↔
      (grassmannGraph F k (Fin n → F)).IsClique C := by
  rw [projCodeGraph_def, SimpleGraph.isClique_induce_iff, Subtype.image_preimage_coe,
    Set.inter_eq_self_of_subset_right hC]

/-- For $1 \le k$ and $S \in \mathrm{Gr}_F(k - 1, F^n)$, any nonempty restricted star
$[S\rangle_k^\Pi$ is a clique of $\Pi[n, k]_F$. -/
theorem isProjClique_projStarSet {F : Type*} [Field F] {n k : ℕ} (hk : 1 ≤ k)
    (S : Grassmannian F (k - 1) (Fin n → F))
    (hne : (projStarSet F n k S.submodule).Nonempty) :
    IsProjClique F n k (projStarSet F n k S.submodule) :=
  isProjClique_iff.mpr ⟨hne, projStarSet_subset_projCodes,
    (isClique_starSet hk S).subset projStarSet_subset_starSet⟩

/-- For $U \in \mathrm{Gr}_F(k + 1, F^n)$, any nonempty restricted top $\langle U]_k^\Pi$ is a
clique of $\Pi[n, k]_F$. -/
theorem isProjClique_projTopSet {F : Type*} [Field F] {n k : ℕ}
    (U : Grassmannian F (k + 1) (Fin n → F))
    (hne : (projTopSet F n k U.submodule).Nonempty) :
    IsProjClique F n k (projTopSet F n k U.submodule) :=
  isProjClique_iff.mpr ⟨hne, projTopSet_subset_projCodes,
    (isClique_topSet_submodule U).subset projTopSet_subset_topSet⟩

/-- A subset $C \subseteq \mathrm{Gr}_F(k, F^n)$ is a maximal clique of $\Pi[n, k]_F$ if it is
inclusion-maximal among cliques satisfying `IsProjClique`. -/
def IsMaximalProjClique (F : Type*) [Field F] (n k : ℕ)
    (C : Set (Grassmannian F k (Fin n → F))) : Prop :=
  Maximal (IsProjClique F n k) C

/-- Definitional unfolding of `IsMaximalProjClique`. -/
theorem isMaximalProjClique_def (F : Type*) [Field F] (n k : ℕ)
    (C : Set (Grassmannian F k (Fin n → F))) :
    IsMaximalProjClique F n k C = Maximal (IsProjClique F n k) C := by rfl

/-- Equivalence between `IsMaximalProjClique` and nonemptiness together with inclusion-maximality
among subsets of `projCodes` that are cliques of `grassmannGraph`. -/
theorem isMaximalProjClique_iff_nonempty_and_maximal {F : Type*} [Field F] {n k : ℕ}
    {C : Set (Grassmannian F k (Fin n → F))} :
    IsMaximalProjClique F n k C ↔
      C.Nonempty ∧
        Maximal (fun K ↦ K ⊆ projCodes F n k ∧ (grassmannGraph F k (Fin n → F)).IsClique K) C := by
  rw [isMaximalProjClique_def]
  refine ⟨fun h ↦ ?_, fun ⟨hne, hmax⟩ ↦ ?_⟩
  · obtain ⟨hprop, hmax⟩ := h
    obtain ⟨hne, hsub, hcl⟩ := isProjClique_iff.mp hprop
    refine ⟨hne, ⟨hsub, hcl⟩, fun K ⟨hKsub, hKcl⟩ hCK ↦ ?_⟩
    exact hmax (isProjClique_iff.mpr ⟨hne.mono hCK, hKsub, hKcl⟩) hCK
  · refine ⟨isProjClique_iff.mpr ⟨hne, hmax.prop.1, hmax.prop.2⟩, fun K hK hCK ↦ ?_⟩
    obtain ⟨_, hKsub, hKcl⟩ := isProjClique_iff.mp hK
    exact hmax.2 ⟨hKsub, hKcl⟩ hCK

/-- When `projCodes F n k` is nonempty, a subset $C \subseteq \mathrm{Gr}_F(k, F^n)$ satisfies
`IsMaximalProjClique` if and only if $C \subseteq \Pi(n, k)$ and `Subtype.val ⁻¹' C` is a maximal
clique of `projCodeGraph`. -/
theorem isMaximalProjClique_iff_maximal_projCodeGraph {F : Type*} [Field F] {n k : ℕ}
    (hne_proj : (projCodes F n k).Nonempty) {C : Set (Grassmannian F k (Fin n → F))} :
    IsMaximalProjClique F n k C ↔
      C ⊆ projCodes F n k ∧ Maximal (projCodeGraph F n k).IsClique (Subtype.val ⁻¹' C) := by
  rw [isMaximalProjClique_iff_nonempty_and_maximal]
  constructor
  · rintro ⟨_, ⟨hCsub, hCcl⟩, hmax⟩
    refine ⟨hCsub, (isClique_preimage_projCodeGraph_iff hCsub).mpr hCcl, fun T hTcl hsubT ↦ ?_⟩
    have hval_sub : Subtype.val '' T ⊆ projCodes F n k := by
      rintro _ ⟨x, -, rfl⟩; exact x.2
    have hval_cl : (grassmannGraph F k (Fin n → F)).IsClique (Subtype.val '' T) := by
      rwa [projCodeGraph_def, SimpleGraph.isClique_induce_iff] at hTcl
    have hC_sub_val : C ⊆ Subtype.val '' T := fun x hx ↦
      ⟨⟨x, hCsub hx⟩, hsubT hx, rfl⟩
    have hval_le : Subtype.val '' T ⊆ C := hmax ⟨hval_sub, hval_cl⟩ hC_sub_val
    exact fun x hx ↦ hval_le ⟨x, hx, rfl⟩
  · rintro ⟨hCsub, hpre_cl, hpre_max⟩
    have hCcl : (grassmannGraph F k (Fin n → F)).IsClique C :=
      (isClique_preimage_projCodeGraph_iff hCsub).mp hpre_cl
    have hCne : C.Nonempty := by
      by_contra hCemp
      rw [Set.not_nonempty_iff_eq_empty] at hCemp
      obtain ⟨P, hP⟩ := hne_proj
      have hsing_cl : (projCodeGraph F n k).IsClique ({⟨P, hP⟩} : Set (projCodes F n k)) :=
        SimpleGraph.isClique_singleton _
      have hsub_sing : Subtype.val ⁻¹' C ⊆ ({⟨P, hP⟩} : Set (projCodes F n k)) := by
        simp [hCemp]
      have hmem := hpre_max hsing_cl hsub_sing (Set.mem_singleton _)
      simp [hCemp] at hmem
    refine ⟨hCne, ⟨hCsub, hCcl⟩, fun K ⟨hKsub, hKcl⟩ hCK x hxK ↦ ?_⟩
    have hKpre_cl : (projCodeGraph F n k).IsClique (Subtype.val ⁻¹' K) :=
      (isClique_preimage_projCodeGraph_iff hKsub).mpr hKcl
    have hsub_pre : (Subtype.val ⁻¹' C : Set (projCodes F n k)) ⊆ Subtype.val ⁻¹' K :=
      Set.preimage_mono hCK
    exact hpre_max hKpre_cl hsub_pre (show (⟨x, hKsub hxK⟩ : projCodes F n k) ∈ Subtype.val ⁻¹' K
      from hxK)

/-- A subset $C \subseteq \mathrm{Gr}_F(k, F^n)$ is a star of $\Pi[n, k]_F$ if it is of the form
$[S\rangle_k^\Pi$ for some $S \in \mathrm{Gr}_F(k - 1, F^n)$ and is a maximal clique of
$\Pi[n, k]_F$. -/
def IsProjStar (F : Type*) [Field F] (n k : ℕ) (C : Set (Grassmannian F k (Fin n → F))) : Prop :=
  (∃ S : Grassmannian F (k - 1) (Fin n → F), C = projStarSet F n k S.submodule) ∧
    IsMaximalProjClique F n k C

/-- Definitional unfolding of `IsProjStar`. -/
theorem isProjStar_def (F : Type*) [Field F] (n k : ℕ)
    (C : Set (Grassmannian F k (Fin n → F))) :
    IsProjStar F n k C =
      ((∃ S : Grassmannian F (k - 1) (Fin n → F), C = projStarSet F n k S.submodule) ∧
        IsMaximalProjClique F n k C) := by rfl

@[simp, grind =]
theorem isProjStar_iff {F : Type*} [Field F] {n k : ℕ}
    {C : Set (Grassmannian F k (Fin n → F))} :
    IsProjStar F n k C ↔
      (∃ S : Grassmannian F (k - 1) (Fin n → F), C = projStarSet F n k S.submodule) ∧
        IsMaximalProjClique F n k C := by rfl

/-- A restricted star $[S\rangle_k^\Pi$ ($S \in \mathrm{Gr}_F(k - 1, F^n)$) is a star of
$\Pi[n, k]_F$ if and only if it is a maximal clique of $\Pi[n, k]_F$. -/
theorem isProjStar_projStarSet_iff {F : Type*} [Field F] {n k : ℕ}
    (S : Grassmannian F (k - 1) (Fin n → F)) :
    IsProjStar F n k (projStarSet F n k S.submodule) ↔
      IsMaximalProjClique F n k (projStarSet F n k S.submodule) :=
  ⟨fun h ↦ (isProjStar_iff.mp h).2, fun h ↦ isProjStar_iff.mpr ⟨⟨S, rfl⟩, h⟩⟩

/-- A subset $C \subseteq \mathrm{Gr}_F(k, F^n)$ is a top of $\Pi[n, k]_F$ if it is of the form
$\langle U]_k^\Pi$ for some $U \in \mathrm{Gr}_F(k + 1, F^n)$ and is a maximal clique of
$\Pi[n, k]_F$. -/
def IsProjTop (F : Type*) [Field F] (n k : ℕ) (C : Set (Grassmannian F k (Fin n → F))) : Prop :=
  (∃ U : Grassmannian F (k + 1) (Fin n → F), C = projTopSet F n k U.submodule) ∧
    IsMaximalProjClique F n k C

/-- Definitional unfolding of `IsProjTop`. -/
theorem isProjTop_def (F : Type*) [Field F] (n k : ℕ)
    (C : Set (Grassmannian F k (Fin n → F))) :
    IsProjTop F n k C =
      ((∃ U : Grassmannian F (k + 1) (Fin n → F), C = projTopSet F n k U.submodule) ∧
        IsMaximalProjClique F n k C) := by rfl

@[simp, grind =]
theorem isProjTop_iff {F : Type*} [Field F] {n k : ℕ}
    {C : Set (Grassmannian F k (Fin n → F))} :
    IsProjTop F n k C ↔
      (∃ U : Grassmannian F (k + 1) (Fin n → F), C = projTopSet F n k U.submodule) ∧
        IsMaximalProjClique F n k C := by rfl

/-- A restricted top $\langle U]_k^\Pi$ ($U \in \mathrm{Gr}_F(k + 1, F^n)$) is a top of
$\Pi[n, k]_F$ if and only if it is a maximal clique of $\Pi[n, k]_F$. -/
theorem isProjTop_projTopSet_iff {F : Type*} [Field F] {n k : ℕ}
    (U : Grassmannian F (k + 1) (Fin n → F)) :
    IsProjTop F n k (projTopSet F n k U.submodule) ↔
      IsMaximalProjClique F n k (projTopSet F n k U.submodule) :=
  ⟨fun h ↦ (isProjTop_iff.mp h).2, fun h ↦ isProjTop_iff.mpr ⟨⟨U, rfl⟩, h⟩⟩

end CodeGraphDefs

/-! ### 3. Dual exclusion sets and hyperplane subcodes -/

section DualHyperplaneDefs

variable {F : Type*} [Field F] {n k : ℕ}

private lemma vecMulLinear_injective_of_linearIndependent_row {ρ ι : Type*} [Fintype ρ]
    {G : Matrix ρ ι F} (hli : LinearIndependent F G.row) :
    Function.Injective G.vecMulLinear := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro a ha
  rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.vecMul_eq_sum] at ha
  exact funext (Fintype.linearIndependent_iff.mp hli a ha)

/-- For a matrix `M : Matrix (Fin (k + 1)) (Fin n) F`, the set $W$ of nonzero vectors in
$F^{k + 1}$ that are not scalar multiples of any column of `M`. -/
def nondegenDualSet (M : Matrix (Fin (k + 1)) (Fin n) F) : Set (Fin (k + 1) → F) :=
  {w | w ≠ 0 ∧ ∀ j : Fin n, ¬ ∃ a : F, w = a • M.col j}

/-- Definitional unfolding of `nondegenDualSet`. -/
theorem nondegenDualSet_def (M : Matrix (Fin (k + 1)) (Fin n) F) :
    nondegenDualSet M = {w | w ≠ 0 ∧ ∀ j : Fin n, ¬ ∃ a : F, w = a • M.col j} := by rfl

@[simp, grind =]
theorem mem_nondegenDualSet_iff {M : Matrix (Fin (k + 1)) (Fin n) F} {w : Fin (k + 1) → F} :
    w ∈ nondegenDualSet M ↔ w ≠ 0 ∧ ∀ j : Fin n, ¬ ∃ a : F, w = a • M.col j := by rfl

/-- Every vector in `nondegenDualSet M` is nonzero. -/
theorem ne_zero_of_mem_nondegenDualSet {M : Matrix (Fin (k + 1)) (Fin n) F}
    {w : Fin (k + 1) → F} (hw : w ∈ nondegenDualSet M) : w ≠ 0 :=
  (mem_nondegenDualSet_iff.mp hw).1

/-- The set `nondegenDualSet M` is closed under multiplication by nonzero scalars. -/
theorem smul_mem_nondegenDualSet {M : Matrix (Fin (k + 1)) (Fin n) F} {w : Fin (k + 1) → F}
    (hw : w ∈ nondegenDualSet M) {c : F} (hc : c ≠ 0) :
    c • w ∈ nondegenDualSet M := by
  obtain ⟨hw0, hwcol⟩ := mem_nondegenDualSet_iff.mp hw
  refine mem_nondegenDualSet_iff.mpr ⟨smul_ne_zero hc hw0, fun j ⟨a, ha⟩ ↦ hwcol j ⟨c⁻¹ * a, ?_⟩⟩
  calc w = c⁻¹ • (c • w) := by rw [inv_smul_smul₀ hc]
    _ = c⁻¹ • (a • M.col j) := by rw [ha]
    _ = (c⁻¹ * a) • M.col j := smul_smul c⁻¹ a (M.col j)

/-- A vector `w` belongs to `nondegenDualSet M` if and only if `w` is nonzero and avoids the
$1$-dimensional span of each column of `M`. -/
theorem mem_nondegenDualSet_iff_forall_notMem_span {M : Matrix (Fin (k + 1)) (Fin n) F}
    {w : Fin (k + 1) → F} :
    w ∈ nondegenDualSet M ↔ w ≠ 0 ∧ ∀ j : Fin n, w ∉ Submodule.span F {M.col j} := by
  rw [mem_nondegenDualSet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ not_congr ?_
  rw [Submodule.mem_span_singleton]
  exact exists_congr fun _ ↦ eq_comm

/-- For a matrix `M : Matrix (Fin (k + 1)) (Fin n) F`, the subset $Y \subseteq W$ of
`nondegenDualSet M` consisting of vectors that are not nonzero linear combinations of any two
columns of `M`. -/
def projDualSet (M : Matrix (Fin (k + 1)) (Fin n) F) : Set (Fin (k + 1) → F) :=
  {w ∈ nondegenDualSet M |
    ∀ i j : Fin n, ∀ a b : F, a ≠ 0 → b ≠ 0 → w ≠ a • M.col i + b • M.col j}

/-- Definitional unfolding of `projDualSet`. -/
theorem projDualSet_def (M : Matrix (Fin (k + 1)) (Fin n) F) :
    projDualSet M =
      {w ∈ nondegenDualSet M |
        ∀ i j : Fin n, ∀ a b : F, a ≠ 0 → b ≠ 0 → w ≠ a • M.col i + b • M.col j} := by rfl

@[simp, grind =]
theorem mem_projDualSet_iff {M : Matrix (Fin (k + 1)) (Fin n) F} {w : Fin (k + 1) → F} :
    w ∈ projDualSet M ↔
      w ∈ nondegenDualSet M ∧
        ∀ i j : Fin n, ∀ a b : F, a ≠ 0 → b ≠ 0 → w ≠ a • M.col i + b • M.col j := by rfl

/-- Every vector in `projDualSet M` belongs to `nondegenDualSet M`. -/
theorem projDualSet_subset_nondegenDualSet {M : Matrix (Fin (k + 1)) (Fin n) F} :
    projDualSet M ⊆ nondegenDualSet M :=
  fun _ hw ↦ (mem_projDualSet_iff.mp hw).1

/-- Every vector in `projDualSet M` is nonzero. -/
theorem ne_zero_of_mem_projDualSet {M : Matrix (Fin (k + 1)) (Fin n) F}
    {w : Fin (k + 1) → F} (hw : w ∈ projDualSet M) : w ≠ 0 :=
  ne_zero_of_mem_nondegenDualSet (projDualSet_subset_nondegenDualSet hw)

/-- The set `projDualSet M` is closed under multiplication by nonzero scalars. -/
theorem smul_mem_projDualSet {M : Matrix (Fin (k + 1)) (Fin n) F} {w : Fin (k + 1) → F}
    (hw : w ∈ projDualSet M) {c : F} (hc : c ≠ 0) :
    c • w ∈ projDualSet M := by
  obtain ⟨hw_nd, hw_pair⟩ := mem_projDualSet_iff.mp hw
  refine mem_projDualSet_iff.mpr ⟨smul_mem_nondegenDualSet hw_nd hc, fun i j a b ha hb hcw ↦ ?_⟩
  apply hw_pair i j (c⁻¹ * a) (c⁻¹ * b) (mul_ne_zero (inv_ne_zero hc) ha)
    (mul_ne_zero (inv_ne_zero hc) hb)
  calc w = c⁻¹ • (c • w) := by rw [inv_smul_smul₀ hc]
    _ = c⁻¹ • (a • M.col i + b • M.col j) := by rw [hcw]
    _ = (c⁻¹ * a) • M.col i + (c⁻¹ * b) • M.col j := by rw [smul_add, smul_smul, smul_smul]

/-- A vector `w` belongs to `projDualSet M` if and only if `w` is nonzero and avoids the span of
every pair of columns of `M`. -/
theorem mem_projDualSet_iff_forall_notMem_span_pair {M : Matrix (Fin (k + 1)) (Fin n) F}
    {w : Fin (k + 1) → F} :
    w ∈ projDualSet M ↔
      w ≠ 0 ∧ ∀ i j : Fin n, w ∉ Submodule.span F {M.col i, M.col j} := by
  rw [mem_projDualSet_iff, mem_nondegenDualSet_iff]
  constructor
  · rintro ⟨⟨hw0, hcol⟩, hpair⟩
    refine ⟨hw0, fun i j hmem ↦ ?_⟩
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
    by_cases ha : a = 0
    · exact hcol j ⟨b, by simpa [ha] using hab.symm⟩
    · by_cases hb : b = 0
      · exact hcol i ⟨a, by simpa [hb] using hab.symm⟩
      · exact hpair i j a b ha hb hab.symm
  · rintro ⟨hw0, hspan⟩
    refine ⟨⟨hw0, fun j ⟨a, ha⟩ ↦ hspan j j ?_⟩, fun i j a b _ _ hab ↦
      hspan i j (Submodule.mem_span_pair.mpr ⟨a, b, hab.symm⟩)⟩
    exact Submodule.mem_span_pair.mpr ⟨a, 0, by simp [ha]⟩

/-- The subcode $C(w) \le F^n$ associated with a matrix `M : Matrix (Fin (k + 1)) (Fin n) F` and a
vector `w : Fin (k + 1) → F`, formed by all linear combinations `a ᵥ* M` of the rows of `M` whose
coefficient vector `a` satisfies `a ⬝ᵥ w = 0`. -/
def codeHyperplane (M : Matrix (Fin (k + 1)) (Fin n) F) (w : Fin (k + 1) → F) :
    LinearCode F (Fin n) :=
  Submodule.map M.vecMulLinear (Submodule.span F {w}).euclideanDual

/-- Definitional unfolding of `codeHyperplane`. -/
theorem codeHyperplane_def (M : Matrix (Fin (k + 1)) (Fin n) F) (w : Fin (k + 1) → F) :
    codeHyperplane M w =
      Submodule.map M.vecMulLinear (Submodule.span F {w}).euclideanDual := by rfl

@[simp, grind =]
theorem mem_codeHyperplane_iff {M : Matrix (Fin (k + 1)) (Fin n) F}
    {w : Fin (k + 1) → F} {x : Fin n → F} :
    x ∈ codeHyperplane M w ↔ ∃ a : Fin (k + 1) → F, a ⬝ᵥ w = 0 ∧ a ᵥ* M = x := by
  rw [codeHyperplane_def, Submodule.mem_map]
  refine exists_congr fun a ↦ and_congr ?_ Iff.rfl
  rw [Submodule.mem_euclideanDual_span, Set.forall_mem_singleton, dotProduct_comm]

/-- Every hyperplane subcode `codeHyperplane M w` is contained in the row space `M.generatedBy`. -/
theorem codeHyperplane_le_generatedBy (M : Matrix (Fin (k + 1)) (Fin n) F)
    (w : Fin (k + 1) → F) :
    codeHyperplane M w ≤ M.generatedBy := by
  rw [codeHyperplane_def, Matrix.generatedBy_def]
  exact LinearMap.map_le_range

/-- Scaling `w` by a nonzero scalar leaves `codeHyperplane M w` unchanged. -/
theorem codeHyperplane_smul (M : Matrix (Fin (k + 1)) (Fin n) F) (w : Fin (k + 1) → F)
    {c : F} (hc : c ≠ 0) :
    codeHyperplane M (c • w) = codeHyperplane M w := by
  ext x
  simp only [mem_codeHyperplane_iff, dotProduct_smul, smul_eq_mul, mul_eq_zero, hc, false_or]

/-- When `M` has linearly independent rows and `w ≠ 0`, `codeHyperplane M w` has dimension `k`. -/
theorem finrank_codeHyperplane {M : Matrix (Fin (k + 1)) (Fin n) F} {w : Fin (k + 1) → F}
    (hli : LinearIndependent F M.row) (hw : w ≠ 0) :
    Module.finrank F (codeHyperplane M w) = k := by
  have hinj := vecMulLinear_injective_of_linearIndependent_row hli
  rw [codeHyperplane_def,
    ← ((Submodule.span F {w}).euclideanDual.equivMapOfInjective M.vecMulLinear hinj).finrank_eq]
  have hdual := Submodule.finrank_add_finrank_euclideanDual (Submodule.span F {w})
  rw [finrank_span_singleton hw, Fintype.card_fin] at hdual
  omega

/-- When `M` has linearly independent rows, two nonzero vectors `w₁, w₂` define the same subcode
`codeHyperplane M` if and only if they are nonzero scalar multiples of one another. -/
theorem codeHyperplane_eq_codeHyperplane_iff {M : Matrix (Fin (k + 1)) (Fin n) F}
    (hli : LinearIndependent F M.row) {w₁ w₂ : Fin (k + 1) → F}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    codeHyperplane M w₁ = codeHyperplane M w₂ ↔ ∃ c : F, c ≠ 0 ∧ w₁ = c • w₂ := by
  rw [codeHyperplane_def, codeHyperplane_def,
    (Submodule.map_injective_of_injective
      (vecMulLinear_injective_of_linearIndependent_row hli)).eq_iff,
    Submodule.euclideanDual_injective.eq_iff,
    ← Projectivization.submodule_mk w₁ hw₁, ← Projectivization.submodule_mk w₂ hw₂,
    Projectivization.submodule_injective.eq_iff, Projectivization.mk_eq_mk_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, u.ne_zero, hu.symm⟩, fun ⟨c, hc, hcw⟩ ↦ ⟨Units.mk0 c hc, hcw.symm⟩⟩

/-- Every $k$-dimensional subcode `K` of a $(k + 1)$-dimensional linear code `U` with generator
matrix `M : Matrix (Fin (k + 1)) (Fin n) F` equals `codeHyperplane M w` for some nonzero `w`. -/
theorem exists_ne_zero_codeHyperplane_eq {U : LinearCode F (Fin n)}
    (hU_dim : Module.finrank F U = k + 1) {M : Matrix (Fin (k + 1)) (Fin n) F}
    (hM : U.IsGeneratorMatrix M) {K : LinearCode F (Fin n)} (hKU : K ≤ U)
    (hK_dim : Module.finrank F K = k) :
    ∃ w : Fin (k + 1) → F, w ≠ 0 ∧ codeHyperplane M w = K := by
  have hli : LinearIndependent F M.row :=
    linearIndependent_row_of_isGeneratorMatrix_of_finrank_eq hM
      (by rw [Fintype.card_fin]; exact hU_dim)
  have hinj := vecMulLinear_injective_of_linearIndependent_row hli
  have hrange : K ≤ LinearMap.range M.vecMulLinear := by
    rwa [← Matrix.generatedBy_def, (isGeneratorMatrix_def U M).mp hM]
  let A : Submodule F (Fin (k + 1) → F) := Submodule.comap M.vecMulLinear K
  have hmapA : Submodule.map M.vecMulLinear A = K := Submodule.map_comap_eq_self hrange
  have hdimA : Module.finrank F A = k := by
    rw [(A.equivMapOfInjective M.vecMulLinear hinj).finrank_eq, hmapA, hK_dim]
  have hdimDual : Module.finrank F A.euclideanDual = 1 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual A
    rw [hdimA, Fintype.card_fin] at hsum
    omega
  obtain ⟨⟨w, hw_mem⟩, hw_ne, hw_span⟩ := finrank_eq_one_iff'.mp hdimDual
  have hw0 : w ≠ 0 := Subtype.coe_injective.ne hw_ne
  have hspan_eq : Submodule.span F {w} = A.euclideanDual := by
    refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem)) fun x hx ↦ ?_
    obtain ⟨c, hc⟩ := hw_span ⟨x, hx⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congr_arg Subtype.val hc⟩
  refine ⟨w, hw0, ?_⟩
  rw [codeHyperplane_def, hspan_eq, Submodule.euclideanDual_euclideanDual, hmapA]

end DualHyperplaneDefs

end Papers.arxiv_2509_17958
