module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Christopher Jefferson,
   Struan McCartney, "Digraph-defined external difference families and new circular external
   difference families", arXiv:2504.20959, https://arxiv.org/abs/2504.20959v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20959.Defs

import Mathlib.Tactic.FinCases

/-!
# Complete Bipartite Digraph-Defined EDFs, GSEDFs, and GEDFs

This module formalizes generalised strong external difference families (`GSEDF`s), generalised
external difference families (`GEDF`s), and the complete three-way characterizations of oriented
(`K_{a,b}^*`) and undirected (`K_{a,b}`) complete-bipartite digraph-defined external difference
families from Section 6 of Huczynska, Jefferson, and McCartney (`arXiv:2504.20959`), in Lean under
standard Lean axioms.

## Main declarations

- Generalised strong and classical external difference families:
  `IsMulGSEDF`, `IsGSEDF`, `isMulSEDF_iff_isMulGSEDF_const`, `isSEDF_iff_isGSEDF_const`,
  `IsMulGEDF`, `IsGEDF`, `isMulEDF_iff_isMulGEDF_const`, `isEDF_iff_isGEDF_const`.
- Constructive block-partition lifts:
  `isMulDigraphEDF_orientedCompleteBipartite_of_isMulGSEDF`,
  `isDigraphEDF_orientedCompleteBipartite_of_isGSEDF`,
  `isMulDigraphEDF_completeBipartite_of_isMulGEDF`,
  `isDigraphEDF_completeBipartite_of_isGEDF`.
- Oriented and undirected complete-bipartite characterizations:
  `isMulDigraphEDF_orientedCompleteBipartite_iff_exists_isMulGSEDF`,
  `isMulDigraphEDF_orientedCompleteBipartite_iff_singleton`,
  `tfae_exists_isMulDigraphEDF_orientedCompleteBipartite`,
  `tfae_exists_isDigraphEDF_orientedCompleteBipartite`,
  `isMulDigraphEDF_completeBipartite_iff_exists_isMulGEDF`,
  `isMulDigraphEDF_completeBipartite_iff_singleton`,
  `tfae_exists_isMulDigraphEDF_completeBipartite`,
  `tfae_exists_isDigraphEDF_completeBipartite`.

## Source correspondence

- `HucJefMcCPaper_revArxiv.tex`:
  - Section 6 (`H-defined EDFs when H is complete bipartite`):
    - `\label{def:GSEDF}` (lines 674–677): `IsMulGSEDF`, `IsGSEDF`,
      `isMulSEDF_iff_isMulGSEDF_const`, `isSEDF_iff_isGSEDF_const`.
    - `\label{def:GEDF}` (lines 679–684): `IsMulGEDF`, `IsGEDF`,
      `isMulEDF_iff_isMulGEDF_const`, `isEDF_iff_isGEDF_const`.
    - `\label{thm:justGSEDF}` (lines 689–702):
      `isMulDigraphEDF_orientedCompleteBipartite_of_isMulGSEDF`,
      `tfae_exists_isMulDigraphEDF_orientedCompleteBipartite`,
      `tfae_exists_isDigraphEDF_orientedCompleteBipartite`.
    - `\label{thm:justGEDF}` (lines 725–732):
      `isMulDigraphEDF_completeBipartite_of_isMulGEDF`,
      `tfae_exists_isMulDigraphEDF_completeBipartite`,
      `tfae_exists_isDigraphEDF_completeBipartite`.

## Formalization Notes

None in the definitions and characterization theorems formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2504_20959

open Finset

/-! ### 1. Generalised Strong External Difference Families (`GSEDF`) and `GEDF` -/

section GSEDFAndGEDF

/-- Multiplicative `(n, m; k_1, ..., k_m; lam_1, ..., lam_m)`-generalised strong external
difference family (`GSEDF`) in a finite group `G`. -/
@[to_additive IsGSEDF
/-- Additive `(n, m; k_1, ..., k_m; lam_1, ..., lam_m)`-generalised strong external difference
family (`GSEDF`) in a finite additive group `G`. -/]
def IsMulGSEDF {G : Type*} [Group G] [Fintype G] (n m : ℕ) (k lam : Fin m → ℕ)
    (A : Fin m → Finset G) : Prop :=
  1 < m ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = k i) ∧
    Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
    ∀ i : Fin m, (∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
      mulDiffMultiset (A i) (A j)) = lam i • nonIdentityMultiset G

@[to_additive isGSEDF_def]
lemma isMulGSEDF_def {G : Type*} [Group G] [Fintype G] (n m : ℕ) (k lam : Fin m → ℕ)
    (A : Fin m → Finset G) :
    IsMulGSEDF n m k lam A = (1 < m ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = k i) ∧
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      ∀ i : Fin m, (∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
        mulDiffMultiset (A i) (A j)) = lam i • nonIdentityMultiset G) := rfl

@[to_additive (attr := simp, grind =) isGSEDF_iff]
lemma isMulGSEDF_iff {G : Type*} [Group G] [Fintype G] {n m : ℕ} {k lam : Fin m → ℕ}
    {A : Fin m → Finset G} :
    IsMulGSEDF n m k lam A ↔ 1 < m ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = k i) ∧
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      ∀ i : Fin m, (∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
        mulDiffMultiset (A i) (A j)) = lam i • nonIdentityMultiset G := Iff.rfl

/-- An `(n, m, l, lam)`-SEDF is precisely an `(n, m; l, ..., l; lam, ..., lam)`-GSEDF. -/
@[to_additive isSEDF_iff_isGSEDF_const]
theorem isMulSEDF_iff_isMulGSEDF_const {G : Type*} [Group G] [Fintype G] {n m l lam : ℕ}
    {A : Fin m → Finset G} :
    IsMulSEDF n m l lam A ↔ IsMulGSEDF n m (fun _ ↦ l) (fun _ ↦ lam) A := by
  rw [isMulSEDF_iff, isMulGSEDF_iff]

/-- Multiplicative `(n, m; k_1, ..., k_m; lam)`-generalised external difference family (`GEDF`) in
a finite group `G`. -/
@[to_additive IsGEDF
/-- Additive `(n, m; k_1, ..., k_m; lam)`-generalised external difference family (`GEDF`) in a
finite additive group `G`. -/]
def IsMulGEDF {G : Type*} [Group G] [Fintype G] (n m : ℕ) (k : Fin m → ℕ) (lam : ℕ)
    (A : Fin m → Finset G) : Prop :=
  1 < m ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = k i) ∧
    Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
    (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
      mulDiffMultiset (A i) (A j)) = lam • nonIdentityMultiset G

@[to_additive isGEDF_def]
lemma isMulGEDF_def {G : Type*} [Group G] [Fintype G] (n m : ℕ) (k : Fin m → ℕ) (lam : ℕ)
    (A : Fin m → Finset G) :
    IsMulGEDF n m k lam A = (1 < m ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = k i) ∧
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
        mulDiffMultiset (A i) (A j)) = lam • nonIdentityMultiset G) := rfl

@[to_additive (attr := simp, grind =) isGEDF_iff]
lemma isMulGEDF_iff {G : Type*} [Group G] [Fintype G] {n m : ℕ} {k : Fin m → ℕ} {lam : ℕ}
    {A : Fin m → Finset G} :
    IsMulGEDF n m k lam A ↔ 1 < m ∧ Fintype.card G = n ∧ (∀ i : Fin m, #(A i) = k i) ∧
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i,
        mulDiffMultiset (A i) (A j)) = lam • nonIdentityMultiset G := Iff.rfl

/-- An `(n, m, l, lam)`-EDF is precisely an `(n, m; l, ..., l; lam)`-GEDF. -/
@[to_additive isEDF_iff_isGEDF_const]
theorem isMulEDF_iff_isMulGEDF_const {G : Type*} [Group G] [Fintype G] {n m l lam : ℕ}
    {A : Fin m → Finset G} :
    IsMulEDF n m l lam A ↔ IsMulGEDF n m (fun _ ↦ l) lam A := by
  rw [isMulEDF_iff, isMulGEDF_iff]

end GSEDFAndGEDF

/-! ### 2. Complete Characterizations for `K_{a,b}^*` and `K_{a,b}` -/

section CompleteBipartiteCharacterizations

private lemma disjoint_biUnion_of_pairwise {G : Type*} [DecidableEq G] {ι : Type*}
    {A : ι → Finset G} (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j)) {s t : Finset ι}
    (hst : Disjoint s t) : Disjoint (s.biUnion A) (t.biUnion A) := by
  refine Finset.disjoint_left.mpr fun x hxs hxt ↦ ?_
  rcases Finset.mem_biUnion.mp hxs with ⟨i, hi, hxi⟩
  rcases Finset.mem_biUnion.mp hxt with ⟨j, hj, hxj⟩
  have hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp hst hi (h ▸ hj)
  exact Finset.disjoint_left.mp (hdisj hij) hxi hxj

@[to_additive]
private lemma mulDiffMultiset_biUnion_biUnion {G : Type*} [Group G] [DecidableEq G] {ι : Type*}
    (A : ι → Finset G) (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j)) (s t : Finset ι) :
    mulDiffMultiset (t.biUnion A) (s.biUnion A) =
      ∑ i ∈ s, ∑ j ∈ t, mulDiffMultiset (A j) (A i) := by
  classical
  have hdb : ∀ {k : Finset ι} {u : ι}, u ∉ k → Disjoint (A u) (k.biUnion A) :=
    fun hu ↦ Finset.disjoint_left.mpr fun _ hxu hxk ↦ by
      rcases Finset.mem_biUnion.mp hxk with ⟨v, hv, hxv⟩
      exact Finset.disjoint_left.mp (hdisj (ne_of_mem_of_not_mem hv hu).symm) hxu hxv
  have hleft : ∀ (u : Finset ι) (B : Finset G),
      mulDiffMultiset (u.biUnion A) B = ∑ j ∈ u, mulDiffMultiset (A j) B := by
    intro u B
    induction u using Finset.induction_on with
    | empty => simp
    | insert j u hj ih =>
      rw [Finset.biUnion_insert, ← Finset.disjUnion_eq_union _ _ (hdb hj),
        mulDiffMultiset_disjUnion_left, Finset.sum_insert hj, ih]
  have hright : ∀ (C : Finset G) (u : Finset ι),
      mulDiffMultiset C (u.biUnion A) = ∑ i ∈ u, mulDiffMultiset C (A i) := by
    intro C u
    induction u using Finset.induction_on with
    | empty => simp
    | insert i u hi ih =>
      rw [Finset.biUnion_insert, ← Finset.disjUnion_eq_union _ _ (hdb hi),
        mulDiffMultiset_disjUnion_right, Finset.sum_insert hi, ih]
  rw [hright (t.biUnion A) s]
  exact Finset.sum_congr rfl fun i _ ↦ hleft t (A i)

@[to_additive]
private lemma mulDigraphDiffMultiset_orientedCompleteBipartite {G : Type*} [Group G]
    {a b : ℕ} (A : Fin (a + b) → Finset G) :
    mulDigraphDiffMultiset (orientedCompleteBipartiteDigraph a b) A =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (a + b) ↦ i.val < a),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (a + b) ↦ a ≤ j.val),
          mulDiffMultiset (A j) (A i) := by
  classical
  rw [mulDigraphDiffMultiset_def]
  have hfilt : ((Finset.univ : Finset (Fin (a + b))) ×ˢ Finset.univ).filter
      (fun p : Fin (a + b) × Fin (a + b) ↦ (orientedCompleteBipartiteDigraph a b).Adj p.1 p.2) =
      (Finset.univ.filter fun i : Fin (a + b) ↦ i.val < a) ×ˢ
        (Finset.univ.filter fun j : Fin (a + b) ↦ a ≤ j.val) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      orientedCompleteBipartiteDigraph_adj]
  rw [hfilt, Finset.sum_product]

@[to_additive]
private lemma mulDigraphDiffMultiset_completeBipartite {G : Type*} [Group G]
    {a b : ℕ} (A : Fin (a + b) → Finset G) :
    mulDigraphDiffMultiset (completeBipartiteDigraph a b) A =
      mulDigraphDiffMultiset (orientedCompleteBipartiteDigraph a b) A +
        mulDigraphDiffMultiset (orientedCompleteBipartiteDigraph a b).reverse A := by
  have horient := isOrientationOf_orientedCompleteBipartiteDigraph a b
  obtain ⟨hinf, hsup⟩ := Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse.mp horient
  have hcomp : completeBipartiteDigraph a b =
      orientedCompleteBipartiteDigraph a b ⊔ (orientedCompleteBipartiteDigraph a b).reverse := by
    rw [hsup]; rfl
  rw [hcomp, mulDigraphDiffMultiset_sup_of_inf_eq_bot hinf]

private lemma partition_finset_into_blocks {G : Type*} [DecidableEq G]
    (X : Finset G) {a l : ℕ} (hcard : #X = l * a) :
    ∃ (B : Fin a → Finset G), (∀ i : Fin a, #(B i) = l) ∧
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      Finset.univ.biUnion B = X := by
  have hequiv : Fin a × Fin l ≃ Fin (l * a) :=
    (Equiv.prodComm (Fin a) (Fin l)).trans finProdFinEquiv
  have hc : Fintype.card (Fin (l * a)) = Fintype.card X := by simp [hcard]
  obtain ⟨eX⟩ := Nonempty.intro (Fintype.equivOfCardEq hc)
  let g : Fin a × Fin l → G := fun p ↦ (eX (hequiv p)).1
  have hg_inj : Function.Injective g := fun p₁ p₂ h ↦
    hequiv.injective (eX.injective (Subtype.ext h))
  let B : Fin a → Finset G := fun i ↦ (Finset.univ : Finset (Fin l)).image fun j ↦ g (i, j)
  refine ⟨B, fun i ↦ ?_, fun i₁ i₂ hij ↦ ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦
      (Prod.ext_iff.mp (hg_inj h)).2), Finset.card_univ, Fintype.card_fin]
  · dsimp only
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j₂, _, heq⟩
    exact hij (Prod.ext_iff.mp (hg_inj heq.symm)).1
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and, B]
    constructor
    · rintro ⟨i, j, _, rfl⟩; exact (eX (hequiv (i, j))).2
    · intro hx
      let p := hequiv.symm (eX.symm ⟨x, hx⟩)
      exact ⟨p.1, p.2, by simp [g, p]⟩

private lemma bipartiteBlocks_card_and_disjoint_and_biUnion {G : Type*} [DecidableEq G]
    {a b l : ℕ} {X₀ X₁ : Finset G} (hdisjX : Disjoint X₀ X₁)
    {B₁ : Fin a → Finset G} {B₂ : Fin b → Finset G}
    (hB₁_card : ∀ i : Fin a, #(B₁ i) = l)
    (hB₁_disj : Pairwise fun i j ↦ Disjoint (B₁ i) (B₁ j))
    (hB₁_uni : Finset.univ.biUnion B₁ = X₀)
    (hB₂_card : ∀ j : Fin b, #(B₂ j) = l)
    (hB₂_disj : Pairwise fun i j ↦ Disjoint (B₂ i) (B₂ j))
    (hB₂_uni : Finset.univ.biUnion B₂ = X₁) :
    (∀ i : Fin (a + b), #(bipartiteBlocks B₁ B₂ i) = l) ∧
      Pairwise (fun i j ↦ Disjoint (bipartiteBlocks B₁ B₂ i) (bipartiteBlocks B₁ B₂ j)) ∧
      (Finset.univ.filter fun i : Fin (a + b) ↦ i.val < a).biUnion (bipartiteBlocks B₁ B₂) = X₀ ∧
      (Finset.univ.filter fun j : Fin (a + b) ↦ a ≤ j.val).biUnion (bipartiteBlocks B₁ B₂) =
        X₁ := by
  let A : Fin (a + b) → Finset G := bipartiteBlocks B₁ B₂
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
    rcases u with u | u
    · simpa [A] using hB₁_card u
    · simpa [A] using hB₂_card u
  · obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
    rcases u with u | u <;> rcases v with v | v
    · simp only [finSumFinEquiv_apply_left, bipartiteBlocks_left]
      exact hB₁_disj fun h ↦ hij (congrArg (Fin.castAdd b) h)
    · refine hdisjX.mono ?_ ?_
      · simpa using (Finset.subset_biUnion_of_mem B₁ (Finset.mem_univ u)).trans (le_of_eq hB₁_uni)
      · simpa using (Finset.subset_biUnion_of_mem B₂ (Finset.mem_univ v)).trans (le_of_eq hB₂_uni)
    · refine hdisjX.symm.mono ?_ ?_
      · simpa using (Finset.subset_biUnion_of_mem B₂ (Finset.mem_univ u)).trans (le_of_eq hB₂_uni)
      · simpa using (Finset.subset_biUnion_of_mem B₁ (Finset.mem_univ v)).trans (le_of_eq hB₁_uni)
    · simp only [finSumFinEquiv_apply_right, bipartiteBlocks_right]
      exact hB₂_disj fun h ↦ hij (congrArg (Fin.natAdd a) h)
  · rw [← hB₁_uni]; ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, hxi⟩
      refine ⟨⟨i.val, hi⟩, ?_⟩
      have hidx : Fin.castAdd b ⟨i.val, hi⟩ = i := Fin.ext rfl
      rwa [← hidx, bipartiteBlocks_left] at hxi
    · rintro ⟨u, hxu⟩
      exact ⟨Fin.castAdd b u, u.isLt, by simpa using hxu⟩
  · rw [← hB₂_uni]; ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hxj⟩
      refine ⟨⟨j.val - a, by have := j.isLt; omega⟩, ?_⟩
      have hidx : Fin.natAdd a ⟨j.val - a, by have := j.isLt; omega⟩ = j :=
        Fin.ext (by simp; omega)
      rwa [← hidx, bipartiteBlocks_right] at hxj
    · rintro ⟨v, hxv⟩
      exact ⟨Fin.natAdd a v, by simp, by simpa using hxv⟩

/-- Constructive partition lift for `K_{a,b}^*`: partitioning the two sets `X 0` and `X 1` of an
`(n, 2; l * a, l * b; lam, lam)`-GSEDF into `a` and `b` disjoint blocks of size `l` yields an
`(n, a + b, l, lam; K_{a,b}^*)`-digraph-defined EDF. -/
@[to_additive isDigraphEDF_orientedCompleteBipartite_of_isGSEDF]
theorem isMulDigraphEDF_orientedCompleteBipartite_of_isMulGSEDF {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {n a b l lam : ℕ} {X : Fin 2 → Finset G}
    (hX : IsMulGSEDF n 2 ![l * a, l * b] ![lam, lam] X)
    {B₁ : Fin a → Finset G} {B₂ : Fin b → Finset G}
    (hB₁_card : ∀ i : Fin a, #(B₁ i) = l)
    (hB₁_disj : Pairwise fun i j ↦ Disjoint (B₁ i) (B₁ j))
    (hB₁_uni : Finset.univ.biUnion B₁ = X 0)
    (hB₂_card : ∀ j : Fin b, #(B₂ j) = l)
    (hB₂_disj : Pairwise fun i j ↦ Disjoint (B₂ i) (B₂ j))
    (hB₂_uni : Finset.univ.biUnion B₂ = X 1) :
    IsMulDigraphEDF n (a + b) l lam (orientedCompleteBipartiteDigraph a b)
      (bipartiteBlocks B₁ B₂) := by
  rcases hX with ⟨_, hn, _, hdisjX, hgse⟩
  have hX_disj : Disjoint (X 0) (X 1) := hdisjX (by decide : (0 : Fin 2) ≠ 1)
  have hdiff₂₁ : mulDiffMultiset (X 1) (X 0) = lam • nonIdentityMultiset G := by
    have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    simpa [h1] using hgse 1
  obtain ⟨hA_card, hA_disj, hS₁_uni, hS₂_uni⟩ :=
    bipartiteBlocks_card_and_disjoint_and_biUnion hX_disj hB₁_card hB₁_disj hB₁_uni
      hB₂_card hB₂_disj hB₂_uni
  refine ⟨hn, hA_card, hA_disj,
    (isOrientationOf_orientedCompleteBipartiteDigraph a b).isLoopless, ?_⟩
  rw [mulDigraphDiffMultiset_orientedCompleteBipartite,
    ← mulDiffMultiset_biUnion_biUnion _ hA_disj _ _, hS₁_uni, hS₂_uni, hdiff₂₁]

/-- Constructive partition lift for `K_{a,b}`: partitioning the two sets `X 0` and `X 1` of an
`(n, 2; l * a, l * b; lam)`-GEDF into `a` and `b` disjoint blocks of size `l` yields an
`(n, a + b, l, lam; K_{a,b})`-digraph-defined EDF. -/
@[to_additive isDigraphEDF_completeBipartite_of_isGEDF]
theorem isMulDigraphEDF_completeBipartite_of_isMulGEDF {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {n a b l lam : ℕ} {X : Fin 2 → Finset G}
    (hX : IsMulGEDF n 2 ![l * a, l * b] lam X)
    {B₁ : Fin a → Finset G} {B₂ : Fin b → Finset G}
    (hB₁_card : ∀ i : Fin a, #(B₁ i) = l)
    (hB₁_disj : Pairwise fun i j ↦ Disjoint (B₁ i) (B₁ j))
    (hB₁_uni : Finset.univ.biUnion B₁ = X 0)
    (hB₂_card : ∀ j : Fin b, #(B₂ j) = l)
    (hB₂_disj : Pairwise fun i j ↦ Disjoint (B₂ i) (B₂ j))
    (hB₂_uni : Finset.univ.biUnion B₂ = X 1) :
    IsMulDigraphEDF n (a + b) l lam (completeBipartiteDigraph a b)
      (bipartiteBlocks B₁ B₂) := by
  rcases hX with ⟨_, hn, _, hdisjX, hgedf⟩
  have hX_disj : Disjoint (X 0) (X 1) := hdisjX (by decide : (0 : Fin 2) ≠ 1)
  have hgedf_sum : mulDiffMultiset (X 0) (X 1) + mulDiffMultiset (X 1) (X 0) =
      lam • nonIdentityMultiset G := by
    have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    simpa [Fin.sum_univ_two, h0, h1] using hgedf
  obtain ⟨hA_card, hA_disj, hS₁_uni, hS₂_uni⟩ :=
    bipartiteBlocks_card_and_disjoint_and_biUnion hX_disj hB₁_card hB₁_disj hB₁_uni
      hB₂_card hB₂_disj hB₂_uni
  refine ⟨hn, hA_card, hA_disj,
    (completeBipartiteSimpleGraph a b).isLoopless_toDigraph, ?_⟩
  have hsum_dir : mulDigraphDiffMultiset (orientedCompleteBipartiteDigraph a b)
      (bipartiteBlocks B₁ B₂) = mulDiffMultiset (X 1) (X 0) := by
    rw [mulDigraphDiffMultiset_orientedCompleteBipartite,
      ← mulDiffMultiset_biUnion_biUnion _ hA_disj _ _, hS₁_uni, hS₂_uni]
  have hsum_rev : mulDigraphDiffMultiset (orientedCompleteBipartiteDigraph a b).reverse
      (bipartiteBlocks B₁ B₂) = mulDiffMultiset (X 0) (X 1) := by
    rw [← mulDigraphDiffMultiset_map_inv, hsum_dir, mulDiffMultiset_map_inv]
  rw [mulDigraphDiffMultiset_completeBipartite, hsum_dir, hsum_rev, add_comm, hgedf_sum]

private lemma card_filter_lt_fin (a b : ℕ) :
    #(Finset.univ.filter fun i : Fin (a + b) ↦ i.val < a) = a := by
  have heq : (Finset.univ.filter fun i : Fin (a + b) ↦ i.val < a) =
      (Finset.univ : Finset (Fin a)).map ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, ?_⟩
    rintro ⟨u, rfl⟩; exact u.isLt
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_ge_fin (a b : ℕ) :
    #(Finset.univ.filter fun j : Fin (a + b) ↦ a ≤ j.val) = b := by
  have heq : (Finset.univ.filter fun j : Fin (a + b) ↦ a ≤ j.val) =
      (Finset.univ : Finset (Fin b)).map ⟨Fin.natAdd a, Fin.natAdd_injective b a⟩ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun hj ↦ ⟨⟨j.val - a, by have := j.isLt; omega⟩, Fin.ext (by simp; omega)⟩, ?_⟩
    rintro ⟨v, rfl⟩; simp
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Pairwise equivalence `(i) ↔ (iii)` for oriented complete bipartite EDFs and two-set GSEDFs. -/
@[to_additive isDigraphEDF_orientedCompleteBipartite_iff_exists_isGSEDF]
theorem isMulDigraphEDF_orientedCompleteBipartite_iff_exists_isMulGSEDF {G : Type*} [Group G]
    [Fintype G] {n a b l lam : ℕ} :
    (∃ A : Fin (a + b) → Finset G,
        IsMulDigraphEDF n (a + b) l lam (orientedCompleteBipartiteDigraph a b) A) ↔
      (∃ X : Fin 2 → Finset G, IsMulGSEDF n 2 ![l * a, l * b] ![lam, lam] X) := by
  classical
  constructor
  · rintro ⟨A, hn, hl, hdisj, _, hsum⟩
    let S₁ : Finset (Fin (a + b)) := Finset.univ.filter fun i ↦ i.val < a
    let S₂ : Finset (Fin (a + b)) := Finset.univ.filter fun j ↦ a ≤ j.val
    let X₁ : Finset G := S₁.biUnion A
    let X₂ : Finset G := S₂.biUnion A
    have hS_disj : Disjoint S₁ S₂ :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        rw [Finset.mem_filter] at hi1 hi2; omega
    have hX₁_card : #X₁ = l * a := by
      rw [Finset.card_biUnion (fun _ _ _ _ hij ↦ hdisj hij)]
      simp [hl, S₁, card_filter_lt_fin, mul_comm]
    have hX₂_card : #X₂ = l * b := by
      rw [Finset.card_biUnion (fun _ _ _ _ hij ↦ hdisj hij)]
      simp [hl, S₂, card_filter_ge_fin, mul_comm]
    have hX_disj : Disjoint X₁ X₂ := disjoint_biUnion_of_pairwise hdisj hS_disj
    have hdiff₂₁ : mulDiffMultiset X₂ X₁ = lam • nonIdentityMultiset G := by
      rw [← hsum, mulDigraphDiffMultiset_orientedCompleteBipartite]
      exact mulDiffMultiset_biUnion_biUnion A hdisj S₁ S₂
    have hdiff₁₂ : mulDiffMultiset X₁ X₂ = lam • nonIdentityMultiset G := by
      simpa [mulDiffMultiset_map_inv, Multiset.map_nsmul, nonIdentityMultiset_map_inv] using
        congrArg (Multiset.map (·⁻¹)) hdiff₂₁
    refine ⟨![X₁, X₂], by decide, hn, fun i ↦ by fin_cases i <;> simp [hX₁_card, hX₂_card],
      fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hX_disj
      · exact hX_disj.symm
      · exact absurd rfl hij
    · fin_cases i
      · have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
        simp [h0, hdiff₁₂]
      · have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
        simp [h1, hdiff₂₁]
  · rintro ⟨X, hX⟩
    obtain ⟨B₁, hB₁_card, hB₁_disj, hB₁_uni⟩ :=
      partition_finset_into_blocks (X 0) (by simpa using hX.2.2.1 0)
    obtain ⟨B₂, hB₂_card, hB₂_disj, hB₂_uni⟩ :=
      partition_finset_into_blocks (X 1) (by simpa using hX.2.2.1 1)
    exact ⟨bipartiteBlocks B₁ B₂,
      isMulDigraphEDF_orientedCompleteBipartite_of_isMulGSEDF hX
        hB₁_card hB₁_disj hB₁_uni hB₂_card hB₂_disj hB₂_uni⟩

/-- Pairwise equivalence `(i) ↔ (ii)` for oriented complete bipartite EDFs: reducing block size `l`
to singleton blocks `1`. -/
@[to_additive isDigraphEDF_orientedCompleteBipartite_iff_singleton]
theorem isMulDigraphEDF_orientedCompleteBipartite_iff_singleton {G : Type*} [Group G] [Fintype G]
    {n a b l lam : ℕ} :
    (∃ A : Fin (a + b) → Finset G,
        IsMulDigraphEDF n (a + b) l lam (orientedCompleteBipartiteDigraph a b) A) ↔
      (∃ B : Fin (l * a + l * b) → Finset G,
        IsMulDigraphEDF n (l * a + l * b) 1 lam
          (orientedCompleteBipartiteDigraph (l * a) (l * b)) B) := by
  rw [isMulDigraphEDF_orientedCompleteBipartite_iff_exists_isMulGSEDF,
    isMulDigraphEDF_orientedCompleteBipartite_iff_exists_isMulGSEDF]
  simp only [one_mul]

/-- Complete `TFAE` characterization of `K_{a,b}^*`-defined EDFs in terms of singleton
`K_{la,lb}^*`-EDFs and two-set `(n, 2; la, lb; lam, lam)`-GSEDFs. -/
@[to_additive tfae_exists_isDigraphEDF_orientedCompleteBipartite]
theorem tfae_exists_isMulDigraphEDF_orientedCompleteBipartite {G : Type*} [Group G] [Fintype G]
    (n a b l lam : ℕ) :
    List.TFAE
      [∃ A : Fin (a + b) → Finset G,
          IsMulDigraphEDF n (a + b) l lam (orientedCompleteBipartiteDigraph a b) A,
       ∃ B : Fin (l * a + l * b) → Finset G,
          IsMulDigraphEDF n (l * a + l * b) 1 lam
            (orientedCompleteBipartiteDigraph (l * a) (l * b)) B,
       ∃ X : Fin 2 → Finset G, IsMulGSEDF n 2 ![l * a, l * b] ![lam, lam] X] := by
  tfae_have 1 ↔ 2 := isMulDigraphEDF_orientedCompleteBipartite_iff_singleton
  tfae_have 1 ↔ 3 := isMulDigraphEDF_orientedCompleteBipartite_iff_exists_isMulGSEDF
  tfae_finish

/-- Pairwise equivalence `(i) ↔ (iii)` for undirected complete bipartite EDFs and two-set GEDFs. -/
@[to_additive isDigraphEDF_completeBipartite_iff_exists_isGEDF]
theorem isMulDigraphEDF_completeBipartite_iff_exists_isMulGEDF {G : Type*} [Group G]
    [Fintype G] {n a b l lam : ℕ} :
    (∃ A : Fin (a + b) → Finset G,
        IsMulDigraphEDF n (a + b) l lam (completeBipartiteDigraph a b) A) ↔
      (∃ X : Fin 2 → Finset G, IsMulGEDF n 2 ![l * a, l * b] lam X) := by
  classical
  constructor
  · rintro ⟨A, hn, hl, hdisj, _, hsum⟩
    let S₁ : Finset (Fin (a + b)) := Finset.univ.filter fun i ↦ i.val < a
    let S₂ : Finset (Fin (a + b)) := Finset.univ.filter fun j ↦ a ≤ j.val
    let X₁ : Finset G := S₁.biUnion A
    let X₂ : Finset G := S₂.biUnion A
    have hS_disj : Disjoint S₁ S₂ :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        rw [Finset.mem_filter] at hi1 hi2; omega
    have hX₁_card : #X₁ = l * a := by
      rw [Finset.card_biUnion (fun _ _ _ _ hij ↦ hdisj hij)]
      simp [hl, S₁, card_filter_lt_fin, mul_comm]
    have hX₂_card : #X₂ = l * b := by
      rw [Finset.card_biUnion (fun _ _ _ _ hij ↦ hdisj hij)]
      simp [hl, S₂, card_filter_ge_fin, mul_comm]
    have hX_disj : Disjoint X₁ X₂ := disjoint_biUnion_of_pairwise hdisj hS_disj
    have hsum_dir : mulDigraphDiffMultiset (orientedCompleteBipartiteDigraph a b) A =
        mulDiffMultiset X₂ X₁ :=
      (mulDigraphDiffMultiset_orientedCompleteBipartite A).trans
        (mulDiffMultiset_biUnion_biUnion A hdisj S₁ S₂).symm
    have hsum_rev : mulDigraphDiffMultiset (orientedCompleteBipartiteDigraph a b).reverse A =
        mulDiffMultiset X₁ X₂ := by
      rw [← mulDigraphDiffMultiset_map_inv, hsum_dir, mulDiffMultiset_map_inv]
    have hgedf_sum : mulDiffMultiset X₁ X₂ + mulDiffMultiset X₂ X₁ =
        lam • nonIdentityMultiset G := by
      rw [← hsum_dir, ← hsum_rev, add_comm, ← mulDigraphDiffMultiset_completeBipartite, hsum]
    refine ⟨![X₁, X₂], by decide, hn, fun i ↦ by fin_cases i <;> simp [hX₁_card, hX₂_card],
      fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hX_disj
      · exact hX_disj.symm
      · exact absurd rfl hij
    · have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      simpa [Fin.sum_univ_two, h0, h1] using hgedf_sum
  · rintro ⟨X, hX⟩
    obtain ⟨B₁, hB₁_card, hB₁_disj, hB₁_uni⟩ :=
      partition_finset_into_blocks (X 0) (by simpa using hX.2.2.1 0)
    obtain ⟨B₂, hB₂_card, hB₂_disj, hB₂_uni⟩ :=
      partition_finset_into_blocks (X 1) (by simpa using hX.2.2.1 1)
    exact ⟨bipartiteBlocks B₁ B₂,
      isMulDigraphEDF_completeBipartite_of_isMulGEDF hX
        hB₁_card hB₁_disj hB₁_uni hB₂_card hB₂_disj hB₂_uni⟩

/-- Pairwise equivalence `(i) ↔ (ii)` for undirected complete bipartite EDFs: reducing block
size `l` to singleton blocks `1`. -/
@[to_additive isDigraphEDF_completeBipartite_iff_singleton]
theorem isMulDigraphEDF_completeBipartite_iff_singleton {G : Type*} [Group G] [Fintype G]
    {n a b l lam : ℕ} :
    (∃ A : Fin (a + b) → Finset G,
        IsMulDigraphEDF n (a + b) l lam (completeBipartiteDigraph a b) A) ↔
      (∃ B : Fin (l * a + l * b) → Finset G,
        IsMulDigraphEDF n (l * a + l * b) 1 lam (completeBipartiteDigraph (l * a) (l * b)) B) := by
  rw [isMulDigraphEDF_completeBipartite_iff_exists_isMulGEDF,
    isMulDigraphEDF_completeBipartite_iff_exists_isMulGEDF]
  simp only [one_mul]

/-- Complete `TFAE` characterization of `K_{a,b}`-defined EDFs in terms of singleton
`K_{la,lb}`-EDFs and two-set `(n, 2; la, lb; lam)`-GEDFs. -/
@[to_additive tfae_exists_isDigraphEDF_completeBipartite]
theorem tfae_exists_isMulDigraphEDF_completeBipartite {G : Type*} [Group G] [Fintype G]
    (n a b l lam : ℕ) :
    List.TFAE
      [∃ A : Fin (a + b) → Finset G,
          IsMulDigraphEDF n (a + b) l lam (completeBipartiteDigraph a b) A,
       ∃ B : Fin (l * a + l * b) → Finset G,
          IsMulDigraphEDF n (l * a + l * b) 1 lam (completeBipartiteDigraph (l * a) (l * b)) B,
       ∃ X : Fin 2 → Finset G, IsMulGEDF n 2 ![l * a, l * b] lam X] := by
  tfae_have 1 ↔ 2 := isMulDigraphEDF_completeBipartite_iff_singleton
  tfae_have 1 ↔ 3 := isMulDigraphEDF_completeBipartite_iff_exists_isMulGEDF
  tfae_finish

end CompleteBipartiteCharacterizations

end Papers.arxiv_2504_20959
