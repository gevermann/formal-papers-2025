module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edyta Bartnicka, "Tops of graphs of projective codes", arXiv:2509.17958 (v1),
https://arxiv.org/abs/2509.17958v1. Original paper copyright (c) 2025 Edyta Bartnicka, licensed
under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2509_17958.LineContainment
public import Papers.arxiv_2509_17958.StarExtension

/-!
# Characterization of Tops of Graphs of Projective Codes

This module establishes the main characterization of when a restricted projective top
$\langle U]_k^\Pi$ (`projTopSet F n k U.submodule`) is a maximal clique (top, `IsProjTop`) of the
projective code graph $\Pi[n, k]_F$ (`projCodeGraph`), proves that every top of $\Pi[n, k]_F$ lies
in at most one Grassmann line of $\mathrm{Gr}_F(k, F^n)$, and characterizes when
$\langle U]_k^\Pi$ is simultaneously a top and a star (`IsProjStar`) of $\Pi[n, k]_F$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_17958.isProjTop_projTopSet_iff_not_exists_isLine_or`:
  for $1 < k < n - 1$ and $U \in \Pi(n, k + 1)$ with generator matrix $M$, $\langle U]_k^\Pi$ is a
  top of $\Pi[n, k]_F$ if and only if either $\langle U]_k^\Pi$ is not contained in any Grassmann
  line or $\dim_F \bigcap_{y \in Y} C(y) = k - 1$ and
  $\langle U]_k^\Pi = [\bigcap_{y \in Y} C(y)\rangle_k^\Pi$.
* `Papers.arxiv_2509_17958.isProjTop_projTopSet_iff_not_exists_isLine_or_isProjStar`:
  generator-matrix-free formulation: $\langle U]_k^\Pi$ is a top of $\Pi[n, k]_F$ if and only if
  it is not contained in any Grassmann line or it is simultaneously a star of $\Pi[n, k]_F$.
* `Papers.arxiv_2509_17958.subsingleton_isLine_projTopSet_subset_of_isProjTop`,
  `Papers.arxiv_2509_17958.natCard_isLine_projTopSet_subset_le_one_of_isProjTop`:
  every top $\langle U]_k^\Pi$ of $\Pi[n, k]_F$ is contained in at most one Grassmann line.
* `Papers.arxiv_2509_17958.isProjTop_and_isProjStar_projTopSet_iff`:
  $\langle U]_k^\Pi$ is both a top and a star of $\Pi[n, k]_F$ if and only if the unique Grassmann
  line containing $\langle U]_k^\Pi$ is $[\bigcap_{y \in Y} C(y), U]_k$ and
  $\langle U]_k^\Pi = [\bigcap_{y \in Y} C(y)\rangle_k^\Pi$.

## Source correspondence

Formalizes the Abstract forward implication (lines 25–26), Section 1 (line 50), Theorem 2
(`\label{projective top}`, lines 206–219), and Corollary 1 (lines 348–351) of
`Tops_of_graphs_of_projective_codes.tex` (`arXiv:2509.17958v1`).

## Formalization Notes

* Abstract (lines 25–26 of `arXiv:2509.17958v1`): the Abstract summarizes the main criterion by
  stating that $\langle U]_k^\Pi$ is a maximal clique of $\Pi[n, k]_q$ "exactly if it is contained
  in at most one line of $\mathcal{G}_k(V)$". In general only the forward implication holds
  (`subsingleton_isLine_projTopSet_subset_of_isProjTop`,
  `natCard_isLine_projTopSet_subset_le_one_of_isProjTop`): when $\langle U]_k^\Pi$ is contained in
  a unique Grassmann line ($\dim_F \langle Y \rangle = 2$), it may still be a strict subset of the
  restricted star $[\bigcap_{y \in Y} C(y)\rangle_k^\Pi$, as shown in Example 1(b) of the paper
  itself (`[10, 5]_2`, lines 265–304). Theorem 2 (`\label{projective top}`, lines 206–209) states
  and proves the sharp necessary and sufficient condition.
-/

public section

namespace Papers.arxiv_2509_17958

open Grassmannian Matrix TauCeti TauCeti.LinearCode

section ProjectiveTopsAndCorollary

private noncomputable def generatorMatrixOfGrassmannian {F : Type*} [Field F] {n m : ℕ}
    (U : Grassmannian F m (Fin n → F)) : Matrix (Fin m) (Fin n) F :=
  let B := Module.finBasis F U.submodule
  let e : Fin m ≃ Fin (Module.finrank F U.submodule) := finCongr U.finrank_submodule.symm
  Matrix.of fun i j ↦ (B.reindex e.symm i : Fin n → F) j

private lemma isGeneratorMatrix_generatorMatrixOfGrassmannian {F : Type*} [Field F] {n m : ℕ}
    (U : Grassmannian F m (Fin n → F)) :
    IsGeneratorMatrix U.submodule (generatorMatrixOfGrassmannian U) :=
  isGeneratorMatrix_of_basis
    ((Module.finBasis F U.submodule).reindex (finCongr U.finrank_submodule.symm).symm)

private lemma projDualSet_nonempty_of_span_ne_zero {F : Type*} [Field F] {n k : ℕ}
    {M : Matrix (Fin (k + 1)) (Fin n) F}
    (h : Module.finrank F (Submodule.span F (projDualSet M)) ≠ 0) :
    (projDualSet M).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  exact h (finrank_span_projDualSet_eq_zero_iff.mpr hemp)

private lemma finite_grassmannian {F : Type*} [Field F] [Finite F] {n k : ℕ} :
    Finite (Grassmannian F k (Fin n → F)) := by
  let e :
      Grassmannian F k (Fin n → F) ≃
        {b : Submodule F (Fin n → F) // Module.finrank F b = k} :=
    ⟨fun W ↦ ⟨W.submodule, W.finrank_submodule⟩, fun b ↦ ⟨b.1, inferInstance, b.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact Finite.of_equiv _ e.symm

private lemma not_isProjTop_of_finrank_eq_two_of_ne_star {F : Type*} [Field F]
    {n k : ℕ} (hk : 1 < k) {U : Grassmannian F (k + 1) (Fin n → F)}
    (hU : U ∈ projCodes F n (k + 1)) {M : Matrix (Fin (k + 1)) (Fin n) F}
    (hM : IsGeneratorMatrix U.submodule M)
    (hdim2 : Module.finrank F (Submodule.span F (projDualSet M)) = 2)
    (hnot_star : projTopSet F n k U.submodule ≠
      projStarSet F n k (⨅ y ∈ projDualSet M, codeHyperplane M y)) :
    ¬ IsProjTop F n k (projTopSet F n k U.submodule) := by
  have hYne := projDualSet_nonempty_of_span_ne_zero (M := M) (by omega)
  have hsum := finrank_biInf_codeHyperplane_add_finrank_span U.finrank_submodule hM hYne
  have hfdI : FiniteDimensional F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) :=
    Submodule.finiteDimensional_of_le (biInf_codeHyperplane_le hM hYne)
  have hI_dim : Module.finrank F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) = k - 1 := by
    rw [hdim2] at hsum; omega
  let S : Grassmannian F (k - 1) (Fin n → F) :=
    ⟨⨅ y ∈ projDualSet M, codeHyperplane M y, hfdI, hI_dim⟩
  have hsub : projTopSet F n k U.submodule ⊆ projStarSet F n k S.submodule := by
    intro K hK
    have hI_le : S.submodule ≤ K.submodule := by
      obtain ⟨y, hy, hy_eq⟩ := (mem_projTopSet_iff_exists_codeHyperplane hU hM).mp hK
      rw [hy_eq]
      exact biInf_le (fun z ↦ codeHyperplane M z) hy
    exact mem_projStarSet_iff.mpr ⟨hI_le, (mem_projTopSet_iff.mp hK).2⟩
  have hssub : projTopSet F n k U.submodule ⊂ projStarSet F n k S.submodule :=
    lt_of_le_of_ne hsub hnot_star
  obtain ⟨K₁, _, _, hK₁, _⟩ :=
    (two_le_finrank_span_projDualSet_iff hU hM).mp (by omega)
  have hstar_cl : IsProjClique F n k (projStarSet F n k S.submodule) :=
    isProjClique_projStarSet (by omega) S ⟨K₁, hsub hK₁⟩
  intro htop
  have hmax : Maximal (IsProjClique F n k) (projTopSet F n k U.submodule) := by
    rwa [← isMaximalProjClique_def, ← isProjTop_projTopSet_iff]
  exact hssub.ne (hmax.eq_of_subset hstar_cl hsub)

private lemma not_isMaximalProjClique_of_finrank_span_le_one {F : Type*} [Field F] {n k : ℕ}
    (hk : 1 < k) (hkn : k < n - 1) {U : Grassmannian F (k + 1) (Fin n → F)}
    (hU : U ∈ projCodes F n (k + 1)) {M : Matrix (Fin (k + 1)) (Fin n) F}
    (hM : IsGeneratorMatrix U.submodule M)
    (hle1 : Module.finrank F (Submodule.span F (projDualSet M)) ≤ 1) :
    ¬ IsMaximalProjClique F n k (projTopSet F n k U.submodule) := by
  rw [isMaximalProjClique_def]
  intro hmax
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hemp := (projTopSet_eq_empty_iff_finrank_span_eq_zero hU hM).mpr h0
    have hne := (isProjClique_iff.mp hmax.prop).1
    rw [hemp] at hne
    exact hne.ne_empty rfl
  · obtain ⟨K₀, hK₀, huniqK⟩ := (finrank_span_projDualSet_eq_one_iff hU hM).mp h1
    obtain ⟨S, hSK₀, C', hC'ne, hSC', hC'P⟩ :=
      exists_grassmannian_le_and_ne_mem_projCodes hk hkn (mem_projTopSet_iff.mp hK₀).2
    have hsub_star : projTopSet F n k U.submodule ⊆ projStarSet F n k S.submodule := by
      intro K hK
      rw [huniqK K hK]
      exact mem_projStarSet_iff.mpr ⟨hSK₀, (mem_projTopSet_iff.mp hK₀).2⟩
    have hstar_cl : IsProjClique F n k (projStarSet F n k S.submodule) :=
      isProjClique_projStarSet (by omega) S ⟨K₀, hsub_star hK₀⟩
    have heq := hmax.eq_of_subset hstar_cl hsub_star
    have hC'_in : C' ∈ projTopSet F n k U.submodule := by
      rw [heq]; exact mem_projStarSet_iff.mpr ⟨hSC', hC'P⟩
    exact hC'ne (huniqK C' hC'_in)

/-- Over any field $F$, for $1 < k < n - 1$ and a $(k + 1)$-dimensional projective code
$U \in \Pi(n, k + 1)$ with generator matrix $M$, the restricted top $\langle U]_k^\Pi$ is a top of
$\Pi[n, k]_F$ if and only if either $\langle U]_k^\Pi$ is not contained in any Grassmann line of
$\mathrm{Gr}_F(k, F^n)$ or $\bigcap_{y \in Y} C(y)$ has dimension $k - 1$ and
$\langle U]_k^\Pi = [\bigcap_{y \in Y} C(y)\rangle_k^\Pi$. -/
theorem isProjTop_projTopSet_iff_not_exists_isLine_or {F : Type*} [Field F] {n k : ℕ}
    (hk : 1 < k) (hkn : k < n - 1) {U : Grassmannian F (k + 1) (Fin n → F)}
    (hU : U ∈ projCodes F n (k + 1)) {M : Matrix (Fin (k + 1)) (Fin n) F}
    (hM : IsGeneratorMatrix U.submodule M) :
    IsProjTop F n k (projTopSet F n k U.submodule) ↔
      (¬ ∃ L : Set (Grassmannian F k (Fin n → F)), IsLine L ∧ projTopSet F n k U.submodule ⊆ L) ∨
        (Module.finrank F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) = k - 1 ∧
          projTopSet F n k U.submodule =
            projStarSet F n k (⨅ y ∈ projDualSet M, codeHyperplane M y)) := by
  have hfinV : k + 1 < Module.finrank F (Fin n → F) := by
    rw [Module.finrank_fin_fun]; omega
  constructor
  · intro htop
    by_cases hex : ∃ L : Set (Grassmannian F k (Fin n → F)),
        IsLine L ∧ projTopSet F n k U.submodule ⊆ L
    · right
      have hle2 := (exists_isLine_projTopSet_subset_iff hk hU hM).mp hex
      rcases Nat.le_succ_iff.mp hle2 with hle1 | hdim2
      · exact False.elim (not_isMaximalProjClique_of_finrank_span_le_one hk hkn hU hM hle1
          ((isProjTop_projTopSet_iff U).mp htop))
      · have hYne := projDualSet_nonempty_of_span_ne_zero (M := M) (by omega)
        have hsum := finrank_biInf_codeHyperplane_add_finrank_span U.finrank_submodule hM hYne
        have hdim2' : Module.finrank F (Submodule.span F (projDualSet M)) = 2 := by omega
        have hI_dim' : Module.finrank F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) = k - 1 := by
          rw [hdim2'] at hsum; omega
        refine ⟨hI_dim', ?_⟩
        by_contra hne_star
        exact not_isProjTop_of_finrank_eq_two_of_ne_star hk hU hM hdim2' hne_star htop
    · exact Or.inl hex
  · rintro (hno_line | ⟨hI_dim, hstar_eq⟩)
    · have hgt2 : 3 ≤ Module.finrank F (Submodule.span F (projDualSet M)) := by
        by_contra hlt3
        exact hno_line ((exists_isLine_projTopSet_subset_iff hk hU hM).mpr (by omega))
      obtain ⟨K₁, K₂, _, hK₁, hK₂, -, hne12, -, -⟩ :=
        exists_three_mem_projTopSet_of_three_le_finrank_span hU hM hgt2
      have hYne := projDualSet_nonempty_of_span_ne_zero (M := M) (by omega)
      have hsum := finrank_biInf_codeHyperplane_add_finrank_span U.finrank_submodule hM hYne
      have hfdI : FiniteDimensional F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) :=
        Submodule.finiteDimensional_of_le (biInf_codeHyperplane_le hM hYne)
      have hI_lt : Module.finrank F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) < k - 1 := by
        change _ + Module.finrank F ↥(Submodule.span F (projDualSet M)) = k + 1 at hsum
        omega
      rw [isProjTop_projTopSet_iff, isMaximalProjClique_def]
      refine ⟨isProjClique_projTopSet U ⟨K₁, hK₁⟩, fun C hC hsub ↦ ?_⟩
      obtain ⟨_, hC_proj, hC_cl⟩ := isProjClique_iff.mp hC
      rcases subset_starSet_or_topSet (by omega) hfinV.le hC_cl with ⟨S, hCS⟩ | ⟨U', hCU'⟩
      · exfalso
        have hS_le : S.submodule ≤ ⨅ y ∈ projDualSet M, codeHyperplane M y := by
          rw [iInf_codeHyperplane_eq_iInf_projTopSet hU hM]
          exact le_iInf₂ fun K hK ↦ mem_starSet_iff.mp (hCS (hsub hK))
        have hle := Submodule.finrank_mono hS_le
        rw [S.finrank_submodule] at hle
        omega
      · have hU_eq : U = U' := by
          by_contra hUne
          exact hne12 ((subsingleton_topSet_inter_topSet hUne)
            ⟨projTopSet_subset_topSet hK₁, hCU' (hsub hK₁)⟩
            ⟨projTopSet_subset_topSet hK₂, hCU' (hsub hK₂)⟩)
        subst hU_eq
        rw [projTopSet_def]
        exact Set.subset_inter hCU' hC_proj
    · have hYne : (projDualSet M).Nonempty := by
        by_contra hYemp
        rw [Set.not_nonempty_iff_eq_empty] at hYemp
        have hbot : (⨅ y ∈ (∅ : Set (Fin (k + 1) → F)), codeHyperplane M y) = ⊤ := by simp
        rw [hYemp, hbot, finrank_top, Module.finrank_fin_fun] at hI_dim
        omega
      have hsum := finrank_biInf_codeHyperplane_add_finrank_span U.finrank_submodule hM hYne
      have hfdI : FiniteDimensional F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) :=
        Submodule.finiteDimensional_of_le (biInf_codeHyperplane_le hM hYne)
      have hdim_span_le : Module.finrank F (Submodule.span F (projDualSet M)) ≤ k + 1 := by
        have hle := Submodule.finrank_le (Submodule.span F (projDualSet M))
        rwa [Module.finrank_fin_fun] at hle
      have hdim2 : Module.finrank F (Submodule.span F (projDualSet M)) = 2 := by omega
      obtain ⟨K₁, K₂, hne12, hK₁, hK₂⟩ :=
        (two_le_finrank_span_projDualSet_iff hU hM).mp (by omega)
      let S : Grassmannian F (k - 1) (Fin n → F) :=
        ⟨⨅ y ∈ projDualSet M, codeHyperplane M y, hfdI, hI_dim⟩
      have hstar_eq' : projTopSet F n k U.submodule = projStarSet F n k S.submodule := hstar_eq
      rw [isProjTop_projTopSet_iff, isMaximalProjClique_def]
      refine ⟨isProjClique_projTopSet U ⟨K₁, hK₁⟩, fun C hC hsub ↦ ?_⟩
      obtain ⟨_, hC_proj, hC_cl⟩ := isProjClique_iff.mp hC
      rcases subset_starSet_or_topSet (by omega) hfinV.le hC_cl with ⟨S', hCS'⟩ | ⟨U', hCU'⟩
      · have hS_eq : S = S' := by
          by_contra hSne
          have hK₁S : K₁ ∈ starSet k S.submodule :=
            projStarSet_subset_starSet (hstar_eq' ▸ hK₁)
          have hK₂S : K₂ ∈ starSet k S.submodule :=
            projStarSet_subset_starSet (hstar_eq' ▸ hK₂)
          exact hne12 ((subsingleton_starSet_inter_starSet (by omega) hSne)
            ⟨hK₁S, hCS' (hsub hK₁)⟩ ⟨hK₂S, hCS' (hsub hK₂)⟩)
        subst hS_eq
        rw [hstar_eq', projStarSet_def]
        exact Set.subset_inter hCS' hC_proj
      · have hU_eq : U = U' := by
          by_contra hUne
          exact hne12 ((subsingleton_topSet_inter_topSet hUne)
            ⟨projTopSet_subset_topSet hK₁, hCU' (hsub hK₁)⟩
            ⟨projTopSet_subset_topSet hK₂, hCU' (hsub hK₂)⟩)
        subst hU_eq
        rw [projTopSet_def]
        exact Set.subset_inter hCU' hC_proj

/-- Over any field $F$, for $1 < k < n - 1$ and a $(k + 1)$-dimensional projective code
$U \in \Pi(n, k + 1)$, the restricted top $\langle U]_k^\Pi$ is a top of $\Pi[n, k]_F$ if and only
if either $\langle U]_k^\Pi$ is not contained in any Grassmann line of $\mathrm{Gr}_F(k, F^n)$ or
$\langle U]_k^\Pi$ is simultaneously a star of $\Pi[n, k]_F$. -/
theorem isProjTop_projTopSet_iff_not_exists_isLine_or_isProjStar {F : Type*} [Field F] {n k : ℕ}
    (hk : 1 < k) (hkn : k < n - 1) {U : Grassmannian F (k + 1) (Fin n → F)}
    (hU : U ∈ projCodes F n (k + 1)) :
    IsProjTop F n k (projTopSet F n k U.submodule) ↔
      (¬ ∃ L : Set (Grassmannian F k (Fin n → F)), IsLine L ∧ projTopSet F n k U.submodule ⊆ L) ∨
        IsProjStar F n k (projTopSet F n k U.submodule) := by
  classical
  let M := generatorMatrixOfGrassmannian U
  have hM : IsGeneratorMatrix U.submodule M := isGeneratorMatrix_generatorMatrixOfGrassmannian U
  rw [isProjTop_projTopSet_iff_not_exists_isLine_or hk hkn hU hM]
  constructor
  · rintro (hno | ⟨hI_dim, hstar_eq⟩)
    · exact Or.inl hno
    · right
      have hYne : (projDualSet M).Nonempty := by
        by_contra hYemp
        rw [Set.not_nonempty_iff_eq_empty] at hYemp
        have hbot : (⨅ y ∈ (∅ : Set (Fin (k + 1) → F)), codeHyperplane M y) = ⊤ := by simp
        rw [hYemp, hbot, finrank_top, Module.finrank_fin_fun] at hI_dim
        omega
      let S : Grassmannian F (k - 1) (Fin n → F) :=
        ⟨⨅ y ∈ projDualSet M, codeHyperplane M y,
          Submodule.finiteDimensional_of_le (biInf_codeHyperplane_le hM hYne), hI_dim⟩
      have htop : IsProjTop F n k (projTopSet F n k U.submodule) :=
        (isProjTop_projTopSet_iff_not_exists_isLine_or hk hkn hU hM).mpr
          (Or.inr ⟨hI_dim, hstar_eq⟩)
      exact isProjStar_iff.mpr ⟨⟨S, hstar_eq⟩, (isProjTop_iff.mp htop).2⟩
  · rintro (hno | hstar)
    · exact Or.inl hno
    · exact (isProjTop_projTopSet_iff_not_exists_isLine_or hk hkn hU hM).mp
        ((isProjTop_projTopSet_iff U).mpr (isProjStar_iff.mp hstar).2)

/-- For $1 < k < n - 1$ and $U \in \Pi(n, k + 1)$, if $\langle U]_k^\Pi$ is a top of
$\Pi[n, k]_F$, then $\langle U]_k^\Pi$ is contained in at most one Grassmann line of
$\mathrm{Gr}_F(k, F^n)$. -/
theorem subsingleton_isLine_projTopSet_subset_of_isProjTop {F : Type*} [Field F] {n k : ℕ}
    (hk : 1 < k) (hkn : k < n - 1) {U : Grassmannian F (k + 1) (Fin n → F)}
    (hU : U ∈ projCodes F n (k + 1)) (htop : IsProjTop F n k (projTopSet F n k U.submodule)) :
    {L : Set (Grassmannian F k (Fin n → F)) |
      IsLine L ∧ projTopSet F n k U.submodule ⊆ L}.Subsingleton := by
  classical
  let M := generatorMatrixOfGrassmannian U
  have hM : IsGeneratorMatrix U.submodule M := isGeneratorMatrix_generatorMatrixOfGrassmannian U
  rcases (isProjTop_projTopSet_iff_not_exists_isLine_or hk hkn hU hM).mp htop with
    hno | ⟨hI_dim, _⟩
  · intro L₁ hL₁ _ _
    exact False.elim (hno ⟨L₁, hL₁⟩)
  · have hYne : (projDualSet M).Nonempty := by
      by_contra hYemp
      rw [Set.not_nonempty_iff_eq_empty] at hYemp
      have hbot : (⨅ y ∈ (∅ : Set (Fin (k + 1) → F)), codeHyperplane M y) = ⊤ := by simp
      rw [hYemp, hbot, finrank_top, Module.finrank_fin_fun] at hI_dim
      omega
    have hsum := finrank_biInf_codeHyperplane_add_finrank_span U.finrank_submodule hM hYne
    have hdim_span_le : Module.finrank F (Submodule.span F (projDualSet M)) ≤ k + 1 := by
      have hle := Submodule.finrank_le (Submodule.span F (projDualSet M))
      rwa [Module.finrank_fin_fun] at hle
    have hdim2 : Module.finrank F (Submodule.span F (projDualSet M)) = 2 := by omega
    have hchar := (isLine_and_projTopSet_subset_iff_eq_interval hk hU hM hdim2).2
    intro L₁ hL₁ L₂ hL₂
    exact ((hchar L₁).mp hL₁).trans ((hchar L₂).mp hL₂).symm

/-- Over a finite field $F$, for $1 < k < n - 1$ and $U \in \Pi(n, k + 1)$, if $\langle U]_k^\Pi$
is a top of $\Pi[n, k]_F$, then the number of Grassmann lines of $\mathrm{Gr}_F(k, F^n)$
containing $\langle U]_k^\Pi$ is at most $1$. -/
theorem natCard_isLine_projTopSet_subset_le_one_of_isProjTop {F : Type*} [Field F] [Finite F]
    {n k : ℕ} (hk : 1 < k) (hkn : k < n - 1) {U : Grassmannian F (k + 1) (Fin n → F)}
    (hU : U ∈ projCodes F n (k + 1)) (htop : IsProjTop F n k (projTopSet F n k U.submodule)) :
    Nat.card {L : Set (Grassmannian F k (Fin n → F)) //
        IsLine L ∧ projTopSet F n k U.submodule ⊆ L} ≤ 1 := by
  have : Finite (Grassmannian F k (Fin n → F)) := finite_grassmannian
  have hsub := subsingleton_isLine_projTopSet_subset_of_isProjTop hk hkn hU htop
  have := Fintype.ofFinite
    {L : Set (Grassmannian F k (Fin n → F)) // IsLine L ∧ projTopSet F n k U.submodule ⊆ L}
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ Subtype.ext (hsub a.2 b.2)⟩

/-- Over any field $F$, for $1 < k < n - 1$ and a $(k + 1)$-dimensional projective code
$U \in \Pi(n, k + 1)$ with generator matrix $M$, the restricted top $\langle U]_k^\Pi$ is both a
top and a star of $\Pi[n, k]_F$ if and only if the unique Grassmann line containing
$\langle U]_k^\Pi$ is $[\bigcap_{y \in Y} C(y), U]_k$ and
$\langle U]_k^\Pi = [\bigcap_{y \in Y} C(y)\rangle_k^\Pi$. -/
theorem isProjTop_and_isProjStar_projTopSet_iff {F : Type*} [Field F] {n k : ℕ}
    (hk : 1 < k) (hkn : k < n - 1) {U : Grassmannian F (k + 1) (Fin n → F)}
    (hU : U ∈ projCodes F n (k + 1)) {M : Matrix (Fin (k + 1)) (Fin n) F}
    (hM : IsGeneratorMatrix U.submodule M) :
    (IsProjTop F n k (projTopSet F n k U.submodule) ∧
        IsProjStar F n k (projTopSet F n k U.submodule)) ↔
      (∀ L : Set (Grassmannian F k (Fin n → F)),
          (IsLine L ∧ projTopSet F n k U.submodule ⊆ L) ↔
            L = interval k (⨅ y ∈ projDualSet M, codeHyperplane M y) U.submodule) ∧
        projTopSet F n k U.submodule =
          projStarSet F n k (⨅ y ∈ projDualSet M, codeHyperplane M y) := by
  constructor
  · rintro ⟨_, hstar⟩
    obtain ⟨⟨S, hS⟩, hmax_proj⟩ := isProjStar_iff.mp hstar
    have hmax : Maximal (IsProjClique F n k) (projTopSet F n k U.submodule) := by
      rwa [← isMaximalProjClique_def]
    have hYne : (projDualSet M).Nonempty := by
      by_contra hYemp
      rw [Set.not_nonempty_iff_eq_empty] at hYemp
      have hemp := (projTopSet_eq_empty_iff_finrank_span_eq_zero hU hM).mpr
        (finrank_span_projDualSet_eq_zero_iff.mpr hYemp)
      have hne := (isProjClique_iff.mp hmax.prop).1
      rw [hemp] at hne
      exact hne.ne_empty rfl
    have hS_sub : S.submodule ≤ ⨅ y ∈ projDualSet M, codeHyperplane M y := by
      rw [iInf_codeHyperplane_eq_iInf_projTopSet hU hM]
      refine le_iInf₂ fun K hK ↦ ?_
      have hK' := hK
      rw [hS, mem_projStarSet_iff] at hK'
      exact hK'.1
    have hsum := finrank_biInf_codeHyperplane_add_finrank_span U.finrank_submodule hM hYne
    have hfdI : FiniteDimensional F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) :=
      Submodule.finiteDimensional_of_le (biInf_codeHyperplane_le hM hYne)
    have hS_le_I : k - 1 ≤ Module.finrank F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) := by
      simpa only [S.finrank_submodule] using Submodule.finrank_mono hS_sub
    have hdim_span_le : Module.finrank F (Submodule.span F (projDualSet M)) ≤ k + 1 := by
      have hle := Submodule.finrank_le (Submodule.span F (projDualSet M))
      rwa [Module.finrank_fin_fun] at hle
    have hle2 : Module.finrank F (Submodule.span F (projDualSet M)) ≤ 2 := by omega
    have hdim2 : Module.finrank F (Submodule.span F (projDualSet M)) = 2 := by
      rcases Nat.le_succ_iff.mp hle2 with hle1 | h2
      · exact False.elim
          (not_isMaximalProjClique_of_finrank_span_le_one hk hkn hU hM hle1 hmax_proj)
      · exact h2
    have hI_dim : Module.finrank F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) = k - 1 := by omega
    have hS_eq : S.submodule = ⨅ y ∈ projDualSet M, codeHyperplane M y :=
      Submodule.eq_of_le_of_finrank_eq hS_sub (by rw [S.finrank_submodule, hI_dim])
    refine ⟨(isLine_and_projTopSet_subset_iff_eq_interval hk hU hM hdim2).2, hS_eq ▸ hS⟩
  · rintro ⟨hchar, hstar_eq⟩
    have huniq :
        ∃! L : Set (Grassmannian F k (Fin n → F)),
          IsLine L ∧ projTopSet F n k U.submodule ⊆ L :=
      ⟨_, (hchar _).mpr rfl, fun L hL ↦ (hchar L).mp hL⟩
    have hdim2 := (existsUnique_isLine_projTopSet_subset_iff hk hkn hU hM).mp huniq
    have hYne := projDualSet_nonempty_of_span_ne_zero (M := M) (by omega)
    have hsum := finrank_biInf_codeHyperplane_add_finrank_span U.finrank_submodule hM hYne
    have hfdI : FiniteDimensional F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) :=
      Submodule.finiteDimensional_of_le (biInf_codeHyperplane_le hM hYne)
    have hI_dim : Module.finrank F ↥(⨅ y ∈ projDualSet M, codeHyperplane M y) = k - 1 := by
      rw [hdim2] at hsum; omega
    have htop : IsProjTop F n k (projTopSet F n k U.submodule) :=
      (isProjTop_projTopSet_iff_not_exists_isLine_or hk hkn hU hM).mpr
        (Or.inr ⟨hI_dim, hstar_eq⟩)
    let S : Grassmannian F (k - 1) (Fin n → F) :=
      ⟨⨅ y ∈ projDualSet M, codeHyperplane M y, hfdI, hI_dim⟩
    exact ⟨htop, isProjStar_iff.mpr ⟨⟨S, hstar_eq⟩, (isProjTop_iff.mp htop).2⟩⟩

end ProjectiveTopsAndCorollary

end Papers.arxiv_2509_17958
