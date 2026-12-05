module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edyta Bartnicka, "Tops of graphs of projective codes", arXiv:2509.17958 (v1),
https://arxiv.org/abs/2509.17958v1. Original paper copyright (c) 2025 Edyta Bartnicka, licensed
under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2509_17958.Defs

import TauCeti.InformationTheory.Coding.InformationSet

/-!
# Maximal Cliques and Star Extension for Projective Code Graphs

This module proves two structural results for the projective code graph $\Pi[n, k]_F$
(`projCodeGraph`) in the non-degenerate range $1 < k < n - 1$ over an arbitrary field $F$, under
standard Lean axioms:

1. Every maximal clique of $\Pi[n, k]_F$ is the intersection with $\Pi(n, k)_F$ of a maximal
   clique of the ambient Grassmann graph $\Gamma_k(F^n)$, and hence is either a star (`IsProjStar`)
   or a top (`IsProjTop`) of $\Pi[n, k]_F$.
2. Every projective code $C \in \Pi(n, k)_F$ admits a $(k - 1)$-dimensional subspace $S \le C$
   whose restricted star $[S\rangle_k^\Pi$ strictly contains $\{C\}$.

## Main declarations

* `Papers.arxiv_2509_17958.exists_maximal_grassmannGraph_inter_of_isMaximalProjClique`
* `Papers.arxiv_2509_17958.isMaximalProjClique_iff_isProjStar_or_isProjTop`
* `Papers.arxiv_2509_17958.exists_grassmannian_le_and_ne_mem_projCodes`
* `Papers.arxiv_2509_17958.exists_projStarSet_ssupset_of_mem_projCodes`

## Source correspondence

Formalizes Section 1 (line 49), Section 2 (lines 80–85), and the star-extension property cited as
`[B, Proposition 1]` in Section 3 (line 212) of `Tops_of_graphs_of_projective_codes.tex`
(`arXiv:2509.17958v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_17958

open Grassmannian Matrix TauCeti TauCeti.LinearCode

/-! ### 1. Maximal cliques of $\Pi[n, k]_F$ as restricted stars and tops -/

section MaximalCliques

/-- In the non-degenerate range $1 < k < n - 1$, every maximal clique $C$ of $\Pi[n, k]_F$ is the
intersection with `projCodes F n k` of a maximal clique $M$ of the ambient Grassmann graph
$\Gamma_k(F^n)$, and hence equals either a restricted star $[S\rangle_k^\Pi$ or a restricted top
$\langle U]_k^\Pi$. -/
theorem exists_maximal_grassmannGraph_inter_of_isMaximalProjClique {F : Type*} [Field F]
    {n k : ℕ} (hk : 1 < k) (hkn : k < n - 1) {C : Set (Grassmannian F k (Fin n → F))}
    (hC : IsMaximalProjClique F n k C) :
    (∃ M : Set (Grassmannian F k (Fin n → F)),
        Maximal (grassmannGraph F k (Fin n → F)).IsClique M ∧ C = M ∩ projCodes F n k) ∧
      ((∃ S : Grassmannian F (k - 1) (Fin n → F), C = projStarSet F n k S.submodule) ∨
        (∃ U : Grassmannian F (k + 1) (Fin n → F), C = projTopSet F n k U.submodule)) := by
  have hmax : Maximal (IsProjClique F n k) C := by rwa [← isMaximalProjClique_def]
  have hfin : k + 1 < Module.finrank F (Fin n → F) := by
    rw [Module.finrank_fin_fun]; omega
  obtain ⟨hCne, hCsub, hCcl⟩ := isProjClique_iff.mp hmax.prop
  have hor :
      (∃ S : Grassmannian F (k - 1) (Fin n → F), C = projStarSet F n k S.submodule) ∨
        (∃ U : Grassmannian F (k + 1) (Fin n → F), C = projTopSet F n k U.submodule) := by
    rcases subset_starSet_or_topSet (by omega) hfin.le hCcl with ⟨S, hCS⟩ | ⟨U, hCU⟩
    · have hsubS : C ⊆ projStarSet F n k S.submodule := by
        rw [projStarSet_def]
        exact Set.subset_inter hCS hCsub
      exact Or.inl ⟨S, hmax.eq_of_subset
        (isProjClique_projStarSet (by omega) S (hCne.mono hsubS)) hsubS⟩
    · have hsubU : C ⊆ projTopSet F n k U.submodule := by
        rw [projTopSet_def]
        exact Set.subset_inter hCU hCsub
      exact Or.inr ⟨U, hmax.eq_of_subset (isProjClique_projTopSet U (hCne.mono hsubU)) hsubU⟩
  refine ⟨?_, hor⟩
  rcases hor with ⟨S, hS⟩ | ⟨U, hU⟩
  · exact ⟨starSet k S.submodule, maximal_isClique_starSet (by omega) hfin S,
      hS.trans (projStarSet_def F n k S.submodule)⟩
  · exact ⟨topSet k U.submodule, maximal_isClique_topSet hk U,
      hU.trans (projTopSet_def F n k U.submodule)⟩

/-- In the non-degenerate range $1 < k < n - 1$, a subset $C \subseteq \mathrm{Gr}_F(k, F^n)$ is a
maximal clique of $\Pi[n, k]_F$ if and only if it is either a star (`IsProjStar`) or a top
(`IsProjTop`) of $\Pi[n, k]_F$. -/
theorem isMaximalProjClique_iff_isProjStar_or_isProjTop {F : Type*} [Field F] {n k : ℕ}
    (hk : 1 < k) (hkn : k < n - 1) {C : Set (Grassmannian F k (Fin n → F))} :
    IsMaximalProjClique F n k C ↔ IsProjStar F n k C ∨ IsProjTop F n k C := by
  refine ⟨fun hC ↦ ?_, fun h ↦ h.elim (fun hs ↦ (isProjStar_iff.mp hs).2)
    (fun ht ↦ (isProjTop_iff.mp ht).2)⟩
  rcases (exists_maximal_grassmannGraph_inter_of_isMaximalProjClique hk hkn hC).2 with hS | hU
  · exact Or.inl (isProjStar_iff.mpr ⟨hS, hC⟩)
  · exact Or.inr (isProjTop_iff.mpr ⟨hU, hC⟩)

end MaximalCliques

/-! ### 2. Star extension of projective codes -/

section StarExtension

variable {F : Type*} [Field F]

private lemma exists_star_extension_of_row_modification {n k : ℕ}
    {C : Grassmannian F k (Fin n → F)} {G₀ : Matrix (Fin k) (Fin n) F}
    (hG₀ : IsGeneratorMatrix C.submodule G₀) (hli₀ : LinearIndependent F G₀.row)
    (i : Fin k) (G' : Matrix (Fin k) (Fin n) F)
    (hrows : ∀ b : Fin k, b ≠ i → G'.row b = G₀.row b)
    (hli' : LinearIndependent F G'.row) (hproj' : G'.generatedBy.IsProjective)
    (hnotmem : G'.row i ∉ C.submodule) :
    ∃ S : Grassmannian F (k - 1) (Fin n → F),
      S.submodule ≤ C.submodule ∧
      ∃ C' : Grassmannian F k (Fin n → F),
        C' ≠ C ∧ S.submodule ≤ C'.submodule ∧ C' ∈ projCodes F n k := by
  classical
  let G_S : Matrix {b : Fin k // b ≠ i} (Fin n) F := G₀.submatrix Subtype.val id
  have hli_S : LinearIndependent F G_S.row := hli₀.comp Subtype.val Subtype.val_injective
  have hdim_S : Module.finrank F G_S.generatedBy = k - 1 := by
    rw [← card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G_S) hli_S,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let S : Grassmannian F (k - 1) (Fin n → F) := ⟨G_S.generatedBy, inferInstance, hdim_S⟩
  have hdim_C' : Module.finrank F G'.generatedBy = k := by
    rw [← card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G') hli', Fintype.card_fin]
  let C' : Grassmannian F k (Fin n → F) := ⟨G'.generatedBy, inferInstance, hdim_C'⟩
  refine ⟨S, ?_, C', ?_, ?_, mem_projCodes_iff.mpr hproj'⟩
  · rw [Grassmannian.submodule_def, ← (isGeneratorMatrix_def C.submodule G₀).mp hG₀,
      Matrix.generatedBy_le_iff]
    exact fun b ↦ G₀.row_mem_generatedBy b.1
  · intro heq
    rw [← congr_arg Grassmannian.submodule heq] at hnotmem
    exact hnotmem (G'.row_mem_generatedBy i)
  · rw [Grassmannian.submodule_def, Grassmannian.submodule_def, Matrix.generatedBy_le_iff]
    intro b; change G₀.row b.1 ∈ G'.generatedBy
    rw [← hrows b.1 b.2]; exact G'.row_mem_generatedBy b.1

private lemma three_le_of_forall_eq_zero_or_one {n k : ℕ} (hk : 1 < k) (hkn : k < n - 1)
    {G₀ : Matrix (Fin k) (Fin n) F} (hF2 : ∀ x : F, x = 0 ∨ x = 1)
    (hcol_ne : ∀ m : Fin n, G₀.col m ≠ 0)
    (hcol_nprop : ∀ m₁ m₂ : Fin n, m₁ ≠ m₂ → ∀ a : F, G₀.col m₁ ≠ a • G₀.col m₂) :
    3 ≤ k := by
  classical
  by_contra hlt3
  have hk2 : k = 2 := by omega
  subst hk2
  let g : Fin n → {q : Bool × Bool // q ≠ (false, false)} := fun m ↦
    ⟨(decide (G₀ 0 m = 1), decide (G₀ 1 m = 1)), fun hff ↦ hcol_ne m <| by
      have h0 : G₀ 0 m ≠ 1 := by simpa using congr_arg Prod.fst hff
      have h1 : G₀ 1 m ≠ 1 := by simpa using congr_arg Prod.snd hff
      ext r; fin_cases r
      · exact (hF2 (G₀ 0 m)).resolve_right h0
      · exact (hF2 (G₀ 1 m)).resolve_right h1⟩
  have hginj : Function.Injective g := fun m₁ m₂ hgm ↦ by
    by_contra hm12; apply hcol_nprop m₁ m₂ hm12 1; rw [one_smul]
    have hpair := congr_arg Subtype.val hgm
    have h0 : decide (G₀ 0 m₁ = 1) = decide (G₀ 0 m₂ = 1) := congr_arg Prod.fst hpair
    have h1 : decide (G₀ 1 m₁ = 1) = decide (G₀ 1 m₂ = 1) := congr_arg Prod.snd hpair
    ext r; fin_cases r
    · rcases hF2 (G₀ 0 m₁) with ha | ha <;> rcases hF2 (G₀ 0 m₂) with hb | hb <;> simp_all
    · rcases hF2 (G₀ 1 m₁) with ha | ha <;> rcases hF2 (G₀ 1 m₂) with hb | hb <;> simp_all
  have hcard_le := Fintype.card_le_of_injective g hginj
  have htarget : Fintype.card {q : Bool × Bool // q ≠ (false, false)} = 3 := by decide
  rw [Fintype.card_fin, htarget] at hcard_le; omega

private lemma exists_star_extension_of_ne_zero_ne_one {n k : ℕ}
    {C : Grassmannian F k (Fin n → F)} {G₀ : Matrix (Fin k) (Fin n) F}
    (hG₀ : IsGeneratorMatrix C.submodule G₀) (hli₀ : LinearIndependent F G₀.row)
    (p : Fin k ↪ Fin n) (hG₀_id : ∀ r b : Fin k, G₀ r (p b) = if r = b then 1 else 0)
    (hvecMul_p : ∀ (a : Fin k → F) (b : Fin k), (a ᵥ* G₀) (p b) = a b)
    (hcol_ne : ∀ m : Fin n, G₀.col m ≠ 0)
    (hcol_nprop : ∀ m₁ m₂ : Fin n, m₁ ≠ m₂ → ∀ a : F, G₀.col m₁ ≠ a • G₀.col m₂)
    {m₀ : Fin n} (hm₀_p : ∀ b : Fin k, m₀ ≠ p b) {i₁ : Fin k} (hi₁ : G₀ i₁ m₀ ≠ 0)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    ∃ S : Grassmannian F (k - 1) (Fin n → F),
      S.submodule ≤ C.submodule ∧
      ∃ C' : Grassmannian F k (Fin n → F),
        C' ≠ C ∧ S.submodule ≤ C'.submodule ∧ C' ∈ projCodes F n k := by
  classical
  let G' : Matrix (Fin k) (Fin n) F :=
    Matrix.of fun r m ↦ if r = i₁ ∧ m = p i₁ then c else G₀ r m
  have hG'_col (m : Fin n) : G'.col m = (if m = p i₁ then c else 1) • G₀.col m := by
    ext r
    by_cases hm : m = p i₁
    · subst hm; by_cases hr : r = i₁ <;> simp [G', hG₀_id, hr]
    · simp [G', hm]
  have hd_ne (m : Fin n) : (if m = p i₁ then c else (1 : F)) ≠ 0 := by split_ifs <;> simp [hc0]
  refine exists_star_extension_of_row_modification hG₀ hli₀ i₁ G'
    (fun b hb ↦ by ext m; simp [G', hb]) ?_ ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro a ha b
    have heval := congr_fun ha (p b)
    rw [Finset.sum_apply, Pi.zero_apply] at heval
    have hsum : (∑ x : Fin k, (a x • G'.row x) (p b)) = a b * (if b = i₁ then c else 1) := by
      rw [Finset.sum_eq_single b]
      · by_cases hb : b = i₁ <;> simp [G', hG₀_id, hb]
      · intro x _ hxb
        have hpne : p b ≠ p x := p.injective.ne hxb.symm
        by_cases hx : x = i₁
        · subst hx; simp [G', hpne, hG₀_id, hxb]
        · simp [G', hx, hG₀_id, hxb]
      · simp
    rw [hsum] at heval
    exact (mul_eq_zero.mp heval).resolve_right (by split_ifs <;> simp [hc0])
  · rw [isProjective_iff_col_ne_zero (Matrix.isGeneratorMatrix_generatedBy G')]
    refine ⟨fun m ↦ by rw [hG'_col]; exact smul_ne_zero (hd_ne m) (hcol_ne m),
      fun m₁ m₂ hm12 a hprop ↦ ?_⟩
    rw [hG'_col m₁, hG'_col m₂, smul_smul] at hprop
    apply hcol_nprop m₁ m₂ hm12 ((if m₁ = p i₁ then c else 1)⁻¹ *
      (a * if m₂ = p i₁ then c else 1))
    calc G₀.col m₁ = (if m₁ = p i₁ then c else 1)⁻¹ •
          ((if m₁ = p i₁ then c else 1) • G₀.col m₁) := by rw [inv_smul_smul₀ (hd_ne m₁)]
      _ = ((if m₁ = p i₁ then c else 1)⁻¹ *
          (a * if m₂ = p i₁ then c else 1)) • G₀.col m₂ := by rw [hprop, smul_smul]
  · intro hmem
    rw [← (isGeneratorMatrix_def C.submodule G₀).mp hG₀, Matrix.mem_generatedBy_iff] at hmem
    obtain ⟨a, ha⟩ := hmem
    have ha_val (b : Fin k) : a b = if b = i₁ then c else 0 := by
      rw [← hvecMul_p a b, ha]
      by_cases hb : b = i₁
      · subst hb; simp [G']
      · simp [G', hG₀_id, hb, Ne.symm hb]
    have hm₀_eval := congr_fun ha m₀
    have hvec_m₀ : (a ᵥ* G₀) m₀ = c * G₀ i₁ m₀ := by
      rw [Matrix.vecMul_apply, dotProduct, Finset.sum_eq_single i₁]
      · simp [ha_val]
      · intro b _ hbi; simp [ha_val b, hbi]
      · simp
    have hrow_m₀ : G'.row i₁ m₀ = G₀ i₁ m₀ := by simp [G', hm₀_p i₁]
    rw [hvec_m₀, hrow_m₀] at hm₀_eval
    exact hc1 (mul_right_cancel₀ hi₁ (hm₀_eval.trans (one_mul (G₀ i₁ m₀)).symm))

private lemma exists_star_extension_of_forall_eq_zero_or_one {n k : ℕ}
    (hk : 1 < k) (hkn : k < n - 1) {C : Grassmannian F k (Fin n → F)}
    {G₀ : Matrix (Fin k) (Fin n) F} (hG₀ : IsGeneratorMatrix C.submodule G₀)
    (hli₀ : LinearIndependent F G₀.row) (p : Fin k ↪ Fin n)
    (hG₀_id : ∀ r b : Fin k, G₀ r (p b) = if r = b then 1 else 0)
    (hvecMul_p : ∀ (a : Fin k → F) (b : Fin k), (a ᵥ* G₀) (p b) = a b)
    (hcol_ne : ∀ m : Fin n, G₀.col m ≠ 0)
    (hcol_nprop : ∀ m₁ m₂ : Fin n, m₁ ≠ m₂ → ∀ a : F, G₀.col m₁ ≠ a • G₀.col m₂)
    {m₀ : Fin n} {i₁ i₂ : Fin k} (hi₂_ne : i₂ ≠ i₁) (hi₁ : G₀ i₁ m₀ ≠ 0) (hi₂ : G₀ i₂ m₀ ≠ 0)
    (hF2 : ∀ x : F, x = 0 ∨ x = 1) :
    ∃ S : Grassmannian F (k - 1) (Fin n → F),
      S.submodule ≤ C.submodule ∧
      ∃ C' : Grassmannian F k (Fin n → F),
        C' ≠ C ∧ S.submodule ≤ C'.submodule ∧ C' ∈ projCodes F n k := by
  classical
  have hk3 : 3 ≤ k := three_le_of_forall_eq_zero_or_one hk hkn hF2 hcol_ne hcol_nprop
  have hpair_lt : ({i₁, i₂} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
    have hle2 : ({i₁, i₂} : Finset (Fin k)).card ≤ 2 := Finset.card_insert_le i₁ {i₂}
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨i, _, hi_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair_lt
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not
  obtain ⟨hi_i₁, hi_i₂⟩ := hi_not
  let πᵢ : (Fin k → F) → ({b : Fin k // b ≠ i} → F) := fun v b ↦ v b.1
  let u₀ : {b : Fin k // b ≠ i} → F := πᵢ (G₀.col m₀)
  let I₀ : Set (Fin n) := {m : Fin n | πᵢ (G₀.col m) = u₀}
  have hm₀_I₀ : m₀ ∈ I₀ := rfl
  have hp_not_I₀ (b : Fin k) : p b ∉ I₀ := by
    intro hpb
    have h1 : G₀ i₁ (p b) = G₀ i₁ m₀ := congr_fun hpb ⟨i₁, Ne.symm hi_i₁⟩
    have h2 : G₀ i₂ (p b) = G₀ i₂ m₀ := congr_fun hpb ⟨i₂, Ne.symm hi_i₂⟩
    have hb1 : i₁ = b := by
      by_contra hne; simp only [hG₀_id i₁ b, hne, ↓reduceIte] at h1; exact hi₁ h1.symm
    have hb2 : i₂ = b := by
      by_contra hne; simp only [hG₀_id i₂ b, hne, ↓reduceIte] at h2; exact hi₂ h2.symm
    exact hi₂_ne (hb2.trans hb1.symm)
  let G' : Matrix (Fin k) (Fin n) F :=
    Matrix.of fun r m ↦ if r = i ∧ m ∈ I₀ then G₀ r m + 1 else G₀ r m
  have hπ_eq (m : Fin n) : πᵢ (G'.col m) = πᵢ (G₀.col m) := by ext b; simp [πᵢ, G', b.2]
  refine exists_star_extension_of_row_modification hG₀ hli₀ i G'
    (fun b hb ↦ by ext m; simp [G', hb]) ?_ ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro a ha b
    have heval := congr_fun ha (p b)
    rw [Finset.sum_apply, Pi.zero_apply] at heval
    have hsum : (∑ x : Fin k, (a x • G'.row x) (p b)) = a b := by
      rw [Finset.sum_eq_single b]
      · simp [G', hp_not_I₀ b, hG₀_id]
      · intro x _ hxb; simp [G', hp_not_I₀ b, hG₀_id, hxb]
      · simp
    rwa [hsum] at heval
  · rw [isProjective_iff_col_ne_zero (Matrix.isGeneratorMatrix_generatedBy G')]
    have hG'_col_ne (m : Fin n) : G'.col m ≠ 0 := by
      by_cases hm : m ∈ I₀
      · intro h0
        have h1 : G'.col m i₁ = G₀ i₁ m₀ := congr_fun ((hπ_eq m).trans hm) ⟨i₁, Ne.symm hi_i₁⟩
        rw [h0, Pi.zero_apply] at h1; exact hi₁ h1.symm
      · have heq : G'.col m = G₀.col m := by ext r; simp [G', hm]
        rw [heq]; exact hcol_ne m
    refine ⟨hG'_col_ne, fun m₁ m₂ hm12 a hprop ↦ ?_⟩
    have ha1 : a = 1 := by
      rcases hF2 a with rfl | rfl
      · exact False.elim (hG'_col_ne m₁ (by simpa using hprop))
      · rfl
    subst ha1; rw [one_smul] at hprop
    have hπ12 : πᵢ (G₀.col m₁) = πᵢ (G₀.col m₂) := by rw [← hπ_eq m₁, ← hπ_eq m₂, hprop]
    have hI12 : m₁ ∈ I₀ ↔ m₂ ∈ I₀ := by simp only [I₀, Set.mem_ofPred_eq, hπ12]
    apply hcol_nprop m₁ m₂ hm12 1
    rw [one_smul]; ext r
    by_cases hri : r = i
    · subst hri
      have hi_eq := congr_fun hprop r
      by_cases hm₁ : m₁ ∈ I₀
      · have hm₂ : m₂ ∈ I₀ := hI12.mp hm₁
        simp only [Matrix.col_apply, G', Matrix.of_apply, true_and, hm₁, hm₂, ↓reduceIte] at hi_eq
        exact add_right_cancel hi_eq
      · have hm₂ : m₂ ∉ I₀ := fun h ↦ hm₁ (hI12.mpr h)
        simpa [G', hm₁, hm₂] using hi_eq
    · exact congr_fun hπ12 ⟨r, hri⟩
  · intro hmem
    rw [← (isGeneratorMatrix_def C.submodule G₀).mp hG₀, Matrix.mem_generatedBy_iff] at hmem
    obtain ⟨a, ha⟩ := hmem
    have ha_val (b : Fin k) : a b = if i = b then 1 else 0 := by
      rw [← hvecMul_p a b, ha]; simp [G', hp_not_I₀ b, hG₀_id]
    have hm₀_eval := congr_fun ha m₀
    have hvec_m₀ : (a ᵥ* G₀) m₀ = G₀ i m₀ := by
      rw [Matrix.vecMul_apply, dotProduct, Finset.sum_eq_single i]
      · simp [ha_val]
      · intro b _ hbi; simp [ha_val b, Ne.symm hbi]
      · simp
    have hrow_m₀ : G'.row i m₀ = G₀ i m₀ + 1 := by simp [G', hm₀_I₀]
    rw [hvec_m₀, hrow_m₀] at hm₀_eval
    simp at hm₀_eval

/-- Over any field `F`, for `1 < k < n - 1`, every $k$-dimensional projective code
`C ∈ projCodes F n k` contains a $(k - 1)$-dimensional subspace `S` that is also contained in a
second distinct $k$-dimensional projective code `C' ≠ C`. -/
theorem exists_grassmannian_le_and_ne_mem_projCodes {n k : ℕ}
    (hk : 1 < k) (hkn : k < n - 1) {C : Grassmannian F k (Fin n → F)}
    (hC : C ∈ projCodes F n k) :
    ∃ S : Grassmannian F (k - 1) (Fin n → F),
      S.submodule ≤ C.submodule ∧
      ∃ C' : Grassmannian F k (Fin n → F),
        C' ≠ C ∧ S.submodule ≤ C'.submodule ∧ C' ∈ projCodes F n k := by
  classical
  obtain ⟨s, _, hs⟩ := TauCeti.exists_isInformationSet C.submodule
  have hcard_s : Fintype.card s = k := by
    rw [Set.fintypeCard_eq_ncard, hs.ncard_eq_finrank, C.finrank_submodule]
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  let p : Fin k ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
  let φ : (Fin k → F) ≃ₗ[F] C.submodule :=
    (LinearEquiv.funCongrLeft F F e.symm).trans hs.equiv.symm
  let B : Module.Basis (Fin k) F C.submodule := (Pi.basisFun F (Fin k)).map φ
  let G₀ : Matrix (Fin k) (Fin n) F := Matrix.of fun r m ↦ (B r : Fin n → F) m
  have hG₀ : IsGeneratorMatrix C.submodule G₀ := isGeneratorMatrix_of_basis B
  have hli₀ : LinearIndependent F G₀.row := linearIndependent_row_of_basis B
  have hG₀_id (r b : Fin k) : G₀ r (p b) = if r = b then 1 else 0 := by
    simp only [G₀, Matrix.of_apply, B, Module.Basis.map_apply, Pi.basisFun_apply, φ,
      LinearEquiv.trans_apply, p, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Function.Embedding.subtype_apply, hs.equiv_symm_apply, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply, Equiv.symm_apply_apply]
    by_cases hrb : r = b <;> simp [hrb, eq_comm]
  have hG₀_col_p (b : Fin k) : G₀.col (p b) = Pi.single b 1 := by
    ext r; rw [Matrix.col_apply, hG₀_id]; by_cases hrb : r = b <;> simp [hrb]
  have hvecMul_p (a : Fin k → F) (b : Fin k) : (a ᵥ* G₀) (p b) = a b := by
    rw [Matrix.vecMul_apply, hG₀_col_p, dotProduct_single, mul_one]
  have ⟨hcol_ne, hcol_nprop⟩ :=
    (isProjective_iff_col_ne_zero hG₀).mp (mem_projCodes_iff.mp hC)
  have hcard_lt : (Finset.univ.map p).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨m₀, _, hm₀_map⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hm₀_p (b : Fin k) : m₀ ≠ p b := fun h ↦ hm₀_map (by simp [h])
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp (hcol_ne m₀)
  have hex_i₂ : ∃ i₂ : Fin k, i₂ ≠ i₁ ∧ G₀ i₂ m₀ ≠ 0 := by
    by_contra hno; push Not at hno
    apply hcol_nprop m₀ (p i₁) (hm₀_p i₁) (G₀ i₁ m₀)
    ext r; rw [Matrix.col_apply, hG₀_col_p]
    by_cases hri : r = i₁
    · subst hri; simp
    · simp [hri, hno r hri]
  obtain ⟨i₂, hi₂_ne, hi₂⟩ := hex_i₂
  by_cases hF : ∃ c : F, c ≠ 0 ∧ c ≠ 1
  · obtain ⟨c, hc0, hc1⟩ := hF
    exact exists_star_extension_of_ne_zero_ne_one hG₀ hli₀ p hG₀_id hvecMul_p hcol_ne hcol_nprop
      hm₀_p hi₁ hc0 hc1
  · refine exists_star_extension_of_forall_eq_zero_or_one hk hkn hG₀ hli₀ p hG₀_id hvecMul_p
      hcol_ne hcol_nprop hi₂_ne hi₁ hi₂ fun x ↦ ?_
    by_contra hx; push Not at hx; exact hF ⟨x, hx.1, hx.2⟩

/-- Over any field `F`, for `1 < k < n - 1`, every singleton $\{C\}$ with `C ∈ projCodes F n k` is
a strict subset of `projStarSet F n k S.submodule` for some
`S : Grassmannian F (k - 1) (Fin n → F)`. -/
theorem exists_projStarSet_ssupset_of_mem_projCodes {n k : ℕ}
    (hk : 1 < k) (hkn : k < n - 1) {C : Grassmannian F k (Fin n → F)}
    (hC : C ∈ projCodes F n k) :
    ∃ S : Grassmannian F (k - 1) (Fin n → F),
      ({C} : Set (Grassmannian F k (Fin n → F))) ⊂ projStarSet F n k S.submodule := by
  obtain ⟨S, hSC, C', hC'ne, hSC', hC'P⟩ :=
    exists_grassmannian_le_and_ne_mem_projCodes hk hkn hC
  refine ⟨S, Set.ssubset_iff_subset_ne.mpr ⟨Set.singleton_subset_iff.mpr
    (mem_projStarSet_iff.mpr ⟨hSC, hC⟩), fun heq ↦ hC'ne ?_⟩⟩
  have hmem : C' ∈ ({C} : Set (Grassmannian F k (Fin n → F))) :=
    heq ▸ mem_projStarSet_iff.mpr ⟨hSC', hC'P⟩
  exact Set.mem_singleton_iff.mp hmem

end StarExtension

end Papers.arxiv_2509_17958
