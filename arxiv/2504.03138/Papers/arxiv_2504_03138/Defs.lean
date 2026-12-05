module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu He, Jiaxi Nie, "Generalized
   Erdős-Rogers problems for hypergraphs", arXiv:2504.03138, https://arxiv.org/abs/2504.03138v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.Hypergraph.CopyPacking

import Mathlib.Data.Finset.Sort

/-!
# Generalized Erdős–Rogers Problems for Hypergraphs: Core Definitions

This module defines the core Erdős–Rogers function and vertex/iterated blowup constructions of He
and Nie (`arXiv:2504.03138` / `arXiv:2504.03138v1`, *Generalized Erdős–Rogers problems for
hypergraphs*):

1. **Generalized Erdős–Rogers function**: `erdosRogersNumber F G n` ($f_{F,G}(n)$), monotonicity,
   congruence under hypergraph isomorphism, and upper/lower characterization lemmas.
2. **Vertex blowups and iterated $F$-blowups**: `blowupProj`, `cloneVertex`, `vertexBlowup`
   ($H(v, t)$), `blowupInsert` ($H(v, F)$), `IsCanonIteratedBlowup`, `IsIteratedBlowup`, and
   `IsSubgraphOfIteratedBlowup`.

## Main declarations

- `Papers.arxiv_2504_03138.erdosRogersNumber`,
  `Papers.arxiv_2504_03138.erdosRogersNumber_mono`,
  `Papers.arxiv_2504_03138.erdosRogersNumber_congr`,
  `Papers.arxiv_2504_03138.erdosRogersNumber_lt_of_exists`,
  `Papers.arxiv_2504_03138.exists_card_eq_erdosRogersNumber`
- `Papers.arxiv_2504_03138.blowupProj`, `Papers.arxiv_2504_03138.cloneVertex`,
  `Papers.arxiv_2504_03138.vertexBlowup`, `Papers.arxiv_2504_03138.blowupInsert`
- `Papers.arxiv_2504_03138.IsCanonIteratedBlowup`,
  `Papers.arxiv_2504_03138.IsIteratedBlowup`,
  `Papers.arxiv_2504_03138.IsSubgraphOfIteratedBlowup`

## Source correspondence

- `main.tex`:
  - Introduction (L77, L82): `erdosRogersNumber`.
  - Vertex blowup & Definition 1 (L91–L99): `cloneVertex`, `vertexBlowup`, `blowupInsert`,
    `IsCanonIteratedBlowup`, `IsIteratedBlowup`, `IsSubgraphOfIteratedBlowup`.

## Formalization Notes

None for the definitions in this module.
-/

public section

namespace Papers.arxiv_2504_03138

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Generalized Erdős–Rogers function -/

section ErdosRogers

/-- The **generalized Erdős–Rogers function** $f_{F, G}(n)$: the maximum $m \le n$ such that
every $n$-vertex $G$-free $r$-uniform hypergraph $H$ contains an $F$-free induced subhypergraph on
$m$ vertices (`H.restrict W` with `#W = m`). When no $G$-free $r$-graph exists on `n` vertices and
`U_F` is nonempty, this evaluates to `n`; when `U_F` is empty, no subset is `F`-free and it
evaluates to `0`. -/
noncomputable def erdosRogersNumber {r : ℕ} {U_F U_G : Type*}
    (F : UniformHypergraph r U_F) (G : UniformHypergraph r U_G) (n : ℕ) : ℕ :=
  sSup {m : ℕ | m ≤ n ∧ ∀ H : UniformHypergraph r (Fin n),
    ¬ G.Embeds H → ∃ W : Finset (Fin n), #W = m ∧ ¬ F.Embeds (H.restrict W)}

/-- Definitional expansion of `erdosRogersNumber`. -/
theorem erdosRogersNumber_def {r : ℕ} {U_F U_G : Type*}
    (F : UniformHypergraph r U_F) (G : UniformHypergraph r U_G) (n : ℕ) :
    erdosRogersNumber F G n =
      sSup {m : ℕ | m ≤ n ∧ ∀ H : UniformHypergraph r (Fin n),
        ¬ G.Embeds H → ∃ W : Finset (Fin n), #W = m ∧ ¬ F.Embeds (H.restrict W)} := by rfl

private lemma erdosRogersSet_bddAbove {r : ℕ} {U_F U_G : Type*}
    (F : UniformHypergraph r U_F) (G : UniformHypergraph r U_G) (n : ℕ) :
    BddAbove {m : ℕ | m ≤ n ∧ ∀ H : UniformHypergraph r (Fin n),
      ¬ G.Embeds H → ∃ W : Finset (Fin n), #W = m ∧ ¬ F.Embeds (H.restrict W)} :=
  ⟨n, fun _ hm ↦ hm.1⟩

/-- Every $m$ in the defining set of `erdosRogersNumber F G n` satisfies `m ≤ n`, so
`erdosRogersNumber F G n ≤ n`. -/
theorem erdosRogersNumber_le_self {r : ℕ} {U_F U_G : Type*}
    (F : UniformHypergraph r U_F) (G : UniformHypergraph r U_G) (n : ℕ) :
    erdosRogersNumber F G n ≤ n := by
  classical
  rw [erdosRogersNumber_def]
  set S : Set ℕ := {m : ℕ | m ≤ n ∧ ∀ H : UniformHypergraph r (Fin n),
    ¬ G.Embeds H → ∃ W : Finset (Fin n), #W = m ∧ ¬ F.Embeds (H.restrict W)}
  by_cases hne : S.Nonempty
  · exact csSup_le hne fun _ hm ↦ hm.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le n

/-- Lower bound criterion for `erdosRogersNumber F G n`. -/
theorem le_erdosRogersNumber_of_forall {r : ℕ} {U_F U_G : Type*}
    (F : UniformHypergraph r U_F) (G : UniformHypergraph r U_G) {n m : ℕ} (hmn : m ≤ n)
    (h : ∀ H : UniformHypergraph r (Fin n),
      ¬ G.Embeds H → ∃ W : Finset (Fin n), #W = m ∧ ¬ F.Embeds (H.restrict W)) :
    m ≤ erdosRogersNumber F G n := by
  rw [erdosRogersNumber_def]
  exact le_csSup (erdosRogersSet_bddAbove F G n) ⟨hmn, h⟩

private lemma embeds_restrict_of_subset {r : ℕ} {V U_F : Type*} [DecidableEq V]
    {F : UniformHypergraph r U_F} {H : UniformHypergraph r V} {W' W : Finset V}
    (hsub : W' ⊆ W) (h : F.Embeds (H.restrict W')) : F.Embeds (H.restrict W) := by
  rcases embeds_iff.mp h with ⟨f, hf_emb⟩
  rcases isEmbed_iff.mp hf_emb with ⟨hf_inj, hf_hom⟩
  refine embeds_iff.mpr ⟨fun u ↦ ⟨(f u).1, hsub (f u).2⟩, isEmbed_iff.mpr ⟨?_, ?_⟩⟩
  · intro u₁ u₂ heq
    exact hf_inj (Subtype.ext (congrArg (fun x : ↥W ↦ x.1) heq))
  · rw [isHom_iff] at hf_hom ⊢
    intro e he
    have he' := hf_hom e he
    rw [mem_edges_restrict_iff] at he' ⊢
    convert he' using 1
    ext v
    simp

/-- Upper bound criterion for `erdosRogersNumber F G n`: if there exists a $G$-free $r$-graph $H$
on `Fin n` whose every `w`-vertex subset (`w ≥ 1`) embeds $F$, then
`erdosRogersNumber F G n < w` (and in particular `erdosRogersNumber F G n ≤ w`). -/
theorem erdosRogersNumber_lt_of_exists {r : ℕ} {U_F U_G : Type*}
    (F : UniformHypergraph r U_F) (G : UniformHypergraph r U_G) {n w : ℕ} (hw : 0 < w)
    (hH : ∃ H : UniformHypergraph r (Fin n),
      ¬ G.Embeds H ∧ ∀ W : Finset (Fin n), #W = w → F.Embeds (H.restrict W)) :
    erdosRogersNumber F G n < w := by
  classical
  rw [erdosRogersNumber_def]
  set S : Set ℕ := {m : ℕ | m ≤ n ∧ ∀ H : UniformHypergraph r (Fin n),
    ¬ G.Embeds H → ∃ W : Finset (Fin n), #W = m ∧ ¬ F.Embeds (H.restrict W)}
  by_cases hne : S.Nonempty
  · obtain ⟨H, hGfree, hW⟩ := hH
    have hlt : ∀ m ∈ S, m < w := fun m hm ↦ by
      by_contra hle
      push Not at hle
      obtain ⟨W, hWcard, hWfree⟩ := hm.2 H hGfree
      obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq (hle.trans_eq hWcard.symm)
      exact hWfree (embeds_restrict_of_subset hW'sub (hW W' hW'card))
    exact (csSup_le hne fun m hm ↦ Nat.le_sub_one_of_lt (hlt m hm)).trans_lt
      (Nat.sub_lt hw Nat.one_pos)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact hw

/-- Real-valued upper bound corollary of `erdosRogersNumber_lt_of_exists` valid for all `w : ℕ`. -/
theorem erdosRogersNumber_le_of_exists {r : ℕ} {U_F U_G : Type*}
    (F : UniformHypergraph r U_F) (G : UniformHypergraph r U_G) {n w : ℕ}
    (hH : ∃ H : UniformHypergraph r (Fin n),
      ¬ G.Embeds H ∧ ∀ W : Finset (Fin n), #W = w → F.Embeds (H.restrict W)) :
    erdosRogersNumber F G n ≤ w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · rcases hH with ⟨H, hGfree, hW⟩
    have hF0 : F.Embeds (H.restrict ∅) := hW ∅ rfl
    rw [erdosRogersNumber_def]
    have hS : {m : ℕ | m ≤ n ∧ ∀ H : UniformHypergraph r (Fin n),
        ¬ G.Embeds H → ∃ W : Finset (Fin n), #W = m ∧ ¬ F.Embeds (H.restrict W)} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
        not_forall, not_exists]
      intro _
      exact ⟨H, hGfree, fun W _ hnot ↦ hnot (embeds_restrict_of_subset (Finset.empty_subset W) hF0)⟩
    rw [hS, csSup_empty]
    exact le_rfl
  · exact (erdosRogersNumber_lt_of_exists F G hw hH).le

/-- Congruence of `UniformHypergraph.Embeds` under hypergraph isomorphisms. -/
theorem embeds_congr {r : ℕ} {U₁ U₂ V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {F₁ : UniformHypergraph r U₁} {F₂ : UniformHypergraph r U₂}
    {H₁ : UniformHypergraph r V₁} {H₂ : UniformHypergraph r V₂}
    (hF : F₁.IsIso F₂) (hH : H₁.IsIso H₂) :
    F₁.Embeds H₁ ↔ F₂.Embeds H₂ := by
  classical
  rcases isIso_iff.mp hF with ⟨φF⟩
  rcases isIso_iff.mp hH with ⟨φH⟩
  constructor <;> intro h <;> rcases embeds_iff.mp h with ⟨f, hfemb⟩ <;>
    rcases isEmbed_iff.mp hfemb with ⟨hfinj, hfhom⟩
  · refine embeds_iff.mpr ⟨fun u₂ ↦ φH (f (φF.symm u₂)), isEmbed_iff.mpr ⟨?_, ?_⟩⟩
    · exact φH.injective.comp (hfinj.comp φF.symm.injective)
    · rw [isHom_iff] at hfhom ⊢
      intro e he
      have he1 : e.map φF.symm.toEquiv.toEmbedding ∈ F₁.edges :=
        φF.symm.map_mem_edges_iff.mpr he
      have he2 := hfhom _ he1
      rw [Finset.map_eq_image, Finset.image_image] at he2
      have he4 := φH.map_mem_edges_iff.mpr he2
      rw [Finset.map_eq_image, Finset.image_image] at he4
      exact he4
  · refine embeds_iff.mpr ⟨fun u₁ ↦ φH.symm (f (φF u₁)), isEmbed_iff.mpr ⟨?_, ?_⟩⟩
    · exact φH.symm.injective.comp (hfinj.comp φF.injective)
    · rw [isHom_iff] at hfhom ⊢
      intro e he
      have he1 : e.map φF.toEquiv.toEmbedding ∈ F₂.edges := φF.map_mem_edges_iff.mpr he
      have he2 := hfhom _ he1
      rw [Finset.map_eq_image, Finset.image_image] at he2
      have he4 := φH.symm.map_mem_edges_iff.mpr he2
      rw [Finset.map_eq_image, Finset.image_image] at he4
      exact he4

/-- If `F₁` embeds into `F₂` and `G₂` embeds into `G₁`, then
`erdosRogersNumber F₁ G₁ n ≤ erdosRogersNumber F₂ G₂ n`.
In particular:
- taking a larger forbidden target `G₁ ⊆ G₂` cannot increase $f_{F, G}(n)$, and
- taking a larger avoided pattern `F₁ ⊆ F₂` cannot decrease $f_{F, G}(n)$. -/
theorem erdosRogersNumber_mono {r : ℕ} {U_F1 U_F2 U_G1 U_G2 : Type*}
    [DecidableEq U_F2] [DecidableEq U_G1]
    {F₁ : UniformHypergraph r U_F1} {F₂ : UniformHypergraph r U_F2}
    {G₁ : UniformHypergraph r U_G1} {G₂ : UniformHypergraph r U_G2}
    (hF : F₁.Embeds F₂) (hG : G₂.Embeds G₁) (n : ℕ) :
    erdosRogersNumber F₁ G₁ n ≤ erdosRogersNumber F₂ G₂ n := by
  classical
  set S₁ : Set ℕ := {m : ℕ | m ≤ n ∧ ∀ H : UniformHypergraph r (Fin n),
    ¬ G₁.Embeds H → ∃ W : Finset (Fin n), #W = m ∧ ¬ F₁.Embeds (H.restrict W)}
  set S₂ : Set ℕ := {m : ℕ | m ≤ n ∧ ∀ H : UniformHypergraph r (Fin n),
    ¬ G₂.Embeds H → ∃ W : Finset (Fin n), #W = m ∧ ¬ F₂.Embeds (H.restrict W)}
  by_cases hne : S₁.Nonempty
  · have hsub : S₁ ⊆ S₂ := fun m ⟨hm, hH⟩ ↦ ⟨hm, fun H hG2free ↦ by
      have hG1free : ¬ G₁.Embeds H := fun h1 ↦ hG2free (by
        rcases embeds_iff.mp hG with ⟨g, hg⟩
        rcases embeds_iff.mp h1 with ⟨f, hf⟩
        exact (hf.comp hg).embeds)
      obtain ⟨W, hWcard, hWfree⟩ := hH H hG1free
      refine ⟨W, hWcard, fun h2 ↦ hWfree ?_⟩
      rcases embeds_iff.mp hF with ⟨g, hg⟩
      rcases embeds_iff.mp h2 with ⟨f, hf⟩
      exact (hf.comp hg).embeds⟩
    exact csSup_le_csSup (erdosRogersSet_bddAbove F₂ G₂ n) hne hsub
  · have hempty : {m : ℕ | m ≤ n ∧ ∀ H : UniformHypergraph r (Fin n),
        ¬ G₁.Embeds H → ∃ W : Finset (Fin n), #W = m ∧ ¬ F₁.Embeds (H.restrict W)} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [erdosRogersNumber_def, hempty, csSup_empty]
    exact Nat.zero_le _

/-- Monotonicity of `erdosRogersNumber F G n` in `F`: if `F₁` embeds into `F₂`, then
`erdosRogersNumber F₁ G n ≤ erdosRogersNumber F₂ G n`. -/
theorem erdosRogersNumber_mono_left {r : ℕ} {U_F1 U_F2 U_G : Type*} [DecidableEq U_F2]
    {F₁ : UniformHypergraph r U_F1} {F₂ : UniformHypergraph r U_F2}
    (hF : F₁.Embeds F₂) (G : UniformHypergraph r U_G) (n : ℕ) :
    erdosRogersNumber F₁ G n ≤ erdosRogersNumber F₂ G n := by
  classical
  exact erdosRogersNumber_mono hF
    (isEmbed_iff.mpr ⟨Function.injective_id, isHom_id G⟩).embeds n

/-- Antitonicity of `erdosRogersNumber F G n` in `G`: if `G₁` embeds into `G₂`, then
`erdosRogersNumber F G₂ n ≤ erdosRogersNumber F G₁ n`. -/
theorem erdosRogersNumber_antitone_right {r : ℕ} {U_F U_G1 U_G2 : Type*} [DecidableEq U_G2]
    (F : UniformHypergraph r U_F)
    {G₁ : UniformHypergraph r U_G1} {G₂ : UniformHypergraph r U_G2}
    (hG : G₁.Embeds G₂) (n : ℕ) :
    erdosRogersNumber F G₂ n ≤ erdosRogersNumber F G₁ n := by
  classical
  exact erdosRogersNumber_mono
    (isEmbed_iff.mpr ⟨Function.injective_id, isHom_id F⟩).embeds hG n

/-- Congruence of `erdosRogersNumber F G n` under hypergraph isomorphisms in `F` and `G`. -/
theorem erdosRogersNumber_congr {r : ℕ} {U_F1 U_F2 U_G1 U_G2 : Type*}
    {F₁ : UniformHypergraph r U_F1} {F₂ : UniformHypergraph r U_F2}
    {G₁ : UniformHypergraph r U_G1} {G₂ : UniformHypergraph r U_G2}
    (hF : F₁.IsIso F₂) (hG : G₁.IsIso G₂) (n : ℕ) :
    erdosRogersNumber F₁ G₁ n = erdosRogersNumber F₂ G₂ n := by
  classical
  rcases isIso_iff.mp hF with ⟨φF⟩
  rcases isIso_iff.mp hG with ⟨φG⟩
  exact le_antisymm
    (erdosRogersNumber_mono φF.isInducedEmbed.isEmbed.embeds
      φG.symm.isInducedEmbed.isEmbed.embeds n)
    (erdosRogersNumber_mono φF.symm.isInducedEmbed.isEmbed.embeds
      φG.isInducedEmbed.isEmbed.embeds n)

/-- `F.Embeds (H.restrict W)` holds if and only if there is an embedding `f : U_F → V` of `F`
into `H` whose image lies in `W`. -/
theorem embeds_restrict_iff {r : ℕ} {U_F V : Type*} [DecidableEq V]
    {F : UniformHypergraph r U_F} {H : UniformHypergraph r V} {W : Finset V} :
    F.Embeds (H.restrict W) ↔ ∃ f : U_F → V, F.IsEmbed H f ∧ ∀ u, f u ∈ W := by
  constructor
  · intro h
    rcases embeds_iff.mp h with ⟨g, hgemb⟩
    rcases isEmbed_iff.mp hgemb with ⟨hginj, hghom⟩
    refine ⟨fun u ↦ (g u).1, isEmbed_iff.mpr ⟨fun u₁ u₂ heq ↦ hginj (Subtype.ext heq), ?_⟩,
      fun u ↦ (g u).2⟩
    rw [isHom_iff] at hghom ⊢
    intro e he
    have he' := (mem_edges_restrict_iff).mp (hghom e he)
    convert he' using 1
    ext x; simp
  · rintro ⟨f, hfemb, hfW⟩
    rcases isEmbed_iff.mp hfemb with ⟨hfinj, hfhom⟩
    refine embeds_iff.mpr ⟨fun u ↦ ⟨f u, hfW u⟩,
      isEmbed_iff.mpr ⟨fun u₁ u₂ heq ↦ hfinj (congrArg Subtype.val heq), ?_⟩⟩
    rw [isHom_iff] at hfhom ⊢
    intro e he
    rw [mem_edges_restrict_iff]
    convert hfhom e he using 1
    ext x; simp

/-- Every `G`-free hypergraph on `Fin n` admits a `erdosRogersNumber F G n`-vertex `F`-free
induced subhypergraph whenever `U_F` is nonempty. -/
theorem exists_card_eq_erdosRogersNumber {r : ℕ} {U_F U_G : Type*} [Nonempty U_F]
    {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G} {n : ℕ}
    {H : UniformHypergraph r (Fin n)} (hH : ¬ G.Embeds H) :
    ∃ W : Finset (Fin n), #W = erdosRogersNumber F G n ∧ ¬ F.Embeds (H.restrict W) := by
  classical
  let S : Set ℕ := {m : ℕ | m ≤ n ∧ ∀ H : UniformHypergraph r (Fin n),
    ¬ G.Embeds H → ∃ W : Finset (Fin n), #W = m ∧ ¬ F.Embeds (H.restrict W)}
  have h0 : 0 ∈ S := ⟨Nat.zero_le n, fun K _ ↦ ⟨∅, rfl, fun hF ↦ by
    rcases embeds_iff.mp hF with ⟨f, -⟩
    exact Finset.notMem_empty _ (f (Classical.arbitrary U_F)).2⟩⟩
  have hmem : erdosRogersNumber F G n ∈ S := by
    rw [erdosRogersNumber_def]
    exact Nat.sSup_mem ⟨0, h0⟩ (erdosRogersSet_bddAbove F G n)
  exact hmem.2 H hH

end ErdosRogers

/-! ### 2. Vertex blowups and iterated $F$-blowups -/

section Blowup

/-- Canonical projection from `{x : V // x ≠ v} ⊕ W` to `V` collapsing the clone fiber `W` to
`v`. -/
def blowupProj {V W : Type*} (v : V) : ({x : V // x ≠ v} ⊕ W) → V
  | Sum.inl x => x.1
  | Sum.inr _ => v

@[simp]
theorem blowupProj_inl {V W : Type*} (v : V) (x : {x : V // x ≠ v}) :
    blowupProj (W := W) v (Sum.inl x) = x.1 := by rfl

@[simp]
theorem blowupProj_inr {V W : Type*} (v : V) (w : W) :
    blowupProj (W := W) v (Sum.inr w) = v := by rfl

/-- Replace vertex `v` in `H : UniformHypergraph r V` by a fiber `W` (no edges inside `W`).
For `W = Fin t` with `t ≥ 1`, this is $H(v, t)$, obtained by adding `t - 1` copies of `v`. -/
noncomputable def cloneVertex {r : ℕ} {V : Type*} (H : UniformHypergraph r V) (v : V)
    (W : Type*) [Fintype W] : UniformHypergraph r ({x : V // x ≠ v} ⊕ W) where
  edges := by
    classical
    exact ((H.edges.filter (v ∉ ·)).image fun e ↦
        (e.subtype (· ≠ v)).map Function.Embedding.inl) ∪
      (((H.edges.filter (v ∈ ·)) ×ˢ (Finset.univ : Finset W)).image fun p ↦
        insert (Sum.inr p.2) ((p.1.subtype (· ≠ v)).map Function.Embedding.inl))
  edge_card e he := by
    classical
    rcases Finset.mem_union.mp he with he1 | he2
    · rcases Finset.mem_image.mp he1 with ⟨e₀, he₀, rfl⟩
      rcases Finset.mem_filter.mp he₀ with ⟨he₀H, hv⟩
      rw [Finset.card_map, Finset.card_subtype]
      have hfilt : e₀.filter (· ≠ v) = e₀ :=
        Finset.filter_true_of_mem fun x hx hxv ↦ hv (hxv ▸ hx)
      rw [hfilt]
      exact H.edge_card e₀ he₀H
    · rcases Finset.mem_image.mp he2 with ⟨⟨e₀, w⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨he₀, -⟩
      rcases Finset.mem_filter.mp he₀ with ⟨he₀H, hv⟩
      have hnot : Sum.inr w ∉ (e₀.subtype (· ≠ v)).map Function.Embedding.inl := by
        simp
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.card_subtype]
      have hfilt : e₀.filter (· ≠ v) = e₀.erase v := by
        ext x; simp [Finset.mem_erase, and_comm]
      rw [hfilt, Finset.card_erase_of_mem hv, H.edge_card e₀ he₀H]
      have hr : 1 ≤ r := by
        have := H.edge_card e₀ he₀H
        have hpos : 0 < #e₀ := Finset.card_pos.mpr ⟨v, hv⟩
        omega
      omega

private lemma mem_edges_cloneVertex_aux {r : ℕ} {V W : Type*} [Fintype W]
    {H : UniformHypergraph r V} {v : V} {e : Finset ({x : V // x ≠ v} ⊕ W)} :
    e ∈ (cloneVertex H v W).edges ↔
      #e = r ∧ (by classical exact e.image (blowupProj v)) ∈ H.edges := by
  classical
  constructor
  · intro he
    have hcard : #e = r := (cloneVertex H v W).edge_card e he
    refine ⟨hcard, ?_⟩
    rcases Finset.mem_union.mp he with he1 | he2
    · rcases Finset.mem_image.mp he1 with ⟨e₀, he₀, rfl⟩
      rcases Finset.mem_filter.mp he₀ with ⟨he₀H, hv⟩
      have himg : ((e₀.subtype (· ≠ v)).map (Function.Embedding.inl (β := W))).image
          (blowupProj (W := W) v) = e₀ := by
        ext x
        simp only [Finset.mem_image, Finset.mem_map, Finset.mem_subtype,
          Function.Embedding.inl_apply, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨y, _, hy, rfl⟩, rfl⟩; exact hy
        · intro hx
          have hxv : x ≠ v := fun h ↦ hv (h ▸ hx)
          exact ⟨Sum.inl ⟨x, hxv⟩, ⟨x, hxv, hx, rfl⟩, rfl⟩
      rwa [himg]
    · rcases Finset.mem_image.mp he2 with ⟨⟨e₀, w⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨he₀, -⟩
      rcases Finset.mem_filter.mp he₀ with ⟨he₀H, hv⟩
      have himg : (insert (Sum.inr w : {x : V // x ≠ v} ⊕ W)
          ((e₀.subtype (· ≠ v)).map (Function.Embedding.inl (β := W)))).image
          (blowupProj (W := W) v) = e₀ := by
        ext x
        simp only [Finset.image_insert, blowupProj_inr, Finset.mem_insert, Finset.mem_image,
          Finset.mem_map, Finset.mem_subtype, Function.Embedding.inl_apply, Subtype.exists]
        constructor
        · rintro (rfl | ⟨_, ⟨y, _, hy, rfl⟩, rfl⟩)
          · exact hv
          · exact hy
        · intro hx
          by_cases hxv : x = v
          · exact Or.inl hxv
          · exact Or.inr ⟨Sum.inl ⟨x, hxv⟩, ⟨x, hxv, hx, rfl⟩, rfl⟩
      rwa [himg]
  · rintro ⟨hcard, himg⟩
    set e₀ : Finset V := e.image (blowupProj v)
    have hinj : Set.InjOn (blowupProj (W := W) v) e := by
      rw [← Finset.card_image_iff, H.edge_card e₀ himg, hcard]
    by_cases hv : v ∈ e₀
    · obtain ⟨z₀, hz₀e, hz₀v⟩ := Finset.mem_image.mp hv
      rcases z₀ with x₀ | w₀
      · exact False.elim (x₀.2 hz₀v)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(e₀, w₀), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨himg, hv⟩,
            Finset.mem_univ _⟩, ?_⟩)
        symm
        ext z
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_subtype,
          Function.Embedding.inl_apply, Subtype.exists]
        constructor
        · intro hz
          rcases z with x | w
          · right
            refine ⟨x.1, x.2, Finset.mem_image_of_mem _ hz, rfl⟩
          · left
            have hw : w = w₀ := by
              have := hinj hz hz₀e (by simp)
              injection this
            rw [hw]
        · rintro (rfl | ⟨y, hyne, hy, rfl⟩)
          · exact hz₀e
          · obtain ⟨z', hz'e, hz'v⟩ := Finset.mem_image.mp hy
            rcases z' with x' | w'
            · simp only [blowupProj_inl] at hz'v
              have : (⟨y, hyne⟩ : {x : V // x ≠ v}) = x' := Subtype.ext hz'v.symm
              rwa [this]
            · simp only [blowupProj_inr] at hz'v
              exact False.elim (hyne hz'v.symm)
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨e₀, Finset.mem_filter.mpr ⟨himg, hv⟩, ?_⟩)
      symm
      ext z
      simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.inl_apply, Subtype.exists]
      constructor
      · intro hz
        rcases z with x | w
        · exact ⟨x.1, x.2, Finset.mem_image_of_mem _ hz, rfl⟩
        · exact False.elim (hv (Finset.mem_image.mpr ⟨Sum.inr w, hz, rfl⟩))
      · rintro ⟨y, hyne, hy, rfl⟩
        obtain ⟨z', hz'e, hz'v⟩ := Finset.mem_image.mp hy
        rcases z' with x' | w'
        · simp only [blowupProj_inl] at hz'v
          have : (⟨y, hyne⟩ : {x : V // x ≠ v}) = x' := Subtype.ext hz'v.symm
          rwa [this]
        · simp only [blowupProj_inr] at hz'v
          exact False.elim (hyne hz'v.symm)

/-- Edge membership characterization for `cloneVertex H v W`. -/
@[simp]
theorem mem_edges_cloneVertex_iff {r : ℕ} {V W : Type*} [DecidableEq V] [Fintype W]
    {H : UniformHypergraph r V} {v : V} {e : Finset ({x : V // x ≠ v} ⊕ W)} :
    e ∈ (cloneVertex H v W).edges ↔ #e = r ∧ e.image (blowupProj v) ∈ H.edges := by
  rw [mem_edges_cloneVertex_aux]
  convert Iff.rfl

/-- Vertex blowup $H(v, t)$ obtained by replacing vertex `v` of `H` with `t` independent copies
(`t - 1` added copies of `v` when `1 ≤ t`). -/
noncomputable def vertexBlowup {r : ℕ} {V : Type*} (H : UniformHypergraph r V) (v : V) (t : ℕ) :
    UniformHypergraph r ({x : V // x ≠ v} ⊕ Fin t) :=
  cloneVertex H v (Fin t)

/-- Definitional unfolding of `vertexBlowup H v t`. -/
theorem vertexBlowup_def {r : ℕ} {V : Type*} (H : UniformHypergraph r V) (v : V) (t : ℕ) :
    vertexBlowup H v t = cloneVertex H v (Fin t) := by rfl

/-- Vertex blowup with insertion of `F`: `H(v, F)`, obtained by replacing vertex `v` of `H`
with a copy of `F`. -/
noncomputable def blowupInsert {r : ℕ} {V U_F : Type*} [Fintype U_F]
    (H : UniformHypergraph r V) (v : V) (F : UniformHypergraph r U_F) :
    UniformHypergraph r ({x : V // x ≠ v} ⊕ U_F) where
  edges := by
    classical
    exact (cloneVertex H v U_F).edges ∪
      F.edges.map (Finset.mapEmbedding Function.Embedding.inr).toEmbedding
  edge_card e he := by
    classical
    rcases Finset.mem_union.mp he with he1 | he2
    · exact (cloneVertex H v U_F).edge_card e he1
    · rcases Finset.mem_map.mp he2 with ⟨e₀, he₀, rfl⟩
      simpa using F.edge_card e₀ he₀

private lemma mem_edges_blowupInsert_aux {r : ℕ} {V U_F : Type*} [Fintype U_F]
    {H : UniformHypergraph r V} {v : V} {F : UniformHypergraph r U_F}
    {e : Finset ({x : V // x ≠ v} ⊕ U_F)} :
    e ∈ (blowupInsert H v F).edges ↔
      (#e = r ∧ (by classical exact e.image (blowupProj v)) ∈ H.edges) ∨
        ∃ e₀ ∈ F.edges, e₀.map Function.Embedding.inr = e := by
  classical
  have h1 : e ∈ (blowupInsert H v F).edges ↔
      e ∈ (cloneVertex H v U_F).edges ∪
        F.edges.map (Finset.mapEmbedding Function.Embedding.inr).toEmbedding := Iff.rfl
  rw [h1, Finset.mem_union, mem_edges_cloneVertex_aux, Finset.mem_map]
  rfl

/-- Edge membership characterization for `blowupInsert H v F`. -/
@[simp]
theorem mem_edges_blowupInsert_iff {r : ℕ} {V U_F : Type*} [DecidableEq V] [Fintype U_F]
    {H : UniformHypergraph r V} {v : V} {F : UniformHypergraph r U_F}
    {e : Finset ({x : V // x ≠ v} ⊕ U_F)} :
    e ∈ (blowupInsert H v F).edges ↔
      (#e = r ∧ e.image (blowupProj v) ∈ H.edges) ∨
        ∃ e₀ ∈ F.edges, e₀.map Function.Embedding.inr = e := by
  rw [mem_edges_blowupInsert_aux]
  convert Iff.rfl

universe u v w

/-- Canonical inductive family of $F$-iterated blowups in the same universe as `U_F`:
- base case: `F`;
- inductive step: `H(v, F)` for a vertex `v` of `H`. -/
inductive IsCanonIteratedBlowup {r : ℕ} {U_F : Type u} [Fintype U_F]
    (F : UniformHypergraph r U_F) : ∀ {V : Type u}, UniformHypergraph r V → Prop
  | base : IsCanonIteratedBlowup F F
  | step {V : Type u} {H : UniformHypergraph r V} :
      IsCanonIteratedBlowup F H → (v : V) → IsCanonIteratedBlowup F (blowupInsert H v F)

/-- Every canonical $F$-iterated blowup has a finite vertex type. -/
theorem IsCanonIteratedBlowup.finite {r : ℕ} {U_F : Type u} [Fintype U_F]
    {F : UniformHypergraph r U_F} {V : Type u} {H : UniformHypergraph r V}
    (hH : IsCanonIteratedBlowup F H) : Finite V := by
  induction hH with
  | base => infer_instance
  | @step V H _ _ ih =>
    have : Finite V := ih
    infer_instance

/-- Every canonical $F$-iterated blowup has a nonempty vertex type whenever `U_F` is nonempty. -/
theorem IsCanonIteratedBlowup.nonempty {r : ℕ} {U_F : Type u} [Fintype U_F] [Nonempty U_F]
    {F : UniformHypergraph r U_F} {V : Type u} {H : UniformHypergraph r V}
    (hH : IsCanonIteratedBlowup F H) : Nonempty V := by
  cases hH with
  | base => infer_instance
  | step _ _ => exact ⟨Sum.inr (Classical.arbitrary U_F)⟩

/-- `G` is an $F$-iterated blowup (`IsIteratedBlowup F G`) if it is isomorphic to a member of
`IsCanonIteratedBlowup F`. -/
def IsIteratedBlowup {r : ℕ} {U_F : Type u} [Fintype U_F] {U_G : Type v}
    (F : UniformHypergraph r U_F) (G : UniformHypergraph r U_G) : Prop :=
  ∃ (V : Type u) (B : UniformHypergraph r V), IsCanonIteratedBlowup F B ∧ G.IsIso B

/-- Definitional unfolding of `IsIteratedBlowup`. -/
theorem isIteratedBlowup_def {r : ℕ} {U_F : Type u} [Fintype U_F] {U_G : Type v}
    (F : UniformHypergraph r U_F) (G : UniformHypergraph r U_G) :
    IsIteratedBlowup F G =
      ∃ (V : Type u) (B : UniformHypergraph r V), IsCanonIteratedBlowup F B ∧ G.IsIso B := by rfl

/-- `G` is a subgraph of an $F$-iterated blowup (`IsSubgraphOfIteratedBlowup F G`) if `G` embeds
into some $F$-iterated blowup. -/
def IsSubgraphOfIteratedBlowup {r : ℕ} {U_F : Type u} [Fintype U_F] {U_G : Type v}
    (F : UniformHypergraph r U_F) (G : UniformHypergraph r U_G) : Prop := by
  classical
  exact ∃ (V : Type u) (B : UniformHypergraph r V), IsCanonIteratedBlowup F B ∧ G.Embeds B

/-- Definitional unfolding of `IsSubgraphOfIteratedBlowup`. -/
theorem isSubgraphOfIteratedBlowup_def {r : ℕ} {U_F : Type u} [Fintype U_F] {U_G : Type v}
    (F : UniformHypergraph r U_F) (G : UniformHypergraph r U_G) :
    IsSubgraphOfIteratedBlowup F G = by
      classical
      exact ∃ (V : Type u) (B : UniformHypergraph r V),
        IsCanonIteratedBlowup F B ∧ G.Embeds B := by
  classical rfl

/-- Every `G` that embeds into an `IsIteratedBlowup F H` satisfies
`IsSubgraphOfIteratedBlowup F G`. -/
theorem isSubgraphOfIteratedBlowup_of_embeds {r : ℕ} {U_F : Type u} [Fintype U_F]
    {U_G : Type v} {W : Type w} [DecidableEq W]
    {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G} {H : UniformHypergraph r W}
    (hH : IsIteratedBlowup F H) (hGH : G.Embeds H) :
    IsSubgraphOfIteratedBlowup F G := by
  classical
  rcases hH with ⟨V, B, hB, hiso⟩
  refine ⟨V, B, hB, ?_⟩
  exact (embeds_congr (isIso_refl G) hiso).mp hGH

end Blowup

end Papers.arxiv_2504_03138


