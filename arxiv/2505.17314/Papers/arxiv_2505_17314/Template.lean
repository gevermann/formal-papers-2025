module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2505_17314.Defs

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Signed Hypergraph Products and Cayley Template Hypergraphs (Section 3)

Combinatorial proofs for Section 2 (`Observation 2.1`) and Section 3 (`Lemma 3.6`, `Lemma 3.7`,
`Corollary 3.8`, `Lemma 3.9`, `Lemma 3.10`, `Observation 3.11`, `Lemma 3.12`, `Lemma 3.13`,
`Observation 3.14`, and `Lemma 3.16`) of `arXiv:2505.17314` under standard Lean axioms:

- `obs_regularity_smaller_arities` (Observation 2.1): downward propagation of `(s, λ)`-regularity.
- `cliques_in_signedProduct_iff` (Lemma 3.7): exact characterization of `k`-cliques in
  `G ⊗_± T` under permutation of parts.
- `cliqueCount_signedProduct` (Corollary 3.8): `C_k(G') = k! * C_k(G) * C_k(T)`.
- `isRegular_signedProduct` (Lemma 3.9): `G ⊗_± T` is `(λ * |V(G)|)`-regular whenever `T^+` and
  `T^-` are `λ`-regular.
- `templateHypergraph` (§3.1): Cayley signed hypergraph over `(ℤ / hℤ)^{\binom{k}{h}}`, satisfying
  `card_vertices_templateHypergraph` (Observation 3.11), `isRegular_templateHypergraph`
  (Lemma 3.12), `no_negEdges_in_h_plus_one_clique_templateHypergraph` (Lemma 3.13),
  `zero_clique_templateHypergraph` (Observation 3.14), `isTemplate_templateHypergraph`
  (Lemma 3.10), and `cliqueCount_templateHypergraph` (Lemma 3.16).
- `bichromatic_product_properties` (Lemma 3.6): `G ⊗_± T` satisfies `(s, λ')`-regularity for all
  `1 ≤ s < h`, `k`-clique equivalence with `G`, and `|V(G')| = |V(T)| * |V(G)|`.
-/

public section

namespace Papers.arxiv_2505_17314

open Finset PaperLib

/-! ### 1. Observation 2.1: Downward Propagation of Regularity -/

/-- Observation 2.1 (`article.tex:227–229`): if `G` is an `(s, lam)`-regular `k`-partite
`h`-uniform hypergraph (`s < h ≤ k`), then for every `s' ≤ s` there exists `lam'` such that `G` is
`(s', lam')`-regular. -/
theorem obs_regularity_smaller_arities {h k n s s' lam : ℕ}
    {G : PartiteHypergraph h k (Fin n)} (hs' : s' ≤ s) (hs : s < h) (hk : h ≤ k)
    (hG : G.IsPartiteRegular s lam) :
    ∃ lam' : ℕ, G.IsPartiteRegular s' lam' :=
  ⟨_, (hG.mono_le hs' hs hk).2⟩

/-! ### 2. Lemma 3.7, Corollary 3.8, and Lemma 3.9: Properties of the Signed Product -/

private lemma exists_subset_pair_extend {α : Type*} {h k : ℕ} (hh : 2 ≤ h)
    (hk : h ≤ k) {S : Finset α} (hScard : S.card = k) {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) : ∃ e ⊆ S, e.card = h ∧ x ∈ e ∧ y ∈ e := by
  classical
  have hsub : ({x, y} : Finset α) ⊆ S := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx
    · rw [Finset.mem_singleton.mp hz']; exact hy
  have hrest : h - 2 ≤ (S \ {x, y}).card := by
    rw [Finset.card_sdiff_of_subset hsub, hScard, Finset.card_pair hne]; omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hrest
  have hdisj : Disjoint ({x, y} : Finset α) R :=
    Finset.disjoint_left.mpr fun z hz hR ↦ (Finset.mem_sdiff.mp (hRsub hR)).2 hz
  refine ⟨{x, y} ∪ R, Finset.union_subset hsub (hRsub.trans Finset.sdiff_subset), ?_,
    Finset.mem_union_left _ (Finset.mem_insert_self x _),
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne, hRcard]; omega

private lemma injective_of_card_image_univ {α : Type*} [DecidableEq α] {k : ℕ}
    {f : Fin k → α} (hc : (Finset.univ.image f).card = k) : Function.Injective f := by
  intro i j hEq
  by_contra hij
  have hsub : Finset.univ.image f ⊆ (Finset.univ.erase j).image f := fun y hy ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    by_cases hxj : x = j
    · subst hxj
      rw [← hEq]
      exact Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    · exact Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hxj, Finset.mem_univ x⟩)
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [hc, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at hle
  have hk_pos : 0 < k := Fin.pos i
  omega

private lemma template_clique_edges_pos {h k : ℕ} {β : Type*} [DecidableEq β]
    {T : SignedPartiteHypergraph h k β} (hT : T.IsTemplate) (hhk : h < k)
    {St : Finset (Fin k × β)}
    (hSt : UniformHypergraph.IsNClique T.unionHypergraph.toUniformHypergraph k St)
    {et : Finset (Fin k × β)} (het_sub : et ⊆ St) (het_card : et.card = h) :
    et ∈ T.posEdges := by
  have hunion : et ∈ T.posEdges ∪ T.negEdges := hSt.2 et het_sub het_card
  have hnot_neg : et ∉ T.negEdges := by
    have hrest : 1 ≤ (St \ et).card := by
      rw [Finset.card_sdiff_of_subset het_sub, hSt.1, het_card]; omega
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hrest
    have hdisj : Disjoint et R :=
      Finset.disjoint_left.mpr fun z hz hR ↦ (Finset.mem_sdiff.mp (hRsub hR)).2 hz
    let S1 := et ∪ R
    have hS1_sub : S1 ⊆ St := Finset.union_subset het_sub (hRsub.trans Finset.sdiff_subset)
    have hS1_card : S1.card = h + 1 := by
      rw [Finset.card_union_of_disjoint hdisj, het_card, hRcard]
    have hS1_clq : UniformHypergraph.IsNClique T.unionHypergraph.toUniformHypergraph (h + 1) S1 :=
      hSt.subset hS1_sub hS1_card
    exact hT.2.2 S1 hS1_clq et Finset.subset_union_left
  exact (Finset.mem_union.mp hunion).resolve_right hnot_neg

/-- Lemma 3.7 (`article.tex:303–309`): for `2 ≤ h < k`, a template hypergraph `T`, an `h`-uniform
hypergraph `G`, a permutation `π : Equiv.Perm (Fin k)`, `u : Fin k → V`, and `t : Fin k → Fin k × β`
such that the `k` product vertices `i ↦ ((t i).1, (u (π i), (t i).2))` are pairwise distinct:
`(1)` `u_1, ..., u_k` form a `k`-clique in `G` and `t_1, ..., t_k` form a `k`-clique in `T`
if and only if
`(2)` `(u_{π(1)}, t_1), ..., (u_{π(k)}, t_k)` form a `k`-clique in `signedProduct G T`. -/
theorem cliques_in_signedProduct_iff {h k : ℕ} {V β : Type*} [Fintype V] [DecidableEq V]
    [Fintype β] [DecidableEq β] (hh : 2 ≤ h) (hhk : h < k)
    (G : TauCeti.UniformHypergraph h V) (T : SignedPartiteHypergraph h k β) (hT : T.IsTemplate)
    (π : Equiv.Perm (Fin k)) (u : Fin k → V) (t : Fin k → Fin k × β)
    (hdist : Function.Injective (fun i : Fin k ↦ ((t i).1, (u (π i), (t i).2)))) :
    (UniformHypergraph.IsNClique G k (Finset.univ.image u) ∧
      UniformHypergraph.IsNClique T.unionHypergraph.toUniformHypergraph k (Finset.univ.image t)) ↔
    UniformHypergraph.IsNClique (signedProduct G T).toUniformHypergraph k
      (Finset.univ.image fun i : Fin k ↦ ((t i).1, (u (π i), (t i).2))) := by
  let f : Fin k → Fin k × (V × β) := fun i ↦ ((t i).1, (u (π i), (t i).2))
  let S' := Finset.univ.image f
  have hS'_card : S'.card = k := by
    rw [Finset.card_image_of_injective _ hdist, Finset.card_univ, Fintype.card_fin]
  constructor
  · rintro ⟨hG_clq, hT_clq⟩
    have ht_part : IsPartiteSubset (Finset.univ.image t) :=
      T.unionHypergraph.isPartiteSubset_of_isNClique hh hhk.le hT_clq
    have ht_inj : Function.Injective t := injective_of_card_image_univ hT_clq.1
    have htfst_inj : Function.Injective (fun i ↦ (t i).1) := fun i j h1 ↦
      ht_inj (ht_part (t i) (Finset.mem_image_of_mem t (Finset.mem_univ i))
        (t j) (Finset.mem_image_of_mem t (Finset.mem_univ j)) h1)
    refine ⟨hS'_card, fun e' he'S he'h ↦ ?_⟩
    let I := Finset.univ.filter fun i : Fin k ↦ f i ∈ e'
    have hI_im : I.image f = e' := by
      ext p
      simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hfi, hEq⟩ ↦ hEq ▸ hfi, fun hp ↦
        let ⟨i, _, hfi⟩ := Finset.mem_image.mp (he'S hp)
        ⟨i, by rw [show f i = p from hfi]; exact hp, hfi⟩⟩
    have hI_card : I.card = h := by
      rw [← Finset.card_image_of_injective I hdist, hI_im, he'h]
    have hS'_part : IsPartiteSubset S' := fun p₁ hp₁ p₂ hp₂ h1 ↦ by
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hp₂
      rw [htfst_inj h1]
    refine mem_signedProduct_edges_iff.mpr ⟨he'h, hS'_part.subset he'S, Or.inl ⟨?_, ?_⟩⟩
    · have himT : e'.image (fun p ↦ (p.1, p.2.2)) = I.image t := by
        rw [← hI_im, Finset.image_image]; rfl
      rw [himT]
      exact template_clique_edges_pos hT hhk hT_clq
        (Finset.image_subset_image (Finset.subset_univ I))
        (by rw [Finset.card_image_of_injective I ht_inj, hI_card])
    · have himG : e'.image (fun p ↦ p.2.1) = (I.image π).image u := by
        rw [← hI_im, Finset.image_image, Finset.image_image]; rfl
      rw [himG]
      have hu_inj' : Function.Injective u := injective_of_card_image_univ hG_clq.1
      refine hG_clq.2 _ (Finset.image_subset_image (Finset.subset_univ _)) ?_
      rw [Finset.card_image_of_injective _ hu_inj',
        Finset.card_image_of_injective _ π.injective, hI_card]
  · intro hS'_clq
    have hS'_part : IsPartiteSubset S' :=
      (signedProduct G T).isPartiteSubset_of_isNClique hh hhk.le hS'_clq
    have htfst_inj : Function.Injective (fun i ↦ (t i).1) := fun i j h1 ↦
      hdist (hS'_part (f i) (Finset.mem_image_of_mem f (Finset.mem_univ i))
        (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j)) h1)
    have ht_inj : Function.Injective t := fun i j hEq ↦ htfst_inj (congrArg Prod.fst hEq)
    have hT_clq : UniformHypergraph.IsNClique T.unionHypergraph.toUniformHypergraph k
        (Finset.univ.image t) := by
      refine ⟨by rw [Finset.card_image_of_injective _ ht_inj, Finset.card_univ, Fintype.card_fin],
        fun et het_sub het_card ↦ ?_⟩
      let I := Finset.univ.filter fun i : Fin k ↦ t i ∈ et
      have hI_im : I.image t = et := by
        ext q
        simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hti, hEq⟩ ↦ hEq ▸ hti, fun hq ↦
          let ⟨i, _, hti⟩ := Finset.mem_image.mp (het_sub hq); ⟨i, hti ▸ hq, hti⟩⟩
      have hI_card : I.card = h := by
        rw [← Finset.card_image_of_injective I ht_inj, hI_im, het_card]
      have he'_mem : I.image f ∈ (signedProduct G T).edges :=
        hS'_clq.2 (I.image f) (Finset.image_subset_image (Finset.subset_univ I))
          (by rw [Finset.card_image_of_injective I hdist, hI_card])
      have himT : (I.image f).image (fun p ↦ (p.1, p.2.2)) = et := by
        rw [Finset.image_image, ← hI_im]; rfl
      rcases (mem_signedProduct_edges_iff.mp he'_mem).2.2 with ⟨hpos, _⟩ | ⟨hneg, _⟩
      · exact Finset.mem_union_left _ (himT ▸ hpos)
      · exact Finset.mem_union_right _ (himT ▸ hneg)
    have hI_inG : ∀ I : Finset (Fin k), I.card = h → I.image (u ∘ π) ∈ G.edges := by
      intro I hI_card
      have he'_mem : I.image f ∈ (signedProduct G T).edges :=
        hS'_clq.2 (I.image f) (Finset.image_subset_image (Finset.subset_univ I))
          (by rw [Finset.card_image_of_injective I hdist, hI_card])
      have himT : (I.image f).image (fun p ↦ (p.1, p.2.2)) = I.image t := by
        rw [Finset.image_image]; rfl
      have himG : (I.image f).image (fun p ↦ p.2.1) = I.image (u ∘ π) := by
        rw [Finset.image_image]; rfl
      have hpos_only : I.image t ∉ T.negEdges := fun hneg ↦ by
        have hpos := template_clique_edges_pos hT hhk hT_clq
          (Finset.image_subset_image (Finset.subset_univ I))
          (by rw [Finset.card_image_of_injective I ht_inj, hI_card])
        exact Finset.disjoint_left.mp T.disjoint_edges hpos hneg
      rcases (mem_signedProduct_edges_iff.mp he'_mem).2.2 with ⟨_, hinG⟩ | ⟨hneg, _⟩
      · exact himG ▸ hinG
      · exact absurd (himT ▸ hneg) hpos_only
    have huπ_inj : Function.Injective (u ∘ π) := by
      intro i j hEq
      by_contra hij
      obtain ⟨I, _, hI_card, hiI, hjI⟩ := exists_subset_pair_extend hh hhk.le
        (by simp : (Finset.univ : Finset (Fin k)).card = k) (Finset.mem_univ i)
        (Finset.mem_univ j) hij
      have hcard_eq : (I.image (u ∘ π)).card = h := G.edge_card _ (hI_inG I hI_card)
      have hsub_er : I.image (u ∘ π) ⊆ (I.erase j).image (u ∘ π) := fun v hv ↦ by
        obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp hv
        by_cases hxj : x = j
        · subst hxj
          exact hEq ▸ Finset.mem_image_of_mem (u ∘ π) (Finset.mem_erase.mpr ⟨hij, hiI⟩)
        · exact Finset.mem_image_of_mem (u ∘ π) (Finset.mem_erase.mpr ⟨hxj, hxI⟩)
      have hlt : (I.image (u ∘ π)).card < h :=
        calc (I.image (u ∘ π)).card ≤ ((I.erase j).image (u ∘ π)).card :=
              Finset.card_le_card hsub_er
          _ ≤ (I.erase j).card := Finset.card_image_le
          _ < h := by rw [Finset.card_erase_of_mem hjI, hI_card]; omega
      omega
    have hu_inj : Function.Injective u := fun a b hEq ↦ by
      have h1 : (u ∘ π) (π.symm a) = (u ∘ π) (π.symm b) := by simpa using hEq
      exact π.symm.injective (huπ_inj h1)
    have hU_eq : Finset.univ.image (u ∘ π) = Finset.univ.image u := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hEq⟩ ↦ ⟨π i, hEq⟩, fun ⟨j, hEq⟩ ↦ ⟨π.symm j, by simpa using hEq⟩⟩
    refine ⟨⟨by rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin],
      fun e heU heh ↦ ?_⟩, hT_clq⟩
    rw [← hU_eq] at heU
    let I := Finset.univ.filter fun i : Fin k ↦ (u ∘ π) i ∈ e
    have hI_im : I.image (u ∘ π) = e := by
      ext v
      simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun hv ↦
        let ⟨i, _, hi⟩ := Finset.mem_image.mp (heU hv); ⟨i, hi ▸ hv, hi⟩⟩
    have hI_card : I.card = h := by
      rw [← Finset.card_image_of_injective I huπ_inj, hI_im, heh]
    exact hI_im ▸ hI_inG I hI_card

/-- Corollary 3.8 (`article.tex:330–333`): for `2 ≤ h < k` and any `(h, k)`-template `T`,
`C_k(G ⊗_± T) = k! * C_k(G) * C_k(T)`. -/
theorem cliqueCount_signedProduct {h k : ℕ} {V β : Type*} [Fintype V] [DecidableEq V]
    [Fintype β] [DecidableEq β] (hh : 2 ≤ h) (hhk : h < k)
    (G : TauCeti.UniformHypergraph h V) (T : SignedPartiteHypergraph h k β) (hT : T.IsTemplate) :
    UniformHypergraph.cliqueCount (signedProduct G T).toUniformHypergraph k =
      Nat.factorial k * UniformHypergraph.cliqueCount G k *
        UniformHypergraph.cliqueCount T.unionHypergraph.toUniformHypergraph k := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let clqG := @Finset.filter (Finset V) (UniformHypergraph.IsNClique G k) (Classical.decPred _)
    Finset.univ
  let clqT := @Finset.filter (Finset (Fin k × β))
    (UniformHypergraph.IsNClique T.unionHypergraph.toUniformHypergraph k) (Classical.decPred _)
    Finset.univ
  let clqP := @Finset.filter (Finset (Fin k × (V × β)))
    (UniformHypergraph.IsNClique (signedProduct G T).toUniformHypergraph k) (Classical.decPred _)
    Finset.univ
  rw [UniformHypergraph.cliqueCount_eq_card_filter, UniformHypergraph.cliqueCount_eq_card_filter,
    UniformHypergraph.cliqueCount_eq_card_filter]
  change clqP.card = Nat.factorial k * clqG.card * clqT.card
  let triples : Finset (Equiv.Perm (Fin k) × Finset V × Finset (Fin k × β)) :=
    Finset.univ ×ˢ (clqG ×ˢ clqT)
  have htriples_card : triples.card = Nat.factorial k * clqG.card * clqT.card := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, Nat.mul_assoc]
  rw [← htriples_card]
  symm
  refine Finset.card_bij (fun (p : Equiv.Perm (Fin k) × Finset V × Finset (Fin k × β))
      (hp : p ∈ triples) ↦ ?_) ?_ ?_ ?_
  · have hU_card : p.2.1.card = k :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (Finset.mem_product.mp
        (Finset.mem_product.mp hp).2).1).2.1
    have hSt_clq := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (Finset.mem_product.mp
      (Finset.mem_product.mp hp).2).2).2
    have hSt_part : IsPartiteSubset p.2.2 :=
      T.unionHypergraph.isPartiteSubset_of_isNClique hh hhk.le hSt_clq
    have hSt_surj : ∀ i : Fin k, ∃ b : β, (i, b) ∈ p.2.2 := fun i ↦ by
      have himg : p.2.2.image Prod.fst = Finset.univ :=
        Finset.eq_univ_of_card _
          ((hSt_part.card_image_fst.trans hSt_clq.1).trans (Fintype.card_fin k).symm)
      obtain ⟨q, hq, hq1⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ i)
      exact ⟨q.2, by rwa [← q.eta, hq1] at hq⟩
    let uFn : Fin k → V := fun i ↦
      eV.symm ((p.2.1.map eV.toEmbedding).orderEmbOfFin
        ((Finset.card_map eV.toEmbedding).trans hU_card) i)
    let tFn : Fin k → Fin k × β := fun i ↦ (i, (hSt_surj i).choose)
    exact Finset.univ.image fun i : Fin k ↦ ((tFn i).1, (uFn (p.1 i), (tFn i).2))
  · intro p hp
    rcases p with ⟨π, U, St⟩
    have hU_clq := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (Finset.mem_product.mp
      (Finset.mem_product.mp hp).2).1).2
    have hSt_clq := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (Finset.mem_product.mp
      (Finset.mem_product.mp hp).2).2).2
    have hSt_part : IsPartiteSubset St :=
      T.unionHypergraph.isPartiteSubset_of_isNClique hh hhk.le hSt_clq
    have hSt_surj : ∀ i : Fin k, ∃ b : β, (i, b) ∈ St := fun i ↦ by
      have himg : St.image Prod.fst = Finset.univ :=
        Finset.eq_univ_of_card _
          ((hSt_part.card_image_fst.trans hSt_clq.1).trans (Fintype.card_fin k).symm)
      obtain ⟨q, hq, hq1⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ i)
      exact ⟨q.2, by rwa [← q.eta, hq1] at hq⟩
    let uFn : Fin k → V := fun i ↦
      eV.symm ((U.map eV.toEmbedding).orderEmbOfFin
        ((Finset.card_map eV.toEmbedding).trans hU_clq.1) i)
    let tFn : Fin k → Fin k × β := fun i ↦ (i, (hSt_surj i).choose)
    have hdist : Function.Injective (fun i : Fin k ↦ ((tFn i).1, (uFn (π i), (tFn i).2))) :=
      fun i j hEq ↦ congrArg Prod.fst hEq
    have hu_im : Finset.univ.image uFn = U := by
      ext v
      simp only [uFn, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        have hm := Finset.orderEmbOfFin_mem (U.map eV.toEmbedding)
          ((Finset.card_map eV.toEmbedding).trans hU_clq.1) i
        obtain ⟨w, hw, hwEq⟩ := Finset.mem_map.mp hm
        have : eV.symm ((U.map eV.toEmbedding).orderEmbOfFin
            ((Finset.card_map eV.toEmbedding).trans hU_clq.1) i) = w := by
          rw [← hwEq]; exact eV.symm_apply_apply w
        exact this ▸ hw
      · intro hv
        have hm : eV v ∈ U.map eV.toEmbedding := Finset.mem_map_of_mem eV.toEmbedding hv
        have hrange : (U.map eV.toEmbedding : Set (Fin (Fintype.card V))) =
            Set.range ((U.map eV.toEmbedding).orderEmbOfFin
              ((Finset.card_map eV.toEmbedding).trans hU_clq.1)) :=
          (Finset.range_orderEmbOfFin _ _).symm
        obtain ⟨i, hi⟩ := hrange ▸ (Finset.mem_coe.mpr hm)
        exact ⟨i, by rw [hi, eV.symm_apply_apply]⟩
    have ht_im : Finset.univ.image tFn = St := by
      ext q
      simp only [tFn, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hEq⟩ ↦ hEq ▸ (hSt_surj i).choose_spec,
        fun hq ↦ ⟨q.1, hSt_part (q.1, (hSt_surj q.1).choose) (hSt_surj q.1).choose_spec q hq rfl⟩⟩
    have hP_clq := (cliques_in_signedProduct_iff hh hhk G T hT π uFn tFn hdist).mp
      ⟨hu_im ▸ hU_clq, ht_im ▸ hSt_clq⟩
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hP_clq⟩
  · rintro ⟨π₁, U₁, St₁⟩ hp₁ ⟨π₂, U₂, St₂⟩ hp₂ hEq
    dsimp only at hEq
    have hU₁ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (Finset.mem_product.mp
      (Finset.mem_product.mp hp₁).2).1).2
    have hSt₁ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (Finset.mem_product.mp
      (Finset.mem_product.mp hp₁).2).2).2
    have hU₂ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (Finset.mem_product.mp
      (Finset.mem_product.mp hp₂).2).1).2
    have hSt₂ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (Finset.mem_product.mp
      (Finset.mem_product.mp hp₂).2).2).2
    have hSt₁_part := T.unionHypergraph.isPartiteSubset_of_isNClique hh hhk.le hSt₁
    have hSt₂_part := T.unionHypergraph.isPartiteSubset_of_isNClique hh hhk.le hSt₂
    have hSt₁_surj : ∀ i : Fin k, ∃ b : β, (i, b) ∈ St₁ := fun i ↦ by
      have himg : St₁.image Prod.fst = Finset.univ :=
        Finset.eq_univ_of_card _
          ((hSt₁_part.card_image_fst.trans hSt₁.1).trans (Fintype.card_fin k).symm)
      obtain ⟨q, hq, hq1⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ i)
      exact ⟨q.2, by rwa [← q.eta, hq1] at hq⟩
    have hSt₂_surj : ∀ i : Fin k, ∃ b : β, (i, b) ∈ St₂ := fun i ↦ by
      have himg : St₂.image Prod.fst = Finset.univ :=
        Finset.eq_univ_of_card _
          ((hSt₂_part.card_image_fst.trans hSt₂.1).trans (Fintype.card_fin k).symm)
      obtain ⟨q, hq, hq1⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ i)
      exact ⟨q.2, by rwa [← q.eta, hq1] at hq⟩
    let emb₁ := (U₁.map eV.toEmbedding).orderEmbOfFin
      ((Finset.card_map eV.toEmbedding).trans hU₁.1)
    let emb₂ := (U₂.map eV.toEmbedding).orderEmbOfFin
      ((Finset.card_map eV.toEmbedding).trans hU₂.1)
    have hpair_eq : ∀ i : Fin k,
        eV.symm (emb₁ (π₁ i)) = eV.symm (emb₂ (π₂ i)) ∧
        (hSt₁_surj i).choose = (hSt₂_surj i).choose := fun i ↦ by
      have hmem : (i, (eV.symm (emb₁ (π₁ i)), (hSt₁_surj i).choose)) ∈
          Finset.univ.image (fun j : Fin k ↦
            (j, (eV.symm (emb₂ (π₂ j)), (hSt₂_surj j).choose))) := by
        rw [← hEq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have hij : j = i := congrArg Prod.fst hj
      subst hij
      exact ⟨(congrArg (fun p ↦ p.2.1) hj).symm, (congrArg (fun p ↦ p.2.2) hj).symm⟩
    have hSt_eq : St₁ = St₂ := by
      ext q
      refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
      · have hqEq := hSt₁_part (q.1, (hSt₁_surj q.1).choose) (hSt₁_surj q.1).choose_spec q hq rfl
        rw [← hqEq, (hpair_eq q.1).2]
        exact (hSt₂_surj q.1).choose_spec
      · have hqEq := hSt₂_part (q.1, (hSt₂_surj q.1).choose) (hSt₂_surj q.1).choose_spec q hq rfl
        rw [← hqEq, ← (hpair_eq q.1).2]
        exact (hSt₁_surj q.1).choose_spec
    have hU_eq : U₁ = U₂ := by
      have himG := congrArg (Finset.image fun p : Fin k × (V × β) ↦ p.2.1) hEq
      have hL : (Finset.univ.image fun i : Fin k ↦
          (i, (eV.symm (emb₁ (π₁ i)), (hSt₁_surj i).choose))).image (fun p ↦ p.2.1) = U₁ := by
        rw [Finset.image_image]
        ext v
        simp only [Function.comp_apply, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          obtain ⟨w, hw, hwEq⟩ := Finset.mem_map.mp (Finset.orderEmbOfFin_mem
            (U₁.map eV.toEmbedding) ((Finset.card_map eV.toEmbedding).trans hU₁.1) (π₁ i))
          have : eV.symm (emb₁ (π₁ i)) = w := by dsimp only [emb₁]; rw [← hwEq]; simp
          exact this ▸ hw
        · intro hv
          have hrange : (U₁.map eV.toEmbedding : Set _) = Set.range emb₁ :=
            (Finset.range_orderEmbOfFin (U₁.map eV.toEmbedding)
              ((Finset.card_map eV.toEmbedding).trans hU₁.1)).symm
          obtain ⟨j, hj⟩ := hrange ▸ Finset.mem_coe.mpr (Finset.mem_map_of_mem eV.toEmbedding hv)
          refine ⟨π₁.symm j, ?_⟩
          rw [Equiv.apply_symm_apply, show emb₁ j = eV v from hj, eV.symm_apply_apply]
      have hR : (Finset.univ.image fun i : Fin k ↦
          (i, (eV.symm (emb₂ (π₂ i)), (hSt₂_surj i).choose))).image (fun p ↦ p.2.1) = U₂ := by
        rw [Finset.image_image]
        ext v
        simp only [Function.comp_apply, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          obtain ⟨w, hw, hwEq⟩ := Finset.mem_map.mp (Finset.orderEmbOfFin_mem
            (U₂.map eV.toEmbedding) ((Finset.card_map eV.toEmbedding).trans hU₂.1) (π₂ i))
          have : eV.symm (emb₂ (π₂ i)) = w := by dsimp only [emb₂]; rw [← hwEq]; simp
          exact this ▸ hw
        · intro hv
          have hrange : (U₂.map eV.toEmbedding : Set _) = Set.range emb₂ :=
            (Finset.range_orderEmbOfFin (U₂.map eV.toEmbedding)
              ((Finset.card_map eV.toEmbedding).trans hU₂.1)).symm
          obtain ⟨j, hj⟩ := hrange ▸ Finset.mem_coe.mpr (Finset.mem_map_of_mem eV.toEmbedding hv)
          refine ⟨π₂.symm j, ?_⟩
          rw [Equiv.apply_symm_apply, show emb₂ j = eV v from hj, eV.symm_apply_apply]
      rwa [hL, hR] at himG
    subst hU_eq hSt_eq
    have hπ_eq : π₁ = π₂ :=
      Equiv.ext fun i ↦ emb₁.injective (eV.symm.injective (hpair_eq i).1)
    subst hπ_eq
    rfl
  · intro S' hS'
    have hS'_clq := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hS').2
    have hS'_part := (signedProduct G T).isPartiteSubset_of_isNClique hh hhk.le hS'_clq
    have hS'_surj : ∀ i : Fin k, ∃ vb : V × β, (i, vb) ∈ S' := fun i ↦ by
      have himg : S'.image Prod.fst = Finset.univ :=
        Finset.eq_univ_of_card _
          ((hS'_part.card_image_fst.trans hS'_clq.1).trans (Fintype.card_fin k).symm)
      obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ i)
      exact ⟨p.2, by rwa [← p.eta, hp1] at hp⟩
    let uRaw : Fin k → V := fun i ↦ (hS'_surj i).choose.1
    let tFn : Fin k → Fin k × β := fun i ↦ (i, (hS'_surj i).choose.2)
    have hS'_eq_raw : S' = Finset.univ.image fun i : Fin k ↦
        ((tFn i).1, (uRaw ((Equiv.refl (Fin k)) i), (tFn i).2)) := by
      ext p
      simp only [tFn, uRaw, Equiv.refl_apply, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hp ↦ ⟨p.1, hS'_part _ (hS'_surj p.1).choose_spec p hp rfl⟩,
        fun ⟨i, hEq⟩ ↦ hEq ▸ (hS'_surj i).choose_spec⟩
    have hdist_raw : Function.Injective (fun i : Fin k ↦
        ((tFn i).1, (uRaw ((Equiv.refl (Fin k)) i), (tFn i).2))) :=
      fun _ _ hEq ↦ congrArg Prod.fst hEq
    obtain ⟨hU_clq, hT_clq⟩ := (cliques_in_signedProduct_iff hh hhk G T hT (Equiv.refl (Fin k))
      uRaw tFn hdist_raw).mpr (hS'_eq_raw ▸ hS'_clq)
    let U := Finset.univ.image uRaw
    let St := Finset.univ.image tFn
    let emb := (U.map eV.toEmbedding).orderEmbOfFin
      ((Finset.card_map eV.toEmbedding).trans hU_clq.1)
    have hrange : (U.map eV.toEmbedding : Set _) = Set.range emb :=
      (Finset.range_orderEmbOfFin _ _).symm
    have hpick : ∀ i : Fin k, ∃ j : Fin k, emb j = eV (uRaw i) := fun i ↦ by
      have hm : eV (uRaw i) ∈ (U.map eV.toEmbedding : Set _) :=
        Finset.mem_coe.mpr (Finset.mem_map_of_mem eV.toEmbedding
          (Finset.mem_image_of_mem uRaw (Finset.mem_univ i)))
      rw [hrange] at hm
      exact hm
    let πf : Fin k → Fin k := fun i ↦ (hpick i).choose
    have huRaw_inj : Function.Injective uRaw := injective_of_card_image_univ hU_clq.1
    have hπ_inj : Function.Injective πf := fun i₁ i₂ hEq ↦ by
      have h1 := (hpick i₁).choose_spec
      have h2 := (hpick i₂).choose_spec
      dsimp only [πf] at hEq
      rw [hEq] at h1
      exact huRaw_inj (eV.injective (h1.symm.trans h2))
    let π : Equiv.Perm (Fin k) := Equiv.ofBijective πf (Finite.injective_iff_bijective.mp hπ_inj)
    have hmem_tr : (π, U, St) ∈ triples := Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr
        ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hU_clq⟩,
         (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hT_clq⟩⟩⟩
    refine ⟨(π, U, St), hmem_tr, ?_⟩
    dsimp only
    rw [hS'_eq_raw]
    refine Finset.image_congr fun i _ ↦ ?_
    have hu_eq : eV.symm (emb (π i)) = uRaw i := by
      have : emb (πf i) = eV (uRaw i) := (hpick i).choose_spec
      change eV.symm (emb (πf i)) = uRaw i
      rw [this, eV.symm_apply_apply]
    have hSt_part := T.unionHypergraph.isPartiteSubset_of_isNClique hh hhk.le hT_clq
    have hb_mem : (i, (hS'_surj i).choose.2) ∈ St :=
      Finset.mem_image_of_mem tFn (Finset.mem_univ i)
    refine Prod.ext rfl (Prod.ext hu_eq ?_)
    have hch : ∀ (hsurj : ∃ b : β, (i, b) ∈ St), hsurj.choose = (hS'_surj i).choose.2 :=
      fun hsurj ↦ congrArg Prod.snd (hSt_part _ hsurj.choose_spec _ hb_mem rfl)
    exact hch _

/-- Lemma 3.9 (`article.tex:334–347`): if `1 ≤ h ≤ k` and both `T^+` and `T^-` are `lam`-regular,
then `signedProduct G T` is `(lam * Fintype.card V)`-regular. -/
theorem isRegular_signedProduct {h k lam : ℕ} {V β : Type*} [Fintype V] [DecidableEq V]
    [Fintype β] [DecidableEq β] (hh : 1 ≤ h) (G : TauCeti.UniformHypergraph h V)
    (T : SignedPartiteHypergraph h k β)
    (hpos : T.posHypergraph.IsRegular lam) (hneg : T.negHypergraph.IsRegular lam) :
    (signedProduct G T).IsRegular (lam * Fintype.card V) := by
  intro S' hS'card hS'part
  let projT : Fin k × (V × β) → Fin k × β := fun p ↦ (p.1, p.2.2)
  let projG : Fin k × (V × β) → V := fun p ↦ p.2.1
  let St' := S'.image projT
  let U' := S'.image projG
  have hprojT_inj : Set.InjOn projT (S' : Set _) := fun p₁ hp₁ p₂ hp₂ hEq ↦
    hS'part p₁ hp₁ p₂ hp₂ (congrArg (fun q : Fin k × β ↦ q.1) hEq)
  have hSt'_card : St'.card = h - 1 := (Finset.card_image_of_injOn hprojT_inj).trans hS'card
  have hSt'_part : IsPartiteSubset St' := fun q₁ hq₁ q₂ hq₂ h1 ↦ by
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hq₂
    rw [hS'part p₁ hp₁ p₂ hp₂ h1]
  let posExt := T.posEdges.filter (St' ⊆ ·)
  let negExt := T.negEdges.filter (St' ⊆ ·)
  have hpos_card : posExt.card = lam := by
    simpa [TauCeti.UniformHypergraph.codegree_def, posExt] using hpos St' hSt'_card hSt'_part
  have hneg_card : negExt.card = lam := by
    simpa [TauCeti.UniformHypergraph.codegree_def, negExt] using hneg St' hSt'_card hSt'_part
  let vIn := (Finset.univ : Finset V).filter fun u ↦ insert u U' ∈ G.edges
  let vOut := (Finset.univ : Finset V).filter fun u ↦ insert u U' ∉ G.edges
  have hv_sum : vIn.card + vOut.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    have hun : vIn ∪ vOut = Finset.univ := by
      ext u; simp [vIn, vOut, em]
    rw [hun, Finset.card_univ]
  let candT_pos := (Finset.univ : Finset (Fin k × β)).filter fun t ↦
    t.1 ∉ S'.image Prod.fst ∧ insert t St' ∈ T.posEdges
  let candT_neg := (Finset.univ : Finset (Fin k × β)).filter fun t ↦
    t.1 ∉ S'.image Prod.fst ∧ insert t St' ∈ T.negEdges
  have hbij_ext : ∀ (E : Finset (Finset (Fin k × β))),
      (∀ e ∈ E, e.card = h ∧ IsPartiteSubset e) →
      ((Finset.univ : Finset (Fin k × β)).filter fun t ↦
        t.1 ∉ S'.image Prod.fst ∧ insert t St' ∈ E).card =
      (E.filter (St' ⊆ ·)).card := fun E hE ↦ by
    refine Finset.card_bij (fun t _ ↦ insert t St')
      (fun t ht ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).2.2, Finset.subset_insert _ _⟩)
      (fun t₁ ht₁ t₂ ht₂ hEq ↦ ?_) (fun et het ↦ ?_)
    · have h1not : t₁ ∉ St' := fun hm ↦ (Finset.mem_filter.mp ht₁).2.1 (by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm; exact Finset.mem_image_of_mem Prod.fst hp)
      have h2not : t₂ ∉ St' := fun hm ↦ (Finset.mem_filter.mp ht₂).2.1 (by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm; exact Finset.mem_image_of_mem Prod.fst hp)
      have hmem : t₁ ∈ insert t₂ St' := hEq ▸ Finset.mem_insert_self t₁ St'
      exact (Finset.mem_insert.mp hmem).resolve_right h1not
    · obtain ⟨hetE, hsub⟩ := Finset.mem_filter.mp het
      obtain ⟨hcard, hpart⟩ := hE et hetE
      have hc : (et \ St').card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hcard, hSt'_card]; omega
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hc
      have ht_sdiff : t ∈ et \ St' := by rw [ht]; simp
      obtain ⟨ht_et, ht_not⟩ := Finset.mem_sdiff.mp ht_sdiff
      have hins_eq : insert t St' = et := by
        rw [← Finset.union_sdiff_of_subset hsub, ht, Finset.union_comm, Finset.singleton_union]
      have ht1_not : t.1 ∉ S'.image Prod.fst := by
        intro hm
        obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp hm
        have hpSt : (p.1, p.2.2) ∈ St' := Finset.mem_image_of_mem projT hp
        exact ht_not (hpart t ht_et (p.1, p.2.2) (hsub hpSt) hp1.symm ▸ hpSt)
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1_not, hins_eq ▸ hetE⟩, hins_eq⟩
  have hcand_pos : candT_pos.card = lam :=
    (hbij_ext T.posEdges fun e he ↦ ⟨T.pos_card e he, T.pos_partite e he⟩).trans hpos_card
  have hcand_neg : candT_neg.card = lam :=
    (hbij_ext T.negEdges fun e he ↦ ⟨T.neg_card e he, T.neg_partite e he⟩).trans hneg_card
  let pairs := (vIn ×ˢ candT_pos) ∪ (vOut ×ˢ candT_neg)
  have hpairs_disj : Disjoint (vIn ×ˢ candT_pos) (vOut ×ˢ candT_neg) :=
    Finset.disjoint_left.mpr fun ⟨u, _⟩ h1 h2 ↦
      (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
        (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
  have hpairs_card : pairs.card = lam * Fintype.card V := by
    rw [Finset.card_union_of_disjoint hpairs_disj, Finset.card_product, Finset.card_product,
      hcand_pos, hcand_neg]
    nlinarith
  rw [TauCeti.UniformHypergraph.codegree_def, ← hpairs_card]
  symm
  refine Finset.card_bij (fun (ut : V × (Fin k × β)) _ ↦ insert (ut.2.1, (ut.1, ut.2.2)) S')
    ?_ ?_ ?_
  · rintro ⟨u, t⟩ hut
    have hut_cases := Finset.mem_union.mp hut
    have ht1_not : t.1 ∉ S'.image Prod.fst :=
      hut_cases.elim (fun h ↦ (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2.1)
        (fun h ↦ (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2.1)
    let pNew : Fin k × (V × β) := (t.1, (u, t.2))
    have hp_not : pNew ∉ S' := fun hm ↦ ht1_not (Finset.mem_image_of_mem Prod.fst hm)
    have hcard_ins : (insert pNew S').card = h := by
      rw [Finset.card_insert_of_notMem hp_not, hS'card]; omega
    have hpart_ins : IsPartiteSubset (insert pNew S') := fun a ha b hb h1 ↦ by
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · exact absurd (h1 ▸ Finset.mem_image_of_mem Prod.fst hb') ht1_not
      · exact absurd (h1.symm ▸ Finset.mem_image_of_mem Prod.fst ha') ht1_not
      · exact hS'part a ha' b hb' h1
    have himT : (insert pNew S').image projT = insert t St' := by
      rw [Finset.image_insert]
    have himG : (insert pNew S').image projG = insert u U' := by
      rw [Finset.image_insert]
    refine Finset.mem_filter.mpr ⟨mem_signedProduct_edges_iff.mpr ⟨hcard_ins, hpart_ins, ?_⟩,
      Finset.subset_insert _ _⟩
    rw [himT, himG]
    rcases hut_cases with hpos_m | hneg_m
    · exact Or.inl ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hpos_m).2).2.2,
        (Finset.mem_filter.mp (Finset.mem_product.mp hpos_m).1).2⟩
    · exact Or.inr ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hneg_m).2).2.2,
        (Finset.mem_filter.mp (Finset.mem_product.mp hneg_m).1).2⟩
  · rintro ⟨u₁, t₁⟩ hut₁ ⟨u₂, t₂⟩ hut₂ hEq
    have ht1_not₁ : t₁.1 ∉ S'.image Prod.fst :=
      (Finset.mem_union.mp hut₁).elim
        (fun h ↦ (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2.1)
        (fun h ↦ (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2.1)
    have hp₁_not : ((t₁.1, (u₁, t₁.2)) : Fin k × (V × β)) ∉ S' :=
      fun hm ↦ ht1_not₁ (Finset.mem_image_of_mem Prod.fst hm)
    have hm : ((t₁.1, (u₁, t₁.2)) : Fin k × (V × β)) ∈ insert (t₂.1, (u₂, t₂.2)) S' :=
      hEq ▸ Finset.mem_insert_self _ S'
    have hpEq := (Finset.mem_insert.mp hm).resolve_right hp₁_not
    exact Prod.ext (congrArg (fun p : Fin k × (V × β) ↦ p.2.1) hpEq)
      (Prod.ext (congrArg (fun p : Fin k × (V × β) ↦ p.1) hpEq)
        (congrArg (fun p : Fin k × (V × β) ↦ p.2.2) hpEq))
  · intro e he
    obtain ⟨heP, hsub⟩ := Finset.mem_filter.mp he
    obtain ⟨hecard, hepart, he_cases⟩ := mem_signedProduct_edges_iff.mp heP
    have hc : (e \ S').card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hecard, hS'card]; omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    have hp_sdiff : p ∈ e \ S' := by rw [hp]; simp
    obtain ⟨hp_e, hp_not⟩ := Finset.mem_sdiff.mp hp_sdiff
    have hins_eq : insert p S' = e := by
      rw [← Finset.union_sdiff_of_subset hsub, hp, Finset.union_comm, Finset.singleton_union]
    have hp1_not : p.1 ∉ S'.image Prod.fst := by
      intro hm
      obtain ⟨q, hq, hq1⟩ := Finset.mem_image.mp hm
      exact hp_not (hepart p hp_e q (hsub hq) hq1.symm ▸ hq)
    let u := p.2.1
    let t : Fin k × β := (p.1, p.2.2)
    have himT : e.image projT = insert t St' := by
      rw [← hins_eq, Finset.image_insert]
    have himG : e.image projG = insert u U' := by
      rw [← hins_eq, Finset.image_insert]
    rw [himT, himG] at he_cases
    refine ⟨(u, t), Finset.mem_union.mpr ?_, hins_eq⟩
    rcases he_cases with ⟨hpos_t, hin_u⟩ | ⟨hneg_t, hout_u⟩
    · exact Or.inl (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin_u⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_not, hpos_t⟩⟩)
    · exact Or.inr (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout_u⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_not, hneg_t⟩⟩)

/-! ### 3. Section 3.1: Cayley Template Hypergraph over `(ℤ / hℤ)^{\binom{k}{h}}` -/

/-- Index type `\binom{[k]}{h}` of `h`-element subsets of `Fin k` (`article.tex:358`). -/
abbrev templateCoords (h k : ℕ) := {S : Finset (Fin k) // S.card = h}

/-- Finite abelian group `G = (ℤ / hℤ)^{\binom{k}{h}}` (`article.tex:358`). -/
abbrev templateGroup (h k : ℕ) := templateCoords h k → ZMod h

/-- Standard basis vector `e_S ∈ G` with `1` at `S` and `0` elsewhere (`article.tex:359`). -/
def templateBasisVec {h k : ℕ} (S : Finset (Fin k)) : templateGroup h k :=
  fun T ↦ if T.1 = S then 1 else 0

/-- Cayley `k`-partite `h`-uniform signed hypergraph `T(h, k)` (`article.tex:361–363`):
- `e ∈ E^+` iff `e` is an `h`-element partite subset and `∑_{v ∈ e} x_v = 0`;
- `e ∈ E^-` iff `e` is an `h`-element partite subset and `∑_{v ∈ e} x_v = e_{parts(e)}`. -/
def templateHypergraph (h k : ℕ) (hh : 2 ≤
    h) : SignedPartiteHypergraph h k (templateGroup h k) where
  posEdges :=
    have : NeZero h := ⟨by omega⟩
    (Finset.univ.powersetCard h).filter fun e ↦ IsPartiteSubset e ∧ (∑ p ∈ e, p.2) = 0
  negEdges :=
    have : NeZero h := ⟨by omega⟩
    (Finset.univ.powersetCard h).filter fun e ↦
      IsPartiteSubset e ∧ (∑ p ∈ e, p.2) = templateBasisVec (e.image Prod.fst)
  disjoint_edges := by
    have : Fact (1 < h) := ⟨by omega⟩
    refine Finset.disjoint_left.mpr fun e hpos hneg ↦ ?_
    have heh := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpos).1).2
    obtain ⟨hpart, hsum0⟩ := (Finset.mem_filter.mp hpos).2
    obtain ⟨_, hsum1⟩ := (Finset.mem_filter.mp hneg).2
    have hS_card : (e.image Prod.fst).card = h := hpart.card_image_fst.trans heh
    let coord : templateCoords h k := ⟨e.image Prod.fst, hS_card⟩
    have hEq : (0 : templateGroup h k) coord = templateBasisVec (e.image Prod.fst) coord :=
      congrFun (hsum0.symm.trans hsum1) coord
    simp [templateBasisVec, coord] at hEq
  pos_card _ he := by
    have : NeZero h := ⟨by omega⟩
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  neg_card _ he := by
    have : NeZero h := ⟨by omega⟩
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  pos_partite _ he := by
    have : NeZero h := ⟨by omega⟩
    exact (Finset.mem_filter.mp he).2.1
  neg_partite _ he := by
    have : NeZero h := ⟨by omega⟩
    exact (Finset.mem_filter.mp he).2.1

/-- Cardinality of `templateGroup h k` equals `h ^ (k.choose h)`. -/
theorem card_templateGroup (h k : ℕ) [NeZero h] :
    Fintype.card (templateGroup h k) = h ^ (k.choose h) := by
  have hcoords : Fintype.card (templateCoords h k) = k.choose h := by
    rw [Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun S : Finset (Fin k) ↦ S.card = h) =
        (Finset.univ : Finset (Fin k)).powersetCard h := by
      ext S; simp [Finset.mem_powersetCard]
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_fun, ZMod.card h, hcoords]

/-- Observation 3.11 (`article.tex:365–367`): `T(h, k)` has `k * h ^ (k.choose h)` vertices. -/
theorem card_vertices_templateHypergraph (h k : ℕ) [NeZero h] :
    Fintype.card (Fin k × templateGroup h k) = k * h ^ (k.choose h) := by
  rw [Fintype.card_prod, Fintype.card_fin, card_templateGroup]

private lemma codegree_cayley_target {h k : ℕ} (hh : 2 ≤ h) (hhk : h ≤ k)
    (target : Finset (Fin k) → templateGroup h k) :
    have : NeZero h := ⟨by omega⟩
    let E : Finset (Finset (Fin k × templateGroup h k)) :=
      (Finset.univ.powersetCard h).filter fun e ↦
        IsPartiteSubset e ∧ (∑ p ∈ e, p.2) = target (e.image Prod.fst)
    ∀ S₀ : Finset (Fin k × templateGroup h k), S₀.card = h - 1 → IsPartiteSubset S₀ →
      #(E.filter (S₀ ⊆ ·)) = k - h + 1 := by
  have : NeZero h := ⟨by omega⟩
  intro _ E S₀ hS₀_card hS₀_part
  let P₀ := S₀.image Prod.fst
  have hP₀_card : P₀.card = h - 1 := hS₀_part.card_image_fst.trans hS₀_card
  let remParts := (Finset.univ : Finset (Fin k)) \ P₀
  have hrem_card : remParts.card = k - (h - 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P₀), Finset.card_univ, Fintype.card_fin,
      hP₀_card]
  have hrem_eq : remParts.card = k - h + 1 := by rw [hrem_card]; omega
  rw [← hrem_eq]
  symm
  refine Finset.card_bij
    (fun i _ ↦ insert (i, target (insert i P₀) - ∑ p ∈ S₀, p.2) S₀) ?_ ?_ ?_
  · intro i hi
    have hi_not : i ∉ P₀ := (Finset.mem_sdiff.mp hi).2
    let vNew : Fin k × templateGroup h k := (i, target (insert i P₀) - ∑ p ∈ S₀, p.2)
    have hv_not : vNew ∉ S₀ := fun hm ↦ hi_not (Finset.mem_image_of_mem Prod.fst hm)
    have hcard_ins : (insert vNew S₀).card = h := by
      rw [Finset.card_insert_of_notMem hv_not, hS₀_card]; omega
    have hpart_ins : IsPartiteSubset (insert vNew S₀) := fun a ha b hb h1 ↦ by
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · have hb1 : b.1 ∈ P₀ := Finset.mem_image_of_mem Prod.fst hb'
        rw [← h1] at hb1
        exact absurd hb1 hi_not
      · have ha1 : a.1 ∈ P₀ := Finset.mem_image_of_mem Prod.fst ha'
        rw [h1] at ha1
        exact absurd ha1 hi_not
      · exact hS₀_part a ha' b hb' h1
    have himg_ins : (insert vNew S₀).image Prod.fst = insert i P₀ := by
      rw [Finset.image_insert]
    have hsum_ins : (∑ p ∈ insert vNew S₀, p.2) = target (insert i P₀) := by
      rw [Finset.sum_insert hv_not]
      dsimp only [vNew]
      abel
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_ins⟩, hpart_ins,
       by change (∑ p ∈ insert vNew S₀, p.2) = target ((insert vNew S₀).image Prod.fst)
          rw [himg_ins]; exact hsum_ins⟩, Finset.subset_insert _ _⟩
  · intro i₁ hi₁ i₂ hi₂ hEq
    have hi₁_not : i₁ ∉ P₀ := (Finset.mem_sdiff.mp hi₁).2
    have hv₁_not : ((i₁, target (insert i₁ P₀) - ∑ p ∈ S₀, p.2) :
        Fin k × templateGroup h k) ∉ S₀ :=
      fun hm ↦ hi₁_not (Finset.mem_image_of_mem Prod.fst hm)
    have hm : ((i₁, target (insert i₁ P₀) - ∑ p ∈ S₀, p.2) : Fin k × templateGroup h k) ∈
        insert (i₂, target (insert i₂ P₀) - ∑ p ∈ S₀, p.2) S₀ :=
      hEq ▸ Finset.mem_insert_self _ S₀
    exact congrArg Prod.fst ((Finset.mem_insert.mp hm).resolve_right hv₁_not)
  · intro e he
    obtain ⟨heE, hsub⟩ := Finset.mem_filter.mp he
    have he_card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heE).1).2
    obtain ⟨he_part, he_sum⟩ := (Finset.mem_filter.mp heE).2
    have hc : (e \ S₀).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, he_card, hS₀_card]; omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
    have hv_sdiff : v ∈ e \ S₀ := by rw [hv]; simp
    obtain ⟨hv_e, hv_not⟩ := Finset.mem_sdiff.mp hv_sdiff
    have hins_eq : insert v S₀ = e := by
      rw [← Finset.union_sdiff_of_subset hsub, hv, Finset.union_comm, Finset.singleton_union]
    have hv1_not : v.1 ∉ P₀ := by
      intro hm
      obtain ⟨q, hq, hq1⟩ := Finset.mem_image.mp hm
      exact hv_not (he_part v hv_e q (hsub hq) hq1.symm ▸ hq)
    have himg : e.image Prod.fst = insert v.1 P₀ := by
      rw [← hins_eq, Finset.image_insert]
    have hv2_eq : v.2 = target (insert v.1 P₀) - ∑ p ∈ S₀, p.2 := by
      rw [himg, ← hins_eq, Finset.sum_insert hv_not] at he_sum
      exact eq_sub_of_add_eq he_sum
    refine ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv1_not⟩, ?_⟩
    rw [← hv2_eq, Prod.eta, hins_eq]

/-- Lemma 3.12 (`article.tex:369–378`): for `2 ≤ h ≤ k`, both `T(h, k)^+` and `T(h, k)^-` are
`(k - h + 1)`-regular. -/
theorem isRegular_templateHypergraph {h k : ℕ} (hh : 2 ≤ h) (hhk : h ≤ k) :
    have : NeZero h := ⟨by omega⟩
    (templateHypergraph h k hh).posHypergraph.IsRegular (k - h + 1) ∧
    (templateHypergraph h k hh).negHypergraph.IsRegular (k - h + 1) := by
  have : NeZero h := ⟨by omega⟩
  refine ⟨fun S₀ hcard hpart ↦ ?_, fun S₀ hcard hpart ↦ ?_⟩
  · rw [TauCeti.UniformHypergraph.codegree_def]
    exact codegree_cayley_target hh hhk (fun _ ↦ 0) S₀ hcard hpart
  · rw [TauCeti.UniformHypergraph.codegree_def]
    exact codegree_cayley_target hh hhk templateBasisVec S₀ hcard hpart

/-- Lemma 3.13 (`article.tex:382–406`): for `2 ≤ h < k`, every `(h + 1)`-clique in `T(h, k)`
consists exclusively of positive edges (contains no edges from `E^-`). -/
theorem no_negEdges_in_h_plus_one_clique_templateHypergraph {h k : ℕ} (hh : 2 ≤ h) :
    have : NeZero h := ⟨by omega⟩
    ∀ S : Finset (Fin k × templateGroup h k),
      UniformHypergraph.IsNClique (templateHypergraph h k hh).unionHypergraph.toUniformHypergraph
        (h + 1) S →
      ∀ e₀ ⊆ S, e₀ ∉ (templateHypergraph h k hh).negEdges := by
  have : NeZero h := ⟨by omega⟩
  have : Fact (1 < h) := ⟨by omega⟩
  intro _ S hS_clq e₀ he₀_sub he₀_neg
  have hS_part : IsPartiteSubset S :=
    (templateHypergraph h k hh).unionHypergraph.isPartiteSubset_of_isNClique hh (by omega) hS_clq
  have he₀_card : e₀.card = h := (templateHypergraph h k hh).neg_card e₀ he₀_neg
  have he₀_part : IsPartiteSubset e₀ := (templateHypergraph h k hh).neg_partite e₀ he₀_neg
  let I₀ := e₀.image Prod.fst
  have hI₀_card : I₀.card = h := he₀_part.card_image_fst.trans he₀_card
  let coord₀ : templateCoords h k := ⟨I₀, hI₀_card⟩
  -- Locate the unique vertex `q₀ ∈ S \ e₀` so `S.erase q₀ = e₀`
  have hsdiff_card : (S \ e₀).card = 1 := by
    rw [Finset.card_sdiff_of_subset he₀_sub, hS_clq.1, he₀_card]; omega
  obtain ⟨q₀, hq₀_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hq₀_sdiff : q₀ ∈ S \ e₀ := by rw [hq₀_eq]; simp
  obtain ⟨hq₀_S, hq₀_not⟩ := Finset.mem_sdiff.mp hq₀_sdiff
  have herase_q₀ : S.erase q₀ = e₀ := by
    ext x
    simp only [Finset.mem_erase]
    refine ⟨fun ⟨hne, hxS⟩ ↦ by_contra fun hxnot ↦ hne (by
        have : x ∈ S \ e₀ := Finset.mem_sdiff.mpr ⟨hxS, hxnot⟩
        rw [hq₀_eq] at this; exact Finset.mem_singleton.mp this),
      fun hxe₀ ↦ ⟨fun hEq ↦ hq₀_not (hEq ▸ hxe₀), he₀_sub hxe₀⟩⟩
  -- Sum `(∑ p ∈ S.erase q, p.2 coord₀)` over `q ∈ S`:
  -- Method 1: each `p ∈ S` appears `(h + 1) - 1 = h` times, so total is `h • (...) = 0` in `ZMod h`
  have hsum_zero : (∑ q ∈ S, ∑ p ∈ S.erase q, p.2 coord₀) = 0 := by
    have h1 : (∑ q ∈ S, ∑ p ∈ S.erase q, p.2 coord₀) =
        ∑ q ∈ S, ∑ p ∈ S, if p ≠ q then p.2 coord₀ else 0 :=
      Finset.sum_congr rfl fun q hq ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext p; simp [Finset.mem_erase, and_comm]) fun _ _ ↦ rfl
    rw [h1, Finset.sum_comm]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hcount : (∑ q ∈ S, if p ≠ q then p.2 coord₀ else 0) =
        #(S.filter (p ≠ ·)) • (p.2 coord₀) := by
      rw [← Finset.sum_filter, Finset.sum_const]
    have hfilt : S.filter (p ≠ ·) = S.erase p := by
      ext q; simp [Finset.mem_erase, ne_comm, and_comm]
    rw [hcount, hfilt, Finset.card_erase_of_mem hp, hS_clq.1, Nat.add_sub_cancel, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]
  -- Method 2: `q = q₀` contributes `1`, every `q ≠ q₀` contributes `0`!
  have hsum_one : (∑ q ∈ S, ∑ p ∈ S.erase q, p.2 coord₀) = 1 := by
    refine (Finset.sum_eq_single q₀ (fun q hqS hne ↦ ?_) (fun h ↦ absurd hq₀_S h)).trans ?_
    · have hq_e₀ : q ∈ e₀ := by_contra fun hnot ↦ hne (by
        have : q ∈ S \ e₀ := Finset.mem_sdiff.mpr ⟨hqS, hnot⟩
        rw [hq₀_eq] at this; exact Finset.mem_singleton.mp this)
      have her_card : (S.erase q).card = h := by
        rw [Finset.card_erase_of_mem hqS, hS_clq.1, Nat.add_sub_cancel]
      have her_mem := hS_clq.2 (S.erase q) (Finset.erase_subset q S) her_card
      have himg_ne : (S.erase q).image Prod.fst ≠ I₀ := by
        intro hEq
        have hq1_in : q.1 ∈ I₀ := Finset.mem_image_of_mem Prod.fst hq_e₀
        rw [← hEq] at hq1_in
        obtain ⟨r, hr, hr1⟩ := Finset.mem_image.mp hq1_in
        exact (Finset.mem_erase.mp hr).1 (hS_part r (Finset.erase_subset q S hr) q hqS hr1)
      have heval_sum : (∑ p ∈ S.erase q, p.2 coord₀) = (∑ p ∈ S.erase q, p.2) coord₀ := by
        rw [Finset.sum_apply]
      rw [heval_sum]
      rcases Finset.mem_union.mp her_mem with hpos | hneg
      · have h0 := (Finset.mem_filter.mp hpos).2.2
        rw [h0]; rfl
      · have h1 := (Finset.mem_filter.mp hneg).2.2
        rw [h1]
        simp [templateBasisVec, coord₀, Ne.symm himg_ne]
    · rw [herase_q₀, show (∑ p ∈ e₀, p.2 coord₀) = (∑ p ∈ e₀, p.2) coord₀ by rw [Finset.sum_apply]]
      have h1 := (Finset.mem_filter.mp he₀_neg).2.2
      rw [h1]
      simp [templateBasisVec, coord₀, I₀]
  exact one_ne_zero (hsum_one.symm.trans hsum_zero)

/-- Observation 3.14 (`article.tex:408–410`): for every `x : templateGroup h k` (in particular
`x = 0`), the diagonal set `{(i, x) | i : Fin k}` is a `k`-clique in `T(h, k)^+`. -/
theorem const_clique_templateHypergraph {h k : ℕ} (hh : 2 ≤ h) :
    have : NeZero h := ⟨by omega⟩
    ∀ x : templateGroup h k,
      UniformHypergraph.IsNClique (templateHypergraph h k hh).posHypergraph.toUniformHypergraph k
        (Finset.univ.image fun i : Fin k ↦ (i, x)) := by
  have : NeZero h := ⟨by omega⟩
  intro _ x
  let Sx := Finset.univ.image fun i : Fin k ↦ (i, x)
  have hSx_card : Sx.card = k := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h,
      Finset.card_univ, Fintype.card_fin]
  have hSx_part : IsPartiteSubset Sx := fun a ha b hb h1 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hb
    exact congrArg (·, x) h1
  refine ⟨hSx_card, fun e heS heh ↦ ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, heh⟩,
    hSx_part.subset heS, ?_⟩
  have hconst : ∀ p ∈ e, p.2 = x := fun p hp ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (heS hp); rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, heh]
  ext c
  simp [nsmul_eq_mul]

/-- Observation 3.14 (`article.tex:408–410`) specialized to the all-zero vector `0 ∈ G`. -/
theorem zero_clique_templateHypergraph {h k : ℕ} (hh : 2 ≤ h) :
    have : NeZero h := ⟨by omega⟩
    UniformHypergraph.IsNClique (templateHypergraph h k hh).posHypergraph.toUniformHypergraph k
      (Finset.univ.image fun i : Fin k ↦ (i, (0 : templateGroup h k))) :=
  const_clique_templateHypergraph hh 0

/-- Lemma 3.10 (`article.tex:352–354`): for `2 ≤ h < k`, `templateHypergraph h k` is an
`(h, k)`-template hypergraph. -/
theorem isTemplate_templateHypergraph {h k : ℕ} (hh : 2 ≤ h) (hhk : h < k) :
    have : NeZero h := ⟨by omega⟩
    (templateHypergraph h k hh).IsTemplate := by
  have : NeZero h := ⟨by omega⟩
  obtain ⟨hpos, hneg⟩ := isRegular_templateHypergraph (k := k) hh hhk.le
  exact ⟨⟨k - h + 1, by omega, hpos, hneg⟩,
    ⟨_, zero_clique_templateHypergraph hh⟩,
    no_negEdges_in_h_plus_one_clique_templateHypergraph hh⟩

/-- Lemma 3.16 (`article.tex:429–442`): for `2 ≤ h < k`, the number of `k`-cliques in
`templateHypergraph h k` is precisely `|G| = h ^ (k.choose h)`. -/
theorem cliqueCount_templateHypergraph {h k : ℕ} (hh : 2 ≤ h) (hhk : h < k) :
    have : NeZero h := ⟨by omega⟩
    UniformHypergraph.cliqueCount
      (templateHypergraph h k hh).unionHypergraph.toUniformHypergraph k = h ^ (k.choose h) := by
  have : NeZero h := ⟨by omega⟩
  intro _
  classical
  rw [UniformHypergraph.cliqueCount_eq_card_filter, ← card_templateGroup h k,
    ← Finset.card_univ (α := templateGroup h k)]
  symm
  refine Finset.card_bij (fun (x : templateGroup h k) _ ↦
      Finset.univ.image fun i : Fin k ↦ (i, x)) ?_ ?_ ?_
  · intro x _
    have hclq_pos := const_clique_templateHypergraph (k := k) hh x
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _,
      hclq_pos.mono_edges Finset.subset_union_left⟩
  · intro x₁ _ x₂ _ hEq
    have hk_pos : 0 < k := by omega
    let i₀ : Fin k := ⟨0, hk_pos⟩
    have hm : (i₀, x₁) ∈ Finset.univ.image (fun i : Fin k ↦ (i, x₂)) :=
      hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
    obtain ⟨_, _, hpair⟩ := Finset.mem_image.mp hm
    exact (congrArg Prod.snd hpair).symm
  · intro S hS
    have hS_clq := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hS).2
    have hT := isTemplate_templateHypergraph hh hhk
    have hS_part := (templateHypergraph h k hh).unionHypergraph.isPartiteSubset_of_isNClique
      hh hhk.le hS_clq
    have hS_surj : ∀ i : Fin k, ∃ x : templateGroup h k, (i, x) ∈ S := fun i ↦ by
      have himg : S.image Prod.fst = Finset.univ :=
        Finset.eq_univ_of_card _
          ((hS_part.card_image_fst.trans hS_clq.1).trans (Fintype.card_fin k).symm)
      obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ i)
      exact ⟨p.2, by rwa [← p.eta, hp1] at hp⟩
    let xFn : Fin k → templateGroup h k := fun i ↦ (hS_surj i).choose
    have hpos_all : ∀ I : Finset (Fin k), I.card = h →
        (∑ i ∈ I, xFn i) = 0 := fun I hI_card ↦ by
      let eI := I.image fun i ↦ (i, xFn i)
      have heI_sub : eI ⊆ S := fun p hp ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact (hS_surj i).choose_spec
      have heI_card : eI.card = h := by
        rw [Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h, hI_card]
      have heI_pos := template_clique_edges_pos hT hhk hS_clq heI_sub heI_card
      have hsum0 := (Finset.mem_filter.mp heI_pos).2.2
      rwa [Finset.sum_image fun _ _ _ _ h ↦ congrArg Prod.fst h] at hsum0
    have hx_eq : ∀ i j : Fin k, xFn i = xFn j := fun i j ↦ by
      by_cases hij : i = j
      · rw [hij]
      · have hsub_ij : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        have hrem : h - 1 ≤ (Finset.univ \ ({i, j} : Finset (Fin k))).card := by
          rw [Finset.card_sdiff_of_subset hsub_ij, Finset.card_univ, Fintype.card_fin,
            Finset.card_pair hij]
          omega
        obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hrem
        have hi_notA : i ∉ A := fun hm ↦
          (Finset.mem_sdiff.mp (hA_sub hm)).2 (Finset.mem_insert_self i _)
        have hj_notA : j ∉ A := fun hm ↦
          (Finset.mem_sdiff.mp (hA_sub hm)).2
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
        have hcard_iA : (insert i A).card = h := by
          rw [Finset.card_insert_of_notMem hi_notA, hA_card]; omega
        have hcard_jA : (insert j A).card = h := by
          rw [Finset.card_insert_of_notMem hj_notA, hA_card]; omega
        have h1 := hpos_all (insert i A) hcard_iA
        have h2 := hpos_all (insert j A) hcard_jA
        rw [Finset.sum_insert hi_notA] at h1
        rw [Finset.sum_insert hj_notA] at h2
        exact add_right_cancel (h1.trans h2.symm)
    let i₀ : Fin k := ⟨0, by omega⟩
    refine ⟨xFn i₀, Finset.mem_univ _, ?_⟩
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hEq⟩ ↦ by rw [← hEq, ← hx_eq i i₀]; exact (hS_surj i).choose_spec,
      fun hp ↦ ⟨p.1, by
        have hpEq := hS_part (p.1, xFn p.1) (hS_surj p.1).choose_spec p hp rfl
        rw [← hpEq, hx_eq p.1 i₀]⟩⟩

/-! ### 4. Lemma 3.6: Combinatorial Properties of `signedProduct G T` -/

/-- Lemma 3.6 (`article.tex:297–299`): for `2 ≤ h < k`, any `h`-uniform hypergraph `G` on `Fin N`,
and any `(h, k)`-template `T` on `Fin B`, `G' = signedProduct G T` satisfies:
1. for every `s < h` (in particular `1 ≤ s < h`), there exists `lam'` such that `G'` is
   `(s, lam')`-regular;
2. `G'` contains a `k`-clique if and only if `G` contains a `k`-clique;
3. `|V(G')| = (k * B) * N`. -/
theorem bichromatic_product_properties {h k N B : ℕ} (hh : 2 ≤ h) (hhk : h < k)
    (G : TauCeti.UniformHypergraph h (Fin N)) (T : SignedPartiteHypergraph h k (Fin B))
    (hT : T.IsTemplate) :
    let G' := signedProduct G T
    (∀ s < h, ∃ lam' : ℕ, G'.IsPartiteRegular s lam') ∧
    (UniformHypergraph.HasClique G'.toUniformHypergraph k ↔ UniformHypergraph.HasClique G k) ∧
    Fintype.card (Fin k × (Fin N × Fin B)) = (k * B) * N := by
  intro G'
  have ⟨⟨lam, _, hpos, hneg⟩, hT_has_clq, _⟩ := hT
  have hReg : G'.IsRegular (lam * N) := by
    simpa [Fintype.card_fin] using isRegular_signedProduct (by omega) G T hpos hneg
  refine ⟨fun s hs ↦ ?_, ?_, by simp [Fintype.card_prod, Fintype.card_fin]; ring⟩
  · have hs_le : s ≤ h - 1 := by omega
    -- Transfer `IsRegular` along `Fin N × Fin B ≃ Fin (N * B)` to apply `mono_le_fintype` directly!
    exact ⟨_, (hReg.mono_le_fintype hs_le (by omega) hhk.le).2⟩
  · have hT_clq_pos :
        0 < UniformHypergraph.cliqueCount T.unionHypergraph.toUniformHypergraph k := by
      rw [UniformHypergraph.cliqueCount_pos_iff_hasClique]
      obtain ⟨St, hSt⟩ := hT_has_clq
      exact ⟨St, hSt.mono_edges Finset.subset_union_left⟩
    rw [← UniformHypergraph.cliqueCount_pos_iff_hasClique,
      ← UniformHypergraph.cliqueCount_pos_iff_hasClique,
      cliqueCount_signedProduct hh hhk G T hT]
    have hfac_pos : 0 < Nat.factorial k := Nat.factorial_pos k
    constructor
    · intro hpos_prod
      by_contra hG0
      have h0 : UniformHypergraph.cliqueCount G k = 0 := Nat.eq_zero_of_not_pos hG0
      rw [h0, mul_zero, zero_mul] at hpos_prod
      exact Nat.lt_irrefl 0 hpos_prod
    · intro hG_pos
      positivity

end Papers.arxiv_2505_17314

end
