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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2504_03138.ShadowDefs

/-!
# Polynomial Lower Bounds and Iterated-Blowup Criteria

This module formalizes the polynomial lower bound and structural characterization lemmas for
iterated $F$-blowups from He and Nie (`arXiv:2504.03138` / `arXiv:2504.03138v1`,
*Generalized Erdős–Rogers problems for hypergraphs*):

1. **Theorem 1.1 (`erdosRogersNumber_ge_pow_of_isSubgraphOfIteratedBlowup`)**: for $r \ge 2$, if
   $G$ is a subgraph of an $F$-iterated blowup, then $f_{F, G}(n) \ge n^c$ for some constant
   $c > 0$ depending only on $F, G$ and all sufficiently large $n$.
2. **Rank-2 remark (`isSubgraphOfIteratedBlowup_of_rank_two`)**: for $r = 2$ and any nonempty
   graph $F$, every finite graph $G$ is a subgraph of an $F$-iterated blowup.
3. **2-tightly connected non-homomorphism criterion
   (`not_isSubgraphOfIteratedBlowup_of_tightlyConnected`)**: if $G$ is $2$-tightly connected and
   not homomorphic to $F$, then $G$ is not a subgraph of any $F$-iterated blowup.

## Main declarations

- `Papers.arxiv_2504_03138.erdosRogersNumber_ge_pow_of_isSubgraphOfIteratedBlowup`
- `Papers.arxiv_2504_03138.isSubgraphOfIteratedBlowup_of_rank_two`
- `Papers.arxiv_2504_03138.not_isSubgraphOfIteratedBlowup_of_tightlyConnected`

## Source correspondence

- `main.tex`:
  - Theorem 1.1 (`Theorem:poly lower bounds`) & Section 2 (`section:lower bound`, L109–114,
    L196–213): `erdosRogersNumber_ge_pow_of_isSubgraphOfIteratedBlowup`.
  - Rank-2 remark (L118): `isSubgraphOfIteratedBlowup_of_rank_two`.
  - 2-tightly connected non-homomorphism claim (L146):
    `not_isSubgraphOfIteratedBlowup_of_tightlyConnected`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2504_03138

open Finset TauCeti TauCeti.UniformHypergraph

universe u

/-! ### 1. Polynomial lower bounds (Theorem 1.1) -/

section LowerBounds

private lemma isEmpty_of_isCanonIteratedBlowup {r : ℕ} {U_F : Type u} [Fintype U_F] [IsEmpty U_F]
    {F : UniformHypergraph r U_F} {V : Type u} {B : UniformHypergraph r V}
    (hB : IsCanonIteratedBlowup F B) : IsEmpty V := by
  induction hB with
  | base => exact ‹IsEmpty U_F›
  | step _ v ih => exact False.elim (ih.false v)

private lemma erdosRogersNumber_eq_self_of_isEmpty {r : ℕ} (hr : 2 ≤ r)
    {U_F U_G : Type*} [Fintype U_F] [IsEmpty U_F]
    {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G}
    (hG : IsSubgraphOfIteratedBlowup F G) (n : ℕ) :
    erdosRogersNumber F G n = n := by
  classical
  rw [isSubgraphOfIteratedBlowup_def] at hG
  rcases hG with ⟨V, B, hB, hGB⟩
  rw [embeds_def] at hGB
  rcases hGB with ⟨f, -⟩
  have hV : IsEmpty V := isEmpty_of_isCanonIteratedBlowup hB
  have hUG : ∀ u : U_G, False := fun u ↦ hV.false (f u)
  have hEmb : ∀ H : UniformHypergraph r (Fin n), G.Embeds H := fun H ↦
    embeds_iff.mpr ⟨fun u ↦ False.elim (hUG u),
      isEmbed_iff.mpr ⟨fun x ↦ False.elim (hUG x),
        isHom_iff.mpr fun e he ↦ by
          have hpos : 0 < #e := by rw [G.edge_card e he]; omega
          obtain ⟨u, _⟩ := Finset.card_pos.mp hpos
          exact False.elim (hUG u)⟩⟩
  exact le_antisymm (erdosRogersNumber_le_self F G n)
    (le_erdosRogersNumber_of_forall F G le_rfl fun H hH ↦ absurd (hEmb H) hH)

private lemma erdosRogersNumber_self_eq {r : ℕ} {U_F : Type*}
    (F : UniformHypergraph r U_F) (n : ℕ) :
    erdosRogersNumber F F n = n := by
  refine le_antisymm (erdosRogersNumber_le_self F F n) ?_
  refine le_erdosRogersNumber_of_forall F F le_rfl fun H hH ↦ ?_
  refine ⟨Finset.univ, by simp, fun hF ↦ hH ?_⟩
  rcases embeds_restrict_iff.mp hF with ⟨f, hf, -⟩
  exact hf.embeds

private lemma exists_embed_of_le_erdosRogersNumber {r : ℕ} {U_F V : Type*} [Nonempty U_F]
    {F : UniformHypergraph r U_F} {H' : UniformHypergraph r V}
    {n m w : ℕ} {H : UniformHypergraph r (Fin n)}
    (hw : ∀ W : Finset (Fin n), #W = w → F.Embeds (H.restrict W))
    (hm_er : w ≤ erdosRogersNumber F H' m)
    {M : Finset (Fin n)} (hM : #M = m) :
    ∃ g : V → Fin n, H'.IsEmbed H g ∧ ∀ x : V, g x ∈ M := by
  classical
  let eM : ↥M ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hM])
  let K : UniformHypergraph r (Fin m) := (H.restrict M).mapEquiv eM
  have hK : H'.Embeds K := by
    by_contra hnot
    obtain ⟨W₀, hW₀card, hW₀free⟩ := exists_card_eq_erdosRogersNumber (F := F) hnot
    let φ : Fin m → Fin n := fun i ↦ (eM.symm i).1
    have hφ_inj : Function.Injective φ := Subtype.val_injective.comp eM.symm.injective
    have hcard : w ≤ #(W₀.image φ) := by
      rw [Finset.card_image_of_injective W₀ hφ_inj, hW₀card]
      exact hm_er
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨f, hfemb, hfW⟩ := embeds_restrict_iff.mp (hw W hWcard)
    have hmem : ∀ u : U_F, ∃ i ∈ W₀, φ i = f u := fun u ↦
      Finset.mem_image.mp (hWsub (hfW u))
    let f₀ : U_F → Fin m := fun u ↦ Classical.choose (hmem u)
    have hf₀_mem : ∀ u : U_F, f₀ u ∈ W₀ := fun u ↦ (Classical.choose_spec (hmem u)).1
    have hf₀_eq : ∀ u : U_F, φ (f₀ u) = f u := fun u ↦ (Classical.choose_spec (hmem u)).2
    rcases isEmbed_iff.mp hfemb with ⟨hfinj, hfhom⟩
    have hf₀_emb : F.IsEmbed K f₀ := by
      refine isEmbed_iff.mpr ⟨fun u₁ u₂ heq ↦ hfinj ?_, isHom_iff.mpr fun e he ↦ ?_⟩
      · rw [← hf₀_eq u₁, ← hf₀_eq u₂, heq]
      · rw [mem_mapEquiv_edges_iff, mem_edges_restrict_iff]
        have himg : ((e.image f₀).map eM.symm.toEmbedding).map (Function.Embedding.subtype _) =
            e.image f := by
          ext y
          simp only [Finset.mem_map, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype,
            Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
            exact ⟨u, hu, (hf₀_eq u).symm⟩
          · rintro ⟨u, hu, rfl⟩
            exact ⟨eM.symm (f₀ u), ⟨f₀ u, ⟨u, hu, rfl⟩, rfl⟩, hf₀_eq u⟩
        rw [himg]
        exact hfhom.image_mem he
    exact hW₀free (embeds_restrict_iff.mpr ⟨f₀, hf₀_emb, hf₀_mem⟩)
  rcases embeds_iff.mp hK with ⟨g₀, hg₀⟩
  rcases isEmbed_iff.mp hg₀ with ⟨hg₀inj, hg₀hom⟩
  refine ⟨fun x ↦ (eM.symm (g₀ x)).1, isEmbed_iff.mpr ⟨?_, isHom_iff.mpr fun e he ↦ ?_⟩,
    fun x ↦ (eM.symm (g₀ x)).2⟩
  · exact Subtype.val_injective.comp (eM.symm.injective.comp hg₀inj)
  · have heK := hg₀hom.image_mem he
    rw [mem_mapEquiv_edges_iff, mem_edges_restrict_iff] at heK
    have himg : ((e.image g₀).map eM.symm.toEmbedding).map (Function.Embedding.subtype _) =
        e.image (fun x ↦ (eM.symm (g₀ x)).1) := by
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype,
        Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨eM.symm (g₀ x), ⟨g₀ x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    rwa [← himg]

private lemma card_powersetCard_superset_eq {n m v₀ : ℕ} (hvm : v₀ ≤ m)
    {S : Finset (Fin n)} (hS : #S = v₀) :
    #{M ∈ (Finset.univ : Finset (Fin n)).powersetCard m | S ⊆ M} =
      (n - v₀).choose (m - v₀) := by
  have hbij : #{M ∈ (Finset.univ : Finset (Fin n)).powersetCard m | S ⊆ M} =
      #(((Finset.univ : Finset (Fin n)) \ S).powersetCard (m - v₀)) := by
    refine Finset.card_bij (fun M _ ↦ M \ S) ?_ ?_ ?_
    · intro M hM
      rcases Finset.mem_filter.mp hM with ⟨hMm, hSM⟩
      rcases Finset.mem_powersetCard.mp hMm with ⟨hMuniv, hMcard⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hMuniv Subset.rfl, by
        rw [Finset.card_sdiff_of_subset hSM, hMcard, hS]⟩
    · intro M₁ hM₁ M₂ hM₂ heq
      rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hM₁).2,
        ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hM₂).2, heq]
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have hdisj : Disjoint S T := Disjoint.mono_right hTsub disjoint_sdiff_self_right
      refine ⟨S ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset (Finset.subset_univ _) (hTsub.trans Finset.sdiff_subset), ?_⟩,
        Finset.subset_union_left⟩, Finset.union_sdiff_cancel_left hdisj⟩
      rw [Finset.card_union_of_disjoint hdisj, hS, hTcard, Nat.add_sub_of_le hvm]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ, Fintype.card_fin, hS]

private lemma descFactorial_le_card_mul_descFactorial {n m : ℕ} {V : Type*} [Fintype V]
    (ℰ : Finset (V → Fin n)) (hℰ_inj : ∀ g ∈ ℰ, Function.Injective g)
    (hvm : Fintype.card V ≤ m) (hmn : m ≤ n)
    (hcov : ∀ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      ∃ g ∈ ℰ, ∀ x : V, g x ∈ M) :
    n.descFactorial (Fintype.card V) ≤ #ℰ * m.descFactorial (Fintype.card V) := by
  classical
  set v₀ : ℕ := Fintype.card V
  have hdouble : n.choose m ≤ #ℰ * (n - v₀).choose (m - v₀) := by
    have hstep1 : ∀ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        1 ≤ ∑ g ∈ ℰ, (if ∀ x : V, g x ∈ M then 1 else 0) := by
      intro M hM
      obtain ⟨g, hgℰ, hgM⟩ := hcov M hM
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      exact Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hgℰ, hgM⟩⟩
    have hsum1 : n.choose m ≤
        ∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ∑ g ∈ ℰ, (if ∀ x : V, g x ∈ M then 1 else 0) := by
      calc n.choose m
          = #((Finset.univ : Finset (Fin n)).powersetCard m) := by simp
        _ = ∑ _M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum hstep1
    rw [Finset.sum_comm] at hsum1
    have hfiber : ∀ g ∈ ℰ,
        (∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          if ∀ x : V, g x ∈ M then 1 else 0) = (n - v₀).choose (m - v₀) := by
      intro g hg
      have hS : #(Finset.univ.image g) = v₀ := by
        rw [Finset.card_image_of_injective _ (hℰ_inj g hg), Finset.card_univ]
      have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard m).filter
            (fun M ↦ ∀ x : V, g x ∈ M) =
          ((Finset.univ : Finset (Fin n)).powersetCard m).filter
            (fun M ↦ Finset.univ.image g ⊆ M) := by
        ext M
        simp only [Finset.mem_filter, Finset.image_subset_iff, Finset.mem_univ, true_implies]
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, hfilt]
      exact card_powersetCard_superset_eq hvm hS
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hsum1
    exact hsum1
  have hmul : n.choose m * m.choose v₀ ≤
      #ℰ * (n - v₀).choose (m - v₀) * m.choose v₀ :=
    Nat.mul_le_mul_right _ hdouble
  rw [Nat.choose_mul hvm] at hmul
  have hpos : 0 < (n - v₀).choose (m - v₀) := Nat.choose_pos (by omega)
  have hmul' : n.choose v₀ * (n - v₀).choose (m - v₀) ≤
      (#ℰ * m.choose v₀) * (n - v₀).choose (m - v₀) := by
    calc n.choose v₀ * (n - v₀).choose (m - v₀)
        ≤ #ℰ * (n - v₀).choose (m - v₀) * m.choose v₀ := hmul
      _ = (#ℰ * m.choose v₀) * (n - v₀).choose (m - v₀) := by ring
  have hchoose : n.choose v₀ ≤ #ℰ * m.choose v₀ := Nat.le_of_mul_le_mul_right hmul' hpos
  have hfac := Nat.mul_le_mul_right v₀.factorial hchoose
  have hn_desc : n.choose v₀ * v₀.factorial = n.descFactorial v₀ := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hm_desc : m.choose v₀ * v₀.factorial = m.descFactorial v₀ := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  calc n.descFactorial v₀
      = n.choose v₀ * v₀.factorial := hn_desc.symm
    _ ≤ (#ℰ * m.choose v₀) * v₀.factorial := hfac
    _ = #ℰ * (m.choose v₀ * v₀.factorial) := by ring
    _ = #ℰ * m.descFactorial v₀ := by rw [hm_desc]

private lemma half_pow_le_descFactorial_real {n v₀ : ℕ} (h2v : 2 * v₀ ≤ n) :
    ((n : ℝ) / 2) ^ v₀ ≤ (n.descFactorial v₀ : ℝ) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hterm : ∀ i ∈ Finset.range v₀, ((n : ℝ) / 2) ≤ ((n - i : ℕ) : ℝ) := by
    intro i hi
    have hiv : i < v₀ := Finset.mem_range.mp hi
    have hin : i ≤ n := by omega
    rw [Nat.cast_sub hin]
    have hi_real : (i : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 * i : ℕ) ≤ n := by omega
      have : (2 : ℝ) * (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hprod : (∏ _i ∈ Finset.range v₀, ((n : ℝ) / 2)) ≤
      ∏ i ∈ Finset.range v₀, ((n - i : ℕ) : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm
  rwa [Finset.prod_const, Finset.card_range] at hprod

private lemma embeds_blowupInsert_of_pigeonhole {r n w : ℕ} {U_F V : Type*}
    [Fintype U_F] [Nonempty U_F] [Fintype V]
    {F : UniformHypergraph r U_F} {H' : UniformHypergraph r V} {v : V}
    {H : UniformHypergraph r (Fin n)} (hn : 1 ≤ n) (hw_pos : 1 ≤ w)
    (hw : ∀ W : Finset (Fin n), #W = w → F.Embeds (H.restrict W))
    (ℰ : Finset (V → Fin n)) (hℰ : ∀ g ∈ ℰ, H'.IsEmbed H g)
    (hcard : n ^ (Fintype.card V - 1) * w ≤ #ℰ) :
    (blowupInsert H' v F).Embeds H := by
  classical
  set V' := {x : V // x ≠ v}
  let restrictV : (V → Fin n) → (V' → Fin n) := fun g x ↦ g x.1
  set ℰ' : Finset (V' → Fin n) := ℰ.image restrictV
  have hℰ_pos : 0 < #ℰ := by
    have h1 : 1 ≤ n ^ (Fintype.card V - 1) * w :=
      Nat.mul_pos (Nat.pow_pos hn) hw_pos
    omega
  have hℰ'_ne : ℰ'.Nonempty := Finset.image_nonempty.mpr (Finset.card_pos.mp hℰ_pos)
  have hcard_V' : Fintype.card V' = Fintype.card V - 1 := by
    change Fintype.card {x : V // ¬ x = v} = Fintype.card V - 1
    rw [Fintype.card_subtype_compl (· = v), Fintype.card_subtype_eq v]
  have hℰ'_le : #ℰ' ≤ n ^ (Fintype.card V - 1) := by
    calc #ℰ' ≤ Fintype.card (V' → Fin n) := Finset.card_le_univ ℰ'
      _ = n ^ Fintype.card V' := by simp
      _ = n ^ (Fintype.card V - 1) := by rw [hcard_V']
  have hsum : #ℰ = ∑ g' ∈ ℰ', #(ℰ.filter (fun g ↦ restrictV g = g')) := by
    simpa [ℰ'] using Finset.card_eq_sum_card_fiberwise (s := ℰ) (f := restrictV)
      (fun g hg ↦ Finset.mem_image_of_mem restrictV hg)
  have hex : ∃ g' ∈ ℰ', w ≤ #((ℰ.filter (fun g ↦ restrictV g = g')).image (fun g ↦ g v)) := by
    by_contra hlt
    push Not at hlt
    have hlt_fib : ∀ g' ∈ ℰ', #(ℰ.filter (fun g ↦ restrictV g = g')) < w := by
      intro g' hg'
      have hinj : Set.InjOn (fun g : V → Fin n ↦ g v)
          (ℰ.filter (fun g ↦ restrictV g = g')) := by
        intro g₁ hg₁ g₂ hg₂ heqv
        have h1 : restrictV g₁ = g' := (Finset.mem_filter.mp hg₁).2
        have h2 : restrictV g₂ = g' := (Finset.mem_filter.mp hg₂).2
        funext x
        by_cases hxv : x = v
        · subst hxv; exact heqv
        · exact congr_fun (h1.trans h2.symm) ⟨x, hxv⟩
      rw [← Finset.card_image_of_injOn hinj]
      exact hlt g' hg'
    have hstrict : #ℰ < ∑ _g' ∈ ℰ', w := by
      rw [hsum]
      exact Finset.sum_lt_sum_of_nonempty hℰ'_ne hlt_fib
    rw [Finset.sum_const, smul_eq_mul] at hstrict
    have hle : #ℰ' * w ≤ n ^ (Fintype.card V - 1) * w := Nat.mul_le_mul_right w hℰ'_le
    omega
  obtain ⟨g', -, hg'w⟩ := hex
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hg'w
  obtain ⟨f, hfemb, hfW⟩ := embeds_restrict_iff.mp (hw W hWcard)
  have hmem : ∀ u : U_F, ∃ g ∈ ℰ, restrictV g = g' ∧ g v = f u := fun u ↦ by
    rcases Finset.mem_image.mp (hWsub (hfW u)) with ⟨g, hgfilt, hgv⟩
    rcases Finset.mem_filter.mp hgfilt with ⟨hgℰ, hgres⟩
    exact ⟨g, hgℰ, hgres, hgv⟩
  let gExt : U_F → (V → Fin n) := fun u ↦ Classical.choose (hmem u)
  have hgExt_emb : ∀ u : U_F, H'.IsEmbed H (gExt u) := fun u ↦
    hℰ _ (Classical.choose_spec (hmem u)).1
  have hgExt_res : ∀ u : U_F, restrictV (gExt u) = g' := fun u ↦
    (Classical.choose_spec (hmem u)).2.1
  have hgExt_v : ∀ u : U_F, gExt u v = f u := fun u ↦
    (Classical.choose_spec (hmem u)).2.2
  let ψ : (V' ⊕ U_F) → Fin n
    | Sum.inl x => g' x
    | Sum.inr u => f u
  have hψ_inl : ∀ (u : U_F) (x : V'), ψ (Sum.inl x) = gExt u x.1 := fun u x ↦
    (congr_fun (hgExt_res u) x).symm
  rcases isEmbed_iff.mp hfemb with ⟨hfinj, hfhom⟩
  refine embeds_iff.mpr ⟨ψ, isEmbed_iff.mpr ⟨?_, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  · intro z₁ z₂ heq
    let u₀ : U_F := Classical.arbitrary U_F
    rcases z₁ with x₁ | u₁ <;> rcases z₂ with x₂ | u₂
    · have h1 : gExt u₀ x₁.1 = gExt u₀ x₂.1 :=
        (hψ_inl u₀ x₁).symm.trans (heq.trans (hψ_inl u₀ x₂))
      exact congrArg Sum.inl (Subtype.ext ((isEmbed_iff.mp (hgExt_emb u₀)).1 h1))
    · have h1 : gExt u₂ x₁.1 = gExt u₂ v :=
        (hψ_inl u₂ x₁).symm.trans (heq.trans (hgExt_v u₂).symm)
      exact False.elim (x₁.2 ((isEmbed_iff.mp (hgExt_emb u₂)).1 h1))
    · have h1 : gExt u₁ v = gExt u₁ x₂.1 :=
        (hgExt_v u₁).trans (heq.trans (hψ_inl u₁ x₂))
      exact False.elim (x₂.2 ((isEmbed_iff.mp (hgExt_emb u₁)).1 h1).symm)
    · exact congrArg Sum.inr (hfinj heq)
  · rcases mem_edges_blowupInsert_iff.mp he with ⟨her, heH'⟩ | ⟨e₀, he₀F, rfl⟩
    · have hinj_proj : Set.InjOn (blowupProj (W := U_F) v) e := by
        rw [← Finset.card_image_iff, H'.edge_card _ heH', her]
      by_cases hex_inr : ∃ u : U_F, Sum.inr u ∈ e
      · obtain ⟨u, hu⟩ := hex_inr
        have heq_img : e.image ψ = (e.image (blowupProj v)).image (gExt u) := by
          rw [Finset.image_image]
          refine Finset.image_congr fun z hz ↦ ?_
          dsimp only [Function.comp]
          rcases z with x | u'
          · rw [blowupProj_inl]
            exact hψ_inl u x
          · have hu' : u' = u :=
              Sum.inr.inj (hinj_proj hz hu (by rw [blowupProj_inr, blowupProj_inr]))
            subst hu'
            rw [blowupProj_inr]
            exact (hgExt_v u').symm
        rw [heq_img]
        exact (isEmbed_iff.mp (hgExt_emb u)).2.image_mem heH'
      · let u₀ : U_F := Classical.arbitrary U_F
        have heq_img : e.image ψ = (e.image (blowupProj v)).image (gExt u₀) := by
          rw [Finset.image_image]
          refine Finset.image_congr fun z hz ↦ ?_
          dsimp only [Function.comp]
          rcases z with x | u'
          · rw [blowupProj_inl]
            exact hψ_inl u₀ x
          · exact False.elim (hex_inr ⟨u', hz⟩)
        rw [heq_img]
        exact (isEmbed_iff.mp (hgExt_emb u₀)).2.image_mem heH'
    · have heq_img : (e₀.map Function.Embedding.inr).image ψ = e₀.image f := by
        ext y
        simp [ψ]
      rw [heq_img]
      exact hfhom.image_mem he₀F

private lemma erdosRogersNumber_ge_pow_of_isCanonIteratedBlowup
    {r : ℕ} {U_F : Type u} [Fintype U_F] [Nonempty U_F]
    {F : UniformHypergraph r U_F} {V : Type u} {B : UniformHypergraph r V}
    (hB : IsCanonIteratedBlowup F B) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (n : ℝ) ^ c ≤ (erdosRogersNumber F B n : ℝ) := by
  classical
  induction hB with
  | base =>
    refine ⟨1, zero_lt_one, le_rfl, 0, fun n _ ↦ ?_⟩
    rw [erdosRogersNumber_self_eq, Real.rpow_one]
  | @step V H' hH' v ih =>
    have hfinV : Finite V := hH'.finite
    have : Fintype V := Fintype.ofFinite V
    set v₀ : ℕ := Fintype.card V
    have hv₀_pos : 1 ≤ v₀ := Fintype.card_pos_iff.mpr ⟨v⟩
    rcases ih with ⟨c', hc'0, hc'1, N₀', hN₀'⟩
    let c₁ : ℝ := min (c' / 2) (1 / (2 * (v₀ : ℝ) / c' + 2))
    have hc₁0 : 0 < c₁ := lt_min (by positivity) (by positivity)
    have hc₁_half : c₁ ≤ c' / 2 := min_le_left _ _
    have hc₁_bound : c₁ ≤ 1 / (2 * (v₀ : ℝ) / c' + 2) := min_le_right _ _
    have hc₁1 : c₁ ≤ 1 := hc₁_half.trans (by linarith)
    let C : ℝ := 2 * ((2 : ℝ) ^ (1 + 1 / c')) ^ v₀
    have hC_pos : 0 < C := by positivity
    let M₀ : ℕ := max N₀' v₀
    let N₁ : ℕ := Nat.ceil ((M₀ : ℝ) ^ (c' / c₁)) + 1
    let N₂ : ℕ := (Nat.ceil ((2 : ℝ) ^ (1 / c'))) ^ 2 + 1
    let N₃ : ℕ := (Nat.ceil (C * (2 : ℝ) ^ v₀)) ^ 2 + 1
    let N₀ : ℕ := max (max N₁ N₂) (max N₃ (2 * v₀))
    refine ⟨c₁, hc₁0, hc₁1, N₀, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hn3 : N₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hn4 : 2 * v₀ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hn_pos : 1 ≤ n := by omega
    have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    let w : ℕ := Nat.ceil ((n : ℝ) ^ c₁)
    let m : ℕ := Nat.ceil ((w : ℝ) ^ (1 / c'))
    have hnc₁_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ c₁ := Real.one_le_rpow hn_one hc₁0.le
    have hw_pos : 1 ≤ w := Nat.one_le_cast.mp (hnc₁_ge1.trans (Nat.le_ceil _))
    have hw_rpos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
    have hw_one : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_pos
    have hw_le_n : w ≤ n := by
      refine Nat.ceil_le.mpr ?_
      calc (n : ℝ) ^ c₁ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_one hc₁1
        _ = (n : ℝ) := Real.rpow_one _
    have hw_upper : (w : ℝ) ≤ 2 * (n : ℝ) ^ c₁ := by
      have hlt : (w : ℝ) < (n : ℝ) ^ c₁ + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hM₀_le_m : M₀ ≤ m := by
      have hceil1 : (M₀ : ℝ) ^ (c' / c₁) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hn1)
      have hpow1 : ((M₀ : ℝ) ^ (c' / c₁)) ^ (c₁ / c') ≤ (n : ℝ) ^ (c₁ / c') :=
        Real.rpow_le_rpow (by positivity) hceil1 (by positivity)
      have hcancel1 : ((M₀ : ℝ) ^ (c' / c₁)) ^ (c₁ / c') = (M₀ : ℝ) := by
        rw [← Real.rpow_mul (by positivity), div_mul_div_cancel₀ hc₁0.ne',
          div_self hc'0.ne', Real.rpow_one]
      rw [hcancel1] at hpow1
      have hpow2 : (n : ℝ) ^ (c₁ / c') ≤ (w : ℝ) ^ (1 / c') := by
        calc (n : ℝ) ^ (c₁ / c')
            = ((n : ℝ) ^ c₁) ^ (1 / c') := by
              rw [← Real.rpow_mul hn_rpos.le]; congr 1; ring
          _ ≤ (w : ℝ) ^ (1 / c') :=
            Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by positivity)
      have hm_ge : (M₀ : ℝ) ≤ (m : ℝ) := hpow1.trans (hpow2.trans (Nat.le_ceil _))
      exact_mod_cast hm_ge
    have hN₀'_le_m : N₀' ≤ m := (le_max_left _ _).trans hM₀_le_m
    have hv₀_le_m : v₀ ≤ m := (le_max_right _ _).trans hM₀_le_m
    have hm_pos : 1 ≤ m := hv₀_pos.trans hv₀_le_m
    have hw_le_mc' : w ≤ erdosRogersNumber F H' m := by
      have h1 : (w : ℝ) ≤ (m : ℝ) ^ c' := by
        have hpow := Real.rpow_le_rpow (by positivity) (Nat.le_ceil ((w : ℝ) ^ (1 / c'))) hc'0.le
        have hcancel : ((w : ℝ) ^ (1 / c')) ^ c' = (w : ℝ) := by
          rw [← Real.rpow_mul hw_rpos.le, one_div_mul_cancel hc'0.ne', Real.rpow_one]
        rwa [hcancel] at hpow
      have h2 := hN₀' m hN₀'_le_m
      exact_mod_cast h1.trans h2
    have hm_le_n : m ≤ n := by
      refine Nat.ceil_le.mpr ?_
      have hc₁c' : c₁ / c' ≤ 1 / 2 := by
        rw [div_le_iff₀ hc'0]
        linarith
      have hsqrt2 : (2 : ℝ) ^ (1 / c') ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        set A := Nat.ceil ((2 : ℝ) ^ (1 / c'))
        have hAn_nat : A ^ 2 ≤ n := Nat.le_of_succ_le hn2
        have hAn : (A : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hAn_nat
        have hApow := Real.rpow_le_rpow (by positivity) hAn (by positivity : (0 : ℝ) ≤ 1 / 2)
        have hAeq : ((A : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = (A : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [hAeq] at hApow
        exact (Nat.le_ceil _).trans hApow
      calc (w : ℝ) ^ (1 / c')
          ≤ (2 * (n : ℝ) ^ c₁) ^ (1 / c') :=
            Real.rpow_le_rpow hw_rpos.le hw_upper (by positivity)
        _ = (2 : ℝ) ^ (1 / c') * ((n : ℝ) ^ c₁) ^ (1 / c') := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
        _ = (2 : ℝ) ^ (1 / c') * (n : ℝ) ^ (c₁ / c') := by
            rw [← Real.rpow_mul hn_rpos.le]; congr 2; ring
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul hsqrt2 (Real.rpow_le_rpow_of_exponent_le hn_one hc₁c')
              (by positivity) (by positivity)
        _ = (n : ℝ) := by
            rw [← Real.rpow_add hn_rpos]; norm_num
    have hm_upper : (m : ℝ) ≤ (2 : ℝ) ^ (1 + 1 / c') * (n : ℝ) ^ (c₁ / c') := by
      have hw1c' : (1 : ℝ) ≤ (w : ℝ) ^ (1 / c') := Real.one_le_rpow hw_one (by positivity)
      have hlt : (m : ℝ) < (w : ℝ) ^ (1 / c') + 1 := Nat.ceil_lt_add_one (by positivity)
      have hm2 : (m : ℝ) ≤ 2 * (w : ℝ) ^ (1 / c') := by linarith
      calc (m : ℝ)
          ≤ 2 * (2 * (n : ℝ) ^ c₁) ^ (1 / c') :=
            hm2.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hw_rpos.le hw_upper (by positivity)) (by positivity))
        _ = 2 * ((2 : ℝ) ^ (1 / c') * ((n : ℝ) ^ c₁) ^ (1 / c')) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
        _ = ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / c')) * (n : ℝ) ^ (c₁ / c') := by
            rw [← Real.rpow_mul hn_rpos.le, Real.rpow_one]; ring
        _ = (2 : ℝ) ^ (1 + 1 / c') * (n : ℝ) ^ (c₁ / c') := by
            rw [← Real.rpow_add (by positivity)]
    have hexp_bound : (v₀ : ℝ) - 1 + c₁ + (v₀ : ℝ) * (c₁ / c') ≤ (v₀ : ℝ) - 1 / 2 := by
      have hprod : c₁ * (1 + (v₀ : ℝ) / c') ≤ 1 / 2 := by
        have hpos_d : 0 < 2 * (v₀ : ℝ) / c' + 2 := by positivity
        calc c₁ * (1 + (v₀ : ℝ) / c')
            ≤ (1 / (2 * (v₀ : ℝ) / c' + 2)) * (1 + (v₀ : ℝ) / c') :=
              mul_le_mul_of_nonneg_right hc₁_bound (by positivity)
          _ = 1 / 2 := by field_simp; ring
      have heq : (v₀ : ℝ) - 1 + c₁ + (v₀ : ℝ) * (c₁ / c') =
          (v₀ : ℝ) - 1 + c₁ * (1 + (v₀ : ℝ) / c') := by ring
      linarith
    have hmain_ineq : (n : ℝ) ^ (v₀ - 1) * (w : ℝ) * (m : ℝ) ^ v₀ ≤ ((n : ℝ) / 2) ^ v₀ := by
      have hsqrtC : C * (2 : ℝ) ^ v₀ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        set A := Nat.ceil (C * (2 : ℝ) ^ v₀)
        have hAn_nat : A ^ 2 ≤ n := Nat.le_of_succ_le hn3
        have hAn : (A : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hAn_nat
        have hApow := Real.rpow_le_rpow (by positivity) hAn (by positivity : (0 : ℝ) ≤ 1 / 2)
        have hAeq : ((A : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = (A : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [hAeq] at hApow
        exact (Nat.le_ceil _).trans hApow
      have hv1 : ((v₀ - 1 : ℕ) : ℝ) = (v₀ : ℝ) - 1 := by
        rw [Nat.cast_sub hv₀_pos, Nat.cast_one]
      have hLHS1 : (n : ℝ) ^ (v₀ - 1) * (w : ℝ) * (m : ℝ) ^ v₀ ≤
          C * (n : ℝ) ^ ((v₀ : ℝ) - 1 + c₁ + (v₀ : ℝ) * (c₁ / c')) := by
        calc (n : ℝ) ^ (v₀ - 1) * (w : ℝ) * (m : ℝ) ^ v₀
            ≤ (n : ℝ) ^ (v₀ - 1) * (2 * (n : ℝ) ^ c₁) *
                ((2 : ℝ) ^ (1 + 1 / c') * (n : ℝ) ^ (c₁ / c')) ^ v₀ := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hw_upper (by positivity))
                (pow_le_pow_left₀ (by positivity) hm_upper _) (by positivity) (by positivity)
          _ = C * ((n : ℝ) ^ ((v₀ - 1 : ℕ) : ℝ) * (n : ℝ) ^ c₁ *
                ((n : ℝ) ^ (c₁ / c')) ^ (v₀ : ℝ)) := by
              simp only [C, mul_pow, Real.rpow_natCast]
              ring
          _ = C * ((n : ℝ) ^ ((v₀ : ℝ) - 1) * (n : ℝ) ^ c₁ *
                (n : ℝ) ^ ((v₀ : ℝ) * (c₁ / c'))) := by
              rw [hv1, ← Real.rpow_mul hn_rpos.le, mul_comm (c₁ / c') (v₀ : ℝ)]
          _ = C * (n : ℝ) ^ ((v₀ : ℝ) - 1 + c₁ + (v₀ : ℝ) * (c₁ / c')) := by
              rw [← Real.rpow_add hn_rpos, ← Real.rpow_add hn_rpos]
      have hLHS2 : C * (n : ℝ) ^ ((v₀ : ℝ) - 1 + c₁ + (v₀ : ℝ) * (c₁ / c')) ≤
          C * (n : ℝ) ^ ((v₀ : ℝ) - 1 / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_one hexp_bound) hC_pos.le
      have hLHS3 : C * (n : ℝ) ^ ((v₀ : ℝ) - 1 / 2) ≤ ((n : ℝ) / 2) ^ v₀ := by
        calc C * (n : ℝ) ^ ((v₀ : ℝ) - 1 / 2)
            = (C * (2 : ℝ) ^ v₀) * (n : ℝ) ^ ((v₀ : ℝ) - 1 / 2) / (2 : ℝ) ^ v₀ := by
              field_simp
          _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ ((v₀ : ℝ) - 1 / 2) / (2 : ℝ) ^ v₀ := by
              refine div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hsqrtC (by positivity)) (by positivity)
          _ = (n : ℝ) ^ (v₀ : ℝ) / (2 : ℝ) ^ v₀ := by
              rw [← Real.rpow_add hn_rpos]
              congr 2; ring
          _ = ((n : ℝ) / 2) ^ v₀ := by
              rw [Real.rpow_natCast, div_pow]
      exact hLHS1.trans (hLHS2.trans hLHS3)
    have hw_er : w ≤ erdosRogersNumber F (blowupInsert H' v F) n := by
      refine le_erdosRogersNumber_of_forall F (blowupInsert H' v F) hw_le_n fun H hH ↦ ?_
      by_contra hforb
      push Not at hforb
      set ℰ : Finset (V → Fin n) := Finset.univ.filter (fun g ↦ H'.IsEmbed H g)
      have hℰ_inj : ∀ g ∈ ℰ, Function.Injective g := fun g hg ↦
        (isEmbed_iff.mp (Finset.mem_filter.mp hg).2).1
      have hdouble := descFactorial_le_card_mul_descFactorial ℰ hℰ_inj hv₀_le_m hm_le_n
        fun M hM ↦ by
          rcases Finset.mem_powersetCard.mp hM with ⟨_, hMcard⟩
          obtain ⟨g, hg, hgM⟩ :=
            exists_embed_of_le_erdosRogersNumber (fun W hW ↦ hforb W hW) hw_le_mc' hMcard
          exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩, hgM⟩
      have hdouble_real : ((n : ℝ) / 2) ^ v₀ ≤ (#ℰ : ℝ) * (m : ℝ) ^ v₀ := by
        have h1 := half_pow_le_descFactorial_real hn4
        have h2 : (n.descFactorial v₀ : ℝ) ≤ (#ℰ : ℝ) * (m.descFactorial v₀ : ℝ) := by
          exact_mod_cast hdouble
        have h3 : (m.descFactorial v₀ : ℝ) ≤ (m : ℝ) ^ v₀ := by
          exact_mod_cast Nat.descFactorial_le_pow m v₀
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      have hm_pow_pos : (0 : ℝ) < (m : ℝ) ^ v₀ := by positivity
      have hℰ_real : (n : ℝ) ^ (v₀ - 1) * (w : ℝ) ≤ (#ℰ : ℝ) :=
        le_of_mul_le_mul_right (hmain_ineq.trans hdouble_real) hm_pow_pos
      have hℰ_nat : n ^ (v₀ - 1) * w ≤ #ℰ := by exact_mod_cast hℰ_real
      have hℰ_emb : ∀ g ∈ ℰ, H'.IsEmbed H g := fun g hg ↦ (Finset.mem_filter.mp hg).2
      exact hH (embeds_blowupInsert_of_pigeonhole hn_pos hw_pos hforb ℰ hℰ_emb hℰ_nat)
    have hnw : (n : ℝ) ^ c₁ ≤ (w : ℝ) := Nat.le_ceil _
    exact hnw.trans (by exact_mod_cast hw_er)

/-- Polynomial Erdős–Rogers lower bound for subgraphs of iterated blowups: if $r \ge 2$ and $G$
is a subgraph of an $F$-iterated blowup, then there exist $c > 0$ and $N_0$ such that for all
$n \ge N_0$, $n^c \le f_{F, G}(n)$. -/
theorem erdosRogersNumber_ge_pow_of_isSubgraphOfIteratedBlowup
    {r : ℕ} (hr : 2 ≤ r) {U_F U_G : Type*} [Fintype U_F]
    {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G}
    (hG : IsSubgraphOfIteratedBlowup F G) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (n : ℝ) ^ c ≤ (erdosRogersNumber F G n : ℝ) := by
  classical
  by_cases hne : Nonempty U_F
  · rw [isSubgraphOfIteratedBlowup_def] at hG
    rcases hG with ⟨V, B, hB, hGB⟩
    let instDecV : DecidableEq V := fun a b ↦ Classical.propDecidable (a = b)
    obtain ⟨c, hc0, _, N₀, hN₀⟩ := erdosRogersNumber_ge_pow_of_isCanonIteratedBlowup hB
    have hant := @erdosRogersNumber_antitone_right r U_F U_G V instDecV F G B hGB
    refine ⟨c, hc0, N₀, fun n hn ↦ ?_⟩
    exact (hN₀ n hn).trans (by exact_mod_cast hant n)
  · rw [not_nonempty_iff] at hne
    refine ⟨1, zero_lt_one, 0, fun n _ ↦ ?_⟩
    rw [erdosRogersNumber_eq_self_of_isEmpty hr hG n, Real.rpow_one]

end LowerBounds

/-! ### 2. Rank-2 universality -/

section RankTwo

private lemma complete_embeds_isCanonIteratedBlowup_two {U_F : Type u} [Fintype U_F]
    {F : UniformHypergraph 2 U_F} (hF : F.edges.Nonempty) (k : ℕ) :
    ∃ (V : Type u) (instDecV : DecidableEq V) (B : UniformHypergraph 2 V),
      IsCanonIteratedBlowup F B ∧ @UniformHypergraph.Embeds 2 (Fin k) V instDecV
        (complete 2 (Fin k)) B := by
  classical
  let instDecUF : DecidableEq U_F := fun a b ↦ Classical.propDecidable (a = b)
  obtain ⟨e₀, he₀⟩ := hF
  obtain ⟨a, b, hab, he₀_eq⟩ := Finset.card_eq_two.mp (F.edge_card e₀ he₀)
  have hab_F : ({a, b} : Finset U_F) ∈ F.edges := he₀_eq ▸ he₀
  induction k with
  | zero =>
    refine ⟨U_F, instDecUF, F, IsCanonIteratedBlowup.base, embeds_iff.mpr ⟨Fin.elim0,
      isEmbed_iff.mpr ⟨fun x ↦ x.elim0, isHom_iff.mpr fun e he ↦ by
        have h2 : #e = 2 := (complete 2 (Fin 0)).edge_card e he
        have h0 : #e = 0 := Finset.eq_empty_of_isEmpty e |>.symm ▸ rfl
        omega⟩⟩⟩
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨U_F, instDecUF, F, IsCanonIteratedBlowup.base, embeds_iff.mpr ⟨fun _ ↦ a,
        isEmbed_iff.mpr ⟨fun (x y : Fin 1) _ ↦ by
          have hx := x.2
          have hy := y.2
          exact Fin.ext (by omega), isHom_iff.mpr fun e he ↦ by
          have h2 : #e = 2 := (complete 2 (Fin 1)).edge_card e he
          have h1 : #e ≤ 1 := (Finset.card_le_univ e).trans (by simp)
          omega⟩⟩⟩
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      obtain ⟨V, instDecV, B, hB, hcomp⟩ := ih
      rcases @embeds_iff 2 (Fin k) V instDecV _ _ |>.mp hcomp with ⟨f, hf⟩
      rcases @isEmbed_iff 2 (Fin k) V instDecV _ _ _ |>.mp hf with ⟨hfinj, hfhom⟩
      let i₀ : Fin k := ⟨0, hk_pos⟩
      let v : V := f i₀
      let instDecNew : DecidableEq ({x : V // x ≠ v} ⊕ U_F) :=
        @instDecidableEqSum _ _ (@Subtype.instDecidableEq _ _ instDecV) instDecUF
      refine ⟨{x : V // x ≠ v} ⊕ U_F, instDecNew, blowupInsert B v F,
        IsCanonIteratedBlowup.step hB v, ?_⟩
      let g : Fin (k + 1) → ({x : V // x ≠ v} ⊕ U_F) :=
        Fin.lastCases (Sum.inr b) fun i ↦
          if hi : i = i₀ then Sum.inr a
          else Sum.inl ⟨f i, fun h ↦ hi (hfinj h)⟩
      let projIdx : Fin (k + 1) → Fin k := Fin.lastCases i₀ id
      have hproj_eq : ∀ j : Fin (k + 1), blowupProj v (g j) = f (projIdx j) := by
        intro j
        induction j using Fin.lastCases with
        | last => simp [g, projIdx, v]
        | cast i =>
          simp only [g, projIdx, Fin.lastCases_castSucc, id_eq]
          split_ifs with hi
          · simp [hi, v]
          · simp
      have hginj : Function.Injective g := by
        intro j₁ j₂ heq
        induction j₁ using Fin.lastCases with
        | last =>
          induction j₂ using Fin.lastCases with
          | last => rfl
          | cast i₂ =>
            simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at heq
            split_ifs at heq with hi₂
            exact False.elim (hab (Sum.inr.inj heq).symm)
        | cast i₁ =>
          induction j₂ using Fin.lastCases with
          | last =>
            simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at heq
            split_ifs at heq with hi₁
            exact False.elim (hab (Sum.inr.inj heq))
          | cast i₂ =>
            simp only [g, Fin.lastCases_castSucc] at heq
            split_ifs at heq with hi₁ hi₂
            · exact congrArg Fin.castSucc (hi₁.trans hi₂.symm)
            · have heqv : f i₁ = f i₂ := congrArg Subtype.val (Sum.inl.inj heq)
              exact congrArg Fin.castSucc (hfinj heqv)
      refine @embeds_iff 2 (Fin (k + 1)) _ instDecNew _ _ |>.mpr ⟨g,
        @isEmbed_iff 2 (Fin (k + 1)) _ instDecNew _ _ _ |>.mpr ⟨hginj,
          @isHom_iff 2 _ (Fin (k + 1)) instDecNew _ _ _ |>.mpr fun e he ↦ ?_⟩⟩
      obtain ⟨j₁, j₂, hjne, rfl⟩ :=
        Finset.card_eq_two.mp ((complete 2 (Fin (k + 1))).edge_card e he)
      have hpair : ({j₁, j₂} : Finset (Fin (k + 1))) = {i₀.castSucc, Fin.last k} ∨
          projIdx j₁ ≠ projIdx j₂ := by
        by_cases hp : projIdx j₁ = projIdx j₂
        · left
          have hmem_pair : ∀ j : Fin (k + 1),
              projIdx j = i₀ ↔ j = i₀.castSucc ∨ j = Fin.last k := by
            intro j
            induction j using Fin.lastCases with
            | last => simp [projIdx]
            | cast i => simp [projIdx]
          have hinj_not_i₀ : ∀ j₁ j₂ : Fin (k + 1),
              projIdx j₁ = projIdx j₂ → projIdx j₁ ≠ i₀ → j₁ = j₂ := by
            intro a₁ a₂ ha ha0
            induction a₁ using Fin.lastCases with
            | last =>
              simp only [projIdx, Fin.lastCases_last] at ha0
              exact False.elim (ha0 rfl)
            | cast x₁ =>
              induction a₂ using Fin.lastCases with
              | last =>
                simp only [projIdx, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq] at ha ha0
                exact False.elim (ha0 ha)
              | cast x₂ =>
                simp only [projIdx, Fin.lastCases_castSucc, id_eq] at ha
                rw [ha]
          have hi₀1 : projIdx j₁ = i₀ := by
            by_contra hne0
            exact hjne (hinj_not_i₀ j₁ j₂ hp hne0)
          have hi₀2 : projIdx j₂ = i₀ := hp.symm.trans hi₀1
          rcases (hmem_pair j₁).mp hi₀1 with rfl | rfl <;>
            rcases (hmem_pair j₂).mp hi₀2 with hj₂ | hj₂
          · exact False.elim (hjne hj₂.symm)
          · rw [hj₂]
          · rw [hj₂, Finset.pair_comm]
          · exact False.elim (hjne hj₂.symm)
        · exact Or.inr hp
      rcases hpair with hpair | hp
      · rw [hpair, Finset.image_insert, Finset.image_singleton,
          @mem_edges_blowupInsert_iff 2 V U_F instDecV]
        right
        refine ⟨{a, b}, hab_F, ?_⟩
        have hgi0 : g i₀.castSucc = Sum.inr a := by simp [g, Fin.lastCases_castSucc]
        have hglast : g (Fin.last k) = Sum.inr b := by simp [g, Fin.lastCases_last]
        rw [Finset.insert_eq, Finset.insert_eq]
        ext z
        simp only [Finset.mem_map, Function.Embedding.inr_apply, Finset.mem_union,
          Finset.mem_singleton, hgi0, hglast]
        constructor
        · rintro ⟨u, rfl | rfl, rfl⟩ <;> simp
        · rintro (rfl | rfl)
          · exact ⟨a, Or.inl rfl, rfl⟩
          · exact ⟨b, Or.inr rfl, rfl⟩
      · rw [Finset.image_insert, Finset.image_singleton,
          @mem_edges_blowupInsert_iff 2 V U_F instDecV]
        left
        refine ⟨Finset.card_pair (hginj.ne hjne), ?_⟩
        rw [Finset.image_insert, Finset.image_singleton, hproj_eq j₁, hproj_eq j₂]
        have he_k : ({projIdx j₁, projIdx j₂} : Finset (Fin k)) ∈ (complete 2 (Fin k)).edges :=
          mem_edges_complete.mpr (Finset.card_pair hp)
        have h1 := @IsHom.image_mem 2 V (Fin k) instDecV (complete 2 (Fin k)) B f hfhom
          {projIdx j₁, projIdx j₂} he_k
        simpa [Finset.image_insert, Finset.image_singleton] using h1

/-- For $r = 2$, if $F$ has at least one edge, then every finite graph $G$ is a subgraph of an
$F$-iterated blowup. -/
theorem isSubgraphOfIteratedBlowup_of_rank_two
    {U_F U_G : Type*} [Fintype U_F] [Finite U_G]
    {F : UniformHypergraph 2 U_F} (hF : F.edges.Nonempty)
    (G : UniformHypergraph 2 U_G) :
    IsSubgraphOfIteratedBlowup F G := by
  classical
  have : Fintype U_G := Fintype.ofFinite U_G
  rw [isSubgraphOfIteratedBlowup_def]
  obtain ⟨V, instDecV, B, hB, hcomp⟩ :=
    complete_embeds_isCanonIteratedBlowup_two hF (Fintype.card U_G)
  rcases @embeds_iff 2 (Fin (Fintype.card U_G)) V instDecV _ _ |>.mp hcomp with ⟨f, hf⟩
  let eG : U_G ≃ Fin (Fintype.card U_G) := Fintype.equivFin U_G
  have hGe : G.IsEmbed (complete 2 (Fin (Fintype.card U_G))) eG :=
    isEmbed_iff.mpr ⟨eG.injective, isHom_complete_right_of_injective eG.injective⟩
  have hcomp' := @IsEmbed.comp 2 U_G (Fin (Fintype.card U_G)) V inferInstance instDecV G
    (complete 2 (Fin (Fintype.card U_G))) B eG f hf hGe
  have hemb' : @UniformHypergraph.Embeds 2 U_G V
      (fun a b ↦ Classical.propDecidable (a = b)) G B :=
    Subsingleton.elim instDecV (fun a b ↦ Classical.propDecidable (a = b)) ▸
      @IsEmbed.embeds 2 U_G V instDecV G B (f ∘ eG) hcomp'
  exact ⟨V, B, hB, hemb'⟩

end RankTwo

/-! ### 3. 2-tightly connected non-homomorphism criterion -/

section TightlyConnected

private lemma exists_isHom_of_isHom_isCanonIteratedBlowup {r : ℕ} {U_F : Type u}
    [Fintype U_F] [instDecUF : DecidableEq U_F]
    {U_G : Type*} {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G}
    (hconn : IsTightlyConnected G 2) :
    ∀ {V : Type u} (instDecV : DecidableEq V) {B : UniformHypergraph r V},
      IsCanonIteratedBlowup F B →
        (∃ ψ : U_G → V, @UniformHypergraph.IsHom r V U_G instDecV G B ψ) →
          ∃ φ : U_G → U_F, G.IsHom F φ := by
  classical
  intro V instDecV B hB
  induction hB with
  | base =>
    rintro ⟨φ, hφ⟩
    exact ⟨φ, Subsingleton.elim instDecV instDecUF ▸ hφ⟩
  | @step V' H' hH' v ih =>
    let instDecV' : DecidableEq V' := fun a b ↦ Classical.propDecidable (a = b)
    rintro ⟨ψ, hψ⟩
    let isTypeA (e' : Finset ({x : V' // x ≠ v} ⊕ U_F)) : Prop :=
      #e' = r ∧ e'.image (blowupProj v) ∈ H'.edges
    let isTypeB (e' : Finset ({x : V' // x ≠ v} ⊕ U_F)) : Prop :=
      ∃ e₀ ∈ F.edges, e₀.map Function.Embedding.inr = e'
    have hnot_AB : ∀ {e₁ e₂ : Finset ({x : V' // x ≠ v} ⊕ U_F)},
        isTypeA e₁ → isTypeB e₂ → 2 ≤ #(e₁ ∩ e₂) → False := by
      rintro e₁ e₂ ⟨he₁r, he₁H'⟩ ⟨e₀, _, rfl⟩ h2
      have hinj : Set.InjOn (blowupProj (W := U_F) v) e₁ := by
        rw [← Finset.card_image_iff, H'.edge_card _ he₁H', he₁r]
      obtain ⟨S, hSsub, hS2⟩ := Finset.exists_subset_card_eq h2
      obtain ⟨z₁, z₂, hzne, rfl⟩ := Finset.card_eq_two.mp hS2
      have hz₁_1 : z₁ ∈ e₁ :=
        (Finset.mem_inter.mp (hSsub (Finset.mem_insert_self _ _))).1
      have hz₂_1 : z₂ ∈ e₁ :=
        (Finset.mem_inter.mp (hSsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1
      have hz₁_2 : z₁ ∈ e₀.map Function.Embedding.inr :=
        (Finset.mem_inter.mp (hSsub (Finset.mem_insert_self _ _))).2
      have hz₂_2 : z₂ ∈ e₀.map Function.Embedding.inr :=
        (Finset.mem_inter.mp (hSsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2
      rcases Finset.mem_map.mp hz₁_2 with ⟨u₁, _, rfl⟩
      rcases Finset.mem_map.mp hz₂_2 with ⟨u₂, _, rfl⟩
      exact hzne (hinj hz₁_1 hz₂_1 (by simp))
    rcases isTightlyConnected_iff.mp hconn with ⟨t, e, _, himg, hstep⟩
    by_cases ht : t = 0
    · subst ht
      have hGempty : G.edges = ∅ := by simpa using himg.symm
      by_cases hneF : Nonempty U_F
      · exact ⟨fun _ ↦ Classical.arbitrary U_F, isHom_iff.mpr fun e he ↦
          False.elim (by rw [hGempty] at he; exact Finset.notMem_empty e he)⟩
      · rw [not_nonempty_iff] at hneF
        have hV' : IsEmpty V' := isEmpty_of_isCanonIteratedBlowup hH'
        exact False.elim (hV'.false v)
    · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht
      have hAB_all : ∀ i : Fin t, isTypeA ((e i).image ψ) ∨ isTypeB ((e i).image ψ) := fun i ↦
        (@mem_edges_blowupInsert_iff r V' U_F instDecV').mp
          (@IsHom.image_mem r _ U_G instDecV G (blowupInsert H' v F) ψ hψ (e i)
            (himg ▸ Finset.mem_image_of_mem e (Finset.mem_univ i)))
      have hbridge : ∀ i j : Fin t, 2 ≤ #(e i ∩ e j) →
          2 ≤ #(((e i).image ψ) ∩ ((e j).image ψ)) := by
        intro i j h2
        have hinj : Set.InjOn ψ (e i) :=
          @IsHom.injOn r _ U_G instDecV G (blowupInsert H' v F) ψ hψ (e i)
            (himg ▸ Finset.mem_image_of_mem e (Finset.mem_univ i))
        have hsub : (e i ∩ e j).image ψ ⊆ ((e i).image ψ) ∩ ((e j).image ψ) :=
          Finset.subset_inter (Finset.image_subset_image Finset.inter_subset_left)
            (Finset.image_subset_image Finset.inter_subset_right)
        have hcard_eq : #((e i ∩ e j).image ψ) = #(e i ∩ e j) :=
          Finset.card_image_of_injOn (hinj.mono Finset.inter_subset_left)
        exact h2.trans (hcard_eq.symm.trans_le (Finset.card_le_card hsub))
      rcases hAB_all ⟨0, ht_pos⟩ with hA0 | hB0
      · have hA_nat : ∀ k : ℕ, ∀ hk : k < t, isTypeA ((e ⟨k, hk⟩).image ψ) := by
          intro k
          induction k using Nat.strong_induction_on with
          | _ k ihk =>
            intro hk
            rcases Nat.eq_zero_or_pos k with rfl | hk_pos
            · exact hA0
            · obtain ⟨j, hji, h2⟩ := hstep ⟨k, hk⟩ hk_pos
              have hjA : isTypeA ((e j).image ψ) := ihk j.1 hji j.2
              rcases hAB_all ⟨k, hk⟩ with hAk | hBk
              · exact hAk
              · exact False.elim (hnot_AB hjA hBk
                  (hbridge j ⟨k, hk⟩ (Finset.inter_comm (e ⟨k, hk⟩) (e j) ▸ h2)))
        refine ih instDecV' ⟨blowupProj v ∘ ψ,
          @isHom_iff r V' U_G instDecV' G H' (blowupProj v ∘ ψ) |>.mpr fun f hf ↦ by
            rw [← himg] at hf
            rcases Finset.mem_image.mp hf with ⟨i, -, rfl⟩
            have hAi := hA_nat i.1 i.2
            rw [← Finset.image_image]
            exact hAi.2⟩
      · have hB_nat : ∀ k : ℕ, ∀ hk : k < t, isTypeB ((e ⟨k, hk⟩).image ψ) := by
          intro k
          induction k using Nat.strong_induction_on with
          | _ k ihk =>
            intro hk
            rcases Nat.eq_zero_or_pos k with rfl | hk_pos
            · exact hB0
            · obtain ⟨j, hji, h2⟩ := hstep ⟨k, hk⟩ hk_pos
              have hjB : isTypeB ((e j).image ψ) := ihk j.1 hji j.2
              rcases hAB_all ⟨k, hk⟩ with hAk | hBk
              · exact False.elim (hnot_AB hAk hjB (hbridge ⟨k, hk⟩ j h2))
              · exact hBk
        by_cases hneF : Nonempty U_F
        · let u₀ : U_F := Classical.arbitrary U_F
          let ret : ({x : V' // x ≠ v} ⊕ U_F) → U_F
            | Sum.inl _ => u₀
            | Sum.inr u => u
          refine ⟨ret ∘ ψ, isHom_iff.mpr fun f hf ↦ by
            rw [← himg] at hf
            rcases Finset.mem_image.mp hf with ⟨i, -, rfl⟩
            obtain ⟨e₀, he₀F, he₀eq⟩ := hB_nat i.1 i.2
            have himg_eq : (e i).image (ret ∘ ψ) = e₀ := by
              rw [← Finset.image_image, ← he₀eq]
              ext u
              simp [ret]
            rwa [himg_eq]⟩
        · rw [not_nonempty_iff] at hneF
          have hV' : IsEmpty V' := isEmpty_of_isCanonIteratedBlowup hH'
          exact False.elim (hV'.false v)

/-- If $G$ is $2$-tightly connected and not homomorphic to $F$, then $G$ is not a subgraph of
any $F$-iterated blowup. -/
theorem not_isSubgraphOfIteratedBlowup_of_tightlyConnected
    {r : ℕ} {U_F U_G : Type*} [Fintype U_F] [DecidableEq U_F]
    {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G}
    (hconn : IsTightlyConnected G 2) (hnot : ¬ ∃ φ : U_G → U_F, G.IsHom F φ) :
    ¬ IsSubgraphOfIteratedBlowup F G := by
  classical
  rw [isSubgraphOfIteratedBlowup_def]
  rintro ⟨V, B, hB, hGB⟩
  let instDecV : DecidableEq V := fun a b ↦ Classical.propDecidable (a = b)
  rcases @embeds_iff r U_G V instDecV G B |>.mp hGB with ⟨ψ, hψ⟩
  exact hnot (exists_isHom_of_isHom_isCanonIteratedBlowup hconn instDecV hB
    ⟨ψ, (@isEmbed_iff r U_G V instDecV G B ψ |>.mp hψ).2⟩)

end TightlyConnected

end Papers.arxiv_2504_03138
