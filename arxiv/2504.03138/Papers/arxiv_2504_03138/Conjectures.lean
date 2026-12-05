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

public import Papers.arxiv_2504_03138.ShadowDefs

/-!
# Simplex Hypergraphs, Figure Witnesses, Open Conjectures, and Problems

This module formalizes the simplex hypergraph $H^r_t$, the explicit constructions from Figures 1
and 2, and the open conjectures and problems stated in He and Nie (`arXiv:2504.03138` /
`arXiv:2504.03138v1`, *Generalized Erdős–Rogers problems for hypergraphs*):

1. **Simplex hypergraphs (`simplexHypergraph`)**: $H^r_t$, uniqueness up to isomorphism
   (`isIso_simplexHypergraph_of_card`), identification $H^r_{r+1} \cong K^r_{r+1}$, and the
   embedding $K^r_r \hookrightarrow H^r_t$ for $1 \le t$.
2. **Figure 1 (`figBlowupK33`)**: $H(v, F)$ when $H = F = K^3_3$ (`Tikz_Blowup.tex`).
3. **Figure 2 (`figShadowSource`)**: the $5$-vertex $3$-graph with edges `abc, bcd, cde, dea`
   (`Tikz_Shadow_Homomorphism.tex`), verified to be $2$-shadow-homomorphic to $K^3_3$ while
   admitting no hypergraph homomorphism to $K^3_3$.
4. **Open conjectures and problems**: `ConlonEtAlRamseyConjecture`,
   `GeneralIteratedBlowupConjecture`, `TightlyConnectedUpperConjecture`,
   `IsExactOrderSimplex32`, and `CliqueFourSubpolyProblem`.

## Main declarations

- `Papers.arxiv_2504_03138.simplexHypergraph`,
  `Papers.arxiv_2504_03138.isIso_simplexHypergraph_of_card`,
  `Papers.arxiv_2504_03138.complete_embeds_simplexHypergraph`
- `Papers.arxiv_2504_03138.figBlowupK33`,
  `Papers.arxiv_2504_03138.figBlowupK33_isIteratedBlowup`
- `Papers.arxiv_2504_03138.figShadowSource`,
  `Papers.arxiv_2504_03138.isShadowHomomorphic_two_figShadowSource`,
  `Papers.arxiv_2504_03138.not_exists_isHom_figShadowSource`
- `Papers.arxiv_2504_03138.ConlonEtAlRamseyConjecture`,
  `Papers.arxiv_2504_03138.GeneralIteratedBlowupConjecture`,
  `Papers.arxiv_2504_03138.TightlyConnectedUpperConjecture`,
  `Papers.arxiv_2504_03138.IsExactOrderSimplex32`,
  `Papers.arxiv_2504_03138.CliqueFourSubpolyProblem`

## Source correspondence

- `main.tex` & TikZ sources:
  - Figure 1 (`fig:iterated blowup`, L101–L106, `Tikz_Blowup.tex`): `figBlowupK33`.
  - Conjecture 1.3 (`conjecture:Ramsey`, L137–L139, citing Conjecture 1.1 of Conlon et al.):
    `ConlonEtAlRamseyConjecture`.
  - Conjecture 1.4 (`conjecture:General`, L142–L144): `GeneralIteratedBlowupConjecture`.
  - Figure 2 & example (`fig:shadow-homomorphic`, L157–L162, L168,
    `Tikz_Shadow_Homomorphism.tex`): `figShadowSource`, `isShadowHomomorphic_two_figShadowSource`,
    `not_exists_isHom_figShadowSource`.
  - Definition of $H^r_t$ (L182): `simplexHypergraph`.
  - Conjecture 4.7 (Concluding Remarks, L378–L387): `TightlyConnectedUpperConjecture`.
  - Problem 4.8 (L393–L395) and Problem 4.9 (L398–L400): `IsExactOrderSimplex32`,
    `CliqueFourSubpolyProblem`.

## Formalization Notes

None for the definitions and statements in this module.
-/

public section

namespace Papers.arxiv_2504_03138

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Simplex hypergraphs $H^r_t$ -/

section Simplex

/-- The **simplex-type `r`-uniform hypergraph** $H^r_t$ on `r + 1` vertices with `t` edges
(taking the complements of `0, ..., t - 1` in `Fin (r + 1)`). -/
def simplexHypergraph (r t : ℕ) : UniformHypergraph r (Fin (r + 1)) where
  edges := (Finset.univ.filter fun i : Fin (r + 1) ↦ i.1 < t).image (Finset.univ.erase)
  edge_card e he := by
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.add_sub_cancel]

/-- Definitional expansion of `simplexHypergraph`. -/
theorem simplexHypergraph_def (r t : ℕ) :
    simplexHypergraph r t =
      ⟨(Finset.univ.filter fun i : Fin (r + 1) ↦ i.1 < t).image (Finset.univ.erase),
        fun e he ↦ by
          rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
            Nat.add_sub_cancel]⟩ := by rfl

/-- Membership characterization for `(simplexHypergraph r t).edges`. -/
@[simp]
theorem mem_edges_simplexHypergraph_iff {r t : ℕ} {e : Finset (Fin (r + 1))} :
    e ∈ (simplexHypergraph r t).edges ↔
      ∃ i : Fin (r + 1), i.1 < t ∧ Finset.univ.erase i = e := by
  have h : e ∈ (simplexHypergraph r t).edges ↔
      e ∈ (Finset.univ.filter fun i : Fin (r + 1) ↦ i.1 < t).image (Finset.univ.erase) := Iff.rfl
  rw [h, Finset.mem_image]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma erase_univ_inj {V : Type*} [Fintype V] [DecidableEq V] :
    Function.Injective (fun u : V ↦ Finset.univ.erase u) := by
  intro a b hab
  dsimp only at hab
  by_contra hne
  have ha : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩
  rw [← hab] at ha
  exact Finset.notMem_erase a Finset.univ ha

/-- For `t ≤ r + 1`, `simplexHypergraph r t` has exactly `t` edges. -/
theorem card_edges_simplexHypergraph {r t : ℕ} (ht : t ≤ r + 1) :
    #(simplexHypergraph r t).edges = t := by
  have h1 : (simplexHypergraph r t).edges =
      (Finset.univ.filter fun i : Fin (r + 1) ↦ i.1 < t).image (Finset.univ.erase) := rfl
  rw [h1, Finset.card_image_of_injective _ erase_univ_inj]
  have heq : (Finset.univ.filter fun i : Fin (r + 1) ↦ i.1 < t) =
      (Finset.range t).attach.image
        fun k ↦ ⟨k.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp k.2) ht⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro hi; exact ⟨i.1, hi, Fin.ext rfl⟩
    · rintro ⟨k, hk, hEq⟩
      rw [← hEq]
      exact hk
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Subtype.ext (congrArg Fin.val hab)

/-- Every `r`-uniform hypergraph on `r + 1` vertices with `t` edges is isomorphic to
`simplexHypergraph r t`. -/
theorem isIso_simplexHypergraph_of_card {r t : ℕ} {U : Type*} [Fintype U]
    {H : UniformHypergraph r U} (hU : Fintype.card U = r + 1) (hE : #H.edges = t) :
    H.IsIso (simplexHypergraph r t) := by
  classical
  have ht : t ≤ r + 1 := by
    have hsub : H.edges ⊆ Finset.univ.image (fun u : U ↦ Finset.univ.erase u) := by
      intro e he
      have hcard_c : #(Finset.univ \ e) = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ, hU,
          H.edge_card e he]
        omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard_c
      refine Finset.mem_image.mpr ⟨u, Finset.mem_univ u, ?_⟩
      ext x
      have hx : x ∈ Finset.univ \ e ↔ x = u := by rw [hu, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact not_iff_comm.mp hx
    calc t = #H.edges := hE.symm
      _ ≤ #(Finset.univ.image (fun u : U ↦ Finset.univ.erase u)) := Finset.card_le_card hsub
      _ = #(Finset.univ : Finset U) := Finset.card_image_of_injective _ erase_univ_inj
      _ = r + 1 := by rw [Finset.card_univ, hU]
  let S : Finset U := Finset.univ.filter fun u : U ↦ Finset.univ.erase u ∈ H.edges
  have himg_eq : S.image (fun u : U ↦ Finset.univ.erase u) = H.edges := by
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro he
      have hcard_c : #(Finset.univ \ e) = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ, hU,
          H.edge_card e he]
        omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard_c
      have hEq : Finset.univ.erase u = e := by
        ext x
        have hx : x ∈ Finset.univ \ e ↔ x = u := by rw [hu, Finset.mem_singleton]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact not_iff_comm.mp hx
      refine ⟨u, ?_, hEq⟩
      rw [hEq]
      exact he
  have hS_card : #S = t := by
    rw [← himg_eq, Finset.card_image_of_injective _ erase_univ_inj] at hE
    exact hE
  have hSc_card : #Sᶜ = r + 1 - t := by
    rw [Finset.card_compl, hU, hS_card]
  let T : Finset (Fin (r + 1)) := Finset.univ.filter fun i : Fin (r + 1) ↦ i.1 < t
  have hT_card : #T = t := by
    have h1 : (simplexHypergraph r t).edges = T.image Finset.univ.erase := rfl
    have hcard := card_edges_simplexHypergraph ht
    rwa [h1, Finset.card_image_of_injective _ erase_univ_inj] at hcard
  have hTc_card : #Tᶜ = r + 1 - t := by
    rw [Finset.card_compl, Fintype.card_fin, hT_card]
  let e1 : ↥S ≃ ↥T := (S.equivFinOfCardEq hS_card).trans (T.equivFinOfCardEq hT_card).symm
  let e2' : ↥((S : Set U)ᶜ) ≃ ↥((T : Set (Fin (r + 1)))ᶜ) :=
    (Equiv.subtypeEquivRight (by simp)).trans
      ((Sᶜ.equivFinOfCardEq hSc_card).trans (Tᶜ.equivFinOfCardEq hTc_card).symm |>.trans
        (Equiv.subtypeEquivRight (by simp)))
  let φ : U ≃ Fin (r + 1) :=
    ((Equiv.Set.sumCompl (S : Set U)).symm.trans
      (Equiv.sumCongr e1 e2')).trans (Equiv.Set.sumCompl (T : Set (Fin (r + 1))))
  have hφ_mem : ∀ u : U, φ u ∈ T ↔ u ∈ S := by
    intro u
    by_cases hu : u ∈ S
    · have hsum : (Equiv.Set.sumCompl (S : Set U)).symm u = Sum.inl ⟨u, hu⟩ :=
        Equiv.Set.sumCompl_symm_apply_of_mem hu
      have hval : φ u = (e1 ⟨u, hu⟩).1 := by
        dsimp only [φ]
        rw [Equiv.trans_apply, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inl]
        rfl
      rw [hval]
      exact ⟨fun _ ↦ hu, fun _ ↦ (e1 ⟨u, hu⟩).2⟩
    · have huc : u ∈ (S : Set U)ᶜ := hu
      have hsum : (Equiv.Set.sumCompl (S : Set U)).symm u = Sum.inr ⟨u, huc⟩ :=
        Equiv.Set.sumCompl_symm_apply_of_notMem hu
      have hval : φ u = (e2' ⟨u, huc⟩).1 := by
        dsimp only [φ]
        rw [Equiv.trans_apply, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inr]
        rfl
      rw [hval]
      have hnotT : (e2' ⟨u, huc⟩).1 ∉ T := (e2' ⟨u, huc⟩).2
      exact ⟨fun h ↦ False.elim (hnotT h), fun h ↦ False.elim (hu h)⟩
  have hmap_eq : H.mapEquiv φ = simplexHypergraph r t := by
    ext e
    rw [mem_mapEquiv_edges_iff, ← himg_eq, Finset.mem_image, mem_edges_simplexHypergraph_iff]
    constructor
    · rintro ⟨u, huS, hu_eq⟩
      refine ⟨φ u, (Finset.mem_filter.mp ((hφ_mem u).mpr huS)).2, ?_⟩
      ext y
      obtain ⟨x, rfl⟩ := φ.surjective y
      have hmem : Finset.univ.erase u = e.map φ.symm.toEmbedding ↔
          ∀ a : U, a ≠ u ↔ φ a ∈ e := by
        simp [Finset.ext_iff, Finset.mem_erase]
      have hx := (hmem.mp hu_eq) x
      simpa [Finset.mem_erase] using hx
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨u, rfl⟩ := φ.surjective i
      have huS : u ∈ S := (hφ_mem u).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      refine ⟨u, huS, ?_⟩
      ext x
      simp [Finset.mem_erase]
  rw [← hmap_eq]
  exact isIso_iff.mpr ⟨isoMapEquiv φ H⟩

/-- $H^r_{r+1}$ is isomorphic to the complete $r$-graph $K^r_{r+1}$. -/
theorem isIso_complete_simplexHypergraph_succ (r : ℕ) :
    (complete r (Fin (r + 1))).IsIso (simplexHypergraph r (r + 1)) := by
  refine isIso_simplexHypergraph_of_card (Fintype.card_fin (r + 1)) ?_
  rw [card_edges_complete, Fintype.card_fin, Nat.choose_succ_self_right]

/-- For `1 ≤ t`, the single-edge $r$-graph $K^r_r$ embeds into $H^r_t$. -/
theorem complete_embeds_simplexHypergraph {r t : ℕ} (ht : 1 ≤ t) :
    (complete r (Fin r)).Embeds (simplexHypergraph r t) := by
  refine embeds_iff.mpr ⟨Fin.succ, isEmbed_iff.mpr ⟨Fin.succ_injective r,
    isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [mem_edges_complete] at he
  have he_univ : e = Finset.univ :=
    Finset.eq_univ_of_card e (by rw [he, Fintype.card_fin])
  subst he_univ
  rw [mem_edges_simplexHypergraph_iff]
  refine ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one ht, ?_⟩
  ext y
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
  constructor
  · intro hy
    exact ⟨y.pred hy, Fin.succ_pred y hy⟩
  · rintro ⟨x, rfl⟩
    exact Fin.succ_ne_zero x

end Simplex

/-! ### 2. Figures 1 and 2 witnesses -/

section FigureWitnesses

/-- Explicit witness for the one-step blowup $H(v, F)$ with $H = F = K^3_3$ and $v = 2$
(corresponding to vertex `3` in 1-based labeling). -/
noncomputable def figBlowupK33 :
    UniformHypergraph 3 ({x : Fin 3 // x ≠ 2} ⊕ Fin 3) :=
  blowupInsert (complete 3 (Fin 3)) (2 : Fin 3) (complete 3 (Fin 3))

/-- Definitional expansion of `figBlowupK33`. -/
theorem figBlowupK33_def :
    figBlowupK33 = blowupInsert (complete 3 (Fin 3)) (2 : Fin 3) (complete 3 (Fin 3)) := by rfl

/-- `figBlowupK33` is a $K^3_3$-iterated blowup. -/
theorem figBlowupK33_isIteratedBlowup :
    IsIteratedBlowup (complete 3 (Fin 3)) figBlowupK33 := by
  rw [isIteratedBlowup_def]
  refine ⟨{x : Fin 3 // x ≠ 2} ⊕ Fin 3, figBlowupK33, ?_, isIso_refl _⟩
  exact IsCanonIteratedBlowup.step IsCanonIteratedBlowup.base 2

/-- `figBlowupK33` has `5` vertices and `4` edges. -/
theorem figBlowupK33_card_verts_and_edges :
    Fintype.card ({x : Fin 3 // x ≠ 2} ⊕ Fin 3) = 5 ∧ #figBlowupK33.edges = 4 := by
  have hv : Fintype.card ({x : Fin 3 // x ≠ 2} ⊕ Fin 3) = 5 := by decide
  refine ⟨hv, ?_⟩
  let a : {x : Fin 3 // x ≠ 2} := ⟨0, by decide⟩
  let b : {x : Fin 3 // x ≠ 2} := ⟨1, by decide⟩
  have hcomp : ∀ s : Finset (Fin 3),
      s ∈ (complete 3 (Fin 3)).edges ↔ s = Finset.univ := by
    intro s
    rw [mem_edges_complete]
    exact ⟨fun h3 ↦ Finset.eq_univ_of_card s (by simpa using h3),
      fun hs ↦ by subst hs; decide⟩
  have hin_a : ∀ z : {x : Fin 3 // x ≠ 2} ⊕ Fin 3,
      blowupProj (2 : Fin 3) z = 0 ↔ z = Sum.inl a := by
    intro z
    rcases z with ⟨z, hz⟩ | k
    · fin_cases z
      · simp [a]
      · simp [a]
      · exact False.elim (hz rfl)
    · simp
  have hin_b : ∀ z : {x : Fin 3 // x ≠ 2} ⊕ Fin 3,
      blowupProj (2 : Fin 3) z = 1 ↔ z = Sum.inl b := by
    intro z
    rcases z with ⟨z, hz⟩ | k
    · fin_cases z
      · simp [b]
      · simp [b]
      · exact False.elim (hz rfl)
    · simp
  have hin_2 : ∀ z : {x : Fin 3 // x ≠ 2} ⊕ Fin 3,
      blowupProj (2 : Fin 3) z = 2 ↔ ∃ k : Fin 3, z = Sum.inr k := by
    intro z
    rcases z with ⟨z, hz⟩ | k
    · fin_cases z
      · simp
      · simp
      · exact False.elim (hz rfl)
    · simp
  have htriple : ∀ k : Fin 3,
      #({Sum.inl a, Sum.inl b, Sum.inr k} : Finset ({x : Fin 3 // x ≠ 2} ⊕ Fin 3)) = 3 ∧
        ({Sum.inl a, Sum.inl b, Sum.inr k} :
            Finset ({x : Fin 3 // x ≠ 2} ⊕ Fin 3)).image (blowupProj (2 : Fin 3)) =
          Finset.univ := by
    intro k
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [a, b]), Finset.card_pair (by simp)]
    · ext x
      fin_cases x
      · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_image.mpr
          ⟨Sum.inl a, by simp, by rw [blowupProj_inl]; rfl⟩⟩
      · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_image.mpr
          ⟨Sum.inl b, by simp, by rw [blowupProj_inl]; rfl⟩⟩
      · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_image.mpr
          ⟨Sum.inr k, by simp, by rw [blowupProj_inr]; rfl⟩⟩
  have hsub : figBlowupK33.edges =
      { ({Sum.inl a, Sum.inl b, Sum.inr 0} : Finset ({x : Fin 3 // x ≠ 2} ⊕ Fin 3)),
        {Sum.inl a, Sum.inl b, Sum.inr 1},
        {Sum.inl a, Sum.inl b, Sum.inr 2},
        {Sum.inr 0, Sum.inr 1, Sum.inr 2} } := by
    ext e
    rw [figBlowupK33_def, mem_edges_blowupInsert_iff]
    simp only [hcomp, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨hcard, himg⟩ | ⟨e₀, he₀, rfl⟩)
      · have h0 : (0 : Fin 3) ∈ e.image (blowupProj (2 : Fin 3)) := himg ▸ Finset.mem_univ 0
        have h1 : (1 : Fin 3) ∈ e.image (blowupProj (2 : Fin 3)) := himg ▸ Finset.mem_univ 1
        have h2 : (2 : Fin 3) ∈ e.image (blowupProj (2 : Fin 3)) := himg ▸ Finset.mem_univ 2
        obtain ⟨z0, hz0, hz0_eq⟩ := Finset.mem_image.mp h0
        obtain ⟨z1, hz1, hz1_eq⟩ := Finset.mem_image.mp h1
        obtain ⟨z2, hz2, hz2_eq⟩ := Finset.mem_image.mp h2
        rw [(hin_a z0).mp hz0_eq] at hz0
        rw [(hin_b z1).mp hz1_eq] at hz1
        obtain ⟨k, rfl⟩ := (hin_2 z2).mp hz2_eq
        have hsub3 : ({Sum.inl a, Sum.inl b, Sum.inr k} :
            Finset ({x : Fin 3 // x ≠ 2} ⊕ Fin 3)) ⊆ e := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hle : #e ≤ #({Sum.inl a, Sum.inl b, Sum.inr k} :
            Finset ({x : Fin 3 // x ≠ 2} ⊕ Fin 3)) := by
          rw [hcard, (htriple k).1]
        have heq := Finset.eq_of_subset_of_card_le hsub3 hle
        fin_cases k
        · exact Or.inl heq.symm
        · exact Or.inr (Or.inl heq.symm)
        · exact Or.inr (Or.inr (Or.inl heq.symm))
      · subst he₀
        right; right; right
        ext z
        rcases z with ⟨z, hz⟩ | k
        · simp
        · fin_cases k <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl (htriple 0)
      · exact Or.inl (htriple 1)
      · exact Or.inl (htriple 2)
      · refine Or.inr ⟨Finset.univ, rfl, ?_⟩
        ext z
        rcases z with ⟨z, hz⟩ | k
        · simp
        · fin_cases k <;> simp
  rw [hsub]
  decide

/-- Explicit $5$-vertex $3$-uniform hypergraph on `Fin 5` with edges `{0, 1, 2}`, `{1, 2, 3}`,
`{2, 3, 4}`, and `{3, 4, 0}` (`a = 0, b = 1, c = 2, d = 3, e = 4`). -/
def figShadowSource : UniformHypergraph 3 (Fin 5) where
  edges := {({0, 1, 2} : Finset (Fin 5)), {1, 2, 3}, {2, 3, 4}, {3, 4, 0}}
  edge_card e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide

/-- Definitional expansion of `figShadowSource`. -/
theorem figShadowSource_def :
    figShadowSource =
      ⟨{({0, 1, 2} : Finset (Fin 5)), {1, 2, 3}, {2, 3, 4}, {3, 4, 0}}, fun e he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> decide⟩ := by rfl

private def figShadowMap (S : Finset (Fin 5)) : Fin 5 → Fin 3 :=
  if S = {0, 3} ∨ S = {0, 4} then ![2, 1, 2, 0, 1] else ![0, 1, 2, 0, 1]

private lemma figShadowSource_mem_edges_iff (e : Finset (Fin 5)) :
    e ∈ figShadowSource.edges ↔
      e ∈ ({({0, 1, 2} : Finset (Fin 5)), {1, 2, 3}, {2, 3, 4}, {3, 4, 0}} :
        Finset (Finset (Fin 5))) := Iff.rfl

private lemma figShadowMap_injOn (S e : Finset (Fin 5))
    (he : e ∈ ({({0, 1, 2} : Finset (Fin 5)), {1, 2, 3}, {2, 3, 4}, {3, 4, 0}} :
      Finset (Finset (Fin 5))))
    (hSe : S ⊆ e) (hS2 : #S = 2) :
    Set.InjOn (figShadowMap S) (S : Set (Fin 5)) := by
  revert e he S hSe hS2
  decide

private lemma figShadowMap_glues (e : Finset (Fin 5))
    (he : e ∈ ({({0, 1, 2} : Finset (Fin 5)), {1, 2, 3}, {2, 3, 4}, {3, 4, 0}} :
      Finset (Finset (Fin 5))))
    (S : Finset (Fin 5)) (hSe : S ⊆ e) (hS2 : #S = 2) (x : Fin 5) (hx : x ∈ S) :
    (if e = {3, 4, 0} then ![2, 1, 2, 0, 1] else ![0, 1, 2, 0, 1]) x = figShadowMap S x := by
  revert e he S hSe hS2 x hx
  decide

/-- The $5$-vertex $3$-graph `figShadowSource` is $2$-shadow-homomorphic to `complete 3 (Fin 3)`. -/
theorem isShadowHomomorphic_two_figShadowSource :
    IsShadowHomomorphic 2 figShadowSource (complete 3 (Fin 3)) := by
  have hcomplete : ∀ e : Finset (Fin 3),
      e ∈ (complete 3 (Fin 3)).edges ↔ #e = 3 := by
    intro e
    exact mem_edges_complete
  have hshad : ∀ S : Finset (Fin 3),
      S ∈ (shadowK 2 (complete 3 (Fin 3))).edges ↔ #S = 2 := by
    intro S
    rw [mem_shadowK_edges_iff]
    constructor
    · rintro ⟨h, _⟩; exact h
    · intro h
      exact ⟨h, Finset.univ, (hcomplete Finset.univ).mpr (by decide), Finset.subset_univ S⟩
  have hinj_pair : ∀ S ∈ (shadowK 2 figShadowSource).edges,
      Set.InjOn (figShadowMap S) (S : Set (Fin 5)) := by
    intro S hS
    rcases mem_shadowK_edges_iff.mp hS with ⟨hS2, e, he, hSe⟩
    exact figShadowMap_injOn S e ((figShadowSource_mem_edges_iff e).mp he) hSe hS2
  refine isShadowHomomorphic_iff.mpr ⟨{
    target := fun S ↦ S.1.image (figShadowMap S.1)
    target_mem := fun S ↦ by
      rw [hshad]
      have hcard : #S.1 = 2 := (mem_shadowK_edges_iff.mp S.2).1
      rw [Finset.card_image_of_injOn (hinj_pair S.1 S.2), hcard]
    bij := fun S ↦
      ⟨fun x ↦ ⟨figShadowMap S.1 x.1, Finset.mem_image_of_mem _ x.2⟩,
       fun y ↦ ⟨Classical.choose (Finset.mem_image.mp y.2),
         (Classical.choose_spec (Finset.mem_image.mp y.2)).1⟩,
       fun x ↦ Subtype.ext (hinj_pair S.1 S.2
         (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem _ x.2))).1 x.2
         (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem _ x.2))).2),
       fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.2)).2⟩
    glues := fun e he ↦ by
      have he' := (figShadowSource_mem_edges_iff e).mp he
      let φ : Fin 5 → Fin 3 := if e = {3, 4, 0} then ![2, 1, 2, 0, 1] else ![0, 1, 2, 0, 1]
      have hinj_e : Set.InjOn φ (e : Set (Fin 5)) := by
        dsimp only [φ]
        revert e he'
        decide
      have himg_card : #(e.image φ) = 3 := by
        rw [Finset.card_image_of_injOn hinj_e, figShadowSource.edge_card e he]
      refine ⟨e.image φ, (hcomplete _).mpr himg_card,
        ⟨fun x ↦ ⟨φ x.1, Finset.mem_image_of_mem _ x.2⟩,
         fun y ↦ ⟨Classical.choose (Finset.mem_image.mp y.2),
           (Classical.choose_spec (Finset.mem_image.mp y.2)).1⟩,
         fun x ↦ Subtype.ext (hinj_e
           (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem _ x.2))).1 x.2
           (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem _ x.2))).2),
         fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.2)).2⟩,
        fun S hSe hS x ↦ ?_⟩
      exact figShadowMap_glues e he' S hSe (mem_shadowK_edges_iff.mp hS).1 x.1 x.2 }⟩

/-- The $5$-vertex $3$-graph `figShadowSource` admits no hypergraph homomorphism to
`complete 3 (Fin 3)`. -/
theorem not_exists_isHom_figShadowSource :
    ¬ ∃ φ : Fin 5 → Fin 3, figShadowSource.IsHom (complete 3 (Fin 3)) φ := by
  rintro ⟨φ, hφ⟩
  have hinj : ∀ e ∈ ({({0, 1, 2} : Finset (Fin 5)), {1, 2, 3}, {2, 3, 4}, {3, 4, 0}} :
      Finset (Finset (Fin 5))), Set.InjOn φ e := fun e he ↦
    hφ.injOn ((figShadowSource_mem_edges_iff e).mpr he)
  have h012 := hinj {0, 1, 2} (by simp)
  have h123 := hinj {1, 2, 3} (by simp)
  have h340 := hinj {3, 4, 0} (by simp)
  have h01 : φ 0 ≠ φ 1 := fun h ↦ absurd (h012 (by simp) (by simp) h) (by decide)
  have h02 : φ 0 ≠ φ 2 := fun h ↦ absurd (h012 (by simp) (by simp) h) (by decide)
  have h12 : φ 1 ≠ φ 2 := fun h ↦ absurd (h012 (by simp) (by simp) h) (by decide)
  have h13 : φ 1 ≠ φ 3 := fun h ↦ absurd (h123 (by simp) (by simp) h) (by decide)
  have h23 : φ 2 ≠ φ 3 := fun h ↦ absurd (h123 (by simp) (by simp) h) (by decide)
  have h30 : φ 3 ≠ φ 0 := fun h ↦ absurd (h340 (by simp) (by simp) h) (by decide)
  have h_univ : ({φ 0, φ 1, φ 2} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12,
      Fintype.card_fin]
  have hmem3 : φ 3 ∈ ({φ 0, φ 1, φ 2} : Finset (Fin 3)) := h_univ ▸ Finset.mem_univ (φ 3)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem3
  rcases hmem3 with h | h | h
  · exact h30 h
  · exact h13 h.symm
  · exact h23 h.symm

end FigureWitnesses

/-! ### 3. Open conjectures and problems -/

section OpenConjectures

universe u v

/-- Iterated-blowup characterization conjecture for $K^3_3$
(Conlon–Fox–Gunby–He–Mubayi–Suk–Verstraëte–Yu, 2024):
for any $3$-uniform hypergraph $G$ on a nonempty finite vertex set, $f_{K^3_3, G}(n) \ge n^c$ for
some $c > 0$ and large enough $n$ if and only if $G$ is a subgraph of a $K^3_3$-iterated blowup. -/
def ConlonEtAlRamseyConjecture : Prop :=
  ∀ (U_G : Type u) [Fintype U_G] [Nonempty U_G] (G : UniformHypergraph 3 U_G),
    (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (n : ℝ) ^ c ≤ (erdosRogersNumber (complete 3 (Fin 3)) G n : ℝ)) ↔
    IsSubgraphOfIteratedBlowup (complete 3 (Fin 3)) G

/-- Definitional unfolding of `ConlonEtAlRamseyConjecture`. -/
theorem conlonEtAlRamseyConjecture_def :
    ConlonEtAlRamseyConjecture.{u} =
      (∀ (U_G : Type u) [Fintype U_G] [Nonempty U_G] (G : UniformHypergraph 3 U_G),
        (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          (n : ℝ) ^ c ≤ (erdosRogersNumber (complete 3 (Fin 3)) G n : ℝ)) ↔
        IsSubgraphOfIteratedBlowup (complete 3 (Fin 3)) G) := by rfl

/-- General iterated-blowup characterization conjecture (He–Nie): for any $r \ge 2$ and
$r$-uniform hypergraphs $F$ and $G$ on finite vertex sets with $|V(F)| \ge 2$ and $|V(G)| \ge 1$,
$f_{F, G}(n) \ge n^c$ for some $c > 0$ and large enough $n$ if and only if $G$ is a subgraph of
an $F$-iterated blowup. -/
def GeneralIteratedBlowupConjecture : Prop :=
  ∀ {r : ℕ}, 2 ≤ r →
    ∀ (U_F : Type u) (U_G : Type v) [Fintype U_F] [Fintype U_G] [Nonempty U_G],
      2 ≤ Fintype.card U_F →
        ∀ (F : UniformHypergraph r U_F) (G : UniformHypergraph r U_G),
          (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
            (n : ℝ) ^ c ≤ (erdosRogersNumber F G n : ℝ)) ↔
          IsSubgraphOfIteratedBlowup F G

/-- Definitional unfolding of `GeneralIteratedBlowupConjecture`. -/
theorem generalIteratedBlowupConjecture_def :
    GeneralIteratedBlowupConjecture.{u, v} =
      (∀ {r : ℕ}, 2 ≤ r →
        ∀ (U_F : Type u) (U_G : Type v) [Fintype U_F] [Fintype U_G] [Nonempty U_G],
          2 ≤ Fintype.card U_F →
            ∀ (F : UniformHypergraph r U_F) (G : UniformHypergraph r U_G),
              (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
                (n : ℝ) ^ c ≤ (erdosRogersNumber F G n : ℝ)) ↔
              IsSubgraphOfIteratedBlowup F G) := by rfl

/-- Tightly-connected $\beta_F$ upper-bound conjecture (He–Nie): for any $3$-graphs $G$ and $F$
(with $F$ on a nonempty finite vertex set) such that $G$ is $2$-tightly connected and not
homomorphic to $F$, there exists a constant $c > 0$ depending only on $F$ such that
$f_{F, G}(n) \le c (\log n)^{\beta_F}$ for large enough $n$. -/
def TightlyConnectedUpperConjecture : Prop :=
  ∀ (U_F : Type u) [Fintype U_F] [DecidableEq U_F] [Nonempty U_F] (F : UniformHypergraph 3 U_F),
    ∃ c : ℝ, 0 < c ∧
      ∀ (U_G : Type v) [Fintype U_G] (G : UniformHypergraph 3 U_G),
        IsTightlyConnected G 2 → (¬ ∃ φ : U_G → U_F, G.IsHom F φ) →
          ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
            (erdosRogersNumber F G n : ℝ) ≤ c * (Real.log n) ^ (betaExp F)

/-- Definitional unfolding of `TightlyConnectedUpperConjecture`. -/
theorem tightlyConnectedUpperConjecture_def :
    TightlyConnectedUpperConjecture.{u, v} =
      (∀ (U_F : Type u) [Fintype U_F] [DecidableEq U_F] [Nonempty U_F]
          (F : UniformHypergraph 3 U_F),
        ∃ c : ℝ, 0 < c ∧
          ∀ (U_G : Type v) [Fintype U_G] (G : UniformHypergraph 3 U_G),
            IsTightlyConnected G 2 → (¬ ∃ φ : U_G → U_F, G.IsHom F φ) →
              ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
                (erdosRogersNumber F G n : ℝ) ≤ c * (Real.log n) ^ (betaExp F)) := by rfl

/-- Exact asymptotic order predicate (He–Nie): expresses that `g : ℕ → ℝ` captures the exact
order $\Theta(g(n))$ of $f^3_{H^3_2, H^3_3}(n)$. -/
def IsExactOrderSimplex32 (g : ℕ → ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    c₁ * g n ≤ (erdosRogersNumber (simplexHypergraph 3 2) (simplexHypergraph 3 3) n : ℝ) ∧
    (erdosRogersNumber (simplexHypergraph 3 2) (simplexHypergraph 3 3) n : ℝ) ≤ c₂ * g n

/-- Definitional unfolding of `IsExactOrderSimplex32`. -/
theorem isExactOrderSimplex32_def (g : ℕ → ℝ) :
    IsExactOrderSimplex32 g =
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        c₁ * g n ≤ (erdosRogersNumber (simplexHypergraph 3 2) (simplexHypergraph 3 3) n : ℝ) ∧
        (erdosRogersNumber (simplexHypergraph 3 2) (simplexHypergraph 3 3) n : ℝ) ≤
          c₂ * g n) := by rfl

/-- Subpolylogarithmic clique Erdős–Rogers problem (Conlon–Fox–Sudakov): asks whether
$f_{K^4_s, K^4_{s+1}}(n) = (\log n)^{o(1)}$ for every $s \ge 4$. -/
def CliqueFourSubpolyProblem : Prop :=
  ∀ s : ℕ, 4 ≤ s → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    (erdosRogersNumber (complete 4 (Fin s)) (complete 4 (Fin (s + 1))) n : ℝ) ≤
      (Real.log n) ^ ε

/-- Definitional unfolding of `CliqueFourSubpolyProblem`. -/
theorem cliqueFourSubpolyProblem_def :
    CliqueFourSubpolyProblem =
      (∀ s : ℕ, 4 ≤ s → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        (erdosRogersNumber (complete 4 (Fin s)) (complete 4 (Fin (s + 1))) n : ℝ) ≤
          (Real.log n) ^ ε) := by rfl

end OpenConjectures

end Papers.arxiv_2504_03138
