module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loic Foissy, Xiao-Song Peng, Yunzhou Xie,
   Yi Zhang, "Moerdijk Hopf algebras of decorated rooted forests: an operated algebra approach",
   arXiv:2508.18658 (v1), https://arxiv.org/abs/2508.18658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18658.InducedSubforests
public import Papers.arxiv_2508_18658.ForestMatrixShuffles

import Papers.arxiv_2508_18658.SubforestTransitivity

/-!
# Forest Matrices, Induced Subforests, and Shuffle Bijection Bridge

This module connects the depth-first pre-order vertex decorations, induced subforests $F_I$,
forest-representable matrices $M(F)$, and $(k, l)$-shuffle matrix sets $\mathcal{FM}_\sigma(A, B)$
in Lean with standard axioms. It establishes:
1. Agreement between `vertexDecor` (from `OrderedTree.preOrderLabels`) and `forestVertexDecor`
   (from `forestDecorList`).
2. Submatrix–induced subforest compatibility: restricting $M(F)$ along the strictly monotone
   vertex embedding $\iota_I$ yields $M(F_I)$, and $\iota_I$ reflects and preserves both the
   ancestor order $\le_h$ and the planar left-to-right order $\le_r$.
3. The shuffle bijection bridge identifying subsets $I \subseteq V(H)$ satisfying $H_I = F$ and
   $H_{V(H)\setminus I} = G$ with $(k, l)$-shuffles $\sigma \in \mathrm{Sh}(k, l)$ satisfying
   $M(H) \in \mathcal{FM}_\sigma(M(F), M(G))$.
4. Verification of concrete decorated tree, grafting, four-vertex total-order, and basic forest
   matrix examples.

## Main declarations

- `Papers.«arxiv-2508.18658».vertexDecor_eq_forestVertexDecor`,
  `decorAt_toForestMatrixN_eq_forestVertexDecor`: equivalence between the two depth-first
  pre-order vertex decoration encodings.
- `Papers.«arxiv-2508.18658».submatrixForest_toForestMatrixN_subforestVertexEmb`,
  `relAt_toForestMatrixN_inducedSubforest`, `isAncestorVertex_inducedSubforest_iff`,
  `isRightOfVertex_inducedSubforest_iff`, `isLeafVertex_iff_forall_isAncestorVertex`: matrix
  restriction, poset compatibility along $\iota_I$, and descendant-free leaf characterization.
- `Papers.«arxiv-2508.18658».shuffleSubset`, `mem_shuffleSubset_iff`, `card_shuffleSubset`,
  `mem_shuffleSubset_compl_iff`, `subforestVertexEmb_shuffleSubset`,
  `subforestVertexEmb_shuffleSubset_compl`, `mem_shuffleMatrices_iff_inducedSubforest`,
  `weight_eq_add_of_inducedSubforest`, `splitSubsetEquivShuffleMatch`: shuffle subset bijection
  between subforest splits $N(F, G; H)$ and $(k, l)$-shuffle matrix matches.
- `Papers.«arxiv-2508.18658».example_trees_section_two_one`,
  `example_grafting_section_two_one`, `example_four_vertex_total_order_forests`,
  `example_forest_matrices_section_two_five`: concrete structural and matrix verifications.

## Source correspondence

- `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`):
  - Section 2.1 (lines 689–693, 769–776): `example_trees_section_two_one`,
    `example_grafting_section_two_one`.
  - Section 2.4, Remark 2.12(a) (line 1062): `isLeafVertex_iff_forall_isAncestorVertex`.
  - Section 2.5 (lines 1215–1256, 1358–1374, 1675–1707):
    `submatrixForest_toForestMatrixN_subforestVertexEmb`,
    `mem_shuffleMatrices_iff_inducedSubforest`, `splitSubsetEquivShuffleMatch`,
    `example_four_vertex_total_order_forests`, `example_forest_matrices_section_two_five`.
-/

public section

namespace Papers.arxiv_2508_18658

/-! ### 1. Vertex Decoration Agreement -/

section DecorationAgreement

variable {X Ω : Type*}

/-- The vertex decoration `vertexDecor F i` agrees with `forestVertexDecor F i` at every index
`i : Fin F.weight`. -/
@[simp, grind =]
theorem vertexDecor_eq_forestVertexDecor (F : DecoratedForest X Ω) (i : Fin F.weight) :
    vertexDecor F i = forestVertexDecor F i := by
  revert i
  induction F using DecoratedForest.operated_induction with
  | one =>
    intro i
    exact Fin.elim0 (i.cast DecoratedForest.weight_one)
  | leafX x =>
    intro i
    have hi0 : i = ⟨0, by simp⟩ :=
      Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.2 (DecoratedForest.weight_leafXForest x)))
    subst hi0
    rw [forestVertexDecor_leafXForest, vertexDecor_def]
    rfl
  | graft ω G ih =>
    intro i
    let i' : Fin (G.weight + 1) := i.cast (DecoratedForest.weight_graftForest ω G)
    rcases Fin.eq_zero_or_eq_succ i' with hi0 | ⟨j, hij⟩
    · have hi_eq : i = ⟨0, by simp⟩ :=
        Fin.ext (by simpa [i'] using congrArg Fin.val hi0)
      subst hi_eq
      rw [forestVertexDecor_graftForest_zero, vertexDecor_def]
      rfl
    · have hi_eq : i = ⟨j.1 + 1, by simp [j.2]⟩ :=
        Fin.ext (by simpa [i'] using congrArg Fin.val hij)
      subst hi_eq
      rw [forestVertexDecor_graftForest_succ, ← ih j, vertexDecor_def, vertexDecor_def]
      simp [preOrderDecors_graftForest]
  | mul F₁ F₂ ih₁ ih₂ =>
    intro i
    have hi_lt : i.1 < F₁.weight + F₂.weight :=
      Nat.lt_of_lt_of_eq i.2 (DecoratedForest.weight_mul F₁ F₂)
    by_cases hi : i.1 < F₁.weight
    · have hi_eq : i = ⟨i.1, by simp; omega⟩ := rfl
      have hL := forestVertexDecor_mul_left F₁ F₂ ⟨i.1, hi⟩
      change forestVertexDecor (F₁ * F₂) i = _ at hL
      rw [hL, ← ih₁ ⟨i.1, hi⟩, vertexDecor_def, vertexDecor_def]
      simp only [preOrderDecors_mul]
      exact List.getElem_append_left (by rw [length_preOrderDecors]; exact hi)
    · have hj_lt : i.1 - F₁.weight < F₂.weight := by omega
      let j : Fin F₂.weight := ⟨i.1 - F₁.weight, hj_lt⟩
      have hi_eq : i = ⟨F₁.weight + j.1, by simp⟩ := Fin.ext (by simp [j]; omega)
      have hR := forestVertexDecor_mul_right F₁ F₂ j
      rw [← hi_eq] at hR
      rw [hR, ← ih₂ j, vertexDecor_def, vertexDecor_def]
      simp only [preOrderDecors_mul]
      rw [List.getElem_append_right (by rw [length_preOrderDecors]; omega)]
      congr 1
      rw [length_preOrderDecors]

/-- Column `0` of `toForestMatrixN F` records `forestVertexDecor F i` at every vertex `i`. -/
theorem decorAt_toForestMatrixN_eq_forestVertexDecor (F : DecoratedForest X Ω)
    (i : Fin F.weight) :
    decorAt (toForestMatrixN F) i = forestVertexDecor F i := by
  rw [decorAt_toForestMatrixN, vertexDecor_eq_forestVertexDecor]

end DecorationAgreement

/-! ### 2. Submatrix–Induced Subforest Compatibility -/

section SubmatrixCompatibility

variable {X Ω : Type*}

private theorem relAt_toForestMatrixN_congr {F₁ F₂ : DecoratedForest X Ω} (hF : F₁ = F₂)
    (u v : Fin F₁.weight) :
    relAt (toForestMatrixN F₁) u v =
      relAt (toForestMatrixN F₂) (u.cast (congrArg DecoratedForest.weight hF))
        (v.cast (congrArg DecoratedForest.weight hF)) := by
  subst hF; rfl

private theorem relAt_toForestMatrixN_graft_zero_emb (ω : Ω) (G : DecoratedForest X Ω)
    (q : Fin G.weight) :
    relAt (toForestMatrixN (graftForest ω G)) ⟨0, by simp⟩ (graftEmb ω G q) = .ancH := by
  rw [toForestMatrixN_graftForest, relAt_castWeight]
  exact relAt_graftMatrix_zero_succ ω (toForestMatrixN G) q

private theorem relAt_toForestMatrixN_graft_emb_zero (ω : Ω) (G : DecoratedForest X Ω)
    (p : Fin G.weight) :
    relAt (toForestMatrixN (graftForest ω G)) (graftEmb ω G p) ⟨0, by simp⟩ = .zero := by
  rw [toForestMatrixN_graftForest, relAt_castWeight]
  exact relAt_graftMatrix_succ_zero ω (toForestMatrixN G) p

private theorem relAt_toForestMatrixN_graft_emb_emb (ω : Ω) (G : DecoratedForest X Ω)
    (p q : Fin G.weight) :
    relAt (toForestMatrixN (graftForest ω G)) (graftEmb ω G p) (graftEmb ω G q) =
      relAt (toForestMatrixN G) p q := by
  rw [toForestMatrixN_graftForest, relAt_castWeight]
  exact relAt_graftMatrix_succ_succ ω (toForestMatrixN G) p q

private theorem relAt_toForestMatrixN_mul_left_left (F₁ F₂ : DecoratedForest X Ω)
    (p q : Fin F₁.weight) :
    relAt (toForestMatrixN (F₁ * F₂)) (mulLeftEmb F₁ F₂ p) (mulLeftEmb F₁ F₂ q) =
      relAt (toForestMatrixN F₁) p q := by
  rw [toForestMatrixN_mul, relAt_castWeight]
  exact relAt_concatMatrix_castAdd_castAdd (toForestMatrixN F₁) (toForestMatrixN F₂) p q

private theorem relAt_toForestMatrixN_mul_left_right (F₁ F₂ : DecoratedForest X Ω)
    (p : Fin F₁.weight) (q : Fin F₂.weight) :
    relAt (toForestMatrixN (F₁ * F₂)) (mulLeftEmb F₁ F₂ p) (mulRightEmb F₁ F₂ q) = .rightR := by
  rw [toForestMatrixN_mul, relAt_castWeight]
  exact relAt_concatMatrix_castAdd_natAdd (toForestMatrixN F₁) (toForestMatrixN F₂) p q

private theorem relAt_toForestMatrixN_mul_right_left (F₁ F₂ : DecoratedForest X Ω)
    (p : Fin F₂.weight) (q : Fin F₁.weight) :
    relAt (toForestMatrixN (F₁ * F₂)) (mulRightEmb F₁ F₂ p) (mulLeftEmb F₁ F₂ q) = .zero := by
  rw [toForestMatrixN_mul, relAt_castWeight]
  exact relAt_concatMatrix_natAdd_castAdd (toForestMatrixN F₁) (toForestMatrixN F₂) p q

private theorem relAt_toForestMatrixN_mul_right_right (F₁ F₂ : DecoratedForest X Ω)
    (p q : Fin F₂.weight) :
    relAt (toForestMatrixN (F₁ * F₂)) (mulRightEmb F₁ F₂ p) (mulRightEmb F₁ F₂ q) =
      relAt (toForestMatrixN F₂) p q := by
  rw [toForestMatrixN_mul, relAt_castWeight]
  exact relAt_concatMatrix_natAdd_natAdd (toForestMatrixN F₁) (toForestMatrixN F₂) p q

private theorem relAt_toForestMatrixN_subforestVertexEmb_aux (F : DecoratedForest X Ω) :
    ∀ (I : Finset (Fin F.weight)) (u v : Fin (inducedSubforest F I).weight),
      relAt (toForestMatrixN F) (subforestVertexEmb F I u) (subforestVertexEmb F I v) =
        relAt (toForestMatrixN (inducedSubforest F I)) u v := by
  induction F using DecoratedForest.operated_induction with
  | one =>
    intro I u _
    have hu0 : (inducedSubforest (1 : DecoratedForest X Ω) I).weight = 0 := by simp
    have hu := u.2
    omega
  | leafX x =>
    intro I u v
    by_cases h0 : (⟨0, by simp⟩ : Fin (leafXForest (Ω := Ω) x).weight) ∈ I
    · have heq := inducedSubforest_leafXForest_pos x I h0
      have hw : (inducedSubforest (leafXForest (Ω := Ω) x) I).weight = 1 := by
        rw [heq, DecoratedForest.weight_leafXForest]
      have huv : u = v := Fin.ext (by have := u.2; have := v.2; omega)
      subst huv
      simp
    · have heq := inducedSubforest_leafXForest_neg x I h0
      have hw0 : (inducedSubforest (leafXForest (Ω := Ω) x) I).weight = 0 := by
        rw [heq, DecoratedForest.weight_one]
      have hu := u.2
      omega
  | graft ω G ih =>
    intro I u v
    let I' : Finset (Fin G.weight) :=
      Finset.univ.filter fun w ↦ (⟨w.1 + 1, by simp [w.2]⟩ : Fin (graftForest ω G).weight) ∈ I
    by_cases h0 : (⟨0, by simp⟩ : Fin (graftForest ω G).weight) ∈ I
    · have heq := inducedSubforest_graftForest_pos ω G I h0
      have hw : (inducedSubforest (graftForest ω G) I).weight =
          (inducedSubforest G I').weight + 1 := by
        rw [heq, DecoratedForest.weight_graftForest]
      have hcast0 : ∀ h : 0 < (inducedSubforest (graftForest ω G) I).weight,
          (⟨0, h⟩ : Fin (inducedSubforest (graftForest ω G) I).weight).cast
            (congrArg DecoratedForest.weight heq) = ⟨0, by simp⟩ := fun _ ↦ rfl
      have hcastS : ∀ {k : ℕ} (hk : k + 1 < (inducedSubforest (graftForest ω G) I).weight)
          (hk' : k < (inducedSubforest G I').weight),
          (⟨k + 1, hk⟩ : Fin (inducedSubforest (graftForest ω G) I).weight).cast
            (congrArg DecoratedForest.weight heq) =
            graftEmb ω (inducedSubforest G I') ⟨k, hk'⟩ := fun _ _ ↦ Fin.ext rfl
      have hu_lt : u.1 < (inducedSubforest G I').weight + 1 := Nat.lt_of_lt_of_eq u.2 hw
      have hv_lt : v.1 < (inducedSubforest G I').weight + 1 := Nat.lt_of_lt_of_eq v.2 hw
      rcases u with ⟨ku, hku⟩
      rcases v with ⟨kv, hkv⟩
      cases ku with
      | zero =>
        cases kv with
        | zero =>
          have huv : (⟨0, hku⟩ : Fin (inducedSubforest (graftForest ω G) I).weight) =
              ⟨0, hkv⟩ := rfl
          rw [huv, relAt_diag, relAt_diag]
        | succ kv =>
          have hkv' : kv < (inducedSubforest G I').weight := by omega
          have hemb0 := subforestVertexEmb_graft_mem_zero ω G I h0
          have hemb1 := subforestVertexEmb_graft_mem_succ ω G I h0 ⟨kv, hkv'⟩
          change relAt (toForestMatrixN (graftForest ω G))
              (subforestVertexEmb (graftForest ω G) I ⟨0, hku⟩)
              (subforestVertexEmb (graftForest ω G) I ⟨kv + 1, hkv⟩) = _
          rw [hemb0, hemb1, relAt_toForestMatrixN_graft_zero_emb,
            relAt_toForestMatrixN_congr heq, hcast0, hcastS hkv hkv',
            relAt_toForestMatrixN_graft_zero_emb]
      | succ ku =>
        have hku' : ku < (inducedSubforest G I').weight := by omega
        cases kv with
        | zero =>
          have hemb0 := subforestVertexEmb_graft_mem_zero ω G I h0
          have hemb1 := subforestVertexEmb_graft_mem_succ ω G I h0 ⟨ku, hku'⟩
          change relAt (toForestMatrixN (graftForest ω G))
              (subforestVertexEmb (graftForest ω G) I ⟨ku + 1, hku⟩)
              (subforestVertexEmb (graftForest ω G) I ⟨0, hkv⟩) = _
          rw [hemb0, hemb1, relAt_toForestMatrixN_graft_emb_zero,
            relAt_toForestMatrixN_congr heq, hcastS hku hku', hcast0,
            relAt_toForestMatrixN_graft_emb_zero]
        | succ kv =>
          have hkv' : kv < (inducedSubforest G I').weight := by omega
          have hemb1 := subforestVertexEmb_graft_mem_succ ω G I h0 ⟨ku, hku'⟩
          have hemb2 := subforestVertexEmb_graft_mem_succ ω G I h0 ⟨kv, hkv'⟩
          change relAt (toForestMatrixN (graftForest ω G))
              (subforestVertexEmb (graftForest ω G) I ⟨ku + 1, hku⟩)
              (subforestVertexEmb (graftForest ω G) I ⟨kv + 1, hkv⟩) = _
          rw [hemb1, hemb2, relAt_toForestMatrixN_graft_emb_emb, ih I' ⟨ku, hku'⟩ ⟨kv, hkv'⟩,
            relAt_toForestMatrixN_congr heq, hcastS hku hku', hcastS hkv hkv',
            relAt_toForestMatrixN_graft_emb_emb]
    · have heq := inducedSubforest_graftForest_neg ω G I h0
      have hw : (inducedSubforest (graftForest ω G) I).weight =
          (inducedSubforest G I').weight := congrArg DecoratedForest.weight heq
      have hemb_u := subforestVertexEmb_graft_notMem ω G I h0 (Fin.cast hw u)
      have hemb_v := subforestVertexEmb_graft_notMem ω G I h0 (Fin.cast hw v)
      have hcu : Fin.cast hw.symm (Fin.cast hw u) = u := by ext; rfl
      have hcv : Fin.cast hw.symm (Fin.cast hw v) = v := by ext; rfl
      rw [hcu] at hemb_u
      rw [hcv] at hemb_v
      rw [hemb_u, hemb_v, relAt_toForestMatrixN_graft_emb_emb, ih I',
        relAt_toForestMatrixN_congr heq]
  | mul F₁ F₂ ih₁ ih₂ =>
    intro I u v
    let I₁ : Finset (Fin F₁.weight) :=
      Finset.univ.filter fun w ↦ (⟨w.1, by simp; omega⟩ : Fin (F₁ * F₂).weight) ∈ I
    let I₂ : Finset (Fin F₂.weight) :=
      Finset.univ.filter fun w ↦ (⟨F₁.weight + w.1, by simp⟩ : Fin (F₁ * F₂).weight) ∈ I
    have heq := inducedSubforest_mul F₁ F₂ I
    have hw : (inducedSubforest (F₁ * F₂) I).weight =
        (inducedSubforest F₁ I₁).weight + (inducedSubforest F₂ I₂).weight := by
      rw [heq, DecoratedForest.weight_mul]
    obtain ⟨hemb₁, hemb₂⟩ := subforestVertexEmb_mul_left F₁ F₂ I
    rcases u with ⟨ku, hku⟩
    rcases v with ⟨kv, hkv⟩
    have hku' : ku < (inducedSubforest F₁ I₁).weight + (inducedSubforest F₂ I₂).weight := by
      omega
    have hkv' : kv < (inducedSubforest F₁ I₁).weight + (inducedSubforest F₂ I₂).weight := by
      omega
    by_cases hk₁ : ku < (inducedSubforest F₁ I₁).weight <;>
      by_cases hk₂ : kv < (inducedSubforest F₁ I₁).weight
    · have hu_eq : (⟨ku, hku⟩ : Fin (inducedSubforest (F₁ * F₂) I).weight) = ⟨ku, hku⟩ := rfl
      have hv_eq : (⟨kv, hkv⟩ : Fin (inducedSubforest (F₁ * F₂) I).weight) = ⟨kv, hkv⟩ := rfl
      rw [hemb₁ ⟨ku, hk₁⟩, hemb₁ ⟨kv, hk₂⟩, relAt_toForestMatrixN_mul_left_left,
        ih₁ I₁ ⟨ku, hk₁⟩ ⟨kv, hk₂⟩, relAt_toForestMatrixN_congr heq]
      exact (relAt_toForestMatrixN_mul_left_left (inducedSubforest F₁ I₁)
        (inducedSubforest F₂ I₂) ⟨ku, hk₁⟩ ⟨kv, hk₂⟩).symm
    · have hv_sub : kv - (inducedSubforest F₁ I₁).weight < (inducedSubforest F₂ I₂).weight := by
        omega
      have hv_eq : (⟨kv, hkv⟩ : Fin (inducedSubforest (F₁ * F₂) I).weight) =
          ⟨(inducedSubforest F₁ I₁).weight + (kv - (inducedSubforest F₁ I₁).weight),
            by rw [hw]; omega⟩ := Fin.ext (Nat.add_sub_of_le (le_of_not_gt hk₂)).symm
      rw [hv_eq, hemb₁ ⟨ku, hk₁⟩, hemb₂ ⟨kv - (inducedSubforest F₁ I₁).weight, hv_sub⟩,
        relAt_toForestMatrixN_mul_left_right, relAt_toForestMatrixN_congr heq]
      exact (relAt_toForestMatrixN_mul_left_right (inducedSubforest F₁ I₁)
        (inducedSubforest F₂ I₂) ⟨ku, hk₁⟩
        ⟨kv - (inducedSubforest F₁ I₁).weight, hv_sub⟩).symm
    · have hu_sub : ku - (inducedSubforest F₁ I₁).weight < (inducedSubforest F₂ I₂).weight := by
        omega
      have hu_eq : (⟨ku, hku⟩ : Fin (inducedSubforest (F₁ * F₂) I).weight) =
          ⟨(inducedSubforest F₁ I₁).weight + (ku - (inducedSubforest F₁ I₁).weight),
            by rw [hw]; omega⟩ := Fin.ext (Nat.add_sub_of_le (le_of_not_gt hk₁)).symm
      rw [hu_eq, hemb₂ ⟨ku - (inducedSubforest F₁ I₁).weight, hu_sub⟩, hemb₁ ⟨kv, hk₂⟩,
        relAt_toForestMatrixN_mul_right_left, relAt_toForestMatrixN_congr heq]
      exact (relAt_toForestMatrixN_mul_right_left (inducedSubforest F₁ I₁)
        (inducedSubforest F₂ I₂) ⟨ku - (inducedSubforest F₁ I₁).weight, hu_sub⟩
        ⟨kv, hk₂⟩).symm
    · have hu_sub : ku - (inducedSubforest F₁ I₁).weight < (inducedSubforest F₂ I₂).weight := by
        omega
      have hv_sub : kv - (inducedSubforest F₁ I₁).weight < (inducedSubforest F₂ I₂).weight := by
        omega
      have hu_eq : (⟨ku, hku⟩ : Fin (inducedSubforest (F₁ * F₂) I).weight) =
          ⟨(inducedSubforest F₁ I₁).weight + (ku - (inducedSubforest F₁ I₁).weight),
            by rw [hw]; omega⟩ := Fin.ext (Nat.add_sub_of_le (le_of_not_gt hk₁)).symm
      have hv_eq : (⟨kv, hkv⟩ : Fin (inducedSubforest (F₁ * F₂) I).weight) =
          ⟨(inducedSubforest F₁ I₁).weight + (kv - (inducedSubforest F₁ I₁).weight),
            by rw [hw]; omega⟩ := Fin.ext (Nat.add_sub_of_le (le_of_not_gt hk₂)).symm
      rw [hu_eq, hv_eq, hemb₂ ⟨ku - (inducedSubforest F₁ I₁).weight, hu_sub⟩,
        hemb₂ ⟨kv - (inducedSubforest F₁ I₁).weight, hv_sub⟩,
        relAt_toForestMatrixN_mul_right_right, ih₂ I₂, relAt_toForestMatrixN_congr heq]
      exact (relAt_toForestMatrixN_mul_right_right (inducedSubforest F₁ I₁)
        (inducedSubforest F₂ I₂) ⟨ku - (inducedSubforest F₁ I₁).weight, hu_sub⟩
        ⟨kv - (inducedSubforest F₁ I₁).weight, hv_sub⟩).symm

/-- Restricting the forest matrix `toForestMatrixN F` along the canonical vertex embedding
`subforestVertexEmb F I` produces `toForestMatrixN (inducedSubforest F I)`. -/
theorem submatrixForest_toForestMatrixN_subforestVertexEmb (F : DecoratedForest X Ω)
    (I : Finset (Fin F.weight)) :
    submatrixForest (toForestMatrixN F) (subforestVertexEmb F I)
        (subforestVertexEmb F I).strictMono =
      toForestMatrixN (inducedSubforest F I) := by
  refine ForestRepMatrixN.ext_decorAt_relAt (fun u ↦ ?_) (fun u v ↦ ?_)
  · rw [decorAt_submatrixForest, decorAt_toForestMatrixN_eq_forestVertexDecor,
      ← forestVertexDecor_inducedSubforest F I u, decorAt_toForestMatrixN_eq_forestVertexDecor]
  · rw [relAt_submatrixForest]
    exact relAt_toForestMatrixN_subforestVertexEmb_aux F I u v

/-- Relation entries of `toForestMatrixN (inducedSubforest F I)` pull back along
`subforestVertexEmb F I`. -/
theorem relAt_toForestMatrixN_inducedSubforest (F : DecoratedForest X Ω)
    (I : Finset (Fin F.weight)) (u v : Fin (inducedSubforest F I).weight) :
    relAt (toForestMatrixN (inducedSubforest F I)) u v =
      relAt (toForestMatrixN F) (subforestVertexEmb F I u) (subforestVertexEmb F I v) := by
  rw [← submatrixForest_toForestMatrixN_subforestVertexEmb F I, relAt_submatrixForest]

/-- The canonical vertex embedding `subforestVertexEmb F I` reflects and preserves the ancestor
relation `IsAncestorVertex`. -/
theorem isAncestorVertex_inducedSubforest_iff (F : DecoratedForest X Ω)
    (I : Finset (Fin F.weight)) (u v : Fin (inducedSubforest F I).weight) :
    IsAncestorVertex (inducedSubforest F I) u v ↔
      IsAncestorVertex F (subforestVertexEmb F I u) (subforestVertexEmb F I v) := by
  rw [isAncestorVertex_iff_relAt, isAncestorVertex_iff_relAt,
    (subforestVertexEmb F I).injective.eq_iff, (subforestVertexEmb F I).lt_iff_lt,
    relAt_toForestMatrixN_inducedSubforest]

/-- The canonical vertex embedding `subforestVertexEmb F I` reflects and preserves the planar
left-to-right relation `IsRightOfVertex`. -/
theorem isRightOfVertex_inducedSubforest_iff (F : DecoratedForest X Ω)
    (I : Finset (Fin F.weight)) (u v : Fin (inducedSubforest F I).weight) :
    IsRightOfVertex (inducedSubforest F I) u v ↔
      IsRightOfVertex F (subforestVertexEmb F I u) (subforestVertexEmb F I v) := by
  rw [isRightOfVertex_iff_relAt, isRightOfVertex_iff_relAt,
    (subforestVertexEmb F I).injective.eq_iff, (subforestVertexEmb F I).lt_iff_lt,
    relAt_toForestMatrixN_inducedSubforest]

/-- Structural characterization of `IsLeafVertex`: a vertex `v` of `F` is a leaf iff it has no
proper $\le_h$-descendants in `F`. -/
theorem isLeafVertex_iff_forall_isAncestorVertex (F : DecoratedForest X Ω) (v : Fin F.weight) :
    IsLeafVertex F v ↔ ∀ w : Fin F.weight, IsAncestorVertex F v w → w = v := by
  revert v
  induction F using DecoratedForest.operated_induction with
  | one => intro v; exact Fin.elim0 v
  | leafX x =>
    intro v
    refine ⟨fun _ w _ ↦ Fin.ext ?_, fun _ ↦ isLeafVertex_leafXForest x v⟩
    have hv := v.2; have hw := w.2; simp at hv hw; omega
  | graft ω G ih =>
    intro v
    rcases v with ⟨k, hk⟩
    cases k with
    | zero =>
      rw [isLeafVertex_graftForest_zero]
      constructor
      · rintro rfl w _
        exact Fin.ext (by have := w.2; simp at this; omega)
      · intro h
        by_contra hne
        have hpos : 0 < G.weight := by
          rw [Nat.pos_iff_ne_zero]; intro hw0
          exact hne (DecoratedForest.weight_eq_zero_iff.mp hw0)
        have hanc :
            IsAncestorVertex (graftForest ω G) ⟨0, hk⟩ (graftEmb ω G ⟨0, hpos⟩) := by
          rw [isAncestorVertex_iff_relAt]
          exact Or.inr ⟨Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _),
            relAt_toForestMatrixN_graft_zero_emb ω G ⟨0, hpos⟩⟩
        have heq := congrArg Fin.val (h (graftEmb ω G ⟨0, hpos⟩) hanc)
        simp at heq
    | succ k =>
      have hk' : k < G.weight := by simp at hk; omega
      have hv_eq :
          (⟨k + 1, hk⟩ : Fin (graftForest ω G).weight) = graftEmb ω G ⟨k, hk'⟩ := rfl
      have hl : IsLeafVertex (graftForest ω G) ⟨k + 1, hk⟩ ↔ IsLeafVertex G ⟨k, hk'⟩ :=
        isLeafVertex_graftForest_succ ω G ⟨k, hk'⟩
      rw [hl, ih ⟨k, hk'⟩, hv_eq]
      constructor
      · intro h w hanc
        rcases w with ⟨kw, hkw⟩
        cases kw with
        | zero =>
          rw [isAncestorVertex_iff_relAt] at hanc
          rcases hanc with heq | ⟨hlt, _⟩
          · exact absurd (congrArg Fin.val heq) (Nat.succ_ne_zero _)
          · exact absurd hlt (not_lt.mpr (Fin.mk_le_mk.mpr (Nat.zero_le _)))
        | succ kw =>
          have hkw' : kw < G.weight := by simp at hkw; omega
          have hw_eq : (⟨kw + 1, hkw⟩ : Fin (graftForest ω G).weight) =
              graftEmb ω G ⟨kw, hkw'⟩ := rfl
          rw [hw_eq] at hanc ⊢
          have hancG : IsAncestorVertex G ⟨k, hk'⟩ ⟨kw, hkw'⟩ := by
            rw [isAncestorVertex_iff_relAt] at hanc ⊢
            rcases hanc with heq | ⟨hlt, hrel⟩
            · exact Or.inl ((graftEmb ω G).injective heq)
            · rw [relAt_toForestMatrixN_graft_emb_emb] at hrel
              exact Or.inr ⟨Fin.mk_lt_mk.mpr (Nat.lt_of_succ_lt_succ hlt), hrel⟩
          exact congrArg (graftEmb ω G) (h ⟨kw, hkw'⟩ hancG)
      · intro h q hancG
        have hanc : IsAncestorVertex (graftForest ω G) (graftEmb ω G ⟨k, hk'⟩)
            (graftEmb ω G q) := by
          rw [isAncestorVertex_iff_relAt] at hancG ⊢
          rcases hancG with heq | ⟨hlt, hrel⟩
          · exact Or.inl (congrArg (graftEmb ω G) heq)
          · rw [relAt_toForestMatrixN_graft_emb_emb]
            exact Or.inr ⟨Fin.mk_lt_mk.mpr (Nat.succ_lt_succ hlt), hrel⟩
        exact (graftEmb ω G).injective (h (graftEmb ω G q) hanc)
  | mul F₁ F₂ ih₁ ih₂ =>
    intro v
    rcases v with ⟨k, hk⟩
    by_cases hk₁ : k < F₁.weight
    · have hv_eq :
          (⟨k, hk⟩ : Fin (F₁ * F₂).weight) = mulLeftEmb F₁ F₂ ⟨k, hk₁⟩ := rfl
      rw [hv_eq, isLeafVertex_mul_left, ih₁ ⟨k, hk₁⟩]
      constructor
      · intro h w hanc
        rcases w with ⟨kw, hkw⟩
        by_cases hkw₁ : kw < F₁.weight
        · have hw_eq :
              (⟨kw, hkw⟩ : Fin (F₁ * F₂).weight) = mulLeftEmb F₁ F₂ ⟨kw, hkw₁⟩ := rfl
          rw [hw_eq] at hanc ⊢
          have hanc₁ : IsAncestorVertex F₁ ⟨k, hk₁⟩ ⟨kw, hkw₁⟩ := by
            rw [isAncestorVertex_iff_relAt] at hanc ⊢
            rcases hanc with heq | ⟨hlt, hrel⟩
            · exact Or.inl ((mulLeftEmb F₁ F₂).injective heq)
            · rw [relAt_toForestMatrixN_mul_left_left] at hrel
              exact Or.inr ⟨hlt, hrel⟩
          exact congrArg (mulLeftEmb F₁ F₂) (h ⟨kw, hkw₁⟩ hanc₁)
        · have hkw₂ : kw - F₁.weight < F₂.weight := by simp at hkw; omega
          have hw_eq : (⟨kw, hkw⟩ : Fin (F₁ * F₂).weight) =
              mulRightEmb F₁ F₂ ⟨kw - F₁.weight, hkw₂⟩ := by
            ext; change kw = F₁.weight + (kw - F₁.weight); omega
          rw [hw_eq, isAncestorVertex_iff_relAt] at hanc
          rcases hanc with heq | ⟨_, hrel⟩
          · have hval := congrArg Fin.val heq; simp at hval; omega
          · rw [relAt_toForestMatrixN_mul_left_right] at hrel; cases hrel
      · intro h q hanc₁
        have hanc : IsAncestorVertex (F₁ * F₂) (mulLeftEmb F₁ F₂ ⟨k, hk₁⟩)
            (mulLeftEmb F₁ F₂ q) := by
          rw [isAncestorVertex_iff_relAt] at hanc₁ ⊢
          rcases hanc₁ with heq | ⟨hlt, hrel⟩
          · exact Or.inl (congrArg (mulLeftEmb F₁ F₂) heq)
          · rw [relAt_toForestMatrixN_mul_left_left]
            exact Or.inr ⟨hlt, hrel⟩
        exact (mulLeftEmb F₁ F₂).injective (h (mulLeftEmb F₁ F₂ q) hanc)
    · have hk₂ : k - F₁.weight < F₂.weight := by simp at hk; omega
      have hv_eq : (⟨k, hk⟩ : Fin (F₁ * F₂).weight) =
          mulRightEmb F₁ F₂ ⟨k - F₁.weight, hk₂⟩ := by
        ext; change k = F₁.weight + (k - F₁.weight); omega
      rw [hv_eq, isLeafVertex_mul_right, ih₂ ⟨k - F₁.weight, hk₂⟩]
      constructor
      · intro h w hanc
        rcases w with ⟨kw, hkw⟩
        by_cases hkw₁ : kw < F₁.weight
        · have hw_eq :
              (⟨kw, hkw⟩ : Fin (F₁ * F₂).weight) = mulLeftEmb F₁ F₂ ⟨kw, hkw₁⟩ := rfl
          rw [hw_eq, isAncestorVertex_iff_relAt] at hanc
          rcases hanc with heq | ⟨hlt, _⟩
          · have hval := congrArg Fin.val heq; simp at hval; omega
          · have hval : F₁.weight + (k - F₁.weight) < kw := hlt; omega
        · have hkw₂ : kw - F₁.weight < F₂.weight := by simp at hkw; omega
          have hw_eq : (⟨kw, hkw⟩ : Fin (F₁ * F₂).weight) =
              mulRightEmb F₁ F₂ ⟨kw - F₁.weight, hkw₂⟩ := by
            ext; change kw = F₁.weight + (kw - F₁.weight); omega
          rw [hw_eq] at hanc ⊢
          have hanc₂ :
              IsAncestorVertex F₂ ⟨k - F₁.weight, hk₂⟩ ⟨kw - F₁.weight, hkw₂⟩ := by
            rw [isAncestorVertex_iff_relAt] at hanc ⊢
            rcases hanc with heq | ⟨hlt, hrel⟩
            · exact Or.inl ((mulRightEmb F₁ F₂).injective heq)
            · rw [relAt_toForestMatrixN_mul_right_right] at hrel
              have hlt' :
                  (⟨k - F₁.weight, hk₂⟩ : Fin F₂.weight) < ⟨kw - F₁.weight, hkw₂⟩ := by
                change k - F₁.weight < kw - F₁.weight
                have hltv : F₁.weight + (k - F₁.weight) < F₁.weight + (kw - F₁.weight) := hlt
                omega
              exact Or.inr ⟨hlt', hrel⟩
          exact congrArg (mulRightEmb F₁ F₂) (h ⟨kw - F₁.weight, hkw₂⟩ hanc₂)
      · intro h q hanc₂
        have hanc : IsAncestorVertex (F₁ * F₂) (mulRightEmb F₁ F₂ ⟨k - F₁.weight, hk₂⟩)
            (mulRightEmb F₁ F₂ q) := by
          rw [isAncestorVertex_iff_relAt] at hanc₂ ⊢
          rcases hanc₂ with heq | ⟨hlt, hrel⟩
          · exact Or.inl (congrArg (mulRightEmb F₁ F₂) heq)
          · rw [relAt_toForestMatrixN_mul_right_right]
            have hlt' : mulRightEmb F₁ F₂ ⟨k - F₁.weight, hk₂⟩ < mulRightEmb F₁ F₂ q :=
              Nat.add_lt_add_left hlt F₁.weight
            exact Or.inr ⟨hlt', hrel⟩
        exact (mulRightEmb F₁ F₂).injective (h (mulRightEmb F₁ F₂ q) hanc)

end SubmatrixCompatibility

/-! ### 3. Shuffle Bijection Bridge -/

section ShuffleBridge

/-- Subset of `Fin m` consisting of the first `k` values of a permutation
`σ : Equiv.Perm (Fin (k + l))` transported along `hw : m = k + l`. -/
@[expose] def shuffleSubset {k l m : ℕ} (hw : m = k + l) (σ : Equiv.Perm (Fin (k + l))) :
    Finset (Fin m) :=
  Finset.univ.image (fun i : Fin k ↦ (σ (Fin.castAdd l i)).cast hw.symm)

/-- Definitional unfolding of `shuffleSubset`. -/
theorem shuffleSubset_def {k l m : ℕ} (hw : m = k + l) (σ : Equiv.Perm (Fin (k + l))) :
    shuffleSubset hw σ =
      Finset.univ.image (fun i : Fin k ↦ (σ (Fin.castAdd l i)).cast hw.symm) := rfl

/-- Membership characterization for `shuffleSubset`. -/
@[simp, grind =]
theorem mem_shuffleSubset_iff {k l m : ℕ} (hw : m = k + l) (σ : Equiv.Perm (Fin (k + l)))
    (v : Fin m) :
    v ∈ shuffleSubset hw σ ↔ ∃ i : Fin k, v = (σ (Fin.castAdd l i)).cast hw.symm := by
  simp [shuffleSubset_def, eq_comm]

/-- The cardinality of `shuffleSubset hw σ` equals `k`. -/
@[simp, grind =]
theorem card_shuffleSubset {k l m : ℕ} (hw : m = k + l) (σ : Equiv.Perm (Fin (k + l))) :
    (shuffleSubset hw σ).card = k := by
  rw [shuffleSubset_def, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have h1 := Fin.cast_injective hw.symm hab
    exact Fin.castAdd_injective k l (σ.injective h1)

/-- Membership characterization for the complement `(shuffleSubset hw σ)ᶜ`. -/
theorem mem_shuffleSubset_compl_iff {k l m : ℕ} (hw : m = k + l)
    (σ : Equiv.Perm (Fin (k + l))) (v : Fin m) :
    v ∈ (shuffleSubset hw σ)ᶜ ↔ ∃ j : Fin l, v = (σ (Fin.natAdd k j)).cast hw.symm := by
  rw [Finset.mem_compl, mem_shuffleSubset_iff]
  constructor
  · intro hnot
    have hpre : σ (σ.symm (v.cast hw)) = v.cast hw := σ.apply_symm_apply _
    generalize hu : σ.symm (v.cast hw) = u at hpre
    by_cases huk : u.1 < k
    · exfalso
      apply hnot
      refine ⟨⟨u.1, huk⟩, Fin.ext ?_⟩
      have hu_eq : u = Fin.castAdd l ⟨u.1, huk⟩ := Fin.ext rfl
      rw [← hu_eq, hpre]
      rfl
    · refine ⟨⟨u.1 - k, by omega⟩, Fin.ext ?_⟩
      have hu_eq : u = Fin.natAdd k ⟨u.1 - k, by omega⟩ := by
        ext; simp only [Fin.val_natAdd]; omega
      rw [← hu_eq, hpre]
      rfl
  · rintro ⟨j, rfl⟩ ⟨i, hi⟩
    have h1 := congrArg Fin.val (σ.injective (Fin.cast_injective hw.symm hi))
    simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
    omega

/-- The cardinality of `(shuffleSubset hw σ)ᶜ` equals `l`. -/
theorem card_shuffleSubset_compl {k l m : ℕ} (hw : m = k + l) (σ : Equiv.Perm (Fin (k + l))) :
    (shuffleSubset hw σ)ᶜ.card = l := by
  rw [Finset.card_compl, Fintype.card_fin, card_shuffleSubset, hw]
  omega

/-- For a `(k, l)`-shuffle `σ`, `subforestVertexEmb H (shuffleSubset hw σ)` sends `i` (cast from
`Fin k`) to `(σ (Fin.castAdd l i)).cast hw.symm`. -/
theorem subforestVertexEmb_shuffleSubset {X Ω : Type*} (H : DecoratedForest X Ω) {k l : ℕ}
    (hw : H.weight = k + l) {σ : Equiv.Perm (Fin (k + l))} (hσ : IsShuffle k l σ) (i : Fin k) :
    subforestVertexEmb H (shuffleSubset hw σ)
        (i.cast (by rw [weight_inducedSubforest, card_shuffleSubset])) =
      (σ (Fin.castAdd l i)).cast hw.symm := by
  have hcard : (inducedSubforest H (shuffleSubset hw σ)).weight = k := by
    rw [weight_inducedSubforest, card_shuffleSubset]
  let f : Fin (inducedSubforest H (shuffleSubset hw σ)).weight → Fin H.weight :=
    fun u ↦ (σ (Fin.castAdd l (u.cast hcard))).cast hw.symm
  have hf_mem : ∀ u, f u ∈ shuffleSubset hw σ := fun u ↦
    (mem_shuffleSubset_iff hw σ (f u)).mpr ⟨u.cast hcard, rfl⟩
  have hf_mono : StrictMono f := fun a b hab ↦ hσ.1 hab
  have heq : f = subforestVertexEmb H (shuffleSubset hw σ) := by
    rw [subforestVertexEmb_def]
    exact Finset.orderEmbOfFin_unique (weight_inducedSubforest H (shuffleSubset hw σ)).symm
      hf_mem hf_mono
  exact (congrFun heq (i.cast hcard.symm)).symm

/-- For a `(k, l)`-shuffle `σ`, `subforestVertexEmb H (shuffleSubset hw σ)ᶜ` sends `j` (cast from
`Fin l`) to `(σ (Fin.natAdd k j)).cast hw.symm`. -/
theorem subforestVertexEmb_shuffleSubset_compl {X Ω : Type*} (H : DecoratedForest X Ω) {k l : ℕ}
    (hw : H.weight = k + l) {σ : Equiv.Perm (Fin (k + l))} (hσ : IsShuffle k l σ) (j : Fin l) :
    subforestVertexEmb H (shuffleSubset hw σ)ᶜ
        (j.cast (by rw [weight_inducedSubforest, card_shuffleSubset_compl])) =
      (σ (Fin.natAdd k j)).cast hw.symm := by
  have hcard : (inducedSubforest H (shuffleSubset hw σ)ᶜ).weight = l := by
    rw [weight_inducedSubforest, card_shuffleSubset_compl]
  let f : Fin (inducedSubforest H (shuffleSubset hw σ)ᶜ).weight → Fin H.weight :=
    fun u ↦ (σ (Fin.natAdd k (u.cast hcard))).cast hw.symm
  have hf_mem : ∀ u, f u ∈ (shuffleSubset hw σ)ᶜ := fun u ↦
    (mem_shuffleSubset_compl_iff hw σ (f u)).mpr ⟨u.cast hcard, rfl⟩
  have hf_mono : StrictMono f := fun a b hab ↦ hσ.2 hab
  have heq : f = subforestVertexEmb H (shuffleSubset hw σ)ᶜ := by
    rw [subforestVertexEmb_def]
    exact Finset.orderEmbOfFin_unique (weight_inducedSubforest H (shuffleSubset hw σ)ᶜ).symm
      hf_mem hf_mono
  exact (congrFun heq (j.cast hcard.symm)).symm

private theorem submatrixForest_castWeight_eq_toForestMatrixN {X Ω : Type*}
    (H F : DecoratedForest X Ω) {m : ℕ} (hw : H.weight = m)
    (ι : Fin F.weight → Fin m) (hι : StrictMono ι)
    (I : Finset (Fin H.weight)) (hcard : (inducedSubforest H I).weight = F.weight)
    (hι_eq : ∀ i : Fin F.weight,
      (ι i).cast hw.symm = subforestVertexEmb H I (i.cast hcard.symm)) :
    submatrixForest ((toForestMatrixN H).castWeight hw) ι hι =
      (toForestMatrixN (inducedSubforest H I)).castWeight hcard := by
  rw [← submatrixForest_toForestMatrixN_subforestVertexEmb H I]
  refine ForestRepMatrixN.ext_decorAt_relAt (fun i ↦ ?_) (fun i j ↦ ?_)
  · simp [hι_eq i]
  · simp [hι_eq i, hι_eq j]

private theorem toForestMatrixN_castWeight_eq_iff {X Ω : Type*}
    {F₁ F₂ : DecoratedForest X Ω} (hw : F₁.weight = F₂.weight) :
    (toForestMatrixN F₁).castWeight hw = toForestMatrixN F₂ ↔ F₁ = F₂ := by
  constructor
  · intro h
    have h' := congrArg ofForestMatrixN h
    simpa using h'
  · rintro rfl
    simp

/-- For any `(F.weight, G.weight)`-shuffle `σ`, `(toForestMatrixN H).castWeight hw` belongs to
`shuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G)` if and only if the induced subforests
of `H` on `shuffleSubset hw σ` and its complement equal `F` and `G`. -/
theorem mem_shuffleMatrices_iff_inducedSubforest {X Ω : Type*}
    (F G H : DecoratedForest X Ω) (hw : H.weight = F.weight + G.weight)
    {σ : Equiv.Perm (Fin (F.weight + G.weight))} (hσ : IsShuffle F.weight G.weight σ) :
    (toForestMatrixN H).castWeight hw ∈
        shuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G) ↔
      inducedSubforest H (shuffleSubset hw σ) = F ∧
        inducedSubforest H (shuffleSubset hw σ)ᶜ = G := by
  rw [mem_shuffleMatrices_iff, isShuffleMatrixMatch_iff_submatrixForest hσ]
  have hwL : (inducedSubforest H (shuffleSubset hw σ)).weight = F.weight := by
    rw [weight_inducedSubforest, card_shuffleSubset]
  have hwR : (inducedSubforest H (shuffleSubset hw σ)ᶜ).weight = G.weight := by
    rw [weight_inducedSubforest, card_shuffleSubset_compl]
  rw [submatrixForest_castWeight_eq_toForestMatrixN H F hw
      (fun i ↦ σ (Fin.castAdd G.weight i)) hσ.1 (shuffleSubset hw σ) hwL
      (fun i ↦ (subforestVertexEmb_shuffleSubset H hw hσ i).symm),
    submatrixForest_castWeight_eq_toForestMatrixN H G hw
      (fun j ↦ σ (Fin.natAdd F.weight j)) hσ.2 (shuffleSubset hw σ)ᶜ hwR
      (fun j ↦ (subforestVertexEmb_shuffleSubset_compl H hw hσ j).symm),
    toForestMatrixN_castWeight_eq_iff hwL, toForestMatrixN_castWeight_eq_iff hwR]

/-- Any vertex subset `I : Finset (Fin H.weight)` with `inducedSubforest H I = F` and
`inducedSubforest H Iᶜ = G` forces `H.weight = F.weight + G.weight`. -/
theorem weight_eq_add_of_inducedSubforest {X Ω : Type*} {F G H : DecoratedForest X Ω}
    {I : Finset (Fin H.weight)} (hF : inducedSubforest H I = F)
    (hG : inducedSubforest H Iᶜ = G) :
    H.weight = F.weight + G.weight := by
  rw [← hF, ← hG, weight_inducedSubforest, weight_inducedSubforest, Finset.card_add_card_compl,
    Fintype.card_fin]

private lemma map_castOrderIso_shuffleSubset {k l m : ℕ} (hw : m = k + l)
    (σ : Equiv.Perm (Fin (k + l))) :
    (shuffleSubset hw σ).map (Fin.castOrderIso hw).toEmbedding =
      Finset.univ.image (fun i : Fin k ↦ σ (Fin.castAdd l i)) := by
  ext y
  simp only [Finset.mem_map, mem_shuffleSubset_iff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, Fin.ext rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(σ (Fin.castAdd l i)).cast hw.symm, ⟨i, rfl⟩, Fin.ext rfl⟩

/-- Canonical bijection between vertex subsets `I : Finset (Fin H.weight)` splitting `H` into
`inducedSubforest H I = F` and `inducedSubforest H Iᶜ = G` and pairs consisting of a
`(F.weight, G.weight)`-shuffle `σ` together with `(toForestMatrixN H).castWeight hw ∈
shuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G)`. -/
noncomputable def splitSubsetEquivShuffleMatch {X Ω : Type*}
    (F G H : DecoratedForest X Ω) (hw : H.weight = F.weight + G.weight) :
    { I : Finset (Fin H.weight) // inducedSubforest H I = F ∧ inducedSubforest H Iᶜ = G } ≃
      { σ : Equiv.Perm (Fin (F.weight + G.weight)) //
        σ ∈ shuffles F.weight G.weight ∧
          (toForestMatrixN H).castWeight hw ∈
            shuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G) } where
  toFun I :=
    let J := I.1.map (Fin.castOrderIso hw).toEmbedding
    have hJ : J.card = F.weight := by
      rw [Finset.card_map, ← weight_inducedSubforest H I.1, I.2.1]
    let p := (shuffleEquivPowersetCard F.weight G.weight).symm ⟨J, hJ⟩
    have hsub : shuffleSubset hw p.1 = I.1 := by
      have hp := congrArg Subtype.val
        ((shuffleEquivPowersetCard F.weight G.weight).apply_symm_apply ⟨J, hJ⟩)
      change Finset.univ.image (fun i : Fin F.weight ↦ p.1 (Fin.castAdd G.weight i)) = J at hp
      ext v
      have hmem : v.cast hw ∈ J ↔ v ∈ I.1 := by
        simp [J]
      rw [mem_shuffleSubset_iff, ← hmem, ← hp, Finset.mem_image]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, Finset.mem_univ i, Fin.ext rfl⟩
      · rintro ⟨i, _, hi⟩
        exact ⟨i, Fin.ext (congrArg Fin.val hi).symm⟩
    have hmatch : (toForestMatrixN H).castWeight hw ∈
        shuffleMatrices p.1 (toForestMatrixN F) (toForestMatrixN G) := by
      rw [mem_shuffleMatrices_iff_inducedSubforest F G H hw p.2, hsub]
      exact I.2
    ⟨p.1, mem_shuffles_iff.mpr p.2, hmatch⟩
  invFun σ :=
    ⟨shuffleSubset hw σ.1,
      (mem_shuffleMatrices_iff_inducedSubforest F G H hw (mem_shuffles_iff.mp σ.2.1)).mp σ.2.2⟩
  left_inv I := by
    refine Subtype.ext ?_
    dsimp only
    let J := I.1.map (Fin.castOrderIso hw).toEmbedding
    have hJ : J.card = F.weight := by
      rw [Finset.card_map, ← weight_inducedSubforest H I.1, I.2.1]
    let p := (shuffleEquivPowersetCard F.weight G.weight).symm ⟨J, hJ⟩
    have hp := congrArg Subtype.val ((shuffleEquivPowersetCard F.weight G.weight).apply_symm_apply
      ⟨J, hJ⟩)
    change Finset.univ.image (fun i : Fin F.weight ↦ p.1 (Fin.castAdd G.weight i)) = J at hp
    ext v
    have hmem : v.cast hw ∈ J ↔ v ∈ I.1 := by
      simp [J]
    rw [mem_shuffleSubset_iff, ← hmem, ← hp, Finset.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, Finset.mem_univ i, Fin.ext rfl⟩
    · rintro ⟨i, _, hi⟩
      exact ⟨i, Fin.ext (congrArg Fin.val hi).symm⟩
  right_inv σ := by
    refine Subtype.ext ?_
    dsimp only
    let hσ : IsShuffle F.weight G.weight σ.1 := mem_shuffles_iff.mp σ.2.1
    have hJ : ((shuffleSubset hw σ.1).map (Fin.castOrderIso hw).toEmbedding).card = F.weight := by
      rw [Finset.card_map, card_shuffleSubset]
    have hsub_eq : (⟨(shuffleSubset hw σ.1).map (Fin.castOrderIso hw).toEmbedding, hJ⟩ :
        { J : Finset (Fin (F.weight + G.weight)) // J.card = F.weight }) =
        shuffleEquivPowersetCard F.weight G.weight ⟨σ.1, hσ⟩ := by
      refine Subtype.ext ?_
      exact map_castOrderIso_shuffleSubset hw σ.1
    have happ :=
      congrArg (fun x ↦ ((shuffleEquivPowersetCard F.weight G.weight).symm x).1) hsub_eq
    simpa using happ

/-- Under `(splitSubsetEquivShuffleMatch F G H hw).symm`, the underlying vertex subset is
`shuffleSubset hw σ.1`. -/
@[simp, grind =]
theorem coe_splitSubsetEquivShuffleMatch_symm {X Ω : Type*}
    (F G H : DecoratedForest X Ω) (hw : H.weight = F.weight + G.weight)
    (σ : { σ : Equiv.Perm (Fin (F.weight + G.weight)) //
      σ ∈ shuffles F.weight G.weight ∧
        (toForestMatrixN H).castWeight hw ∈
          shuffleMatrices σ (toForestMatrixN F) (toForestMatrixN G) }) :
    ((splitSubsetEquivShuffleMatch F G H hw).symm σ : Finset (Fin H.weight)) =
      shuffleSubset hw σ.1 := by rfl

end ShuffleBridge

/-! ### 4. Concrete Tree, Grafting, Poset, and Forest Matrix Examples -/

section Examples

/-- Verification of the ten concrete decorated trees, checking `IsInternalOmegaTree` on their
underlying ordered trees together with their weights, root decorations, and depths. -/
theorem example_trees_section_two_one {X Ω : Type*} (α β γ : Ω) (x y : X) :
    let T₁ : DecoratedTree X Ω := .nodeΩ α []
    let T₂ : DecoratedTree X Ω := .leafX x
    let T₃ : DecoratedTree X Ω := .nodeΩ α [.nodeΩ β []]
    let T₄ : DecoratedTree X Ω := .nodeΩ α [.leafX x]
    let T₅ : DecoratedTree X Ω := .nodeΩ α [.nodeΩ γ [], .nodeΩ β []]
    let T₆ : DecoratedTree X Ω := .nodeΩ α [.nodeΩ γ [], .leafX x]
    let T₇ : DecoratedTree X Ω := .nodeΩ α [.leafX y, .leafX x]
    let T₈ : DecoratedTree X Ω := .nodeΩ α [.nodeΩ β [], .nodeΩ β [.nodeΩ γ []]]
    let T₉ : DecoratedTree X Ω := .nodeΩ α [.leafX x, .nodeΩ β [.nodeΩ γ []]]
    let T₁₀ : DecoratedTree X Ω := .nodeΩ α [.leafX y, .nodeΩ β [.leafX x]]
    (IsInternalOmegaTree T₁.toOrderedTree ∧
        T₁.weight = 1 ∧ T₁.rootDecor = .inr α ∧ T₁.depth = 1) ∧
    (IsInternalOmegaTree T₂.toOrderedTree ∧
        T₂.weight = 1 ∧ T₂.rootDecor = .inl x ∧ T₂.depth = 0) ∧
    (IsInternalOmegaTree T₃.toOrderedTree ∧
        T₃.weight = 2 ∧ T₃.rootDecor = .inr α ∧ T₃.depth = 2) ∧
    (IsInternalOmegaTree T₄.toOrderedTree ∧
        T₄.weight = 2 ∧ T₄.rootDecor = .inr α ∧ T₄.depth = 1) ∧
    (IsInternalOmegaTree T₅.toOrderedTree ∧
        T₅.weight = 3 ∧ T₅.rootDecor = .inr α ∧ T₅.depth = 2) ∧
    (IsInternalOmegaTree T₆.toOrderedTree ∧
        T₆.weight = 3 ∧ T₆.rootDecor = .inr α ∧ T₆.depth = 2) ∧
    (IsInternalOmegaTree T₇.toOrderedTree ∧
        T₇.weight = 3 ∧ T₇.rootDecor = .inr α ∧ T₇.depth = 1) ∧
    (IsInternalOmegaTree T₈.toOrderedTree ∧
        T₈.weight = 4 ∧ T₈.rootDecor = .inr α ∧ T₈.depth = 3) ∧
    (IsInternalOmegaTree T₉.toOrderedTree ∧
        T₉.weight = 4 ∧ T₉.rootDecor = .inr α ∧ T₉.depth = 3) ∧
    (IsInternalOmegaTree T₁₀.toOrderedTree ∧
        T₁₀.weight = 4 ∧ T₁₀.rootDecor = .inr α ∧ T₁₀.depth = 2) := by
  refine ⟨⟨?_, rfl, rfl, rfl⟩, ⟨?_, rfl, rfl, rfl⟩, ⟨?_, rfl, rfl, rfl⟩, ⟨?_, rfl, rfl, rfl⟩,
    ⟨?_, rfl, rfl, rfl⟩, ⟨?_, rfl, rfl, rfl⟩, ⟨?_, rfl, rfl, rfl⟩, ⟨?_, rfl, rfl, rfl⟩,
    ⟨?_, rfl, rfl, rfl⟩, ⟨?_, rfl, rfl, rfl⟩⟩ <;>
    exact DecoratedTree.isInternalOmegaTree_toOrderedTree _

/-- Verification of the concrete grafting examples together with their ordered-tree encodings,
depth-first pre-order decoration lists, weights, and depths. -/
theorem example_grafting_section_two_one {X Ω : Type*} (ω α β : Ω) (x y : X) :
    let F₁ : DecoratedForest X Ω := graftForest ω 1
    let T₂ : DecoratedTree X Ω := .nodeΩ ω [.leafX x, .nodeΩ α [.nodeΩ β []]]
    let F₂ : DecoratedForest X Ω := graftForest ω (leafXForest x * graftForest α (leafΩForest β))
    let T₃ : DecoratedTree X Ω := .nodeΩ ω [.nodeΩ α [.leafX y], .leafX x]
    let F₃ : DecoratedForest X Ω := graftForest ω (graftForest α (leafXForest y) * leafXForest x)
    (F₁ = leafΩForest ω ∧
        (DecoratedTree.nodeΩ (X := X) ω []).toOrderedTree = OrderedTree.node (.inr ω) [] ∧
        preOrderDecors F₁ = [.inr ω] ∧ F₁.weight = 1 ∧ F₁.depth = 1) ∧
    (F₂ = DecoratedForest.ofTree T₂ ∧
        T₂.toOrderedTree = OrderedTree.node (.inr ω)
          [OrderedTree.node (.inl x) [],
           OrderedTree.node (.inr α) [OrderedTree.node (.inr β) []]] ∧
        preOrderDecors F₂ = [.inr ω, .inl x, .inr α, .inr β] ∧
        F₂.weight = 4 ∧ F₂.depth = 3) ∧
    (F₃ = DecoratedForest.ofTree T₃ ∧
        T₃.toOrderedTree = OrderedTree.node (.inr ω)
          [OrderedTree.node (.inr α) [OrderedTree.node (.inl y) []],
           OrderedTree.node (.inl x) []] ∧
        preOrderDecors F₃ = [.inr ω, .inr α, .inl y, .inl x] ∧
        F₃.weight = 4 ∧ F₃.depth = 2) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Verification of the fourteen four-vertex planar rooted forests, showing that each carries
depth-first pre-order vertex decorations `[.inr a, .inr b, .inr c, .inr d]` and distinct
upper-triangular `relAt` poset signatures. -/
theorem example_four_vertex_total_order_forests {X Ω : Type*} (a b c d : Ω) :
    let F₁ : DecoratedForest X Ω := leafΩForest a * leafΩForest b * leafΩForest c * leafΩForest d
    let F₂ : DecoratedForest X Ω := leafΩForest a * leafΩForest b * graftForest c (leafΩForest d)
    let F₃ : DecoratedForest X Ω := leafΩForest a * graftForest b (leafΩForest c) * leafΩForest d
    let F₄ : DecoratedForest X Ω := graftForest a (leafΩForest b) * leafΩForest c * leafΩForest d
    let F₅ : DecoratedForest X Ω := graftForest a (leafΩForest b) * graftForest c (leafΩForest d)
    let F₆ : DecoratedForest X Ω := leafΩForest a * graftForest b (leafΩForest c * leafΩForest d)
    let F₇ : DecoratedForest X Ω := graftForest a (leafΩForest b * leafΩForest c) * leafΩForest d
    let F₈ : DecoratedForest X Ω :=
      leafΩForest a * graftForest b (graftForest c (leafΩForest d))
    let F₉ : DecoratedForest X Ω :=
      graftForest a (graftForest b (leafΩForest c)) * leafΩForest d
    let F₁₀ : DecoratedForest X Ω := graftForest a (leafΩForest b * leafΩForest c * leafΩForest d)
    let F₁₁ : DecoratedForest X Ω := graftForest a (graftForest b (leafΩForest c) * leafΩForest d)
    let F₁₂ : DecoratedForest X Ω := graftForest a (leafΩForest b * graftForest c (leafΩForest d))
    let F₁₃ : DecoratedForest X Ω :=
      graftForest a (graftForest b (leafΩForest c * leafΩForest d))
    let F₁₄ : DecoratedForest X Ω :=
      graftForest a (graftForest b (graftForest c (leafΩForest d)))
    let rel6 (F : DecoratedForest X Ω) (hw : F.weight = 4) :=
      let M := (toForestMatrixN F).castWeight hw
      (relAt M 0 1, relAt M 0 2, relAt M 0 3, relAt M 1 2, relAt M 1 3, relAt M 2 3)
    (preOrderDecors F₁ = [.inr a, .inr b, .inr c, .inr d] ∧
        rel6 F₁ (by simp [F₁]) = (.rightR, .rightR, .rightR, .rightR, .rightR, .rightR)) ∧
    (preOrderDecors F₂ = [.inr a, .inr b, .inr c, .inr d] ∧
        rel6 F₂ (by simp [F₂]) = (.rightR, .rightR, .rightR, .rightR, .rightR, .ancH)) ∧
    (preOrderDecors F₃ = [.inr a, .inr b, .inr c, .inr d] ∧
        rel6 F₃ (by simp [F₃]) = (.rightR, .rightR, .rightR, .ancH, .rightR, .rightR)) ∧
    (preOrderDecors F₄ = [.inr a, .inr b, .inr c, .inr d] ∧
        rel6 F₄ (by simp [F₄]) = (.ancH, .rightR, .rightR, .rightR, .rightR, .rightR)) ∧
    (preOrderDecors F₅ = [.inr a, .inr b, .inr c, .inr d] ∧
        rel6 F₅ (by simp [F₅]) = (.ancH, .rightR, .rightR, .rightR, .rightR, .ancH)) ∧
    (preOrderDecors F₆ = [.inr a, .inr b, .inr c, .inr d] ∧
        rel6 F₆ (by simp [F₆]) = (.rightR, .rightR, .rightR, .ancH, .ancH, .rightR)) ∧
    (preOrderDecors F₇ = [.inr a, .inr b, .inr c, .inr d] ∧
        rel6 F₇ (by simp [F₇]) = (.ancH, .ancH, .rightR, .rightR, .rightR, .rightR)) ∧
    (preOrderDecors F₈ = [.inr a, .inr b, .inr c, .inr d] ∧
        rel6 F₈ (by simp [F₈]) = (.rightR, .rightR, .rightR, .ancH, .ancH, .ancH)) ∧
    (preOrderDecors F₉ = [.inr a, .inr b, .inr c, .inr d] ∧
        rel6 F₉ (by simp [F₉]) = (.ancH, .ancH, .rightR, .ancH, .rightR, .rightR)) ∧
    (preOrderDecors F₁₀ = [.inr a, .inr b, .inr c, .inr d] ∧
        rel6 F₁₀ (by simp [F₁₀]) = (.ancH, .ancH, .ancH, .rightR, .rightR, .rightR)) ∧
    (preOrderDecors F₁₁ = [.inr a, .inr b, .inr c, .inr d] ∧
        rel6 F₁₁ (by simp [F₁₁]) = (.ancH, .ancH, .ancH, .ancH, .rightR, .rightR)) ∧
    (preOrderDecors F₁₂ = [.inr a, .inr b, .inr c, .inr d] ∧
        rel6 F₁₂ (by simp [F₁₂]) = (.ancH, .ancH, .ancH, .rightR, .rightR, .ancH)) ∧
    (preOrderDecors F₁₃ = [.inr a, .inr b, .inr c, .inr d] ∧
        rel6 F₁₃ (by simp [F₁₃]) = (.ancH, .ancH, .ancH, .ancH, .ancH, .rightR)) ∧
    (preOrderDecors F₁₄ = [.inr a, .inr b, .inr c, .inr d] ∧
        rel6 F₁₄ (by simp [F₁₄]) = (.ancH, .ancH, .ancH, .ancH, .ancH, .ancH)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals rfl

/-- Explicit entry-by-entry verification of the five basic forest matrix examples. -/
theorem example_forest_matrices_section_two_five {X Ω : Type*} (α β : Ω) (x y : X) :
    let F₁ : DecoratedForest X Ω := leafXForest x
    let F₂ : DecoratedForest X Ω := graftForest α (leafXForest x)
    let F₃ : DecoratedForest X Ω := leafΩForest α * leafXForest x
    let F₄ : DecoratedForest X Ω := graftForest α (leafXForest x * leafXForest y)
    let F₅ : DecoratedForest X Ω := graftForest α (graftForest β (leafXForest x))
    (((toForestMatrixN F₁).castWeight (by simp [F₁])).1 = Matrix.of fun (_ : Fin 1) (c : Fin 2) ↦
      match c.1 with
      | 0 => Sum.inl (Sum.inl x)
      | _ => Sum.inr .eqSym) ∧
    (((toForestMatrixN F₂).castWeight (by simp [F₂])).1 = Matrix.of fun (r : Fin 2) (c : Fin 3) ↦
      match r.1, c.1 with
      | 0, 0 => Sum.inl (Sum.inr α)
      | 0, 1 => Sum.inr .eqSym
      | 0, 2 => Sum.inr .ancH
      | 1, 0 => Sum.inl (Sum.inl x)
      | 1, 1 => Sum.inr .zero
      | _, _ => Sum.inr .eqSym) ∧
    (((toForestMatrixN F₃).castWeight (by simp [F₃])).1 = Matrix.of fun (r : Fin 2) (c : Fin 3) ↦
      match r.1, c.1 with
      | 0, 0 => Sum.inl (Sum.inr α)
      | 0, 1 => Sum.inr .eqSym
      | 0, 2 => Sum.inr .rightR
      | 1, 0 => Sum.inl (Sum.inl x)
      | 1, 1 => Sum.inr .zero
      | _, _ => Sum.inr .eqSym) ∧
    (((toForestMatrixN F₄).castWeight (by simp [F₄])).1 = Matrix.of fun (r : Fin 3) (c : Fin 4) ↦
      match r.1, c.1 with
      | 0, 0 => Sum.inl (Sum.inr α)
      | 0, 1 => Sum.inr .eqSym
      | 0, 2 => Sum.inr .ancH
      | 0, 3 => Sum.inr .ancH
      | 1, 0 => Sum.inl (Sum.inl x)
      | 1, 1 => Sum.inr .zero
      | 1, 2 => Sum.inr .eqSym
      | 1, 3 => Sum.inr .rightR
      | 2, 0 => Sum.inl (Sum.inl y)
      | 2, 1 => Sum.inr .zero
      | 2, 2 => Sum.inr .zero
      | _, _ => Sum.inr .eqSym) ∧
    (((toForestMatrixN F₅).castWeight (by simp [F₅])).1 = Matrix.of fun (r : Fin 3) (c : Fin 4) ↦
      match r.1, c.1 with
      | 0, 0 => Sum.inl (Sum.inr α)
      | 0, 1 => Sum.inr .eqSym
      | 0, 2 => Sum.inr .ancH
      | 0, 3 => Sum.inr .ancH
      | 1, 0 => Sum.inl (Sum.inr β)
      | 1, 1 => Sum.inr .zero
      | 1, 2 => Sum.inr .eqSym
      | 1, 3 => Sum.inr .ancH
      | 2, 0 => Sum.inl (Sum.inl x)
      | 2, 1 => Sum.inr .zero
      | 2, 2 => Sum.inr .zero
      | _, _ => Sum.inr .eqSym) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext r c
      fin_cases r <;> fin_cases c <;> rfl

end Examples

end Papers.arxiv_2508_18658
