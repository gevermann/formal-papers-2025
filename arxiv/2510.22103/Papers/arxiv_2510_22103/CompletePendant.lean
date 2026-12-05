module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Carrion, Melissa M. Fuentes,
   Zaphenath Joseph, Alexander Nappo, "EKR-Type Theorems for Pendant Graph Constructions",
   arXiv:2510.22103v1, https://arxiv.org/abs/2510.22103v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22103.Defs
public import Papers.arxiv_2510_22103.GraphShift

import PaperLib.Combinatorics.SetFamily.Wilson

/-!
# Erdős–Ko–Rado Theorem for Complete Pendant Graphs

This module formalizes the shifting-and-shadow proof of the Erdős–Ko–Rado theorem and strict star
rigidity for the pendant complete graph $K_n^*$ (`pendantCompleteGraph n`) under standard Lean
axioms:

1. **Structure of independent `r`-sets and `r`-stars in $K_n^*$**: proves that every independent set
   of $K_n^*$ contains at most one base vertex from the clique $K_n$, characterizes membership in
   `indepFinsets (pendantCompleteGraph n) r`, computes the exact cardinalities
   `#(indepStar (pendantCompleteGraph n) r (Sum.inl i)) = (n - 1).choose (r - 1)` and
   `#(indepStar (pendantCompleteGraph n) r (Sum.inr i)) = r * (n - 1).choose (r - 1)`, and deduces
   `maxIndepStarCard (pendantCompleteGraph n) r = r * (n - 1).choose (r - 1)`.
2. **Shifting and Katona shadow bound on the base-containing subfamily**: stabilizes any
   intersecting `r`-independent family via vertex-to-pendant compressions
   `graphShift (Sum.inl i) (Sum.inr i)`, defines the pendant trace `pendantBaseTrace`
   ($\mathcal{A}_1'$), its star trace `starPendantTrace` ($\mathcal{P}_1''$), and its complement
   trace `complPendantTrace` ($\overline{\mathcal{P}_1''}$), proves that `pendantBaseTrace` is
   intersecting, establishes pairwise `(n - 2 * r + 2)`-intersection on `complPendantTrace`, applies
   Katona's shadow bound `katona_sShadow_bound`, proves disjointness of `starPendantTrace` from
   `sShadow (r - 2) (complPendantTrace ...)`, and combines the resulting trace bound with classical
   Erdős–Ko–Rado on pure-pendant `r`-sets to establish `#𝒜 ≤ r * (n - 1).choose (r - 1)` for all
   `1 ≤ r` and `2 * r ≤ n`.
3. **`r`-EKR, strict `r`-EKR, pendant-star rigidity, and the `r = 1` boundary**: deduces
   `IsREKR (pendantCompleteGraph n) r` for all `0 < n` and `2 * r ≤ n` (as well as when `1 ≤ r`
   and `2 * r ≤ n`), proves strict star equality on shift-stable families via
   `Finset.card_eq_choose_pred_iff_exists_starFamily` together with a single-step unshifting
   rigidity lemma along `graphShift (Sum.inl j) (Sum.inr j)` to obtain pendant-star uniqueness for
   `2 ≤ r` and `2 * r < n` as well as `IsStrictlyREKR (pendantCompleteGraph n) r` for all
   `2 * r < n`, and exhibits the `r = 1, n ≥ 3` base-star witness alongside a concrete
   `n = 5, r = 2` non-vacuity witness.

## Main declarations

- `Papers.arxiv_2510_22103.eq_of_inl_mem_of_mem_indepFinsets_pendantCompleteGraph`,
  `Papers.arxiv_2510_22103.mem_indepFinsets_pendantCompleteGraph_iff`,
  `Papers.arxiv_2510_22103.card_base_le_one_of_mem_indepFinsets_pendantCompleteGraph`.
- `Papers.arxiv_2510_22103.card_indepStar_pendantCompleteGraph_inl`,
  `Papers.arxiv_2510_22103.card_indepStar_pendantCompleteGraph_inr`,
  `Papers.arxiv_2510_22103.maxIndepStarCard_pendantCompleteGraph`.
- `Papers.arxiv_2510_22103.pendantBaseTrace`, `Papers.arxiv_2510_22103.starPendantTrace`,
  `Papers.arxiv_2510_22103.complPendantTrace`,
  `Papers.arxiv_2510_22103.intersecting_pendantBaseTrace`,
  `Papers.arxiv_2510_22103.le_card_inter_complPendantTrace`,
  `Papers.arxiv_2510_22103.card_complPendantTrace_le_card_sShadow`,
  `Papers.arxiv_2510_22103.disjoint_starPendantTrace_sShadow_complPendantTrace`,
  `Papers.arxiv_2510_22103.card_pendantBaseTrace_le`,
  `Papers.arxiv_2510_22103.card_baseSubfamily_le_pendantCompleteGraph`,
  `Papers.arxiv_2510_22103.card_le_of_isIntersectingIndep_pendantCompleteGraph`.
- `Papers.arxiv_2510_22103.isREKR_pendantCompleteGraph`,
  `Papers.arxiv_2510_22103.isREKR_pendantCompleteGraph_of_pos`,
  `Papers.arxiv_2510_22103.isStrictlyREKR_pendantCompleteGraph`,
  `Papers.arxiv_2510_22103.eq_indepStar_inr_of_card_eq_pendantCompleteGraph`,
  `Papers.arxiv_2510_22103.eq_indepStar_inr_of_isLargestIntersectingIndep_pendantCompleteGraph`,
  `Papers.arxiv_2510_22103.baseStar_one_counterexample_pendantCompleteGraph`,
  `Papers.arxiv_2510_22103.pendantCompleteGraph_five_two_witness`.

## Source correspondence

From `arXiv:2510.22103v1`, Section 2:

- `\label{thm:Katona}`: Katona's shadow bound (`katona_sShadow_bound` in `GraphShift.lean`,
  specialized in `card_complPendantTrace_le_card_sShadow`).
- `\label{cl:intersecting}` (Claim 1): `intersecting_pendantBaseTrace`.
- `\label{cl:katona-parameters}` (Claim 2): `le_card_inter_complPendantTrace` and
  `card_complPendantTrace_le_card_sShadow`.
- `\label{cl:disjoint}` (Claim 3): `disjoint_starPendantTrace_sShadow_complPendantTrace`,
  `card_pendantBaseTrace_le`, and `card_baseSubfamily_le_pendantCompleteGraph`.
- `\label{thm:KnstarEKR}` (Theorem 2): `card_le_of_isIntersectingIndep_pendantCompleteGraph`,
  `isREKR_pendantCompleteGraph`, `isREKR_pendantCompleteGraph_of_pos`,
  `isStrictlyREKR_pendantCompleteGraph`, `eq_indepStar_inr_of_card_eq_pendantCompleteGraph`, and
  `eq_indepStar_inr_of_isLargestIntersectingIndep_pendantCompleteGraph`.

## Formalization notes

- Section 2, Theorem 2, second sentence (`arXiv:2510.22103v1`): the
  statement asserts without `r ≥ 2` that whenever `n > 2r`, equality holds *only* for an `r`-star
  centered at a pendant vertex. At the boundary `r = 1` with `n ≥ 3` (where `n > 2r = 2` holds),
  every vertex of $K_n^*$ defines a singleton `1`-star of maximum cardinality
  `1 = 1 * (n - 1).choose 0`; thus $K_n^*$ is strictly `1`-EKR
  (`isStrictlyREKR_pendantCompleteGraph`), while a `1`-star centered at a base vertex
  `Sum.inl ⟨0, _⟩` also attains the maximum cardinality `1` and is distinct from every pendant
  `1`-star (`baseStar_one_counterexample_pendantCompleteGraph`). For `2 ≤ r` and `2 * r < n`,
  pendant-centered `r`-stars are indeed the unique extremal families
  (`eq_indepStar_inr_of_card_eq_pendantCompleteGraph`,
  `eq_indepStar_inr_of_isLargestIntersectingIndep_pendantCompleteGraph`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2510_22103

/-! ### 1. Independent `r`-sets and `r`-stars of `pendantCompleteGraph n` -/

section StructureAndStars

private def inlEmb (n : ℕ) : Fin n ↪ Fin n ⊕ Fin n :=
  ⟨Sum.inl, Sum.inl_injective⟩

private def inrEmb (n : ℕ) : Fin n ↪ Fin n ⊕ Fin n :=
  ⟨Sum.inr, Sum.inr_injective⟩

@[simp]
private lemma inlEmb_apply (n : ℕ) (i : Fin n) : inlEmb n i = Sum.inl i := rfl

@[simp]
private lemma inrEmb_apply (n : ℕ) (i : Fin n) : inrEmb n i = Sum.inr i := rfl

private def basePart {n : ℕ} (A : Finset (Fin n ⊕ Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ Sum.inl i ∈ A)

private def pendantPart {n : ℕ} (A : Finset (Fin n ⊕ Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ Sum.inr i ∈ A)

@[simp]
private lemma mem_basePart {n : ℕ} {A : Finset (Fin n ⊕ Fin n)} {i : Fin n} :
    i ∈ basePart A ↔ Sum.inl i ∈ A := by
  simp [basePart]

@[simp]
private lemma mem_pendantPart {n : ℕ} {A : Finset (Fin n ⊕ Fin n)} {i : Fin n} :
    i ∈ pendantPart A ↔ Sum.inr i ∈ A := by
  simp [pendantPart]

private lemma disjoint_map_inlEmb_map_inrEmb {n : ℕ} (B P : Finset (Fin n)) :
    Disjoint (B.map (inlEmb n)) (P.map (inrEmb n)) := by
  rw [Finset.disjoint_left]
  intro x hxB hxP
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hxB
  obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hxP
  exact Sum.inl_ne_inr hj.symm

private lemma map_basePart_union_map_pendantPart {n : ℕ} (A : Finset (Fin n ⊕ Fin n)) :
    (basePart A).map (inlEmb n) ∪ (pendantPart A).map (inrEmb n) = A := by
  ext x
  rcases x with i | i <;> simp

private lemma card_eq_card_basePart_add_card_pendantPart {n : ℕ} (A : Finset (Fin n ⊕ Fin n)) :
    #A = #(basePart A) + #(pendantPart A) := by
  conv_lhs => rw [← map_basePart_union_map_pendantPart A]
  rw [Finset.card_union_of_disjoint (disjoint_map_inlEmb_map_inrEmb _ _), Finset.card_map,
    Finset.card_map]

private lemma eq_map_pendantPart_of_forall_inl_notMem {n : ℕ} {A : Finset (Fin n ⊕ Fin n)}
    (h : ∀ i : Fin n, Sum.inl i ∉ A) :
    A = (pendantPart A).map (inrEmb n) := by
  have hb : basePart A = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    exact h i (mem_basePart.mp hi)
  conv_lhs => rw [← map_basePart_union_map_pendantPart A]
  rw [hb, Finset.map_empty, Finset.empty_union]

private lemma eq_insert_inl_map_pendantPart {n : ℕ} {A : Finset (Fin n ⊕ Fin n)} {i : Fin n}
    (hi : Sum.inl i ∈ A) (huniq : ∀ j : Fin n, Sum.inl j ∈ A → j = i) :
    A = insert (Sum.inl i) ((pendantPart A).map (inrEmb n)) := by
  have hb : basePart A = {i} := by
    ext j
    rw [mem_basePart, Finset.mem_singleton]
    exact ⟨huniq j, fun h ↦ h ▸ hi⟩
  conv_lhs => rw [← map_basePart_union_map_pendantPart A]
  rw [hb, Finset.map_singleton, inlEmb_apply, Finset.singleton_union]

@[simp]
private lemma pendantPart_map_inrEmb {n : ℕ} (P : Finset (Fin n)) :
    pendantPart (P.map (inrEmb n)) = P := by
  ext k
  simp

@[simp]
private lemma pendantPart_insert_inl {n : ℕ} (i : Fin n) (A : Finset (Fin n ⊕ Fin n)) :
    pendantPart (insert (Sum.inl i) A) = pendantPart A := by
  ext k
  simp

@[simp]
private lemma pendantPart_insert_inr {n : ℕ} (i : Fin n) (A : Finset (Fin n ⊕ Fin n)) :
    pendantPart (insert (Sum.inr i) A) = insert i (pendantPart A) := by
  ext k
  simp

/-- Because the base graph $K_n$ of `pendantCompleteGraph n` is a clique, any `r`-independent set
contains at most one base vertex `Sum.inl i`: any two base indices appearing in `A` coincide. -/
theorem eq_of_inl_mem_of_mem_indepFinsets_pendantCompleteGraph {n r : ℕ}
    {A : Finset (Fin n ⊕ Fin n)} (hA : A ∈ indepFinsets (pendantCompleteGraph n) r)
    {i j : Fin n} (hi : Sum.inl i ∈ A) (hj : Sum.inl j ∈ A) :
    i = j := by
  by_contra hij
  exact (SimpleGraph.mem_indepSetsOfCard_iff.mp hA).isIndepSet hi hj
    (Sum.inl_injective.ne hij) (((⊤ : SimpleGraph (Fin n)).coronaK1_adj_inl_inl i j).mpr hij)

private lemma inr_notMem_of_inl_mem_of_mem_indepFinsets {n r : ℕ} {A : Finset (Fin n ⊕ Fin n)}
    (hA : A ∈ indepFinsets (pendantCompleteGraph n) r) {i : Fin n} (hi : Sum.inl i ∈ A) :
    Sum.inr i ∉ A :=
  fun hir ↦ (SimpleGraph.mem_indepSetsOfCard_iff.mp hA).isIndepSet hi hir Sum.inl_ne_inr
    (((⊤ : SimpleGraph (Fin n)).coronaK1_adj_inl_inr i i).mpr rfl)

/-- Complete characterization of membership in `indepFinsets (pendantCompleteGraph n) r`: a finite
subset `A` of `Fin n ⊕ Fin n` is an `r`-element independent set of $K_n^*$ if and only if `#A = r`,
at most one base vertex `Sum.inl i` belongs to `A`, and no base vertex `Sum.inl i ∈ A` appears
together with its attached pendant `Sum.inr i`. -/
theorem mem_indepFinsets_pendantCompleteGraph_iff {n r : ℕ} {A : Finset (Fin n ⊕ Fin n)} :
    A ∈ indepFinsets (pendantCompleteGraph n) r ↔
      #A = r ∧
      (∀ i j : Fin n, Sum.inl i ∈ A → Sum.inl j ∈ A → i = j) ∧
      (∀ i : Fin n, Sum.inl i ∈ A → Sum.inr i ∉ A) := by
  constructor
  · intro hA
    exact ⟨(SimpleGraph.mem_indepSetsOfCard_iff.mp hA).card_eq, fun i j hi hj ↦
      eq_of_inl_mem_of_mem_indepFinsets_pendantCompleteGraph hA hi hj,
      fun i hi ↦ inr_notMem_of_inl_mem_of_mem_indepFinsets hA hi⟩
  · rintro ⟨hcard, huniq, hno_pair⟩
    rw [SimpleGraph.mem_indepSetsOfCard_iff, SimpleGraph.isNIndepSet_iff]
    refine ⟨?_, hcard⟩
    intro x hx y hy hxy hadj
    rw [Finset.mem_coe] at hx hy
    rcases x with i | i <;> rcases y with j | j
    · exact hxy (congrArg Sum.inl (huniq i j hx hy))
    · rw [SimpleGraph.coronaK1_adj_inl_inr] at hadj
      exact hno_pair i hx (hadj ▸ hy)
    · rw [SimpleGraph.coronaK1_adj_inr_inl] at hadj
      exact hno_pair j hy (hadj.symm ▸ hx)
    · exact SimpleGraph.not_coronaK1_adj_inr_inr _ i j hadj

/-- Every independent `r`-set of `pendantCompleteGraph n` contains at most one base vertex
`Sum.inl i`. -/
theorem card_base_le_one_of_mem_indepFinsets_pendantCompleteGraph {n r : ℕ}
    {A : Finset (Fin n ⊕ Fin n)} (hA : A ∈ indepFinsets (pendantCompleteGraph n) r) :
    #(Finset.univ.filter (fun i : Fin n ↦ Sum.inl i ∈ A)) ≤ 1 := by
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  exact eq_of_inl_mem_of_mem_indepFinsets_pendantCompleteGraph hA
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

private lemma map_inrEmb_mem_indepFinsets {n : ℕ} (P : Finset (Fin n)) :
    P.map (inrEmb n) ∈ indepFinsets (pendantCompleteGraph n) #P := by
  rw [mem_indepFinsets_pendantCompleteGraph_iff]
  refine ⟨Finset.card_map _, ?_, ?_⟩
  · intro i _ hi _
    obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hi
    exact (Sum.inl_ne_inr hk.symm).elim
  · intro i hi
    obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hi
    exact (Sum.inl_ne_inr hk.symm).elim

private lemma insert_inl_map_inrEmb_mem_indepFinsets {n : ℕ} {j : Fin n} {P : Finset (Fin n)}
    (hj : j ∉ P) :
    insert (Sum.inl j) (P.map (inrEmb n)) ∈ indepFinsets (pendantCompleteGraph n) (#P + 1) := by
  have hnot : Sum.inl j ∉ P.map (inrEmb n) := by simp [inrEmb]
  rw [mem_indepFinsets_pendantCompleteGraph_iff]
  refine ⟨by rw [Finset.card_insert_of_notMem hnot, Finset.card_map, Nat.add_comm], ?_, ?_⟩
  · intro a b ha hb
    have ha' : a = j := by
      rcases Finset.mem_insert.mp ha with h | h
      · exact Sum.inl_injective h
      · obtain ⟨k, -, hk⟩ := Finset.mem_map.mp h
        exact (Sum.inl_ne_inr hk.symm).elim
    have hb' : b = j := by
      rcases Finset.mem_insert.mp hb with h | h
      · exact Sum.inl_injective h
      · obtain ⟨k, -, hk⟩ := Finset.mem_map.mp h
        exact (Sum.inl_ne_inr hk.symm).elim
    rw [ha', hb']
  · intro a ha har
    have ha' : a = j := by
      rcases Finset.mem_insert.mp ha with h | h
      · exact Sum.inl_injective h
      · obtain ⟨k, -, hk⟩ := Finset.mem_map.mp h
        exact (Sum.inl_ne_inr hk.symm).elim
    subst ha'
    rcases Finset.mem_insert.mp har with h | h
    · exact Sum.inl_ne_inr h.symm
    · obtain ⟨k, hk, hkj⟩ := Finset.mem_map.mp h
      exact hj (Sum.inr_injective hkj ▸ hk)

/-- For `1 ≤ r`, the `r`-star of `pendantCompleteGraph n` centered at a base vertex `Sum.inl i` has
cardinality `(n - 1).choose (r - 1)`, corresponding to choosing `r - 1` pendant vertices from
`Fin n \ {i}`. -/
theorem card_indepStar_pendantCompleteGraph_inl {n r : ℕ} (hr : 1 ≤ r) (i : Fin n) :
    #(indepStar (pendantCompleteGraph n) r (Sum.inl i)) = (n - 1).choose (r - 1) := by
  have hbij : #(indepStar (pendantCompleteGraph n) r (Sum.inl i)) =
      #((Finset.univ.erase i).powersetCard (r - 1)) := by
    refine Finset.card_nbij' pendantPart
      (fun P ↦ insert (Sum.inl i) (P.map (inrEmb n))) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_coe] at hA
      have hA_ind : A ∈ indepFinsets (pendantCompleteGraph n) r :=
        SimpleGraph.indepStar_subset_indepSetsOfCard _ _ _ hA
      have hiA : Sum.inl i ∈ A := (SimpleGraph.mem_indepStar_iff.mp hA).2
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨fun k hk ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ k⟩, ?_⟩
      · intro hki
        exact inr_notMem_of_inl_mem_of_mem_indepFinsets hA_ind hiA
          (hki ▸ mem_pendantPart.mp hk)
      · have hAeq := eq_insert_inl_map_pendantPart hiA
          (fun j hj ↦ eq_of_inl_mem_of_mem_indepFinsets_pendantCompleteGraph hA_ind hj hiA)
        have hnot : Sum.inl i ∉ (pendantPart A).map (inrEmb n) := by simp [inrEmb]
        have hcard : #A = r := (SimpleGraph.mem_indepSetsOfCard_iff.mp hA_ind).card_eq
        rw [hAeq, Finset.card_insert_of_notMem hnot, Finset.card_map] at hcard
        omega
    · intro P hP
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hP
      have hiP : i ∉ P := fun hi ↦ (Finset.mem_erase.mp (hP.1 hi)).1 rfl
      have hmem := insert_inl_map_inrEmb_mem_indepFinsets hiP
      rw [hP.2, Nat.sub_add_cancel hr, SimpleGraph.mem_indepSetsOfCard_iff] at hmem
      rw [Finset.mem_coe, SimpleGraph.mem_indepStar_iff]
      exact ⟨hmem, Finset.mem_insert_self _ _⟩
    · intro A hA
      rw [Finset.mem_coe] at hA
      have hA_ind : A ∈ indepFinsets (pendantCompleteGraph n) r :=
        SimpleGraph.indepStar_subset_indepSetsOfCard _ _ _ hA
      have hiA : Sum.inl i ∈ A := (SimpleGraph.mem_indepStar_iff.mp hA).2
      exact (eq_insert_inl_map_pendantPart hiA
        (fun j hj ↦ eq_of_inl_mem_of_mem_indepFinsets_pendantCompleteGraph hA_ind hj hiA)).symm
    · intro P _
      simp
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

private def inrStarBaseFiber {n : ℕ} (i : Fin n) (r : ℕ) (j : Fin n) :
    Finset (Finset (Fin n ⊕ Fin n)) :=
  (((Finset.univ.erase i).erase j).powersetCard (r - 2)).image
    (fun P ↦ insert (Sum.inl j) ((insert i P).map (inrEmb n)))

private lemma card_inrStarBaseFiber {n r : ℕ} (i : Fin n) {j : Fin n}
    (hj : j ∈ Finset.univ.erase i) :
    #(inrStarBaseFiber i r j) = (n - 2).choose (r - 2) := by
  rw [inrStarBaseFiber, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Finset.card_erase_of_mem hj,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.sub_sub]
  · intro P hP Q hQ heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hP hQ
    have hiP : i ∉ P :=
      fun hi ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hP.1 hi))).1 rfl
    have hiQ : i ∉ Q :=
      fun hi ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hQ.1 hi))).1 rfl
    have hpend := congrArg (fun S ↦ (pendantPart S).erase i) heq
    simpa [hiP, hiQ] using hpend

/-- For `1 ≤ r` and `r ≤ n`, the `r`-star of `pendantCompleteGraph n` centered at a pendant vertex
`Sum.inr i` has cardinality `r * (n - 1).choose (r - 1)`, decomposed into `(n - 1).choose (r - 1)`
pure-pendant `r`-sets and `(n - 1) * (n - 2).choose (r - 2)` sets containing one base vertex
`Sum.inl j` with `j ≠ i`. -/
theorem card_indepStar_pendantCompleteGraph_inr {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (i : Fin n) :
    #(indepStar (pendantCompleteGraph n) r (Sum.inr i)) = r * (n - 1).choose (r - 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simp
  · let S := indepStar (pendantCompleteGraph n) r (Sum.inr i)
    let S₀ := S.filter (fun A ↦ ∀ j : Fin n, Sum.inl j ∉ A)
    let S₁ := S.filter (fun A ↦ ¬ ∀ j : Fin n, Sum.inl j ∉ A)
    have hpart : #S = #S₀ + #S₁ :=
      (S.card_filter_add_card_filter_not (fun A ↦ ∀ j : Fin n, Sum.inl j ∉ A)).symm
    have hS₀ : #S₀ = (n - 1).choose (r - 1) := by
      have hbij : #S₀ = #((Finset.univ.erase i).powersetCard (r - 1)) := by
        refine Finset.card_nbij' (fun A ↦ (pendantPart A).erase i)
          (fun P ↦ (insert i P).map (inrEmb n)) ?_ ?_ ?_ ?_
        · intro A hA
          rw [Finset.mem_coe, Finset.mem_filter] at hA
          have hA_ind : A ∈ indepFinsets (pendantCompleteGraph n) r :=
            SimpleGraph.indepStar_subset_indepSetsOfCard _ _ _ hA.1
          have hir : Sum.inr i ∈ A := (SimpleGraph.mem_indepStar_iff.mp hA.1).2
          have hAeq := eq_map_pendantPart_of_forall_inl_notMem hA.2
          have hcard : #(pendantPart A) = r := by
            have hc := (SimpleGraph.mem_indepSetsOfCard_iff.mp hA_ind).card_eq
            rwa [hAeq, Finset.card_map] at hc
          have hiA : i ∈ pendantPart A := mem_pendantPart.mpr hir
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          exact ⟨fun k hk ↦ Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hk).1, Finset.mem_univ k⟩,
            by rw [Finset.card_erase_of_mem hiA, hcard]⟩
        · intro P hP
          rw [Finset.mem_coe, Finset.mem_powersetCard] at hP
          have hiP : i ∉ P := fun hi ↦ (Finset.mem_erase.mp (hP.1 hi)).1 rfl
          have hcardP : #(insert i P) = r := by
            rw [Finset.card_insert_of_notMem hiP, hP.2]
            omega
          have hmem := hcardP ▸ map_inrEmb_mem_indepFinsets (insert i P)
          rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_indepStar_iff]
          refine ⟨⟨SimpleGraph.mem_indepSetsOfCard_iff.mp hmem, ?_⟩, fun j hj ↦ ?_⟩
          · exact Finset.mem_map_of_mem _ (Finset.mem_insert_self i P)
          · obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hj
            exact Sum.inl_ne_inr hk.symm
        · intro A hA
          rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_indepStar_iff] at hA
          have hiA : i ∈ pendantPart A := mem_pendantPart.mpr hA.1.2
          dsimp only
          rw [Finset.insert_erase hiA]
          exact (eq_map_pendantPart_of_forall_inl_notMem hA.2).symm
        · intro P hP
          rw [Finset.mem_coe, Finset.mem_powersetCard] at hP
          have hiP : i ∉ P := fun hi ↦ (Finset.mem_erase.mp (hP.1 hi)).1 rfl
          dsimp only
          simp [hiP]
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    have hS₁_eq : S₁ = (Finset.univ.erase i).biUnion (inrStarBaseFiber i r) := by
      ext A
      simp only [S₁, S, Finset.mem_filter, SimpleGraph.mem_indepStar_iff,
        ← SimpleGraph.mem_indepSetsOfCard_iff, Finset.mem_biUnion, inrStarBaseFiber,
        Finset.mem_image, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hA, hir⟩, hnot⟩
        push Not at hnot
        obtain ⟨j, hj⟩ := hnot
        have hji : j ≠ i := fun h ↦
          inr_notMem_of_inl_mem_of_mem_indepFinsets hA (h ▸ hj) hir
        have hAeq := eq_insert_inl_map_pendantPart hj
          (fun k hk ↦ eq_of_inl_mem_of_mem_indepFinsets_pendantCompleteGraph hA hk hj)
        have hi_pend : i ∈ pendantPart A := mem_pendantPart.mpr hir
        have hj_pend : j ∉ pendantPart A :=
          mt mem_pendantPart.mp (inr_notMem_of_inl_mem_of_mem_indepFinsets hA hj)
        have hcard_pend : #(pendantPart A) = r - 1 := by
          have hc := (SimpleGraph.mem_indepSetsOfCard_iff.mp hA).card_eq
          have hnot_mem : Sum.inl j ∉ (pendantPart A).map (inrEmb n) := by simp [inrEmb]
          rw [hAeq, Finset.card_insert_of_notMem hnot_mem, Finset.card_map] at hc
          omega
        refine ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, (pendantPart A).erase i,
          ⟨?_, ?_⟩, ?_⟩
        · intro k hk
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          have hkA : k ∈ pendantPart A := Finset.mem_of_mem_erase hk
          exact Finset.mem_erase.mpr ⟨fun hkj ↦ hj_pend (hkj ▸ hkA),
            Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
        · rw [Finset.card_erase_of_mem hi_pend, hcard_pend]
          omega
        · rw [Finset.insert_erase hi_pend]
          exact hAeq.symm
      · rintro ⟨j, hj, P, ⟨hPsub, hPcard⟩, rfl⟩
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hiP : i ∉ P :=
          fun hi ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hPsub hi))).1 rfl
        have hjP : j ∉ P := fun hjm ↦ (Finset.mem_erase.mp (hPsub hjm)).1 rfl
        have hj_ins : j ∉ insert i P := by
          rw [Finset.mem_insert, not_or]
          exact ⟨hji, hjP⟩
        have hcard_ins : #(insert i P) + 1 = r := by
          rw [Finset.card_insert_of_notMem hiP, hPcard]
          omega
        refine ⟨⟨hcard_ins ▸ insert_inl_map_inrEmb_mem_indepFinsets hj_ins, ?_⟩, ?_⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (Finset.mem_insert_self i P))
        · push Not
          exact ⟨j, Finset.mem_insert_self _ _⟩
    have hdisj : ((Finset.univ.erase i : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (inrStarBaseFiber i r) := by
      intro j₁ _ j₂ _ hj₁₂
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro A hA₁ hA₂
      obtain ⟨P₁, -, rfl⟩ := Finset.mem_image.mp hA₁
      obtain ⟨P₂, -, hEq⟩ := Finset.mem_image.mp hA₂
      have hinl : Sum.inl j₁ ∈ insert (Sum.inl j₂) ((insert i P₂).map (inrEmb n)) :=
        hEq ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hinl with h | h
      · exact hj₁₂ (Sum.inl_injective h)
      · obtain ⟨k, -, hk⟩ := Finset.mem_map.mp h
        exact Sum.inl_ne_inr hk.symm
    have hS₁ : #S₁ = (n - 1) * (n - 2).choose (r - 2) := by
      rw [hS₁_eq, Finset.card_biUnion hdisj,
        Finset.sum_congr rfl (fun j hj ↦ card_inrStarBaseFiber i hj),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, Nat.nsmul_eq_mul]
    have habs : (n - 1) * (n - 2).choose (r - 2) = (n - 1).choose (r - 1) * (r - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 2) (r - 2)
      rwa [show n - 2 + 1 = n - 1 by omega, show r - 2 + 1 = r - 1 by omega] at h
    calc #S = #S₀ + #S₁ := hpart
      _ = (n - 1).choose (r - 1) + (n - 1) * (n - 2).choose (r - 2) := by rw [hS₀, hS₁]
      _ = (n - 1).choose (r - 1) + (n - 1).choose (r - 1) * (r - 1) := by rw [habs]
      _ = (1 + (r - 1)) * (n - 1).choose (r - 1) := by ring
      _ = r * (n - 1).choose (r - 1) := by rw [show 1 + (r - 1) = r by omega]

/-- For `1 ≤ r` and `r ≤ n`, the maximum `r`-star cardinality of `pendantCompleteGraph n` is
`r * (n - 1).choose (r - 1)`, attained at every pendant vertex `Sum.inr i`. -/
theorem maxIndepStarCard_pendantCompleteGraph {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    maxIndepStarCard (pendantCompleteGraph n) r = r * (n - 1).choose (r - 1) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  refine le_antisymm ?_ ?_
  · rw [maxIndepStarCard_def]
    refine Finset.sup_le fun v _ ↦ ?_
    rcases v with i | i
    · rw [card_indepStar_pendantCompleteGraph_inl hr i]
      simpa using Nat.mul_le_mul_right ((n - 1).choose (r - 1)) hr
    · rw [card_indepStar_pendantCompleteGraph_inr hr hrn i]
  · rw [← card_indepStar_pendantCompleteGraph_inr hr hrn i₀]
    exact card_indepStar_le_maxIndepStarCard (pendantCompleteGraph n) r (Sum.inr i₀)

end StructureAndStars

/-! ### 2. Shifting and Katona's shadow bound on `pendantCompleteGraph n` -/

section ShiftingAndShadow

private lemma isIntersectingIndep_graphShift_pendantCompleteGraph {n r : ℕ} (i : Fin n)
    {𝒜 : Finset (Finset (Fin n ⊕ Fin n))}
    (h𝒜 : IsIntersectingIndep (pendantCompleteGraph n) r 𝒜) :
    IsIntersectingIndep (pendantCompleteGraph n) r (graphShift (Sum.inl i) (Sum.inr i) 𝒜) := by
  refine isIntersectingIndep_graphShift h𝒜
    (((⊤ : SimpleGraph (Fin n)).coronaK1_adj_inl_inr i i).mpr rfl) ?_
  intro x hxu _ hadj
  rcases x with j | j
  · rw [SimpleGraph.coronaK1_adj_inr_inl] at hadj
    exact (hxu (congrArg Sum.inl hadj.symm)).elim
  · exact (SimpleGraph.not_coronaK1_adj_inr_inr _ i j hadj).elim

private lemma exists_reflTransGen_pendantShift_stable {n r : ℕ}
    {𝒜 : Finset (Finset (Fin n ⊕ Fin n))}
    (h𝒜 : IsIntersectingIndep (pendantCompleteGraph n) r 𝒜) :
    ∃ ℬ : Finset (Finset (Fin n ⊕ Fin n)),
      Relation.ReflTransGen
        (fun X Y ↦ ∃ i : Fin n, Y = graphShift (Sum.inl i) (Sum.inr i) X) 𝒜 ℬ ∧
      #ℬ = #𝒜 ∧
      IsIntersectingIndep (pendantCompleteGraph n) r ℬ ∧
      ∀ i : Fin n, graphShift (Sum.inl i) (Sum.inr i) ℬ = ℬ := by
  refine exists_reflTransGen_graphShift_stable (Finset.univ.map (inlEmb n))
    (fun i : Fin n ↦ (Sum.inl i, Sum.inr i))
    (fun i ↦ ((⊤ : SimpleGraph (Fin n)).coronaK1_adj_inl_inr i i).mpr rfl) ?_ ?_ ?_ h𝒜
  · intro i x hxu _ hadj
    rcases x with j | j
    · rw [SimpleGraph.coronaK1_adj_inr_inl] at hadj
      exact (hxu (congrArg Sum.inl hadj.symm)).elim
    · exact (SimpleGraph.not_coronaK1_adj_inr_inr _ i j hadj).elim
  · intro i
    exact Finset.mem_map_of_mem (inlEmb n) (Finset.mem_univ i)
  · intro i hmem
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hmem
    exact Sum.inl_ne_inr hj

/-- The pendant trace $\mathcal{A}_1'$ of a family `ℬ` on `Fin n ⊕ Fin n`, consisting of all
pendant index sets `X : Finset (Fin n)` whose union with at least one base vertex `Sum.inl i`
belongs to `ℬ`. -/
def pendantBaseTrace {n : ℕ} (ℬ : Finset (Finset (Fin n ⊕ Fin n))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun X : Finset (Fin n) ↦
    ∃ i : Fin n, insert (Sum.inl i) (X.map ⟨Sum.inr, Sum.inr_injective⟩) ∈ ℬ)

/-- Definitional unfolding of `pendantBaseTrace`. -/
theorem pendantBaseTrace_def {n : ℕ} (ℬ : Finset (Finset (Fin n ⊕ Fin n))) :
    pendantBaseTrace ℬ =
      Finset.univ.filter (fun X : Finset (Fin n) ↦
        ∃ i : Fin n, insert (Sum.inl i) (X.map ⟨Sum.inr, Sum.inr_injective⟩) ∈ ℬ) := by rfl

/-- Membership characterization for `pendantBaseTrace`: `X` belongs to `pendantBaseTrace ℬ` if and
only if inserting some base vertex `Sum.inl i` into the pendant image of `X` yields a member of
`ℬ`. -/
@[simp, grind =]
theorem mem_pendantBaseTrace {n : ℕ} {ℬ : Finset (Finset (Fin n ⊕ Fin n))} {X : Finset (Fin n)} :
    X ∈ pendantBaseTrace ℬ ↔
      ∃ i : Fin n, insert (Sum.inl i) (X.map ⟨Sum.inr, Sum.inr_injective⟩) ∈ ℬ := by
  simp only [pendantBaseTrace_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The `(r - 2)`-uniform star trace $\mathcal{P}_1'' = \{X \setminus \{p_1\} : X \in
\mathcal{A}_1', p_1 \in X\}$ of `pendantBaseTrace ℬ` with respect to a fixed pendant index
`p₁ : Fin n`. -/
def starPendantTrace {n : ℕ} (p₁ : Fin n) (ℬ : Finset (Finset (Fin n ⊕ Fin n))) :
    Finset (Finset (Fin n)) :=
  ((pendantBaseTrace ℬ).filter (fun X ↦ p₁ ∈ X)).image (fun X ↦ X.erase p₁)

/-- Definitional unfolding of `starPendantTrace`. -/
theorem starPendantTrace_def {n : ℕ} (p₁ : Fin n) (ℬ : Finset (Finset (Fin n ⊕ Fin n))) :
    starPendantTrace p₁ ℬ =
      ((pendantBaseTrace ℬ).filter (fun X ↦ p₁ ∈ X)).image (fun X ↦ X.erase p₁) := by rfl

/-- Membership characterization for `starPendantTrace`: `Y` belongs to `starPendantTrace p₁ ℬ` if
and only if `Y = X.erase p₁` for some `X ∈ pendantBaseTrace ℬ` containing `p₁`. -/
@[simp, grind =]
theorem mem_starPendantTrace {n : ℕ} {p₁ : Fin n} {ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    {Y : Finset (Fin n)} :
    Y ∈ starPendantTrace p₁ ℬ ↔
      ∃ X ∈ pendantBaseTrace ℬ, p₁ ∈ X ∧ X.erase p₁ = Y := by
  simp only [starPendantTrace_def, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨X, ⟨hX, hp₁⟩, hY⟩ ↦ ⟨X, hX, hp₁, hY⟩,
    fun ⟨X, hX, hp₁, hY⟩ ↦ ⟨X, ⟨hX, hp₁⟩, hY⟩⟩

/-- The `(n - r)`-uniform complement trace $\overline{\mathcal{P}_1''} = \{(P \setminus \{p_1\})
\setminus X : X \in \mathcal{A}_1', p_1 \notin X\}$ of `pendantBaseTrace ℬ` inside
`Finset.univ.erase p₁`. -/
def complPendantTrace {n : ℕ} (p₁ : Fin n) (ℬ : Finset (Finset (Fin n ⊕ Fin n))) :
    Finset (Finset (Fin n)) :=
  ((pendantBaseTrace ℬ).filter (fun X ↦ p₁ ∉ X)).image (fun X ↦ (Finset.univ.erase p₁) \ X)

/-- Definitional unfolding of `complPendantTrace`. -/
theorem complPendantTrace_def {n : ℕ} (p₁ : Fin n) (ℬ : Finset (Finset (Fin n ⊕ Fin n))) :
    complPendantTrace p₁ ℬ =
      ((pendantBaseTrace ℬ).filter (fun X ↦ p₁ ∉ X)).image
        (fun X ↦ (Finset.univ.erase p₁) \ X) := by rfl

/-- Membership characterization for `complPendantTrace`: `A` belongs to `complPendantTrace p₁ ℬ` if
and only if `A = (Finset.univ.erase p₁) \ X` for some `X ∈ pendantBaseTrace ℬ` avoiding `p₁`. -/
@[simp, grind =]
theorem mem_complPendantTrace {n : ℕ} {p₁ : Fin n} {ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    {A : Finset (Fin n)} :
    A ∈ complPendantTrace p₁ ℬ ↔
      ∃ X ∈ pendantBaseTrace ℬ, p₁ ∉ X ∧ (Finset.univ.erase p₁) \ X = A := by
  simp only [complPendantTrace_def, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨X, ⟨hX, hp₁⟩, hA⟩ ↦ ⟨X, hX, hp₁, hA⟩,
    fun ⟨X, hX, hp₁, hA⟩ ↦ ⟨X, ⟨hX, hp₁⟩, hA⟩⟩

private lemma card_mem_pendantBaseTrace {n r : ℕ} {ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    (hℬ : ℬ ⊆ indepFinsets (pendantCompleteGraph n) r) {X : Finset (Fin n)}
    (hX : X ∈ pendantBaseTrace ℬ) :
    #X = r - 1 ∧ 1 ≤ r := by
  obtain ⟨i, hi⟩ := mem_pendantBaseTrace.mp hX
  have hcard : #(insert (Sum.inl i) (X.map (inrEmb n))) = r :=
    (SimpleGraph.mem_indepSetsOfCard_iff.mp (hℬ hi)).card_eq
  have hnot : Sum.inl i ∉ X.map (inrEmb n) := by simp [inrEmb]
  rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at hcard
  omega

/-- For any intersecting `r`-independent family `ℬ` on `pendantCompleteGraph n` that is stable
under all vertex-to-pendant shifts `graphShift (Sum.inl i) (Sum.inr i)`, the pendant trace
`pendantBaseTrace ℬ` is pairwise intersecting. -/
theorem intersecting_pendantBaseTrace {n r : ℕ} {ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    (hℬ : IsIntersectingIndep (pendantCompleteGraph n) r ℬ)
    (hstab : ∀ i : Fin n, graphShift (Sum.inl i) (Sum.inr i) ℬ = ℬ) :
    (pendantBaseTrace ℬ : Set (Finset (Fin n))).Intersecting := by
  intro X hX Y hY hdisj
  obtain ⟨i, hA⟩ := mem_pendantBaseTrace.mp hX
  obtain ⟨j, hB⟩ := mem_pendantBaseTrace.mp hY
  let A := insert (Sum.inl i) (X.map (inrEmb n))
  let B := insert (Sum.inl j) (Y.map (inrEmb n))
  change A ∈ ℬ at hA
  change B ∈ ℬ at hB
  have hiX : i ∉ X := fun hi ↦
    inr_notMem_of_inl_mem_of_mem_indepFinsets (hℬ.1 hA) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem (inrEmb n) hi))
  by_cases hij : i = j
  · subst hij
    have hnot_inl : Sum.inl i ∉ Y.map (inrEmb n) := by simp [inrEmb]
    have hB' : insert (Sum.inr i) (Y.map (inrEmb n)) ∈ ℬ := by
      have hm := insert_erase_mem_of_graphShift_eq (hstab i) hB (Finset.mem_insert_self _ _)
      rwa [Finset.erase_insert hnot_inl] at hm
    refine (isIntersectingIndep_iff_not_disjoint.mp hℬ).2 hA hB'
      (Finset.disjoint_left.mpr fun z hzA hzB' ↦ ?_)
    rcases Finset.mem_insert.mp hzA with rfl | hzX
    · rcases Finset.mem_insert.mp hzB' with h | hzY
      · exact Sum.inl_ne_inr h
      · obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hzY
        exact Sum.inl_ne_inr hk.symm
    · obtain ⟨k, hkX, rfl⟩ := Finset.mem_map.mp hzX
      rcases Finset.mem_insert.mp hzB' with h | hzY
      · exact hiX (Sum.inr_injective h ▸ hkX)
      · obtain ⟨m, hmY, hmk⟩ := Finset.mem_map.mp hzY
        exact Finset.disjoint_left.mp hdisj hkX (Sum.inr_injective hmk ▸ hmY)
  · refine (isIntersectingIndep_iff_not_disjoint.mp hℬ).2 hA hB
      (Finset.disjoint_left.mpr fun z hzA hzB ↦ ?_)
    rcases Finset.mem_insert.mp hzA with rfl | hzX
    · rcases Finset.mem_insert.mp hzB with h | hzY
      · exact hij (Sum.inl_injective h)
      · obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hzY
        exact Sum.inl_ne_inr hk.symm
    · obtain ⟨k, hkX, rfl⟩ := Finset.mem_map.mp hzX
      rcases Finset.mem_insert.mp hzB with h | hzY
      · exact Sum.inl_ne_inr h.symm
      · obtain ⟨m, hmY, hmk⟩ := Finset.mem_map.mp hzY
        exact Finset.disjoint_left.mp hdisj hkX (Sum.inr_injective hmk ▸ hmY)

private lemma sized_complPendantTrace {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (p₁ : Fin n)
    {ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    (hℬ : ℬ ⊆ indepFinsets (pendantCompleteGraph n) r) :
    (complPendantTrace p₁ ℬ : Set (Finset (Fin n))).Sized (n - r) := by
  intro A hA
  obtain ⟨X, hX, hp₁X, rfl⟩ := mem_complPendantTrace.mp hA
  have hXP : X ⊆ Finset.univ.erase p₁ := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hp₁X (h ▸ hx), Finset.mem_univ x⟩
  have hXcard : #X = r - 1 := (card_mem_pendantBaseTrace hℬ hX).1
  have hadd := Finset.card_sdiff_add_card_eq_card hXP
  rw [Finset.card_erase_of_mem (Finset.mem_univ p₁), Finset.card_univ, Fintype.card_fin,
    hXcard] at hadd
  have hp₁ : 0 < n := p₁.pos
  omega

/-- For `2 ≤ r`, `2 * r ≤ n`, and any shift-stable intersecting `r`-independent family `ℬ` on
`pendantCompleteGraph n`, every pair of sets in `complPendantTrace p₁ ℬ` intersects in at least
`n - 2 * r + 2` elements. -/
theorem le_card_inter_complPendantTrace {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) (p₁ : Fin n)
    {ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    (hℬ : IsIntersectingIndep (pendantCompleteGraph n) r ℬ)
    (hstab : ∀ i : Fin n, graphShift (Sum.inl i) (Sum.inr i) ℬ = ℬ)
    {A B : Finset (Fin n)} (hA : A ∈ complPendantTrace p₁ ℬ)
    (hB : B ∈ complPendantTrace p₁ ℬ) :
    n - 2 * r + 2 ≤ #(A ∩ B) := by
  obtain ⟨A', hA', hp₁A', rfl⟩ := mem_complPendantTrace.mp hA
  obtain ⟨B', hB', hp₁B', rfl⟩ := mem_complPendantTrace.mp hB
  let P' := Finset.univ.erase p₁
  have hA'P : A' ⊆ P' := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hp₁A' (h ▸ hx), Finset.mem_univ x⟩
  have hB'P : B' ⊆ P' := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hp₁B' (h ▸ hx), Finset.mem_univ x⟩
  have hinter_eq : (P' \ A') ∩ (P' \ B') = P' \ (A' ∪ B') := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or]
    exact ⟨fun h ↦ ⟨h.1.1, h.1.2, h.2.2⟩, fun h ↦ ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩⟩
  have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hA'P hB'P)
  have hP'card : #P' = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p₁), Finset.card_univ, Fintype.card_fin]
  have hunion := Finset.card_union_add_card_inter A' B'
  have hA'card : #A' = r - 1 := (card_mem_pendantBaseTrace hℬ.1 hA').1
  have hB'card : #B' = r - 1 := (card_mem_pendantBaseTrace hℬ.1 hB').1
  have hint_pos : 1 ≤ #(A' ∩ B') := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp
    (intersecting_pendantBaseTrace hℬ hstab hA' hB'))
  rw [hinter_eq]
  omega

/-- Applying Katona's uniform shadow bound to `complPendantTrace p₁ ℬ` with `a = n - r` and
`b = n - 2 * r + 2` yields
`#(complPendantTrace p₁ ℬ) ≤ #(sShadow (r - 2) (complPendantTrace p₁ ℬ))` whenever `2 ≤ r` and
`2 * r ≤ n`. -/
theorem card_complPendantTrace_le_card_sShadow {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n)
    (p₁ : Fin n) {ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    (hℬ : IsIntersectingIndep (pendantCompleteGraph n) r ℬ)
    (hstab : ∀ i : Fin n, graphShift (Sum.inl i) (Sum.inr i) ℬ = ℬ) :
    #(complPendantTrace p₁ ℬ) ≤ #(sShadow (r - 2) (complPendantTrace p₁ ℬ)) := by
  have hba : n - 2 * r + 2 ≤ n - r := by omega
  have hsub : (n - r) - (n - 2 * r + 2) = r - 2 := by omega
  rw [← hsub]
  exact katona_sShadow_bound hba
    (sized_complPendantTrace (by omega) (by omega) p₁ hℬ.1)
    (fun _ hA _ hB ↦ le_card_inter_complPendantTrace hr hn p₁ hℬ hstab hA hB)

/-- For any shift-stable intersecting `r`-independent family `ℬ` on `pendantCompleteGraph n` and
any `p₁ : Fin n`, `starPendantTrace p₁ ℬ` and `sShadow (r - 2) (complPendantTrace p₁ ℬ)` are
disjoint. -/
theorem disjoint_starPendantTrace_sShadow_complPendantTrace {n r : ℕ} (p₁ : Fin n)
    {ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    (hℬ : IsIntersectingIndep (pendantCompleteGraph n) r ℬ)
    (hstab : ∀ i : Fin n, graphShift (Sum.inl i) (Sum.inr i) ℬ = ℬ) :
    Disjoint (starPendantTrace p₁ ℬ) (sShadow (r - 2) (complPendantTrace p₁ ℬ)) := by
  rw [Finset.disjoint_left]
  intro U hU₁ hU₂
  obtain ⟨X, hX, hp₁X, rfl⟩ := mem_starPendantTrace.mp hU₁
  obtain ⟨-, A, hA, hUA⟩ := mem_sShadow.mp hU₂
  obtain ⟨B', hB', hp₁B', rfl⟩ := mem_complPendantTrace.mp hA
  refine intersecting_pendantBaseTrace hℬ hstab hX hB'
    (Finset.disjoint_left.mpr fun x hxX hxB' ↦ ?_)
  have hxp₁ : x ≠ p₁ := fun h ↦ hp₁B' (h ▸ hxB')
  have hx_er : x ∈ X.erase p₁ := Finset.mem_erase.mpr ⟨hxp₁, hxX⟩
  exact (Finset.mem_sdiff.mp (hUA hx_er)).2 hxB'

/-- For `2 ≤ r`, `2 * r ≤ n`, and any shift-stable intersecting `r`-independent family `ℬ` on
`pendantCompleteGraph n`, the pendant trace satisfies
`#(pendantBaseTrace ℬ) ≤ (n - 1).choose (r - 2)`. -/
theorem card_pendantBaseTrace_le {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n)
    {ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    (hℬ : IsIntersectingIndep (pendantCompleteGraph n) r ℬ)
    (hstab : ∀ i : Fin n, graphShift (Sum.inl i) (Sum.inr i) ℬ = ℬ) :
    #(pendantBaseTrace ℬ) ≤ (n - 1).choose (r - 2) := by
  let p₁ : Fin n := ⟨0, by omega⟩
  let P₁' := (pendantBaseTrace ℬ).filter (fun X ↦ p₁ ∈ X)
  let cP₁' := (pendantBaseTrace ℬ).filter (fun X ↦ p₁ ∉ X)
  have hsplit : #(pendantBaseTrace ℬ) = #P₁' + #cP₁' :=
    ((pendantBaseTrace ℬ).card_filter_add_card_filter_not (fun X ↦ p₁ ∈ X)).symm
  have hcard_star : #(starPendantTrace p₁ ℬ) = #P₁' := by
    rw [starPendantTrace_def, Finset.card_image_of_injOn]
    intro X hX Y hY heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_filter] at hX hY
    rw [← Finset.insert_erase hX.2, ← Finset.insert_erase hY.2, heq]
  have hcard_compl : #(complPendantTrace p₁ ℬ) = #cP₁' := by
    rw [complPendantTrace_def, Finset.card_image_of_injOn]
    intro X hX Y hY heq
    rw [Finset.mem_coe, Finset.mem_filter] at hX hY
    have hXP : X ⊆ Finset.univ.erase p₁ := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hX.2 (h ▸ hx), Finset.mem_univ x⟩
    have hYP : Y ⊆ Finset.univ.erase p₁ := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hY.2 (h ▸ hx), Finset.mem_univ x⟩
    have hsdiff := congrArg (fun S ↦ (Finset.univ.erase p₁) \ S) heq
    rwa [sdiff_sdiff_eq_self hXP, sdiff_sdiff_eq_self hYP] at hsdiff
  have hsub_star : starPendantTrace p₁ ℬ ⊆ (Finset.univ.erase p₁).powersetCard (r - 2) := by
    intro U hU
    obtain ⟨X, hX, hp₁X, rfl⟩ := mem_starPendantTrace.mp hU
    have hXcard : #X = r - 1 := (card_mem_pendantBaseTrace hℬ.1 hX).1
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩, ?_⟩
    rw [Finset.card_erase_of_mem hp₁X, hXcard]
    omega
  have hsub_shad :
      sShadow (r - 2) (complPendantTrace p₁ ℬ) ⊆ (Finset.univ.erase p₁).powersetCard (r - 2) := by
    intro U hU
    obtain ⟨hUcard, A, hA, hUA⟩ := mem_sShadow.mp hU
    obtain ⟨X, -, -, rfl⟩ := mem_complPendantTrace.mp hA
    rw [Finset.mem_powersetCard]
    exact ⟨hUA.trans Finset.sdiff_subset, hUcard⟩
  have hsum_le : #(starPendantTrace p₁ ℬ) + #(sShadow (r - 2) (complPendantTrace p₁ ℬ)) ≤
      (n - 1).choose (r - 2) := by
    rw [← Finset.card_union_of_disjoint
      (disjoint_starPendantTrace_sShadow_complPendantTrace p₁ hℬ hstab)]
    calc #(starPendantTrace p₁ ℬ ∪ sShadow (r - 2) (complPendantTrace p₁ ℬ))
        ≤ #((Finset.univ.erase p₁).powersetCard (r - 2)) :=
          Finset.card_le_card (Finset.union_subset hsub_star hsub_shad)
      _ = (n - 1).choose (r - 2) := by
          rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ p₁),
            Finset.card_univ, Fintype.card_fin]
  calc #(pendantBaseTrace ℬ) = #P₁' + #cP₁' := hsplit
    _ = #(starPendantTrace p₁ ℬ) + #(complPendantTrace p₁ ℬ) := by rw [hcard_star, hcard_compl]
    _ ≤ #(starPendantTrace p₁ ℬ) + #(sShadow (r - 2) (complPendantTrace p₁ ℬ)) :=
        Nat.add_le_add_left (card_complPendantTrace_le_card_sShadow hr hn p₁ hℬ hstab) _
    _ ≤ (n - 1).choose (r - 2) := hsum_le

private def pendantOnlyFamily {n : ℕ} (ℬ : Finset (Finset (Fin n ⊕ Fin n))) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun P : Finset (Fin n) ↦ P.map (inrEmb n) ∈ ℬ)

private lemma mem_pendantOnlyFamily {n : ℕ} {ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    {P : Finset (Fin n)} :
    P ∈ pendantOnlyFamily ℬ ↔ P.map (inrEmb n) ∈ ℬ := by
  simp [pendantOnlyFamily]

private lemma card_filter_no_base_eq_card_pendantOnlyFamily {n : ℕ}
    (ℬ : Finset (Finset (Fin n ⊕ Fin n))) :
    #(ℬ.filter (fun B ↦ ∀ i : Fin n, Sum.inl i ∉ B)) = #(pendantOnlyFamily ℬ) := by
  refine Finset.card_nbij' pendantPart (fun P ↦ P.map (inrEmb n)) ?_ ?_ ?_ ?_
  · intro B hB
    rw [Finset.mem_coe, Finset.mem_filter] at hB
    rw [Finset.mem_coe, mem_pendantOnlyFamily, ← eq_map_pendantPart_of_forall_inl_notMem hB.2]
    exact hB.1
  · intro P hP
    rw [Finset.mem_coe, mem_pendantOnlyFamily] at hP
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨hP, fun i hi ↦ ?_⟩
    obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hi
    exact Sum.inl_ne_inr hk.symm
  · intro B hB
    rw [Finset.mem_coe, Finset.mem_filter] at hB
    exact (eq_map_pendantPart_of_forall_inl_notMem hB.2).symm
  · intro P _
    exact pendantPart_map_inrEmb P

private lemma sized_pendantOnlyFamily {n r : ℕ} {ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    (hℬ : ℬ ⊆ indepFinsets (pendantCompleteGraph n) r) :
    (pendantOnlyFamily ℬ : Set (Finset (Fin n))).Sized r := by
  intro P hP
  have hc := (SimpleGraph.mem_indepSetsOfCard_iff.mp (hℬ (mem_pendantOnlyFamily.mp hP))).card_eq
  rwa [Finset.card_map] at hc

private lemma intersecting_pendantOnlyFamily {n r : ℕ} {ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    (hℬ : IsIntersectingIndep (pendantCompleteGraph n) r ℬ) :
    (pendantOnlyFamily ℬ : Set (Finset (Fin n))).Intersecting := by
  intro P hP Q hQ hdisj
  exact (isIntersectingIndep_iff_not_disjoint.mp hℬ).2
    (mem_pendantOnlyFamily.mp hP) (mem_pendantOnlyFamily.mp hQ)
    ((Finset.disjoint_map (inrEmb n)).mpr hdisj)

private lemma card_pendantOnlyFamily_le {n r : ℕ} (hr : 1 ≤ r) (hn : 2 * r ≤ n)
    {ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    (hℬ : IsIntersectingIndep (pendantCompleteGraph n) r ℬ) :
    #(pendantOnlyFamily ℬ) ≤ (n - 1).choose (r - 1) := by
  simpa using PaperLib.Finset.card_le_choose_pred_of_sized_intersecting hr
    (by simpa using hn : 2 * r ≤ Fintype.card (Fin n))
    (sized_pendantOnlyFamily hℬ.1) (intersecting_pendantOnlyFamily hℬ)

private lemma card_filter_has_base_le_mul_pendantBaseTrace {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    (hℬ : ℬ ⊆ indepFinsets (pendantCompleteGraph n) r) :
    #(ℬ.filter (fun B ↦ ¬ ∀ i : Fin n, Sum.inl i ∉ B)) ≤
      (n - r + 1) * #(pendantBaseTrace ℬ) := by
  let ℬ₁ := ℬ.filter (fun B ↦ ¬ ∀ i : Fin n, Sum.inl i ∉ B)
  have hsub : ℬ₁ ⊆ (pendantBaseTrace ℬ).biUnion
      (fun X ↦ (Finset.univ \ X).image (fun i ↦ insert (Sum.inl i) (X.map (inrEmb n)))) := by
    intro B hB
    rw [Finset.mem_filter] at hB
    have hnot := hB.2
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hBeq := eq_insert_inl_map_pendantPart hi
      (fun j hj ↦ eq_of_inl_mem_of_mem_indepFinsets_pendantCompleteGraph (hℬ hB.1) hj hi)
    have hi_not : i ∉ pendantPart B :=
      mt mem_pendantPart.mp (inr_notMem_of_inl_mem_of_mem_indepFinsets (hℬ hB.1) hi)
    rw [Finset.mem_biUnion]
    refine ⟨pendantPart B, mem_pendantBaseTrace.mpr ⟨i, hBeq ▸ hB.1⟩, ?_⟩
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_not⟩, hBeq.symm⟩
  calc #ℬ₁ ≤ #((pendantBaseTrace ℬ).biUnion
          (fun X ↦ (Finset.univ \ X).image (fun i ↦ insert (Sum.inl i) (X.map (inrEmb n))))) :=
        Finset.card_le_card hsub
    _ ≤ ∑ X ∈ pendantBaseTrace ℬ,
          #((Finset.univ \ X).image (fun i ↦ insert (Sum.inl i) (X.map (inrEmb n)))) :=
        Finset.card_biUnion_le
    _ ≤ ∑ X ∈ pendantBaseTrace ℬ, (n - r + 1) := by
        refine Finset.sum_le_sum fun X hX ↦ ?_
        have hXcard : #X = r - 1 := (card_mem_pendantBaseTrace hℬ hX).1
        have hsdiff : #(Finset.univ \ X) = n - r + 1 := by
          have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
          rw [Finset.card_univ, Fintype.card_fin, hXcard] at h
          omega
        exact Finset.card_image_le.trans_eq hsdiff
    _ = (n - r + 1) * #(pendantBaseTrace ℬ) := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

/-- For `2 ≤ r`, `2 * r ≤ n`, and any shift-stable intersecting `r`-independent family `ℬ` on
`pendantCompleteGraph n`, the subfamily $\mathcal{A}_1$ of members of `ℬ` containing a base vertex
satisfies `#(ℬ.filter (fun B ↦ ∃ i : Fin n, Sum.inl i ∈ B)) ≤ (n - r + 1) * (n - 1).choose (r - 2)`.
-/
theorem card_baseSubfamily_le_pendantCompleteGraph {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n)
    {ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    (hℬ : IsIntersectingIndep (pendantCompleteGraph n) r ℬ)
    (hstab : ∀ i : Fin n, graphShift (Sum.inl i) (Sum.inr i) ℬ = ℬ) :
    #(ℬ.filter (fun B ↦ ∃ i : Fin n, Sum.inl i ∈ B)) ≤
      (n - r + 1) * (n - 1).choose (r - 2) := by
  have hcongr : ℬ.filter (fun B ↦ ∃ i : Fin n, Sum.inl i ∈ B) =
      ℬ.filter (fun B ↦ ¬ ∀ i : Fin n, Sum.inl i ∉ B) := by
    refine Finset.filter_congr fun B _ ↦ ?_
    push Not
    rfl
  rw [hcongr]
  exact (card_filter_has_base_le_mul_pendantBaseTrace (by omega) (by omega) hℬ.1).trans
    (Nat.mul_le_mul_left (n - r + 1) (card_pendantBaseTrace_le hr hn hℬ hstab))

private lemma choose_pred_add_mul_choose_sub_two {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) :
    (n - 1).choose (r - 1) + (n - r + 1) * (n - 1).choose (r - 2) =
      r * (n - 1).choose (r - 1) := by
  have habs := Nat.choose_succ_right_eq (n - 1) (r - 2)
  rw [show r - 2 + 1 = r - 1 by omega, show n - 1 - (r - 2) = n - r + 1 by omega] at habs
  calc (n - 1).choose (r - 1) + (n - r + 1) * (n - 1).choose (r - 2)
      = (n - 1).choose (r - 1) + ((n - 1).choose (r - 2) * (n - r + 1)) := by
          rw [Nat.mul_comm (n - r + 1)]
    _ = (n - 1).choose (r - 1) + (n - 1).choose (r - 1) * (r - 1) := by rw [← habs]
    _ = (1 + (r - 1)) * (n - 1).choose (r - 1) := by ring
    _ = r * (n - 1).choose (r - 1) := by rw [show 1 + (r - 1) = r by omega]

/-- For `1 ≤ r` and `2 * r ≤ n`, every intersecting `r`-independent family `𝒜` of
`pendantCompleteGraph n` has cardinality at most `r * (n - 1).choose (r - 1)`. -/
theorem card_le_of_isIntersectingIndep_pendantCompleteGraph {n r : ℕ} (hr : 1 ≤ r) (hn : 2 * r ≤ n)
    {𝒜 : Finset (Finset (Fin n ⊕ Fin n))}
    (h𝒜 : IsIntersectingIndep (pendantCompleteGraph n) r 𝒜) :
    #𝒜 ≤ r * (n - 1).choose (r - 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simpa using card_le_one_of_isIntersectingIndep_one h𝒜
  · obtain ⟨ℬ, -, hcardℬ, hℬ, hstab⟩ := exists_reflTransGen_pendantShift_stable h𝒜
    have hsplit : #ℬ = #(pendantOnlyFamily ℬ) +
        #(ℬ.filter (fun B ↦ ∃ i : Fin n, Sum.inl i ∈ B)) := by
      rw [← card_filter_no_base_eq_card_pendantOnlyFamily ℬ,
        show (ℬ.filter fun B ↦ ∃ i : Fin n, Sum.inl i ∈ B) =
          ℬ.filter (fun B ↦ ¬ ∀ i : Fin n, Sum.inl i ∉ B) by
          refine Finset.filter_congr fun _ _ ↦ ?_; push Not; rfl]
      exact (ℬ.card_filter_add_card_filter_not (fun B ↦ ∀ i : Fin n, Sum.inl i ∉ B)).symm
    have h0 := card_pendantOnlyFamily_le (by omega) hn hℬ
    have h1 := card_baseSubfamily_le_pendantCompleteGraph hr2 hn hℬ hstab
    rw [← hcardℬ, hsplit, ← choose_pred_add_mul_choose_sub_two hr2 (by omega)]
    exact Nat.add_le_add h0 h1

end ShiftingAndShadow

/-! ### 3. `r`-EKR, strict `r`-EKR, pendant-star rigidity, and `r = 1` boundary witness -/

section MainTheorems

/-- For all `n, r : ℕ` with `0 < n` and `2 * r ≤ n`, the pendant complete graph
`pendantCompleteGraph n` ($K_n^*$) has the `r`-EKR property. -/
theorem isREKR_pendantCompleteGraph {n r : ℕ} (hn0 : 0 < n) (hn : 2 * r ≤ n) :
    IsREKR (pendantCompleteGraph n) r := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inr ⟨0, hn0⟩⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact SimpleGraph.isEKR_zero (pendantCompleteGraph n)
  · rw [isREKR_iff_forall_card_le_maxIndepStarCard]
    intro 𝒜 h𝒜
    rw [maxIndepStarCard_pendantCompleteGraph hr (by omega)]
    exact card_le_of_isIntersectingIndep_pendantCompleteGraph hr hn h𝒜

/-- For all `n, r : ℕ` with `1 ≤ r` and `2 * r ≤ n`, the pendant complete graph
`pendantCompleteGraph n` ($K_n^*$) has the `r`-EKR property. -/
theorem isREKR_pendantCompleteGraph_of_pos {n r : ℕ} (hr : 1 ≤ r) (hn : 2 * r ≤ n) :
    IsREKR (pendantCompleteGraph n) r :=
  isREKR_pendantCompleteGraph (by omega) hn

private lemma eq_indepStar_inr_of_shift_stable_card_eq {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r < n)
    {ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    (hℬ : IsIntersectingIndep (pendantCompleteGraph n) r ℬ)
    (hstab : ∀ i : Fin n, graphShift (Sum.inl i) (Sum.inr i) ℬ = ℬ)
    (hcard : #ℬ = r * (n - 1).choose (r - 1)) :
    ∃ i₀ : Fin n, ℬ = indepStar (pendantCompleteGraph n) r (Sum.inr i₀) := by
  have hsplit : #ℬ = #(pendantOnlyFamily ℬ) +
      #(ℬ.filter (fun B ↦ ∃ i : Fin n, Sum.inl i ∈ B)) := by
    rw [← card_filter_no_base_eq_card_pendantOnlyFamily ℬ,
      show (ℬ.filter fun B ↦ ∃ i : Fin n, Sum.inl i ∈ B) =
        ℬ.filter (fun B ↦ ¬ ∀ i : Fin n, Sum.inl i ∉ B) by
        refine Finset.filter_congr fun _ _ ↦ ?_; push Not; rfl]
    exact (ℬ.card_filter_add_card_filter_not (fun B ↦ ∀ i : Fin n, Sum.inl i ∉ B)).symm
  have h0_le : #(pendantOnlyFamily ℬ) ≤ (n - 1).choose (r - 1) :=
    card_pendantOnlyFamily_le (by omega) hn.le hℬ
  have h1_le : #(ℬ.filter (fun B ↦ ∃ i : Fin n, Sum.inl i ∈ B)) ≤
      (n - r + 1) * (n - 1).choose (r - 2) :=
    card_baseSubfamily_le_pendantCompleteGraph hr hn.le hℬ hstab
  have hbinom := choose_pred_add_mul_choose_sub_two hr (by omega : r ≤ n)
  have hsum_eq : #(pendantOnlyFamily ℬ) +
      #(ℬ.filter (fun B ↦ ∃ i : Fin n, Sum.inl i ∈ B)) =
      (n - 1).choose (r - 1) + (n - r + 1) * (n - 1).choose (r - 2) := by
    rw [← hsplit, hcard, hbinom]
  have h0_eq : #(pendantOnlyFamily ℬ) = (Fintype.card (Fin n) - 1).choose (r - 1) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨i₀, hi₀⟩ := (Finset.card_eq_choose_pred_iff_exists_starFamily
    (by omega : 1 ≤ r) (by simpa using hn : 2 * r < Fintype.card (Fin n))
    (sized_pendantOnlyFamily hℬ.1) (intersecting_pendantOnlyFamily hℬ)).mp h0_eq
  refine ⟨i₀, Finset.eq_of_subset_of_card_le (fun B hB ↦ ?_) ?_⟩
  · rw [SimpleGraph.mem_indepStar_iff]
    refine ⟨SimpleGraph.mem_indepSetsOfCard_iff.mp (hℬ.1 hB), ?_⟩
    by_contra hnot
    let W := pendantPart B
    have hW_sub : W ⊆ Finset.univ.erase i₀ := fun k hk ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hnot (h ▸ mem_pendantPart.mp hk), Finset.mem_univ k⟩
    have hW_le : #W ≤ r := by
      have hcardB : #B = r := hℬ.sized hB
      have hadd : #B = #(basePart B) + #W := card_eq_card_basePart_add_card_pendantPart B
      omega
    have hsdiff_card : r - 1 ≤ #((Finset.univ.erase i₀) \ W) := by
      have h := Finset.card_sdiff_add_card_eq_card hW_sub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at h
      omega
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hsdiff_card
    have hi₀Q : i₀ ∉ Q :=
      fun hi ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hQsub hi)).1).1 rfl
    let P := insert i₀ Q
    have hPstar : P ∈ PaperLib.Finset.starFamily i₀ r := by
      rw [PaperLib.Finset.mem_starFamily, Finset.card_insert_of_notMem hi₀Q, hQcard]
      exact ⟨by omega, Finset.mem_insert_self i₀ Q⟩
    have hPmem : P.map (inrEmb n) ∈ ℬ := mem_pendantOnlyFamily.mp (hi₀ ▸ hPstar)
    refine (isIntersectingIndep_iff_not_disjoint.mp hℬ).2 hB hPmem
      (Finset.disjoint_left.mpr fun x hxB hxP ↦ ?_)
    obtain ⟨k, hkP, rfl⟩ := Finset.mem_map.mp hxP
    rcases Finset.mem_insert.mp hkP with rfl | hkQ
    · exact hnot hxB
    · exact (Finset.mem_sdiff.mp (hQsub hkQ)).2 (mem_pendantPart.mpr hxB)
  · rw [card_indepStar_pendantCompleteGraph_inr (by omega) (by omega) i₀, hcard]

private lemma eq_indepStar_inr_of_graphShift_eq {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n)
    {j i₀ : Fin n} {𝒟 : Finset (Finset (Fin n ⊕ Fin n))}
    (h𝒟 : IsIntersectingIndep (pendantCompleteGraph n) r 𝒟)
    (hshift : graphShift (Sum.inl j) (Sum.inr j) 𝒟 =
      indepStar (pendantCompleteGraph n) r (Sum.inr i₀)) :
    𝒟 = indepStar (pendantCompleteGraph n) r (Sum.inr i₀) := by
  have hcard𝒟 : #𝒟 = #(indepStar (pendantCompleteGraph n) r (Sum.inr i₀)) := by
    rw [← hshift,
      card_graphShift h𝒟.1 (((⊤ : SimpleGraph (Fin n)).coronaK1_adj_inl_inr j j).mpr rfl)]
  refine Finset.eq_of_subset_of_card_le (fun A hA ↦ ?_) hcard𝒟.ge
  rw [SimpleGraph.mem_indepStar_iff]
  refine ⟨SimpleGraph.mem_indepSetsOfCard_iff.mp (h𝒟.1 hA), ?_⟩
  have hm : memberShift (Sum.inl j) (Sum.inr j) 𝒟 A ∈
      indepStar (pendantCompleteGraph n) r (Sum.inr i₀) :=
    hshift ▸ mem_graphShift.mpr ⟨A, hA, rfl⟩
  have hi₀_mem : Sum.inr i₀ ∈ memberShift (Sum.inl j) (Sum.inr j) 𝒟 A :=
    (SimpleGraph.mem_indepStar_iff.mp hm).2
  rw [memberShift_def] at hi₀_mem
  split_ifs at hi₀_mem with hcond
  · rcases Finset.mem_insert.mp hi₀_mem with hinj | her
    · have hji₀ : i₀ = j := Sum.inr_injective hinj
      subst hji₀
      by_contra hnot_inr
      have hAeq := eq_insert_inl_map_pendantPart hcond.1
        (fun k hk ↦ eq_of_inl_mem_of_mem_indepFinsets_pendantCompleteGraph (h𝒟.1 hA) hk hcond.1)
      let W := pendantPart A
      have hi₀W : i₀ ∉ W := mt mem_pendantPart.mp hnot_inr
      have hW_sub : W ⊆ Finset.univ.erase i₀ := fun k hk ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hi₀W (h ▸ hk), Finset.mem_univ k⟩
      have hW_card : #W = r - 1 := by
        have hc : #A = r := h𝒟.sized hA
        have hnot_inl : Sum.inl i₀ ∉ W.map (inrEmb n) := by simp [inrEmb]
        rw [hAeq, Finset.card_insert_of_notMem hnot_inl, Finset.card_map] at hc
        omega
      let R := (Finset.univ.erase i₀) \ W
      have hR_card : #R = n - r := by
        have h : #R + #W = #(Finset.univ.erase i₀) := Finset.card_sdiff_add_card_eq_card hW_sub
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
          hW_card] at h
        omega
      obtain ⟨m, hmR⟩ := Finset.card_pos.mp (by omega : 0 < #R)
      have hmi₀ : m ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmR).1).1
      have hR_er_card : r - 2 ≤ #(R.erase m) := by
        rw [Finset.card_erase_of_mem hmR, hR_card]
        omega
      obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hR_er_card
      have hi₀U : i₀ ∉ U := fun hi ↦
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hUsub hi))).1).1 rfl
      have hmU : m ∉ U := fun hm' ↦ (Finset.mem_erase.mp (hUsub hm')).1 rfl
      have hm_ins : m ∉ insert i₀ U := by
        rw [Finset.mem_insert, not_or]
        exact ⟨hmi₀, hmU⟩
      let C := insert (Sum.inl m) ((insert i₀ U).map (inrEmb n))
      have hC_card_eq : #(insert i₀ U) + 1 = r := by
        rw [Finset.card_insert_of_notMem hi₀U, hUcard]
        omega
      have hC_star : C ∈ indepStar (pendantCompleteGraph n) r (Sum.inr i₀) := by
        rw [SimpleGraph.mem_indepStar_iff]
        exact ⟨SimpleGraph.mem_indepSetsOfCard_iff.mp
          (hC_card_eq ▸ insert_inl_map_inrEmb_mem_indepFinsets hm_ins),
          Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (Finset.mem_insert_self i₀ U))⟩
      have hC_shift : C ∈ graphShift (Sum.inl i₀) (Sum.inr i₀) 𝒟 := hshift.symm ▸ hC_star
      have hC_mem : C ∈ 𝒟 := by
        rcases (mem_graphShift_of_subset_indepFinsets h𝒟.1
          (((⊤ : SimpleGraph (Fin n)).coronaK1_adj_inl_inr i₀ i₀).mpr rfl)).mp hC_shift with
          ⟨hC𝒟, -⟩ | ⟨-, -, -, hins𝒟⟩
        · exact hC𝒟
        · exfalso
          have hinl_m : Sum.inl m ∈ insert (Sum.inl i₀) (C.erase (Sum.inr i₀)) :=
            Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨Sum.inl_ne_inr, Finset.mem_insert_self _ _⟩)
          have hinl_i₀ : Sum.inl i₀ ∈ insert (Sum.inl i₀) (C.erase (Sum.inr i₀)) :=
            Finset.mem_insert_self _ _
          exact hmi₀ (eq_of_inl_mem_of_mem_indepFinsets_pendantCompleteGraph
            (h𝒟.1 hins𝒟) hinl_m hinl_i₀)
      refine (isIntersectingIndep_iff_not_disjoint.mp h𝒟).2 hA hC_mem
        (Finset.disjoint_left.mpr fun x hxA hxC ↦ ?_)
      rw [hAeq] at hxA
      rcases Finset.mem_insert.mp hxA with rfl | hxW
      · rcases Finset.mem_insert.mp hxC with h | hxU
        · exact hmi₀.symm (Sum.inl_injective h)
        · obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hxU
          exact Sum.inl_ne_inr hk.symm
      · obtain ⟨k, hkW, rfl⟩ := Finset.mem_map.mp hxW
        rcases Finset.mem_insert.mp hxC with h | hxU
        · exact Sum.inl_ne_inr h.symm
        · obtain ⟨q, hqU, hqk⟩ := Finset.mem_map.mp hxU
          have hk_ins : k ∈ insert i₀ U := Sum.inr_injective hqk ▸ hqU
          rcases Finset.mem_insert.mp hk_ins with rfl | hkU
          · exact hi₀W hkW
          · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hUsub hkU))).2 hkW
    · exact Finset.mem_of_mem_erase her
  · exact hi₀_mem

private lemma eq_indepStar_inr_of_reflTransGen_pendantShift {n r : ℕ} (hr : 2 ≤ r)
    (hn : 2 * r ≤ n) {i₀ : Fin n} {𝒜 ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    (hrel : Relation.ReflTransGen
      (fun X Y ↦ ∃ j : Fin n, Y = graphShift (Sum.inl j) (Sum.inr j) X) 𝒜 ℬ)
    (h𝒜 : IsIntersectingIndep (pendantCompleteGraph n) r 𝒜)
    (hℬ : ℬ = indepStar (pendantCompleteGraph n) r (Sum.inr i₀)) :
    𝒜 = indepStar (pendantCompleteGraph n) r (Sum.inr i₀) := by
  induction hrel using Relation.ReflTransGen.head_induction_on with
  | refl => exact hℬ
  | head hstep _ ih =>
    obtain ⟨j, rfl⟩ := hstep
    have hnext := ih (isIntersectingIndep_graphShift_pendantCompleteGraph j h𝒜)
    exact eq_indepStar_inr_of_graphShift_eq hr hn h𝒜 hnext

/-- For `2 ≤ r` and `2 * r < n`, every intersecting `r`-independent family `𝒜` of
`pendantCompleteGraph n` attaining `#𝒜 = r * (n - 1).choose (r - 1)` is an `r`-star centered at
some pendant vertex `Sum.inr i`. -/
theorem eq_indepStar_inr_of_card_eq_pendantCompleteGraph {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r < n)
    {𝒜 : Finset (Finset (Fin n ⊕ Fin n))}
    (h𝒜 : IsIntersectingIndep (pendantCompleteGraph n) r 𝒜)
    (hcard : #𝒜 = r * (n - 1).choose (r - 1)) :
    ∃ i : Fin n, 𝒜 = indepStar (pendantCompleteGraph n) r (Sum.inr i) := by
  obtain ⟨ℬ, hrel, hcardℬ, hℬ, hstab⟩ := exists_reflTransGen_pendantShift_stable h𝒜
  obtain ⟨i₀, hi₀⟩ := eq_indepStar_inr_of_shift_stable_card_eq hr hn hℬ hstab
    (hcardℬ.trans hcard)
  exact ⟨i₀, eq_indepStar_inr_of_reflTransGen_pendantShift hr hn.le hrel h𝒜 hi₀⟩

/-- For `2 ≤ r` and `2 * r < n`, every largest intersecting `r`-independent family of
`pendantCompleteGraph n` is an `r`-star centered at a pendant vertex `Sum.inr i`. -/
theorem eq_indepStar_inr_of_isLargestIntersectingIndep_pendantCompleteGraph {n r : ℕ}
    (hr : 2 ≤ r) (hn : 2 * r < n) {𝒜 : Finset (Finset (Fin n ⊕ Fin n))}
    (h𝒜 : IsLargestIntersectingIndep (pendantCompleteGraph n) r 𝒜) :
    ∃ i : Fin n, 𝒜 = indepStar (pendantCompleteGraph n) r (Sum.inr i) := by
  rw [isLargestIntersectingIndep_iff] at h𝒜
  let i₀ : Fin n := ⟨0, by omega⟩
  have hge : r * (n - 1).choose (r - 1) ≤ #𝒜 := by
    rw [← card_indepStar_pendantCompleteGraph_inr (by omega) (by omega) i₀]
    exact h𝒜.2 _ ((pendantCompleteGraph n).isIntersectingIndepFamily_indepStar r (Sum.inr i₀))
  have hle : #𝒜 ≤ r * (n - 1).choose (r - 1) :=
    card_le_of_isIntersectingIndep_pendantCompleteGraph (by omega) hn.le h𝒜.1
  exact eq_indepStar_inr_of_card_eq_pendantCompleteGraph hr hn h𝒜.1 (le_antisymm hle hge)

/-- For all `n, r : ℕ` with `2 * r < n`, the pendant complete graph `pendantCompleteGraph n`
($K_n^*$) is strictly `r`-EKR. -/
theorem isStrictlyREKR_pendantCompleteGraph {n r : ℕ} (hn : 2 * r < n) :
    IsStrictlyREKR (pendantCompleteGraph n) r := by
  rcases r with _ | _ | r'
  · rw [isStrictlyREKR_def, SimpleGraph.isStrictlyEKR_def]
    intro 𝒜 h𝒜 _
    refine ⟨Sum.inr ⟨0, hn⟩, ?_⟩
    rw [eq_empty_of_isIntersectingIndep_zero h𝒜, SimpleGraph.indepStar_zero]
  · have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inr ⟨0, by omega⟩⟩
    exact SimpleGraph.isStrictlyEKR_one (pendantCompleteGraph n)
  · rw [isStrictlyREKR_def, SimpleGraph.isStrictlyEKR_def]
    intro 𝒜 h𝒜 hmax
    obtain ⟨i, rfl⟩ := eq_indepStar_inr_of_isLargestIntersectingIndep_pendantCompleteGraph
      (by omega) hn (isLargestIntersectingIndep_iff.mpr ⟨h𝒜, hmax⟩)
    exact ⟨Sum.inr i, rfl⟩

/-- Boundary witness at `r = 1` and `3 ≤ n` (`2 * 1 < n`): the `1`-star of
`pendantCompleteGraph n` centered at the base vertex `Sum.inl ⟨0, _⟩` is a largest intersecting
`1`-independent family attaining `#𝒜 = 1 * (n - 1).choose (1 - 1) = 1`, yet it differs from every
`1`-star centered at a pendant vertex `Sum.inr i`. -/
theorem baseStar_one_counterexample_pendantCompleteGraph {n : ℕ} (hn : 3 ≤ n) :
    2 * 1 < n ∧
    IsLargestIntersectingIndep (pendantCompleteGraph n) 1
      (indepStar (pendantCompleteGraph n) 1 (Sum.inl ⟨0, by omega⟩)) ∧
    #(indepStar (pendantCompleteGraph n) 1 (Sum.inl ⟨0, by omega⟩)) =
      1 * (n - 1).choose (1 - 1) ∧
    ∀ i : Fin n,
      indepStar (pendantCompleteGraph n) 1 (Sum.inl ⟨0, by omega⟩) ≠
        indepStar (pendantCompleteGraph n) 1 (Sum.inr i) := by
  refine ⟨by omega, isLargestIntersectingIndep_iff.mpr
    ⟨(pendantCompleteGraph n).isIntersectingIndepFamily_indepStar 1 _, fun ℬ hℬ ↦ ?_⟩,
    by simp, fun i heq ↦ ?_⟩
  · rw [card_indepStar_one]
    exact card_le_one_of_isIntersectingIndep_one hℬ
  · rw [indepStar_def, indepStar_def, SimpleGraph.indepStar_one, SimpleGraph.indepStar_one] at heq
    exact Sum.inl_ne_inr (Finset.singleton_injective (Finset.singleton_injective heq))

/-- Concrete non-vacuity witness on $K_5^*$ at `r = 2`: `pendantCompleteGraph 5` is strictly
`2`-EKR and its maximum `2`-star cardinality equals `8`. -/
theorem pendantCompleteGraph_five_two_witness :
    IsStrictlyREKR (pendantCompleteGraph 5) 2 ∧
    maxIndepStarCard (pendantCompleteGraph 5) 2 = 8 := by
  refine ⟨isStrictlyREKR_pendantCompleteGraph (by omega), ?_⟩
  rw [maxIndepStarCard_pendantCompleteGraph (by omega) (by omega)]
  decide

end MainTheorems

end Papers.arxiv_2510_22103
