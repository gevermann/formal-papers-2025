module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitchayut Saengrungkongka, "On
   $t$-intersecting Families of Spanning Trees", arXiv:2507.18629 (v1),
   https://arxiv.org/abs/2507.18629v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18629.SpreadApproximation
public import Papers.arxiv_2507_18629.TreeSpread

/-!
# Spread-Core Reduction for $t$-Intersecting Families of Spanning Trees

This module bridges the spanning-tree framework (`TreeSpread`, `CountingTrees`) with the spread
approximation theorems (`SpreadApproximation`, `Finset.kupavskii_spread_approximation`, and
`Finset.kupavskii_nontrivial_cores`), reducing the bounding of any $t$-intersecting family of
spanning trees either to the target bound $2^t n^{n - t - 2}$ or to an almost-extremal
$t$-matching core structure with a small avoiding remainder:

1. **Edge-image bridge and maximum $t$-degree of `treeEdgeFamily`**: `treeEdgeImage`,
   `card_treeEdgeImage`, `treeEdgeImage_subset_treeEdgeFamily`, `isTIntersecting_treeEdgeImage`,
   `card_treeEdgeFamily_eq`, `maxDegreeAt_treeEdgeFamily_le`,
   `exists_isMatchingGraph_of_two_mul_le`, and `exists_isMatchingGraph_card_eq`.
2. **Core extraction reduction**: `extract_matching_or_card_le_of_core` turns any $t$-intersecting
   core family covering `treeEdgeImage 𝒜 \ 𝒜'` into either
   `#𝒜 ≤ (3 / 4) * 2^t * n^(n - t - 2) + #𝒜'` or a `t`-matching `F` with at most `#𝒜'` trees of
   `𝒜` avoiding `F`.
3. **Small-$t$ and large-$t$ spread reductions**: `small_t_spread_reduction` (via
   `Finset.kupavskii_spread_approximation` and `Finset.kupavskii_nontrivial_cores`) and
   `large_t_spread_reduction` (via `strong_spread_approx`).
4. **Asymptotic regime boundary**: `exists_nat_log_lt_rpow_regime` shows that the split threshold
   `t = ⌊n / (200 * (⌊log₂ n⌋ + 1))⌋` separates the two regimes for all sufficiently large `n`.

## Main declarations

- `Papers.arxiv_2507_18629.treeEdgeImage`,
  `Papers.arxiv_2507_18629.maxDegreeAt_treeEdgeFamily_le`,
  `Papers.arxiv_2507_18629.exists_isMatchingGraph_of_two_mul_le`,
  `Papers.arxiv_2507_18629.exists_isMatchingGraph_card_eq`
- `Papers.arxiv_2507_18629.extract_matching_or_card_le_of_core`
- `Papers.arxiv_2507_18629.small_t_spread_reduction`,
  `Papers.arxiv_2507_18629.large_t_spread_reduction`
- `Papers.arxiv_2507_18629.exists_nat_log_lt_rpow_regime`

## Source correspondence

From `tree_paper_O_n_.tex` (`arXiv:2507.18629v1`, Section 6):

- Lines 920–975: core extraction, nontrivial/trivial core dichotomy,
  and reduction to a `t`-matching core `F` for large `t` (`large_t_spread_reduction`), paired with
  the small-`t` spread approximation reduction (`small_t_spread_reduction`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_18629

open Finset SimpleGraph

/-! ### 1. Spanning-Tree Edge-Image Bridge and Maximum `t`-Degree -/

section TreeEdgeBridge

/-- The finite set family of edge finsets associated to a finite family `𝒜` of simple graphs. -/
noncomputable def treeEdgeImage {V : Type*} [Fintype V] [DecidableEq V]
    (𝒜 : Finset (SimpleGraph V)) : Finset (Finset (Sym2 V)) :=
  𝒜.image (fun T ↦ @SimpleGraph.edgeFinset V T (Fintype.ofFinite _))

/-- Definitional unfolding of `Papers.arxiv_2507_18629.treeEdgeImage`. -/
theorem treeEdgeImage_def {V : Type*} [Fintype V] [DecidableEq V]
    (𝒜 : Finset (SimpleGraph V)) :
    treeEdgeImage 𝒜 =
      𝒜.image (fun T ↦ @SimpleGraph.edgeFinset V T (Fintype.ofFinite _)) := by
  rfl

/-- Membership characterization of `Papers.arxiv_2507_18629.treeEdgeImage`. -/
@[simp, grind =]
theorem mem_treeEdgeImage {V : Type*} [Fintype V] [DecidableEq V]
    {𝒜 : Finset (SimpleGraph V)} {E : Finset (Sym2 V)} :
    E ∈ treeEdgeImage 𝒜 ↔ ∃ T ∈ 𝒜, (E : Set (Sym2 V)) = T.edgeSet := by
  rw [treeEdgeImage_def, Finset.mem_image]
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T, hT, by simp⟩
  · rintro ⟨T, hT, hE⟩
    refine ⟨T, hT, Finset.coe_injective ?_⟩
    simpa [SimpleGraph.coe_edgeFinset] using hE.symm

/-- Diamond-free membership of `T.edgeFinset` in `Papers.arxiv_2507_18629.treeEdgeImage`. -/
theorem edgeFinset_mem_treeEdgeImage {V : Type*} [Fintype V] [DecidableEq V]
    {𝒜 : Finset (SimpleGraph V)} {T : SimpleGraph V} [Fintype T.edgeSet] :
    T.edgeFinset ∈ treeEdgeImage 𝒜 ↔ T ∈ 𝒜 := by
  rw [mem_treeEdgeImage]
  refine ⟨fun ⟨T', hT', hE⟩ ↦ ?_, fun hT ↦ ⟨T, hT, by simp⟩⟩
  rw [SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_inj] at hE
  exact hE ▸ hT'

/-- `treeEdgeImage` preserves cardinality. -/
theorem card_treeEdgeImage {V : Type*} [Fintype V] [DecidableEq V]
    (𝒜 : Finset (SimpleGraph V)) :
    #(treeEdgeImage 𝒜) = #𝒜 :=
  Finset.card_image_of_injective 𝒜 fun T₁ T₂ h ↦
    @edgeFinset_injective V T₁ T₂ (Fintype.ofFinite _) (Fintype.ofFinite _) h

/-- Any family of spanning trees maps into `treeEdgeFamily V`. -/
theorem treeEdgeImage_subset_treeEdgeFamily {V : Type*} [Fintype V] [DecidableEq V]
    {𝒜 : Finset (SimpleGraph V)} (h𝒜 : ∀ T ∈ 𝒜, T.IsTree) :
    treeEdgeImage 𝒜 ⊆ treeEdgeFamily V := by
  intro E hE
  obtain ⟨T, hT, hET⟩ := mem_treeEdgeImage.mp hE
  exact mem_treeEdgeFamily.mpr ⟨T, h𝒜 T hT, hET⟩

/-- A `t`-intersecting graph family has a `t`-intersecting edge-finset image. -/
theorem isTIntersecting_treeEdgeImage {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {𝒜 : Finset (SimpleGraph V)}
    (h𝒜 : ∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, t ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard) :
    (treeEdgeImage 𝒜 : Set (Finset (Sym2 V))).IsTIntersecting t := by
  intro E₁ hE₁ E₂ hE₂
  obtain ⟨T₁, hT₁, hE₁_eq⟩ := mem_treeEdgeImage.mp (Finset.mem_coe.mp hE₁)
  obtain ⟨T₂, hT₂, hE₂_eq⟩ := mem_treeEdgeImage.mp (Finset.mem_coe.mp hE₂)
  rw [← Set.ncard_coe_finset, Finset.coe_inter, hE₁_eq, hE₂_eq]
  exact h𝒜 T₁ hT₁ T₂ hT₂

/-- The cardinality of `treeEdgeFamily V` equals `(|V|) ^ (|V| - 2)`. -/
theorem card_treeEdgeFamily_eq (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    #(treeEdgeFamily V) = (Fintype.card V) ^ (Fintype.card V - 2) := by
  classical
  rw [card_treeEdgeFamily]
  have h := card_filter_spanningTreeFinset_eq_ncard (V := V) (fun _ ↦ True)
  simp only [and_true, Finset.filter_true] at h
  rw [h, SimpleGraph.ncard_setOf_isTree V, Nat.card_eq_fintype_card]

/-- `treeEdgeFamily V` is nonempty whenever `V` is nonempty. -/
theorem treeEdgeFamily_nonempty (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (treeEdgeFamily V).Nonempty := by
  rw [← Finset.card_pos, card_treeEdgeFamily_eq V]
  exact Nat.pow_pos Fintype.card_pos

private lemma card_starAt_treeEdgeFamily_eq_of_not_diag {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    #((treeEdgeFamily V).starAt S) =
      {T : SimpleGraph V | T.IsTree ∧ SimpleGraph.fromEdgeSet (S : Set (Sym2 V)) ≤ T}.ncard := by
  classical
  let _ := Classical.decPred (fun T : SimpleGraph V ↦
    SimpleGraph.fromEdgeSet (S : Set (Sym2 V)) ≤ T)
  rw [card_starAt_treeEdgeFamily_eq_card_filter hS, card_filter_spanningTreeFinset_eq_ncard]

private lemma card_starAt_treeEdgeFamily_le_of_not_isMatchingGraph {V : Type*} [Fintype V]
    [DecidableEq V] {t : ℕ} {S : Finset (Sym2 V)} (hSc : #S = t)
    (hS : ∀ e ∈ S, ¬ e.IsDiag)
    (hnot : ¬ IsMatchingGraph t (SimpleGraph.fromEdgeSet (S : Set (Sym2 V)))) :
    (#((treeEdgeFamily V).starAt S) : ℝ) ≤
      (3 / 4 : ℝ) * (2 : ℝ) ^ t *
        (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) := by
  let F : SimpleGraph V := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  have hF_edge : F.edgeSet.ncard = t := by
    have hF_eq : F.edgeSet = (S : Set (Sym2 V)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet, and_iff_left_iff_imp]
      exact hS e
    rw [hF_eq, Set.ncard_coe_finset, hSc]
  rw [card_starAt_treeEdgeFamily_eq_of_not_diag hS]
  by_cases hacyc : F.IsAcyclic
  · exact card_spanningTrees_containing_le_of_not_isMatchingGraph hacyc hF_edge hnot
  · have hemp : {T : SimpleGraph V | T.IsTree ∧ F ≤ T} = ∅ := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hT hFT ↦ hacyc (hT.isAcyclic.anti hFT)
    rw [hemp, Set.ncard_empty, Nat.cast_zero]; positivity

private lemma card_starAt_treeEdgeFamily_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {t : ℕ} {S : Finset (Sym2 V)} (hSc : #S = t) :
    (#((treeEdgeFamily V).starAt S) : ℝ) ≤
      (2 : ℝ) ^ t * (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) := by
  by_cases hdiag : ∀ e ∈ S, ¬ e.IsDiag
  · let F : SimpleGraph V := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
    by_cases hM : IsMatchingGraph t F
    · rw [card_starAt_treeEdgeFamily_eq_of_not_diag hdiag]
      exact (card_spanningTrees_containing_of_isMatchingGraph hM).le
    · refine (card_starAt_treeEdgeFamily_le_of_not_isMatchingGraph hSc hdiag hM).trans ?_
      have hnn : (0 : ℝ) ≤
          (2 : ℝ) ^ t * (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) := by
        positivity
      linarith
  · push Not at hdiag
    obtain ⟨e, heS, he_diag⟩ := hdiag
    have hemp : (treeEdgeFamily V).starAt S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun E hE ↦ by
        obtain ⟨hEmem, hSE⟩ := Finset.mem_starAt.mp hE
        obtain ⟨T, _, hET⟩ := mem_treeEdgeFamily.mp hEmem
        exact T.not_isDiag_of_mem_edgeSet (hET ▸ Finset.mem_coe.mpr (hSE heS)) he_diag
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity

/-- Maximum `t`-degree bound for `treeEdgeFamily V`:
`c_t(treeEdgeFamily V) ≤ 2^t * n^(n - t - 2)`. -/
theorem maxDegreeAt_treeEdgeFamily_le (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
    (t : ℕ) :
    ((treeEdgeFamily V).maxDegreeAt t : ℝ) ≤
      (2 : ℝ) ^ t * (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) := by
  by_cases ht : t ≤ Fintype.card (Sym2 V)
  · obtain ⟨S, hSc, hSmax⟩ := exists_card_starAt_eq_maxDegreeAt (treeEdgeFamily V) ht
    rw [← hSmax]; exact card_starAt_treeEdgeFamily_le hSc
  · have h0 : (treeEdgeFamily V).maxDegreeAt t = 0 := by
      rw [maxDegreeAt_def, Finset.powersetCard_eq_empty.mpr (by simpa using ht), Finset.sup_empty]
      rfl
    rw [h0, Nat.cast_zero]; positivity

private lemma exists_adj_mem_edges_of_ne_nil {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : ¬ p.Nil) :
    ∃ w : V, G.Adj w v ∧ s(w, v) ∈ p.edges := by
  induction p with
  | nil => exact (hp .nil).elim
  | @cons a b c hab q ih =>
    cases q with
    | nil => exact ⟨a, hab, List.mem_singleton.mpr rfl⟩
    | @cons b' d _ hbd r =>
      obtain ⟨w, hw, hmem⟩ := ih (by intro h; cases h)
      exact ⟨w, hw, List.mem_cons_of_mem _ hmem⟩

private lemma isAcyclic_of_neighborSet_subsingleton {V : Type*} {G : SimpleGraph V}
    (hsub : ∀ v : V, (G.neighborSet v).Subsingleton) : G.IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ u _ hvu q =>
    obtain ⟨w, hwv, hw_mem⟩ :=
      exists_adj_mem_edges_of_ne_nil q (by intro h; cases h; exact hvu.ne rfl)
    have hnodup := hc.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hnodup
    exact hnodup.1 (by simpa [hsub v hvu hwv.symm, Sym2.eq_swap] using hw_mem)

/-- Whenever `2 * t ≤ Fintype.card V`, there exists a `t`-matching graph on `V`. -/
theorem exists_isMatchingGraph_of_two_mul_le {V : Type*} [Fintype V] {t : ℕ}
    (ht : 2 * t ≤ Fintype.card V) :
    ∃ F : SimpleGraph V, IsMatchingGraph t F := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let F : SimpleGraph V :=
    { Adj := fun u v ↦ ∃ i < t,
        ((e u).val = 2 * i ∧ (e v).val = 2 * i + 1) ∨
        ((e u).val = 2 * i + 1 ∧ (e v).val = 2 * i)
      symm := ⟨fun _ _ ⟨i, hi, h⟩ ↦
        ⟨i, hi, h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ ↦ by rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> omega⟩ }
  have hsub : ∀ v : V, (F.neighborSet v).Subsingleton := fun v u₁ hu₁ u₂ hu₂ ↦ by
    obtain ⟨i₁, _, h₁⟩ := hu₁
    obtain ⟨i₂, _, h₂⟩ := hu₂
    exact e.injective (Fin.ext (by
      rcases h₁ with ⟨a₁, b₁⟩ | ⟨a₁, b₁⟩ <;> rcases h₂ with ⟨a₂, b₂⟩ | ⟨a₂, b₂⟩ <;> omega))
  have hdeg : ∀ v : V, (F.neighborSet v).ncard ≤ 1 := fun v ↦ by
    rcases (hsub v).eq_empty_or_singleton with h | ⟨w, h⟩ <;> simp [h]
  let g : Fin t → Sym2 V := fun i ↦
    s(e.symm ⟨2 * i.1, by omega⟩, e.symm ⟨2 * i.1 + 1, by omega⟩)
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    simp only [g, Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hv := congrArg (fun x ↦ (e x).val) h1
      simp only [Equiv.apply_symm_apply] at hv; exact Fin.ext (by omega)
    · have hv := congrArg (fun x ↦ (e x).val) h1
      simp only [Equiv.apply_symm_apply] at hv; omega
  have hrange : Set.range g = F.edgeSet := by
    ext s
    induction s using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_range, SimpleGraph.mem_edgeSet]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, ?_⟩⟩
      · have hgi : g i ∈ F.edgeSet :=
          (⟨i.1, i.2, Or.inl ⟨by simp, by simp⟩⟩ :
            F.Adj (e.symm ⟨2 * i.1, by omega⟩) (e.symm ⟨2 * i.1 + 1, by omega⟩))
        rwa [hi] at hgi
      · rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have hu' : e.symm ⟨2 * i, by omega⟩ = u := e.injective (by simp [Fin.ext_iff, hu])
          have hv' : e.symm ⟨2 * i + 1, by omega⟩ = v := e.injective (by simp [Fin.ext_iff, hv])
          simp [g, hu', hv']
        · have hu' : e.symm ⟨2 * i + 1, by omega⟩ = u := e.injective (by simp [Fin.ext_iff, hu])
          have hv' : e.symm ⟨2 * i, by omega⟩ = v := e.injective (by simp [Fin.ext_iff, hv])
          rw [Sym2.eq_swap]; simp [g, hu', hv']
  have hedge : F.edgeSet.ncard = t := by
    rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hg_inj,
      Set.ncard_univ, Nat.card_fin]
  exact ⟨F, isMatchingGraph_iff.mpr ⟨isAcyclic_of_neighborSet_subsingleton hsub, hedge, hdeg⟩⟩

/-- Tightness of the matching-forest extremal bound whenever `2 * t ≤ Fintype.card V` and
`V` is nonempty. -/
theorem exists_isMatchingGraph_card_eq {V : Type*} [Fintype V] [Nonempty V] {t : ℕ}
    (ht : 2 * t ≤ Fintype.card V) :
    ∃ F : SimpleGraph V, IsMatchingGraph t F ∧
      ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℝ) =
        (2 : ℝ) ^ t * (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) := by
  obtain ⟨F, hF⟩ := exists_isMatchingGraph_of_two_mul_le ht
  exact ⟨F, hF, card_spanningTrees_containing_of_isMatchingGraph hF⟩

end TreeEdgeBridge

/-! ### 2. Core Extraction and Reduction Lemma -/

section CoreExtraction

/-- **Core extraction reduction**: if a `t`-intersecting core family `𝒮` of sets of cardinality at
most `q` covers `treeEdgeImage 𝒜 \ 𝒜'` inside `treeEdgeFamily V` with `24 * q ≤ n / 4` and
`#𝒜' ≤ C`, then either `#𝒜 ≤ (3 / 4) * 2^t * n^(n - t - 2) + C` or there exists a `t`-matching
graph `F` on `V` such that at most `C` members of `𝒜` fail to contain `F`. -/
theorem extract_matching_or_card_le_of_core {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {t q : ℕ} {C : ℝ} {𝒜 : Finset (SimpleGraph V)} {𝒮 𝒜' : Finset (Finset (Sym2 V))}
    (h2t : 2 * t ≤ Fintype.card V)
    (h𝒮_int : (𝒮 : Set (Finset (Sym2 V))).IsTIntersecting t)
    (h𝒮_le : ∀ S ∈ 𝒮, #S ≤ q)
    (hcov : treeEdgeImage 𝒜 \ 𝒜' ⊆ (treeEdgeFamily V).starUnion 𝒮)
    (hq : 24 * (q : ℝ) ≤ (1 / 4 : ℝ) * (Fintype.card V : ℝ))
    (hC : (#𝒜' : ℝ) ≤ C) :
    (#𝒜 : ℝ) ≤
        (3 / 4 : ℝ) * (2 : ℝ) ^ t *
          (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) + C ∨
      ∃ F : SimpleGraph V, IsMatchingGraph t F ∧
        ∀ [DecidablePred (fun T : SimpleGraph V ↦ ¬ F ≤ T)],
          (#(𝒜.filter (fun T ↦ ¬ F ≤ T)) : ℝ) ≤ C := by
  have hcard_split : (#𝒜 : ℝ) ≤ (#(treeEdgeImage 𝒜 \ 𝒜') : ℝ) + C := by
    have hsub : treeEdgeImage 𝒜 ⊆ (treeEdgeImage 𝒜 \ 𝒜') ∪ 𝒜' := by
      intro E hE
      by_cases hE' : E ∈ 𝒜'
      · exact Finset.mem_union_right _ hE'
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hE, hE'⟩)
    have hle : #𝒜 ≤ #(treeEdgeImage 𝒜 \ 𝒜') + #𝒜' := by
      rw [← card_treeEdgeImage 𝒜]
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hle' : (#𝒜 : ℝ) ≤ (#(treeEdgeImage 𝒜 \ 𝒜') : ℝ) + (#𝒜' : ℝ) := by exact_mod_cast hle
    linarith
  by_cases htriv : (𝒮 : Set (Finset (Sym2 V))).IsTriviallyTIntersecting t
  · obtain ⟨S₀, hS₀c, hS₀_sub⟩ := Set.isTriviallyTIntersecting_iff.mp htriv
    have hcov_S₀ : treeEdgeImage 𝒜 \ 𝒜' ⊆ (treeEdgeFamily V).starAt S₀ := by
      intro E hE
      obtain ⟨hEmem, S, hS, hSE⟩ := Finset.mem_starUnion.mp (hcov hE)
      exact Finset.mem_starAt.mpr ⟨hEmem, (hS₀_sub hS).trans hSE⟩
    by_cases hdiag : ∀ e ∈ S₀, ¬ e.IsDiag
    · let F : SimpleGraph V := SimpleGraph.fromEdgeSet (S₀ : Set (Sym2 V))
      by_cases hM : IsMatchingGraph t F
      · right
        refine ⟨F, hM, fun {_} ↦ ?_⟩
        let f : SimpleGraph V → Finset (Sym2 V) :=
          fun T ↦ @SimpleGraph.edgeFinset V T (Fintype.ofFinite _)
        have himg_sub : (𝒜.filter (fun T ↦ ¬ F ≤ T)).image f ⊆ 𝒜' := by
          intro E hE
          obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hE
          obtain ⟨hT𝒜, hnotF⟩ := Finset.mem_filter.mp hT
          by_contra hnot𝒜'
          have hmem_star : f T ∈ (treeEdgeFamily V).starAt S₀ :=
            hcov_S₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem f hT𝒜, hnot𝒜'⟩)
          have hS₀_sub_T : (S₀ : Set (Sym2 V)) ⊆ T.edgeSet := by
            simpa [f] using Finset.coe_subset.mpr (Finset.mem_starAt.mp hmem_star).2
          exact hnotF (by rw [SimpleGraph.fromEdgeSet_le]; exact Set.sdiff_subset.trans hS₀_sub_T)
        have hinj : Function.Injective f := fun T₁ T₂ h ↦
          @edgeFinset_injective V T₁ T₂ (Fintype.ofFinite _) (Fintype.ofFinite _) h
        have hle : #(𝒜.filter (fun T ↦ ¬ F ≤ T)) ≤ #𝒜' := by
          rw [← Finset.card_image_of_injective (𝒜.filter (fun T ↦ ¬ F ≤ T)) hinj]
          exact Finset.card_le_card himg_sub
        exact (by exact_mod_cast hle : (#(𝒜.filter (fun T ↦ ¬ F ≤ T)) : ℝ) ≤ (#𝒜' : ℝ)).trans hC
      · left
        have hdiff_le : (#(treeEdgeImage 𝒜 \ 𝒜') : ℝ) ≤
            (3 / 4 : ℝ) * (2 : ℝ) ^ t *
              (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) :=
          (by exact_mod_cast Finset.card_le_card hcov_S₀ :
            (#(treeEdgeImage 𝒜 \ 𝒜') : ℝ) ≤ (#((treeEdgeFamily V).starAt S₀) : ℝ)).trans
            (card_starAt_treeEdgeFamily_le_of_not_isMatchingGraph hS₀c hdiag hM)
        linarith
    · left
      push Not at hdiag
      obtain ⟨e, heS₀, he_diag⟩ := hdiag
      have hemp : (treeEdgeFamily V).starAt S₀ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro E hE
        obtain ⟨hEmem, hSE⟩ := Finset.mem_starAt.mp hE
        obtain ⟨T, _, hET⟩ := mem_treeEdgeFamily.mp hEmem
        exact T.not_isDiag_of_mem_edgeSet (hET ▸ Finset.mem_coe.mpr (hSE heS₀)) he_diag
      have hdiff0 : treeEdgeImage 𝒜 \ 𝒜' = ∅ := Finset.subset_empty.mp (hemp ▸ hcov_S₀)
      have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ t *
          (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) := by positivity
      rw [hdiff0, Finset.card_empty, Nat.cast_zero] at hcard_split
      linarith
  · left
    have h𝒮_nontriv : 𝒮.IsNontriviallyTIntersecting t :=
      isNontriviallyTIntersecting_iff_not_isTriviallyTIntersecting.mpr ⟨h𝒮_int, htriv⟩
    have h𝒜_wsp : (treeEdgeFamily V).IsWeaklySpread ((Fintype.card V : ℝ) / 2) t :=
      (treeEdgeFamily_isRTSpread V).isWeaklySpread (by omega)
    have hcore_le := kupavskii_nontrivial_cores h𝒜_wsp h𝒮_nontriv h𝒮_le
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by linarith : 24 * (q : ℝ) ≤ (1 / 2 : ℝ) * ((Fintype.card V : ℝ) / 2))
    have hdiff_le : (#(treeEdgeImage 𝒜 \ 𝒜') : ℝ) ≤
        (1 / 2 : ℝ) * ((treeEdgeFamily V).maxDegreeAt t : ℝ) :=
      (by exact_mod_cast Finset.card_le_card hcov :
        (#(treeEdgeImage 𝒜 \ 𝒜') : ℝ) ≤ (#((treeEdgeFamily V).starUnion 𝒮) : ℝ)).trans hcore_le
    have hmax_le := maxDegreeAt_treeEdgeFamily_le V t
    have hnn : (0 : ℝ) ≤
        (2 : ℝ) ^ t * (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) := by
      positivity
    linarith

end CoreExtraction

/-! ### 3. Small-`t` and Large-`t` Spread Reduction Theorems -/

section SpreadReductions

private lemma pow_fourteen_mul_add_two_lt_two_pow {m : ℕ} (hm : 19 ≤ m) :
    2 ^ 14 * (m + 2) < 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : 19 ≤ k
    · have ihk := ih hk; rw [pow_succ']; omega
    · have hk18 : k = 18 := by omega
      subst hk18; norm_num

/-- **Small-`t` spread reduction**: for `2^19 ≤ n`, `1 ≤ t`, and
`96 * ((t + 105) * (⌊log₂ n⌋ + 1)) ≤ n`, any `t`-intersecting family `𝒜` of spanning trees on `V`
either has `#𝒜 ≤ 2^t * n^(n - t - 2)` or admits a `t`-matching `F` with at most
`(1 / 2) * n^(n - t - 107)` trees of `𝒜` avoiding `F`. -/
theorem small_t_spread_reduction {V : Type*} [Fintype V] {t : ℕ}
    {𝒜 : Finset (SimpleGraph V)}
    (hn : 2 ^ 19 ≤ Fintype.card V) (ht : 1 ≤ t)
    (hq : 96 * ((t + 105) * (Nat.log 2 (Fintype.card V) + 1)) ≤ Fintype.card V)
    (h𝒜_tree : ∀ T ∈ 𝒜, T.IsTree)
    (h𝒜_int : ∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, t ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard) :
    (#𝒜 : ℝ) ≤
        (2 : ℝ) ^ t * (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) ∨
      ∃ F : SimpleGraph V, IsMatchingGraph t F ∧
        ∀ [DecidablePred (fun T : SimpleGraph V ↦ ¬ F ≤ T)],
          (#(𝒜.filter (fun T ↦ ¬ F ≤ T)) : ℝ) ≤
            (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ (Fintype.card V - t - 107 : ℕ) := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set n : ℕ := Fintype.card V
  set m : ℕ := Nat.log 2 n
  set k : ℕ := n - 1
  set q : ℕ := (t + 105) * (m + 1)
  set R : ℝ := (n : ℝ) / 2
  set r : ℝ := (n : ℝ) / 4
  have hm_ge : 19 ≤ m := by
    have hlog := Nat.log_mono_right (b := 2) hn; rwa [Nat.log_pow one_lt_two] at hlog
  have hk_ge : 1 ≤ k := by omega
  have h2t : 2 * t ≤ n := by
    have hmul : t ≤ (t + 105) * (m + 1) :=
      (Nat.le_add_right t 105).trans (Nat.le_mul_of_pos_right (t + 105) (Nat.succ_pos m))
    omega
  have hr_log : (2 : ℝ) ^ 12 * Real.logb 2 (2 * (k : ℝ)) < r := by
    have hpow_m2 : (2 * k : ℝ) < (2 : ℝ) ^ (m + 2) := by
      have hn_lt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two n
      exact_mod_cast (show 2 * k < 2 ^ (m + 2) by rw [pow_succ']; omega)
    have hlog_lt : Real.logb 2 (2 * (k : ℝ)) < (m + 2 : ℝ) := by
      have hlog_pow : Real.logb 2 ((2 : ℝ) ^ (m + 2)) = (m + 2 : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_cast
      rw [← hlog_pow]
      exact Real.logb_lt_logb one_lt_two (by positivity) hpow_m2
    have hm_bound : ((2 ^ 14 * (m + 2) : ℕ) : ℝ) < (n : ℝ) := by
      exact_mod_cast (pow_fourteen_mul_add_two_lt_two_pow hm_ge).trans_le
        (Nat.pow_log_le_self 2 (by omega))
    push_cast at hm_bound
    have h12 : (2 : ℝ) ^ 12 * Real.logb 2 (2 * (k : ℝ)) < (2 : ℝ) ^ 12 * (m + 2 : ℝ) :=
      mul_lt_mul_of_pos_left hlog_lt (by positivity)
    dsimp only [r]; linarith
  have hq_real : (96 : ℝ) * (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨𝒮, 𝒜', h𝒮_int, h𝒮_le, _, hcov, h𝒜'_card⟩ :=
    kupavskii_spread_approximation (q := q) hk_ge
      (fun A hA ↦ (sized_treeEdgeFamily V (Finset.mem_coe.mpr hA)).le)
      ((treeEdgeFamily_isRTSpread V).isRSpread (treeEdgeFamily_nonempty V))
      (treeEdgeImage_subset_treeEdgeFamily h𝒜_tree) (isTIntersecting_treeEdgeImage h𝒜_int)
      hr_log (by dsimp only [r]; linarith) (by dsimp only [r, R]; linarith)
  have ht107 : t + 107 ≤ n := by
    have hle : 96 * ((t + 105) * 20) ≤ n :=
      (Nat.mul_le_mul_left 96 (Nat.mul_le_mul_left (t + 105) (by omega : 20 ≤ m + 1))).trans hq
    omega
  have hC_bound : (#𝒜' : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (n - t - 107 : ℕ) := by
    have hrR_eq : r / R = 1 / 2 := by
      have hne : (n : ℝ) ≠ 0 := hn_pos.ne'; dsimp only [r, R]; field_simp; norm_num
    have hcard_U : (#(treeEdgeFamily V) : ℝ) = (n : ℝ) ^ (n - 2 : ℕ) := by
      exact_mod_cast card_treeEdgeFamily_eq V
    have hn_lt_2m1 : (n : ℝ) ^ (t + 105) ≤ (2 : ℝ) ^ q := by
      have h1 : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two n
      have h2 : n ^ (t + 105) ≤ (2 ^ (m + 1)) ^ (t + 105) := Nat.pow_le_pow_left h1.le _
      rw [← pow_mul, mul_comm (m + 1) (t + 105)] at h2; exact_mod_cast h2
    have hn_split : (n : ℝ) ^ (n - 2 : ℕ) =
        (n : ℝ) ^ (n - t - 107 : ℕ) * (n : ℝ) ^ (t + 105) := by
      rw [← pow_add, show (n - t - 107) + (t + 105) = n - 2 by omega]
    rw [hrR_eq, hcard_U, hn_split, pow_succ'] at h𝒜'_card
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    calc (#𝒜' : ℝ)
        ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ q) * ((n : ℝ) ^ (n - t - 107 : ℕ) * (n : ℝ) ^ (t + 105)) :=
          h𝒜'_card
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ q) * ((n : ℝ) ^ (n - t - 107 : ℕ) * (2 : ℝ) ^ q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn_lt_2m1 (by positivity))
            (by positivity)
      _ = (1 / 2 : ℝ) * (n : ℝ) ^ (n - t - 107 : ℕ) := by rw [one_div, inv_pow]; field_simp
  rcases extract_matching_or_card_le_of_core h2t h𝒮_int h𝒮_le hcov (by linarith) hC_bound with
      hcard | hmatch
  · left
    refine hcard.trans ?_
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h2t_ge : (2 : ℝ) ≤ (2 : ℝ) ^ t := by
      simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) ht
    have hpow_le : (n : ℝ) ^ (n - t - 107 : ℕ) ≤ (n : ℝ) ^ ((n : ℤ) - (t : ℤ) - 2) := by
      rw [show (n : ℤ) - (t : ℤ) - 2 = ((n - t - 2 : ℕ) : ℤ) by omega, zpow_natCast]
      exact pow_le_pow_right₀ hn_ge1 (by omega)
    have hrpow_nn : (0 : ℝ) ≤ (n : ℝ) ^ ((n : ℤ) - (t : ℤ) - 2) := by positivity
    nlinarith
  · exact Or.inr hmatch

/-- **Large-`t` spread reduction**: there exists `n₀ : ℕ` such that whenever `n₀ ≤ |V|`,
`192 * t ≤ |V|`, and `|V| ^ (1 - δ) / δ < t` (with `δ = densityBoostDelta 1`), any
`t`-intersecting family `𝒜` of spanning trees on `V` either has `#𝒜 ≤ 2^t * |V|^(|V| - t - 2)` or
admits a `t`-matching `F` with at most `(1 / 1000) * 2^t * |V|^(|V| - t - 2)` trees of `𝒜`
avoiding `F`. -/
theorem large_t_spread_reduction :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] {t : ℕ}
      {𝒜 : Finset (SimpleGraph V)},
      n₀ ≤ Fintype.card V → 192 * t ≤ Fintype.card V →
      (Fintype.card V : ℝ) ^ (1 - densityBoostDelta 1) / densityBoostDelta 1 < (t : ℝ) →
      (∀ T ∈ 𝒜, T.IsTree) →
      (∀ T₁ ∈ 𝒜, ∀ T₂ ∈ 𝒜, t ≤ (T₁.edgeSet ∩ T₂.edgeSet).ncard) →
      (#𝒜 : ℝ) ≤
          (2 : ℝ) ^ t * (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) ∨
        ∃ F : SimpleGraph V, IsMatchingGraph t F ∧
          ∀ [DecidablePred (fun T : SimpleGraph V ↦ ¬ F ≤ T)],
            (#(𝒜.filter (fun T ↦ ¬ F ≤ T)) : ℝ) ≤
              (1 / 1000 : ℝ) * (2 : ℝ) ^ t *
                (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) := by
  obtain ⟨n₀_ssa, hssa⟩ := strong_spread_approx (ε := 1) one_pos
  refine ⟨max (n₀_ssa + 2) (2 ^ 10), ?_⟩
  intro V _ t 𝒜 hn h192t ht_rpow h𝒜_tree h𝒜_int
  classical
  have hn_ssa : n₀_ssa < Fintype.card V - 1 := by have := (le_max_left _ _).trans hn; omega
  have hn_10 : 2 ^ 10 ≤ Fintype.card V := (le_max_right _ _).trans hn
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set n : ℕ := Fintype.card V; set k : ℕ := n - 1; set δ : ℝ := densityBoostDelta 1
  have hδ_pos : 0 < δ := densityBoostDelta_pos 1
  have hδ_lt : δ < 1 / 200 := densityBoostDelta_lt one_pos
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have h0 : t = 0 := by omega
    rw [h0, Nat.cast_zero] at ht_rpow
    linarith [show 0 ≤ (n : ℝ) ^ (1 - δ) / δ by positivity]
  have h2t : 2 * t ≤ n := by omega
  have htk : t ≤ k := by omega
  by_cases hsmall : (#(treeEdgeImage 𝒜) : ℝ) <
      (1 / 1000 : ℝ) * ((treeEdgeFamily V).maxDegreeAt t : ℝ)
  · left
    have hcard : (#𝒜 : ℝ) = (#(treeEdgeImage 𝒜) : ℝ) := by
      exact_mod_cast (card_treeEdgeImage 𝒜).symm
    have hmax := maxDegreeAt_treeEdgeFamily_le V t
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ t * (n : ℝ) ^ ((n : ℤ) - (t : ℤ) - 2) := by positivity
    linarith
  · push Not at hsmall
    have hr_max : max (20 * (1 : ℝ) * (t : ℝ)) (Real.sqrt (k : ℝ)) < (n : ℝ) / 2 := by
      refine max_lt ?_ ?_
      · have h192 : (192 : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast h192t
        have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
        linarith
      · rw [Real.sqrt_lt' (by positivity)]
        have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        have hn_ge : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_10
        calc (k : ℝ) ≤ (n : ℝ) * 1 := by linarith
          _ < (n : ℝ) * ((n : ℝ) / 4) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
          _ = ((n : ℝ) / 2) ^ 2 := by ring
    have hk_rpow : (k : ℝ) ^ (1 - δ) / δ < (t : ℝ) := by
      have hle : (k : ℝ) ^ (1 - δ) ≤ (n : ℝ) ^ (1 - δ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast (by omega : k ≤ n)) (by linarith)
      exact (div_le_div_of_nonneg_right hle hδ_pos.le).trans_lt ht_rpow
    obtain ⟨𝒮, 𝒜', h𝒮_le, _, hcov, h𝒜'_card, h𝒮_int⟩ :=
      hssa (treeEdgeFamily_nonempty V) (sized_treeEdgeFamily V)
        ((treeEdgeFamily_isRTSpread V).mono_right htk)
        (treeEdgeImage_subset_treeEdgeFamily h𝒜_tree) (isTIntersecting_treeEdgeImage h𝒜_int)
        hsmall htk hr_max hk_rpow hn_ssa
    have h𝒮_le' : ∀ S ∈ 𝒮, #S ≤ 2 * t := fun S hS ↦ by
      have h := h𝒮_le S hS
      rw [show (1 + 1 : ℝ) * (t : ℝ) = ((2 * t : ℕ) : ℝ) by push_cast; ring] at h
      exact Nat.cast_le.mp h
    have hmax_le := maxDegreeAt_treeEdgeFamily_le V t
    have hC_bound : (#𝒜' : ℝ) ≤
        (1 / 1000 : ℝ) * (2 : ℝ) ^ t * (n : ℝ) ^ ((n : ℤ) - (t : ℤ) - 2) := by linarith
    have hq_24 : 24 * ((2 * t : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
      have h192 : (192 : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast h192t
      push_cast; linarith
    rcases extract_matching_or_card_le_of_core h2t h𝒮_int h𝒮_le' hcov hq_24 hC_bound with
        hcard | hmatch
    · left
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ t * (n : ℝ) ^ ((n : ℤ) - (t : ℤ) - 2) := by positivity
      linarith
    · exact Or.inr hmatch

end SpreadReductions

/-! ### 4. Asymptotic Regime Crossing Helper -/

section RegimeCrossing

private lemma nat_small_log_aux {m : ℕ} (hm : 20 ≤ m) :
    25 * 96 * 105 * (m + 1) ≤ 13 * 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : 20 ≤ k
    · have ihk := ih hk
      rw [pow_succ']
      omega
    · have hk19 : k = 19 := by omega
      subst hk19
      norm_num

/-- **Asymptotic regime crossing**: for `δ = densityBoostDelta 1`, there exists `N₀ ≥ 2 ^ 20`
such that for all `n ≥ N₀` and `t : ℕ`:
- if `t ≤ ⌊n / (200 * (⌊log₂ n⌋ + 1))⌋`, then `96 * ((t + 105) * (⌊log₂ n⌋ + 1)) ≤ n`;
- if `⌊n / (200 * (⌊log₂ n⌋ + 1))⌋ < t`, then `n ^ (1 - δ) / δ < t`. -/
theorem exists_nat_log_lt_rpow_regime :
    ∃ N₀ : ℕ, 2 ^ 20 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → ∀ t : ℕ,
      (t ≤ n / (200 * (Nat.log 2 n + 1)) →
        96 * ((t + 105) * (Nat.log 2 n + 1)) ≤ n) ∧
      (n / (200 * (Nat.log 2 n + 1)) < t →
        (n : ℝ) ^ (1 - densityBoostDelta 1) / densityBoostDelta 1 < (t : ℝ)) := by
  set δ : ℝ := densityBoostDelta 1
  have hδ_pos : 0 < δ := densityBoostDelta_pos 1
  have h2δ_gt : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow one_lt_two hδ_pos
  set α : ℝ := (2 : ℝ) ^ δ - 1
  have hα_pos : 0 < α := sub_pos.mpr h2δ_gt
  set M : ℕ := max 4 (⌈1600 / (δ * α ^ 2)⌉₊ + 1)
  refine ⟨max (2 ^ 20) (2 ^ M), le_max_left _ _, fun n hn t ↦ ⟨?_, ?_⟩⟩
  · intro ht_le
    have hn20 : 2 ^ 20 ≤ n := (le_max_left _ _).trans hn
    have hm_ge : 20 ≤ Nat.log 2 n := by
      have hlog := Nat.log_mono_right (b := 2) hn20
      rwa [Nat.log_pow one_lt_two] at hlog
    have hm_pow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h105 : 25 * 96 * 105 * (Nat.log 2 n + 1) ≤ 13 * n :=
      (nat_small_log_aux hm_ge).trans (Nat.mul_le_mul_left 13 hm_pow)
    have ht_mul : t * (200 * (Nat.log 2 n + 1)) ≤ n :=
      (Nat.mul_le_mul_right _ ht_le).trans (Nat.div_mul_le_self n _)
    have h1 : 25 * (96 * ((t + 105) * (Nat.log 2 n + 1))) ≤ 25 * n := by
      calc 25 * (96 * ((t + 105) * (Nat.log 2 n + 1)))
          = 12 * (t * (200 * (Nat.log 2 n + 1))) + 25 * 96 * 105 * (Nat.log 2 n + 1) := by ring
        _ ≤ 12 * n + 13 * n := Nat.add_le_add (Nat.mul_le_mul_left 12 ht_mul) h105
        _ = 25 * n := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by norm_num)
  · intro ht_gt
    have hn_M : 2 ^ M ≤ n := (le_max_right _ _).trans hn
    have hn_pos_nat : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by norm_num : 0 < 2)) hn_M
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    set m : ℕ := Nat.log 2 n
    have hm_ge_M : M ≤ m := by
      have hlog := Nat.log_mono_right (b := 2) hn_M
      rwa [Nat.log_pow one_lt_two] at hlog
    have hm_4 : 4 ≤ m := (le_max_left _ _).trans hm_ge_M
    have hm_ceil : 1600 / (δ * α ^ 2) < (m : ℝ) := by
      have hle : ⌈1600 / (δ * α ^ 2)⌉₊ + 1 ≤ m := (le_max_right _ _).trans hm_ge_M
      have hlt : ⌈1600 / (δ * α ^ 2)⌉₊ < m := by omega
      exact (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hlt)
    have h2m_pow : ((2 : ℝ) ^ δ) ^ m ≤ (n : ℝ) ^ δ := by
      have h1 : (2 : ℝ) ^ (m : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by simpa using Nat.pow_log_le_self 2 hn_pos_nat.ne' : 2 ^ m ≤ n)
      have h2 := Real.rpow_le_rpow (by positivity) h1 hδ_pos.le
      rwa [← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two,
        Real.rpow_natCast] at h2
    have hbinom : (m.choose 2 : ℝ) * α ^ 2 ≤ ((2 : ℝ) ^ δ) ^ m := by
      have hsum := add_pow α (1 : ℝ) m
      rw [show α + 1 = (2 : ℝ) ^ δ by dsimp only [α]; ring] at hsum
      rw [hsum]
      have hterm := Finset.single_le_sum (s := Finset.range (m + 1))
        (f := fun k ↦ α ^ k * 1 ^ (m - k) * (m.choose k : ℝ))
        (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 2 < m + 1))
      simpa [mul_comm] using hterm
    have hm_choose : (m : ℝ) ^ 2 / 4 ≤ (m.choose 2 : ℝ) := by
      have hnat : m * (m - 1) = 2 * m.choose 2 := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel']
        exact even_iff_two_dvd.mp (Nat.even_mul_pred_self m)
      have hreal : (m : ℝ) * ((m : ℝ) - 1) = 2 * (m.choose 2 : ℝ) := by
        have hm1 : 1 ≤ m := by omega
        rw [← Nat.cast_one, ← Nat.cast_sub hm1]
        exact_mod_cast hnat
      have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_4
      nlinarith
    have hδn_gt : 200 * (m + 1 : ℝ) < δ * (n : ℝ) ^ δ := by
      have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_4
      have hmul : 1600 < (m : ℝ) * (δ * α ^ 2) := (div_lt_iff₀ (by positivity)).mp hm_ceil
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have h1 : 400 * (m : ℝ) < δ * ((m : ℝ) ^ 2 / 4) * α ^ 2 := by nlinarith
      have h2 : δ * ((m : ℝ) ^ 2 / 4) * α ^ 2 ≤ δ * ((m.choose 2 : ℝ) * α ^ 2) := by
        have : 0 ≤ δ * α ^ 2 := by positivity
        nlinarith
      have h3 : δ * ((m.choose 2 : ℝ) * α ^ 2) ≤ δ * (n : ℝ) ^ δ :=
        mul_le_mul_of_nonneg_left (hbinom.trans h2m_pow) hδ_pos.le
      linarith
    have hn_rpow_lt : (n : ℝ) ^ (1 - δ) / δ < (n : ℝ) / (200 * (m + 1 : ℝ)) := by
      have hmul : 200 * (m + 1 : ℝ) * (n : ℝ) ^ (1 - δ) < δ * (n : ℝ) ^ δ * (n : ℝ) ^ (1 - δ) :=
        mul_lt_mul_of_pos_right hδn_gt (Real.rpow_pos_of_pos hn_pos _)
      have hpow_eq : (n : ℝ) ^ δ * (n : ℝ) ^ (1 - δ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
      rw [mul_assoc δ, hpow_eq] at hmul
      rw [div_lt_div_iff₀ hδ_pos (by positivity)]
      linarith
    have hdiv_lt_t : (n : ℝ) / (200 * (m + 1 : ℝ)) < (t : ℝ) := by
      have hD_pos : 0 < 200 * (m + 1) := by positivity
      have hn_lt : n < 200 * (m + 1) * t := by
        have h1 : n < 200 * (m + 1) * (n / (200 * (m + 1)) + 1) := by
          have hmod := Nat.div_add_mod n (200 * (m + 1))
          have hrem := Nat.mod_lt n hD_pos
          nlinarith
        exact h1.trans_le (Nat.mul_le_mul_left _ ht_gt)
      have hn_lt_r : (n : ℝ) < 200 * (m + 1 : ℝ) * (t : ℝ) := by exact_mod_cast hn_lt
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    exact hn_rpow_lt.trans hdiv_lt_t

end RegimeCrossing

end Papers.arxiv_2507_18629
