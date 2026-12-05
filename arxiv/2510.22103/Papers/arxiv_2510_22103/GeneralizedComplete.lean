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

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2510_22103.DisjointCliques
public import Papers.arxiv_2510_22103.GraphShift

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Generalized Pendant Complete Graphs

This module formalizes the Erdős–Ko–Rado theorems for generalized pendant complete graphs
$K_n^{\mathbf{s}}$ and uniform generalized pendant complete graphs $K_n^m$ in Lean with standard
axioms:

1. **Uniform generalized pendant complete graphs $K_n^m$**: defines the pendant trace
   `pendantTraceUniform` of sets meeting the base clique $K_n$, proves that on base-to-pendant
   shift-stable intersecting `r`-independent families `pendantTraceUniform` is an intersecting
   `(r - 1)`-independent family in $n K_m$, establishes the exact pendant `r`-star size
   `m ^ (r - 2) * (m + r - 1) * (n - 1).choose (r - 1)`, and proves that $K_n^m$ is `r`-EKR
   whenever `0 < n` and `2 * r ≤ n`.
2. **Arbitrary generalized pendant complete graphs $K_n^{\mathbf{s}}$**: proves twin-shift link
   intersectingness (`isIntersectingIndep_link_genPendantCompleteGraph`) and the pendant `r`-star
   splitting recursion (`card_indepStar_genPendantCompleteGraph_split`), deduces by induction on
   `r + ∑ i, s i` that every intersecting `r`-independent family of $K_n^{\mathbf{s}}$ is bounded
   in size by the `r`-star at any minimum-clique pendant vertex, and concludes that
   $K_n^{\mathbf{s}}$ is `r`-EKR for every sequence of positive clique sizes whenever `0 < n` and
   `2 * r ≤ n`.

## Main declarations

- `Papers.arxiv_2510_22103.pendantTraceUniform`,
  `Papers.arxiv_2510_22103.isIntersectingIndep_pendantTrace_uniformPendantCompleteGraph`,
  `Papers.arxiv_2510_22103.card_indepStar_uniformPendantCompleteGraph_inr`,
  `Papers.arxiv_2510_22103.card_le_of_isIntersectingIndep_uniformPendantCompleteGraph`,
  `Papers.arxiv_2510_22103.isREKR_uniformPendantCompleteGraph`,
  `Papers.arxiv_2510_22103.isREKR_uniformPendantCompleteGraph_of_pos`.
- `Papers.arxiv_2510_22103.genPendantSkipIdx`,
  `Papers.arxiv_2510_22103.genPendantUnskipIdx`,
  `Papers.arxiv_2510_22103.genPendantLink`,
  `Papers.arxiv_2510_22103.isIntersectingIndep_link_genPendantCompleteGraph`,
  `Papers.arxiv_2510_22103.card_indepStar_genPendantCompleteGraph_split`,
  `Papers.arxiv_2510_22103.card_le_indepStar_genPendantCompleteGraph_of_min`,
  `Papers.arxiv_2510_22103.isREKR_genPendantCompleteGraph`,
  `Papers.arxiv_2510_22103.isREKR_genPendantCompleteGraph_of_pos_r`,
  `Papers.arxiv_2510_22103.genPendantCompleteGraph_six_three_witness`.

## Source correspondence

From `arXiv:2510.22103v1`, Section 3:

- Claim 4:
  `isIntersectingIndep_pendantTrace_uniformPendantCompleteGraph`.
- Theorem 4: `isREKR_uniformPendantCompleteGraph`,
  `isREKR_uniformPendantCompleteGraph_of_pos`,
  `card_le_of_isIntersectingIndep_uniformPendantCompleteGraph`, and
  `card_indepStar_uniformPendantCompleteGraph_inr`.
- Claim 5:
  `isIntersectingIndep_link_genPendantCompleteGraph`.
- Claim 6: `card_indepStar_genPendantCompleteGraph_split`.
- Theorem 5: `isREKR_genPendantCompleteGraph` and
  `isREKR_genPendantCompleteGraph_of_pos_r` (via the minimum-clique inductive bound
  `card_le_indepStar_genPendantCompleteGraph_of_min`, with concrete non-uniform benchmark
  `genPendantCompleteGraph_six_three_witness`).

## Formalization notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2510_22103

section PullbackHelpers

private lemma card_filter_add_not {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    #(s.filter P) + #(s.filter (fun x ↦ ¬ P x)) = #s :=
  s.card_filter_add_card_filter_not P

private lemma sigma_fin_ext {n : ℕ} {s : Fin n → ℕ} {p q : Σ i : Fin n, Fin (s i)}
    (h1 : p.1 = q.1) (h2 : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨i, ⟨v₁, _⟩⟩; rcases q with ⟨j, ⟨v₂, _⟩⟩; dsimp only at h1 h2; subst h1 h2; rfl

private def pullbackFinset {α β : Type*} [Fintype α] [DecidableEq β] (e : α ↪ β)
    (A : Finset β) : Finset α :=
  Finset.univ.filter (fun x ↦ e x ∈ A)

private lemma mem_pullbackFinset {α β : Type*} [Fintype α] [DecidableEq β] {e : α ↪ β}
    {A : Finset β} {x : α} : x ∈ pullbackFinset e A ↔ e x ∈ A := by simp [pullbackFinset]

private lemma map_pullbackFinset_of_subset_range {α β : Type*} [Fintype α] [DecidableEq β]
    {e : α ↪ β} {A : Finset β} (hA : ∀ y ∈ A, ∃ x : α, e x = y) :
    (pullbackFinset e A).map e = A := by
  ext y; simp only [Finset.mem_map, mem_pullbackFinset]
  exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ let ⟨x, hx⟩ := hA y hy; ⟨x, hx ▸ hy, hx⟩⟩

private lemma isNIndepSet_map_iff_of_adj_iff {α β : Type*} {H : SimpleGraph α}
    {G : SimpleGraph β} {e : α ↪ β} (hadj : ∀ {x y : α}, G.Adj (e x) (e y) ↔ H.Adj x y)
    {r : ℕ} {B : Finset α} : G.IsNIndepSet r (B.map e) ↔ H.IsNIndepSet r B := by
  rw [SimpleGraph.isNIndepSet_iff, SimpleGraph.isNIndepSet_iff, Finset.card_map]
  refine and_congr_left fun _ ↦ ⟨fun h x hx y hy hxy ha ↦ ?_, fun h u hu v hv huv ha ↦ ?_⟩
  · exact h (Finset.mem_coe.mpr (Finset.mem_map_of_mem e hx))
      (Finset.mem_coe.mpr (Finset.mem_map_of_mem e hy)) (e.injective.ne hxy) (hadj.mpr ha)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
    exact h hx hy (fun hxy ↦ huv (congrArg e hxy)) (hadj.mp ha)

private lemma pullback_mem_indepFinsets_of_map_eq {α β : Type*} [Fintype α] [DecidableEq β]
    {H : SimpleGraph α} {G : SimpleGraph β} {e : α ↪ β}
    (hadj : ∀ {x y : α}, G.Adj (e x) (e y) ↔ H.Adj x y) {s : ℕ} {S : Finset β}
    (hind : G.IsIndepSet (S : Set β)) (hcard : #S = s)
    (hmap : (pullbackFinset e S).map e = S) : pullbackFinset e S ∈ indepFinsets H s := by
  rw [SimpleGraph.mem_indepSetsOfCard_iff, ← isNIndepSet_map_iff_of_adj_iff hadj, hmap,
    SimpleGraph.isNIndepSet_iff]
  exact ⟨hind, hcard⟩

private lemma isIntersectingIndep_image_pullback {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {H : SimpleGraph α} {G : SimpleGraph β} {e : α ↪ β}
    (hadj : ∀ {x y : α}, G.Adj (e x) (e y) ↔ H.Adj x y) {r : ℕ} {ℱ : Finset (Finset β)}
    (hsub : ℱ ⊆ indepFinsets G r) (hint : ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → ¬ Disjoint A B)
    (hrange : ∀ ⦃A⦄, A ∈ ℱ → (pullbackFinset e A).map e = A) :
    #(ℱ.image (pullbackFinset e)) = #ℱ ∧ IsIntersectingIndep H r (ℱ.image (pullbackFinset e)) := by
  refine ⟨Finset.card_image_of_injOn fun A₁ hA₁ A₂ hA₂ heq ↦ ?_,
    isIntersectingIndep_iff_not_disjoint.mpr ⟨?_, ?_⟩⟩
  · have hm := congrArg (fun S ↦ S.map e) heq; rwa [hrange hA₁, hrange hA₂] at hm
  · intro B hB; obtain ⟨A, hAℱ, rfl⟩ := Finset.mem_image.mp hB
    have hAind := SimpleGraph.mem_indepSetsOfCard_iff.mp (hsub hAℱ)
    exact pullback_mem_indepFinsets_of_map_eq hadj hAind.isIndepSet hAind.card_eq (hrange hAℱ)
  · intro B₁ hB₁ B₂ hB₂ hdisj
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hB₂
    exact hint hA₁ hA₂ (by rw [← hrange hA₁, ← hrange hA₂]; exact (Finset.disjoint_map e).mpr hdisj)

private lemma isNIndepSet_insert_map_of_no_adj {α β : Type*} [DecidableEq β] {H : SimpleGraph α}
    {G : SimpleGraph β} {e : α ↪ β} (hadj : ∀ {x y : α}, G.Adj (e x) (e y) ↔ H.Adj x y)
    {q : β} (hq_not : ∀ x : α, e x ≠ q) (hq_nadj : ∀ x : α, ¬ G.Adj q (e x))
    {s : ℕ} {B : Finset α} (hB : H.IsNIndepSet s B) :
    G.IsNIndepSet (s + 1) (insert q (B.map e)) := by
  have hq_notMem : q ∉ B.map e := fun hm ↦ let ⟨x, _, hx⟩ := Finset.mem_map.mp hm; hq_not x hx
  have hBmap := (isNIndepSet_map_iff_of_adj_iff hadj).mpr hB
  rw [SimpleGraph.isNIndepSet_iff]
  refine ⟨?_, by rw [Finset.card_insert_of_notMem hq_notMem, Finset.card_map, hB.card_eq]⟩
  intro u hu v hv huv ha; rw [Finset.mem_coe, Finset.mem_insert] at hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact huv rfl
  · obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hv; exact hq_nadj y ha
  · obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hu; exact hq_nadj x ha.symm
  · exact hBmap.isIndepSet hu hv huv ha

private lemma card_filter_eq_card_of_map {α β : Type*} [Fintype α] [DecidableEq β]
    {e : α ↪ β} {ℱ : Finset (Finset β)} {𝒢 : Finset (Finset α)}
    (hfwd : ∀ B ∈ 𝒢, B.map e ∈ ℱ)
    (hbwd : ∀ A ∈ ℱ, (∀ y ∈ A, ∃ x : α, e x = y) ∧
      ((pullbackFinset e A).map e = A → pullbackFinset e A ∈ 𝒢)) : #ℱ = #𝒢 := by
  symm; refine Finset.card_bij (fun B _ ↦ B.map e) hfwd
    (fun _ _ _ _ h ↦ Finset.map_injective e h) fun A hA ↦ ?_
  obtain ⟨hrng, hmem⟩ := hbwd A hA; have hmap := map_pullbackFinset_of_subset_range hrng
  exact ⟨pullbackFinset e A, hmem hmap, hmap⟩

private lemma card_eq_of_insert_map_bij {α β : Type*} [Fintype α] [DecidableEq β]
    {e : α ↪ β} {q : β} (hq_not : ∀ x : α, e x ≠ q)
    {ℱ : Finset (Finset β)} {𝒢 : Finset (Finset α)}
    (hfwd : ∀ B ∈ 𝒢, insert q (B.map e) ∈ ℱ)
    (hbwd : ∀ A ∈ ℱ, q ∈ A ∧ (∀ y ∈ A.erase q, ∃ x : α, e x = y) ∧
      ((pullbackFinset e (A.erase q)).map e = A.erase q → pullbackFinset e (A.erase q) ∈ 𝒢)) :
    #ℱ = #𝒢 := by
  symm; refine Finset.card_bij (fun B _ ↦ insert q (B.map e)) hfwd ?_ ?_
  · intro B₁ _ B₂ _ heq
    have hnot (B : Finset α) : q ∉ B.map e := fun hm ↦
      let ⟨x, _, hx⟩ := Finset.mem_map.mp hm; hq_not x hx
    have her := congrArg (fun S ↦ S.erase q) heq
    rw [Finset.erase_insert (hnot B₁), Finset.erase_insert (hnot B₂)] at her
    exact Finset.map_injective e her
  · intro A hA; obtain ⟨hqA, hrng, hmem⟩ := hbwd A hA
    have hmap := map_pullbackFinset_of_subset_range hrng
    exact ⟨pullbackFinset e (A.erase q), hmem hmap, by rw [hmap, Finset.insert_erase hqA]⟩

private lemma card_indepStar_eq_card_indepFinsets_of_link {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {H : SimpleGraph α} {G : SimpleGraph β} {e : α ↪ β}
    (hadj : ∀ {x y : α}, G.Adj (e x) (e y) ↔ H.Adj x y) {q : β}
    (hq_not : ∀ x : α, e x ≠ q) (hq_nadj : ∀ x : α, ¬ G.Adj q (e x)) {r : ℕ} (hr : 1 ≤ r)
    (hrange : ∀ A ∈ indepFinsets G r, q ∈ A → ∀ y ∈ A.erase q, ∃ x : α, e x = y) :
    #(indepStar G r q) = #(indepFinsets H (r - 1)) := by
  refine card_eq_of_insert_map_bij hq_not (fun B hB ↦ ?_) (fun A hA ↦ ?_)
  · have hsub : r - 1 + 1 = r := by omega
    rw [SimpleGraph.mem_indepStar_iff, ← hsub]
    exact ⟨isNIndepSet_insert_map_of_no_adj hadj hq_not hq_nadj
      (SimpleGraph.mem_indepSetsOfCard_iff.mp hB), Finset.mem_insert_self _ _⟩
  · obtain ⟨hAind, hqA⟩ := SimpleGraph.mem_indepStar_iff.mp hA
    have her_card : #(A.erase q) = r - 1 := by
      have := Finset.card_erase_add_one hqA; have := hAind.card_eq; omega
    exact ⟨hqA, hrange A (SimpleGraph.mem_indepSetsOfCard_iff.mpr hAind) hqA, fun hmap ↦
      pullback_mem_indepFinsets_of_map_eq hadj
        (hAind.isIndepSet.mono fun _ hx ↦ Finset.mem_of_mem_erase hx) her_card hmap⟩

end PullbackHelpers

/-! ### 1. Uniform generalized pendant complete graphs $K_n^m$: layers and pendant trace -/

section UniformPendantTrace

private lemma mem_indepFinsets_disjointCliques_iff {n m r : ℕ} {A : Finset (Fin n × Fin m)} :
    A ∈ indepFinsets (disjointCliques n m) r ↔
      (∀ ⦃p⦄, p ∈ A → ∀ ⦃q⦄, q ∈ A → p.1 = q.1 → p = q) ∧ #A = r := by
  rw [SimpleGraph.mem_indepSetsOfCard_iff, SimpleGraph.isNIndepSet_iff]
  refine and_congr_left fun _ ↦
    ⟨fun h p hp q hq hpq1 ↦ by
      by_contra hpq
      exact h hp hq hpq
        ((SimpleGraph.uniformDisjointCliques_adj p q).mpr ⟨hpq1, fun h2 ↦ hpq (Prod.ext hpq1 h2)⟩),
     fun h _ hp _ hq hpq hadj ↦
       hpq (h hp hq ((SimpleGraph.uniformDisjointCliques_adj _ _).mp hadj).1)⟩

private def uniformPendantLayer0 {n m : ℕ}
    (𝒜 : Finset (Finset (Fin n ⊕ Σ _ : Fin n, Fin m))) :
    Finset (Finset (Fin n ⊕ Σ _ : Fin n, Fin m)) := 𝒜.filter (fun A ↦ ∀ i : Fin n, Sum.inl i ∉ A)

private lemma mem_uniformPendantLayer0 {n m : ℕ}
    {𝒜 : Finset (Finset (Fin n ⊕ Σ _ : Fin n, Fin m))}
    {A : Finset (Fin n ⊕ Σ _ : Fin n, Fin m)} :
    A ∈ uniformPendantLayer0 𝒜 ↔ A ∈ 𝒜 ∧ ∀ i : Fin n, Sum.inl i ∉ A := Finset.mem_filter

private def uniformPendantLayer1 {n m : ℕ}
    (𝒜 : Finset (Finset (Fin n ⊕ Σ _ : Fin n, Fin m))) :
    Finset (Finset (Fin n ⊕ Σ _ : Fin n, Fin m)) := 𝒜.filter (fun A ↦ ∃ i : Fin n, Sum.inl i ∈ A)

private lemma mem_uniformPendantLayer1 {n m : ℕ}
    {𝒜 : Finset (Finset (Fin n ⊕ Σ _ : Fin n, Fin m))}
    {A : Finset (Fin n ⊕ Σ _ : Fin n, Fin m)} :
    A ∈ uniformPendantLayer1 𝒜 ↔ A ∈ 𝒜 ∧ ∃ i : Fin n, Sum.inl i ∈ A := Finset.mem_filter

private def uniformPendantEmb (n m : ℕ) : Fin n × Fin m ↪ (Fin n ⊕ Σ _ : Fin n, Fin m) where
  toFun p := Sum.inr ⟨p.1, p.2⟩
  inj' _ _ h := by
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h); exact Prod.ext h1 (eq_of_heq h2)

@[simp] private lemma uniformPendantEmb_apply (n m : ℕ) (p : Fin n × Fin m) :
    uniformPendantEmb n m p = Sum.inr ⟨p.1, p.2⟩ := rfl

private lemma uniformPendantEmb_adj_iff {n m : ℕ} {x y : Fin n × Fin m} :
    (uniformPendantCompleteGraph n m).Adj (uniformPendantEmb n m x) (uniformPendantEmb n m y) ↔
      (disjointCliques n m).Adj x y := by
  rcases x with ⟨i₁, j₁⟩; rcases y with ⟨i₂, j₂⟩; by_cases h : i₁ = i₂ <;> simp [h]

/-- The pendant trace $\mathcal{A}_1' = \{A \setminus \{v\} : A \in \mathcal{A},\; v \in A \cap
V(K_n)\} \subseteq \mathcal{I}^{(r - 1)}(n K_m)$ obtained by deleting the unique base vertex from
each member of `𝒜` meeting $V(K_n)$ and projecting onto `Fin n × Fin m`. -/
def pendantTraceUniform {n m : ℕ} (𝒜 : Finset (Finset (Fin n ⊕ Σ _ : Fin n, Fin m))) :
    Finset (Finset (Fin n × Fin m)) :=
  (uniformPendantLayer1 𝒜).image (pullbackFinset (uniformPendantEmb n m))

/-- Explicit filter-and-image presentation of `pendantTraceUniform`. -/
theorem pendantTraceUniform_def {n m : ℕ} (𝒜 : Finset (Finset (Fin n ⊕ Σ _ : Fin n, Fin m))) :
    pendantTraceUniform 𝒜 =
      (𝒜.filter (fun A ↦ ∃ i : Fin n, Sum.inl i ∈ A)).image
        (fun A ↦ Finset.univ.filter (fun p : Fin n × Fin m ↦ Sum.inr ⟨p.1, p.2⟩ ∈ A)) := by rfl

@[simp, grind =]
theorem mem_pendantTraceUniform {n m : ℕ}
    {𝒜 : Finset (Finset (Fin n ⊕ Σ _ : Fin n, Fin m))} {B : Finset (Fin n × Fin m)} :
    B ∈ pendantTraceUniform 𝒜 ↔
      ∃ A ∈ 𝒜, (∃ i : Fin n, Sum.inl i ∈ A) ∧
        Finset.univ.filter (fun p : Fin n × Fin m ↦ Sum.inr ⟨p.1, p.2⟩ ∈ A) = B := by
  simp only [pendantTraceUniform_def, Finset.mem_image, Finset.mem_filter]
  exact exists_congr fun _ ↦ and_assoc

private lemma mem_pendantTraceUniform_pullback {n m : ℕ}
    {𝒜 : Finset (Finset (Fin n ⊕ Σ _ : Fin n, Fin m))} {B : Finset (Fin n × Fin m)} :
    B ∈ pendantTraceUniform 𝒜 ↔
      ∃ A ∈ uniformPendantLayer1 𝒜, pullbackFinset (uniformPendantEmb n m) A = B := Finset.mem_image

private lemma eq_of_inl_mem_indep {n m r : ℕ} {A : Finset (Fin n ⊕ Σ _ : Fin n, Fin m)}
    (hA : A ∈ indepFinsets (uniformPendantCompleteGraph n m) r) {i j : Fin n}
    (hi : Sum.inl i ∈ A) (hj : Sum.inl j ∈ A) : i = j := by
  by_contra hij
  exact (SimpleGraph.mem_indepSetsOfCard_iff.mp hA).isIndepSet hi hj (Sum.inl_injective.ne hij)
    (genPendantGraph_adj_inl_inl.mpr hij)

private lemma map_uniformPendantEmb_pullback_of_no_base {n m : ℕ}
    {A : Finset (Fin n ⊕ Σ _ : Fin n, Fin m)} (hno : ∀ i : Fin n, Sum.inl i ∉ A) :
    (pullbackFinset (uniformPendantEmb n m) A).map (uniformPendantEmb n m) = A :=
  map_pullbackFinset_of_subset_range fun y hy ↦ by
    rcases y with i | ⟨i, j⟩
    · exact (hno i hy).elim
    · exact ⟨(i, j), rfl⟩

private lemma map_uniformPendantEmb_pullback_eq_erase {n m r : ℕ}
    {A : Finset (Fin n ⊕ Σ _ : Fin n, Fin m)}
    (hA : A ∈ indepFinsets (uniformPendantCompleteGraph n m) r) {i : Fin n}
    (hi : Sum.inl i ∈ A) :
    (pullbackFinset (uniformPendantEmb n m) A).map (uniformPendantEmb n m) =
      A.erase (Sum.inl i) := by
  have heq : pullbackFinset (uniformPendantEmb n m) A =
      pullbackFinset (uniformPendantEmb n m) (A.erase (Sum.inl i)) := by
    ext p; simp [mem_pullbackFinset]
  rw [heq]; refine map_uniformPendantEmb_pullback_of_no_base fun k hk ↦ ?_
  exact (fun h ↦ Finset.ne_of_mem_erase hk (congrArg Sum.inl h))
    (eq_of_inl_mem_indep hA (Finset.mem_of_mem_erase hk) hi)

/-- For any base-to-pendant shift-stable intersecting `r`-independent family `ℬ` of
`uniformPendantCompleteGraph n m` (`1 ≤ m`), the pendant trace `pendantTraceUniform ℬ` is an
intersecting `(r - 1)`-independent family in `disjointCliques n m`. -/
theorem isIntersectingIndep_pendantTrace_uniformPendantCompleteGraph {n m r : ℕ} (hm : 1 ≤ m)
    {ℬ : Finset (Finset (Fin n ⊕ Σ _ : Fin n, Fin m))}
    (hℬ : IsIntersectingIndep (uniformPendantCompleteGraph n m) r ℬ)
    (hstab : ∀ i : Fin n, graphShift (Sum.inl i) (Sum.inr ⟨i, ⟨0, hm⟩⟩) ℬ = ℬ) :
    IsIntersectingIndep (disjointCliques n m) (r - 1) (pendantTraceUniform ℬ) := by
  rw [isIntersectingIndep_iff_not_disjoint]; refine ⟨?_, ?_⟩
  · intro A' hA'
    obtain ⟨A, hA1, rfl⟩ := mem_pendantTraceUniform_pullback.mp hA'
    obtain ⟨hAℬ, ⟨i, hiA⟩⟩ := mem_uniformPendantLayer1.mp hA1
    have hAind := SimpleGraph.mem_indepSetsOfCard_iff.mp (hℬ.1 hAℬ)
    have hmap := map_uniformPendantEmb_pullback_eq_erase (hℬ.1 hAℬ) hiA
    have heq : pullbackFinset (uniformPendantEmb n m) A =
        pullbackFinset (uniformPendantEmb n m) (A.erase (Sum.inl i)) := by
      ext p; simp [mem_pullbackFinset]
    rw [heq]; refine pullback_mem_indepFinsets_of_map_eq uniformPendantEmb_adj_iff
      (hAind.isIndepSet.mono fun _ hx ↦ Finset.mem_of_mem_erase hx) ?_ (heq ▸ hmap)
    have := Finset.card_erase_add_one hiA; have := hAind.card_eq; omega
  · intro A' hA' B' hB' hdisj
    obtain ⟨A, hA1, rfl⟩ := mem_pendantTraceUniform_pullback.mp hA'
    obtain ⟨B, hB1, rfl⟩ := mem_pendantTraceUniform_pullback.mp hB'
    obtain ⟨hAℬ, ⟨i, hiA⟩⟩ := mem_uniformPendantLayer1.mp hA1
    obtain ⟨hBℬ, ⟨j, hjB⟩⟩ := mem_uniformPendantLayer1.mp hB1
    have hmapA := map_uniformPendantEmb_pullback_eq_erase (hℬ.1 hAℬ) hiA
    have hmapB := map_uniformPendantEmb_pullback_eq_erase (hℬ.1 hBℬ) hjB
    have hdisj_er : Disjoint (A.erase (Sum.inl i)) (B.erase (Sum.inl j)) := by
      rw [← hmapA, ← hmapB]; exact (Finset.disjoint_map (uniformPendantEmb n m)).mpr hdisj
    have hno_inl {S : Finset _} {B₀ : Finset _}
        (hm : B₀.map (uniformPendantEmb n m) = S) (k : Fin n) : Sum.inl k ∉ S := by
      rw [← hm, Finset.mem_map]; rintro ⟨_, -, h⟩; exact nomatch h
    by_cases hij : i = j
    · subst hij
      have hCℬ := insert_erase_mem_of_graphShift_eq (hstab i) hAℬ hiA
      refine (isIntersectingIndep_iff_not_disjoint.mp hℬ).2 hCℬ hBℬ ?_
      rw [(Finset.insert_erase hjB).symm, Finset.disjoint_insert_left, Finset.disjoint_insert_right]
      refine ⟨mt Finset.mem_insert.mp (not_or.mpr ⟨by simp, fun hmem ↦ ?_⟩),
        ⟨hno_inl hmapA i, hdisj_er⟩⟩
      exact (SimpleGraph.mem_indepSetsOfCard_iff.mp (hℬ.1 hBℬ)).isIndepSet hjB
        (Finset.mem_of_mem_erase hmem) (by simp) (genPendantGraph_adj_inl_inr.mpr rfl)
    · refine (isIntersectingIndep_iff_not_disjoint.mp hℬ).2 hAℬ hBℬ ?_
      rw [(Finset.insert_erase hiA).symm, (Finset.insert_erase hjB).symm,
        Finset.disjoint_insert_left, Finset.disjoint_insert_right]
      exact ⟨mt Finset.mem_insert.mp (not_or.mpr ⟨Sum.inl_injective.ne hij, hno_inl hmapB i⟩),
        ⟨hno_inl hmapA j, hdisj_er⟩⟩

end UniformPendantTrace

/-! ### 3. Base-index deletion embeddings -/

section IndexDeletion

/-- Order-preserving injection skipping `i₁ : Fin n`, mapping `Fin (n - 1)` onto
`{i : Fin n | i ≠ i₁}`. -/
def genPendantSkipIdx {n : ℕ} (i₁ : Fin n) : Fin (n - 1) ↪ Fin n where
  toFun k := ⟨if k.val < i₁.val then k.val else k.val + 1, by split_ifs <;> omega⟩
  inj' k₁ k₂ h := by
    have hv : (if k₁.val < i₁.val then k₁.val else k₁.val + 1) =
        (if k₂.val < i₁.val then k₂.val else k₂.val + 1) := congrArg Fin.val h
    ext; split_ifs at hv <;> omega

/-- Value formula for `genPendantSkipIdx`. -/
@[simp, grind =]
theorem genPendantSkipIdx_def {n : ℕ} (i₁ : Fin n) (k : Fin (n - 1)) :
    (genPendantSkipIdx i₁ k).val = if k.val < i₁.val then k.val else k.val + 1 := by rfl

/-- Every value of `genPendantSkipIdx i₁` is distinct from `i₁`. -/
@[simp]
theorem genPendantSkipIdx_ne {n : ℕ} (i₁ : Fin n) (k : Fin (n - 1)) :
    genPendantSkipIdx i₁ k ≠ i₁ := by
  intro h; have hv := congrArg Fin.val h; rw [genPendantSkipIdx_def] at hv
  split_ifs at hv <;> omega

/-- Inverse of `genPendantSkipIdx i₁` on base indices `i ≠ i₁`. -/
def genPendantUnskipIdx {n : ℕ} (i₁ i : Fin n) (hi : i ≠ i₁) : Fin (n - 1) :=
  ⟨if i.val < i₁.val then i.val else i.val - 1, by
    have := Fin.val_ne_of_ne hi; split_ifs <;> omega⟩

/-- Value formula for `genPendantUnskipIdx`. -/
@[simp, grind =]
theorem genPendantUnskipIdx_def {n : ℕ} (i₁ i : Fin n) (hi : i ≠ i₁) :
    (genPendantUnskipIdx i₁ i hi).val = if i.val < i₁.val then i.val else i.val - 1 := by rfl

@[simp, grind =]
theorem genPendantSkipIdx_unskipIdx {n : ℕ} (i₁ i : Fin n) (hi : i ≠ i₁) :
    genPendantSkipIdx i₁ (genPendantUnskipIdx i₁ i hi) = i := by
  ext; rw [genPendantSkipIdx_def, genPendantUnskipIdx_def]
  have := Fin.val_ne_of_ne hi; have := i.isLt; have := i₁.isLt; split_ifs <;> omega

@[simp, grind =]
theorem genPendantUnskipIdx_skipIdx {n : ℕ} (i₁ : Fin n) (k : Fin (n - 1)) :
    genPendantUnskipIdx i₁ (genPendantSkipIdx i₁ k) (genPendantSkipIdx_ne i₁ k) = k := by
  ext; rw [genPendantUnskipIdx_def, genPendantSkipIdx_def]
  have := k.isLt; have := i₁.isLt; split_ifs <;> omega

private lemma map_genPendantSkipIdx_univ {n : ℕ} (i₁ : Fin n) :
    (Finset.univ : Finset (Fin (n - 1))).map (genPendantSkipIdx i₁) =
      (Finset.univ : Finset (Fin n)).erase i₁ := by
  ext i; simp only [Finset.mem_map, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ genPendantSkipIdx_ne i₁ k,
    fun hi ↦ ⟨genPendantUnskipIdx i₁ i hi, genPendantSkipIdx_unskipIdx i₁ i hi⟩⟩

private lemma sum_comp_genPendantSkipIdx_add {n : ℕ} (i₁ : Fin n) (s : Fin n → ℕ) :
    (∑ k : Fin (n - 1), s (genPendantSkipIdx i₁ k)) + s i₁ = ∑ i : Fin n, s i := by
  rw [(Finset.sum_map Finset.univ (genPendantSkipIdx i₁) s).symm, map_genPendantSkipIdx_univ,
    Finset.sum_erase_add _ _ (Finset.mem_univ i₁)]

private def skipBlockEmb {n : ℕ} (i₁ : Fin n) (s : Fin n → ℕ) :
    (Fin (n - 1) ⊕ Σ k : Fin (n - 1), Fin (s (genPendantSkipIdx i₁ k))) ↪
      (Fin n ⊕ Σ i : Fin n, Fin (s i)) where
  toFun
    | Sum.inl k => Sum.inl (genPendantSkipIdx i₁ k)
    | Sum.inr ⟨k, j⟩ => Sum.inr ⟨genPendantSkipIdx i₁ k, j⟩
  inj' x y h := by
    rcases x with k₁ | ⟨k₁, j₁⟩ <;> rcases y with k₂ | ⟨k₂, j₂⟩
    · exact congrArg Sum.inl ((genPendantSkipIdx i₁).injective (Sum.inl.inj h))
    · exact nomatch h
    · exact nomatch h
    · obtain ⟨hk, hj⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
      have hk' := (genPendantSkipIdx i₁).injective hk; subst hk'
      exact congrArg Sum.inr (Sigma.ext rfl hj)

@[simp] private lemma skipBlockEmb_inl {n : ℕ} (i₁ : Fin n) (s : Fin n → ℕ) (k : Fin (n - 1)) :
    skipBlockEmb i₁ s (Sum.inl k) = Sum.inl (genPendantSkipIdx i₁ k) := rfl

@[simp] private lemma skipBlockEmb_inr {n : ℕ} (i₁ : Fin n) (s : Fin n → ℕ) (k : Fin (n - 1))
    (j : Fin (s (genPendantSkipIdx i₁ k))) :
    skipBlockEmb i₁ s (Sum.inr ⟨k, j⟩) = Sum.inr ⟨genPendantSkipIdx i₁ k, j⟩ := rfl

private lemma skipBlockEmb_adj_iff {n : ℕ} {i₁ : Fin n} {s : Fin n → ℕ}
    {x y : Fin (n - 1) ⊕ Σ k : Fin (n - 1), Fin (s (genPendantSkipIdx i₁ k))} :
    (genPendantCompleteGraph n s).Adj (skipBlockEmb i₁ s x) (skipBlockEmb i₁ s y) ↔
      (genPendantCompleteGraph (n - 1) (fun k ↦ s (genPendantSkipIdx i₁ k))).Adj x y := by
  rcases x with k₁ | ⟨k₁, j₁⟩ <;> rcases y with k₂ | ⟨k₂, j₂⟩
  · simp
  · simp
  · simp
  · simp only [skipBlockEmb_inr, genPendantGraph_adj_inr_inr]
    refine and_congr ⟨fun h ↦ (genPendantSkipIdx i₁).injective h, congrArg _⟩ (not_congr ?_)
    exact ⟨fun h ↦ Sum.inr.inj ((skipBlockEmb i₁ s).injective (congrArg Sum.inr h)),
      fun h ↦ congrArg (fun z : Σ k, Fin (s (genPendantSkipIdx i₁ k)) ↦
        (⟨genPendantSkipIdx i₁ z.1, z.2⟩ : Σ i, Fin (s i))) h⟩

private def vertexBaseIdx {n : ℕ} {s : Fin n → ℕ} :
    (Fin n ⊕ Σ i : Fin n, Fin (s i)) → Fin n
  | Sum.inl i => i
  | Sum.inr p => p.1

private lemma eq_or_adj_inr_iff_vertexBaseIdx_eq {n : ℕ} {s : Fin n → ℕ} (i₁ : Fin n)
    (j₁ : Fin (s i₁)) (y : Fin n ⊕ Σ i : Fin n, Fin (s i)) :
    y = Sum.inr ⟨i₁, j₁⟩ ∨ (genPendantCompleteGraph n s).Adj (Sum.inr ⟨i₁, j₁⟩) y ↔
      vertexBaseIdx y = i₁ := by
  rcases y with i | ⟨i, j⟩
  · simp [vertexBaseIdx, eq_comm]
  · simp only [Sum.inr.injEq, genPendantGraph_adj_inr_inr, vertexBaseIdx]
    refine ⟨?_, fun hi ↦ ?_⟩
    · rintro (h | ⟨h, -⟩)
      · exact (Sigma.mk.inj_iff.mp h).1
      · exact h.symm
    · subst hi
      by_cases hj : j = j₁
      · exact Or.inl (congrArg _ hj)
      · exact Or.inr ⟨rfl, fun h ↦ hj (eq_of_heq (Sigma.mk.inj_iff.mp h).2.symm)⟩

private lemma exists_skipBlockEmb_of_vertexBaseIdx_ne {n : ℕ} {s : Fin n → ℕ} (i₁ : Fin n)
    {y : Fin n ⊕ Σ i : Fin n, Fin (s i)} (hy : vertexBaseIdx y ≠ i₁) :
    ∃ x, skipBlockEmb i₁ s x = y := by
  rcases y with i | ⟨i, j⟩
  · exact ⟨Sum.inl (genPendantUnskipIdx i₁ i hy),
      congrArg Sum.inl (genPendantSkipIdx_unskipIdx i₁ i hy)⟩
  · dsimp only [vertexBaseIdx] at hy
    let k := genPendantUnskipIdx i₁ i hy
    have hk : genPendantSkipIdx i₁ k = i := genPendantSkipIdx_unskipIdx i₁ i hy
    exact ⟨Sum.inr ⟨k, Fin.cast (congrArg s hk.symm) j⟩,
      by rw [skipBlockEmb_inr]; exact congrArg Sum.inr (sigma_fin_ext hk rfl)⟩

private lemma vertexBaseIdx_skipBlockEmb_ne {n : ℕ} {s : Fin n → ℕ} (i₁ : Fin n)
    (x : Fin (n - 1) ⊕ Σ k : Fin (n - 1), Fin (s (genPendantSkipIdx i₁ k))) :
    vertexBaseIdx (skipBlockEmb i₁ s x) ≠ i₁ := by
  rcases x with k | ⟨k, j⟩ <;> exact genPendantSkipIdx_ne i₁ k

private lemma card_indepStar_genPendantCompleteGraph_inr_eq {n r : ℕ} (hr : 1 ≤ r)
    {s : Fin n → ℕ} (i₁ : Fin n) (j₁ : Fin (s i₁)) :
    #(indepStar (genPendantCompleteGraph n s) r (Sum.inr ⟨i₁, j₁⟩)) =
      #(indepFinsets (genPendantCompleteGraph (n - 1) (fun k ↦ s (genPendantSkipIdx i₁ k)))
        (r - 1)) := by
  refine card_indepStar_eq_card_indepFinsets_of_link
    (e := skipBlockEmb i₁ s) skipBlockEmb_adj_iff
    (fun x h ↦ vertexBaseIdx_skipBlockEmb_ne i₁ x (h.symm ▸ rfl))
    (fun x ha ↦ vertexBaseIdx_skipBlockEmb_ne i₁ x
      ((eq_or_adj_inr_iff_vertexBaseIdx_eq i₁ j₁ _).mp (Or.inr ha))) hr ?_
  intro A hA hqA y hy
  have hyne : y ≠ Sum.inr ⟨i₁, j₁⟩ := Finset.ne_of_mem_erase hy
  have hnadj : ¬ (genPendantCompleteGraph n s).Adj (Sum.inr ⟨i₁, j₁⟩) y :=
    (SimpleGraph.mem_indepSetsOfCard_iff.mp hA).isIndepSet hqA
      (Finset.mem_of_mem_erase hy) hyne.symm
  exact exists_skipBlockEmb_of_vertexBaseIdx_ne i₁ fun hidx ↦
    (not_or.mpr ⟨hyne, hnadj⟩) ((eq_or_adj_inr_iff_vertexBaseIdx_eq i₁ j₁ y).mpr hidx)

end IndexDeletion

/-! ### 4. Star cardinality and the `r`-EKR theorem for $K_n^m$ -/

section UniformPendantResults

private def skipUniformPendantEmb {n m : ℕ} (i : Fin n) :
    Fin (n - 1) × Fin m ↪ (Fin n ⊕ Σ _ : Fin n, Fin m) where
  toFun q := Sum.inr ⟨genPendantSkipIdx i q.1, q.2⟩
  inj' _ _ h := by
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
    exact Prod.ext ((genPendantSkipIdx i).injective h1) (eq_of_heq h2)

@[simp] private lemma skipUniformPendantEmb_apply {n m : ℕ} (i : Fin n) (q : Fin (n - 1) × Fin m) :
    skipUniformPendantEmb i q = Sum.inr ⟨genPendantSkipIdx i q.1, q.2⟩ := rfl

private lemma skipUniformPendantEmb_adj_iff {n m : ℕ} {i : Fin n}
    {x y : Fin (n - 1) × Fin m} :
    (uniformPendantCompleteGraph n m).Adj
      (skipUniformPendantEmb i x) (skipUniformPendantEmb i y) ↔
      (disjointCliques (n - 1) m).Adj x y := by
  rcases x with ⟨k₁, j₁⟩; rcases y with ⟨k₂, j₂⟩; by_cases h : k₁ = k₂ <;> simp [h]

private lemma card_indepFinsets_uniformPendantCompleteGraph {n m s : ℕ} (hs : 1 ≤ s) :
    #(indepFinsets (uniformPendantCompleteGraph n m) s) =
      m ^ s * n.choose s + n * m ^ (s - 1) * (n - 1).choose (s - 1) := by
  let ℐ := indepFinsets (uniformPendantCompleteGraph n m) s
  have hpart : #ℐ = #(uniformPendantLayer0 ℐ) + #(uniformPendantLayer1 ℐ) := by
    have h := (card_filter_add_not ℐ (fun A ↦ ∃ i : Fin n, Sum.inl i ∈ A)).symm
    have hneg : ℐ.filter (fun A ↦ ¬ ∃ i : Fin n, Sum.inl i ∈ A) = uniformPendantLayer0 ℐ := by
      ext A; simp [mem_uniformPendantLayer0]
    rw [h, hneg, Nat.add_comm]; rfl
  have hcard0 : #(uniformPendantLayer0 ℐ) = m ^ s * n.choose s := by
    rw [← card_indepFinsets_disjointCliques n m s]
    exact card_filter_eq_card_of_map (e := uniformPendantEmb n m)
      (fun B hB ↦ mem_uniformPendantLayer0.mpr ⟨SimpleGraph.mem_indepSetsOfCard_iff.mpr
        ((isNIndepSet_map_iff_of_adj_iff uniformPendantEmb_adj_iff).mpr
          (SimpleGraph.mem_indepSetsOfCard_iff.mp hB)),
        fun _ hi ↦ by obtain ⟨_, -, hp⟩ := Finset.mem_map.mp hi; exact nomatch hp⟩)
      (fun A hA ↦ by
        obtain ⟨hAℐ, hno⟩ := mem_uniformPendantLayer0.mp hA
        have hA' := SimpleGraph.mem_indepSetsOfCard_iff.mp hAℐ
        exact ⟨fun y hy ↦ by
            rcases y with i | ⟨i, j⟩
            · exact (hno i hy).elim
            · exact ⟨(i, j), rfl⟩,
          fun hm ↦ pullback_mem_indepFinsets_of_map_eq uniformPendantEmb_adj_iff
            hA'.isIndepSet hA'.card_eq hm⟩)
  have hcard1 : #(uniformPendantLayer1 ℐ) = n * m ^ (s - 1) * (n - 1).choose (s - 1) := by
    have hbij : #(uniformPendantLayer1 ℐ) =
        ∑ i : Fin n, #(indepStar (uniformPendantCompleteGraph n m) s (Sum.inl i)) := by
      have hunion : uniformPendantLayer1 ℐ = Finset.univ.biUnion
          (fun i : Fin n ↦ indepStar (uniformPendantCompleteGraph n m) s (Sum.inl i)) := by
        ext A; simp only [mem_uniformPendantLayer1, Finset.mem_biUnion, Finset.mem_univ, true_and,
          SimpleGraph.mem_indepStar_iff, ℐ, SimpleGraph.mem_indepSetsOfCard_iff]
        exact ⟨fun ⟨h1, i, hi⟩ ↦ ⟨i, h1, hi⟩, fun ⟨i, h1, hi⟩ ↦ ⟨h1, i, hi⟩⟩
      rw [hunion, Finset.card_biUnion]
      intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]
      exact fun _ hAi hAj ↦ hij (eq_of_inl_mem_indep
        (SimpleGraph.mem_indepSetsOfCard_iff.mpr (SimpleGraph.mem_indepStar_iff.mp hAi).1)
        (SimpleGraph.mem_indepStar_iff.mp hAi).2 (SimpleGraph.mem_indepStar_iff.mp hAj).2)
    have hstar_inl : ∀ i : Fin n,
        #(indepStar (uniformPendantCompleteGraph n m) s (Sum.inl i)) =
          #(indepFinsets (disjointCliques (n - 1) m) (s - 1)) := fun i ↦ by
      refine card_indepStar_eq_card_indepFinsets_of_link
        (e := skipUniformPendantEmb i) skipUniformPendantEmb_adj_iff
        (fun _ h ↦ by simp at h)
        (fun q ha ↦ genPendantSkipIdx_ne i q.1 (genPendantGraph_adj_inl_inr.mp ha).symm) hs ?_
      intro A hA hiA y hy
      have hyne : y ≠ Sum.inl i := Finset.ne_of_mem_erase hy
      have hyA : y ∈ A := Finset.mem_of_mem_erase hy
      rcases y with k | ⟨k, j⟩
      · exact (hyne (congrArg Sum.inl (eq_of_inl_mem_indep hA hyA hiA))).elim
      · have hki : k ≠ i := fun h ↦
          (SimpleGraph.mem_indepSetsOfCard_iff.mp hA).isIndepSet hiA hyA (by simp)
            (genPendantGraph_adj_inl_inr.mpr h.symm)
        exact ⟨(genPendantUnskipIdx i k hki, j), by simp⟩
    rw [hbij, Finset.sum_congr rfl fun i _ ↦ hstar_inl i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.nsmul_eq_mul, card_indepFinsets_disjointCliques, mul_assoc]
  rw [hpart, hcard0, hcard1]

/-- Every pendant `r`-star of `uniformPendantCompleteGraph n m` (`1 ≤ m`, `2 ≤ r ≤ n`) has exact
cardinality $m^{r - 2} (m + r - 1) \binom{n - 1}{r - 1}$. -/
theorem card_indepStar_uniformPendantCompleteGraph_inr {n m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r)
    (hrn : r ≤ n) (i : Fin n) (j : Fin m) :
    #(indepStar (uniformPendantCompleteGraph n m) r (Sum.inr ⟨i, j⟩)) =
      m ^ (r - 2) * (m + r - 1) * (n - 1).choose (r - 1) := by
  let swapJ : uniformPendantCompleteGraph n m ≃g uniformPendantCompleteGraph n m :=
    { toFun := Sum.map id (fun p ↦ ⟨p.1, Equiv.swap j ⟨0, hm⟩ p.2⟩)
      invFun := Sum.map id (fun p ↦ ⟨p.1, Equiv.swap j ⟨0, hm⟩ p.2⟩)
      left_inv := fun x ↦ by rcases x with u | ⟨u, l⟩ <;> simp
      right_inv := fun y ↦ by rcases y with u | ⟨u, l⟩ <;> simp
      map_rel_iff' := fun {x y} ↦ by
        rcases x with u₁ | ⟨u₁, l₁⟩ <;> rcases y with u₂ | ⟨u₂, l₂⟩ <;> simp [Sigma.ext_iff] }
  have hswap : #(indepStar (uniformPendantCompleteGraph n m) r (Sum.inr ⟨i, j⟩)) =
      #(indepStar (uniformPendantCompleteGraph n m) r (Sum.inr ⟨i, ⟨0, hm⟩⟩)) := by
    simpa [swapJ] using SimpleGraph.Iso.card_indepStar swapJ r (Sum.inr ⟨i, j⟩)
  rw [hswap, card_indepStar_genPendantCompleteGraph_inr_eq (by omega : 1 ≤ r) i ⟨0, hm⟩,
    card_indepFinsets_uniformPendantCompleteGraph (by omega : 1 ≤ r - 1),
    show r - 1 - 1 = r - 2 by omega]
  have habs : (n - 1) * (n - 2).choose (r - 2) = (n - 1).choose (r - 1) * (r - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 2) (r - 2)
    rwa [show n - 2 + 1 = n - 1 by omega, show r - 2 + 1 = r - 1 by omega] at h
  have hpow : m ^ (r - 1) = m ^ (r - 2) * m := by
    conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
  calc m ^ (r - 1) * (n - 1).choose (r - 1) + (n - 1) * m ^ (r - 2) * (n - 2).choose (r - 2)
      = m ^ (r - 2) * m * (n - 1).choose (r - 1) +
          m ^ (r - 2) * ((n - 1) * (n - 2).choose (r - 2)) := by rw [hpow]; ring
    _ = m ^ (r - 2) * (m + (r - 1)) * (n - 1).choose (r - 1) := by rw [habs]; ring
    _ = m ^ (r - 2) * (m + r - 1) * (n - 1).choose (r - 1) := by
        rw [show m + (r - 1) = m + r - 1 by omega]

/-- Every intersecting `r`-independent family of `uniformPendantCompleteGraph n m` (`1 ≤ m`,
`2 ≤ r`, `2 * r ≤ n`) has cardinality at most $m^{r - 2} (m + r - 1) \binom{n - 1}{r - 1}$. -/
theorem card_le_of_isIntersectingIndep_uniformPendantCompleteGraph {n m r : ℕ} (hm : 1 ≤ m)
    (hr : 2 ≤ r) (hn : 2 * r ≤ n)
    {𝒜 : Finset (Finset (Fin n ⊕ Σ _ : Fin n, Fin m))}
    (h𝒜 : IsIntersectingIndep (uniformPendantCompleteGraph n m) r 𝒜) :
    #𝒜 ≤ m ^ (r - 2) * (m + r - 1) * (n - 1).choose (r - 1) := by
  let U : Finset (Fin n ⊕ Σ _ : Fin n, Fin m) :=
    (Finset.univ : Finset (Fin n)).map ⟨Sum.inl, Sum.inl_injective⟩
  let pairs : Fin n → (Fin n ⊕ Σ _ : Fin n, Fin m) × (Fin n ⊕ Σ _ : Fin n, Fin m) :=
    fun i ↦ (Sum.inl i, Sum.inr ⟨i, ⟨0, hm⟩⟩)
  obtain ⟨ℬ, -, hcardℬ, hℬ, hstab⟩ := exists_reflTransGen_graphShift_stable U pairs
    (fun _ ↦ genPendantGraph_adj_inl_inr.mpr rfl)
    (fun _ x hx1 _ hadj ↦ by
      rcases x with k | ⟨k, j⟩
      · exact (hx1 (congrArg Sum.inl (genPendantGraph_adj_inr_inl.mp hadj).symm)).elim
      · exact genPendantGraph_adj_inl_inr.mpr (genPendantGraph_adj_inr_inr.mp hadj).1)
    (fun i ↦ by simp [U, pairs]) (fun i ↦ by simp [U, pairs]) h𝒜
  rw [← hcardℬ]
  have hpart : #ℬ = #(uniformPendantLayer0 ℬ) + #(uniformPendantLayer1 ℬ) := by
    have h := (card_filter_add_not ℬ (fun A ↦ ∃ i : Fin n, Sum.inl i ∈ A)).symm
    have hneg : ℬ.filter (fun A ↦ ¬ ∃ i : Fin n, Sum.inl i ∈ A) = uniformPendantLayer0 ℬ := by
      ext A; simp [mem_uniformPendantLayer0]
    rw [h, hneg, Nat.add_comm]; rfl
  have h0_le : #(uniformPendantLayer0 ℬ) ≤ m ^ (r - 1) * (n - 1).choose (r - 1) := by
    obtain ⟨hc, hℬ₀'⟩ := isIntersectingIndep_image_pullback
      (ℱ := uniformPendantLayer0 ℬ) uniformPendantEmb_adj_iff
      (fun _ hA ↦ hℬ.1 (mem_uniformPendantLayer0.mp hA).1)
      (fun _ hA _ hB ↦ (isIntersectingIndep_iff_not_disjoint.mp hℬ).2
        (mem_uniformPendantLayer0.mp hA).1 (mem_uniformPendantLayer0.mp hB).1)
      (fun _ hA ↦ map_uniformPendantEmb_pullback_of_no_base (mem_uniformPendantLayer0.mp hA).2)
    rw [← hc]; exact card_le_disjointCliques_of_two_mul_le hm (by omega) hn hℬ₀'
  have htrace := isIntersectingIndep_pendantTrace_uniformPendantCompleteGraph hm hℬ hstab
  have htrace_le : #(pendantTraceUniform ℬ) ≤ m ^ (r - 2) * (n - 1).choose (r - 2) := by
    simpa [show r - 1 - 1 = r - 2 by omega] using
      card_le_disjointCliques_of_two_mul_le hm (by omega : 1 ≤ r - 1)
        (by omega : 2 * (r - 1) ≤ n) htrace
  have h1_le : #(uniformPendantLayer1 ℬ) ≤ (n - r + 1) * #(pendantTraceUniform ℬ) := by
    have hfib : ∀ B ∈ pendantTraceUniform ℬ,
        #((uniformPendantLayer1 ℬ).filter
          (fun A ↦ pullbackFinset (uniformPendantEmb n m) A = B)) ≤ n - r + 1 := by
      intro B hB
      have hBind := mem_indepFinsets_disjointCliques_iff.mp (htrace.1 hB)
      let allowed : Finset (Fin n) := Finset.univ \ B.image Prod.fst
      have hsub : (uniformPendantLayer1 ℬ).filter
          (fun A ↦ pullbackFinset (uniformPendantEmb n m) A = B) ⊆
          allowed.image (fun i ↦ insert (Sum.inl i) (B.map (uniformPendantEmb n m))) := by
        intro A hA
        obtain ⟨hA1, hpull⟩ := Finset.mem_filter.mp hA
        obtain ⟨hAℬ, ⟨i, hiA⟩⟩ := mem_uniformPendantLayer1.mp hA1
        refine Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun himg ↦ ?_⟩,
          by rw [← hpull, map_uniformPendantEmb_pullback_eq_erase (hℬ.1 hAℬ) hiA,
            Finset.insert_erase hiA]⟩
        obtain ⟨p, hpB, rfl⟩ := Finset.mem_image.mp himg
        have hpA : Sum.inr ⟨p.1, p.2⟩ ∈ A := mem_pullbackFinset.mp (hpull ▸ hpB)
        exact (SimpleGraph.mem_indepSetsOfCard_iff.mp (hℬ.1 hAℬ)).isIndepSet hiA hpA (by simp)
          (genPendantGraph_adj_inl_inr.mpr rfl)
      have hcard_img : #(B.image Prod.fst) = r - 1 := by
        rw [Finset.card_image_of_injOn (fun p hp q hq h ↦ hBind.1 hp hq h), hBind.2]
      have hcard_all : #allowed = n - r + 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hcard_img]; omega
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq hcard_all))
    calc #(uniformPendantLayer1 ℬ)
        = ∑ B ∈ pendantTraceUniform ℬ,
            #((uniformPendantLayer1 ℬ).filter
              (fun A ↦ pullbackFinset (uniformPendantEmb n m) A = B)) :=
          Finset.card_eq_sum_card_image (pullbackFinset (uniformPendantEmb n m))
            (uniformPendantLayer1 ℬ)
      _ ≤ ∑ _B ∈ pendantTraceUniform ℬ, (n - r + 1) := Finset.sum_le_sum hfib
      _ = (n - r + 1) * #(pendantTraceUniform ℬ) := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  have hbinom : (n - r + 1) * (n - 1).choose (r - 2) = (r - 1) * (n - 1).choose (r - 1) := by
    have h := Nat.choose_succ_right_eq (n - 1) (r - 2)
    rw [show r - 2 + 1 = r - 1 by omega, show n - 1 - (r - 2) = n - r + 1 by omega] at h
    calc (n - r + 1) * (n - 1).choose (r - 2)
        = (n - 1).choose (r - 2) * (n - r + 1) := Nat.mul_comm _ _
      _ = (n - 1).choose (r - 1) * (r - 1) := h.symm
      _ = (r - 1) * (n - 1).choose (r - 1) := Nat.mul_comm _ _
  have hpow : m ^ (r - 1) = m ^ (r - 2) * m := by
    conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
  calc #ℬ = #(uniformPendantLayer0 ℬ) + #(uniformPendantLayer1 ℬ) := hpart
    _ ≤ m ^ (r - 1) * (n - 1).choose (r - 1) +
          (n - r + 1) * (m ^ (r - 2) * (n - 1).choose (r - 2)) :=
        Nat.add_le_add h0_le (h1_le.trans (Nat.mul_le_mul_left _ htrace_le))
    _ = m ^ (r - 2) * m * (n - 1).choose (r - 1) +
          m ^ (r - 2) * ((n - r + 1) * (n - 1).choose (r - 2)) := by rw [hpow]; ring
    _ = m ^ (r - 2) * (m + (r - 1)) * (n - 1).choose (r - 1) := by rw [hbinom]; ring
    _ = m ^ (r - 2) * (m + r - 1) * (n - 1).choose (r - 1) := by
        rw [show m + (r - 1) = m + r - 1 by omega]

/-- For every `1 ≤ m`, `0 < n`, and `2 * r ≤ n`, the uniform generalized pendant complete graph
`uniformPendantCompleteGraph n m` ($K_n^m$) has the `r`-EKR property. -/
theorem isREKR_uniformPendantCompleteGraph_of_pos {m n r : ℕ} (hm : 1 ≤ m) (hn0 : 0 < n)
    (hn : 2 * r ≤ n) :
    IsREKR (uniformPendantCompleteGraph n m) r := by
  have : Nonempty (Fin n ⊕ Σ _ : Fin n, Fin m) := ⟨Sum.inl ⟨0, hn0⟩⟩
  rcases r with _ | _ | r
  · exact SimpleGraph.isEKR_zero _
  · exact SimpleGraph.isEKR_one _
  · rw [isREKR_iff_forall_card_le_maxIndepStarCard]
    intro 𝒜 h𝒜
    have hr : 2 ≤ r + 2 := by omega
    have hrn : r + 2 ≤ n := by omega
    let v₀ : Fin n ⊕ Σ _ : Fin n, Fin m := Sum.inr ⟨⟨0, hn0⟩, ⟨0, hm⟩⟩
    calc #𝒜 ≤ m ^ (r + 2 - 2) * (m + (r + 2) - 1) * (n - 1).choose (r + 2 - 1) :=
          card_le_of_isIntersectingIndep_uniformPendantCompleteGraph hm hr hn h𝒜
      _ = #(indepStar (uniformPendantCompleteGraph n m) (r + 2) v₀) :=
          (card_indepStar_uniformPendantCompleteGraph_inr hm hr hrn ⟨0, hn0⟩ ⟨0, hm⟩).symm
      _ ≤ maxIndepStarCard (uniformPendantCompleteGraph n m) (r + 2) :=
          card_indepStar_le_maxIndepStarCard _ (r + 2) v₀

/-- For `2 ≤ m`, `0 < n`, and `2 * r ≤ n`, the uniform generalized pendant complete graph
`uniformPendantCompleteGraph n m` ($K_n^m$) is `r`-EKR. -/
theorem isREKR_uniformPendantCompleteGraph {m n r : ℕ} (hm : 2 ≤ m) (hn0 : 0 < n)
    (hn : 2 * r ≤ n) :
    IsREKR (uniformPendantCompleteGraph n m) r :=
  isREKR_uniformPendantCompleteGraph_of_pos (by omega) hn0 hn

end UniformPendantResults

/-! ### 5. Arbitrary generalized pendant complete graphs $K_n^{\mathbf{s}}$ -/

section GenPendantComplete

private def shrinkPendantEmb {n : ℕ} {s : Fin n → ℕ} (i₁ : Fin n) (h2 : 2 ≤ s i₁) :
    (Fin n ⊕ Σ i : Fin n, Fin (Function.update s i₁ (s i₁ - 1) i)) ↪
      (Fin n ⊕ Σ i : Fin n, Fin (s i)) where
  toFun
    | Sum.inl i => Sum.inl i
    | Sum.inr ⟨i, j⟩ =>
      Sum.inr ⟨i, ⟨if i = i₁ then j.val + 1 else j.val, by
        by_cases hi : i = i₁
        · subst hi; have := j.isLt; simp only [Function.update_self, ↓reduceIte] at *; omega
        · have hj := j.isLt
          simp only [Function.update_of_ne hi, hi, ↓reduceIte] at hj ⊢
          exact hj⟩⟩
  inj' x y h := by
    rcases x with u | ⟨u, j₁⟩ <;> rcases y with v | ⟨v, j₂⟩
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · exact nomatch h
    · exact nomatch h
    · obtain ⟨hu, hj⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
      subst hu
      have hjv : (if u = i₁ then j₁.val + 1 else j₁.val) =
          (if u = i₁ then j₂.val + 1 else j₂.val) := congrArg Fin.val (eq_of_heq hj)
      exact congrArg Sum.inr (congrArg _ (Fin.ext (by split_ifs at hjv <;> omega)))

@[simp] private lemma shrinkPendantEmb_inl {n : ℕ} {s : Fin n → ℕ} (i₁ : Fin n) (h2 : 2 ≤ s i₁)
    (i : Fin n) : shrinkPendantEmb i₁ h2 (Sum.inl i) = Sum.inl i := rfl
private lemma shrinkPendantEmb_inr_fst {n : ℕ} {s : Fin n → ℕ} (i₁ : Fin n) (h2 : 2 ≤ s i₁)
    (i : Fin n) (j : Fin (Function.update s i₁ (s i₁ - 1) i)) :
    ∃ k : Fin (s i), k.val = (if i = i₁ then j.val + 1 else j.val) ∧
      shrinkPendantEmb i₁ h2 (Sum.inr ⟨i, j⟩) = Sum.inr ⟨i, k⟩ := ⟨_, rfl, rfl⟩
private lemma shrinkPendantEmb_adj_iff {n : ℕ} {s : Fin n → ℕ} {i₁ : Fin n} {h2 : 2 ≤ s i₁}
    {x y : Fin n ⊕ Σ i : Fin n, Fin (Function.update s i₁ (s i₁ - 1) i)} :
    (genPendantCompleteGraph n s).Adj (shrinkPendantEmb i₁ h2 x) (shrinkPendantEmb i₁ h2 y) ↔
      (genPendantCompleteGraph n (Function.update s i₁ (s i₁ - 1))).Adj x y := by
  rcases x with u | ⟨u, j₁⟩ <;> rcases y with v | ⟨v, j₂⟩
  · simp
  · obtain ⟨k, -, hk⟩ := shrinkPendantEmb_inr_fst i₁ h2 v j₂; rw [hk]; simp
  · obtain ⟨k, -, hk⟩ := shrinkPendantEmb_inr_fst i₁ h2 u j₁; rw [hk]; simp
  · obtain ⟨k₁, -, hk₁⟩ := shrinkPendantEmb_inr_fst i₁ h2 u j₁
    obtain ⟨k₂, -, hk₂⟩ := shrinkPendantEmb_inr_fst i₁ h2 v j₂
    rw [hk₁, hk₂, genPendantGraph_adj_inr_inr, genPendantGraph_adj_inr_inr]
    exact and_congr Iff.rfl (not_congr
      ⟨fun h ↦ Sum.inr.inj ((shrinkPendantEmb i₁ h2).injective
        (hk₁.trans ((congrArg Sum.inr h).trans hk₂.symm))),
       fun h ↦ Sum.inr.inj (hk₁.symm.trans
        ((congrArg (shrinkPendantEmb i₁ h2) (congrArg Sum.inr h)).trans hk₂))⟩)
private lemma shrinkPendantEmb_ne_q1 {n : ℕ} {s : Fin n → ℕ} (i₁ : Fin n) (h2 : 2 ≤ s i₁)
    (x : Fin n ⊕ Σ i : Fin n, Fin (Function.update s i₁ (s i₁ - 1) i)) (h₁ : 0 < s i₁) :
    shrinkPendantEmb i₁ h2 x ≠ Sum.inr ⟨i₁, ⟨0, h₁⟩⟩ := by
  rcases x with u | ⟨u, j⟩
  · exact fun h ↦ nomatch h
  · obtain ⟨k, hkv, hk⟩ := shrinkPendantEmb_inr_fst i₁ h2 u j
    rw [hk]; intro h; obtain ⟨hu, hj⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h); subst hu
    have h0 : k.val = 0 := congrArg Fin.val (eq_of_heq hj); simp [h0] at hkv
private lemma exists_shrinkPendantEmb_of_ne_q1 {n : ℕ} {s : Fin n → ℕ} (i₁ : Fin n)
    (h2 : 2 ≤ s i₁) (h₁ : 0 < s i₁) {y : Fin n ⊕ Σ i : Fin n, Fin (s i)}
    (hy : y ≠ Sum.inr ⟨i₁, ⟨0, h₁⟩⟩) : ∃ x, shrinkPendantEmb i₁ h2 x = y := by
  rcases y with u | ⟨u, k⟩
  · exact ⟨Sum.inl u, rfl⟩
  · by_cases hu : u = i₁
    · subst hu
      have hk0 : k.val ≠ 0 := fun h0 ↦ hy (congrArg Sum.inr (congrArg _ (Fin.ext h0)))
      let j : Fin (Function.update s u (s u - 1) u) := ⟨k.val - 1, by simp; omega⟩
      obtain ⟨k', hk'v, hk'⟩ := shrinkPendantEmb_inr_fst u h2 u j
      have hkv : k'.val = k.val := by simp only [↓reduceIte, j] at hk'v; omega
      exact ⟨Sum.inr ⟨u, j⟩, hk'.trans (congrArg Sum.inr (sigma_fin_ext rfl hkv))⟩
    · let j : Fin (Function.update s i₁ (s i₁ - 1) u) :=
        ⟨k.val, by simp only [Function.update_of_ne hu]; exact k.isLt⟩
      obtain ⟨k', hk'v, hk'⟩ := shrinkPendantEmb_inr_fst i₁ h2 u j
      have hkv : k'.val = k.val := by simp only [hu, ↓reduceIte, j] at hk'v; exact hk'v
      exact ⟨Sum.inr ⟨u, j⟩, hk'.trans (congrArg Sum.inr (sigma_fin_ext rfl hkv))⟩
private lemma shrinkPendantEmb_inr_zero_of_ne {n : ℕ} {s : Fin n → ℕ} (i₁ : Fin n)
    (h2 : 2 ≤ s i₁) {i₀ : Fin n} (hi₀ : i₀ ≠ i₁) (h0 : 0 < s i₀) :
    shrinkPendantEmb i₁ h2 (Sum.inr ⟨i₀, ⟨0, by simpa [Function.update_of_ne hi₀] using h0⟩⟩) =
      Sum.inr ⟨i₀, ⟨0, h0⟩⟩ := by
  obtain ⟨k', hk'v, hk'⟩ := shrinkPendantEmb_inr_fst i₁ h2 i₀
    ⟨0, by simpa [Function.update_of_ne hi₀] using h0⟩
  have hkv : k'.val = 0 := by simp only [hi₀, ↓reduceIte] at hk'v; exact hk'v
  exact hk'.trans (congrArg Sum.inr (sigma_fin_ext rfl hkv))

/-- The link family $\mathcal{A}_1' = \{A \setminus \{q_1\} : A \in \mathcal{A},\; q_1 \in A\}$ at
the first pendant vertex $q_1$ of base vertex `i₁`, pulled back onto
`genPendantCompleteGraph (n - 1) (fun k ↦ s (genPendantSkipIdx i₁ k))`. -/
def genPendantLink {n : ℕ} {s : Fin n → ℕ} (i₁ : Fin n) (h₁ : 0 < s i₁)
    (𝒜 : Finset (Finset (Fin n ⊕ Σ i : Fin n, Fin (s i)))) :
    Finset (Finset (Fin (n - 1) ⊕ Σ k : Fin (n - 1), Fin (s (genPendantSkipIdx i₁ k)))) :=
  (𝒜.filter (fun A ↦ (Sum.inr ⟨i₁, ⟨0, h₁⟩⟩ : Fin n ⊕ Σ i : Fin n, Fin (s i)) ∈ A)).image
    (fun A ↦ pullbackFinset (skipBlockEmb i₁ s) (A.erase (Sum.inr ⟨i₁, ⟨0, h₁⟩⟩)))

/-- Explicit filter-and-image presentation of `genPendantLink`. -/
theorem genPendantLink_def {n : ℕ} {s : Fin n → ℕ} (i₁ : Fin n) (h₁ : 0 < s i₁)
    (𝒜 : Finset (Finset (Fin n ⊕ Σ i : Fin n, Fin (s i)))) :
    genPendantLink i₁ h₁ 𝒜 =
      (𝒜.filter (fun A ↦ (Sum.inr ⟨i₁, ⟨0, h₁⟩⟩ : Fin n ⊕ Σ i : Fin n, Fin (s i)) ∈ A)).image
        (fun A ↦ Finset.univ.filter
          (fun w : Fin (n - 1) ⊕ Σ k : Fin (n - 1), Fin (s (genPendantSkipIdx i₁ k)) ↦
            (match w with
              | Sum.inl k => Sum.inl (genPendantSkipIdx i₁ k)
              | Sum.inr ⟨k, j⟩ => Sum.inr ⟨genPendantSkipIdx i₁ k, j⟩) ∈
              A.erase (Sum.inr ⟨i₁, ⟨0, h₁⟩⟩))) := by
  refine Finset.image_congr fun A _ ↦ ?_
  ext w; rcases w with k | ⟨k, j⟩ <;> simp [mem_pullbackFinset]

@[simp, grind =]
theorem mem_genPendantLink {n : ℕ} {s : Fin n → ℕ} {i₁ : Fin n} {h₁ : 0 < s i₁}
    {𝒜 : Finset (Finset (Fin n ⊕ Σ i : Fin n, Fin (s i)))}
    {B : Finset (Fin (n - 1) ⊕ Σ k : Fin (n - 1), Fin (s (genPendantSkipIdx i₁ k)))} :
    B ∈ genPendantLink i₁ h₁ 𝒜 ↔
      ∃ A ∈ 𝒜, (Sum.inr ⟨i₁, ⟨0, h₁⟩⟩ : Fin n ⊕ Σ i : Fin n, Fin (s i)) ∈ A ∧
        (∀ k : Fin (n - 1), Sum.inl k ∈ B ↔ Sum.inl (genPendantSkipIdx i₁ k) ∈ A) ∧
        (∀ (k : Fin (n - 1)) (j : Fin (s (genPendantSkipIdx i₁ k))),
          Sum.inr ⟨k, j⟩ ∈ B ↔ Sum.inr ⟨genPendantSkipIdx i₁ k, j⟩ ∈ A) := by
  simp only [genPendantLink, Finset.mem_image, Finset.mem_filter]
  refine exists_congr fun A ↦ ⟨fun ⟨⟨hA, hq⟩, hB⟩ ↦ ⟨hA, hq, ?_, ?_⟩,
    fun ⟨hA, hq, hinl, hinr⟩ ↦ ⟨⟨hA, hq⟩, ?_⟩⟩
  · intro k; rw [← hB, mem_pullbackFinset, skipBlockEmb_inl, Finset.mem_erase]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp, h⟩⟩
  · intro k j; rw [← hB, mem_pullbackFinset, skipBlockEmb_inr, Finset.mem_erase]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦
      genPendantSkipIdx_ne i₁ k (Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).1, h⟩⟩
  · ext w; rw [mem_pullbackFinset, Finset.mem_erase]
    rcases w with k | ⟨k, j⟩
    · simp [hinl k]
    · rw [skipBlockEmb_inr, ← hinr k j]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun heq ↦
        genPendantSkipIdx_ne i₁ k (Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).1, h⟩⟩

private lemma mem_genPendantLink_pullback {n : ℕ} {s : Fin n → ℕ} {i₁ : Fin n} {h₁ : 0 < s i₁}
    {𝒜 : Finset (Finset (Fin n ⊕ Σ i : Fin n, Fin (s i)))}
    {B : Finset (Fin (n - 1) ⊕ Σ k : Fin (n - 1), Fin (s (genPendantSkipIdx i₁ k)))} :
    B ∈ genPendantLink i₁ h₁ 𝒜 ↔
      ∃ A ∈ 𝒜, (Sum.inr ⟨i₁, ⟨0, h₁⟩⟩ : Fin n ⊕ Σ i : Fin n, Fin (s i)) ∈ A ∧
        pullbackFinset (skipBlockEmb i₁ s) (A.erase (Sum.inr ⟨i₁, ⟨0, h₁⟩⟩)) = B := by
  simp only [genPendantLink, Finset.mem_image, Finset.mem_filter]
  exact exists_congr fun _ ↦ and_assoc
private lemma map_skipBlockEmb_pullback_erase {n r : ℕ} {s : Fin n → ℕ} (i₁ : Fin n)
    (h₁ : 0 < s i₁) {A : Finset (Fin n ⊕ Σ i : Fin n, Fin (s i))}
    (hA : A ∈ indepFinsets (genPendantCompleteGraph n s) r)
    (hq₁ : (Sum.inr ⟨i₁, ⟨0, h₁⟩⟩ : Fin n ⊕ Σ i : Fin n, Fin (s i)) ∈ A) :
    (pullbackFinset (skipBlockEmb i₁ s)
      (A.erase (Sum.inr ⟨i₁, ⟨0, h₁⟩⟩))).map (skipBlockEmb i₁ s) =
        A.erase (Sum.inr ⟨i₁, ⟨0, h₁⟩⟩) := by
  refine map_pullbackFinset_of_subset_range fun y hy ↦ ?_
  have hyne : y ≠ Sum.inr ⟨i₁, ⟨0, h₁⟩⟩ := Finset.ne_of_mem_erase hy
  have hnadj : ¬ (genPendantCompleteGraph n s).Adj (Sum.inr ⟨i₁, ⟨0, h₁⟩⟩) y :=
    (SimpleGraph.mem_indepSetsOfCard_iff.mp hA).isIndepSet hq₁
      (Finset.mem_of_mem_erase hy) hyne.symm
  exact exists_skipBlockEmb_of_vertexBaseIdx_ne i₁ fun hidx ↦
    (not_or.mpr ⟨hyne, hnadj⟩) ((eq_or_adj_inr_iff_vertexBaseIdx_eq i₁ ⟨0, h₁⟩ y).mpr hidx)

/-- When `2 ≤ s i₁` and an intersecting `r`-independent family `ℬ` of `genPendantCompleteGraph n s`
is stable under the local clique twin shift from `⟨i₁, 0⟩` to `⟨i₁, 1⟩`, the link family
`genPendantLink` is an intersecting `(r - 1)`-independent family on
`genPendantCompleteGraph (n - 1) (fun k ↦ s (genPendantSkipIdx i₁ k))`. -/
theorem isIntersectingIndep_link_genPendantCompleteGraph {n r : ℕ} {s : Fin n → ℕ}
    (i₁ : Fin n) (h2 : 2 ≤ s i₁)
    {ℬ : Finset (Finset (Fin n ⊕ Σ i : Fin n, Fin (s i)))}
    (hℬ : IsIntersectingIndep (genPendantCompleteGraph n s) r ℬ)
    (hstab : graphShift
      (Sum.inr ⟨i₁, ⟨0, by omega⟩⟩) (Sum.inr ⟨i₁, ⟨1, h2⟩⟩) ℬ = ℬ) :
    IsIntersectingIndep
      (genPendantCompleteGraph (n - 1) (fun k ↦ s (genPendantSkipIdx i₁ k))) (r - 1)
      (genPendantLink i₁ (by omega) ℬ) := by
  let h₁ : 0 < s i₁ := by omega
  let q₁ : Fin n ⊕ Σ i : Fin n, Fin (s i) := Sum.inr ⟨i₁, ⟨0, h₁⟩⟩
  let q₂ : Fin n ⊕ Σ i : Fin n, Fin (s i) := Sum.inr ⟨i₁, ⟨1, h2⟩⟩
  rw [isIntersectingIndep_iff_not_disjoint]; refine ⟨?_, ?_⟩
  · intro B hB; obtain ⟨A, hAℬ, hq₁A, rfl⟩ := mem_genPendantLink_pullback.mp hB
    have hAind := SimpleGraph.mem_indepSetsOfCard_iff.mp (hℬ.1 hAℬ)
    have hmap := map_skipBlockEmb_pullback_erase i₁ h₁ (hℬ.1 hAℬ) hq₁A
    have her_card : #(A.erase q₁) = r - 1 := by
      have hq : q₁ ∈ A := hq₁A; have := Finset.card_erase_add_one hq; have := hAind.card_eq; omega
    exact pullback_mem_indepFinsets_of_map_eq skipBlockEmb_adj_iff
      (hAind.isIndepSet.mono fun _ hx ↦ Finset.mem_of_mem_erase hx) her_card hmap
  · intro B₁ hB₁ B₂ hB₂ hdisj
    obtain ⟨A₁, hA₁ℬ, hq₁A₁, rfl⟩ := mem_genPendantLink_pullback.mp hB₁
    obtain ⟨A₂, hA₂ℬ, hq₁A₂, rfl⟩ := mem_genPendantLink_pullback.mp hB₂
    have hmap₁ := map_skipBlockEmb_pullback_erase i₁ h₁ (hℬ.1 hA₁ℬ) hq₁A₁
    have hmap₂ := map_skipBlockEmb_pullback_erase i₁ h₁ (hℬ.1 hA₂ℬ) hq₁A₂
    have hdisj_er : Disjoint (A₁.erase q₁) (A₂.erase q₁) := by
      rw [← hmap₁, ← hmap₂]; exact (Finset.disjoint_map (skipBlockEmb i₁ s)).mpr hdisj
    have hC₁ℬ : insert q₂ (A₁.erase q₁) ∈ ℬ :=
      insert_erase_mem_of_graphShift_eq hstab hA₁ℬ hq₁A₁
    refine (isIntersectingIndep_iff_not_disjoint.mp hℬ).2 hC₁ℬ hA₂ℬ ?_
    rw [(Finset.insert_erase hq₁A₂).symm, Finset.disjoint_insert_left, Finset.disjoint_insert_right]
    refine ⟨mt Finset.mem_insert.mp (not_or.mpr ⟨?_, ?_⟩), ⟨Finset.notMem_erase q₁ A₁, hdisj_er⟩⟩
    · intro hq; have hv := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hq)).2)
      simp at hv
    · rw [← hmap₂, Finset.mem_map]; rintro ⟨x, -, hx⟩
      exact vertexBaseIdx_skipBlockEmb_ne i₁ x (hx.symm ▸ rfl)

/-- **Pendant `r`-star splitting recursion**: for any distinct base vertices `i₀ ≠ i₁` with
`0 < s i₀` and `2 ≤ s i₁`, the `r`-star cardinality (`1 ≤ r`) at a pendant vertex of `i₀` in
`genPendantCompleteGraph n s` splits as the sum of the `r`-star cardinality in the reduced-clique
graph `genPendantCompleteGraph n (Function.update s i₁ (s i₁ - 1))` and the `(r - 1)`-star
cardinality in the vertex-deleted graph
`genPendantCompleteGraph (n - 1) (fun k ↦ s (genPendantSkipIdx i₁ k))`. -/
theorem card_indepStar_genPendantCompleteGraph_split {n r : ℕ} (hr : 1 ≤ r)
    {s : Fin n → ℕ} {i₀ i₁ : Fin n} (hi₀₁ : i₀ ≠ i₁) (hs₀ : 0 < s i₀) (h2 : 2 ≤ s i₁) :
    #(indepStar (genPendantCompleteGraph n s) r (Sum.inr ⟨i₀, ⟨0, hs₀⟩⟩)) =
      #(indepStar (genPendantCompleteGraph n (Function.update s i₁ (s i₁ - 1))) r
          (Sum.inr ⟨i₀, ⟨0, by simpa [Function.update_of_ne hi₀₁] using hs₀⟩⟩)) +
        #(indepStar
          (genPendantCompleteGraph (n - 1) (fun k ↦ s (genPendantSkipIdx i₁ k))) (r - 1)
          (Sum.inr ⟨genPendantUnskipIdx i₁ i₀ hi₀₁,
            ⟨0, by simpa [genPendantSkipIdx_unskipIdx] using hs₀⟩⟩)) := by
  let h₁ : 0 < s i₁ := by omega
  let v₀ : Fin n ⊕ Σ i : Fin n, Fin (s i) := Sum.inr ⟨i₀, ⟨0, hs₀⟩⟩
  let q₁ : Fin n ⊕ Σ i : Fin n, Fin (s i) := Sum.inr ⟨i₁, ⟨0, h₁⟩⟩
  let 𝒮 := indepStar (genPendantCompleteGraph n s) r v₀
  have hv₀q₁ : v₀ ≠ q₁ := fun h ↦ hi₀₁ (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
  have hpart : #𝒮 = #(𝒮.filter (fun A ↦ q₁ ∉ A)) + #(𝒮.filter (fun A ↦ q₁ ∈ A)) := by
    rw [(card_filter_add_not 𝒮 (fun A ↦ q₁ ∈ A)).symm, Nat.add_comm]
  let s' := Function.update s i₁ (s i₁ - 1)
  let v₀' : Fin n ⊕ Σ i : Fin n, Fin (s' i) :=
    Sum.inr ⟨i₀, ⟨0, by simpa [s', Function.update_of_ne hi₀₁] using hs₀⟩⟩
  have hv₀'_map : shrinkPendantEmb i₁ h2 v₀' = v₀ :=
    shrinkPendantEmb_inr_zero_of_ne i₁ h2 hi₀₁ hs₀
  have hcard0 : #(𝒮.filter (fun A ↦ q₁ ∉ A)) =
      #(indepStar (genPendantCompleteGraph n s') r v₀') :=
    card_filter_eq_card_of_map (e := shrinkPendantEmb i₁ h2)
      (fun B hB ↦ by
        obtain ⟨hBind, hvB⟩ := SimpleGraph.mem_indepStar_iff.mp hB
        refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_indepStar_iff.mpr
          ⟨(isNIndepSet_map_iff_of_adj_iff shrinkPendantEmb_adj_iff).mpr hBind,
            hv₀'_map ▸ Finset.mem_map_of_mem _ hvB⟩, fun hm ↦ ?_⟩
        obtain ⟨x, -, hx⟩ := Finset.mem_map.mp hm
        exact shrinkPendantEmb_ne_q1 i₁ h2 x h₁ hx)
      (fun A hA ↦ by
        obtain ⟨hA𝒮, hq₁not⟩ := Finset.mem_filter.mp hA
        obtain ⟨hAind, hvA⟩ := SimpleGraph.mem_indepStar_iff.mp hA𝒮
        exact ⟨fun y hy ↦ exists_shrinkPendantEmb_of_ne_q1 i₁ h2 h₁
            (fun h ↦ by rw [h] at hy; exact hq₁not hy),
          fun hm ↦ SimpleGraph.mem_indepStar_iff.mpr
            ⟨SimpleGraph.mem_indepSetsOfCard_iff.mp
              (pullback_mem_indepFinsets_of_map_eq shrinkPendantEmb_adj_iff
                hAind.isIndepSet hAind.card_eq hm),
             mem_pullbackFinset.mpr (hv₀'_map.symm ▸ hvA)⟩⟩)
  let s'' : Fin (n - 1) → ℕ := fun k ↦ s (genPendantSkipIdx i₁ k)
  let k₀ : Fin (n - 1) := genPendantUnskipIdx i₁ i₀ hi₀₁
  let v₀'' : Fin (n - 1) ⊕ Σ k : Fin (n - 1), Fin (s'' k) :=
    Sum.inr ⟨k₀, ⟨0, by simpa [s'', k₀, genPendantSkipIdx_unskipIdx] using hs₀⟩⟩
  have hv₀''_map : skipBlockEmb i₁ s v₀'' = v₀ := by
    rw [skipBlockEmb_inr]
    exact congrArg Sum.inr (sigma_fin_ext (genPendantSkipIdx_unskipIdx i₁ i₀ hi₀₁) rfl)
  have hcard1 : #(𝒮.filter (fun A ↦ q₁ ∈ A)) =
      #(indepStar (genPendantCompleteGraph (n - 1) s'') (r - 1) v₀'') :=
    card_eq_of_insert_map_bij (e := skipBlockEmb i₁ s)
      (fun x h ↦ vertexBaseIdx_skipBlockEmb_ne i₁ x (h.symm ▸ rfl))
      (fun B hB ↦ by
        obtain ⟨hBind, hvB⟩ := SimpleGraph.mem_indepStar_iff.mp hB
        have hsub : r - 1 + 1 = r := by omega
        refine Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_indepStar_iff.mpr ⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
        · rw [← hsub]
          exact isNIndepSet_insert_map_of_no_adj skipBlockEmb_adj_iff
            (fun x h ↦ vertexBaseIdx_skipBlockEmb_ne i₁ x (h.symm ▸ rfl))
            (fun x ha ↦ vertexBaseIdx_skipBlockEmb_ne i₁ x
              ((eq_or_adj_inr_iff_vertexBaseIdx_eq i₁ ⟨0, h₁⟩ _).mp (Or.inr ha))) hBind
        · rw [Finset.mem_insert, ← hv₀''_map]; exact Or.inr (Finset.mem_map_of_mem _ hvB))
      (fun A hA ↦ by
        obtain ⟨hA𝒮, hq₁A⟩ := Finset.mem_filter.mp hA
        obtain ⟨hAind, hvA⟩ := SimpleGraph.mem_indepStar_iff.mp hA𝒮
        have her_card : #(A.erase q₁) = r - 1 := by
          have := Finset.card_erase_add_one hq₁A; have := hAind.card_eq; omega
        refine ⟨hq₁A, fun y hy ↦ ?_, fun hm ↦ SimpleGraph.mem_indepStar_iff.mpr
          ⟨SimpleGraph.mem_indepSetsOfCard_iff.mp
            (pullback_mem_indepFinsets_of_map_eq skipBlockEmb_adj_iff
              (hAind.isIndepSet.mono fun _ hx ↦ Finset.mem_of_mem_erase hx) her_card hm),
           mem_pullbackFinset.mpr (hv₀''_map ▸ Finset.mem_erase.mpr ⟨hv₀q₁, hvA⟩)⟩⟩
        have hyne : y ≠ q₁ := Finset.ne_of_mem_erase hy
        have hnadj : ¬ (genPendantCompleteGraph n s).Adj q₁ y :=
          hAind.isIndepSet hq₁A (Finset.mem_of_mem_erase hy) hyne.symm
        exact exists_skipBlockEmb_of_vertexBaseIdx_ne i₁ fun hidx ↦
          (not_or.mpr ⟨hyne, hnadj⟩) ((eq_or_adj_inr_iff_vertexBaseIdx_eq i₁ ⟨0, h₁⟩ y).mpr hidx))
  rw [hpart, hcard0, hcard1]

private def genPendantIsoUniform {n m : ℕ} {s : Fin n → ℕ} (hs : ∀ j : Fin n, s j = m) :
    genPendantCompleteGraph n s ≃g uniformPendantCompleteGraph n m where
  toFun := Sum.map id (fun p ↦ ⟨p.1, Fin.cast (hs p.1) p.2⟩)
  invFun := Sum.map id (fun q ↦ ⟨q.1, Fin.cast (hs q.1).symm q.2⟩)
  left_inv x := by rcases x with i | ⟨i, j⟩ <;> simp
  right_inv y := by rcases y with i | ⟨i, j⟩ <;> simp
  map_rel_iff' {x y} := by
    rcases x with i₁ | ⟨i₁, j₁⟩ <;> rcases y with i₂ | ⟨i₂, j₂⟩
    · simp
    · simp
    · simp
    · simp only [Equiv.coe_fn_mk, Sum.map_inr, genPendantGraph_adj_inr_inr]
      refine and_congr Iff.rfl (not_congr ⟨fun h ↦ ?_, by rintro ⟨⟩; rfl⟩)
      obtain ⟨hi, hj⟩ := Sigma.mk.inj_iff.mp h; subst hi
      have hj' : Fin.cast (hs i₁) j₁ = Fin.cast (hs i₁) j₂ := eq_of_heq hj
      exact congrArg _ (Fin.ext (by simpa using congrArg Fin.val hj'))

/-- For `1 ≤ r`, `2 * r ≤ n`, positive clique sizes `s`, and any base vertex `i₀` attaining the
minimum clique size `∀ j, s i₀ ≤ s j`, every intersecting `r`-independent family of
`genPendantCompleteGraph n s` has cardinality bounded by the `r`-star at a pendant vertex of `i₀`.
-/
theorem card_le_indepStar_genPendantCompleteGraph_of_min {n r : ℕ} (hr : 1 ≤ r) (hn : 2 * r ≤ n)
    {s : Fin n → ℕ} (hs : ∀ i : Fin n, 0 < s i)
    {i₀ : Fin n} (hmin : ∀ j : Fin n, s i₀ ≤ s j)
    {𝒜 : Finset (Finset (Fin n ⊕ Σ i : Fin n, Fin (s i)))}
    (h𝒜 : IsIntersectingIndep (genPendantCompleteGraph n s) r 𝒜) :
    #𝒜 ≤ #(indepStar (genPendantCompleteGraph n s) r (Sum.inr ⟨i₀, ⟨0, hs i₀⟩⟩)) := by
  let M : ℕ := r + ∑ i : Fin n, s i
  have hM : r + ∑ i : Fin n, s i = M := rfl
  clear_value M
  induction M using Nat.strong_induction_on generalizing n r s i₀ 𝒜 with
  | ind M ih =>
    rcases eq_or_lt_of_le hr with rfl | hr2
    · rw [card_indepStar_one]; exact card_le_one_of_isIntersectingIndep_one h𝒜
    · by_cases hunif : ∀ j : Fin n, s j = s i₀
      · let m := s i₀
        have hm : 1 ≤ m := hs i₀
        let iso := genPendantIsoUniform (m := m) hunif
        obtain ⟨hc, h𝒜'⟩ := isIntersectingIndep_image_pullback
          (ℱ := 𝒜) (e := iso.symm.toEquiv.toEmbedding) (fun {x y} ↦ iso.symm.map_adj_iff)
          h𝒜.1 (isIntersectingIndep_iff_not_disjoint.mp h𝒜).2
          (fun _ _ ↦ map_pullbackFinset_of_subset_range fun y _ ↦ ⟨iso y, iso.symm_apply_apply y⟩)
        have hle := card_le_of_isIntersectingIndep_uniformPendantCompleteGraph hm hr2 hn h𝒜'
        have hstar := card_indepStar_uniformPendantCompleteGraph_inr
          hm hr2 (by omega : r ≤ n) i₀ ⟨0, hm⟩
        have hiso_star := SimpleGraph.Iso.card_indepStar iso r (Sum.inr ⟨i₀, ⟨0, hs i₀⟩⟩)
        have hiso_v : iso (Sum.inr ⟨i₀, ⟨0, hs i₀⟩⟩) = Sum.inr ⟨i₀, ⟨0, hm⟩⟩ := by
          simp [iso, genPendantIsoUniform]
        rw [hiso_v] at hiso_star
        exact hc.symm.trans_le (hle.trans_eq (hstar.symm.trans hiso_star.symm))
      · push Not at hunif
        obtain ⟨i₁, hne_s⟩ := hunif
        have hlt_s : s i₀ < s i₁ := lt_of_le_of_ne (hmin i₁) hne_s.symm
        have hi₀₁ : i₀ ≠ i₁ := fun h ↦ (ne_of_lt hlt_s) (congrArg s h)
        have h2 : 2 ≤ s i₁ := by have := hs i₀; omega
        have h₁ : 0 < s i₁ := by omega
        let q₁ : Fin n ⊕ Σ i : Fin n, Fin (s i) := Sum.inr ⟨i₁, ⟨0, h₁⟩⟩
        let q₂ : Fin n ⊕ Σ i : Fin n, Fin (s i) := Sum.inr ⟨i₁, ⟨1, h2⟩⟩
        have hadj_q : (genPendantCompleteGraph n s).Adj q₁ q₂ := by
          rw [genPendantGraph_adj_inr_inr]; refine ⟨rfl, fun h ↦ ?_⟩
          have hv := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2); simp at hv
        have hdom_q : ∀ x, x ≠ q₁ → x ≠ q₂ →
            (genPendantCompleteGraph n s).Adj q₂ x → (genPendantCompleteGraph n s).Adj q₁ x := by
          intro x hxq₁ _ hadj; dsimp only [q₁, q₂] at hxq₁ hadj ⊢
          rcases x with u | ⟨u, j⟩
          · simp only [genPendantGraph_adj_inr_inl] at hadj ⊢; exact hadj
          · simp only [genPendantGraph_adj_inr_inr] at hadj ⊢
            exact ⟨hadj.1, fun h ↦ hxq₁ (congrArg Sum.inr h.symm)⟩
        let ℬ := graphShift q₁ q₂ 𝒜
        have hcardℬ : #ℬ = #𝒜 := card_graphShift h𝒜.1 hadj_q
        have hℬ : IsIntersectingIndep (genPendantCompleteGraph n s) r ℬ :=
          isIntersectingIndep_graphShift h𝒜 hadj_q hdom_q
        have hstab : graphShift q₁ q₂ ℬ = ℬ := graphShift_idem h𝒜.1 hadj_q
        have hpartℬ : #ℬ = #(ℬ.filter (fun A ↦ q₁ ∉ A)) + #(ℬ.filter (fun A ↦ q₁ ∈ A)) := by
          rw [(card_filter_add_not ℬ (fun A ↦ q₁ ∈ A)).symm, Nat.add_comm]
        let s' := Function.update s i₁ (s i₁ - 1)
        obtain ⟨hcard₀, hℬ₀'⟩ := isIntersectingIndep_image_pullback
          (ℱ := ℬ.filter (fun A ↦ q₁ ∉ A)) (e := shrinkPendantEmb i₁ h2) shrinkPendantEmb_adj_iff
          (fun _ hA ↦ hℬ.1 (Finset.mem_filter.mp hA).1)
          (fun _ hA _ hB ↦ (isIntersectingIndep_iff_not_disjoint.mp hℬ).2
            (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1)
          (fun _ hA ↦ map_pullbackFinset_of_subset_range fun y hy ↦
            exists_shrinkPendantEmb_of_ne_q1 i₁ h2 h₁
              (fun h ↦ by rw [h] at hy; exact (Finset.mem_filter.mp hA).2 hy))
        have hs' : ∀ j : Fin n, 0 < s' j := fun j ↦ by
          by_cases hj : j = i₁
          · subst hj; simp only [s', Function.update_self]; omega
          · simp only [s', Function.update_of_ne hj]; exact hs j
        have hmin' : ∀ j : Fin n, s' i₀ ≤ s' j := fun j ↦ by
          rw [show s' i₀ = s i₀ from Function.update_of_ne hi₀₁ _ _]
          by_cases hj : j = i₁
          · subst hj; simp only [s', Function.update_self]; omega
          · simp only [s', Function.update_of_ne hj]; exact hmin j
        have hsum_s' : r + ∑ j : Fin n, s' j < M := by
          rw [← hM]
          have h1 := (Finset.sum_erase_add Finset.univ s' (Finset.mem_univ i₁)).symm
          have h2' := (Finset.sum_erase_add Finset.univ s (Finset.mem_univ i₁)).symm
          have her_eq : ∑ j ∈ Finset.univ.erase i₁, s' j = ∑ j ∈ Finset.univ.erase i₁, s j :=
            Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
          have hi₁_eq : s' i₁ = s i₁ - 1 := Function.update_self i₁ (s i₁ - 1) s
          omega
        have hle₀ := ih _ hsum_s' hr hn hs' hmin' hℬ₀' rfl
        let s'' : Fin (n - 1) → ℕ := fun k ↦ s (genPendantSkipIdx i₁ k)
        let ℬ₁' := genPendantLink i₁ h₁ ℬ
        have hcard₁ : #(ℬ.filter (fun A ↦ q₁ ∈ A)) = #ℬ₁' := by
          symm; refine Finset.card_image_of_injOn fun A₁ hA₁ A₂ hA₂ heq ↦ ?_
          obtain ⟨hA₁ℬ, hq₁A₁⟩ := Finset.mem_filter.mp hA₁
          obtain ⟨hA₂ℬ, hq₁A₂⟩ := Finset.mem_filter.mp hA₂
          have hm := congrArg (fun S ↦ S.map (skipBlockEmb i₁ s)) heq
          rw [map_skipBlockEmb_pullback_erase i₁ h₁ (hℬ.1 hA₁ℬ) hq₁A₁,
            map_skipBlockEmb_pullback_erase i₁ h₁ (hℬ.1 hA₂ℬ) hq₁A₂] at hm
          have hins := congrArg (insert q₁) hm
          rwa [Finset.insert_erase hq₁A₁, Finset.insert_erase hq₁A₂] at hins
        have hℬ₁' := isIntersectingIndep_link_genPendantCompleteGraph i₁ h2 hℬ hstab
        have hs'' : ∀ k : Fin (n - 1), 0 < s'' k := fun k ↦ hs (genPendantSkipIdx i₁ k)
        let k₀ : Fin (n - 1) := genPendantUnskipIdx i₁ i₀ hi₀₁
        have hmin'' : ∀ k : Fin (n - 1), s'' k₀ ≤ s'' k := fun k ↦ by
          dsimp only [s'', k₀]; rw [genPendantSkipIdx_unskipIdx]
          exact hmin (genPendantSkipIdx i₁ k)
        have hsum_s'' : (r - 1) + ∑ k : Fin (n - 1), s'' k < M := by
          rw [← hM]; have := sum_comp_genPendantSkipIdx_add i₁ s; dsimp only [s'']; omega
        have hle₁ := ih _ hsum_s'' (by omega : 1 ≤ r - 1) (by omega : 2 * (r - 1) ≤ n - 1)
          hs'' hmin'' hℬ₁' rfl
        rw [← hcardℬ, hpartℬ, ← hcard₀, hcard₁,
          card_indepStar_genPendantCompleteGraph_split hr hi₀₁ (hs i₀) h2]
        exact Nat.add_le_add hle₀ hle₁

/-- For every sequence `s : Fin n → ℕ` of positive pendant clique sizes with `0 < n` and every
`r` with `2 * r ≤ n`, the generalized pendant complete graph `genPendantCompleteGraph n s`
($K_n^{\mathbf{s}}$) has the `r`-EKR property. -/
theorem isREKR_genPendantCompleteGraph {n r : ℕ} {s : Fin n → ℕ}
    (hs : ∀ i, 0 < s i) (hn0 : 0 < n) (hn : 2 * r ≤ n) :
    IsREKR (genPendantCompleteGraph n s) r := by
  have : Nonempty (Fin n ⊕ Σ i : Fin n, Fin (s i)) := ⟨Sum.inl ⟨0, hn0⟩⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact SimpleGraph.isEKR_zero _
  · rw [isREKR_iff_forall_card_le_maxIndepStarCard]
    obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ s
      ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
    intro 𝒜 h𝒜
    calc #𝒜 ≤ #(indepStar (genPendantCompleteGraph n s) r (Sum.inr ⟨i₀, ⟨0, hs i₀⟩⟩)) :=
          card_le_indepStar_genPendantCompleteGraph_of_min hr hn hs
            (fun j ↦ hmin j (Finset.mem_univ j)) h𝒜
      _ ≤ maxIndepStarCard (genPendantCompleteGraph n s) r :=
          card_indepStar_le_maxIndepStarCard _ r _

/-- For every sequence `s : Fin n → ℕ` of positive pendant clique sizes and every `1 ≤ r` with
`2 * r ≤ n`, the generalized pendant complete graph `genPendantCompleteGraph n s`
($K_n^{\mathbf{s}}$) has the `r`-EKR property. -/
theorem isREKR_genPendantCompleteGraph_of_pos_r {n r : ℕ} {s : Fin n → ℕ}
    (hs : ∀ i, 0 < s i) (hr : 1 ≤ r) (hn : 2 * r ≤ n) :
    IsREKR (genPendantCompleteGraph n s) r :=
  isREKR_genPendantCompleteGraph hs (by omega) hn

/-- Concrete non-uniform witness: the generalized pendant complete graph on $K_6$ with pendant
clique sizes $(1, 2, 3, 1, 2, 3)$ is `3`-EKR. -/
theorem genPendantCompleteGraph_six_three_witness :
    IsREKR (genPendantCompleteGraph 6 ![1, 2, 3, 1, 2, 3]) 3 := by
  refine isREKR_genPendantCompleteGraph (fun i ↦ ?_) (by omega : 0 < 6) (by omega)
  rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩ <;> simp

end GenPendantComplete

end Papers.arxiv_2510_22103
