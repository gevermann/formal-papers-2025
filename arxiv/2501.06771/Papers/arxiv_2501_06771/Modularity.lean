module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Rybarczyk, Małgorzata Sulkowska,
   "Modularity of preferential attachment graphs", arXiv:2501.06771,
   https://arxiv.org/abs/2501.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Modularity

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dinh–Thai Coarsening, Subset-Discrepancy, and Expansion Bounds on Multigraph Modularity

This module formalizes the Dinh–Thai `k`-part vertex-partition coarsening inequality, the
subset-discrepancy upper bound on modularity, and the deterministic edge-expansion upper bound on
modularity for finite undirected multigraphs with loops and parallel edges (`Graph α β`), stated
directly on the canonical `Graph.modularity`, `Graph.modularityScore`, `Graph.edgeCount`,
`Graph.innerEdges`, `Graph.edgesBetween`, `Graph.volume`, `Graph.graphVolume`, and
`Graph.edgeExpansion` invariants from `PaperLib.Combinatorics.Graph.Modularity` and proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2501.06771».modularity_le_div_mul_sSup_ncard_le`,
  `Papers.«arxiv-2501.06771».modularity_le_two_mul_sSup_ncard_le_two`:
  Dinh–Thai `k`-part coarsening inequality
  `\mathrm{mod}(G) \le \frac{k}{k - 1} \max_{|\mathcal{A}| \le k} \mathrm{mod}_{\mathcal{A}}(G)`
  and its `k = 2` special case.
* `Papers.«arxiv-2501.06771».modularity_le_four_mul_sSup`,
  `Papers.«arxiv-2501.06771».modularity_le_max_zero_four_mul_sSup`,
  `Papers.«arxiv-2501.06771».modularity_le_four_mul_of_forall_subset`:
  subset-discrepancy upper bounds
  `\mathrm{mod}(G) \le 4 \max_{S \subseteq V} (e(S)/e(G) - \mathrm{vol}(S)^2/\mathrm{vol}(G)^2)`.
* `Papers.«arxiv-2501.06771».modularity_le_one_sub_min_edgeExpansion`:
  deterministic edge-expansion upper bound `\mathrm{mod}(G) \le 1 - \min\{\delta(G)/(2h), 1/16\}`.
* `Papers.«arxiv-2501.06771».modularity_banana_coarsening_witness`,
  `Papers.«arxiv-2501.06771».exists_loop_multigraph_modularity_expansion_witness`:
  concrete non-vacuity witnesses on parallel-edge and looped multigraphs on `Fin 2`.

## Source correspondence

Source file: `modularity_PA.tex` (with canonical multigraph
modularity and expansion carriers imported from `PaperLib.Combinatorics.Graph.Modularity`):

* `\label{thm:Prokh_Gnh_modularity}` deterministic upper-bound part (Theorem 2, lines 197--207):
  `modularity_le_one_sub_min_edgeExpansion`.
* `\label{lemma:only2parts}` (Lemma 16, lines 1236--1245):
  `modularity_le_div_mul_sSup_ncard_le`, `modularity_le_two_mul_sSup_ncard_le_two`.
* `\label{cor:mod_upperbound}` (Corollary 17, lines 1247--1262):
  `modularity_le_four_mul_sSup`, `modularity_le_max_zero_four_mul_sSup`,
  `modularity_le_four_mul_of_forall_subset`.
-/

public section

open Set Function
open scoped Graph

universe u v

namespace Papers.arxiv_2501_06771

/-! ### Dinh–Thai `k`-Part Coarsening and Subset-Discrepancy Upper Bounds -/

section DinhThai

variable {α : Type u} {β : Type v}

private theorem sum_div_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ x ∈ s, f x / c) = (∑ x ∈ s, f x) / c := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]

private theorem edgeSet_induce_subset_edgeSet (G : Graph α β) (S : Set α) :
    E(G.induce S) ⊆ E(G) := fun _ ⟨_, _, hxy, _, _⟩ ↦ hxy.edge_mem

private theorem vertexSet_nonempty_of_edgeSet_nonempty {G : Graph α β} (hE : E(G).Nonempty) :
    V(G).Nonempty := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  exact ⟨x, hxy.left_mem⟩

private theorem mul_card_filter_eq_card_fun {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {c₁ c₂ : ι} (hc : c₁ ≠ c₂) :
    k * (Finset.univ.filter (fun f : ι → Fin k ↦ f c₁ = f c₂)).card =
      Fintype.card (ι → Fin k) := by
  let Φ : Fin k × {f : ι → Fin k // f c₁ = f c₂} ≃ (ι → Fin k) :=
    { toFun := fun ⟨r, f⟩ ↦ Function.update f.1 c₁ r
      invFun := fun g ↦ ⟨g c₁, ⟨Function.update g c₁ (g c₂), by
        rw [Function.update_self, Function.update_of_ne hc.symm]⟩⟩
      left_inv := fun ⟨r, ⟨f, hf⟩⟩ ↦ by
        refine Prod.ext (Function.update_self c₁ r f) (Subtype.ext (funext fun x ↦ ?_))
        by_cases hx : x = c₁ <;> [subst hx; skip] <;> simp [*, hc.symm]
      right_inv := fun g ↦ by simp }
  have hcard := Fintype.card_congr Φ
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype] at hcard

private theorem sum_ite_color_eq_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) (c₁ c₂ : ι) :
    k * ∑ f : ι → Fin k, (if f c₁ = f c₂ then 1 else 0) =
      (k - 1) * Fintype.card (ι → Fin k) * (if c₁ = c₂ then 1 else 0) +
        Fintype.card (ι → Fin k) := by
  by_cases hc : c₁ = c₂
  · subst hc
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    have hsub := Nat.sub_one_mul k (Fintype.card (ι → Fin k))
    have hle := Nat.le_mul_of_pos_left (Fintype.card (ι → Fin k)) hk
    omega
  · simp only [hc, ↓reduceIte, mul_zero, zero_add]
    rw [Finset.sum_boole, Nat.cast_id]
    exact mul_card_filter_eq_card_fun hc

private noncomputable def coarsenBucket {𝒜 : Set (Set α)} {k : ℕ}
    (f : 𝒜 → Fin k) (r : Fin k) : Set α :=
  ⋃ (c : 𝒜) (_ : f c = r), c.1

private noncomputable def coarsenPartition {𝒜 : Set (Set α)} {k : ℕ}
    (f : 𝒜 → Fin k) : Set (Set α) :=
  {B : Set α | B.Nonempty ∧ ∃ r : Fin k, B = coarsenBucket f r}

private theorem pairwiseDisjoint_coarsenBucket {G : Graph α β} {𝒜 : Set (Set α)}
    (h𝒜 : G.IsVertexPartition 𝒜) {k : ℕ} (f : 𝒜 → Fin k) :
    Pairwise (Disjoint on coarsenBucket f) := by
  intro r₁ r₂ hr
  change Disjoint (coarsenBucket f r₁) (coarsenBucket f r₂)
  rw [disjoint_left]; intro x hx₁ hx₂
  simp only [coarsenBucket, mem_iUnion] at hx₁ hx₂
  obtain ⟨c₁, hc₁, hx₁⟩ := hx₁
  obtain ⟨c₂, hc₂, hx₂⟩ := hx₂
  exact hr (hc₁.symm.trans (Subtype.ext (h𝒜.eq_of_mem c₁.2 c₂.2 hx₁ hx₂) ▸ hc₂))

private theorem iUnion_coarsenBucket {G : Graph α β} {𝒜 : Set (Set α)}
    (h𝒜 : G.IsVertexPartition 𝒜) {k : ℕ} (f : 𝒜 → Fin k) :
    (⋃ r : Fin k, coarsenBucket f r) = V(G) := by
  ext x; simp only [coarsenBucket, mem_iUnion]
  refine ⟨fun ⟨_, c, _, hx⟩ ↦ h𝒜.subset_vertexSet c.2 hx, fun hx ↦ ?_⟩
  obtain ⟨C, hC, hxC⟩ := h𝒜.exists_mem hx
  exact ⟨f ⟨C, hC⟩, ⟨C, hC⟩, rfl, hxC⟩

private theorem isVertexPartition_coarsenPartition {G : Graph α β} {𝒜 : Set (Set α)}
    (h𝒜 : G.IsVertexPartition 𝒜) {k : ℕ} (f : 𝒜 → Fin k) :
    G.IsVertexPartition (coarsenPartition f) := by
  have hdisj := pairwiseDisjoint_coarsenBucket h𝒜 f
  refine (Graph.isVertexPartition_def _ _).mpr ⟨?_, fun _ hB ↦ hB.1, ?_⟩
  · rintro B₁ ⟨_, r₁, rfl⟩ B₂ ⟨_, r₂, rfl⟩ hne
    exact hdisj fun hr ↦ hne (congrArg (coarsenBucket f) hr)
  · ext x
    rw [← iUnion_coarsenBucket h𝒜 f]
    simp only [coarsenPartition, mem_sUnion, mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨B, ⟨_, r, hEq⟩, hx⟩ ↦ ⟨r, hEq ▸ hx⟩,
      fun ⟨r, hxr⟩ ↦ ⟨coarsenBucket f r, ⟨⟨x, hxr⟩, r, rfl⟩, hxr⟩⟩

private theorem ncard_coarsenPartition_le {𝒜 : Set (Set α)} {k : ℕ} (f : 𝒜 → Fin k) :
    (coarsenPartition f).ncard ≤ k := by
  have hsub : coarsenPartition f ⊆ coarsenBucket f '' Set.univ := by
    rintro B ⟨_, r, rfl⟩; exact ⟨r, trivial, rfl⟩
  exact (ncard_le_ncard hsub (Set.finite_univ.image _)).trans
    ((Set.ncard_image_le Set.finite_univ).trans_eq (by simp))

private theorem modularityScore_coarsenPartition_eq_sum {G : Graph α β}
    (hE : E(G).Nonempty) {𝒜 : Set (Set α)} (h𝒜 : G.IsVertexPartition 𝒜) {k : ℕ}
    (f : 𝒜 → Fin k) :
    G.modularityScore (coarsenPartition f) =
      ∑ r : Fin k, ((G.innerEdges (coarsenBucket f r) : ℝ) / (G.edgeCount : ℝ) -
        ((G.volume (coarsenBucket f r) : ℝ) / (G.graphVolume : ℝ)) ^ 2) := by
  classical
  let g : Set α → ℝ := fun S ↦
    (G.innerEdges S : ℝ) / (G.edgeCount : ℝ) - ((G.volume S : ℝ) / (G.graphVolume : ℝ)) ^ 2
  let Rne : Finset (Fin k) := Finset.univ.filter fun r ↦ (coarsenBucket f r).Nonempty
  have himg : coarsenPartition f = coarsenBucket f '' (Rne : Set (Fin k)) := by
    ext B; simp only [coarsenPartition, Rne, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hB, r, hEq⟩ ↦ ⟨r, hEq ▸ hB, hEq.symm⟩,
      fun ⟨r, hr, hEq⟩ ↦ ⟨hEq ▸ hr, r, hEq.symm⟩⟩
  have hinj : Set.InjOn (coarsenBucket f) (Rne : Set (Fin k)) := fun r₁ hr₁ r₂ _ hEq ↦ by
    by_contra hne
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hr₁).2
    exact disjoint_left.mp (pairwiseDisjoint_coarsenBucket h𝒜 f hne) hx (hEq ▸ hx)
  rw [G.modularityScore_of_edgeSet_nonempty hE]
  change (∑ᶠ S ∈ coarsenPartition f, g S) = ∑ r : Fin k, g (coarsenBucket f r)
  rw [himg, finsum_mem_image hinj, finsum_mem_coe_finset]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
  have hempty : coarsenBucket f r = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp fun hne ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
  simp [g, hempty, zero_pow two_ne_zero]

private theorem sum_innerEdges_coarsenBucket_avg {G : Graph α β} [Finite E(G)]
    {𝒜 : Set (Set α)} (h𝒜 : G.IsVertexPartition 𝒜) [Fintype 𝒜] [DecidableEq 𝒜]
    {k : ℕ} (hk : 1 ≤ k) :
    k * (∑ f : 𝒜 → Fin k, ∑ r : Fin k, G.innerEdges (coarsenBucket f r)) =
      (k - 1) * Fintype.card (𝒜 → Fin k) * (∑ c : 𝒜, G.innerEdges c.1) +
        Fintype.card (𝒜 → Fin k) * G.edgeCount := by
  classical
  cases nonempty_fintype E(G)
  let o := Graph.Orientation.ofEdgeEnds G
  let partOf : V(G) → 𝒜 := fun v ↦
    ⟨(h𝒜.exists_mem v.2).choose, (h𝒜.exists_mem v.2).choose_spec.1⟩
  have hpart_mem : ∀ v : V(G), v.1 ∈ (partOf v).1 := fun v ↦ (h𝒜.exists_mem v.2).choose_spec.2
  have hmem_part_iff : ∀ (v : V(G)) (c : 𝒜), v.1 ∈ c.1 ↔ c = partOf v := fun v c ↦
    ⟨fun hvc ↦ Subtype.ext (h𝒜.eq_of_mem c.2 (partOf v).2 hvc (hpart_mem v)),
      fun hEq ↦ hEq ▸ hpart_mem v⟩
  have hmem_bucket_iff : ∀ (f : 𝒜 → Fin k) (r : Fin k) (v : V(G)),
      v.1 ∈ coarsenBucket f r ↔ f (partOf v) = r := fun f r v ↦ by
    simp only [coarsenBucket, mem_iUnion]
    exact ⟨fun ⟨c, hfc, hv⟩ ↦ ((hmem_part_iff v c).mp hv) ▸ hfc,
      fun hfr ↦ ⟨partOf v, hfr, hpart_mem v⟩⟩
  have hinduce_card : ∀ S : Set α, G.innerEdges S =
      (Finset.univ.filter fun e : E(G) ↦ (o.tail e).1 ∈ S ∧ (o.head e).1 ∈ S).card := fun S ↦ by
    rw [G.innerEdges_def, ← Set.ncard_coe_finset]
    calc
      E(G.induce S).ncard = (E(G.induce S) ∩ E(G)).ncard :=
        (congrArg Set.ncard (inter_eq_left.mpr (edgeSet_induce_subset_edgeSet G S))).symm
      _ = {e : E(G) | e.1 ∈ E(G.induce S)}.ncard :=
        (Set.ncard_subtype (· ∈ E(G)) E(G.induce S)).symm
      _ = (↑(Finset.univ.filter fun e : E(G) ↦ (o.tail e).1 ∈ S ∧ (o.head e).1 ∈ S) :
            Set E(G)).ncard := by
        congr 1; ext e
        simp only [Set.mem_ofPred_eq, Graph.edgeSet_induce, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine ⟨fun ⟨x, y, hxy, hxS, hyS⟩ ↦ ?_,
          fun ⟨ht, hh⟩ ↦ ⟨(o.tail e).1, (o.head e).1, o.isLink e, ht, hh⟩⟩
        rcases (o.isLink e).eq_and_eq_or_eq_and_eq hxy with ⟨ht, hh⟩ | ⟨ht, hh⟩
        exacts [⟨ht ▸ hxS, hh ▸ hyS⟩, ⟨ht ▸ hyS, hh ▸ hxS⟩]
  have hbucket_sum : ∀ f : 𝒜 → Fin k, ∑ r : Fin k, G.innerEdges (coarsenBucket f r) =
      ∑ e : E(G), if f (partOf (o.tail e)) = f (partOf (o.head e)) then 1 else 0 := fun f ↦ by
    simp_rw [hinduce_card, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [hmem_bucket_iff]
    split_ifs with hfeq
    · rw [Finset.sum_eq_single (f (partOf (o.tail e)))]
      · split_ifs with h12 <;> [rfl; exact (h12 ⟨rfl, hfeq.symm⟩).elim]
      · intro r _ hr; split_ifs with h12 <;> [exact (hr h12.1.symm).elim; rfl]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with hr <;> [exact (hfeq (hr.1.trans hr.2.symm)).elim; rfl]
  have hpart_sum : ∑ c : 𝒜, G.innerEdges c.1 =
      ∑ e : E(G), if partOf (o.tail e) = partOf (o.head e) then 1 else 0 := by
    simp_rw [hinduce_card, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [hmem_part_iff]
    split_ifs with hpeq
    · rw [Finset.sum_eq_single (partOf (o.tail e))]
      · split_ifs with h12 <;> [rfl; exact (h12 ⟨rfl, hpeq⟩).elim]
      · intro c _ hc; split_ifs with h12 <;> [exact (hc h12.1).elim; rfl]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun c _ ↦ ?_
      split_ifs with hc <;> [exact (hpeq (hc.1.symm.trans hc.2)).elim; rfl]
  simp_rw [hbucket_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [sum_ite_color_eq_mul hk]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpart_sum, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Set.fintypeCard_eq_ncard, ← G.edgeCount_def, mul_comm G.edgeCount]

private theorem volume_coarsenBucket_eq_sum {G : Graph α β} [Finite V(G)]
    {𝒜 : Set (Set α)} (h𝒜 : G.IsVertexPartition 𝒜) [Fintype 𝒜]
    {k : ℕ} (f : 𝒜 → Fin k) (r : Fin k) :
    G.volume (coarsenBucket f r) = ∑ c : 𝒜, if f c = r then G.volume c.1 else 0 := by
  classical
  let Cr : Finset 𝒜 := Finset.univ.filter fun c ↦ f c = r
  have hbucket : coarsenBucket f r = ⋃ c ∈ (Cr : Set 𝒜), c.1 := by ext x; simp [coarsenBucket, Cr]
  have hdisj : (Cr : Set 𝒜).PairwiseDisjoint Subtype.val := fun c₁ _ c₂ _ hne ↦
    h𝒜.pairwiseDisjoint c₁.2 c₂.2 fun hEq ↦ hne (Subtype.ext hEq)
  have hsub : coarsenBucket f r ⊆ V(G) :=
    (iUnion_coarsenBucket h𝒜 f) ▸ subset_iUnion (coarsenBucket f) r
  rw [G.volume_eq_finsum_of_subset hsub, hbucket,
    finsum_mem_biUnion hdisj Cr.finite_toSet
      (fun c _ ↦ (Set.toFinite V(G)).subset (h𝒜.subset_vertexSet c.2))]
  have hcongr : (∑ᶠ c ∈ (Cr : Set 𝒜), ∑ᶠ v ∈ c.1, G.degree v) =
      ∑ᶠ c ∈ (Cr : Set 𝒜), G.volume c.1 :=
    finsum_mem_congr rfl fun c _ ↦ (G.volume_eq_finsum_of_subset (h𝒜.subset_vertexSet c.2)).symm
  rw [hcongr, finsum_mem_coe_finset]
  simp only [Cr, Finset.sum_filter]

private theorem sum_sq_volume_coarsenBucket_avg {G : Graph α β} [Finite V(G)]
    {𝒜 : Set (Set α)} (h𝒜 : G.IsVertexPartition 𝒜) [Fintype 𝒜] [DecidableEq 𝒜]
    {k : ℕ} (hk : 1 ≤ k) :
    k * (∑ f : 𝒜 → Fin k, ∑ r : Fin k, (G.volume (coarsenBucket f r)) ^ 2) =
      (k - 1) * Fintype.card (𝒜 → Fin k) * (∑ c : 𝒜, (G.volume c.1) ^ 2) +
        Fintype.card (𝒜 → Fin k) * G.graphVolume ^ 2 := by
  have hsq : ∀ f : 𝒜 → Fin k, ∑ r : Fin k, (G.volume (coarsenBucket f r)) ^ 2 =
      ∑ c₁ : 𝒜, ∑ c₂ : 𝒜, G.volume c₁.1 * G.volume c₂.1 * (if f c₁ = f c₂ then 1 else 0) := by
    intro f
    simp_rw [volume_coarsenBucket_eq_sum h𝒜 f, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    split_ifs with hfeq
    · rw [mul_one, Finset.sum_eq_single (f c₁)]
      · split_ifs with h1 h2 <;>
          [rfl; exact (h2 hfeq.symm).elim; exact (h1 rfl).elim; exact (h1 rfl).elim]
      · intro r _ hr
        split_ifs with h1 h2 <;> [exact (hr h1.symm).elim; exact (hr h1.symm).elim; omega; omega]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [mul_zero]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with h1 h2 <;> [exact (hfeq (h1.trans h2.symm)).elim; omega; omega; omega]
  have htot : ∑ c : 𝒜, G.volume c.1 = G.graphVolume := by
    rw [← finsum_eq_sum_of_fintype, finsum_set_coe_eq_finsum_mem,
      G.finsum_volume_of_isVertexPartition h𝒜]
  simp_rw [hsq]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hinner : ∀ c₁ : 𝒜,
      k * (∑ x : 𝒜 → Fin k, ∑ c₂ : 𝒜,
          G.volume c₁.1 * G.volume c₂.1 * (if x c₁ = x c₂ then 1 else 0)) =
        ∑ c₂ : 𝒜, G.volume c₁.1 * G.volume c₂.1 *
          ((k - 1) * Fintype.card (𝒜 → Fin k) * (if c₁ = c₂ then 1 else 0) +
            Fintype.card (𝒜 → Fin k)) := fun c₁ ↦ by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm k _, mul_assoc, sum_ite_color_eq_mul hk c₁ c₂]
  simp_rw [hinner, mul_add, Finset.sum_add_distrib]
  congr 1
  · have hdiag : ∀ c₁ : 𝒜,
        ∑ c₂ : 𝒜, G.volume c₁.1 * G.volume c₂.1 *
            ((k - 1) * Fintype.card (𝒜 → Fin k) * (if c₁ = c₂ then 1 else 0)) =
          (k - 1) * Fintype.card (𝒜 → Fin k) * (G.volume c₁.1) ^ 2 := fun c₁ ↦ by
      rw [Finset.sum_eq_single c₁]
      · split_ifs with h <;> [ring; exact (h rfl).elim]
      · intro c₂ _ hc₂
        split_ifs with h <;> [exact (hc₂ h.symm).elim; omega]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [hdiag, ← Finset.mul_sum]
  · simp_rw [mul_comm _ (Fintype.card (𝒜 → Fin k)), ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_mul, ← sq, htot]

/-- **Dinh–Thai Coarsening Bound**: for any finite multigraph `G` with at least one edge and every
integer `k ≥ 2`,
`\mathrm{mod}(G) \le \frac{k}{k - 1} \sup_{|\mathcal{A}| \le k} \mathrm{mod}_{\mathcal{A}}(G)`. -/
theorem modularity_le_div_mul_sSup_ncard_le {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hE : E(G).Nonempty) {k : ℕ} (hk : 2 ≤ k) :
    G.modularity ≤
      ((k : ℝ) / ((k : ℝ) - 1)) *
        sSup (G.modularityScore '' {𝒜 | G.IsVertexPartition 𝒜 ∧ 𝒜.ncard ≤ k}) := by
  classical
  let Pk : Set (Set (Set α)) := {𝒜 | G.IsVertexPartition 𝒜 ∧ 𝒜.ncard ≤ k}
  have hPk_fin : Pk.Finite := G.finite_isVertexPartition.subset fun _ h ↦ h.1
  have hBdd : BddAbove (G.modularityScore '' Pk) := (hPk_fin.image _).bddAbove
  obtain ⟨𝒜, h𝒜, hmod_eq⟩ := G.exists_isVertexPartition_modularityScore_eq
  have _ : Fintype 𝒜 := h𝒜.finite.fintype
  have _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let N : ℕ := Fintype.card (𝒜 → Fin k)
  have hN_pos : 0 < N := Fintype.card_pos
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : 0 < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hM : (G.edgeCount : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.edgeCount_pos hE).ne'
  have hVol : (G.graphVolume : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.graphVolume_pos hE).ne'
  have hk1_nat : 1 ≤ k := by omega
  have havg_edges :
      (k : ℝ) * (∑ f : 𝒜 → Fin k, ∑ r : Fin k, (G.innerEdges (coarsenBucket f r) : ℝ)) =
        ((k : ℝ) - 1) * (N : ℝ) * (∑ c : 𝒜, (G.innerEdges c.1 : ℝ)) +
          (N : ℝ) * (G.edgeCount : ℝ) := by
    have hcast := congrArg (Nat.cast (R := ℝ)) (sum_innerEdges_coarsenBucket_avg h𝒜 hk1_nat)
    push_cast [Nat.cast_sub hk1_nat] at hcast
    exact hcast
  have havg_vol :
      (k : ℝ) * (∑ f : 𝒜 → Fin k, ∑ r : Fin k, ((G.volume (coarsenBucket f r) : ℝ)) ^ 2) =
        ((k : ℝ) - 1) * (N : ℝ) * (∑ c : 𝒜, ((G.volume c.1 : ℝ)) ^ 2) +
          (N : ℝ) * ((G.graphVolume : ℝ)) ^ 2 := by
    have hcast := congrArg (Nat.cast (R := ℝ)) (sum_sq_volume_coarsenBucket_avg h𝒜 hk1_nat)
    push_cast [Nat.cast_sub hk1_nat] at hcast
    exact hcast
  have hscore_𝒜 :
      G.modularityScore 𝒜 =
        (∑ c : 𝒜, (G.innerEdges c.1 : ℝ)) / (G.edgeCount : ℝ) -
          (∑ c : 𝒜, ((G.volume c.1 : ℝ)) ^ 2) / ((G.graphVolume : ℝ)) ^ 2 := by
    rw [G.modularityScore_of_edgeSet_nonempty hE, ← finsum_set_coe_eq_finsum_mem,
      finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, sum_div_eq]
    simp_rw [div_pow, sum_div_eq]
  have hsum_scores :
      (k : ℝ) * (∑ f : 𝒜 → Fin k, G.modularityScore (coarsenPartition f)) =
        ((k : ℝ) - 1) * (N : ℝ) * G.modularityScore 𝒜 := by
    simp_rw [modularityScore_coarsenPartition_eq_sum hE h𝒜, Finset.sum_sub_distrib,
      sum_div_eq, div_pow, sum_div_eq]
    rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc, havg_edges, havg_vol, hscore_𝒜]
    field_simp; ring
  have hupper : ∑ f : 𝒜 → Fin k, G.modularityScore (coarsenPartition f) ≤
      (N : ℝ) * sSup (G.modularityScore '' Pk) := by
    calc
      ∑ f : 𝒜 → Fin k, G.modularityScore (coarsenPartition f) ≤
          ∑ _ : 𝒜 → Fin k, sSup (G.modularityScore '' Pk) :=
        Finset.sum_le_sum fun f _ ↦ le_csSup hBdd
          (mem_image_of_mem _
            ⟨isVertexPartition_coarsenPartition h𝒜 f, ncard_coarsenPartition_le f⟩)
      _ = (N : ℝ) * sSup (G.modularityScore '' Pk) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmul_le : ((k : ℝ) - 1) * (N : ℝ) * G.modularityScore 𝒜 ≤
      (k : ℝ) * ((N : ℝ) * sSup (G.modularityScore '' Pk)) :=
    hsum_scores ▸ mul_le_mul_of_nonneg_left hupper hk_pos.le
  rw [← hmod_eq]
  have hdiv_le : (((k : ℝ) - 1) * (N : ℝ)) * G.modularityScore 𝒜 ≤
      (((k : ℝ) - 1) * (N : ℝ)) *
        (((k : ℝ) / ((k : ℝ) - 1)) * sSup (G.modularityScore '' Pk)) := by
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
    have hEq : (((k : ℝ) - 1) * (N : ℝ)) *
        (((k : ℝ) / ((k : ℝ) - 1)) * sSup (G.modularityScore '' Pk)) =
        (k : ℝ) * ((N : ℝ) * sSup (G.modularityScore '' Pk)) := by field_simp
    exact hEq ▸ hmul_le
  exact le_of_mul_le_mul_left hdiv_le (mul_pos hk1_pos (Nat.cast_pos.mpr hN_pos))

/-- Two-part special case (`k = 2`) of the Dinh–Thai coarsening bound:
`\mathrm{mod}(G) \le 2 \sup_{|\mathcal{A}| \le 2} \mathrm{mod}_{\mathcal{A}}(G)`. -/
theorem modularity_le_two_mul_sSup_ncard_le_two {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hE : E(G).Nonempty) :
    G.modularity ≤
      2 * sSup (G.modularityScore '' {𝒜 | G.IsVertexPartition 𝒜 ∧ 𝒜.ncard ≤ 2}) := by
  have h := modularity_le_div_mul_sSup_ncard_le hE (k := 2) (by decide)
  norm_num at h; exact h

/-- Subset-discrepancy upper bound on modularity:
`\mathrm{mod}(G) \le 4 \sup_{S \subseteq V(G)}
(e_G(S)/e(G) - \mathrm{vol}_G(S)^2/\mathrm{vol}(G)^2)`. -/
theorem modularity_le_four_mul_sSup {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hE : E(G).Nonempty) :
    G.modularity ≤
      4 * sSup ((fun S ↦ (G.innerEdges S : ℝ) / (G.edgeCount : ℝ) -
        (G.volume S : ℝ) ^ 2 / (G.graphVolume : ℝ) ^ 2) '' Set.powerset V(G)) := by
  let f : Set α → ℝ := fun S ↦
    (G.innerEdges S : ℝ) / (G.edgeCount : ℝ) - (G.volume S : ℝ) ^ 2 / (G.graphVolume : ℝ) ^ 2
  let Msup : ℝ := sSup (f '' Set.powerset V(G))
  have hBdd : BddAbove (f '' Set.powerset V(G)) :=
    (((Set.toFinite V(G)).powerset).image f).bddAbove
  have hMsup_nonneg : 0 ≤ Msup := by
    have hf0 : f ∅ = 0 := by simp [f, zero_pow two_ne_zero]
    exact hf0 ▸ le_csSup hBdd (mem_image_of_mem f (empty_subset V(G)))
  have hV : V(G).Nonempty := vertexSet_nonempty_of_edgeSet_nonempty hE
  have hP2_ne : (G.modularityScore '' {𝒜 | G.IsVertexPartition 𝒜 ∧ 𝒜.ncard ≤ 2}).Nonempty :=
    ⟨G.modularityScore {V(G)}, {V(G)},
      ⟨G.isVertexPartition_singleton hV, by rw [ncard_singleton]; decide⟩, rfl⟩
  have hsup2_le :
      sSup (G.modularityScore '' {𝒜 | G.IsVertexPartition 𝒜 ∧ 𝒜.ncard ≤ 2}) ≤ 2 * Msup := by
    refine csSup_le hP2_ne ?_
    rintro _ ⟨𝒜, ⟨h𝒜, hle2⟩, rfl⟩
    have hpos : 0 < 𝒜.ncard := h𝒜.ncard_pos hV
    have h1or2 : 𝒜.ncard = 1 ∨ 𝒜.ncard = 2 := by omega
    rcases h1or2 with h1 | h2
    · obtain ⟨S, rfl⟩ := Set.ncard_eq_one.mp h1
      have hSV : S = V(G) := by simpa using h𝒜.sUnion_eq
      rw [hSV, G.modularityScore_singleton_vertexSet]; linarith
    · obtain ⟨S₁, S₂, hne, rfl⟩ := Set.ncard_eq_two.mp h2
      have h1 : f S₁ ≤ Msup :=
        le_csSup hBdd (mem_image_of_mem f (h𝒜.subset_vertexSet (mem_insert S₁ {S₂})))
      have h2' : f S₂ ≤ Msup := le_csSup hBdd
        (mem_image_of_mem f (h𝒜.subset_vertexSet (mem_insert_of_mem S₁ (mem_singleton S₂))))
      rw [G.modularityScore_of_edgeSet_nonempty hE, finsum_mem_pair hne, div_pow, div_pow]
      change f S₁ + f S₂ ≤ 2 * Msup; linarith
  have h2 := modularity_le_two_mul_sSup_ncard_le_two hE
  linarith

/-- Subset-discrepancy upper bound on modularity with explicit `max 0` guard:
`\mathrm{mod}(G) \le \max\{0, 4 \sup_{S \subseteq V(G)}
(e_G(S)/e(G) - \mathrm{vol}_G(S)^2/\mathrm{vol}(G)^2)\}`. -/
theorem modularity_le_max_zero_four_mul_sSup {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hE : E(G).Nonempty) :
    G.modularity ≤
      max 0 (4 * sSup ((fun S ↦ (G.innerEdges S : ℝ) / (G.edgeCount : ℝ) -
        (G.volume S : ℝ) ^ 2 / (G.graphVolume : ℝ) ^ 2) '' Set.powerset V(G))) :=
  (modularity_le_four_mul_sSup hE).trans (le_max_right 0 _)

/-- Pointwise form of the subset-discrepancy upper bound: if every subset `S ⊆ V(G)` satisfies
`e_G(S)/e(G) - \mathrm{vol}_G(S)^2/\mathrm{vol}(G)^2 ≤ B`, then `G.modularity ≤ 4 * B`. -/
theorem modularity_le_four_mul_of_forall_subset {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {B : ℝ}
    (hB : ∀ S ⊆ V(G), (G.innerEdges S : ℝ) / (G.edgeCount : ℝ) -
      (G.volume S : ℝ) ^ 2 / (G.graphVolume : ℝ) ^ 2 ≤ B) :
    G.modularity ≤ 4 * B := by
  have hB0 : 0 ≤ B := by simpa [zero_pow two_ne_zero] using hB ∅ (empty_subset V(G))
  rcases E(G).eq_empty_or_nonempty with hE | hE
  · rw [G.modularity_of_edgeSet_eq_empty hE]; positivity
  · refine (modularity_le_four_mul_sSup hE).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine csSup_le ⟨0, ∅, empty_subset V(G), by simp [zero_pow two_ne_zero]⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    exact hB S hS

end DinhThai

/-! ### Deterministic Edge-Expansion Upper Bound on Modularity -/

section ExpansionBound

variable {α : Type u} {β : Type v}

/-- **Deterministic Expansion Upper Bound on Modularity**: if `G` is a finite multigraph on
`n ≥ 2` vertices with `e(G) = h n` (`h ≥ 1`) and minimum degree at least `h`, then
`\mathrm{mod}(G) \le 1 - \min\{\delta(G)/(2h), 1/16\}`. -/
theorem modularity_le_one_sub_min_edgeExpansion {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {h : ℕ} (hh : 1 ≤ h) (hV : 2 ≤ V(G).ncard) (hM : G.edgeCount = h * V(G).ncard)
    (hdeg : ∀ v ∈ V(G), h ≤ G.degree v) :
    G.modularity ≤ 1 - min (G.edgeExpansion / (2 * (h : ℝ))) (1 / 16) := by
  have hM_pos : 0 < G.edgeCount := hM ▸ Nat.mul_pos (by omega) (by omega)
  have hE : E(G).Nonempty := (Set.ncard_pos (Set.toFinite E(G))).mp (G.edgeCount_def ▸ hM_pos)
  obtain ⟨𝒜, h𝒜, hmod_eq⟩ := G.exists_isVertexPartition_modularityScore_eq
  have hfin : 𝒜.Finite := h𝒜.finite
  rw [← hmod_eq, G.modularityScore_eq_one_sub_cut_sub_sq hE h𝒜,
    finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hcut_nonneg :
      0 ≤ ∑ S ∈ hfin.toFinset, (G.edgesBetween S (V(G) \ S) : ℝ) / (2 * (G.edgeCount : ℝ)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsq_nonneg :
      0 ≤ ∑ S ∈ hfin.toFinset, ((G.volume S : ℝ) / (G.graphVolume : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hsmall : ∀ S ∈ 𝒜, 2 * S.ncard ≤ V(G).ncard
  · have hh_real : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_real : (0 : ℝ) < (V(G).ncard : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_real : 0 < 2 * (G.edgeCount : ℝ) := by positivity
    have hterm : ∀ S ∈ hfin.toFinset,
        G.edgeExpansion * (S.ncard : ℝ) / (2 * (G.edgeCount : ℝ)) ≤
          (G.edgesBetween S (V(G) \ S) : ℝ) / (2 * (G.edgeCount : ℝ)) := fun S hSm ↦ by
      have hS𝒜 : S ∈ 𝒜 := hfin.mem_toFinset.mp hSm
      have hSV : S ⊆ V(G) := h𝒜.subset_vertexSet hS𝒜
      have hS1 : 1 ≤ S.ncard :=
        (Set.ncard_pos ((Set.toFinite V(G)).subset hSV)).mpr (h𝒜.nonempty_of_mem hS𝒜)
      have hS1_real : 0 < (S.ncard : ℝ) := Nat.cast_pos.mpr (by omega)
      exact div_le_div_of_nonneg_right
        ((le_div_iff₀ hS1_real).mp (G.edgeExpansion_le_div hSV hS1 (hsmall S hS𝒜))) hM_real.le
    have hsum_ncard : ∑ S ∈ hfin.toFinset, (S.ncard : ℝ) = (V(G).ncard : ℝ) := by
      have hnat : ∑ S ∈ hfin.toFinset, S.ncard = V(G).ncard := by
        rw [← finsum_mem_eq_finite_toFinset_sum _ hfin, G.finsum_ncard_of_isVertexPartition h𝒜]
      exact_mod_cast hnat
    have hM_cast : (G.edgeCount : ℝ) = (h : ℝ) * (V(G).ncard : ℝ) := by exact_mod_cast hM
    have hcut_ge : G.edgeExpansion / (2 * (h : ℝ)) ≤
        ∑ S ∈ hfin.toFinset, (G.edgesBetween S (V(G) \ S) : ℝ) / (2 * (G.edgeCount : ℝ)) := by
      calc
        G.edgeExpansion / (2 * (h : ℝ)) =
            (G.edgeExpansion / (2 * ((h : ℝ) * (V(G).ncard : ℝ)))) * (V(G).ncard : ℝ) := by
          field_simp
        _ = (G.edgeExpansion / (2 * (G.edgeCount : ℝ))) *
              ∑ S ∈ hfin.toFinset, (S.ncard : ℝ) := by rw [← hM_cast, ← hsum_ncard]
        _ = ∑ S ∈ hfin.toFinset,
              G.edgeExpansion * (S.ncard : ℝ) / (2 * (G.edgeCount : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ ↦ by ring
        _ ≤ ∑ S ∈ hfin.toFinset,
              (G.edgesBetween S (V(G) \ S) : ℝ) / (2 * (G.edgeCount : ℝ)) :=
          Finset.sum_le_sum hterm
    have hmin_le := min_le_left (G.edgeExpansion / (2 * (h : ℝ))) (1 / 16)
    linarith
  · push Not at hsmall
    obtain ⟨S₀, hS₀, hlarge⟩ := hsmall
    have hSV₀ : S₀ ⊆ V(G) := h𝒜.subset_vertexSet hS₀
    have hS₀_fin : (S₀ ∩ V(G)).Finite := (Set.toFinite V(G)).subset inter_subset_right
    have hvol_ge : h * S₀.ncard ≤ G.volume S₀ := by
      rw [G.volume_eq_sum_toFinset hS₀_fin]
      calc
        h * S₀.ncard = ∑ _ ∈ hS₀_fin.toFinset, h := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm,
            ← Set.ncard_eq_toFinset_card _ hS₀_fin, inter_eq_self_of_subset_left hSV₀]
        _ ≤ ∑ v ∈ hS₀_fin.toFinset, G.degree v :=
          Finset.sum_le_sum fun v hv ↦ hdeg v ((hS₀_fin.mem_toFinset.mp hv).2)
    have hvol_gt : G.graphVolume < 4 * G.volume S₀ := by
      have h2vol : h * (2 * S₀.ncard) ≤ 2 * G.volume S₀ := by
        have hmul2 := Nat.mul_le_mul_left 2 hvol_ge; linarith
      have hmul : h * V(G).ncard < h * (2 * S₀.ncard) := Nat.mul_lt_mul_of_pos_left hlarge hh
      have hg : G.graphVolume = 2 * (h * V(G).ncard) := by
        rw [G.graphVolume_eq_two_mul_edgeCount, hM]
      omega
    have hg_pos : 0 < (G.graphVolume : ℝ) := Nat.cast_pos.mpr (G.graphVolume_pos hE)
    have hquarter : (1 : ℝ) / 4 < (G.volume S₀ : ℝ) / (G.graphVolume : ℝ) := by
      have hvol_gt_real : (G.graphVolume : ℝ) < 4 * (G.volume S₀ : ℝ) := by exact_mod_cast hvol_gt
      rw [div_lt_div_iff₀ (by norm_num) hg_pos]; linarith
    have hsixteen : (1 : ℝ) / 16 ≤ ((G.volume S₀ : ℝ) / (G.graphVolume : ℝ)) ^ 2 := by
      have hsq := sq_lt_sq' (by linarith) hquarter; linarith
    have hsq_ge :
        (1 : ℝ) / 16 ≤ ∑ S ∈ hfin.toFinset, ((G.volume S : ℝ) / (G.graphVolume : ℝ)) ^ 2 :=
      hsixteen.trans
        (Finset.single_le_sum (f := fun S ↦ ((G.volume S : ℝ) / (G.graphVolume : ℝ)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (hfin.mem_toFinset.mpr hS₀))
    have hmin_le := min_le_right (G.edgeExpansion / (2 * (h : ℝ))) (1 / 16)
    linarith

end ExpansionBound

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete witness on the two-vertex parallel-edge multigraph
`Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))` instantiating the Dinh–Thai two-part
coarsening bound and the subset-discrepancy upper bound. -/
theorem modularity_banana_coarsening_witness :
    let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))
    G.edgeCount = 2 ∧ G.graphVolume = 4 ∧ G.edgeExpansion = 2 ∧
      G.modularityScore {{0}, {1}} = -1 / 2 ∧ G.modularity = 0 ∧
      G.modularity ≤
        2 * sSup (G.modularityScore '' {𝒜 | G.IsVertexPartition 𝒜 ∧ 𝒜.ncard ≤ 2}) ∧
      G.modularity ≤
        4 * sSup ((fun S ↦ (G.innerEdges S : ℝ) / (G.edgeCount : ℝ) -
          (G.volume S : ℝ) ^ 2 / (G.graphVolume : ℝ) ^ 2) '' Set.powerset V(G)) := by
  dsimp only
  let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))
  obtain ⟨hedge, hvol, hexp, hscore, hmod⟩ := Graph.modularity_banana_fin_two
  have hE : E(G).Nonempty :=
    (Set.ncard_pos (Set.toFinite E(G))).mp (by rw [← G.edgeCount_def, hedge]; decide)
  exact ⟨hedge, hvol, hexp, hscore, hmod,
    modularity_le_two_mul_sSup_ncard_le_two hE, modularity_le_four_mul_sSup hE⟩

/-- Joint non-vacuity and nontriviality witness: there exists a multigraph `G` on `Fin 2` with
loops and parallel edges satisfying all hypotheses of `modularity_le_one_sub_min_edgeExpansion`
(`h = 4`, `|V(G)| = 2`, `e(G) = 8`, `∀ v ∈ V(G), 4 ≤ G.degree v`) with `G.edgeExpansion = 2`,
strictly positive modularity `G.modularity = 1 / 4`, and certified coarsening and expansion upper
bounds. -/
theorem exists_loop_multigraph_modularity_expansion_witness :
    ∃ G : Graph (Fin 2) (Fin 8),
      V(G).ncard = 2 ∧ G.edgeCount = 4 * V(G).ncard ∧ (∀ v ∈ V(G), 4 ≤ G.degree v) ∧
        G.edgeExpansion = 2 ∧ G.modularity = 1 / 4 ∧
        G.modularity ≤
          2 * sSup (G.modularityScore '' {𝒜 | G.IsVertexPartition 𝒜 ∧ 𝒜.ncard ≤ 2}) ∧
        G.modularity ≤ 1 - min (G.edgeExpansion / (2 * (4 : ℝ))) (1 / 16) := by
  obtain ⟨G, hV_card, hM_eq, hdeg_all, hexp, hmod⟩ :=
    Graph.exists_loop_multigraph_modularity_eq_quarter
  have hE : E(G).Nonempty := (Set.ncard_pos (Set.toFinite E(G))).mp
    (by rw [← G.edgeCount_def, hM_eq, hV_card]; decide)
  exact ⟨G, hV_card, hM_eq, hdeg_all, hexp, hmod,
    modularity_le_two_mul_sSup_ncard_le_two hE,
    modularity_le_one_sub_min_edgeExpansion (by decide) (by omega) hM_eq hdeg_all⟩

end Witnesses

end Papers.arxiv_2501_06771
