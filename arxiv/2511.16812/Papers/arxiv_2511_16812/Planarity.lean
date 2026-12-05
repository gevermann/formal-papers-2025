module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic
public import Papers.arxiv_2511_16812.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Planarity of Dependent Links and Unimodal Bar-Height Observations

Formalizes the structural graph-theoretic results of `arXiv:2511.16812`:

- **Lemma 1** (`dependentGraph_isPlaneOnePageEmbedding`,
  `dependentGraph_isOuterplanar`): the dependent-link subgraph forms a plane one-page book
  embedding for the given bar order (`IsPlaneOnePageEmbedding`, i.e., no two edges cross in the
  bar order) and is therefore outerplanar (`SimpleGraph.IsOuterplanar`, using
  `PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic`).
- **Observation 1** (`dependentGraph_isPaths_of_singleLocalMax`):
  when bar heights have a single local maximum, there are no NADLs and the dependent links form
  a collection of paths (acyclic with maximum degree at most 2).
- **Observation 2** (`nadlGraph_isAcyclic_of_singleLocalMin`):
  when bar heights have a single local minimum, the NADLs are one-sided at every bar and form a
  forest (`SimpleGraph.IsAcyclic`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2511_16812

/-! ### 1. Plane One-Page Book Embeddings and Outerplanarity -/

/-- A simple graph `H` on `Fin n` is a *plane one-page book embedding* for the given linear bar
order `0 < 1 < ... < n - 1` if no two edges cross: there do not exist `i < j < k < l` with
`H.Adj i k` and `H.Adj j l`. -/
@[expose] def IsPlaneOnePageEmbedding {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ¬ ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ H.Adj i k ∧ H.Adj j l

/-- Monotonicity of `IsPlaneOnePageEmbedding`: any subgraph of a plane one-page book embedding is
again a plane one-page book embedding. -/
lemma IsPlaneOnePageEmbedding.mono {n : ℕ} {H₁ H₂ : SimpleGraph (Fin n)}
    (hle : H₁ ≤ H₂) (h : IsPlaneOnePageEmbedding H₂) : IsPlaneOnePageEmbedding H₁ := by
  intro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  exact h ⟨i, j, k, l, hij, hjk, hkl, hle hik, hle hjl⟩

lemma IsPlaneOnePageEmbedding.not_adj_of_chord {n : ℕ} {H : SimpleGraph (Fin n)}
    (h : IsPlaneOnePageEmbedding H) {p q x y : Fin n}
    (hadj : H.Adj p q) (hx : x < p ∨ q < x) (hy : p < y ∧ y < q) : ¬ H.Adj x y := by
  intro hxy
  rcases hx with hxp | hqx
  · exact h ⟨x, p, y, q, hxp, hy.1, hy.2, hxy, hadj⟩
  · exact h ⟨p, y, q, x, hy.1, hy.2, hqx, hadj, hxy.symm⟩

/-- A walk from inside `(i, j)` to outside `[i, j]` avoiding `i` and `j` cannot exist in a
plane one-page book embedding containing chord `{i, j}`. -/
lemma not_walk_across_chord {n : ℕ} {H : SimpleGraph (Fin n)}
    (hnc : IsPlaneOnePageEmbedding H)
    {i j a b : Fin n} (hchord : H.Adj i j)
    (ha : i < a ∧ a < j) (hb : b < i ∨ j < b)
    (p : H.Walk a b) (hni : i ∉ p.support) (hnj : j ∉ p.support) : False := by
  induction p with
  | nil =>
    rcases hb with hbi | hjb
    · exact lt_asymm ha.1 hbi
    · exact lt_asymm ha.2 hjb
  | @cons x y z hxy rest ih =>
    have hy_mem : y ∈ (SimpleGraph.Walk.cons hxy rest).support := by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ rest.start_mem_support
    have hy_ne_i : y ≠ i := fun h => hni (h ▸ hy_mem)
    have hy_ne_j : y ≠ j := fun h => hnj (h ▸ hy_mem)
    by_cases hy : i < y ∧ y < j
    · exact ih hy hb
        (fun h => hni (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ h))
        (fun h => hnj (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ h))
    · have hy_out : y < i ∨ j < y := by
        rcases lt_trichotomy y i with h1 | rfl | h1
        · exact Or.inl h1
        · exact (hy_ne_i rfl).elim
        · rcases lt_trichotomy y j with h2 | rfl | h2
          · exact (hy ⟨h1, h2⟩).elim
          · exact (hy_ne_j rfl).elim
          · exact Or.inr h2
      exact hnc.not_adj_of_chord hchord hy_out ha hxy.symm

/-- Discrete Jordan separation: in a plane one-page book embedding, any walk from `a` to `c` and
any walk from `b` to `d` with `a < b < c < d` must share a vertex. -/
theorem walk_inter_of_isPlaneOnePageEmbedding {n : ℕ} {H : SimpleGraph (Fin n)}
    (hnc : IsPlaneOnePageEmbedding H) :
    ∀ (k : ℕ) {a b c d : Fin n}, a < b → b < c → c < d →
      ∀ (P : H.Walk a c) (Q : H.Walk b d), P.length + Q.length ≤ k →
      ∃ z, z ∈ P.support ∧ z ∈ Q.support := by
  intro k
  induction k with
  | zero =>
    intro a b c d hab hbc _ P Q hlen
    have hP0 : P.length = 0 := by omega
    cases P with
    | nil => exact (ne_of_lt (hab.trans hbc) rfl).elim
    | cons _ _ => simp at hP0
  | succ k ih =>
    intro a b c d hab hbc hcd P Q hlen
    cases P with
    | nil => exact (ne_of_lt (hab.trans hbc) rfl).elim
    | @cons _ x _ hax rest =>
      simp only [SimpleGraph.Walk.length_cons] at hlen
      rcases lt_trichotomy x b with hxb | rfl | hbx
      · obtain ⟨z, hzR, hzQ⟩ := ih hxb hbc hcd rest Q (by omega)
        exact ⟨z, List.mem_cons_of_mem _ hzR, hzQ⟩
      · exact ⟨x, by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ rest.start_mem_support, Q.start_mem_support⟩
      · rcases lt_trichotomy x d with hxd | rfl | hdx
        · by_cases haQ : a ∈ Q.support
          · exact ⟨a, by simp, haQ⟩
          · by_cases hxQ : x ∈ Q.support
            · exact ⟨x, by
                rw [SimpleGraph.Walk.support_cons]
                exact List.mem_cons_of_mem _ rest.start_mem_support, hxQ⟩
            · exact (not_walk_across_chord hnc hax ⟨hab, hbx⟩ (Or.inr hxd) Q haQ hxQ).elim
        · exact ⟨x, by
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ rest.start_mem_support, Q.end_mem_support⟩
        · obtain ⟨z, hzQ, hzR⟩ := ih hbc hcd hdx Q rest.reverse
            (by rw [SimpleGraph.Walk.length_reverse]; omega)
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hzR
          exact ⟨z, List.mem_cons_of_mem _ hzR, hzQ⟩

private lemma minorModel_pair_walk {n : ℕ} {W : Type*} {F : SimpleGraph W}
    {H : SimpleGraph (Fin n)} {B : W → Set (Fin n)} (hM : IsMinorModel F H B)
    {u v : W} (huv : F.Adj u v) {x y : Fin n} (hx : x ∈ B u) (hy : y ∈ B v) :
    ∃ P : H.Walk x y, ∀ z ∈ P.support, z ∈ B u ∨ z ∈ B v := by
  obtain ⟨x', hx', y', hy', hxy'⟩ := hM.2.2.2 huv
  obtain ⟨P₁⟩ := (hM.connected u) ⟨x, hx⟩ ⟨x', hx'⟩
  obtain ⟨P₂⟩ := (hM.connected v) ⟨y', hy'⟩ ⟨y, hy⟩
  let f₁ : H.induce (B u) →g H := (SimpleGraph.Embedding.induce (B u)).toHom
  let f₂ : H.induce (B v) →g H := (SimpleGraph.Embedding.induce (B v)).toHom
  have hP₁ : ∀ z ∈ (P₁.map f₁).support, z ∈ B u := by
    intro z hz
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    obtain ⟨⟨w, hw⟩, _, rfl⟩ := hz
    exact hw
  have hP₂ : ∀ z ∈ (P₂.map f₂).support, z ∈ B v := by
    intro z hz
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    obtain ⟨⟨w, hw⟩, _, rfl⟩ := hz
    exact hw
  let Q₁ : H.Walk x x' := P₁.map f₁
  let Q₂ : H.Walk y' y := P₂.map f₂
  refine ⟨Q₁.append (.cons hxy' Q₂), fun z hz => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff] at hz
  rcases hz with hz₁ | hz₂
  · exact Or.inl (hP₁ z hz₁)
  · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz₂
    rcases hz₂ with rfl | hz₂
    · exact Or.inl hx'
    · exact Or.inr (hP₂ z hz₂)

private lemma not_minorModel_alternating {n : ℕ} {W : Type*} {F : SimpleGraph W}
    {H : SimpleGraph (Fin n)} (hnc : IsPlaneOnePageEmbedding H)
    {B : W → Set (Fin n)} (hM : IsMinorModel F H B)
    {u₁ u₂ v₁ v₂ : W} (hu : F.Adj u₁ u₂) (hv : F.Adj v₁ v₂)
    (hd1 : u₁ ≠ v₁) (hd2 : u₁ ≠ v₂) (hd3 : u₂ ≠ v₁) (hd4 : u₂ ≠ v₂)
    {x₁ y₁ x₂ y₂ : Fin n} (hx₁ : x₁ ∈ B u₁) (hy₁ : y₁ ∈ B v₁)
    (hx₂ : x₂ ∈ B u₂) (hy₂ : y₂ ∈ B v₂)
    (h1 : x₁ < y₁) (h2 : y₁ < x₂) (h3 : x₂ < y₂) : False := by
  obtain ⟨P, hP⟩ := minorModel_pair_walk hM hu hx₁ hx₂
  obtain ⟨Q, hQ⟩ := minorModel_pair_walk hM hv hy₁ hy₂
  obtain ⟨z, hzP, hzQ⟩ := walk_inter_of_isPlaneOnePageEmbedding hnc _ h1 h2 h3 P Q le_rfl
  rcases hP z hzP with hzu | hzu <;> rcases hQ z hzQ with hzv | hzv
  · exact Set.disjoint_left.1 (hM.disjoint hd1) hzu hzv
  · exact Set.disjoint_left.1 (hM.disjoint hd2) hzu hzv
  · exact Set.disjoint_left.1 (hM.disjoint hd3) hzu hzv
  · exact Set.disjoint_left.1 (hM.disjoint hd4) hzu hzv

/-- Every plane one-page book embedding on `Fin n` is outerplanar (excludes `K₄` and `K_{2,3}`
minors). -/
theorem IsPlaneOnePageEmbedding.isOuterplanar {n : ℕ} {H : SimpleGraph (Fin n)}
    (hnc : IsPlaneOnePageEmbedding H) : H.IsOuterplanar := by
  rw [SimpleGraph.isOuterplanar_iff]
  constructor
  · -- Exclude `K₄` minor by sorting representatives of the 4 branch sets.
    rintro ⟨B, hM⟩
    choose r hr using fun i : Fin 4 => hM.nonempty i
    have hr_inj : Function.Injective r := by
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.1 (hM.disjoint hne) (hr i) (hij ▸ hr j)
    let e := Tuple.sort r
    have hmono : StrictMono (r ∘ e) := (Tuple.monotone_sort r).strictMono_of_injective
      (hr_inj.comp e.injective)
    have hadj02 : (completeGraph (Fin 4)).Adj (e 0) (e 2) :=
      fun h => by have := e.injective h; simp at this
    have hadj13 : (completeGraph (Fin 4)).Adj (e 1) (e 3) :=
      fun h => by have := e.injective h; simp at this
    exact not_minorModel_alternating hnc hM hadj02 hadj13
      (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (hr (e 0)) (hr (e 1)) (hr (e 2)) (hr (e 3))
      (hmono (by decide)) (hmono (by decide)) (hmono (by decide))
  · -- Exclude `K_{2,3}` minor by sorting the 2 left and 3 right branch-set representatives.
    rintro ⟨B, hM⟩
    choose l hl using fun i : Fin 2 => hM.nonempty (Sum.inl i)
    choose r hr using fun j : Fin 3 => hM.nonempty (Sum.inr j)
    have hl_inj : Function.Injective l := by
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.1 (hM.disjoint (Sum.inl_injective.ne hne)) (hl i) (hij ▸ hl j)
    have hr_inj : Function.Injective r := by
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.1 (hM.disjoint (Sum.inr_injective.ne hne)) (hr i) (hij ▸ hr j)
    have hlr_ne : ∀ i j, l i ≠ r j := fun i j h =>
      Set.disjoint_left.1 (hM.disjoint Sum.inl_ne_inr) (hl i) (h ▸ hr j)
    let el := Tuple.sort l
    let er := Tuple.sort r
    have hml : StrictMono (l ∘ el) := (Tuple.monotone_sort l).strictMono_of_injective
      (hl_inj.comp el.injective)
    have hmr : StrictMono (r ∘ er) := (Tuple.monotone_sort r).strictMono_of_injective
      (hr_inj.comp er.injective)
    set L0 := el 0; set L1 := el 1
    set R0 := er 0; set R1 := er 1; set R2 := er 2
    have hL : l L0 < l L1 := hml (by decide)
    have hR01 : r R0 < r R1 := hmr (by decide)
    have hR12 : r R1 < r R2 := hmr (by decide)
    have hLne : L0 ≠ L1 := el.injective.ne (by decide)
    have hR01ne : R0 ≠ R1 := er.injective.ne (by decide)
    have hR12ne : R1 ≠ R2 := er.injective.ne (by decide)
    have hR02ne : R0 ≠ R2 := er.injective.ne (by decide)
    have hadjLR : ∀ i j, (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl i) (Sum.inr j) :=
      fun _ _ => Or.inl ⟨rfl, rfl⟩
    have hadjRL : ∀ j i, (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inr j) (Sum.inl i) :=
      fun _ _ => Or.inr ⟨rfl, rfl⟩
    by_cases h1 : r R1 < l L0
    · exact not_minorModel_alternating hnc hM (hadjRL R0 L0) (hadjRL R1 L1)
        (Sum.inr_injective.ne hR01ne) Sum.inr_ne_inl Sum.inl_ne_inr
        (Sum.inl_injective.ne hLne) (hr R0) (hr R1) (hl L0) (hl L1) hR01 h1 hL
    · have h1' : l L0 < r R1 := lt_of_le_of_ne (le_of_not_gt h1) (hlr_ne L0 R1)
      by_cases h2 : l L1 < r R1
      · exact not_minorModel_alternating hnc hM (hadjLR L0 R1) (hadjLR L1 R2)
          (Sum.inl_injective.ne hLne) Sum.inl_ne_inr Sum.inr_ne_inl
          (Sum.inr_injective.ne hR12ne) (hl L0) (hl L1) (hr R1) (hr R2) hL h2 hR12
      · have h2' : r R1 < l L1 := lt_of_le_of_ne (le_of_not_gt h2) (hlr_ne L1 R1).symm
        by_cases h3 : l L0 < r R0
        · exact not_minorModel_alternating hnc hM (hadjLR L0 R1) (hadjRL R0 L1)
            Sum.inl_ne_inr (Sum.inl_injective.ne hLne)
            (Sum.inr_injective.ne hR01ne.symm) Sum.inr_ne_inl
            (hl L0) (hr R0) (hr R1) (hl L1) h3 hR01 h2'
        · have h3' : r R0 < l L0 := lt_of_le_of_ne (le_of_not_gt h3) (hlr_ne L0 R0).symm
          by_cases h4 : r R2 < l L1
          · exact not_minorModel_alternating hnc hM (hadjLR L0 R2) (hadjRL R1 L1)
              Sum.inl_ne_inr (Sum.inl_injective.ne hLne)
              (Sum.inr_injective.ne hR12ne.symm) Sum.inr_ne_inl
              (hl L0) (hr R1) (hr R2) (hl L1) h1' hR12 h4
          · have h4' : l L1 < r R2 := lt_of_le_of_ne (le_of_not_gt h4) (hlr_ne L1 R2)
            exact not_minorModel_alternating hnc hM (hadjRL R0 L1) (hadjLR L0 R2)
              Sum.inr_ne_inl (Sum.inr_injective.ne hR02ne)
              (Sum.inl_injective.ne hLne.symm) Sum.inl_ne_inr
              (hr R0) (hl L0) (hl L1) (hr R2) h3' hL h4'

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-! ### 2. Lemma 1: Non-Crossing and Outerplanar Dependent Links -/

/-- **Lemma 1 (`\label{obs:noDLcross}`, Part 1)**: The subgraph of dependent links is a plane
one-page book embedding for the given bar order `0 < 1 < ... < n - 1` (no two edges cross). -/
theorem dependentGraph_isPlaneOnePageEmbedding [DecidableRel G.graph.Adj] :
    IsPlaneOnePageEmbedding G.dependentGraph := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  have h1 : G.barHeight j < G.barHeight k :=
    (G.barHeight_lt_of_dependentGraph_adj (hij.trans hjk) hik hij hjk).2
  have h2 : G.barHeight k < G.barHeight j :=
    (G.barHeight_lt_of_dependentGraph_adj (hjk.trans hkl) hjl hjk hkl).1
  linarith

/-- **Lemma 1 (`\label{obs:noDLcross}`, Part 2)**: The subgraph of dependent links is
outerplanar. -/
theorem dependentGraph_isOuterplanar [DecidableRel G.graph.Adj] :
    G.dependentGraph.IsOuterplanar :=
  G.dependentGraph_isPlaneOnePageEmbedding.isOuterplanar

/-! ### 3. Observation 1: Single Local Maximum in Bar Height -/

/-- The bar heights have a *single local maximum* (unimodal): nondecreasing up to some peak
bar `m` and nonincreasing thereafter. -/
@[expose] def SingleLocalMax [DecidableRel G.graph.Adj] : Prop :=
  ∃ m : Fin n,
    (∀ i j : Fin n, i ≤ j → j ≤ m → G.barHeight i ≤ G.barHeight j) ∧
    (∀ i j : Fin n, m ≤ i → i ≤ j → G.barHeight j ≤ G.barHeight i)

/-- Unimodal bar heights are equivalent to having no strict interior valley. -/
theorem singleLocalMax_iff_no_valley [DecidableRel G.graph.Adj] [NeZero n] :
    G.SingleLocalMax ↔
      ∀ i x j : Fin n, i < x → x < j →
        min (G.barHeight i) (G.barHeight j) ≤ G.barHeight x := by
  constructor
  · rintro ⟨m, hinc, hdec⟩ i x j hix hxj
    by_cases hxm : x ≤ m
    · exact (min_le_left _ _).trans (hinc i x hix.le hxm)
    · exact (min_le_right _ _).trans (hdec x j (le_of_not_ge hxm) hxj.le)
  · intro hnoval
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ G.barHeight Finset.univ_nonempty
    refine ⟨m, ?_, ?_⟩
    · intro i j hij hjm
      by_contra hlt
      push Not at hlt
      have hij_lt : i < j := lt_of_le_of_ne hij (by rintro rfl; exact lt_irrefl _ hlt)
      have hjm_lt : j < m := lt_of_le_of_ne hjm (by
        rintro rfl
        have := hm i (Finset.mem_univ i)
        linarith)
      have hv := hnoval i j m hij_lt hjm_lt
      have him : G.barHeight i ≤ G.barHeight m := hm i (Finset.mem_univ i)
      have hmin : min (G.barHeight i) (G.barHeight m) = G.barHeight i := min_eq_left him
      linarith
    · intro i j hmi hij
      by_contra hlt
      push Not at hlt
      have hij_lt : i < j := lt_of_le_of_ne hij (by rintro rfl; exact lt_irrefl _ hlt)
      have hmi_lt : m < i := lt_of_le_of_ne hmi (by
        rintro rfl
        have := hm j (Finset.mem_univ j)
        linarith)
      have hv := hnoval m i j hmi_lt hij_lt
      have hjm : G.barHeight j ≤ G.barHeight m := hm j (Finset.mem_univ j)
      have hmin : min (G.barHeight m) (G.barHeight j) = G.barHeight j := min_eq_right hjm
      linarith

/-- With a single local maximum in height, there are no non-adjacent dependent links. -/
theorem nadlGraph_eq_bot_of_singleLocalMax [DecidableRel G.graph.Adj] (hmax : G.SingleLocalMax) :
    G.nadlGraph = ⊥ := by
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hnadl
  obtain ⟨hdep, hna⟩ := G.nadlGraph_adj_iff.1 hnadl
  obtain ⟨m, hinc, hdec⟩ := hmax
  have hcheck : ∀ a b : Fin n,
      a < b → ¬ (a.val + 1 = b.val) → G.dependentGraph.Adj a b → False := by
    intro a b hab hne hdb
    have hlt2 : a.val + 1 < b.val := by
      have : a.val < b.val := hab
      omega
    let x : Fin n := ⟨a.val + 1, lt_trans hlt2 b.isLt⟩
    have hax : a < x := Nat.lt_succ_self a.val
    have hxb : x < b := hlt2
    obtain ⟨h1, h2⟩ := G.barHeight_lt_of_dependentGraph_adj hab hdb hax hxb
    by_cases hxm : x ≤ m
    · have := hinc a x hax.le hxm
      linarith
    · have := hdec x b (le_of_not_ge hxm) hxb.le
      linarith
  rcases lt_trichotomy u v with hlt | heq | hgt
  · exact hcheck u v hlt (fun h => hna (Or.inl h)) hdep
  · exact G.dependentGraph.ne_of_adj hdep heq
  · exact hcheck v u hgt (fun h => hna (Or.inr h)) hdep.symm

/-- With a single local maximum in height, every dependent link is an adjacent dependent link. -/
theorem dependentGraph_eq_adlGraph_of_singleLocalMax [DecidableRel G.graph.Adj]
    (hmax : G.SingleLocalMax) : G.dependentGraph = G.adlGraph := by
  rw [← G.adlGraph_sup_nadlGraph, G.nadlGraph_eq_bot_of_singleLocalMax hmax, sup_bot_eq]

private lemma adlGraph_isAcyclic [DecidableRel G.graph.Adj] : G.adlGraph.IsAcyclic := by
  intro v p hp
  have hsupp_ne : p.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.2 p.start_mem_support⟩
  let w := p.support.toFinset.min' hsupp_ne
  have hw_mem : w ∈ p.support := List.mem_toFinset.1 (Finset.min'_mem _ hsupp_ne)
  have hw_le : ∀ x ∈ p.support, w ≤ x := fun x hx => Finset.min'_le _ x (List.mem_toFinset.2 hx)
  let q := p.rotate w hw_mem
  have hq_cyc : q.IsCycle := hp.rotate hw_mem
  have hq_le : ∀ x ∈ q.support, w ≤ x := fun x hx =>
    hw_le x ((p.mem_support_rotate_iff w hw_mem).1 hx)
  cases hq : q with
  | nil => exact hq_cyc.ne_nil hq
  | cons h1 rest =>
    rename_i u₁
    have hq_rev : q.reverse.IsCycle := hq_cyc.reverse
    cases hqr : q.reverse with
    | nil => exact hq_rev.ne_nil hqr
    | cons h2 rest' =>
      rename_i u₂
      have hu₁_ge : w ≤ u₁ := hq_le u₁ (by
        rw [hq, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ rest.start_mem_support)
      have hu₂_ge : w ≤ u₂ := hq_le u₂ (by
        have hmem : u₂ ∈ q.reverse.support := by
          rw [hqr, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ rest'.start_mem_support
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem)
      have hu₁_eq : u₁.val = w.val + 1 := by
        rcases (G.adlGraph_adj_iff.1 h1).2 with h | h
        · exact h.symm
        · have : w.val ≤ u₁.val := hu₁_ge
          omega
      have hu₂_eq : u₂.val = w.val + 1 := by
        rcases (G.adlGraph_adj_iff.1 h2).2 with h | h
        · exact h.symm
        · have : w.val ≤ u₂.val := hu₂_ge
          omega
      have hu_eq : u₁ = u₂ := Fin.ext (hu₁_eq.trans hu₂_eq.symm)
      have hedges : q.edges = s(w, u₁) :: rest.edges := by rw [hq]; rfl
      have hrev : q.edges.reverse = s(w, u₂) :: rest'.edges := by
        rw [← SimpleGraph.Walk.edges_reverse, hqr]; rfl
      have hrest_ne : rest.edges ≠ [] := by
        intro h
        have hlen := hq_cyc.three_le_length
        have hle := SimpleGraph.Walk.length_edges q
        rw [hedges, h] at hle
        simp at hle
        omega
      have hrev_app : rest.edges.reverse ++ [s(w, u₁)] = s(w, u₂) :: rest'.edges := by
        rw [← hrev, hedges, List.reverse_cons]
      have hmem_rest : s(w, u₂) ∈ rest.edges := by
        cases hrr : rest.edges.reverse with
        | nil => exact (hrest_ne (List.reverse_eq_nil_iff.1 hrr)).elim
        | cons a as =>
          rw [hrr, List.cons_append] at hrev_app
          have ha : a = s(w, u₂) := (List.cons.inj hrev_app).1
          rw [← List.mem_reverse, hrr, ha]
          exact List.mem_cons_self
      have hnd := hq_cyc.edges_nodup
      rw [hedges, List.nodup_cons] at hnd
      exact hnd.1 (hu_eq ▸ hmem_rest)

private lemma adlGraph_degree_le_two [DecidableRel G.graph.Adj]
    [DecidableRel G.adlGraph.Adj] (v : Fin n) : G.adlGraph.degree v ≤ 2 := by
  have hsub : G.adlGraph.neighborFinset v ⊆
      ({⟨v.val - 1, by omega⟩, ⟨min (v.val + 1) (n - 1), by omega⟩} : Finset (Fin n)) := by
    intro u hu
    have hadj : G.adlGraph.Adj v u := (G.adlGraph.mem_neighborFinset v u).1 hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases (G.adlGraph_adj_iff.1 hadj).2 with h | h
    · right
      ext
      have hu_lt : u.val < n := u.isLt
      dsimp only
      omega
    · left
      ext
      dsimp only
      omega
  calc
    G.adlGraph.degree v = (G.adlGraph.neighborFinset v).card :=
      (G.adlGraph.card_neighborFinset_eq_degree v).symm
    _ ≤ ({⟨v.val - 1, by omega⟩, ⟨min (v.val + 1) (n - 1), by omega⟩} : Finset (Fin n)).card :=
      Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- **Observation 1**: If the bars have a single local maximum in height,
the dependent links form a collection of paths (an acyclic graph with maximum degree at most 2). -/
theorem dependentGraph_isPaths_of_singleLocalMax [DecidableRel G.graph.Adj]
    (hmax : G.SingleLocalMax) :
    G.dependentGraph.IsAcyclic ∧ G.maxDepDegree ≤ 2 := by
  have heq : G.dependentGraph = G.adlGraph := G.dependentGraph_eq_adlGraph_of_singleLocalMax hmax
  refine ⟨heq ▸ G.adlGraph_isAcyclic, G.maxDepDegree_le_of_forall_depDegree_le fun v => ?_⟩
  let _ : DecidableRel G.adlGraph.Adj := Classical.decRel G.adlGraph.Adj
  have h2 := G.adlGraph_degree_le_two v
  rw [G.depDegree_eq_card_filter v]
  rw [← G.adlGraph.card_neighborFinset_eq_degree v] at h2
  convert h2 using 1
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborFinset, heq]

/-! ### 4. Observation 2: Single Local Minimum in Bar Height -/

/-- The bar heights have a *single local minimum* (V-shaped): nonincreasing up to some valley
bar `m` and nondecreasing thereafter. -/
@[expose] def SingleLocalMin [DecidableRel G.graph.Adj] : Prop :=
  ∃ m : Fin n,
    (∀ i j : Fin n, i ≤ j → j ≤ m → G.barHeight j ≤ G.barHeight i) ∧
    (∀ i j : Fin n, m ≤ i → i ≤ j → G.barHeight i ≤ G.barHeight j)

/-- Under a single local minimum at `m`, every NADL `{u, v}` with `u < v` straddles `m`
(`u < m < v`); hence at every bar, all NADLs are one-sided (all leftward or all rightward). -/
theorem nadl_straddles_min_of_singleLocalMin [DecidableRel G.graph.Adj]
    {m : Fin n}
    (hdec : ∀ i j : Fin n, i ≤ j → j ≤ m → G.barHeight j ≤ G.barHeight i)
    (hinc : ∀ i j : Fin n, m ≤ i → i ≤ j → G.barHeight i ≤ G.barHeight j)
    {u v : Fin n} (huv : u < v) (hnadl : G.nadlGraph.Adj u v) :
    u < m ∧ m < v := by
  obtain ⟨hdep, hna⟩ := G.nadlGraph_adj_iff.1 hnadl
  have hlt2 : u.val + 1 < v.val := by
    have : u.val < v.val := huv
    have hna' : u.val + 1 ≠ v.val := fun h => hna (Or.inl h)
    omega
  let x : Fin n := ⟨u.val + 1, lt_trans hlt2 v.isLt⟩
  have hux : u < x := Nat.lt_succ_self u.val
  have hxv : x < v := hlt2
  obtain ⟨hx_u, hx_v⟩ := G.barHeight_lt_of_dependentGraph_adj huv hdep hux hxv
  constructor
  · by_contra hge
    have hmu : m ≤ u := le_of_not_gt hge
    have := hinc u x hmu hux.le
    linarith
  · by_contra hge
    have hvm : v ≤ m := le_of_not_gt hge
    have := hdec x v hxv.le hvm
    linarith

/-- **Observation 2**: If the bars have a single local minimum in height,
the subgraph of non-adjacent dependent links is a forest (acyclic). -/
theorem nadlGraph_isAcyclic_of_singleLocalMin [DecidableRel G.graph.Adj]
    (hmin : G.SingleLocalMin) : G.nadlGraph.IsAcyclic := by
  obtain ⟨m, hdec, hinc⟩ := hmin
  intro v p hp
  have hsupp_ne : p.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.2 p.start_mem_support⟩
  let i := p.support.toFinset.min' hsupp_ne
  have hi_mem : i ∈ p.support := List.mem_toFinset.1 (Finset.min'_mem _ hsupp_ne)
  have hi_le : ∀ x ∈ p.support, i ≤ x := fun x hx => Finset.min'_le _ x (List.mem_toFinset.2 hx)
  let q := p.rotate i hi_mem
  have hq_cyc : q.IsCycle := hp.rotate hi_mem
  have hq_le : ∀ x ∈ q.support, i ≤ x := fun x hx =>
    hi_le x ((p.mem_support_rotate_iff i hi_mem).1 hx)
  cases hq : q with
  | nil => exact hq_cyc.ne_nil hq
  | cons h1 rest =>
    rename_i v₁
    have hrest_pos : 1 ≤ rest.length := by
      have := hq_cyc.three_le_length
      rw [hq, SimpleGraph.Walk.length_cons] at this
      omega
    let q' := q.reverse
    have hq'_cyc : q'.IsCycle := hq_cyc.reverse
    cases hqr : q' with
    | nil => exact hq'_cyc.ne_nil hqr
    | cons h2 rest' =>
      rename_i v₂
      have hv₁_gt : i < v₁ := lt_of_le_of_ne
        (hq_le v₁ (by
          rw [hq, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ rest.start_mem_support))
        (G.nadlGraph.ne_of_adj h1)
      have hv₂_gt : i < v₂ := lt_of_le_of_ne
        (hq_le v₂ (by
          have hmem : v₂ ∈ q'.support := by
            rw [hqr, SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ rest'.start_mem_support
          simpa [q', SimpleGraph.Walk.support_reverse] using hmem))
        (G.nadlGraph.ne_of_adj h2)
      have hmain : ∀ (c : G.nadlGraph.Walk i i), c.IsCycle →
          (∀ x ∈ c.support, i ≤ x) →
          ∀ (a b : Fin n) (hab : a < b) (hca : G.nadlGraph.Adj i a)
            (hcb : G.nadlGraph.Adj i b) (mid : G.nadlGraph.Walk a b),
            c = SimpleGraph.Walk.cons hca (mid.concat hcb.symm) → False := by
        intro c hc hc_le a b hab hca hcb mid hceq
        have hia : i < a := lt_of_le_of_ne
          (hc_le a (by
            rw [hceq, SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ (mid.concat hcb.symm).start_mem_support))
          (G.nadlGraph.ne_of_adj hca)
        have hma : m < a := (G.nadl_straddles_min_of_singleLocalMin hdec hinc hia hca).2
        cases hmid : mid with
        | nil => exact ne_of_lt hab rfl
        | @cons _ x _ hax mid' =>
          have hx_lt_a : x < a := by
            rcases lt_trichotomy x a with hlt | heq | hgt
            · exact hlt
            · exact (G.nadlGraph.ne_of_adj hax heq.symm).elim
            · exfalso
              have hax_m := (G.nadl_straddles_min_of_singleLocalMin hdec hinc hgt hax).1
              exact lt_asymm hma hax_m
          have hsupp : c.support = i :: (a :: (mid'.support ++ [i])) := by
            rw [hceq, hmid, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
              SimpleGraph.Walk.support_cons]
            rfl
          have htail_nd : (a :: (mid'.support ++ [i])).Nodup := by
            have := hc.support_nodup
            rw [hsupp, List.tail_cons] at this
            exact this
          have hi_not_mid' : i ∉ mid'.support := by
            rw [List.nodup_cons, List.nodup_append] at htail_nd
            intro hi'
            exact htail_nd.2.2.2 i hi' i (by simp) rfl
          have ha_not_mid' : a ∉ mid'.support := by
            rw [List.nodup_cons] at htail_nd
            intro ha'
            exact htail_nd.1 (List.mem_append_left _ ha')
          have hx_mem_c : x ∈ c.support := by
            rw [hsupp]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ mid'.start_mem_support))
          have hi_le_x : i ≤ x := hc_le x hx_mem_c
          have hx_ne_i : x ≠ i := fun h => hi_not_mid' (h ▸ mid'.start_mem_support)
          have hix : i < x := lt_of_le_of_ne hi_le_x hx_ne_i.symm
          let hwalk_dep : G.dependentGraph.Walk x b := mid'.mapLe G.nadlGraph_le_dependentGraph
          have hsupp_map : hwalk_dep.support = mid'.support := by
            simp [hwalk_dep, SimpleGraph.Walk.mapLe]
          exact not_walk_across_chord G.dependentGraph_isPlaneOnePageEmbedding
            (G.nadlGraph_adj_iff.1 hca).1
            ⟨hix, hx_lt_a⟩ (Or.inr hab) hwalk_dep
            (hsupp_map ▸ hi_not_mid') (hsupp_map ▸ ha_not_mid')
      have hsplit_rest : ∀ {a b : Fin n} (w : G.nadlGraph.Walk a b), 1 ≤ w.length →
          ∃ (u : Fin n) (hlast : G.nadlGraph.Adj u b) (mid : G.nadlGraph.Walk a u),
            w = mid.concat hlast := by
        intro a b w hw
        induction w with
        | nil => simp at hw
        | @cons x y z hxy t ih =>
          cases t with
          | nil => exact ⟨x, hxy, .nil, rfl⟩
          | @cons _ w' _ hyw t' =>
            obtain ⟨u, hlast, mid, hm⟩ := ih (by simp)
            exact ⟨u, hlast, .cons hxy mid, by rw [hm]; rfl⟩
      obtain ⟨u, hlast, mid, hrest_eq⟩ := hsplit_rest rest hrest_pos
      have hq_eq : q = SimpleGraph.Walk.cons h1 (mid.concat hlast) := by rw [hq, hrest_eq]
      have hu_eq_v₂ : u = v₂ := by
        have hq_rev_eq : q.reverse =
            SimpleGraph.Walk.cons hlast.symm (mid.reverse.concat h1.symm) := by
          rw [hq_eq, SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.reverse_concat]
          rfl
        have hget : q'.support[1]? = some v₂ := by
          rw [hqr, SimpleGraph.Walk.support_cons]
          cases rest' <;> rfl
        have hget' : q.reverse.support[1]? = some u := by
          rw [hq_rev_eq, SimpleGraph.Walk.support_cons]
          cases h : mid.reverse.concat h1.symm <;> rfl
        exact Option.some.inj (hget'.symm.trans hget)
      subst hu_eq_v₂
      have hv₁_ne_u : v₁ ≠ u := by
        intro heq
        subst heq
        have hnd := hq_cyc.edges_nodup
        have hedges : q.edges = s(i, v₁) :: (mid.edges ++ [s(v₁, i)]) := by
          rw [hq_eq, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat,
            List.concat_eq_append]
        rw [hedges, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_append_right _ (by simp [Sym2.eq_swap]))
      rcases lt_or_gt_of_ne hv₁_ne_u with hlt | hgt
      · exact hmain q hq_cyc hq_le v₁ u hlt h1 hlast.symm mid (by simpa using hq_eq)
      · have hq'_eq : q' = SimpleGraph.Walk.cons hlast.symm (mid.reverse.concat h1.symm) := by
          change q.reverse = _
          rw [hq_eq, SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.reverse_concat]
          rfl
        have hq'_le : ∀ x ∈ q'.support, i ≤ x := fun x hx =>
          hq_le x (by simpa [q', SimpleGraph.Walk.support_reverse] using hx)
        exact hmain q' hq'_cyc hq'_le u v₁ hgt hlast.symm h1 mid.reverse
          (by simpa using hq'_eq)

end LinkedBarChart

end Papers.arxiv_2511_16812
