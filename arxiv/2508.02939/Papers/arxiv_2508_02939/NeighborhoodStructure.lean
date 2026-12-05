module
/- Source paper attribution (adapted work):
   Adapted from: Rachel Galindo, Jessica McDonald, and Songling Shan,
   "Cliques and High Odd Holes in Graphs with Chromatic Number Equal to Maximum Degree",
   arXiv:2508.02939v2 (2025-08-13), https://arxiv.org/abs/2508.02939.
   Copyright (c) 2025 Rachel Galindo, Jessica McDonald, and Songling Shan; retained under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 disclaimer of warranties). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/
public import Papers.arxiv_2508_02939.Defs

import PaperLib.Combinatorics.SimpleGraph.Kempe.Defs
import PaperLib.Combinatorics.SimpleGraph.VertexCritical
import Papers.arxiv_2508_02939.KempeClaims

/-!
# Neighborhood Structure and Reduction to $\Delta(G) = 4$

Formalizes Claims 3–5 and the elimination of $\Delta(G) \ge 5$ from Section 2 (lines 123–175) of
Galindo, McDonald, and Shan, *Cliques and High Odd Holes in Graphs with Chromatic Number Equal to
Maximum Degree* (`arXiv:2508.02939v2`, `2025-08-13`):
- `exists_neighborFinset_partition_indep_clique` (Claim 3): neighborhood partition into a
  `2`-independent set `A` and a `(Δ - 2)`-clique `B` dominating `B` from `A`.
- `card_filter_adj_eq_maxDegree_sub_three` (Claim 4): every `a ∈ A` has `Δ - 3` neighbors in `B`.
- `exists_four_neighbors_induce_path`, `exists_induce_four_neighbors_iso_pathGraph_four` (Claim 5):
  four neighbors inducing `pathGraph 4`.
- `maxDegree_eq_four_of_no_clique_no_highOddHole`: elimination of `Δ ≥ 5`.

Every declaration is in `namespace Papers.«arxiv-2508.02939»` under standard Lean axioms.
-/

public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2508_02939

/-! ### 1. Private Kempe-Chain, Odd-Hole, and Partition Helpers -/

section Helpers

private lemma colorable_of_coloring_compl_singleton {W : Type*} {H : SimpleGraph W} {k : ℕ}
    {x : W} (φ : (H.induce ({x}ᶜ : Set W)).Coloring (Fin k)) (c₀ : Fin k)
    (havoid : ∀ (w : W) (hxw : H.Adj x w), φ ⟨w, hxw.ne'⟩ ≠ c₀) :
    H.Colorable k := by
  classical
  refine ⟨Coloring.mk (fun u ↦ if hu : u = x then c₀ else φ ⟨u, hu⟩) fun {a b} hab ↦ ?_⟩
  by_cases ha : a = x <;> by_cases hb : b = x <;> simp only [ha, hb, ↓reduceDIte]
  · exact absurd (ha.trans hb.symm) hab.ne
  · exact (havoid b (ha ▸ hab)).symm
  · exact havoid a (hb ▸ hab.symm)
  · exact φ.valid hab

private lemma cycleGraph_adj_lt_iff {n : ℕ} (hn : 4 ≤ n) {a b : Fin n} (hab : a.val < b.val) :
    (cycleGraph n).Adj a b ↔ b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val = n - 1) := by
  rw [cycleGraph_adj', Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hab),
    Fin.sub_val_of_le (Fin.le_def.mpr hab.le)]
  have ha := a.isLt; have hb := b.isLt; omega

private lemma hasOddHole_of_apex_path {W : Type*} {H : SimpleGraph W} {m : ℕ}
    (hm_odd : Odd m) (hm3 : 3 ≤ m) {x : W} {u : ℕ → W}
    (hne_x : ∀ i ≤ m, u i ≠ x)
    (hinj : ∀ {i j : ℕ}, i ≤ m → j ≤ m → u i = u j → i = j)
    (hstep : ∀ i < m, H.Adj (u i) (u (i + 1)))
    (hno_chord : ∀ {i j : ℕ}, i + 1 < j → j ≤ m → ¬ H.Adj (u i) (u j))
    (hx0 : H.Adj x (u 0)) (hxm : H.Adj x (u m))
    (hno_x : ∀ {i : ℕ}, 0 < i → i < m → ¬ H.Adj x (u i)) :
    H.HasOddHole := by
  obtain ⟨r_odd, hm_eq⟩ := hm_odd
  let g : Fin (m + 2) → W := fun a ↦ if a.val = 0 then x else u (a.val - 1)
  have hg_lt : ∀ {a b : Fin (m + 2)}, a.val < b.val →
      (H.Adj (g a) (g b) ↔ b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val = m + 1)) := by
    intro a b hab
    have ha_lt := a.isLt; have hb_lt := b.isLt; have hb0 : b.val ≠ 0 := by omega
    by_cases ha0 : a.val = 0
    · simp only [g, ha0, hb0, ↓reduceIte, zero_add, true_and]
      refine ⟨fun hadj ↦ by_contra fun hne ↦ hno_x (by omega) (by omega) hadj, ?_⟩
      rintro (hb1 | hbm)
      · rw [hb1]; exact hx0
      · rw [show b.val - 1 = m by omega]; exact hxm
    · simp only [g, ha0, hb0, ↓reduceIte, false_and, or_false]
      refine ⟨fun hadj ↦ by_contra fun hne ↦
        hno_chord (i := a.val - 1) (j := b.val - 1) (by omega) (by omega) hadj, fun hs ↦ ?_⟩
      rw [show b.val - 1 = (a.val - 1) + 1 by omega]; exact hstep _ (by omega)
  let emb : cycleGraph (m + 2) ↪g H :=
    { toFun := g
      inj' := fun a b heq ↦ by
        have ha_lt := a.isLt; have hb_lt := b.isLt
        by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0 <;>
          simp only [g, ha0, hb0, ↓reduceIte] at heq
        · exact Fin.ext (ha0.trans hb0.symm)
        · exact absurd heq.symm (hne_x _ (by omega))
        · exact absurd heq (hne_x _ (by omega))
        · exact Fin.ext (by have := hinj (by omega) (by omega) heq; omega)
      map_rel_iff' := fun {a b} ↦ by
        change H.Adj (g a) (g b) ↔ (cycleGraph (m + 2)).Adj a b
        rcases lt_trichotomy a.val b.val with hab | heq | hba
        · rw [hg_lt hab, cycleGraph_adj_lt_iff (by omega) hab]; omega
        · rw [Fin.ext heq]; simp
        · rw [adj_comm, (cycleGraph (m + 2)).adj_comm, hg_lt hba,
            cycleGraph_adj_lt_iff (by omega) hba]; omega }
  exact hasOddHole_iff.mpr ⟨m + 2, ⟨r_odd + 1, by omega⟩, by omega, ⟨emb⟩⟩

private lemma exists_adj_of_kempeComponent_inter
    {W : Type*} {H : SimpleGraph W} (hno_odd : ¬ H.HasOddHole)
    {x u : W} (hxu : H.Adj x u) {T : Set W} (hTx : ∀ t ∈ T, H.Adj x t)
    {α : Type*} (φ : (H.induce ({x}ᶜ : Set W)).Coloring α) {c₁ c₂ : α} (hc_ne : c₁ ≠ c₂)
    (hu_col : φ ⟨u, hxu.ne'⟩ = c₁)
    (hT_col : ∀ (t : W) (ht : t ∈ T), φ ⟨t, (hTx t ht).ne'⟩ = c₂)
    (huniq₁ : ∀ (w : W) (hxw : H.Adj x w), φ ⟨w, hxw.ne'⟩ = c₁ → w = u)
    (huniq₂ : ∀ (w : W) (hxw : H.Adj x w), φ ⟨w, hxw.ne'⟩ = c₂ → w ∈ T)
    (hkempe : ∃ (t : W) (ht : t ∈ T),
      (⟨t, (hTx t ht).ne'⟩ : ({x}ᶜ : Set W)) ∈ φ.kempeComponent c₁ c₂ ⟨u, hxu.ne'⟩) :
    ∃ t ∈ T, H.Adj u t := by
  classical
  let S_bi : Set ({x}ᶜ : Set W) := {z | φ z = c₁ ∨ φ z = c₂}
  let B := (H.induce ({x}ᶜ : Set W)).induce S_bi
  let u_B : S_bi := ⟨⟨u, hxu.ne'⟩, Or.inl hu_col⟩
  obtain ⟨t₀, ht₀, hmem₀⟩ := hkempe
  obtain ⟨_, hu_t₀, ⟨p₀⟩⟩ := Coloring.mem_kempeComponent_iff.mp hmem₀
  have hex : ∃ m : ℕ, ∃ (v : S_bi), v.1.1 ∈ T ∧ ∃ (p : B.Walk u_B v), p.length = m :=
    ⟨p₀.length, ⟨⟨t₀, (hTx t₀ ht₀).ne'⟩, hu_t₀⟩, ht₀, p₀, rfl⟩
  set m := Nat.find hex with hm_def
  obtain ⟨v_end, hv_end, p, hp_len⟩ := Nat.find_spec hex
  rw [← hm_def] at hp_len
  have hmin : ∀ (v : S_bi), v.1.1 ∈ T → ∀ (q : B.Walk u_B v), m ≤ q.length :=
    fun v hv q ↦ Nat.find_min' hex ⟨v, hv, q, rfl⟩
  have hcol_even : ∀ {a b : S_bi} (q : B.Walk a b), φ a.1 = φ b.1 ↔ Even q.length := fun q ↦ by
    induction q with
    | nil => simp
    | @cons a₁ a₂ b' hadj _ ih =>
      have hflip : φ a₁.1 = φ b'.1 ↔ φ a₂.1 ≠ φ b'.1 := by
        rcases a₁.2 with h1 | h1 <;> rcases a₂.2 with h2 | h2
        · exact absurd (h1.trans h2.symm) (φ.valid hadj)
        · rcases b'.2 with h3 | h3 <;> simp [h1, h2, h3, hc_ne, hc_ne.symm]
        · rcases b'.2 with h3 | h3 <;> simp [h1, h2, h3, hc_ne, hc_ne.symm]
        · exact absurd (h1.trans h2.symm) (φ.valid hadj)
      rw [Walk.length_cons, Nat.even_add_one, ← ih, hflip]
  have hv_end_col : φ v_end.1 = c₂ :=
    (Subtype.ext rfl : v_end.1 = ⟨v_end.1.1, (hTx v_end.1.1 hv_end).ne'⟩) ▸
      hT_col v_end.1.1 hv_end
  have hm_odd : Odd m := by
    rw [← Nat.not_even_iff_odd, ← hp_len, ← hcol_even p]
    change φ ⟨u, hxu.ne'⟩ ≠ φ v_end.1
    rw [hu_col, hv_end_col]
    exact hc_ne
  rcases eq_or_ne m 1 with hm1 | hm_ne1
  · have hp1 : p.length = 1 := hp_len.trans hm1
    rcases p with _ | ⟨hadj, _ | _⟩ <;> simp at hp1
    exact ⟨v_end.1.1, hv_end, hadj⟩
  · exfalso
    obtain ⟨r_odd, hm_eq⟩ := hm_odd
    have hlt : ∀ {i j : ℕ}, i < j → j ≤ m →
        (p.getVert i).1.1 = (p.getVert j).1.1 → False := fun {i j} hij hjm heq ↦
      have hle := hmin v_end hv_end ((p.take i).append
        ((p.drop j).copy (Subtype.ext (Subtype.ext heq)).symm rfl))
      by simp only [Walk.length_append, Walk.length_copy, Walk.take_length, Walk.drop_length,
        hp_len] at hle; omega
    have hget_inj : ∀ {i j : ℕ}, i ≤ m → j ≤ m →
        (p.getVert i).1.1 = (p.getVert j).1.1 → i = j := fun {i j} him hjm heq ↦ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (hlt hij hjm heq).elim
      · rfl
      · exact (hlt hji him heq.symm).elim
    refine hno_odd (hasOddHole_of_apex_path ⟨r_odd, hm_eq⟩ (by omega)
      (u := fun i ↦ (p.getVert i).1.1)
      (fun i _ ↦ Set.mem_compl_singleton_iff.mp (p.getVert i).1.2) hget_inj
      (fun i hi ↦ p.adj_getVert_succ (hp_len ▸ hi))
      (fun {i j} hij hjm hadj ↦
        have hle := hmin v_end hv_end
          (((p.take i).concat (show B.Adj _ _ from hadj)).append (p.drop j))
        by simp only [Walk.length_append, Walk.length_concat, Walk.take_length, Walk.drop_length,
          hp_len] at hle; omega)
      (by simpa [u_B] using hxu)
      (by rw [← hp_len, Walk.getVert_length]; exact hTx v_end.1.1 hv_end)
      (fun {i} hi0 him hadj ↦ by
        have hsub : (p.getVert i).1 = ⟨(p.getVert i).1.1, hadj.ne'⟩ := Subtype.ext rfl
        rcases (p.getVert i).2 with hc | hc <;> rw [hsub] at hc
        · have := hget_inj (by omega) (by omega)
            (show (p.getVert i).1.1 = (p.getVert 0).1.1 by simpa [u_B] using huniq₁ _ hadj hc)
          omega
        · have hle := hmin (p.getVert i) (huniq₂ _ hadj hc) (p.take i)
          rw [Walk.take_length, hp_len] at hle; omega))

private lemma exists_adj_mem_of_unique_color_on_neighbors
    {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (hncol : ¬ H.Colorable k) (hno_odd : ¬ H.HasOddHole)
    {x u : W} (hxu : H.Adj x u) {T : Set W} (hTx : ∀ t ∈ T, H.Adj x t)
    (φ : (H.induce ({x}ᶜ : Set W)).Coloring (Fin k))
    {c₁ c₂ : Fin k} (hc_ne : c₁ ≠ c₂)
    (hu_col : φ ⟨u, hxu.ne'⟩ = c₁)
    (hT_col : ∀ (t : W) (ht : t ∈ T), φ ⟨t, (hTx t ht).ne'⟩ = c₂)
    (huniq₁ : ∀ (w : W) (hxw : H.Adj x w), φ ⟨w, hxw.ne'⟩ = c₁ → w = u)
    (huniq₂ : ∀ (w : W) (hxw : H.Adj x w), φ ⟨w, hxw.ne'⟩ = c₂ → w ∈ T) :
    ∃ t ∈ T, H.Adj u t := by
  have hkempe : ∃ (t : W) (ht : t ∈ T),
      (⟨t, (hTx t ht).ne'⟩ : ({x}ᶜ : Set W)) ∈ φ.kempeComponent c₁ c₂ ⟨u, hxu.ne'⟩ := by
    by_contra hdisj; push Not at hdisj
    let u' : ({x}ᶜ : Set W) := ⟨u, hxu.ne'⟩
    refine hncol (colorable_of_coloring_compl_singleton (φ.kempeSwap c₁ c₂ u') c₁
      fun w hxw ↦ ?_)
    let w' : ({x}ᶜ : Set W) := ⟨w, hxw.ne'⟩
    by_cases hw : w' ∈ φ.kempeComponent c₁ c₂ u'
    · rcases φ.kempeComponent_subset_bicolor c₁ c₂ u' hw with h1 | h2
      · rw [φ.kempeSwap_apply_of_mem_left hw h1]; exact hc_ne.symm
      · exact (hdisj w (huniq₂ w hxw h2) hw).elim
    · rw [φ.kempeSwap_apply_of_notMem hw]
      intro h1
      exact ((Subtype.ext (huniq₁ w hxw h1) : w' = u') ▸ hw)
        (Coloring.mem_kempeComponent_self_iff.mpr (Or.inl hu_col))
  exact exists_adj_of_kempeComponent_inter hno_odd hxu hTx φ hc_ne hu_col hT_col huniq₁ huniq₂
    hkempe

end Helpers

/-! ### 2. Neighborhood Structure (Claims 3–5) and Elimination of $\Delta(G) \ge 5$ -/

section NeighborhoodAndDegreeFour

/-- For any vertex `v` in a connected finite simple graph `G` with
`G.chromaticNumber = G.maxDegree`, `4 ≤ G.maxDegree`, `G.CliqueFree G.maxDegree`, and
`¬ HasHighOddHole G`, `G.neighborSet v` partitions into disjoint finite sets `A` and `B` such that
`A` is an independent set of size `2`, `B` is a clique of size `G.maxDegree - 2`, and every vertex
in `B` is adjacent to at least one vertex in `A`. -/
theorem exists_neighborFinset_partition_indep_clique
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hchi : G.chromaticNumber = G.maxDegree) (hΔ : 4 ≤ G.maxDegree)
    (hcl : G.CliqueFree G.maxDegree) (hno_hole : ¬ HasHighOddHole G) (v : V) :
    ∃ A B : Finset V, Disjoint A B ∧ (A : Set V) ∪ (B : Set V) = G.neighborSet v ∧
      G.IsNIndepSet 2 A ∧ G.IsNClique (G.maxDegree - 2) B ∧
      ∀ b ∈ B, ∃ a ∈ A, G.Adj b a := by
  classical
  obtain ⟨hcrit, hreg⟩ :=
    isVertexCritical_and_isRegularOfDegree_of_no_clique_no_highOddHole hconn hchi hΔ hcl hno_hole
  have hno_odd : ¬ G.HasOddHole := fun hodd ↦ hno_hole <| by
    rw [hasOddHole_iff] at hodd; obtain ⟨n, hn_odd, hn, ⟨f⟩⟩ := hodd
    exact hasHighOddHole_iff.mpr ⟨n, hn_odd, hn, f, fun i ↦ hcrit.sub_one_le_degree (f i)⟩
  set k := G.maxDegree - 1
  have hsucc : k + 1 = G.maxDegree := by omega
  obtain ⟨hncol, hcol⟩ := isVertexCritical_succ_iff_colorable.mp (hsucc ▸ hcrit)
  obtain ⟨φ⟩ := hcol v
  let N := G.neighborFinset v
  have hN_card : N.card = k + 1 := by rw [card_neighborFinset_eq_degree, hreg v, hsucc]
  let F : Fin k → Finset V := fun c ↦ N.filter fun w ↦ ∃ hw : w ≠ v, φ ⟨w, hw⟩ = c
  have hF_disj : ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂) := fun c₁ c₂ hne ↦
    Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
      hne ((Finset.mem_filter.mp hw₁).2.2.symm.trans (Finset.mem_filter.mp hw₂).2.2)
  have hF_sum : ∑ c : Fin k, (F c).card = k + 1 := by
    have hbi : Finset.univ.biUnion F = N := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F, Finset.mem_filter]
      exact ⟨fun ⟨_, hwN, _⟩ ↦ hwN,
        fun hwN ↦ ⟨φ ⟨w, ((mem_neighborFinset G v w).mp hwN).ne'⟩, hwN, _, rfl⟩⟩
    rw [← Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦ hF_disj c₁ c₂ hne), hbi, hN_card]
  have hF_pos : ∀ c : Fin k, 1 ≤ (F c).card := fun c ↦ by
    by_contra h0
    refine hncol (colorable_of_coloring_compl_singleton φ c fun w hvw hcol_eq ↦ ?_)
    exact Finset.notMem_empty w ((Finset.card_eq_zero.mp (by omega) : F c = ∅) ▸
      Finset.mem_filter.mpr ⟨(mem_neighborFinset G v w).mpr hvw, hvw.ne', hcol_eq⟩)
  have hsum_sub : ∑ c : Fin k, ((F c).card - 1) = 1 := by
    have hconst : ∑ _c : Fin k, 1 = k := by simp
    have hadd : (∑ c : Fin k, ((F c).card - 1)) + ∑ _c : Fin k, 1 = k + 1 := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun c _ ↦ Nat.sub_add_cancel (hF_pos c)).trans hF_sum
    omega
  obtain ⟨c₀, _, hc₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ c : Fin k, ((F c).card - 1) ≠ 0)
  have hc₀_le : (F c₀).card - 1 ≤ 1 := hsum_sub ▸ Finset.single_le_sum
    (f := fun c ↦ (F c).card - 1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c₀)
  have hc₀_card : (F c₀).card = 2 := by have := hF_pos c₀; omega
  have hF_one : ∀ c : Fin k, c ≠ c₀ → (F c).card = 1 := fun c hc ↦ by
    have := Finset.add_le_sum (f := fun x ↦ (F x).card - 1) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ c) (Finset.mem_univ c₀) hc
    have := hF_pos c; omega
  let A : Finset V := F c₀; let B : Finset V := N \ F c₀
  have hAN : A ⊆ N := Finset.filter_subset _ _
  have hB_adj : ∀ {b : V}, b ∈ B → G.Adj v b :=
    fun hb ↦ (mem_neighborFinset G v _).mp (Finset.mem_sdiff.mp hb).1
  have hB_ne : ∀ {b : V}, b ∈ B → ∀ hb : b ≠ v, φ ⟨b, hb⟩ ≠ c₀ := fun hb hb_ne hcol ↦
    (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, hb_ne, hcol⟩)
  have huniq_B : ∀ {b : V} (hb : b ∈ B) (w : V) (hvw : G.Adj v w),
      φ ⟨w, hvw.ne'⟩ = φ ⟨b, (hB_adj hb).ne'⟩ → w = b := fun {b} hb w hvw hcol ↦
    Finset.card_le_one.mp (hF_one _ (hB_ne hb (hB_adj hb).ne')).le w
      (Finset.mem_filter.mpr ⟨(mem_neighborFinset G v w).mpr hvw, hvw.ne', hcol⟩) b
      (Finset.mem_filter.mpr ⟨(mem_neighborFinset G v b).mpr (hB_adj hb), (hB_adj hb).ne', rfl⟩)
  refine ⟨A, B, disjoint_sdiff_self_right,
    by rw [← Finset.coe_union, Finset.union_sdiff_of_subset hAN, coe_neighborFinset], ?_, ?_, ?_⟩
  · refine ⟨fun x hx y hy _ hxy ↦ ?_, hc₀_card⟩
    rcases Finset.mem_filter.mp hx with ⟨_, hxv, hxc⟩
    rcases Finset.mem_filter.mp hy with ⟨_, hyv, hyc⟩
    exact φ.valid (show (G.induce ({v}ᶜ : Set V)).Adj ⟨x, hxv⟩ ⟨y, hyv⟩ from hxy)
      (hxc.trans hyc.symm)
  · exact ⟨fun b₁ hb₁ b₂ hb₂ hb₁₂ ↦ adj_of_unique_colors_on_neighbors_of_isVertexCritical
      hno_hole hcrit (by omega) (hB_adj hb₁) (hB_adj hb₂) φ
      (fun heq ↦ hb₁₂ (huniq_B hb₂ b₁ (hB_adj hb₁) heq)) (huniq_B hb₁) (huniq_B hb₂),
      by rw [Finset.card_sdiff_of_subset hAN, hN_card, hc₀_card]; omega⟩
  · intro b hb
    obtain ⟨a, haA, hba⟩ := exists_adj_mem_of_unique_color_on_neighbors hncol hno_odd
      (hB_adj hb) (fun a ha ↦ (mem_neighborFinset G v a).mp (hAN ha)) φ
      (hB_ne hb (hB_adj hb).ne') rfl (fun a ha ↦ (Finset.mem_filter.mp ha).2.2) (huniq_B hb)
      (fun w hvw hwcol ↦ Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨(mem_neighborFinset G v w).mpr hvw, hvw.ne', hwcol⟩))
    exact ⟨a, Finset.mem_coe.mp haA, hba⟩

private lemma card_filter_adj_pos_and_le
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : 4 ≤ G.maxDegree) (hcl : G.CliqueFree G.maxDegree)
    {v : V} {A B : Finset V} (hdisj : Disjoint A B)
    (hunion : (A : Set V) ∪ (B : Set V) = G.neighborSet v)
    (hA : G.IsNIndepSet 2 A) (hB : G.IsNClique (G.maxDegree - 2) B)
    (hdom : ∀ b ∈ B, ∃ a ∈ A, G.Adj b a) {a : V} (ha : a ∈ A) :
    1 ≤ #{b ∈ B | G.Adj a b} ∧ #{b ∈ B | G.Adj a b} ≤ G.maxDegree - 3 := by
  classical
  have hunion_fin : A ∪ B = G.neighborFinset v :=
    Finset.coe_inj.mp (by rw [Finset.coe_union, hunion, coe_neighborFinset])
  have hBv : ∀ b ∈ B, G.Adj v b :=
    fun b hb ↦ (mem_neighborFinset G v b).mp (hunion_fin ▸ Finset.mem_union_right A hb)
  have hAv : ∀ x ∈ A, G.Adj v x :=
    fun x hx ↦ (mem_neighborFinset G v x).mp (hunion_fin ▸ Finset.mem_union_left B hx)
  have hle_sub3 : ∀ x ∈ A, #{b ∈ B | G.Adj x b} ≤ G.maxDegree - 3 := fun x hx ↦ by
    have hsub : {b ∈ B | G.Adj x b} ⊆ B := Finset.filter_subset _ _
    have hle : #{b ∈ B | G.Adj x b} ≤ G.maxDegree - 2 := hB.2 ▸ Finset.card_le_card hsub
    by_contra hgt
    have hxB : ∀ b ∈ B, G.Adj x b := fun b hb ↦ (Finset.mem_filter.mp
      ((Finset.eq_of_subset_of_card_le hsub (by rw [hB.2]; omega)) ▸ hb)).2
    refine hcl (insert v (insert x B)) ⟨?_, ?_⟩
    · rw [Finset.coe_insert, Finset.coe_insert, isClique_insert, isClique_insert]
      exact ⟨⟨hB.1, fun b hb _ ↦ hxB b hb⟩,
        fun w hw _ ↦ (Set.mem_insert_iff.mp hw).elim (fun h ↦ h ▸ hAv x hx) (hBv w)⟩
    · have hv_not : v ∉ insert x B := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨(hAv x hx).ne, fun hvB ↦ G.loopless.irrefl v (hBv v hvB)⟩
      rw [Finset.card_insert_of_notMem hv_not,
        Finset.card_insert_of_notMem (Finset.disjoint_left.mp hdisj hx), hB.2]; omega
  refine ⟨?_, hle_sub3 a ha⟩
  by_contra h0
  have hempty : {b ∈ B | G.Adj a b} = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨x₁, x₂, _, hA_pair⟩ := Finset.card_eq_two.mp hA.2
  obtain ⟨a', ha'A, hall⟩ : ∃ a' ∈ A, ∀ u ∈ A, u = a ∨ u = a' := by
    rcases Finset.mem_insert.mp (hA_pair ▸ ha) with rfl | ha₂
    · exact ⟨x₂, hA_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂),
        fun u hu ↦ (Finset.mem_insert.mp (hA_pair ▸ hu)).imp id Finset.mem_singleton.mp⟩
    · obtain rfl := Finset.mem_singleton.mp ha₂
      exact ⟨x₁, hA_pair ▸ Finset.mem_insert_self x₁ {a},
        fun u hu ↦ ((Finset.mem_insert.mp (hA_pair ▸ hu)).imp id Finset.mem_singleton.mp).symm⟩
  have hle' := hle_sub3 a' ha'A
  have hall_a' : {b ∈ B | G.Adj a' b} = B := Finset.filter_true_of_mem fun b hb ↦ by
    obtain ⟨u, huA, hbu⟩ := hdom b hb
    rcases hall u huA with rfl | rfl
    · exact absurd (hempty ▸ Finset.mem_filter.mpr ⟨hb, hbu.symm⟩) (Finset.notMem_empty b)
    · exact hbu.symm
  rw [hall_a', hB.2] at hle'; omega

/-- Under the standing hypotheses of `exists_neighborFinset_partition_indep_clique`, for any
partition `(A, B)` of `G.neighborSet v` into a `2`-independent set `A` and a
`(G.maxDegree - 2)`-clique `B` dominating `B` from `A`, every vertex `a ∈ A` has exactly
`G.maxDegree - 3` neighbors in `B`. -/
theorem card_filter_adj_eq_maxDegree_sub_three
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hchi : G.chromaticNumber = G.maxDegree) (hΔ : 4 ≤ G.maxDegree)
    (hcl : G.CliqueFree G.maxDegree) (hno_hole : ¬ HasHighOddHole G)
    {v : V} {A B : Finset V} (hdisj : Disjoint A B)
    (hunion : (A : Set V) ∪ (B : Set V) = G.neighborSet v)
    (hA : G.IsNIndepSet 2 A) (hB : G.IsNClique (G.maxDegree - 2) B)
    (hdom : ∀ b ∈ B, ∃ a ∈ A, G.Adj b a)
    {a : V} (ha : a ∈ A) :
    #{b ∈ B | G.Adj a b} = G.maxDegree - 3 := by
  classical
  obtain ⟨_, hreg⟩ :=
    isVertexCritical_and_isRegularOfDegree_of_no_clique_no_highOddHole hconn hchi hΔ hcl hno_hole
  obtain ⟨hpos_NaB, hle_NaB⟩ :=
    card_filter_adj_pos_and_le hΔ hcl hdisj hunion hA hB hdom ha
  have hunion_fin : A ∪ B = G.neighborFinset v :=
    Finset.coe_inj.mp (by rw [Finset.coe_union, hunion, coe_neighborFinset])
  have hBv : ∀ b ∈ B, G.Adj v b :=
    fun b hb ↦ (mem_neighborFinset G v b).mp (hunion_fin ▸ Finset.mem_union_right A hb)
  have hva : G.Adj v a :=
    (mem_neighborFinset G v a).mp (hunion_fin ▸ Finset.mem_union_left B ha)
  have hv_notB : v ∉ B := fun hvB ↦ G.loopless.irrefl v (hBv v hvB)
  obtain ⟨A_a, B_a, _, hunion_a_set, hA_a, hB_a, _⟩ :=
    exists_neighborFinset_partition_indep_clique hconn hchi hΔ hcl hno_hole a
  have hunion_a : A_a ∪ B_a = G.neighborFinset a :=
    Finset.coe_inj.mp (by rw [Finset.coe_union, hunion_a_set, coe_neighborFinset])
  have hBa_adj : ∀ u ∈ B_a, G.Adj a u :=
    fun u hu ↦ (mem_neighborFinset G a u).mp (hunion_a ▸ Finset.mem_union_right A_a hu)
  refine le_antisymm hle_NaB ?_
  by_cases hvBa : v ∈ B_a
  · have hsub : B_a.erase v ⊆ {b ∈ B | G.Adj a b} := fun u hu ↦ by
      obtain ⟨huv, huBa⟩ := Finset.mem_erase.mp hu
      have hau : G.Adj a u := hBa_adj u huBa
      exact Finset.mem_filter.mpr ⟨(Finset.mem_union.mp (hunion_fin ▸
        (mem_neighborFinset G v u).mpr (hB_a.1 hvBa huBa huv.symm))).resolve_left
        fun huA ↦ hA.1 ha huA hau.ne hau, hau⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hvBa, hB_a.2] at hc; omega
  · have hvAa : v ∈ A_a :=
      (Finset.mem_union.mp (hunion_a ▸ (mem_neighborFinset G a v).mpr hva.symm)).resolve_right hvBa
    obtain ⟨b₀, hb₀_mem⟩ := Finset.card_pos.mp hpos_NaB
    obtain ⟨hb₀B, hab₀⟩ := Finset.mem_filter.mp hb₀_mem
    have hb₀Ba : b₀ ∈ B_a :=
      (Finset.mem_union.mp (hunion_a ▸ (mem_neighborFinset G a b₀).mpr hab₀)).resolve_left
        fun hb₀Aa ↦ hA_a.1 hvAa hb₀Aa (hBv b₀ hb₀B).ne (hBv b₀ hb₀B)
    let K : Finset V := insert v (insert a (B.erase b₀))
    have hK_sub : K ⊆ G.neighborFinset b₀ := fun u hu ↦ (mem_neighborFinset G b₀ u).mpr <|
      (Finset.mem_insert.mp hu).elim (fun h ↦ h ▸ (hBv b₀ hb₀B).symm) fun hu₁ ↦
        (Finset.mem_insert.mp hu₁).elim (fun h ↦ h ▸ hab₀.symm) fun hu₂ ↦
          hB.1 hb₀B (Finset.mem_erase.mp hu₂).2 (Finset.mem_erase.mp hu₂).1.symm
    have hK_card : K.card = G.maxDegree - 1 := by
      have hv_not : v ∉ insert a (B.erase b₀) := by
        simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨hva.ne, fun _ ↦ hv_notB⟩
      rw [Finset.card_insert_of_notMem hv_not,
        Finset.card_insert_of_notMem (fun h ↦ Finset.disjoint_left.mp hdisj ha
          (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem hb₀B, hB.2]; omega
    have hR_card : (G.neighborFinset b₀ \ K).card = 1 := by
      rw [Finset.card_sdiff_of_subset hK_sub, card_neighborFinset_eq_degree, hreg b₀,
        hK_card]; omega
    have hdiff_le : (B_a \ B).card ≤ 1 := hR_card ▸ Finset.card_le_card fun u hu ↦ by
      obtain ⟨huBa, hu_notB⟩ := Finset.mem_sdiff.mp hu
      refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G b₀ u).mpr
        (hB_a.1 hb₀Ba huBa (fun h ↦ hu_notB (h.symm ▸ hb₀B))), ?_⟩
      simp only [K, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨fun h ↦ hvBa (h ▸ huBa), (hBa_adj u huBa).ne', fun _ ↦ hu_notB⟩
    have hsum_Ba := Finset.card_inter_add_card_sdiff B_a B
    have hinter_le := Finset.card_le_card (show B_a ∩ B ⊆ {b ∈ B | G.Adj a b} from fun u hu ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hu).2, hBa_adj u (Finset.mem_inter.mp hu).1⟩)
    rw [hB_a.2] at hsum_Ba; omega

private lemma exists_partition_with_unique_nonneighbors
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hchi : G.chromaticNumber = G.maxDegree) (hΔ : 4 ≤ G.maxDegree)
    (hcl : G.CliqueFree G.maxDegree) (hno_hole : ¬ HasHighOddHole G) (v : V) :
    ∃ (A B : Finset V) (a₁ b₁ b₂ a₂ : V),
      Disjoint A B ∧ A ∪ B = G.neighborFinset v ∧
      A = {a₁, a₂} ∧ a₁ ≠ a₂ ∧ ¬ G.Adj a₁ a₂ ∧ G.IsNClique (G.maxDegree - 2) B ∧
      b₁ ∈ B ∧ b₂ ∈ B ∧ b₁ ≠ b₂ ∧ #{b ∈ B | G.Adj a₁ b} = G.maxDegree - 3 ∧
      (∀ b ∈ B, ¬ G.Adj a₁ b ↔ b = b₂) ∧ (∀ b ∈ B, ¬ G.Adj a₂ b ↔ b = b₁) := by
  obtain ⟨A, B, hdisj, hunion, hA, hB, hdom⟩ :=
    exists_neighborFinset_partition_indep_clique hconn hchi hΔ hcl hno_hole v
  have hunion_fin : A ∪ B = G.neighborFinset v :=
    Finset.coe_inj.mp (by rw [Finset.coe_union, hunion, coe_neighborFinset])
  obtain ⟨a₁, a₂, ha₁₂, hA_eq⟩ := Finset.card_eq_two.mp hA.2
  have ha₁A : a₁ ∈ A := hA_eq ▸ Finset.mem_insert_self a₁ {a₂}
  have ha₂A : a₂ ∈ A := hA_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
  have hc₁ : #{b ∈ B | G.Adj a₁ b} = G.maxDegree - 3 :=
    card_filter_adj_eq_maxDegree_sub_three hconn hchi hΔ hcl hno_hole hdisj hunion hA hB hdom ha₁A
  have hc₂ : #{b ∈ B | G.Adj a₂ b} = G.maxDegree - 3 :=
    card_filter_adj_eq_maxDegree_sub_three hconn hchi hΔ hcl hno_hole hdisj hunion hA hB hdom ha₂A
  have hn₁ : #{b ∈ B | ¬ G.Adj a₁ b} = 1 := by
    have := B.card_filter_add_card_filter_not (G.Adj a₁); rw [hc₁, hB.2] at this; omega
  have hn₂ : #{b ∈ B | ¬ G.Adj a₂ b} = 1 := by
    have := B.card_filter_add_card_filter_not (G.Adj a₂); rw [hc₂, hB.2] at this; omega
  obtain ⟨b₂, hb₂_eq⟩ := Finset.card_eq_one.mp hn₁
  obtain ⟨b₁, hb₁_eq⟩ := Finset.card_eq_one.mp hn₂
  have hb₂B : b₂ ∈ B := (Finset.mem_filter.mp (hb₂_eq ▸ Finset.mem_singleton_self b₂)).1
  have hb₁B : b₁ ∈ B := (Finset.mem_filter.mp (hb₁_eq ▸ Finset.mem_singleton_self b₁)).1
  have hb₁_iff : ∀ b ∈ B, ¬ G.Adj a₁ b ↔ b = b₂ :=
    fun b hb ↦ by rw [← Finset.mem_singleton, ← hb₂_eq, Finset.mem_filter, and_iff_right hb]
  have hb₂_iff : ∀ b ∈ B, ¬ G.Adj a₂ b ↔ b = b₁ :=
    fun b hb ↦ by rw [← Finset.mem_singleton, ← hb₁_eq, Finset.mem_filter, and_iff_right hb]
  have hb₁₂ : b₁ ≠ b₂ := fun heq ↦ by
    obtain ⟨a, haA, hb₁a⟩ := hdom b₁ hb₁B
    rcases Finset.mem_insert.mp (hA_eq ▸ haA) with rfl | ha₂
    · exact (hb₁_iff b₁ hb₁B).mpr heq hb₁a.symm
    · exact (hb₂_iff b₁ hb₁B).mpr rfl (Finset.mem_singleton.mp ha₂ ▸ hb₁a.symm)
  exact ⟨A, B, a₁, b₁, b₂, a₂, hdisj, hunion_fin, hA_eq, ha₁₂, hA.1 ha₁A ha₂A ha₁₂, hB, hb₁B,
    hb₂B, hb₁₂, hc₁, hb₁_iff, hb₂_iff⟩

/-- In a connected finite simple graph `G` with `G.chromaticNumber = G.maxDegree`,
`4 ≤ G.maxDegree`, `G.CliqueFree G.maxDegree`, and `¬ HasHighOddHole G`, every vertex `v` has four
distinct neighbors `a₁, b₁, b₂, a₂` whose induced edges form the path `(a₁, b₁, b₂, a₂)`. -/
theorem exists_four_neighbors_induce_path
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hchi : G.chromaticNumber = G.maxDegree) (hΔ : 4 ≤ G.maxDegree)
    (hcl : G.CliqueFree G.maxDegree) (hno_hole : ¬ HasHighOddHole G) (v : V) :
    ∃ a₁ b₁ b₂ a₂ : V,
      a₁ ∈ G.neighborFinset v ∧ b₁ ∈ G.neighborFinset v ∧
      b₂ ∈ G.neighborFinset v ∧ a₂ ∈ G.neighborFinset v ∧
      a₁ ≠ b₁ ∧ a₁ ≠ b₂ ∧ a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₂ ≠ a₂ ∧
      G.Adj a₁ b₁ ∧ G.Adj b₁ b₂ ∧ G.Adj b₂ a₂ ∧
      ¬ G.Adj a₁ a₂ ∧ ¬ G.Adj a₁ b₂ ∧ ¬ G.Adj b₁ a₂ := by
  classical
  obtain ⟨A, B, a₁, b₁, b₂, a₂, hdisj, hunion, hA_eq, ha₁₂, hna₁a₂, hB, hb₁B, hb₂B, hb₁₂, _,
    hb₁_iff, hb₂_iff⟩ :=
    exists_partition_with_unique_nonneighbors hconn hchi hΔ hcl hno_hole v
  have ha₁A : a₁ ∈ A := hA_eq ▸ Finset.mem_insert_self a₁ {a₂}
  have ha₂A : a₂ ∈ A := hA_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
  refine ⟨a₁, b₁, b₂, a₂,
    hunion ▸ Finset.mem_union_left B ha₁A, hunion ▸ Finset.mem_union_right A hb₁B,
    hunion ▸ Finset.mem_union_right A hb₂B, hunion ▸ Finset.mem_union_left B ha₂A,
    fun h ↦ Finset.disjoint_left.mp hdisj ha₁A (h ▸ hb₁B),
    fun h ↦ Finset.disjoint_left.mp hdisj ha₁A (h ▸ hb₂B), ha₁₂, hb₁₂,
    fun h ↦ Finset.disjoint_left.mp hdisj ha₂A (h.symm ▸ hb₁B),
    fun h ↦ Finset.disjoint_left.mp hdisj ha₂A (h.symm ▸ hb₂B),
    by_contra fun hn ↦ hb₁₂ ((hb₁_iff b₁ hb₁B).mp hn), hB.1 hb₁B hb₂B hb₁₂,
    (by_contra fun hn ↦ hb₁₂.symm ((hb₂_iff b₂ hb₂B).mp hn)).symm,
    hna₁a₂, (hb₁_iff b₂ hb₂B).mpr rfl, fun h ↦ (hb₂_iff b₁ hb₁B).mpr rfl h.symm⟩

/-- Bundled graph-isomorphism formulation of `exists_four_neighbors_induce_path`: every vertex `v`
has a subset `S ⊆ G.neighborSet v` whose induced subgraph is isomorphic to `pathGraph 4`. -/
theorem exists_induce_four_neighbors_iso_pathGraph_four
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hchi : G.chromaticNumber = G.maxDegree) (hΔ : 4 ≤ G.maxDegree)
    (hcl : G.CliqueFree G.maxDegree) (hno_hole : ¬ HasHighOddHole G) (v : V) :
    ∃ S : Set V, S ⊆ G.neighborSet v ∧ Nonempty (G.induce S ≃g pathGraph 4) := by
  classical
  obtain ⟨a₁, b₁, b₂, a₂, ha₁, hb₁, hb₂, ha₂,
    ha₁b₁_ne, ha₁b₂_ne, ha₁a₂_ne, hb₁b₂_ne, hb₁a₂_ne, hb₂a₂_ne,
    ha₁b₁, hb₁b₂, hb₂a₂, hna₁a₂, hna₁b₂, hnb₁a₂⟩ :=
    exists_four_neighbors_induce_path hconn hchi hΔ hcl hno_hole v
  let S : Set V := {a₁, b₁, b₂, a₂}
  have hS_sub : S ⊆ G.neighborSet v := by
    rintro u (rfl | rfl | rfl | rfl) <;> exact (mem_neighborFinset G v _).mp (by assumption)
  let f : Fin 4 → S
    | 0 => ⟨a₁, Or.inl rfl⟩
    | 1 => ⟨b₁, Or.inr (Or.inl rfl)⟩
    | 2 => ⟨b₂, Or.inr (Or.inr (Or.inl rfl))⟩
    | 3 => ⟨a₂, Or.inr (Or.inr (Or.inr rfl))⟩
  have hb₁a₁ := ha₁b₁.symm; have hb₂b₁ := hb₁b₂.symm; have ha₂b₂ := hb₂a₂.symm
  have hna₂a₁ : ¬ G.Adj a₂ a₁ := fun h ↦ hna₁a₂ h.symm
  have hnb₂a₁ : ¬ G.Adj b₂ a₁ := fun h ↦ hna₁b₂ h.symm
  have hna₂b₁ : ¬ G.Adj a₂ b₁ := fun h ↦ hnb₁a₂ h.symm
  let iso : pathGraph 4 ≃g G.induce S :=
    { toFun := f
      invFun := fun u ↦
        if u.1 = a₁ then 0 else if u.1 = b₁ then 1 else if u.1 = b₂ then 2 else 3
      left_inv := fun i ↦ by
        fin_cases i <;> simp [f, ha₁b₁_ne.symm, ha₁b₂_ne.symm, ha₁a₂_ne.symm,
          hb₁b₂_ne.symm, hb₁a₂_ne.symm, hb₂a₂_ne.symm]
      right_inv := fun ⟨u, hu⟩ ↦ by
        rcases hu with rfl | rfl | rfl | rfl <;>
          simp [f, ha₁b₁_ne.symm, ha₁b₂_ne.symm, ha₁a₂_ne.symm,
            hb₁b₂_ne.symm, hb₁a₂_ne.symm, hb₂a₂_ne.symm]
      map_rel_iff' := fun {i j} ↦ by
        change G.Adj (f i).1 (f j).1 ↔ (pathGraph 4).Adj i j
        fin_cases i <;> fin_cases j <;>
          simp [f, pathGraph_adj, ha₁b₁, hb₁b₂, hb₂a₂, hb₁a₁, hb₂b₁, ha₂b₂,
            hna₁a₂, hna₁b₂, hnb₁a₂, hna₂a₁, hnb₂a₁, hna₂b₁] }
  exact ⟨S, hS_sub, ⟨iso.symm⟩⟩

/-- Every connected finite simple graph `G` satisfying `G.chromaticNumber = G.maxDegree`,
`4 ≤ G.maxDegree`, `G.CliqueFree G.maxDegree`, and `¬ HasHighOddHole G` has `G.maxDegree = 4`. -/
theorem maxDegree_eq_four_of_no_clique_no_highOddHole
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hchi : G.chromaticNumber = G.maxDegree) (hΔ : 4 ≤ G.maxDegree)
    (hcl : G.CliqueFree G.maxDegree) (hno_hole : ¬ HasHighOddHole G) :
    G.maxDegree = 4 := by
  classical
  by_contra hne4
  obtain ⟨_, hreg⟩ :=
    isVertexCritical_and_isRegularOfDegree_of_no_clique_no_highOddHole hconn hchi hΔ hcl hno_hole
  obtain ⟨v⟩ := hconn.nonempty
  obtain ⟨A, B, a₁, b₁, b₂, a₂, _, hunion, hA_eq, _, hna₁a₂, hB, hb₁B, hb₂B, hb₁₂, hc₁,
    hb₁_iff, hb₂_iff⟩ :=
    exists_partition_with_unique_nonneighbors hconn hchi hΔ hcl hno_hole v
  obtain ⟨z, hzB, hz_not_pair⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({b₁, b₂} : Finset V).card < B.card by rw [Finset.card_pair hb₁₂, hB.2]; omega)
  have ha₁z : G.Adj a₁ z := by_contra fun hn ↦
    hz_not_pair (((hb₁_iff z hzB).mp hn) ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have ha₂z : G.Adj a₂ z := by_contra fun hn ↦
    hz_not_pair (((hb₂_iff z hzB).mp hn) ▸ Finset.mem_insert_self _ {b₂})
  have hz_nbr_v : z ∈ G.neighborFinset v := hunion ▸ Finset.mem_union_right A hzB
  have hvz : G.Adj v z := (mem_neighborFinset G v z).mp hz_nbr_v
  let M : Finset V := insert v (G.neighborFinset v)
  have hz_sub_M : G.neighborFinset z ⊆ M := by
    have hz_cand : insert v ((G.neighborFinset v).erase z) ⊆ G.neighborFinset z := by
      intro u hu; rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hvz.symm
      · obtain ⟨huz, hu_nbr⟩ := Finset.mem_erase.mp hu'
        rcases Finset.mem_union.mp (hunion.symm ▸ hu_nbr) with huA | huB
        · rcases Finset.mem_insert.mp (hA_eq ▸ huA) with h₁ | h₂
          · exact h₁ ▸ ha₁z.symm
          · exact Finset.mem_singleton.mp h₂ ▸ ha₂z.symm
        · exact hB.1 hzB huB huz.symm
    have hz_eq : G.neighborFinset z = insert v ((G.neighborFinset v).erase z) := by
      refine (Finset.eq_of_subset_of_card_le hz_cand ?_).symm
      rw [Finset.card_insert_of_notMem
        (fun h ↦ notMem_neighborFinset_self G v (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hz_nbr_v, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, hreg v, hreg z]; omega
    exact hz_eq ▸ Finset.insert_subset_insert v (Finset.erase_subset z _)
  have ha₁A : a₁ ∈ A := hA_eq ▸ Finset.mem_insert_self a₁ {a₂}
  have hva₁ : G.Adj v a₁ := (mem_neighborFinset G v a₁).mp (hunion ▸ Finset.mem_union_left B ha₁A)
  have ha₁_inter_M : G.neighborFinset a₁ ∩ M = insert v {b ∈ B | G.Adj a₁ b} := by
    ext u; simp only [Finset.mem_inter, mem_neighborFinset, M, Finset.mem_insert, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨ha₁u, rfl | hvu⟩
      · exact Or.inl rfl
      · right
        rcases Finset.mem_union.mp (hunion.symm ▸ (mem_neighborFinset G v u).mpr hvu) with huA | huB
        · rcases Finset.mem_insert.mp (hA_eq ▸ huA) with h₁ | h₂
          · exact absurd (h₁ ▸ ha₁u) (G.loopless.irrefl a₁)
          · exact absurd (Finset.mem_singleton.mp h₂ ▸ ha₁u) hna₁a₂
        · exact ⟨huB, ha₁u⟩
    · rintro (rfl | ⟨huB, ha₁u⟩)
      · exact ⟨hva₁.symm, Or.inl rfl⟩
      · exact ⟨ha₁u, Or.inr ((mem_neighborFinset G v u).mp (hunion ▸ Finset.mem_union_right A huB))⟩
  have hout_card : (G.neighborFinset a₁ \ M).card = 2 := by
    have hv_nf : v ∉ {b ∈ B | G.Adj a₁ b} := fun h ↦
      notMem_neighborFinset_self G v (hunion ▸ Finset.mem_union_right A (Finset.mem_filter.mp h).1)
    have hsum := Finset.card_inter_add_card_sdiff (G.neighborFinset a₁) M
    rw [ha₁_inter_M, Finset.card_insert_of_notMem hv_nf, hc₁,
      card_neighborFinset_eq_degree, hreg a₁] at hsum; omega
  obtain ⟨s, t, hst, hout_eq⟩ := Finset.card_eq_two.mp hout_card
  obtain ⟨hs_a₁, hs_notM⟩ := Finset.mem_sdiff.mp (hout_eq ▸ Finset.mem_insert_self s {t})
  obtain ⟨ht_a₁, ht_notM⟩ :=
    Finset.mem_sdiff.mp (hout_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t))
  have hnv : ∀ w, w ∉ M → ¬ G.Adj v w ∧ ¬ G.Adj z w ∧ w ≠ z := fun w hw ↦
    ⟨fun h ↦ hw (Finset.mem_insert_of_mem ((mem_neighborFinset G v w).mpr h)),
     fun h ↦ hw (hz_sub_M ((mem_neighborFinset G z w).mpr h)),
     fun h ↦ hw (h ▸ Finset.mem_insert_of_mem hz_nbr_v)⟩
  obtain ⟨hnv_s, hnz_s, hsz⟩ := hnv s hs_notM
  obtain ⟨hnv_t, hnz_t, htz⟩ := hnv t ht_notM
  obtain ⟨A₁, B₁, _, hunion₁_set, hA₁, hB₁, hdom₁⟩ :=
    exists_neighborFinset_partition_indep_clique hconn hchi hΔ hcl hno_hole a₁
  have hunion₁ : A₁ ∪ B₁ = G.neighborFinset a₁ :=
    Finset.coe_inj.mp (by rw [Finset.coe_union, hunion₁_set, coe_neighborFinset])
  by_cases hzB₁ : z ∈ B₁
  · have hsA₁ : s ∈ A₁ := (Finset.mem_union.mp (hunion₁ ▸ hs_a₁)).resolve_right
      fun hsB₁ ↦ hnz_s (hB₁.1 hzB₁ hsB₁ hsz.symm)
    have htA₁ : t ∈ A₁ := (Finset.mem_union.mp (hunion₁ ▸ ht_a₁)).resolve_right
      fun htB₁ ↦ hnz_t (hB₁.1 hzB₁ htB₁ htz.symm)
    have hA₁_eq : ({s, t} : Finset V) = A₁ := Finset.eq_of_subset_of_card_le
      (fun w hw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hsA₁)
        (fun h ↦ Finset.mem_singleton.mp h ▸ htA₁))
      (by rw [hA₁.2, Finset.card_pair hst])
    obtain ⟨w, hwA₁, hzw⟩ := hdom₁ z hzB₁
    rcases Finset.mem_insert.mp (hA₁_eq ▸ hwA₁) with h₁ | h₂
    · exact hnz_s (h₁ ▸ hzw)
    · exact hnz_t (Finset.mem_singleton.mp h₂ ▸ hzw)
  · have hzA₁ : z ∈ A₁ :=
      (Finset.mem_union.mp (hunion₁ ▸ (mem_neighborFinset G a₁ z).mpr ha₁z)).resolve_right hzB₁
    have hex_B₁ : ∃ w ∈ B₁, w ∉ M ∧ ¬ G.Adj v w := by
      by_cases hsB₁ : s ∈ B₁
      · exact ⟨s, hsB₁, hs_notM, hnv_s⟩
      · have hsA₁ : s ∈ A₁ := (Finset.mem_union.mp (hunion₁ ▸ hs_a₁)).resolve_right hsB₁
        have ht_notA₁ : t ∉ A₁ := fun htA₁ ↦ by
          have hsub3 : ({z, s, t} : Finset V) ⊆ A₁ := fun u hu ↦ by
            rcases Finset.mem_insert.mp hu with rfl | hu₁
            · exact hzA₁
            · rcases Finset.mem_insert.mp hu₁ with rfl | hu₂
              · exact hsA₁
              · exact Finset.mem_singleton.mp hu₂ ▸ htA₁
          have hz_not : z ∉ ({s, t} : Finset V) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hsz.symm, htz.symm⟩
          have hle3 := Finset.card_le_card hsub3
          rw [Finset.card_insert_of_notMem hz_not, Finset.card_pair hst, hA₁.2] at hle3; omega
        exact ⟨t, (Finset.mem_union.mp (hunion₁ ▸ ht_a₁)).resolve_left ht_notA₁, ht_notM, hnv_t⟩
    obtain ⟨w, hwB₁, hw_notM, hnvw⟩ := hex_B₁
    have hvA₁ : v ∈ A₁ :=
      (Finset.mem_union.mp (hunion₁ ▸ (mem_neighborFinset G a₁ v).mpr hva₁.symm)).resolve_right
        fun hvB₁ ↦ hnvw (hB₁.1 hvB₁ hwB₁ (fun h ↦ hw_notM (h ▸ Finset.mem_insert_self v _)))
    exact hA₁.1 hvA₁ hzA₁ hvz.ne hvz

end NeighborhoodAndDegreeFour

end Papers.arxiv_2508_02939
