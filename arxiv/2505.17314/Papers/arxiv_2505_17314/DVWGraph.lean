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

public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Papers.arxiv_2505_17314.TupleCode

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dalirrooyfard–Vassilevska Williams Graph for Regular Induced 4-Cycle (Section 5)

Formalizes the combinatorial core of Section 5 (`article.tex:980–998`) of `arXiv:2505.17314`
under standard Lean axioms:

- `dvwGraph`: the Dalirrooyfard–Vassilevska Williams graph `G'` on `Fin 4 × Fin n × Fin n` built
  from a `4`-partite `3`-uniform hypergraph `G`.
- `dvwGraph_isRegularOfDegree`: when `G` is `(2, lam)`-regular (`1 ≤ n`), `dvwGraph G` is
  `((n - 1) + lam)`-regular (`SimpleGraph.IsRegularOfDegree`).
- `hasInducedCycle_four_dvwGraph_iff`: `(dvwGraph G).HasInducedCycle 4 ↔ G.HasPartiteClique`.
- `dvwVertexEquiv`, `dvwFinGraph`, `dvwGraphIso`, `dvwCandidateEdges`,
  `sortedCodes_dvwFinGraph_eq`: row-major `Fin (4 * (n * n))` transport and exact `O(n^3)` sorted
  edge-code characterization for `encodeSimpleGraph (dvwFinGraph G)`.
-/

public section

namespace Papers.arxiv_2505_17314

open Finset PaperLib SimpleGraph

/-! ### 1. Finite Modular-4 Arithmetic Helpers -/

private lemma fin4_ne_add_one (i : Fin 4) : i ≠ i + 1 := by fin_cases i <;> decide

private lemma fin4_ne_sub_one (i : Fin 4) : i ≠ i - 1 := by fin_cases i <;> decide

private lemma fin4_add_one_ne_sub_one (i : Fin 4) : i + 1 ≠ i - 1 := by fin_cases i <;> decide

private lemma fin4_add_two_ne (i : Fin 4) :
    i + 2 ≠ i ∧ i + 2 ≠ i + 1 ∧ i + 2 ≠ i - 1 := by fin_cases i <;> decide

private lemma fin4_sub_one_add (i : Fin 4) :
    (i - 1) + 1 = i ∧ (i - 1) + 2 = i + 1 := by fin_cases i <;> decide

private lemma fin4_fourth_part (i k : Fin 4) (h1 : k ≠ i) (h2 : k ≠ i + 1) :
    k = i + 2 ∨ k = i - 1 := by
  fin_cases i <;> fin_cases k <;> revert h1 h2 <;> decide

private lemma fin4_add_one_add_one_ne (i : Fin 4) : i + 1 + 1 ≠ i := by
  fin_cases i <;> decide

private lemma fin4_sub_eq_of_add_one {a b : Fin 4} (h : a = b + 1) : b = a - 1 := by
  revert h; fin_cases a <;> fin_cases b <;> decide

private lemma fin4_add_add_two (q t : Fin 4) : q + (t + 2) = q + t + 2 := by
  fin_cases q <;> fin_cases t <;> decide

private lemma fin4_add_left_cancel {q a b : Fin 4} (h : q + a = q + b) : a = b := by
  revert h; fin_cases q <;> fin_cases a <;> fin_cases b <;> decide

private lemma fin4_cycle_uniform (p0 p1 p2 p3 : Fin 4)
    (h01 : p1 = p0 + 1 ∨ p1 = p0 - 1) (h12 : p2 = p1 + 1 ∨ p2 = p1 - 1)
    (h23 : p3 = p2 + 1 ∨ p3 = p2 - 1) (h30 : p0 = p3 + 1 ∨ p0 = p3 - 1)
    (hn02 : p2 ≠ p0) (hn13 : p3 ≠ p1) :
    (p1 = p0 + 1 ∧ p2 = p1 + 1 ∧ p3 = p2 + 1 ∧ p0 = p3 + 1) ∨
    (p1 = p0 - 1 ∧ p2 = p1 - 1 ∧ p3 = p2 - 1 ∧ p0 = p3 - 1) := by
  revert h01 h12 h23 h30 hn02 hn13
  fin_cases p0 <;> fin_cases p1 <;> fin_cases p2 <;> fin_cases p3 <;> decide

private lemma fin4_inter_plus (i uk : Fin 4)
    (h0 : uk = i ∨ uk = i + 1 ∨ uk = i - 1)
    (h2 : uk = i + 1 ∨ uk = (i + 1) + 1 ∨ uk = (i + 1) - 1) :
    uk = i ∨ uk = i + 1 := by
  revert h0 h2; fin_cases i <;> fin_cases uk <;> decide

private lemma fin4_inter_minus (i uk : Fin 4)
    (h0 : uk = i ∨ uk = i + 1 ∨ uk = i - 1)
    (h2 : uk = i - 1 ∨ uk = (i - 1) + 1 ∨ uk = (i - 1) - 1) :
    uk = i ∨ uk = i - 1 := by
  revert h0 h2; fin_cases i <;> fin_cases uk <;> decide

private lemma cycleGraph_four_adj_iff (a b : Fin 4) :
    (cycleGraph 4).Adj a b ↔ b = a + 1 ∨ a = b + 1 := by
  fin_cases a <;> fin_cases b <;> decide

/-! ### 2. Dalirrooyfard–Vassilevska Williams Graph `dvwGraph G` (`article.tex:983–988`) -/

/-- Adjacency relation of the Dalirrooyfard–Vassilevska Williams graph `G'` on
`Fin 4 × Fin n × Fin n` (`(i, x, y)` represents `(x, y) ∈ V_i × V_{i+1}`, `article.tex:983–988`). -/
@[expose] def dvwAdj {n : ℕ} (G : PartiteHypergraph 3 4 (Fin n))
    (u v : Fin 4 × Fin n × Fin n) : Prop :=
  (u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ u.2.2 = v.2.2) ∨
  (v.1 = u.1 + 1 ∧ u.2.2 = v.2.1 ∧
    ({(u.1, u.2.1), (u.1 + 1, u.2.2), (u.1 + 2, v.2.2)} : Finset (Fin 4 × Fin n)) ∈ G.edges) ∨
  (u.1 = v.1 + 1 ∧ v.2.2 = u.2.1 ∧
    ({(v.1, v.2.1), (v.1 + 1, v.2.2), (v.1 + 2, u.2.2)} : Finset (Fin 4 × Fin n)) ∈ G.edges)

instance instDecidableRelDvwAdj {n : ℕ} (G : PartiteHypergraph 3 4 (Fin n)) :
    DecidableRel (dvwAdj G) := fun u v ↦ by
  unfold dvwAdj
  infer_instance

/-- The Dalirrooyfard–Vassilevska Williams simple graph `G'` on `Fin 4 × Fin n × Fin n`
(`article.tex:983–988`). -/
@[expose] def dvwGraph {n : ℕ} (G : PartiteHypergraph 3 4 (Fin n)) :
    SimpleGraph (Fin 4 × Fin n × Fin n) where
  Adj := dvwAdj G
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | h | h
    · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, hne, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact hne rfl
    · exact fin4_ne_add_one u.1 h1
    · exact fin4_ne_add_one u.1 h1⟩

instance instDecidableRelDvwGraphAdj {n : ℕ} (G : PartiteHypergraph 3 4 (Fin n)) :
    DecidableRel (dvwGraph G).Adj :=
  instDecidableRelDvwAdj G

/-! ### 3. Exact Degree and Regularity of `dvwGraph G` (`article.tex:989–993, 996–997`) -/

/-- When `G : PartiteHypergraph 3 4 (Fin n)` (`1 ≤ n`) is `(2, lam)`-regular, `dvwGraph G` is
`((n - 1) + lam)`-regular (`SimpleGraph.IsRegularOfDegree`): each vertex `(i, x, y)` has `n - 1`
intra-part neighbors `(i, x', y)` (`x' ≠ x`), while its forward neighbors `(i + 1, y, z)` and
backward neighbors `(i - 1, z, x)` partition the `lam` hyperedges of `G` containing
`{(i, x), (i + 1, y)}`. -/
theorem dvwGraph_isRegularOfDegree {n lam : ℕ} (hn : 1 ≤ n)
    {G : PartiteHypergraph 3 4 (Fin n)} (hG : G.IsRegular lam) :
    (dvwGraph G).IsRegularOfDegree ((n - 1) + lam) := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact absurd hn (by decide)
  rintro ⟨i, x, y⟩
  change ((dvwGraph G).neighborFinset (i, x, y)).card = (n - 1) + lam
  let N_same : Finset (Fin 4 × Fin n × Fin n) :=
    (Finset.univ.erase x).image fun x' : Fin n ↦ (i, x', y)
  let N_fwd : Finset (Fin 4 × Fin n × Fin n) :=
    (Finset.univ.filter fun z : Fin n ↦
      ({(i, x), (i + 1, y), (i + 2, z)} : Finset (Fin 4 × Fin n)) ∈ G.edges).image
        fun z ↦ (i + 1, y, z)
  let N_bwd : Finset (Fin 4 × Fin n × Fin n) :=
    (Finset.univ.filter fun z : Fin n ↦
      ({(i - 1, z), (i, x), (i + 1, y)} : Finset (Fin 4 × Fin n)) ∈ G.edges).image
        fun z ↦ (i - 1, z, x)
  have hsub1 := (fin4_sub_one_add i).1
  have hsub2 := (fin4_sub_one_add i).2
  have hpart_eq : (dvwGraph G).neighborFinset (i, x, y) = N_same ∪ (N_fwd ∪ N_bwd) := by
    ext ⟨j, x', y'⟩
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, N_same, N_fwd, N_bwd,
      Finset.mem_image, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      Prod.mk.injEq]
    change dvwAdj G (i, x, y) (j, x', y') ↔ _
    dsimp only [dvwAdj]
    constructor
    · rintro (⟨rfl, hne, rfl⟩ | ⟨rfl, rfl, he⟩ | ⟨hi_eq, rfl, he⟩)
      · exact Or.inl ⟨x', hne.symm, rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨y', he, rfl, rfl, rfl⟩)
      · have hj_eq : j = i - 1 := fin4_sub_eq_of_add_one hi_eq
        subst hj_eq
        rw [hsub1, hsub2] at he
        exact Or.inr (Or.inr ⟨x', he, rfl, rfl, rfl⟩)
    · rintro (⟨x'', hne, rfl, rfl, rfl⟩ | ⟨z, he, rfl, rfl, rfl⟩ | ⟨z, he, rfl, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, Ne.symm hne, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, he⟩)
      · refine Or.inr (Or.inr ⟨hsub1.symm, rfl, ?_⟩)
        rwa [hsub1, hsub2]
  have hdisj_fb : Disjoint N_fwd N_bwd := by
    refine Finset.disjoint_left.mpr fun v hf hb ↦ ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hb
    exact fin4_add_one_ne_sub_one i (congrArg Prod.fst hEq).symm
  have hdisj_s : Disjoint N_same (N_fwd ∪ N_bwd) := by
    refine Finset.disjoint_left.mpr fun v hs hfb ↦ ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs
    rcases Finset.mem_union.mp hfb with hf | hb
    · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hf
      exact fin4_ne_add_one i (congrArg Prod.fst hEq).symm
    · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hb
      exact fin4_ne_sub_one i (congrArg Prod.fst hEq).symm
  rw [hpart_eq, Finset.card_union_of_disjoint hdisj_s, Finset.card_union_of_disjoint hdisj_fb]
  have hcard_same : N_same.card = n - 1 := by
    dsimp only [N_same]
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  let S₀ : Finset (Fin 4 × Fin n) := {(i, x), (i + 1, y)}
  have hne_pair : ((i, x) : Fin 4 × Fin n) ≠ (i + 1, y) :=
    fun h ↦ fin4_ne_add_one i (congrArg Prod.fst h)
  have hS₀_card : S₀.card = 2 := Finset.card_pair hne_pair
  have hS₀_part : IsPartiteSubset S₀ := fun a ha b hb h1 ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · rfl
    · rw [Finset.mem_singleton.mp hb'] at h1; exact absurd h1 (fin4_ne_add_one i)
    · rw [Finset.mem_singleton.mp ha'] at h1; exact absurd h1.symm (fin4_ne_add_one i)
    · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']
  have hcodeg : #(G.edges.filter (S₀ ⊆ ·)) = lam := by
    simpa [TauCeti.UniformHypergraph.codegree_def] using hG S₀ hS₀_card hS₀_part
  have hinter_card : N_fwd.card + N_bwd.card = #(G.edges.filter (S₀ ⊆ ·)) := by
    rw [← Finset.card_union_of_disjoint hdisj_fb]
    refine Finset.card_bij
      (fun v _ ↦ if v.1 = i + 1 then {(i, x), (i + 1, y), (i + 2, v.2.2)}
        else {(i - 1, v.2.1), (i, x), (i + 1, y)})
      ?_ ?_ ?_
    · intro v hv
      rcases Finset.mem_union.mp hv with hf | hb
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hf
        have he := (Finset.mem_filter.mp hz).2
        simp only [↓reduceIte, Finset.mem_filter]
        refine ⟨he, fun p hp ↦ ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · simp
        · rw [Finset.mem_singleton.mp hp']; simp
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
        have he := (Finset.mem_filter.mp hz).2
        have hne_1 : i - 1 ≠ i + 1 := (fin4_add_one_ne_sub_one i).symm
        simp only [hne_1, ↓reduceIte, Finset.mem_filter]
        refine ⟨he, fun p hp ↦ ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · simp
        · rw [Finset.mem_singleton.mp hp']; simp
    · intro v₁ hv₁ v₂ hv₂ hEq
      have hne_1 : i - 1 ≠ i + 1 := (fin4_add_one_ne_sub_one i).symm
      have ⟨hne2_0, hne2_1, hne2_m1⟩ := fin4_add_two_ne i
      rcases Finset.mem_union.mp hv₁ with hf₁ | hb₁ <;>
        rcases Finset.mem_union.mp hv₂ with hf₂ | hb₂
      · obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp hf₁
        obtain ⟨z₂, _, rfl⟩ := Finset.mem_image.mp hf₂
        simp only [↓reduceIte] at hEq
        have hm : (i + 2, z₁) ∈ ({(i, x), (i + 1, y), (i + 2, z₂)} : Finset _) := by
          rw [← hEq]; simp
        rcases Finset.mem_insert.mp hm with h | hm'
        · exact absurd (congrArg Prod.fst h) hne2_0
        · rcases Finset.mem_insert.mp hm' with h | hm''
          · exact absurd (congrArg Prod.fst h) hne2_1
          · rw [(Prod.mk.inj (Finset.mem_singleton.mp hm'')).2]
      · obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp hf₁
        obtain ⟨z₂, _, rfl⟩ := Finset.mem_image.mp hb₂
        simp only [↓reduceIte, hne_1] at hEq
        have hm : (i + 2, z₁) ∈ ({(i - 1, z₂), (i, x), (i + 1, y)} : Finset _) := by
          rw [← hEq]; simp
        rcases Finset.mem_insert.mp hm with h | hm'
        · exact absurd (congrArg Prod.fst h) hne2_m1
        · rcases Finset.mem_insert.mp hm' with h | hm''
          · exact absurd (congrArg Prod.fst h) hne2_0
          · exact absurd (congrArg Prod.fst (Finset.mem_singleton.mp hm'')) hne2_1
      · obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp hb₁
        obtain ⟨z₂, _, rfl⟩ := Finset.mem_image.mp hf₂
        simp only [↓reduceIte, hne_1] at hEq
        have hm : (i + 2, z₂) ∈ ({(i - 1, z₁), (i, x), (i + 1, y)} : Finset _) := by
          rw [hEq]; simp
        rcases Finset.mem_insert.mp hm with h | hm'
        · exact absurd (congrArg Prod.fst h) hne2_m1
        · rcases Finset.mem_insert.mp hm' with h | hm''
          · exact absurd (congrArg Prod.fst h) hne2_0
          · exact absurd (congrArg Prod.fst (Finset.mem_singleton.mp hm'')) hne2_1
      · obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp hb₁
        obtain ⟨z₂, _, rfl⟩ := Finset.mem_image.mp hb₂
        simp only [hne_1, ↓reduceIte] at hEq
        have hm : (i - 1, z₁) ∈ ({(i - 1, z₂), (i, x), (i + 1, y)} : Finset _) :=
          hEq ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hm with h | hm'
        · rw [(Prod.mk.inj h).2]
        · rcases Finset.mem_insert.mp hm' with h | hm''
          · exact absurd (congrArg Prod.fst h).symm (fin4_ne_sub_one i)
          · exact absurd (congrArg Prod.fst (Finset.mem_singleton.mp hm'')) hne_1
    · intro e he
      obtain ⟨heG, hsub⟩ := Finset.mem_filter.mp he
      have hc : (e \ S₀).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, G.edge_card e heG, hS₀_card]
      obtain ⟨⟨k, z⟩, hkz_eq⟩ := Finset.card_eq_one.mp hc
      have hkz_in : (k, z) ∈ e \ S₀ := by rw [hkz_eq]; simp
      obtain ⟨hkz_e, hkz_not⟩ := Finset.mem_sdiff.mp hkz_in
      have hins : insert (k, z) S₀ = e := by
        rw [← Finset.union_sdiff_of_subset hsub, hkz_eq, Finset.union_comm, Finset.singleton_union]
      have hk_ne0 : k ≠ i := fun h ↦ hkz_not (by
        have := G.partite e heG (k, z) hkz_e (i, x) (hsub (Finset.mem_insert_self _ _)) h
        rw [this]; exact Finset.mem_insert_self _ _)
      have hk_ne1 : k ≠ i + 1 := fun h ↦ hkz_not (by
        have hmem1 : (i + 1, y) ∈ S₀ := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have := G.partite e heG (k, z) hkz_e (i + 1, y) (hsub hmem1) h
        rw [this]; exact hmem1)
      rcases fin4_fourth_part i k hk_ne0 hk_ne1 with rfl | rfl
      · have he_eq : e = {(i, x), (i + 1, y), (i + 2, z)} := by
          rw [← hins]
          ext p
          simp only [S₀, Finset.mem_insert, Finset.mem_singleton]
          tauto
        refine ⟨(i + 1, y, z), Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, he_eq ▸ heG⟩, rfl⟩),
          by simp [he_eq]⟩
      · have he_eq : e = {(i - 1, z), (i, x), (i + 1, y)} := hins.symm
        have hne_1 : i - 1 ≠ i + 1 := (fin4_add_one_ne_sub_one i).symm
        refine ⟨(i - 1, z, x), Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, he_eq ▸ heG⟩, rfl⟩),
          by simp [hne_1, he_eq]⟩
  rw [hcard_same, hinter_card, hcodeg]

/-! ### 4. Induced 4-Cycle ↔ Partite 4-Clique (`article.tex:994`) -/

private lemma dvwAdj_parts {n : ℕ} {G : PartiteHypergraph 3 4 (Fin n)}
    {u v : Fin 4 × Fin n × Fin n} (h : (dvwGraph G).Adj u v) :
    v.1 = u.1 ∨ v.1 = u.1 + 1 ∨ v.1 = u.1 - 1 := by
  rcases h with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
  · exact Or.inl h1.symm
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (fin4_sub_eq_of_add_one h1))

/-- `dvwGraph G` contains an induced `4`-cycle (`SimpleGraph.HasInducedCycle 4`) if and only if
`G` contains a partite `4`-clique (`G.HasPartiteClique`) (`article.tex:994`). -/
theorem hasInducedCycle_four_dvwGraph_iff {n : ℕ} (G : PartiteHypergraph 3 4 (Fin n)) :
    (dvwGraph G).HasInducedCycle 4 ↔ G.HasPartiteClique := by
  rw [SimpleGraph.hasInducedCycle_iff]
  constructor
  · rintro ⟨emb⟩
    let v : Fin 4 → Fin 4 × Fin n × Fin n := emb
    have hinj : Function.Injective v := emb.injective
    have hadj_step : ∀ t : Fin 4, (dvwGraph G).Adj (v t) (v (t + 1)) := fun t ↦
      emb.map_adj_iff.mpr ((cycleGraph_four_adj_iff t (t + 1)).mpr (Or.inl rfl))
    have hnot_opp : ∀ t : Fin 4, ¬(dvwGraph G).Adj (v t) (v (t + 2)) := fun t h ↦ by
      have hc := (cycleGraph_four_adj_iff t (t + 2)).mp (emb.map_adj_iff.mp h)
      revert hc; fin_cases t <;> decide
    have hne_vertex : ∀ s t : Fin 4, s ≠ t → v s ≠ v t := fun _ _ hne hEq ↦ hne (hinj hEq)
    -- Step 1: No edge of the induced C_4 lies inside a single part `(v t).1 = (v (t + 1)).1`
    have hno_same : ∀ t : Fin 4, (v (t + 1)).1 ≠ (v t).1 := by
      intro t hsame
      set i := (v t).1
      have hvt1 : (v (t + 1)).1 = i := hsame
      have hadj01 := hadj_step t
      have h01_intra : (v t).2.1 ≠ (v (t + 1)).2.1 ∧ (v t).2.2 = (v (t + 1)).2.2 := by
        rcases hadj01 with ⟨_, h2, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
        · exact ⟨h2, h3⟩
        · exact absurd (hvt1.symm.trans h1) (fin4_ne_add_one i)
        · exact absurd (h1.trans (congrArg (· + 1) hvt1)) (fin4_ne_add_one i)
      set y := (v t).2.2
      have hy1 : (v (t + 1)).2.2 = y := h01_intra.2.symm
      let w := v (t + 2)
      let u := v (t + 3)
      have h12 : (dvwGraph G).Adj (v (t + 1)) w := by
        have : t + 1 + 1 = t + 2 := by fin_cases t <;> decide
        simpa [w, this] using hadj_step (t + 1)
      have h23 : (dvwGraph G).Adj w u := by
        have : t + 2 + 1 = t + 3 := by fin_cases t <;> decide
        simpa [w, u, this] using hadj_step (t + 2)
      have h30 : (dvwGraph G).Adj u (v t) := by
        have : t + 3 + 1 = t := by fin_cases t <;> decide
        simpa [u, this] using hadj_step (t + 3)
      have hnot02 : ¬(dvwGraph G).Adj (v t) w := hnot_opp t
      have hnot13 : ¬(dvwGraph G).Adj (v (t + 1)) u := by
        have : t + 1 + 2 = t + 3 := by fin_cases t <;> decide
        simpa [u, this] using hnot_opp (t + 1)
      have hw_ne0 : w ≠ v t := hne_vertex (t + 2) t (by fin_cases t <;> decide)
      have hu_ne1 : u ≠ v (t + 1) := hne_vertex (t + 3) (t + 1) (by fin_cases t <;> decide)
      have hu_parts0 := dvwAdj_parts h30.symm
      rcases dvwAdj_parts h12 with hw_i | hw_p1 | hw_m1
      · -- `w.1 = i`
        rw [hvt1] at hw_i
        have hwy : w.2.2 = y := by
          rcases h12 with ⟨_, _, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
          · exact h3.symm.trans hy1
          · exact absurd (hw_i.symm.trans (h1.trans (congrArg (· + 1) hvt1))) (fin4_ne_add_one i)
          · exact absurd ((hvt1.symm.trans h1).trans (congrArg (· + 1) hw_i)) (fin4_ne_add_one i)
        have hwx_ne : (v t).2.1 ≠ w.2.1 := fun hEq ↦
          hw_ne0 (Prod.ext hw_i (Prod.ext hEq.symm hwy))
        exact hnot02 (Or.inl ⟨hw_i.symm, hwx_ne, hwy.symm⟩)
      · -- `w.1 = i + 1`
        rw [hvt1] at hw_p1
        have hwy_fst : w.2.1 = y := by
          rcases h12 with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
          · exact absurd (hvt1.symm.trans (h1.trans hw_p1)) (fin4_ne_add_one i)
          · exact h2.symm.trans hy1
          · have : i = i + 1 + 1 := hvt1.symm.trans (h1.trans (congrArg (· + 1) hw_p1))
            exact absurd this.symm (fin4_add_one_add_one_ne i)
        have hu_parts2 := dvwAdj_parts h23
        rw [hw_p1] at hu_parts2
        have hu_cases : u.1 = i ∨ u.1 = i + 1 := fin4_inter_plus i u.1 hu_parts0 hu_parts2
        rcases hu_cases with hu_i | hu_p1
        · have huy : u.2.2 = y := by
            rcases h30.symm with ⟨_, _, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
            · exact h3.symm
            · exact absurd (hu_i.symm.trans h1) (fin4_ne_add_one i)
            · exact absurd (h1.trans (congrArg (· + 1) hu_i)) (fin4_ne_add_one i)
          have hux_ne : (v (t + 1)).2.1 ≠ u.2.1 := fun hEq ↦
            hu_ne1 (Prod.ext (hu_i.trans hvt1.symm) (Prod.ext hEq.symm (huy.trans hy1.symm)))
          exact hnot13 (Or.inl ⟨hvt1.trans hu_i.symm, hux_ne, hy1.trans huy.symm⟩)
        · have huy_fst : u.2.1 = y := by
            rcases h30.symm with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
            · exact absurd (h1.trans hu_p1) (fin4_ne_add_one i)
            · exact h2.symm
            · have : i = i + 1 + 1 := h1.trans (congrArg (· + 1) hu_p1)
              exact absurd this.symm (fin4_add_one_add_one_ne i)
          rcases h23 with ⟨_, hne_x, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
          · exact hne_x (hwy_fst.trans huy_fst.symm)
          · exact fin4_ne_add_one (i + 1) (hu_p1.symm.trans (h1.trans (congrArg (· + 1) hw_p1)))
          · exact fin4_ne_add_one (i + 1) (hw_p1.symm.trans (h1.trans (congrArg (· + 1) hu_p1)))
      · -- `w.1 = i - 1`
        rw [hvt1] at hw_m1
        have hwy_snd : w.2.2 = (v (t + 1)).2.1 := by
          rcases h12 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩
          · exact absurd (hvt1.symm.trans (h1.trans hw_m1)) (fin4_ne_sub_one i)
          · have : i - 1 = i + 1 := hw_m1.symm.trans (h1.trans (congrArg (· + 1) hvt1))
            exact absurd this.symm (fin4_add_one_ne_sub_one i)
          · exact h2
        have hu_parts2 := dvwAdj_parts h23
        rw [hw_m1] at hu_parts2
        have hu_cases : u.1 = i ∨ u.1 = i - 1 := fin4_inter_minus i u.1 hu_parts0 hu_parts2
        rcases hu_cases with hu_i | hu_m1
        · have huy : u.2.2 = y := by
            rcases h30.symm with ⟨_, _, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
            · exact h3.symm
            · exact absurd (hu_i.symm.trans h1) (fin4_ne_add_one i)
            · exact absurd (h1.trans (congrArg (· + 1) hu_i)) (fin4_ne_add_one i)
          have hux_ne : (v (t + 1)).2.1 ≠ u.2.1 := fun hEq ↦
            hu_ne1 (Prod.ext (hu_i.trans hvt1.symm) (Prod.ext hEq.symm (huy.trans hy1.symm)))
          exact hnot13 (Or.inl ⟨hvt1.trans hu_i.symm, hux_ne, hy1.trans huy.symm⟩)
        · have huw_y : u.2.2 = w.2.2 := by
            rcases h23 with ⟨_, _, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
            · exact h3.symm
            · exact absurd (hu_m1.symm.trans (h1.trans (congrArg (· + 1) hw_m1)))
                (fin4_ne_add_one (i - 1))
            · exact absurd (hw_m1.symm.trans (h1.trans (congrArg (· + 1) hu_m1)))
                (fin4_ne_add_one (i - 1))
          have huy_snd : u.2.2 = (v t).2.1 := by
            rcases h30 with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
            · exact absurd (hu_m1.symm.trans h1) (fin4_ne_sub_one i).symm
            · exact h2
            · have : i - 1 = i + 1 := hu_m1.symm.trans h1
              exact absurd this.symm (fin4_add_one_ne_sub_one i)
          exact h01_intra.1 (huy_snd.symm.trans (huw_y.trans hwy_snd))
    -- Step 2: Opposite vertices of the induced C_4 cannot lie in the same part
    have hno_opp_same : ∀ t : Fin 4, (v (t + 2)).1 ≠ (v t).1 := by
      intro t hopp
      set i := (v t).1
      have hadj01 := hadj_step t
      have hadj12 : (dvwGraph G).Adj (v (t + 1)) (v (t + 2)) := by
        have : t + 1 + 1 = t + 2 := by fin_cases t <;> decide
        simpa [this] using hadj_step (t + 1)
      have hadj23 : (dvwGraph G).Adj (v (t + 2)) (v (t + 3)) := by
        have : t + 2 + 1 = t + 3 := by fin_cases t <;> decide
        simpa [this] using hadj_step (t + 2)
      have hadj30 : (dvwGraph G).Adj (v (t + 3)) (v t) := by
        have : t + 3 + 1 = t := by fin_cases t <;> decide
        simpa [this] using hadj_step (t + 3)
      have h1_step : (v (t + 1)).1 = i + 1 ∨ (v (t + 1)).1 = i - 1 :=
        (dvwAdj_parts hadj01).resolve_left (hno_same t)
      have h3_step : (v (t + 3)).1 = i + 1 ∨ (v (t + 3)).1 = i - 1 := by
        have hne30 : (v (t + 3)).1 ≠ i := by
          have : t + 3 + 1 = t := by fin_cases t <;> decide
          intro hEq
          apply hno_same (t + 3)
          rw [this, hEq]
        exact (dvwAdj_parts hadj30.symm).resolve_left hne30
      rcases h1_step with h1_p1 | h1_m1
      · -- `(v (t + 1)).1 = i + 1`: both `v t` and `v (t + 2)` have `.2.2 = (v (t + 1)).2.1`
        have hy0 : (v t).2.2 = (v (t + 1)).2.1 := by
          rcases hadj01 with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
          · exact absurd (h1.trans h1_p1) (fin4_ne_add_one i)
          · exact h2
          · exact absurd (h1.trans (congrArg (· + 1) h1_p1)).symm (fin4_add_one_add_one_ne i)
        have hy2 : (v (t + 2)).2.2 = (v (t + 1)).2.1 := by
          rcases hadj12.symm with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
          · exact absurd (hopp.symm.trans (h1.trans h1_p1)) (fin4_ne_add_one i)
          · exact h2
          · have : i = i + 1 + 1 := hopp.symm.trans (h1.trans (congrArg (· + 1) h1_p1))
            exact absurd this.symm (fin4_add_one_add_one_ne i)
        have hx02 : (v t).2.1 ≠ (v (t + 2)).2.1 := fun hEq ↦
          hne_vertex t (t + 2) (by fin_cases t <;> decide)
            (Prod.ext hopp.symm (Prod.ext hEq (hy0.trans hy2.symm)))
        exact hnot_opp t (Or.inl ⟨hopp.symm, hx02, hy0.trans hy2.symm⟩)
      · -- `(v (t + 1)).1 = i - 1`: both `(v t).2.1` and `(v (t + 2)).2.1` equal `(v (t + 1)).2.2`
        have hx0 : (v (t + 1)).2.2 = (v t).2.1 := by
          rcases hadj01 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩
          · exact absurd (h1.trans h1_m1) (fin4_ne_sub_one i)
          · exact absurd (h1_m1.symm.trans h1).symm (fin4_add_one_ne_sub_one i)
          · exact h2
        have hx2 : (v (t + 1)).2.2 = (v (t + 2)).2.1 := by
          rcases hadj12 with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
          · exact absurd (h1_m1.symm.trans (h1.trans hopp)) (fin4_ne_sub_one i).symm
          · exact h2
          · have : i - 1 = i + 1 := h1_m1.symm.trans (h1.trans (congrArg (· + 1) hopp))
            exact absurd this.symm (fin4_add_one_ne_sub_one i)
        rcases h3_step with h3_p1 | h3_m1
        · -- `(v (t + 3)).1 = i + 1` forces `(v t).2.2 = (v (t + 3)).2.1 = (v (t + 2)).2.2`
          have hy0 : (v t).2.2 = (v (t + 3)).2.1 := by
            rcases hadj30.symm with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
            · exact absurd (h1.trans h3_p1) (fin4_ne_add_one i)
            · exact h2
            · exact absurd (h1.trans (congrArg (· + 1) h3_p1)).symm (fin4_add_one_add_one_ne i)
          have hy2 : (v (t + 2)).2.2 = (v (t + 3)).2.1 := by
            rcases hadj23 with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
            · exact absurd (hopp.symm.trans (h1.trans h3_p1)) (fin4_ne_add_one i)
            · exact h2
            · have : i = i + 1 + 1 := hopp.symm.trans (h1.trans (congrArg (· + 1) h3_p1))
              exact absurd this.symm (fin4_add_one_add_one_ne i)
          exact hne_vertex t (t + 2) (by fin_cases t <;> decide)
            (Prod.ext hopp.symm (Prod.ext (hx0.symm.trans hx2) (hy0.trans hy2.symm)))
        · -- `(v (t + 3)).1 = i - 1` forces `(v (t + 3)).2.2 = (v t).2.1 = (v (t + 1)).2.2`
          have hx3 : (v (t + 3)).2.2 = (v t).2.1 := by
            rcases hadj30 with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
            · exact absurd (h3_m1.symm.trans h1) (fin4_ne_sub_one i).symm
            · exact h2
            · exact absurd (h3_m1.symm.trans h1).symm (fin4_add_one_ne_sub_one i)
          have hne13 : (v (t + 1)).2.1 ≠ (v (t + 3)).2.1 := fun hEq ↦
            hne_vertex (t + 1) (t + 3) (by fin_cases t <;> decide)
              (Prod.ext (h1_m1.trans h3_m1.symm) (Prod.ext hEq (hx0.trans hx3.symm)))
          have hnot13 : ¬(dvwGraph G).Adj (v (t + 1)) (v (t + 3)) := by
            have : t + 1 + 2 = t + 3 := by fin_cases t <;> decide
            simpa [this] using hnot_opp (t + 1)
          exact hnot13 (Or.inl ⟨h1_m1.trans h3_m1.symm, hne13, hx0.trans hx3.symm⟩)
    -- Step 3: `(v t).1` steps uniformly `+1` all around or `-1` all around; orient to `+1`
    have huniform : (∀ t : Fin 4, (v (t + 1)).1 = (v t).1 + 1) ∨
        (∀ t : Fin 4, (v (t + 1)).1 = (v t).1 - 1) := by
      have h01 := (dvwAdj_parts (hadj_step 0)).resolve_left (hno_same 0)
      have h12 := (dvwAdj_parts (hadj_step 1)).resolve_left (hno_same 1)
      have h23 := (dvwAdj_parts (hadj_step 2)).resolve_left (hno_same 2)
      have h30 := (dvwAdj_parts (hadj_step 3)).resolve_left (hno_same 3)
      have hn02 := hno_opp_same 0
      have hn13 := hno_opp_same 1
      change (v 2).1 ≠ (v 0).1 at hn02
      change (v 3).1 ≠ (v 1).1 at hn13
      change (v 1).1 = (v 0).1 + 1 ∨ (v 1).1 = (v 0).1 - 1 at h01
      change (v 2).1 = (v 1).1 + 1 ∨ (v 2).1 = (v 1).1 - 1 at h12
      change (v 3).1 = (v 2).1 + 1 ∨ (v 3).1 = (v 2).1 - 1 at h23
      change (v 0).1 = (v 3).1 + 1 ∨ (v 0).1 = (v 3).1 - 1 at h30
      have hfin : (∀ t : Fin 4, (v (t + 1)).1 = (v t).1 + 1) ↔
          ((v 1).1 = (v 0).1 + 1 ∧ (v 2).1 = (v 1).1 + 1 ∧
           (v 3).1 = (v 2).1 + 1 ∧ (v 0).1 = (v 3).1 + 1) :=
        ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨a, b, c, d⟩ t ↦ by fin_cases t <;> assumption⟩
      have hfin_m : (∀ t : Fin 4, (v (t + 1)).1 = (v t).1 - 1) ↔
          ((v 1).1 = (v 0).1 - 1 ∧ (v 2).1 = (v 1).1 - 1 ∧
           (v 3).1 = (v 2).1 - 1 ∧ (v 0).1 = (v 3).1 - 1) :=
        ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨a, b, c, d⟩ t ↦ by fin_cases t <;> assumption⟩
      rw [hfin, hfin_m]
      exact fin4_cycle_uniform (v 0).1 (v 1).1 (v 2).1 (v 3).1 h01 h12 h23 h30 hn02 hn13
    classical
    let w : Fin 4 → Fin 4 × Fin n × Fin n :=
      if ∀ t : Fin 4, (v (t + 1)).1 = (v t).1 + 1 then v else fun t ↦ v (-t)
    have hw_step : ∀ t : Fin 4, (dvwGraph G).Adj (w t) (w (t + 1)) ∧
        (w (t + 1)).1 = (w t).1 + 1 := by
      intro t
      dsimp only [w]
      split_ifs with hplus
      · exact ⟨hadj_step t, hplus t⟩
      · have hminus : ∀ s : Fin 4, (v (s + 1)).1 = (v s).1 - 1 :=
          huniform.resolve_left hplus
        have hneg : -t = -(t + 1) + 1 := by fin_cases t <;> decide
        have hadj' : (dvwGraph G).Adj (v (-(t + 1))) (v (-t)) := by
          rw [hneg]; exact hadj_step (-(t + 1))
        have hp' : (v (-t)).1 = (v (-(t + 1))).1 - 1 := by
          rw [hneg]; exact hminus (-(t + 1))
        refine ⟨hadj'.symm, ?_⟩
        rw [hp']
        generalize (v (-(t + 1))).1 = q
        fin_cases q <;> decide
    clear_value w
    -- Extract the 4-clique `S = Finset.univ.image fun t : Fin 4 ↦ ((w t).1, (w t).2.1)`
    have hw_part : ∀ t : Fin 4, (w t).1 = (w 0).1 + t := fun t ↦ by
      have h0 : (w 1).1 = (w 0).1 + 1 := (hw_step 0).2
      have h1 : (w 2).1 = (w 1).1 + 1 := (hw_step 1).2
      have h2 : (w 3).1 = (w 2).1 + 1 := (hw_step 2).2
      fin_cases t
      · change (w 0).1 = (w 0).1 + 0; simp
      · exact h0
      · change (w 2).1 = (w 0).1 + 2
        rw [h1, h0]; generalize (w 0).1 = q; fin_cases q <;> decide
      · change (w 3).1 = (w 0).1 + 3
        rw [h2, h1, h0]; generalize (w 0).1 = q; fin_cases q <;> decide
    have hw_edge : ∀ t : Fin 4, (w t).2.2 = (w (t + 1)).2.1 ∧
        ({((w t).1, (w t).2.1), ((w (t + 1)).1, (w (t + 1)).2.1),
          ((w (t + 2)).1, (w (t + 2)).2.1)} : Finset (Fin 4 × Fin n)) ∈ G.edges := by
      intro t
      have ⟨hadj_t, hp_t⟩ := hw_step t
      have ⟨hadj_t1, hp_t1⟩ := hw_step (t + 1)
      have ht11 : t + 1 + 1 = t + 2 := by fin_cases t <;> decide
      rw [ht11] at hadj_t1 hp_t1
      have hy_t : (w t).2.2 = (w (t + 1)).2.1 ∧
          ({((w t).1, (w t).2.1), ((w t).1 + 1, (w t).2.2),
            ((w t).1 + 2, (w (t + 1)).2.2)} : Finset _) ∈ G.edges := by
        rcases hadj_t with ⟨h1, _, _⟩ | ⟨_, h2, he⟩ | ⟨h1, _, _⟩
        · exact absurd (h1.trans hp_t) (fin4_ne_add_one _)
        · exact ⟨h2, he⟩
        · have : (w t).1 = (w t).1 + 1 + 1 := h1.trans (congrArg (· + 1) hp_t)
          exact absurd this.symm (fin4_add_one_add_one_ne _)
      have hy_t1 : (w (t + 1)).2.2 = (w (t + 2)).2.1 := by
        rcases hadj_t1 with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
        · exact absurd (h1.trans hp_t1) (fin4_ne_add_one _)
        · exact h2
        · have : (w (t + 1)).1 = (w (t + 1)).1 + 1 + 1 := h1.trans (congrArg (· + 1) hp_t1)
          exact absurd this.symm (fin4_add_one_add_one_ne _)
      refine ⟨hy_t.1, ?_⟩
      have hp2 : (w (t + 2)).1 = (w t).1 + 2 := by
        rw [hw_part (t + 2), hw_part t]
        exact fin4_add_add_two (w 0).1 t
      rw [hp_t, hp2, ← hy_t.1, ← hy_t1]
      exact hy_t.2
    let S : Finset (Fin 4 × Fin n) := Finset.univ.image fun t : Fin 4 ↦ ((w t).1, (w t).2.1)
    have hwinj : Function.Injective (fun t : Fin 4 ↦ ((w t).1, (w t).2.1)) := fun t₁ t₂ hEq ↦ by
      have hp := congrArg Prod.fst hEq
      rw [hw_part t₁, hw_part t₂] at hp
      exact fin4_add_left_cancel hp
    have hS_part : IsPartiteSubset S := fun a ha b hb h1 ↦ by
      obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp hb
      rw [hw_part t₁, hw_part t₂] at h1
      rw [fin4_add_left_cancel h1]
    have hS_card : S.card = 4 := by
      rw [Finset.card_image_of_injective _ hwinj, Finset.card_univ, Fintype.card_fin]
    refine ⟨S, hS_part, hS_card, fun e heS he3 ↦ ?_⟩
    have hc_diff : (S \ e).card = 1 := by
      rw [Finset.card_sdiff_of_subset heS, hS_card, he3]
    obtain ⟨p_out, hp_out⟩ := Finset.card_eq_one.mp hc_diff
    have hp_in_S : p_out ∈ S := (Finset.mem_sdiff.mp (by rw [hp_out]; simp)).1
    obtain ⟨t_out, _, rfl⟩ := Finset.mem_image.mp hp_in_S
    let t₀ := t_out + 1
    have he_eq : e = {((w t₀).1, (w t₀).2.1), ((w (t₀ + 1)).1, (w (t₀ + 1)).2.1),
        ((w (t₀ + 2)).1, (w (t₀ + 2)).2.1)} := by
      have he_sdiff : e = S \ {((w t_out).1, (w t_out).2.1)} := by
        rw [← hp_out, Finset.sdiff_sdiff_eq_self heS]
      rw [he_sdiff]
      ext p
      simp only [S, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro ⟨⟨t, rfl⟩, hne⟩
        have ht_ne : t ≠ t_out := fun h ↦ hne (congrArg (fun s : Fin 4 ↦ ((w s).1, (w s).2.1)) h)
        have hcases : t = t₀ ∨ t = t₀ + 1 ∨ t = t₀ + 2 := by
          dsimp only [t₀]; revert ht_ne; fin_cases t <;> fin_cases t_out <;> decide
        rcases hcases with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · have hne_t : t₀ ≠ t_out ∧ t₀ + 1 ≠ t_out ∧ t₀ + 2 ≠ t_out := by
          dsimp only [t₀]; fin_cases t_out <;> decide
        rintro (rfl | rfl | rfl)
        · exact ⟨⟨t₀, rfl⟩, fun h ↦ hne_t.1 (hwinj h)⟩
        · exact ⟨⟨t₀ + 1, rfl⟩, fun h ↦ hne_t.2.1 (hwinj h)⟩
        · exact ⟨⟨t₀ + 2, rfl⟩, fun h ↦ hne_t.2.2 (hwinj h)⟩
    rw [he_eq]
    exact (hw_edge t₀).2
  · -- Backward: a partite 4-clique in `G` yields an induced 4-cycle in `dvwGraph G`
    rintro ⟨S, hS_part, hS_card, hS_clq⟩
    have himg : S.image Prod.fst = Finset.univ :=
      Finset.eq_univ_of_card _ (hS_part.card_image_fst.trans hS_card)
    have hex : ∀ i : Fin 4, ∃ x : Fin n, (i, x) ∈ S := fun i ↦ by
      obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ i)
      exact ⟨p.2, by rwa [← p.eta, hp1] at hp⟩
    let xFn : Fin 4 → Fin n := fun i ↦ (hex i).choose
    have hx_mem : ∀ i : Fin 4, (i, xFn i) ∈ S := fun i ↦ (hex i).choose_spec
    let f : Fin 4 → Fin 4 × Fin n × Fin n := fun i ↦ (i, xFn i, xFn (i + 1))
    have hfinj : Function.Injective f := fun i j h ↦ congrArg Prod.fst h
    have htriple_mem : ∀ i : Fin 4,
        ({(i, xFn i), (i + 1, xFn (i + 1)), (i + 2, xFn (i + 2))} : Finset _) ∈ G.edges := by
      intro i
      have hsub : ({(i, xFn i), (i + 1, xFn (i + 1)), (i + 2, xFn (i + 2))} : Finset _) ⊆ S := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hx_mem i
        · rcases Finset.mem_insert.mp hp' with rfl | hp''
          · exact hx_mem (i + 1)
          · rw [Finset.mem_singleton.mp hp'']; exact hx_mem (i + 2)
      have hcard3 : ({(i, xFn i), (i + 1, xFn (i + 1)), (i + 2, xFn (i + 2))} : Finset _).card =
          3 := by
        have h01 : ((i, xFn i) : Fin 4 × Fin n) ≠ (i + 1, xFn (i + 1)) :=
          fun h ↦ fin4_ne_add_one i (congrArg Prod.fst h)
        have h02 : ((i, xFn i) : Fin 4 × Fin n) ≠ (i + 2, xFn (i + 2)) :=
          fun h ↦ (fin4_add_two_ne i).1 (congrArg Prod.fst h).symm
        have h12 : ((i + 1, xFn (i + 1)) : Fin 4 × Fin n) ≠ (i + 2, xFn (i + 2)) :=
          fun h ↦ (fin4_add_two_ne i).2.1 (congrArg Prod.fst h).symm
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
      exact hS_clq _ hsub hcard3
    refine ⟨{
      toFun := f
      inj' := hfinj
      map_rel_iff' := fun {a b} ↦ by
        rw [cycleGraph_four_adj_iff]
        change (dvwGraph G).Adj (f a) (f b) ↔ _
        dsimp only [dvwGraph, dvwAdj, f]
        constructor
        · rintro (⟨rfl, hne, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩)
          · exact absurd rfl hne
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · have ha11 : a + 1 + 1 = a + 2 := by fin_cases a <;> decide
            exact Or.inr (Or.inl ⟨rfl, rfl, ha11 ▸ htriple_mem a⟩)
          · have hb11 : b + 1 + 1 = b + 2 := by fin_cases b <;> decide
            exact Or.inr (Or.inr ⟨rfl, rfl, hb11 ▸ htriple_mem b⟩) }⟩

/-! ### 5. Row-Major `Fin (4 * (n * n))` Transport and Sorted Edge Codes -/

/-- Row-major equivalence `(i, (x, y)) ↦ i * n^2 + (x * n + y)` between
`Fin 4 × Fin n × Fin n` and `Fin (4 * (n * n))`. -/
@[expose] def dvwVertexEquiv (n : ℕ) : (Fin 4 × Fin n × Fin n) ≃ Fin (4 * (n * n)) :=
  ((Equiv.refl (Fin 4)).prodCongr (prodFinEquiv n n)).trans (partiteVertexEquiv 4 (n * n))

/-- Explicit value formula
`(dvwVertexEquiv n (i, x, y)).val = i.val * (n * n) + (x.val * n + y.val)`. -/
@[simp] theorem val_dvwVertexEquiv {n : ℕ} (i : Fin 4) (x y : Fin n) :
    (dvwVertexEquiv n (i, x, y)).val = i.val * (n * n) + (x.val * n + y.val) := rfl

/-- Transport of `dvwGraph G` onto `Fin (4 * (n * n))` along `dvwVertexEquiv n`. -/
@[expose] def dvwFinGraph {n : ℕ} (G : PartiteHypergraph 3 4 (Fin n)) :
    SimpleGraph (Fin (4 * (n * n))) where
  Adj u v := (dvwGraph G).Adj ((dvwVertexEquiv n).symm u) ((dvwVertexEquiv n).symm v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ (dvwGraph G).loopless.irrefl _ h⟩

instance instDecidableRelDvwFinGraphAdj {n : ℕ} (G : PartiteHypergraph 3 4 (Fin n)) :
    DecidableRel (dvwFinGraph G).Adj :=
  fun u v ↦ instDecidableRelDvwGraphAdj G ((dvwVertexEquiv n).symm u) ((dvwVertexEquiv n).symm v)

/-- Graph isomorphism `dvwGraph G ≃g dvwFinGraph G`. -/
@[expose] def dvwGraphIso {n : ℕ} (G : PartiteHypergraph 3 4 (Fin n)) :
    dvwGraph G ≃g dvwFinGraph G where
  toEquiv := dvwVertexEquiv n
  map_rel_iff' := by intro a b; simp [dvwFinGraph]

/-- `dvwFinGraph G` is `((n - 1) + lam)`-regular whenever `1 ≤ n` and `G` is `(2, lam)`-regular. -/
theorem dvwFinGraph_isRegularOfDegree {n lam : ℕ} (hn : 1 ≤ n)
    {G : PartiteHypergraph 3 4 (Fin n)} (hG : G.IsRegular lam) :
    (dvwFinGraph G).IsRegularOfDegree ((n - 1) + lam) := by
  intro v
  let u := (dvwVertexEquiv n).symm v
  have hv : v = dvwGraphIso G u := (Equiv.apply_symm_apply (dvwVertexEquiv n) v).symm
  rw [hv, (dvwGraphIso G).degree_eq u]
  exact dvwGraph_isRegularOfDegree hn hG u

/-- `(dvwFinGraph G).HasInducedCycle 4 ↔ G.HasPartiteClique`. -/
theorem hasInducedCycle_four_dvwFinGraph_iff {n : ℕ} (G : PartiteHypergraph 3 4 (Fin n)) :
    (dvwFinGraph G).HasInducedCycle 4 ↔ G.HasPartiteClique :=
  (dvwGraphIso G).symm.hasInducedCycle_iff.trans (hasInducedCycle_four_dvwGraph_iff G)

/-- Explicit `O(n^3)` ascending list of base-`N_out` edge codes `u + N_out * v` (`u < v`) of
`dvwFinGraph G`. -/
@[expose] def dvwCandidateEdges (n : ℕ) (G : PartiteHypergraph 3 4 (Fin n)) : List ℕ :=
  let N_out := 4 * (n * n)
  (List.finRange N_out).flatMap fun v ↦
    let p := (dvwVertexEquiv n).symm v
    let j := p.1
    let xp := p.2.1
    let yp := p.2.2
    let blkA : List ℕ :=
      if j = 3 then
        ((List.finRange n).filter fun z ↦
          ({(3, xp), (0, yp), (1, z)} : Finset (Fin 4 × Fin n)) ∈ G.edges).map fun z ↦
            (yp.val * n + z.val) + N_out * v.val
      else []
    let blkB : List ℕ :=
      if 1 ≤ j.val then
        ((List.finRange n).filter fun w ↦
          ({(j - 1, w), (j, xp), (j + 1, yp)} : Finset (Fin 4 × Fin n)) ∈ G.edges).map fun w ↦
            ((j.val - 1) * (n * n) + (w.val * n + xp.val)) + N_out * v.val
      else []
    let blkC : List ℕ :=
      ((List.finRange n).filter fun x ↦ x.val < xp.val).map fun x ↦
        (j.val * (n * n) + (x.val * n + yp.val)) + N_out * v.val
    blkA ++ blkB ++ blkC

private lemma pairwise_lt_of_pairwise_le_of_nodup :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => .nil
  | a :: l, hle, hnd => by
    obtain ⟨ha_le, hp_le⟩ := List.pairwise_cons.mp hle
    obtain ⟨ha_not, hp_nd⟩ := List.nodup_cons.mp hnd
    exact List.pairwise_cons.mpr
      ⟨fun b hb ↦ lt_of_le_of_ne (ha_le b hb) fun hEq ↦ ha_not (hEq ▸ hb),
       pairwise_lt_of_pairwise_le_of_nodup hp_le hp_nd⟩

private lemma pairwise_finRange_lt : ∀ m : ℕ, (List.finRange m).Pairwise (· < ·)
  | 0 => .nil
  | m + 1 => by
    rw [List.finRange_succ, List.pairwise_cons]
    refine ⟨fun x hx ↦ ?_,
      (pairwise_finRange_lt m).map Fin.succ fun a b h ↦ Fin.succ_lt_succ_iff.mpr h⟩
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.zero_lt_succ y.val

private lemma eq_of_pairwise_lt_iff_mem :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hm => absurd ((hm b).mpr (by simp)) (List.not_mem_nil)
  | a :: _, [], _, _, hm => absurd ((hm a).mp (by simp)) (List.not_mem_nil)
  | a :: l₁, b :: l₂, .cons ha₁ hp₁, .cons hb₂ hp₂, hm => by
    have ha_in : a ∈ b :: l₂ := (hm a).mp (by simp)
    have hb_in : b ∈ a :: l₁ := (hm b).mpr (by simp)
    have hab : a = b := by
      rcases List.mem_cons.mp ha_in with rfl | ha_tl
      · rfl
      · rcases List.mem_cons.mp hb_in with rfl | hb_tl
        · rfl
        · exact absurd (lt_trans (ha₁ b hb_tl) (hb₂ a ha_tl)) (lt_irrefl a)
    subst hab
    refine congrArg (a :: ·) (eq_of_pairwise_lt_iff_mem hp₁ hp₂ fun x ↦ ?_)
    constructor
    · intro hx
      rcases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem a hx)) with rfl | h
      · exact absurd (ha₁ x hx) (lt_irrefl x)
      · exact h
    · intro hx
      rcases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem a hx)) with rfl | h
      · exact absurd (hb₂ x hx) (lt_irrefl x)
      · exact h

private lemma pairwise_lt_flatMap {α : Type*} (f : α → List ℕ) :
    ∀ {l : List α}, (∀ x ∈ l, (f x).Pairwise (· < ·)) →
      l.Pairwise (fun x y ↦ ∀ a ∈ f x, ∀ b ∈ f y, a < b) →
      (l.flatMap f).Pairwise (· < ·)
  | [], _, _ => .nil
  | x :: xs, hinner, .cons hcross hrest => by
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hinner x (by simp),
      pairwise_lt_flatMap f (fun y hy ↦ hinner y (List.mem_cons_of_mem x hy)) hrest,
      fun a ha b hb ↦ ?_⟩
    obtain ⟨y, hy, hby⟩ := List.mem_flatMap.mp hb
    exact hcross y hy a ha b hby

/-- The sorted edge-code list of `simpleGraphToUniform2 (dvwFinGraph G)` coincides identically with
`dvwCandidateEdges n G`. -/
theorem sortedCodes_dvwFinGraph_eq (n : ℕ) (G : PartiteHypergraph 3 4 (Fin n)) :
    let N_out := 4 * (n * n)
    (((simpleGraphToUniform2 (dvwFinGraph G)).edges.image fun e ↦
      listBaseCode N_out (edgeSortedList e)).sort (· ≤ ·)) = dvwCandidateEdges n G := by
  intro N_out
  let S := (simpleGraphToUniform2 (dvwFinGraph G)).edges.image fun e ↦
    listBaseCode N_out (edgeSortedList e)
  have hpS : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
    pairwise_lt_of_pairwise_le_of_nodup (Finset.pairwise_sort S (· ≤ ·)) (Finset.sort_nodup S (· ≤
      ·))
  have hpCand : (dvwCandidateEdges n G).Pairwise (· < ·) := by
    dsimp only [dvwCandidateEdges]
    refine pairwise_lt_flatMap _ ?_ ?_
    · intro v _
      let p := (dvwVertexEquiv n).symm v
      let j := p.1; let xp := p.2.1; let yp := p.2.2
      have hyp_nn : ∀ z : Fin n, yp.val * n + z.val < n * n := fun z ↦ by
        calc yp.val * n + z.val < yp.val * n + n := Nat.add_lt_add_left z.isLt _
          _ = (yp.val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt yp.isLt)
      have hwx_nn : ∀ w : Fin n, w.val * n + xp.val < n * n := fun w ↦ by
        calc w.val * n + xp.val < w.val * n + n := Nat.add_lt_add_left xp.isLt _
          _ = (w.val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt w.isLt)
      have hpA : (if j = 3 then
          ((List.finRange n).filter fun z ↦
            ({(3, xp), (0, yp), (1, z)} : Finset _) ∈ G.edges).map fun z ↦
              (yp.val * n + z.val) + N_out * v.val else []).Pairwise (· < ·) := by
        split_ifs with hj3
        · refine ((pairwise_finRange_lt n).filter _).map _ fun z₁ z₂ hz ↦ ?_
          have : z₁.val < z₂.val := hz
          omega
        · exact List.Pairwise.nil
      have hpB : (if 1 ≤ j.val then
          ((List.finRange n).filter fun w ↦
            ({(j - 1, w), (j, xp), (j + 1, yp)} : Finset _) ∈ G.edges).map fun w ↦
              ((j.val - 1) * (n * n) + (w.val * n + xp.val)) + N_out * v.val else []).Pairwise
                (· < ·) := by
        split_ifs with hj1
        · refine ((pairwise_finRange_lt n).filter _).map _ fun w₁ w₂ hw ↦ ?_
          have hw' : w₁.val < w₂.val := hw
          have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) xp.isLt
          have hmul : w₁.val * n < w₂.val * n := Nat.mul_lt_mul_of_pos_right hw' hn_pos
          omega
        · exact List.Pairwise.nil
      have hpC : (((List.finRange n).filter fun x ↦ x.val < xp.val).map fun x ↦
          (j.val * (n * n) + (x.val * n + yp.val)) + N_out * v.val).Pairwise (· < ·) := by
        refine ((pairwise_finRange_lt n).filter _).map _ fun x₁ x₂ hx ↦ ?_
        have hx' : x₁.val < x₂.val := hx
        have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) xp.isLt
        have hmul : x₁.val * n < x₂.val * n := Nat.mul_lt_mul_of_pos_right hx' hn_pos
        omega
      have hpAB : List.Pairwise (· < ·)
          ((if j = 3 then
            ((List.finRange n).filter fun z ↦
              ({(3, xp), (0, yp), (1, z)} : Finset _) ∈ G.edges).map fun z ↦
                (yp.val * n + z.val) + N_out * v.val else []) ++
           (if 1 ≤ j.val then
            ((List.finRange n).filter fun w ↦
              ({(j - 1, w), (j, xp), (j + 1, yp)} : Finset _) ∈ G.edges).map fun w ↦
                ((j.val - 1) * (n * n) + (w.val * n + xp.val)) + N_out * v.val else [])) := by
        rw [List.pairwise_append]
        refine ⟨hpA, hpB, fun a ha b hb ↦ ?_⟩
        split_ifs at ha hb with hj3 hj1
        · obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha
          obtain ⟨w, _, rfl⟩ := List.mem_map.mp hb
          dsimp only [j, xp, yp, p] at hj3 hyp_nn ⊢
          have hj3_val : ((dvwVertexEquiv n).symm v).1.val = 3 := by rw [hj3]; rfl
          have hz_lt := hyp_nn z
          rw [hj3_val]; nlinarith
        · simp at hb
        · simp at ha
        · simp at ha
      rw [List.append_assoc]
      refine List.pairwise_append.mpr ⟨hpA, List.pairwise_append.mpr ⟨hpB, hpC, fun b hb c hc ↦ ?_⟩,
        fun a ha bc hbc ↦ ?_⟩
      · split_ifs at hb with hj1
        · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hb
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
          have hw_lt := hwx_nn w
          have hjm : (j.val - 1) * (n * n) + (n * n) = j.val * (n * n) := by
            calc (j.val - 1) * (n * n) + (n * n) = (j.val - 1 + 1) * (n * n) := by ring
              _ = j.val * (n * n) := by rw [Nat.sub_add_cancel hj1]
          dsimp only [j, xp, yp, p] at hw_lt hjm ⊢
          omega
        · simp at hb
      · rcases List.mem_append.mp hbc with hb | hc
        · exact (List.pairwise_append.mp hpAB).2.2 a ha bc hb
        · split_ifs at ha with hj3
          · obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
            dsimp only [j, xp, yp, p] at hj3 hyp_nn ⊢
            have hj3_val : ((dvwVertexEquiv n).symm v).1.val = 3 := by rw [hj3]; rfl
            have hz_lt := hyp_nn z
            rw [hj3_val]; nlinarith
          · simp at ha
    · refine (pairwise_finRange_lt N_out).imp_of_mem fun {v₁ v₂} _ _ hv12 a ha b hb ↦ ?_
      have hv_lt : v₁.val < v₂.val := hv12
      have ha_bound : a < N_out + N_out * v₁.val := by
        let p := (dvwVertexEquiv n).symm v₁
        rcases List.mem_append.mp ha with hab | hc
        · rcases List.mem_append.mp hab with ha' | hb'
          · split_ifs at ha' with hj3
            · obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha'
              have hz_lt : (dvwVertexEquiv n (0, p.2.2, z)).val < N_out :=
                (dvwVertexEquiv n (0, p.2.2, z)).isLt
              simp only [val_dvwVertexEquiv, Fin.val_zero, zero_mul, zero_add] at hz_lt
              dsimp only [N_out, p] at hz_lt ⊢; omega
            · simp at ha'
          · split_ifs at hb' with hj1
            · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hb'
              have hjm1 : (p.1 - 1).val = p.1.val - 1 := by
                have := hj1; generalize p.1 = q at *; fin_cases q <;> simp at *
              have hw_lt : (dvwVertexEquiv n (p.1 - 1, w, p.2.1)).val < N_out :=
                (dvwVertexEquiv n (p.1 - 1, w, p.2.1)).isLt
              simp only [val_dvwVertexEquiv, hjm1] at hw_lt
              dsimp only [N_out, p] at hw_lt ⊢; omega
            · simp at hb'
        · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
          have hx_lt : (dvwVertexEquiv n (p.1, x, p.2.2)).val < N_out :=
            (dvwVertexEquiv n (p.1, x, p.2.2)).isLt
          simp only [val_dvwVertexEquiv] at hx_lt
          dsimp only [N_out, p] at hx_lt ⊢; omega
      have hb_low : N_out * v₂.val ≤ b := by
        rcases List.mem_append.mp hb with hbb | hc
        · rcases List.mem_append.mp hbb with ha' | hb'
          · split_ifs at ha'
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha'; dsimp only [N_out] at *; omega
            · simp at ha'
          · split_ifs at hb'
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb'; dsimp only [N_out] at *; omega
            · simp at hb'
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; dsimp only [N_out] at *; omega
      calc a < N_out + N_out * v₁.val := ha_bound
        _ = N_out * (v₁.val + 1) := by ring
        _ ≤ N_out * v₂.val := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hv_lt)
        _ ≤ b := hb_low
  refine eq_of_pairwise_lt_iff_mem hpS hpCand fun c ↦ ?_
  rw [Finset.mem_sort]
  dsimp only [S, dvwCandidateEdges]
  simp only [Finset.mem_image, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨u, v, huv_ne, rfl⟩ :=
      Finset.card_eq_two.mp ((simpleGraphToUniform2 (dvwFinGraph G)).edge_card e he)
    wlog huv_lt : u < v generalizing u v
    · have hvu_lt : v < u := lt_of_le_of_ne (le_of_not_gt huv_lt) huv_ne.symm
      rw [Finset.pair_comm] at he ⊢
      exact this v u huv_ne.symm he hvu_lt
    have hadj : (dvwFinGraph G).Adj u v :=
      (mem_simpleGraphToUniform2_pair (dvwFinGraph G) huv_ne).mp he
    have hsorted : edgeSortedList ({u, v} : Finset (Fin N_out)) = [u.val, v.val] := by
      have hp1 : (edgeSortedList ({u, v} : Finset (Fin N_out))).Pairwise (· < ·) :=
        pairwise_lt_edgeSortedList _
      have hp2 : ([u.val, v.val] : List ℕ).Pairwise (· < ·) := by
        simpa [List.pairwise_cons] using huv_lt
      refine eq_of_pairwise_lt_iff_mem hp1 hp2 fun x ↦ ?_
      simp only [mem_edgeSortedList, Finset.mem_insert,
        Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨w, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨u, Or.inl rfl, rfl⟩
        · exact ⟨v, Or.inr rfl, rfl⟩
    have hcode : listBaseCode N_out (edgeSortedList ({u, v} : Finset (Fin N_out))) =
        u.val + N_out * v.val := by
      rw [hsorted]; simp
    rw [hcode]
    refine ⟨v, ?_⟩
    let p_u := (dvwVertexEquiv n).symm u
    let p_v := (dvwVertexEquiv n).symm v
    have hu_val : u.val = p_u.1.val * (n * n) + (p_u.2.1.val * n + p_u.2.2.val) := by
      conv_lhs => rw [← Equiv.apply_symm_apply (dvwVertexEquiv n) u]
      rfl
    have hv_val : v.val = p_v.1.val * (n * n) + (p_v.2.1.val * n + p_v.2.2.val) := by
      conv_lhs => rw [← Equiv.apply_symm_apply (dvwVertexEquiv n) v]
      rfl
    have huv_val_lt : u.val < v.val := huv_lt
    have hadj' : (dvwGraph G).Adj p_u p_v := hadj
    rcases hadj' with ⟨h1, h2, h3⟩ | ⟨h1, h2, heG⟩ | ⟨h1, h2, heG⟩
    · -- Block C: `p_u.1 = p_v.1`, `p_u.2.2 = p_v.2.2`, and `u < v` forces `p_u.2.1 < p_v.2.1`
      have hx_lt : p_u.2.1.val < p_v.2.1.val := by
        rw [hu_val, hv_val, h1, h3] at huv_val_lt
        by_contra hge
        have hle : p_v.2.1.val * n ≤ p_u.2.1.val * n :=
          Nat.mul_le_mul_right n (Nat.le_of_not_lt hge)
        omega
      refine List.mem_append_right _ (List.mem_map.mpr ⟨p_u.2.1, ?_, ?_⟩)
      · simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact hx_lt
      · rw [hu_val, h1, h3]
    · -- Block B: `p_v.1 = p_u.1 + 1` (`p_u.1 = p_v.1 - 1`), `u < v` forces `1 ≤ p_v.1.val`
      have hpu_eq : p_u.1 = p_v.1 - 1 := fin4_sub_eq_of_add_one h1
      have hpv_ge1 : 1 ≤ p_v.1.val := by
        by_contra hlt1
        have hpv0 : p_v.1 = 0 := Fin.ext (by omega)
        have hpu3 : p_u.1 = 3 := by rw [hpu_eq, hpv0]; decide
        have h1_lt : p_u.2.1.val * n + p_u.2.2.val < n * n := (prodFinEquiv n n p_u.2).isLt
        have h2_lt : p_v.2.1.val * n + p_v.2.2.val < n * n := (prodFinEquiv n n p_v.2).isLt
        rw [hu_val, hv_val, hpu3, hpv0] at huv_val_lt
        change 3 * (n * n) + _ < 0 * (n * n) + _ at huv_val_lt
        omega
      have hpjm1 : (p_v.1 - 1).val = p_v.1.val - 1 := by
        have := hpv_ge1; generalize p_v.1 = q at *; fin_cases q <;> simp at *
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      dsimp only [p_v] at hpv_ge1
      simp only [hpv_ge1, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      refine ⟨p_u.2.1, ?_, ?_⟩
      · have hsub1 := (fin4_sub_one_add p_v.1).1
        have hsub2 := (fin4_sub_one_add p_v.1).2
        rw [hpu_eq, hsub1, hsub2, h2] at heG
        exact heG
      · rw [hu_val, hpu_eq, hpjm1, h2]
    · -- Block A: `p_u.1 = p_v.1 + 1`, `u < v` forces `p_v.1 = 3` and `p_u.1 = 0`
      have hpv3 : p_v.1 = 3 := by
        by_contra hne3
        have hpv_lt3 : p_v.1.val < 3 := by
          have := p_v.1.isLt
          have : p_v.1.val ≠ 3 := fun h ↦ hne3 (Fin.ext h)
          omega
        have hpu_val : p_u.1.val = p_v.1.val + 1 := by
          rw [h1]; revert hpv_lt3; generalize p_v.1 = q; fin_cases q <;> simp
        have h1_lt : p_u.2.1.val * n + p_u.2.2.val < n * n := (prodFinEquiv n n p_u.2).isLt
        have h2_lt : p_v.2.1.val * n + p_v.2.2.val < n * n := (prodFinEquiv n n p_v.2).isLt
        rw [hu_val, hv_val, hpu_val] at huv_val_lt
        nlinarith
      have hpu0 : p_u.1 = 0 := by rw [h1, hpv3]; decide
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      have hpv3' : ((dvwVertexEquiv n).symm v).1 = 3 := hpv3
      simp only [hpv3', ↓reduceIte, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      refine ⟨p_u.2.2, ?_, ?_⟩
      · rw [hpv3] at heG
        exact heG
      · rw [hu_val, hpu0, ← h2]
        dsimp only [N_out, p_v]
        simp
  · rintro ⟨v, hmem⟩
    let p_v := (dvwVertexEquiv n).symm v
    have hv_eq : dvwVertexEquiv n p_v = v := Equiv.apply_symm_apply _ v
    have hv_val : v.val = p_v.1.val * (n * n) + (p_v.2.1.val * n + p_v.2.2.val) := by
      rw [← hv_eq]; rfl
    have hmk_edge : ∀ (u : Fin N_out), u.val < v.val → (dvwFinGraph G).Adj u v →
        ∃ e ∈ (simpleGraphToUniform2 (dvwFinGraph G)).edges,
          listBaseCode N_out (edgeSortedList e) = u.val + N_out * v.val := fun u huv_lt hadj ↦ by
      have huv_ne : u ≠ v := fun h ↦ Nat.ne_of_lt huv_lt (congrArg Fin.val h)
      have he : ({u, v} : Finset (Fin N_out)) ∈ (simpleGraphToUniform2 (dvwFinGraph G)).edges :=
        (mem_simpleGraphToUniform2_pair (dvwFinGraph G) huv_ne).mpr hadj
      have hsorted : edgeSortedList ({u, v} : Finset (Fin N_out)) = [u.val, v.val] := by
        have hp1 := pairwise_lt_edgeSortedList ({u, v} : Finset (Fin N_out))
        have hp2 : ([u.val, v.val] : List ℕ).Pairwise (· < ·) := by
          simpa [List.pairwise_cons] using huv_lt
        refine eq_of_pairwise_lt_iff_mem hp1 hp2 fun x ↦ ?_
        simp only [mem_edgeSortedList, Finset.mem_insert,
          Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨w, rfl | rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨u, Or.inl rfl, rfl⟩
          · exact ⟨v, Or.inr rfl, rfl⟩
      exact ⟨{u, v}, he, by rw [hsorted]; simp⟩
    rcases List.mem_append.mp hmem with hab | hc
    · rcases List.mem_append.mp hab with ha | hb
      · split_ifs at ha with hj3
        · obtain ⟨z, hz_f, rfl⟩ := List.mem_map.mp ha
          have heG := of_decide_eq_true (List.mem_filter.mp hz_f).2
          let u := dvwVertexEquiv n (0, p_v.2.2, z)
          have hu_val : u.val = p_v.2.2.val * n + z.val := by simp [u]
          have huv_lt : u.val < v.val := by
            have hz_lt : p_v.2.2.val * n + z.val < n * n :=
              (prodFinEquiv n n (p_v.2.2, z)).isLt
            have hj3_val : p_v.1.val = 3 := by rw [hj3]; rfl
            rw [hu_val, hv_val, hj3_val]; omega
          have hadj : (dvwFinGraph G).Adj u v := by
            dsimp only [dvwFinGraph]
            rw [Equiv.symm_apply_apply]
            refine Or.inr (Or.inr ⟨?_, rfl, ?_⟩)
            · change (0 : Fin 4) = p_v.1 + 1; rw [hj3]; decide
            · change ({(p_v.1, p_v.2.1), (p_v.1 + 1, p_v.2.2), (p_v.1 + 2, z)} : Finset _) ∈ G.edges
              rw [hj3]; exact heG
          rw [← hu_val]
          exact hmk_edge u huv_lt hadj
        · simp at ha
      · split_ifs at hb with hj1
        · obtain ⟨w, hw_f, rfl⟩ := List.mem_map.mp hb
          have heG := of_decide_eq_true (List.mem_filter.mp hw_f).2
          let u := dvwVertexEquiv n (p_v.1 - 1, w, p_v.2.1)
          have hjm1 : (p_v.1 - 1).val = p_v.1.val - 1 := by
            have := hj1; generalize p_v.1 = q at *; fin_cases q <;> simp at *
          have hu_val : u.val = (p_v.1.val - 1) * (n * n) + (w.val * n + p_v.2.1.val) := by
            simp [u, hjm1]
          have huv_lt : u.val < v.val := by
            have hw_lt : w.val * n + p_v.2.1.val < n * n :=
              (prodFinEquiv n n (w, p_v.2.1)).isLt
            have hjm : (p_v.1.val - 1) * (n * n) + (n * n) = p_v.1.val * (n * n) := by
              calc (p_v.1.val - 1) * (n * n) + (n * n) = (p_v.1.val - 1 + 1) * (n * n) := by ring
                _ = p_v.1.val * (n * n) := by rw [Nat.sub_add_cancel hj1]
            rw [hu_val, hv_val]; omega
          have hadj : (dvwFinGraph G).Adj u v := by
            dsimp only [dvwFinGraph]
            rw [Equiv.symm_apply_apply]
            have hsub1 := (fin4_sub_one_add p_v.1).1
            have hsub2 := (fin4_sub_one_add p_v.1).2
            refine Or.inr (Or.inl ⟨hsub1.symm, rfl, ?_⟩)
            change ({(p_v.1 - 1, w), ((p_v.1 - 1) + 1, p_v.2.1),
              ((p_v.1 - 1) + 2, p_v.2.2)} : Finset _) ∈ G.edges
            rwa [hsub1, hsub2]
          rw [← hu_val]
          exact hmk_edge u huv_lt hadj
        · simp at hb
    · obtain ⟨x, hx_f, rfl⟩ := List.mem_map.mp hc
      have hx_lt : x.val < p_v.2.1.val := of_decide_eq_true (List.mem_filter.mp hx_f).2
      let u := dvwVertexEquiv n (p_v.1, x, p_v.2.2)
      have hu_val : u.val = p_v.1.val * (n * n) + (x.val * n + p_v.2.2.val) := by simp [u]
      have huv_lt : u.val < v.val := by
        have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) p_v.2.1.isLt
        have hmul : x.val * n < p_v.2.1.val * n := Nat.mul_lt_mul_of_pos_right hx_lt hn_pos
        rw [hu_val, hv_val]; omega
      have hadj : (dvwFinGraph G).Adj u v := by
        dsimp only [dvwFinGraph]
        rw [Equiv.symm_apply_apply]
        exact Or.inl ⟨rfl, fun h ↦ Nat.ne_of_lt hx_lt (congrArg Fin.val h), rfl⟩
      rw [← hu_val]
      exact hmk_edge u huv_lt hadj

end Papers.arxiv_2505_17314

end
