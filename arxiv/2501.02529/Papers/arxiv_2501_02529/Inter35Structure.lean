module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shamik Ghosh, "Prime Multiple Missing Graphs", arXiv:2501.02529,
https://arxiv.org/abs/2501.02529 (published in Intelligent Computing, CompCom 2025, LNNS vol. 1423,
Springer, 2025, DOI: 10.1007/978-3-031-92602-0_11). Original paper copyright (c) 2025 Shamik Ghosh,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2501_02529.Defs

/-!
# Block Decomposition and Strip Structure of `G(3, 5, n) = G(3, n) ∩ G(5, n)`

Formalization of Section 6.1 of Shamik Ghosh,
*Prime Multiple Missing Graphs* (`arXiv:2501.02529`,
`PMMG_ArXive_new.tex`).

## Main declarations

* `Papers.arxiv_2501_02529.g35Graph`, `Papers.arxiv_2501_02529.g35Graph_def`,
  `Papers.arxiv_2501_02529.g35Graph_adj`, `Papers.arxiv_2501_02529.g35Graph_adj_iff`,
  `Papers.arxiv_2501_02529.g35Graph_adj_iff_mod4`,
  `Papers.arxiv_2501_02529.g35Graph_eq_pmmgInter`,
  `Papers.arxiv_2501_02529.isBipartiteWith_g35Graph`,
  `Papers.arxiv_2501_02529.isBipartite_g35Graph`,
  `Papers.arxiv_2501_02529.g35GraphInducedEmb`,
  `Papers.arxiv_2501_02529.g35Graph_eq_primeMultipleMissingGraph_three`:
  definition, bipartition, induced monotonicity, and the `n ≤ 12` equality `G(3, 5, n) = G(3, n)`.
* `Papers.arxiv_2501_02529.g35V1`, `Papers.arxiv_2501_02529.g35V2`,
  `Papers.arxiv_2501_02529.g35V3`, `Papers.arxiv_2501_02529.g35V31`,
  `Papers.arxiv_2501_02529.g35V32`,
  `Papers.arxiv_2501_02529.isIndepSet_g35V1_union_g35V2`,
  `Papers.arxiv_2501_02529.g35Graph_adj_v12_v3_iff`,
  `Papers.arxiv_2501_02529.g35Graph_adj_v3_iff`:
  vertex decomposition into `V₁ ∪ V₂` and `V₃`, independence of `V₁ ∪ V₂`, and adjacency rules.
* `Papers.arxiv_2501_02529.g35InitialPathSet`, `Papers.arxiv_2501_02529.g35StripSet`,
  `Papers.arxiv_2501_02529.g35InitialPathIso`, `Papers.arxiv_2501_02529.g35StripIso`,
  `Papers.arxiv_2501_02529.g35_v3_component_classification`,
  `Papers.arxiv_2501_02529.g35_v3_small_component_count`,
  `Papers.arxiv_2501_02529.g35_v3_has_p5_component`,
  `Papers.arxiv_2501_02529.g35_v3_no_p10_component_of_le_15`,
  `Papers.arxiv_2501_02529.g35_induce_v3_iso_pathGraph_nine`:
  strip decomposition of `V₃` for `n ≥ 16` and the `n ≤ 15` boundary counterexample (`P₉` at `13`).

## Source correspondence

* Section 6 (`secg35n`): `g35Graph` and basic API.
* Section 6.1: `g35Graph_eq_primeMultipleMissingGraph_three`,
  `isIndepSet_g35V1_union_g35V2`, `g35Graph_adj_v12_v3_iff`,
  `g35_v3_component_classification`, `g35_v3_small_component_count`,
  `g35_v3_has_p5_component`.

## Formalization Notes

* Section 6.1 asserts for `n > 12` that `V₃` has a `P₁₀` path component.
  For `n = 13, 14, 15` (`2n ≤ 30`), vertex `32` is absent, so the initial component has size `9`
  (`P₉` at `n = 13`; `{P₉, P₁}` at `n = 14, 15`); `16 ≤ n` is the sharp threshold (and `P₅` strips
  begin at `n ≥ 26`).
-/

@[expose] public section

namespace Papers.arxiv_2501_02529

open SimpleGraph

section G35Graph

/-- The intersection `G(3, 5, n) = G(3, n) ⊓ G(5, n)` on `evenVertexSet n`. -/
def g35Graph (n : ℕ) : SimpleGraph (evenVertexSet n) :=
  primeMultipleMissingGraph 3 n ⊓ primeMultipleMissingGraph 5 n

/-- Definitional expansion of `g35Graph`. -/
theorem g35Graph_def (n : ℕ) :
    g35Graph n = primeMultipleMissingGraph 3 n ⊓ primeMultipleMissingGraph 5 n := rfl

@[simp, grind =] theorem g35Graph_adj (n : ℕ) (a b : evenVertexSet n) : (g35Graph n).Adj a b ↔
    (primeMultipleMissingGraph 3 n).Adj a b ∧ (primeMultipleMissingGraph 5 n).Adj a b := Iff.rfl

/-- Representation of `g35Graph n` as `pmmgInter {3, 5} n`. -/
theorem g35Graph_eq_pmmgInter (n : ℕ) : g35Graph n = pmmgInter {3, 5} n :=
  (pmmgInter_pair 3 5 n).symm

/-- Adjacency characterization of `g35Graph` via `pmmgInterOddSet`. -/
theorem g35Graph_adj_iff (n : ℕ) (a b : evenVertexSet n) : (g35Graph n).Adj a b ↔
    a ≠ b ∧ (a.1 + b.1) / 2 ∈ pmmgInterOddSet {3, 5} n ∧
      Nat.dist a.1 b.1 / 2 ∈ pmmgInterOddSet {3, 5} n := by
  rw [g35Graph_eq_pmmgInter, pmmgInter_adj_iff]

/-- Modular adjacency characterization of `g35Graph`. -/
theorem g35Graph_adj_iff_mod4 {n : ℕ} (a b : evenVertexSet n) : (g35Graph n).Adj a b ↔
    (a.1 + b.1) % 4 = 2 ∧ ¬ isNonTrivialMultiple 3 ((a.1 + b.1) / 2) ∧
      ¬ isNonTrivialMultiple 3 (Nat.dist a.1 b.1 / 2) ∧
      ¬ isNonTrivialMultiple 5 ((a.1 + b.1) / 2) ∧
      ¬ isNonTrivialMultiple 5 (Nat.dist a.1 b.1 / 2) := by
  simp only [g35Graph_adj, primeMultipleMissingGraph_adj_iff_mod4]; tauto

/-- `g35Graph n` is a spanning subgraph of `primeMultipleMissingGraph 3 n`. -/
theorem g35Graph_le_three (n : ℕ) : g35Graph n ≤ primeMultipleMissingGraph 3 n := inf_le_left
/-- `g35Graph n` is a spanning subgraph of `primeMultipleMissingGraph 5 n`. -/
theorem g35Graph_le_five (n : ℕ) : g35Graph n ≤ primeMultipleMissingGraph 5 n := inf_le_right
/-- Decidable adjacency instance for `g35Graph`. -/
instance instDecidableRelG35GraphAdj (n : ℕ) : DecidableRel (g35Graph n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- `g35Graph n` is bipartite with canonical parts `evenPartX n` and `evenPartY n`. -/
theorem isBipartiteWith_g35Graph (n : ℕ) :
    (g35Graph n).IsBipartiteWith (evenPartX n) (evenPartY n) := by
  rw [g35Graph_eq_pmmgInter]; exact isBipartiteWith_pmmgInter {3, 5} n
/-- `g35Graph n` is bipartite. -/
theorem isBipartite_g35Graph (n : ℕ) : (g35Graph n).IsBipartite :=
  (isBipartiteWith_g35Graph n).isBipartite

/-- For `m ≤ n`, `g35Graph m` embeds as an induced subgraph into `g35Graph n`. -/
def g35GraphInducedEmb {m n : ℕ} (hmn : m ≤ n) : g35Graph m ↪g g35Graph n where
  toEmbedding := evenVertexSetIncl hmn
  map_rel_iff' := by simp only [g35Graph_adj_iff_mod4, evenVertexSetIncl_apply_val, implies_true]

@[simp] theorem g35GraphInducedEmb_apply_val {m n : ℕ} (hmn : m ≤ n) (v : evenVertexSet m) :
    (g35GraphInducedEmb hmn v).1 = v.1 := rfl

/-- Parity and range bounds for any element `v : evenVertexSet n`. -/
lemma evenVertexSet_props {n : ℕ} (v : evenVertexSet n) :
    v.1 % 2 = 0 ∧ 2 ≤ v.1 ∧ v.1 ≤ 2 * n :=
  ⟨Nat.even_iff.mp ((mem_evenVertexSet_iff n v.1).mp v.2).1,
    ((mem_evenVertexSet_iff n v.1).mp v.2).2⟩

private lemma not_ntm5_of_le24 {y : ℕ} (hy_odd : y % 2 = 1) (hy_le : y ≤ 24)
    (hnot3 : ¬ isNonTrivialMultiple 3 y) : ¬ isNonTrivialMultiple 5 y := by
  rw [isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 3)] at hnot3
  rw [isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 5)]; omega

/-- For `n ≤ 12`, `g35Graph n` coincides with `primeMultipleMissingGraph 3 n`. -/
theorem g35Graph_eq_primeMultipleMissingGraph_three {n : ℕ} (hn : n ≤ 12) :
    g35Graph n = primeMultipleMissingGraph 3 n := by
  ext a b; obtain ⟨_, _, _⟩ := evenVertexSet_props a; obtain ⟨_, _, _⟩ := evenVertexSet_props b
  rw [g35Graph_adj_iff_mod4, primeMultipleMissingGraph_adj_iff_mod4]
  refine ⟨fun ⟨h, h3s, h3d, _⟩ ↦ ⟨h, h3s, h3d⟩, fun ⟨hmod, h3s, h3d⟩ ↦ ⟨hmod, h3s, h3d,
    not_ntm5_of_le24 (by omega) (by omega) h3s, ?_⟩⟩
  rcases le_total a.1 b.1 with hle | hle <;>
    [have hd := Nat.dist_eq_sub_of_le hle; have hd := Nat.dist_eq_sub_of_le_right hle] <;>
    exact not_ntm5_of_le24 (by omega) (by omega) (hd ▸ h3d)

/-- For `n ≤ 24`, `g35Graph n` coincides with `nearGoldbachGraph n`. -/
theorem g35Graph_eq_nearGoldbachGraph {n : ℕ} (hn : n ≤ 24) :
    g35Graph n = nearGoldbachGraph n := (nearGoldbachGraph_eq_pmmg_three_five hn).symm

end G35Graph

section VertexPartitionAndBipartiteRule

/-- The subset `V₁ = {v ∈ evenVertexSet n | v ≡ 0 (mod 12)}` of `G(3, 5, n)`. -/
def g35V1 (n : ℕ) : Set (evenVertexSet n) := { v | v.1 % 12 = 0 }
theorem g35V1_def (n : ℕ) : g35V1 n = { v : evenVertexSet n | v.1 % 12 = 0 } := rfl
@[simp, grind =] theorem mem_g35V1_iff (n : ℕ) (v : evenVertexSet n) :
    v ∈ g35V1 n ↔ v.1 % 12 = 0 := Iff.rfl

/-- The subset `V₂ = {v ∈ evenVertexSet n | v ≡ 6 (mod 12)}` of `G(3, 5, n)`. -/
def g35V2 (n : ℕ) : Set (evenVertexSet n) := { v | v.1 % 12 = 6 }
theorem g35V2_def (n : ℕ) : g35V2 n = { v : evenVertexSet n | v.1 % 12 = 6 } := rfl
@[simp, grind =] theorem mem_g35V2_iff (n : ℕ) (v : evenVertexSet n) :
    v ∈ g35V2 n ↔ v.1 % 12 = 6 := Iff.rfl

/-- The subset `V₃ = {v ∈ evenVertexSet n | ¬ 6 ∣ v}` of vertices outside `V₁ ∪ V₂`. -/
def g35V3 (n : ℕ) : Set (evenVertexSet n) := { v | v.1 % 6 ≠ 0 }
theorem g35V3_def (n : ℕ) : g35V3 n = { v : evenVertexSet n | v.1 % 6 ≠ 0 } := rfl
@[simp, grind =] theorem mem_g35V3_iff (n : ℕ) (v : evenVertexSet n) :
    v ∈ g35V3 n ↔ v.1 % 6 ≠ 0 := Iff.rfl

/-- The subset `V₃₁ = {v ∈ evenVertexSet n | v ≡ 2 (mod 6)}`. -/
def g35V31 (n : ℕ) : Set (evenVertexSet n) := { v | v.1 % 6 = 2 }
theorem g35V31_def (n : ℕ) : g35V31 n = { v : evenVertexSet n | v.1 % 6 = 2 } := rfl
@[simp, grind =] theorem mem_g35V31_iff (n : ℕ) (v : evenVertexSet n) :
    v ∈ g35V31 n ↔ v.1 % 6 = 2 := Iff.rfl

/-- The subset `V₃₂ = {v ∈ evenVertexSet n | v ≡ 4 (mod 6)}`. -/
def g35V32 (n : ℕ) : Set (evenVertexSet n) := { v | v.1 % 6 = 4 }
theorem g35V32_def (n : ℕ) : g35V32 n = { v : evenVertexSet n | v.1 % 6 = 4 } := rfl
@[simp, grind =] theorem mem_g35V32_iff (n : ℕ) (v : evenVertexSet n) :
    v ∈ g35V32 n ↔ v.1 % 6 = 4 := Iff.rfl

/-- `g35V1 n` lies inside `evenPartX n`. -/
theorem g35V1_subset_evenPartX (n : ℕ) : g35V1 n ⊆ evenPartX n := fun _ hv ↦ by
  rw [mem_evenPartX_iff]; rw [mem_g35V1_iff] at hv; omega

/-- `g35V2 n` lies inside `evenPartY n`. -/
theorem g35V2_subset_evenPartY (n : ℕ) : g35V2 n ⊆ evenPartY n := fun _ hv ↦ by
  rw [mem_evenPartY_iff]; rw [mem_g35V2_iff] at hv; omega

/-- `g35V1 n` and `g35V2 n` are disjoint. -/
theorem disjoint_g35V1_g35V2 (n : ℕ) : Disjoint (g35V1 n) (g35V2 n) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by rw [mem_g35V1_iff] at h1; rw [mem_g35V2_iff] at h2; omega

/-- `g35V3 n` splits into `g35V31 n ∪ g35V32 n`. -/
theorem g35V3_eq_union (n : ℕ) : g35V3 n = g35V31 n ∪ g35V32 n := by
  ext v; obtain ⟨_, _, _⟩ := evenVertexSet_props v
  simp only [mem_g35V3_iff, Set.mem_union, mem_g35V31_iff, mem_g35V32_iff]; omega

/-- `g35V1 n ∪ g35V2 n` and `g35V3 n` are disjoint. -/
theorem disjoint_g35V12_g35V3 (n : ℕ) : Disjoint (g35V1 n ∪ g35V2 n) (g35V3 n) :=
  Set.disjoint_left.mpr fun _ h12 h3 ↦ by
    rcases h12 with h | h <;> simp only [mem_g35V1_iff, mem_g35V2_iff, mem_g35V3_iff] at * <;> omega

/-- `g35V1 n ∪ g35V2 n` and `g35V3 n` cover `evenVertexSet n`. -/
theorem g35V12_union_g35V3 (n : ℕ) : (g35V1 n ∪ g35V2 n) ∪ g35V3 n = Set.univ := by
  ext v; obtain ⟨_, _, _⟩ := evenVertexSet_props v
  simp only [Set.mem_union, mem_g35V1_iff, mem_g35V2_iff, mem_g35V3_iff, Set.mem_univ, iff_true]
  omega

/-- `g35V1 n ∪ g35V2 n` is an independent set in `g35Graph n`. -/
theorem isIndepSet_g35V1_union_g35V2 (n : ℕ) : (g35Graph n).IsIndepSet (g35V1 n ∪ g35V2 n) := by
  rintro a ha b hb _ hadj; rw [g35Graph_adj_iff_mod4] at hadj
  obtain ⟨_, _, _⟩ := evenVertexSet_props a; obtain ⟨_, _, _⟩ := evenVertexSet_props b
  have : a.1 % 6 = 0 := by rcases ha with h | h <;> simp at h <;> omega
  have : b.1 % 6 = 0 := by rcases hb with h | h <;> simp at h <;> omega
  rw [isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 3)] at hadj
  exact hadj.2.1 ⟨⟨(a.1 + b.1) / 6, by omega⟩, by omega⟩

private lemma ntm_div2_iff {p z : ℕ} (hz : z % 2 = 0) :
    isNonTrivialMultiple p (z / 2) ↔ isNonTrivialMultiple (2 * p) z := by
  simp only [isNonTrivialMultiple_iff]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, by rw [Nat.mul_assoc, ← h]; omega⟩,
    fun ⟨k, hk, h⟩ ↦ ⟨k, hk, by rw [h, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]⟩⟩

private lemma even_dist {a b : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0) : Nat.dist a b % 2 = 0 := by
  rcases le_total a b with h | h <;>
    [rw [Nat.dist_eq_sub_of_le h]; rw [Nat.dist_eq_sub_of_le_right h]] <;> omega

/-- Exact adjacency characterization between `x ∈ g35V1 n ∪ g35V2 n` and `y ∈ g35V3 n` in
opposite partite sets (`(x.1 + y.1) % 4 = 2`). -/
theorem g35Graph_adj_v12_v3_iff {n : ℕ} {x y : evenVertexSet n}
    (hx : x ∈ g35V1 n ∪ g35V2 n) (hy : y ∈ g35V3 n) (hopp : (x.1 + y.1) % 4 = 2) :
    (g35Graph n).Adj x y ↔
      ¬ isNonTrivialMultiple 10 (x.1 + y.1) ∧ ¬ isNonTrivialMultiple 10 (Nat.dist x.1 y.1) := by
  obtain ⟨hx_mem, _, _⟩ := evenVertexSet_props x; obtain ⟨hy_mem, _, _⟩ := evenVertexSet_props y
  rw [mem_g35V3_iff] at hy
  have : x.1 % 6 = 0 := by rcases hx with h | h <;> simp at h <;> omega
  have hsum_even : (x.1 + y.1) % 2 = 0 := by omega
  have hdist_even : Nat.dist x.1 y.1 % 2 = 0 := even_dist hx_mem hy_mem
  have h3s : ¬ isNonTrivialMultiple 3 ((x.1 + y.1) / 2) := by
    rw [ntm_div2_iff hsum_even, isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 6)]; omega
  have h3d : ¬ isNonTrivialMultiple 3 (Nat.dist x.1 y.1 / 2) := by
    rw [ntm_div2_iff hdist_even, isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 6)]
    rcases le_total x.1 y.1 with h | h <;>
      [rw [Nat.dist_eq_sub_of_le h]; rw [Nat.dist_eq_sub_of_le_right h]] <;> omega
  have h5s := (ntm_div2_iff (p := 5) hsum_even).not
  have h5d := (ntm_div2_iff (p := 5) hdist_even).not
  rw [g35Graph_adj_iff_mod4]
  exact ⟨fun h ↦ ⟨h5s.mp h.2.2.2.1, h5d.mp h.2.2.2.2⟩,
    fun h ↦ ⟨hopp, h3s, h3d, h5s.mpr h.1, h5d.mpr h.2⟩⟩

/-- Specialization of `g35Graph_adj_v12_v3_iff` to `x ∈ g35V1 n`. -/
theorem g35Graph_adj_v1_v3_iff {n : ℕ} {x y : evenVertexSet n}
    (hx : x ∈ g35V1 n) (hy : y ∈ g35V3 n ∩ evenPartY n) :
    (g35Graph n).Adj x y ↔
      ¬ isNonTrivialMultiple 10 (x.1 + y.1) ∧ ¬ isNonTrivialMultiple 10 (Nat.dist x.1 y.1) :=
  g35Graph_adj_v12_v3_iff (Or.inl hx) hy.1 (by
    have := (mem_evenPartX_iff n x).mp (g35V1_subset_evenPartX n hx)
    have := (mem_evenPartY_iff n y).mp hy.2; omega)

/-- Specialization of `g35Graph_adj_v12_v3_iff` to `x ∈ g35V2 n`. -/
theorem g35Graph_adj_v2_v3_iff {n : ℕ} {x y : evenVertexSet n}
    (hx : x ∈ g35V2 n) (hy : y ∈ g35V3 n ∩ evenPartX n) :
    (g35Graph n).Adj x y ↔
      ¬ isNonTrivialMultiple 10 (x.1 + y.1) ∧ ¬ isNonTrivialMultiple 10 (Nat.dist x.1 y.1) :=
  g35Graph_adj_v12_v3_iff (Or.inr hx) hy.1 (by
    have := (mem_evenPartY_iff n x).mp (g35V2_subset_evenPartY n hx)
    have := (mem_evenPartX_iff n y).mp hy.2; omega)

/-- Exact characterization of adjacency inside `g35V3 n`. -/
theorem g35Graph_adj_v3_iff {n : ℕ} {u v : evenVertexSet n}
    (hu : u ∈ g35V3 n) (hv : v ∈ g35V3 n) :
    (g35Graph n).Adj u v ↔
      (u.1 = 2 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 2) ∨
        (u.1 % 6 = v.1 % 6 ∧ Nat.dist u.1 v.1 = 6 ∧ ¬ isNonTrivialMultiple 10 (u.1 + v.1)) := by
  obtain ⟨hu_mem, _, _⟩ := evenVertexSet_props u; obtain ⟨hv_mem, _, _⟩ := evenVertexSet_props v
  rw [mem_g35V3_iff] at hu hv
  have hsum_even : (u.1 + v.1) % 2 = 0 := by omega
  have hdist_even : Nat.dist u.1 v.1 % 2 = 0 := even_dist hu_mem hv_mem
  rw [g35Graph_adj_iff_mod4, ntm_div2_iff hsum_even, ntm_div2_iff hdist_even,
    ntm_div2_iff hsum_even, ntm_div2_iff hdist_even,
    isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 6),
    isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 6)]
  simp only [Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨_, h6s, h6d, h10s, _⟩
    by_cases h6 : u.1 % 6 = v.1 % 6
    · refine Or.inr (Or.inr ⟨h6, ?_, h10s⟩)
      rcases le_total u.1 v.1 with huv | hvu <;>
        [rw [Nat.dist_eq_sub_of_le huv] at h6d ⊢;
          rw [Nat.dist_eq_sub_of_le_right hvu] at h6d ⊢] <;> omega
    · have hsum6 : (u.1 + v.1) % 6 = 0 := by omega
      have hle6 : u.1 + v.1 ≤ 6 := by by_contra hgt; exact h6s ⟨hsum6, by omega⟩
      have h24 : (u.1 = 2 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 2) := by omega
      exact h24.elim Or.inl (Or.inr ∘ Or.inl)
  · rintro (⟨hu2, hv4⟩ | ⟨hu4, hv2⟩ | ⟨h6, hd6, h10s⟩)
    · rw [hu2, hv4]; decide
    · rw [hu4, hv2]; decide
    · have : u.1 = v.1 + 6 ∨ v.1 = u.1 + 6 := by
        rcases le_total u.1 v.1 with huv | hvu <;>
          [rw [Nat.dist_eq_sub_of_le huv] at hd6; rw [Nat.dist_eq_sub_of_le_right hvu] at hd6] <;>
          omega
      refine ⟨by omega, fun ⟨h, _⟩ ↦ by omega, fun ⟨h, _⟩ ↦ by omega, h10s,
        by rw [hd6]; decide⟩

end VertexPartitionAndBipartiteRule

section InitialPathAndStrips

/-- The initial path vertex set `P₀ = {32, 26, 20, 14, 8, 2, 4, 10, 16, 22}` in `G(3, 5, n)`. -/
def g35InitialPathSet (n : ℕ) : Set (evenVertexSet n) :=
  { v | v.1 ∈ ({32, 26, 20, 14, 8, 2, 4, 10, 16, 22} : Set ℕ) }

theorem g35InitialPathSet_def (n : ℕ) : g35InitialPathSet n =
    { v : evenVertexSet n | v.1 ∈ ({32, 26, 20, 14, 8, 2, 4, 10, 16, 22} : Set ℕ) } := rfl

@[simp, grind =] theorem mem_g35InitialPathSet_iff (n : ℕ) (v : evenVertexSet n) :
    v ∈ g35InitialPathSet n ↔ v.1 = 32 ∨ v.1 = 26 ∨ v.1 = 20 ∨ v.1 = 14 ∨ v.1 = 8 ∨
      v.1 = 2 ∨ v.1 = 4 ∨ v.1 = 10 ∨ v.1 = 16 ∨ v.1 = 22 := Iff.rfl

/-- `g35InitialPathSet n` is contained in `g35V3 n`. -/
theorem g35InitialPathSet_subset_g35V3 (n : ℕ) : g35InitialPathSet n ⊆ g35V3 n := fun v hv ↦ by
  rw [mem_g35V3_iff]; rw [mem_g35InitialPathSet_iff] at hv; omega

/-- A strip set `{z, z + 6, z + 12, z + 18, z + 24} ∩ evenVertexSet n`. -/
def g35StripSet (n z : ℕ) : Set (evenVertexSet n) := { v | ∃ i < 5, v.1 = z + 6 * i }
theorem g35StripSet_def (n z : ℕ) :
    g35StripSet n z = { v : evenVertexSet n | ∃ i < 5, v.1 = z + 6 * i } := rfl
@[simp, grind =] theorem mem_g35StripSet_iff (n z : ℕ) (v : evenVertexSet n) :
    v ∈ g35StripSet n z ↔ ∃ i < 5, v.1 = z + 6 * i := Iff.rfl

/-- When `z % 6 ≠ 0`, `g35StripSet n z` is contained in `g35V3 n`. -/
theorem g35StripSet_subset_g35V3 {n z : ℕ} (hz6 : z % 6 ≠ 0) :
    g35StripSet n z ⊆ g35V3 n := fun v hv ↦ by
  rw [mem_g35V3_iff]; rcases (mem_g35StripSet_iff n z v).mp hv with ⟨i, _, hi⟩; omega

/-- Boolean adjacency checker on `ℕ` for `g35Graph n`. -/
def natAdj35Bool (a b : ℕ) : Bool :=
  (a + b) % 4 == 2 && !(6 ∣ a + b && 6 < a + b) && !(6 ∣ Nat.dist a b && 6 < Nat.dist a b) &&
    !(10 ∣ a + b && 10 < a + b) && !(10 ∣ Nat.dist a b && 10 < Nat.dist a b)

/-- Definitional expansion of `natAdj35Bool`. -/
theorem natAdj35Bool_def (a b : ℕ) :
    natAdj35Bool a b =
      ((a + b) % 4 == 2 && !(6 ∣ a + b && 6 < a + b) &&
        !(6 ∣ Nat.dist a b && 6 < Nat.dist a b) &&
        !(10 ∣ a + b && 10 < a + b) && !(10 ∣ Nat.dist a b && 10 < Nat.dist a b)) := rfl

/-- Characterization of adjacency in `g35Graph n` via `natAdj35Bool`. -/
lemma g35Graph_adj_iff_natAdj35Bool {n : ℕ} (a b : evenVertexSet n) :
    (g35Graph n).Adj a b ↔ natAdj35Bool a.1 b.1 = true := by
  obtain ⟨ha, _, _⟩ := evenVertexSet_props a; obtain ⟨hb, _, _⟩ := evenVertexSet_props b
  rw [g35Graph_adj_iff_mod4, ntm_div2_iff (by omega), ntm_div2_iff (even_dist ha hb),
    ntm_div2_iff (by omega), ntm_div2_iff (even_dist ha hb),
    isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 6),
    isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 6),
    isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 10),
    isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 10)]
  simp only [natAdj35Bool, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto

/-- The `i`-th vertex value along the initial `10`-vertex path `P₀` of `G(3, 5, n)`. -/
def initPathVal (i : Fin 10) : ℕ := match i.val with
  | 0 => 32 | 1 => 26 | 2 => 20 | 3 => 14 | 4 => 8
  | 5 => 2  | 6 => 4  | 7 => 10 | 8 => 16 | _ => 22

/-- The index in `Fin 10` corresponding to a vertex value on `P₀`. -/
def initPathIdx (v : ℕ) : Fin 10 := match v with
  | 32 => 0 | 26 => 1 | 20 => 2 | 14 => 3 | 8 => 4
  | 2 => 5  | 4 => 6  | 10 => 7 | 16 => 8 | _ => 9

private lemma initPathVal_props :
    ∀ i : Fin 10, (initPathVal i % 2 = 0 ∧ 2 ≤ initPathVal i ∧ initPathVal i ≤ 32) ∧
      (initPathVal i = 32 ∨ initPathVal i = 26 ∨ initPathVal i = 20 ∨ initPathVal i = 14 ∨
        initPathVal i = 8 ∨ initPathVal i = 2 ∨ initPathVal i = 4 ∨ initPathVal i = 10 ∨
        initPathVal i = 16 ∨ initPathVal i = 22) ∧
      initPathIdx (initPathVal i) = i ∧ initPathVal i % 6 ≠ 0 := by decide

private lemma initPathVal_adj_iff :
    ∀ i j : Fin 10, natAdj35Bool (initPathVal i) (initPathVal j) =
      decide (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by decide

/-- Right inverse property of `initPathVal` and `initPathIdx` on `g35InitialPathSet n`. -/
lemma initPathIdx_val_eq {n : ℕ} {v : evenVertexSet n} (hv : v ∈ g35InitialPathSet n) :
    initPathVal (initPathIdx v.1) = v.1 := by
  rcases (mem_g35InitialPathSet_iff n v).mp hv with
    h | h | h | h | h | h | h | h | h | h <;> simp [h, initPathIdx, initPathVal]

/-- For `16 ≤ n`, `(g35Graph n).induce (g35InitialPathSet n) ≃g pathGraph 10`. -/
def g35InitialPathIso {n : ℕ} (hn : 16 ≤ n) :
    (g35Graph n).induce (g35InitialPathSet n) ≃g pathGraph 10 where
  toFun v := match v.1.1 with
    | 32 => 0 | 26 => 1 | 20 => 2 | 14 => 3 | 8 => 4
    | 2 => 5  | 4 => 6  | 10 => 7 | 16 => 8 | _ => 9
  invFun i := ⟨⟨match i.val with
    | 0 => 32 | 1 => 26 | 2 => 20 | 3 => 14 | 4 => 8
    | 5 => 2  | 6 => 4  | 7 => 10 | 8 => 16 | _ => 22, by
      have hk := (initPathVal_props i).1
      rw [mem_evenVertexSet_iff, Nat.even_iff]; exact ⟨hk.1, hk.2.1, hk.2.2.trans (by omega)⟩⟩,
    by exact (mem_g35InitialPathSet_iff n _).mpr (initPathVal_props i).2.1⟩
  left_inv v := by exact Subtype.ext (Subtype.ext (initPathIdx_val_eq v.2))
  right_inv i := by exact (initPathVal_props i).2.2.1
  map_rel_iff' {a b} := by
    change (pathGraph 10).Adj (initPathIdx a.1.1) (initPathIdx b.1.1) ↔ (g35Graph n).Adj a.1 b.1
    rw [pathGraph_adj, g35Graph_adj_iff_natAdj35Bool]
    conv_rhs => rw [← initPathIdx_val_eq a.2, ← initPathIdx_val_eq b.2]
    rw [initPathVal_adj_iff, decide_eq_true_iff]

/-- No edge in `g35Graph n` connects `g35InitialPathSet n` to `g35V3 n \ g35InitialPathSet n`. -/
theorem g35InitialPathSet_isolated_in_v3 (n : ℕ) {u v : evenVertexSet n}
    (hu : u ∈ g35InitialPathSet n) (hv : v ∈ g35V3 n \ g35InitialPathSet n) :
    ¬ (g35Graph n).Adj u v := by
  intro hadj; rw [g35Graph_adj_v3_iff (g35InitialPathSet_subset_g35V3 n hu) hv.1] at hadj
  have hv_not := hv.2; rw [mem_g35InitialPathSet_iff] at hu hv_not
  obtain ⟨_, _, _⟩ := evenVertexSet_props v; have := (mem_g35V3_iff n v).mp hv.1
  rcases hadj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hd6, h10s⟩
  · exact hv_not (by omega)
  · exact hv_not (by omega)
  · rw [isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 10)] at h10s
    rcases le_total u.1 v.1 with huv | hvu <;>
      [rw [Nat.dist_eq_sub_of_le huv] at hd6; rw [Nat.dist_eq_sub_of_le_right hvu] at hd6] <;>
      (rcases hu with h | h | h | h | h | h | h | h | h | h <;> omega)

private lemma pathGraph_iso_strip_adj {n z k : ℕ} (hz28 : 28 ≤ z) (hzeven : Even z)
    (hz10 : z % 10 = 8) (hz6 : z % 6 ≠ 0) (hk_le : k ≤ 5) (u v : evenVertexSet n)
    (i j : Fin k) (hu : u.1 = z + 6 * i.val) (hv : v.1 = z + 6 * j.val) :
    (g35Graph n).Adj u v ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  rw [g35Graph_adj_v3_iff ((mem_g35V3_iff n u).mpr (by omega))
    ((mem_g35V3_iff n v).mpr (by omega))]
  have hd6 : Nat.dist u.1 v.1 = 6 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    rcases le_total i.val j.val with hij | hji <;>
      [rw [Nat.dist_eq_sub_of_le (by omega)]; rw [Nat.dist_eq_sub_of_le_right (by omega)]] <;> omega
  have h10 : ∀ h : i.val + 1 = j.val ∨ j.val + 1 = i.val,
      ¬ isNonTrivialMultiple 10 (u.1 + v.1) := fun h hm ↦ by
    rw [isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 10)] at hm
    have := Nat.even_iff.mp hzeven; have := i.isLt; have := j.isLt
    rcases h with hij | hji <;> omega
  refine ⟨?_, fun h ↦ Or.inr (Or.inr ⟨by omega, hd6.mpr h, h10 h⟩)⟩
  rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hd, _⟩) <;> [omega; omega; exact hd6.mp hd]

/-- For any strip start `z` (`28 ≤ z ≤ 2 * n`, `Even z`, `z % 10 = 8`, `z % 6 ≠ 0`),
`(g35Graph n).induce (g35StripSet n z) ≃g pathGraph (min 5 ((2 * n - z) / 6 + 1))`. -/
def g35StripIso {n z : ℕ} (hz28 : 28 ≤ z) (hzeven : Even z) (hz_le : z ≤ 2 * n)
    (hz10 : z % 10 = 8) (hz6 : z % 6 ≠ 0) :
    (g35Graph n).induce (g35StripSet n z) ≃g pathGraph (min 5 ((2 * n - z) / 6 + 1)) where
  toFun v := ⟨(v.1.1 - z) / 6, by
    rcases (mem_g35StripSet_iff n z v.1).mp v.2 with ⟨i, hi5, hi_eq⟩
    have := ((mem_evenVertexSet_iff n v.1.1).mp v.1.2).2.2; omega⟩
  invFun i := ⟨⟨z + 6 * i.val, by
    rw [mem_evenVertexSet_iff, Nat.even_iff]
    have := Nat.even_iff.mp hzeven; have := i.isLt; omega⟩,
    ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _), rfl⟩⟩
  left_inv v := by
    rcases (mem_g35StripSet_iff n z v.1).mp v.2 with ⟨i, _, hi_eq⟩
    exact Subtype.ext (Subtype.ext (by dsimp; omega))
  right_inv i := Fin.ext (by dsimp; omega)
  map_rel_iff' {a b} := by
    rcases (mem_g35StripSet_iff n z a.1).mp a.2 with ⟨ia, _, _⟩
    rcases (mem_g35StripSet_iff n z b.1).mp b.2 with ⟨ib, _, _⟩
    have := ((mem_evenVertexSet_iff n a.1.1).mp a.1.2).2.2
    have := ((mem_evenVertexSet_iff n b.1.1).mp b.1.2).2.2
    let fa : Fin (min 5 ((2 * n - z) / 6 + 1)) := ⟨(a.1.1 - z) / 6, by omega⟩
    let fb : Fin (min 5 ((2 * n - z) / 6 + 1)) := ⟨(b.1.1 - z) / 6, by omega⟩
    change (pathGraph _).Adj fa fb ↔ (g35Graph n).Adj a.1 b.1; rw [pathGraph_adj]
    exact (pathGraph_iso_strip_adj hz28 hzeven hz10 hz6 (min_le_left _ _) a.1 b.1 fa fb
      (by dsimp [fa]; omega) (by dsimp [fb]; omega)).symm

/-- No edge in `g35Graph n` connects `g35StripSet n z` to `g35V3 n \ g35StripSet n z`. -/
theorem g35StripSet_isolated_in_v3 {n z : ℕ} (hz28 : 28 ≤ z) (hz10 : z % 10 = 8)
    (hz6 : z % 6 ≠ 0) {u v : evenVertexSet n} (hu : u ∈ g35StripSet n z)
    (hv : v ∈ g35V3 n \ g35StripSet n z) : ¬ (g35Graph n).Adj u v := by
  intro hadj; rw [g35Graph_adj_v3_iff (g35StripSet_subset_g35V3 hz6 hu) hv.1] at hadj
  rcases (mem_g35StripSet_iff n z u).mp hu with ⟨i, hi5, hi_eq⟩
  have hv_not := hv.2; rw [mem_g35StripSet_iff] at hv_not
  rcases hadj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hd6, h10s⟩
  · omega
  · omega
  · rw [isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 10)] at h10s
    rcases le_total u.1 v.1 with huv | hvu <;>
      [rw [Nat.dist_eq_sub_of_le huv] at hd6; rw [Nat.dist_eq_sub_of_le_right hvu] at hd6]
    · by_cases hi4 : i < 4
      · exact hv_not ⟨i + 1, by omega, by omega⟩
      · exact h10s ⟨⟨(u.1 + v.1) / 10, by omega⟩, by omega⟩
    · by_cases hi0 : 0 < i
      · exact hv_not ⟨i - 1, by omega, by omega⟩
      · exact h10s ⟨⟨(u.1 + v.1) / 10, by omega⟩, by omega⟩

private def componentToInduceIso {n : ℕ} {S : Set (evenVertexSet n)}
    (C : ((g35Graph n).induce (g35V3 n)).ConnectedComponent)
    (hsub : S ⊆ g35V3 n) (hsupp : Subtype.val '' C.supp = S) :
    C.toSimpleGraph ≃g (g35Graph n).induce S where
  toFun x := ⟨x.1.1, hsupp ▸ ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨⟨y.1, hsub y.2⟩, by
    rcases (hsupp.symm ▸ y.2 : y.1 ∈ Subtype.val '' C.supp) with ⟨w, hw, hw_eq⟩
    exact (Subtype.ext hw_eq.symm : (⟨y.1, hsub y.2⟩ : g35V3 n) = w) ▸ hw⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

private lemma component_supp_eq_of_connected_isolated {n : ℕ} {S : Set (evenVertexSet n)}
    (hsub : S ⊆ g35V3 n) (hconn : ((g35Graph n).induce S).Connected)
    (hiso : ∀ u ∈ S, ∀ v ∈ g35V3 n \ S, ¬ (g35Graph n).Adj u v)
    (C : ((g35Graph n).induce (g35V3 n)).ConnectedComponent)
    {v₀ : evenVertexSet n} (hv₀S : v₀ ∈ S) (hv₀C : (⟨v₀, hsub hv₀S⟩ : g35V3 n) ∈ C.supp) :
    Subtype.val '' C.supp = S := by
  have walk_stay : ∀ {a b : g35V3 n},
      ((g35Graph n).induce (g35V3 n)).Walk a b → a.1 ∈ S → b.1 ∈ S := by
    intro a b w ha; induction w with
    | nil => exact ha
    | @cons a c b hadj _ ih => apply ih; by_contra hc; exact hiso a.1 ha c.1 ⟨c.2, hc⟩ hadj
  ext v; refine ⟨?_, fun hvS ↦ ⟨⟨v, hsub hvS⟩, ?_, rfl⟩⟩
  · rintro ⟨x, hx, rfl⟩; rcases C.reachable_of_mem_supp hv₀C hx with ⟨w⟩; exact walk_stay w hv₀S
  · let hhom : (g35Graph n).induce S →g (g35Graph n).induce (g35V3 n) :=
      ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun h ↦ h⟩
    have hrH := (hconn.preconnected ⟨v₀, hv₀S⟩ ⟨v, hvS⟩).map hhom
    have hv₀C' : ((g35Graph n).induce (g35V3 n)).connectedComponentMk (hhom ⟨v₀, hv₀S⟩) = C :=
      (ConnectedComponent.mem_supp_iff C _).mp hv₀C
    exact (ConnectedComponent.mem_supp_iff C _).mpr
      ((ConnectedComponent.sound hrH).symm.trans hv₀C')

private lemma initComponent_data {n : ℕ} (hn : 16 ≤ n)
    (C : ((g35Graph n).induce (g35V3 n)).ConnectedComponent)
    {v₀ : evenVertexSet n} (hv₀S : v₀ ∈ g35InitialPathSet n)
    (hv₀C : (⟨v₀, g35InitialPathSet_subset_g35V3 n hv₀S⟩ : g35V3 n) ∈ C.supp) :
    Subtype.val '' C.supp = g35InitialPathSet n ∧ Nonempty (C.toSimpleGraph ≃g pathGraph 10) := by
  have hsub := g35InitialPathSet_subset_g35V3 n
  have hconn :=
    (g35InitialPathIso hn).connected_iff.mpr ((connected_pathGraph (n := 10)).mpr (by decide))
  have hsupp := component_supp_eq_of_connected_isolated hsub hconn
    (fun _ hu _ hv ↦ g35InitialPathSet_isolated_in_v3 n hu hv) C hv₀S hv₀C
  exact ⟨hsupp, ⟨(componentToInduceIso C hsub hsupp).trans (g35InitialPathIso hn)⟩⟩

private lemma stripComponent_data {n z : ℕ} (hz28 : 28 ≤ z) (hzeven : Even z) (hz_le : z ≤ 2 * n)
    (hz10 : z % 10 = 8) (hz6 : z % 6 ≠ 0)
    (C : ((g35Graph n).induce (g35V3 n)).ConnectedComponent)
    {v₀ : evenVertexSet n} (hv₀S : v₀ ∈ g35StripSet n z)
    (hv₀C : (⟨v₀, g35StripSet_subset_g35V3 hz6 hv₀S⟩ : g35V3 n) ∈ C.supp) :
    Subtype.val '' C.supp = g35StripSet n z ∧
      Nonempty (C.toSimpleGraph ≃g pathGraph (min 5 ((2 * n - z) / 6 + 1))) := by
  have hsub := g35StripSet_subset_g35V3 (n := n) hz6
  have hconn := (g35StripIso hz28 hzeven hz_le hz10 hz6).connected_iff.mpr
    ((connected_pathGraph (n := min 5 ((2 * n - z) / 6 + 1))).mpr (by omega))
  have hsupp := component_supp_eq_of_connected_isolated hsub hconn
    (fun _ hu _ hv ↦ g35StripSet_isolated_in_v3 hz28 hz10 hz6 hu hv) C hv₀S hv₀C
  exact ⟨hsupp, ⟨(componentToInduceIso C hsub hsupp).trans
    (g35StripIso hz28 hzeven hz_le hz10 hz6)⟩⟩

/-- For `16 ≤ n`, the connected component of `2` in `(g35Graph n).induce (g35V3 n)` has image
`g35InitialPathSet n` and is isomorphic to `pathGraph 10`. -/
theorem g35InitialPathSet_eq_component_supp {n : ℕ} (hn : 16 ≤ n) :
    ∃ C : ((g35Graph n).induce (g35V3 n)).ConnectedComponent,
      Subtype.val '' C.supp = g35InitialPathSet n ∧ Nonempty (C.toSimpleGraph ≃g pathGraph 10) := by
  let v2 : evenVertexSet n := ⟨2, (mem_evenVertexSet_iff n 2).mpr ⟨even_two, by omega, by omega⟩⟩
  have hv2S : v2 ∈ g35InitialPathSet n := by simp [g35InitialPathSet, v2]
  exact ⟨_, initComponent_data hn (((g35Graph n).induce (g35V3 n)).connectedComponentMk
    ⟨v2, g35InitialPathSet_subset_g35V3 n hv2S⟩) hv2S rfl⟩

private lemma g35V3_mem_init_or_strip {n : ℕ} {v : evenVertexSet n} (hv : v ∈ g35V3 n) :
    v ∈ g35InitialPathSet n ∨
      ∃ z, 28 ≤ z ∧ z ≤ 2 * n ∧ Even z ∧ z % 10 = 8 ∧ z % 6 ≠ 0 ∧ v ∈ g35StripSet n z := by
  obtain ⟨_, _, _⟩ := evenVertexSet_props v; rw [mem_g35V3_iff] at hv
  by_cases hv_init : (v.1 % 6 = 2 ∧ v.1 ≤ 32) ∨ (v.1 % 6 = 4 ∧ v.1 ≤ 22)
  · left; rw [mem_g35InitialPathSet_iff]; omega
  · right; by_cases hv6 : v.1 % 6 = 2
    · let m := (v.1 - 38) / 6
      exact ⟨38 + 30 * (m / 5), by omega, by omega, Nat.even_iff.mpr (by omega),
        by omega, by omega, ⟨m % 5, Nat.mod_lt _ (by decide), by omega⟩⟩
    · let m := (v.1 - 28) / 6
      exact ⟨28 + 30 * (m / 5), by omega, by omega, Nat.even_iff.mpr (by omega),
        by omega, by omega, ⟨m % 5, Nat.mod_lt _ (by decide), by omega⟩⟩

/-- Repaired structure theorem for `g35V3 n` (`16 ≤ n`): every connected component of
`(g35Graph n).induce (g35V3 n)` is either `g35InitialPathSet n ≃g pathGraph 10` or a strip
`g35StripSet n z ≃g pathGraph (min 5 ((2 * n - z) / 6 + 1))`. -/
theorem g35_v3_component_classification {n : ℕ} (hn : 16 ≤ n)
    (C : ((g35Graph n).induce (g35V3 n)).ConnectedComponent) :
    (Subtype.val '' C.supp = g35InitialPathSet n ∧ Nonempty (C.toSimpleGraph ≃g pathGraph 10)) ∨
      ∃ z, 28 ≤ z ∧ z ≤ 2 * n ∧ Even z ∧ z % 10 = 8 ∧ z % 6 ≠ 0 ∧
        Subtype.val '' C.supp = g35StripSet n z ∧
        Nonempty (C.toSimpleGraph ≃g pathGraph (min 5 ((2 * n - z) / 6 + 1))) := by
  obtain ⟨⟨v, hv3⟩, hvC⟩ := C.nonempty_supp
  rcases g35V3_mem_init_or_strip hv3 with hv0 | ⟨z, hz28, hz_le, hzeven, hz10, hz6, hvz⟩
  · exact Or.inl (initComponent_data hn C hv0 hvC)
  · obtain ⟨hsupp, he⟩ := stripComponent_data hz28 hzeven hz_le hz10 hz6 C hvz hvC
    exact Or.inr ⟨z, hz28, hz_le, hzeven, hz10, hz6, hsupp, he⟩

private lemma ncard_supp_eq_of_iso_pathGraph {n k : ℕ}
    (C : ((g35Graph n).induce (g35V3 n)).ConnectedComponent)
    (e : C.toSimpleGraph ≃g pathGraph k) : C.supp.ncard = k := by
  rw [ConnectedComponent.ncard_supp, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- For `16 ≤ n`, every connected component of `(g35Graph n).induce (g35V3 n)` is isomorphic to a
path of cardinality `10`, `5`, or `< 5`. -/
theorem g35_v3_component_ncard_cases {n : ℕ} (hn : 16 ≤ n)
    (C : ((g35Graph n).induce (g35V3 n)).ConnectedComponent) :
    (C.supp.ncard = 10 ∧ Nonempty (C.toSimpleGraph ≃g pathGraph 10)) ∨
      (C.supp.ncard = 5 ∧ Nonempty (C.toSimpleGraph ≃g pathGraph 5)) ∨
      (1 ≤ C.supp.ncard ∧ C.supp.ncard < 5 ∧
        Nonempty (C.toSimpleGraph ≃g pathGraph C.supp.ncard)) := by
  rcases g35_v3_component_classification hn C with ⟨_, ⟨e⟩⟩ | ⟨z, _, _, _, _, _, _, ⟨e⟩⟩
  · exact Or.inl ⟨ncard_supp_eq_of_iso_pathGraph C e, ⟨e⟩⟩
  · have hcard := ncard_supp_eq_of_iso_pathGraph C e
    by_cases h5 : (2 * n - z) / 6 + 1 ≥ 5
    · rw [min_eq_left h5] at hcard e; exact Or.inr (Or.inl ⟨hcard, ⟨e⟩⟩)
    · rw [show min 5 ((2 * n - z) / 6 + 1) = C.supp.ncard from hcard.symm] at e
      exact Or.inr (Or.inr ⟨by omega, by omega, ⟨e⟩⟩)

/-- For `26 ≤ n`, `(g35Graph n).induce (g35V3 n)` contains a component isomorphic to
`pathGraph 5`. -/
theorem g35_v3_has_p5_component {n : ℕ} (hn : 26 ≤ n) :
    ∃ C : ((g35Graph n).induce (g35V3 n)).ConnectedComponent,
      Nonempty (C.toSimpleGraph ≃g pathGraph 5) := by
  let v28 : evenVertexSet n :=
    ⟨28, (mem_evenVertexSet_iff n 28).mpr ⟨by decide, by decide, by omega⟩⟩
  let C := ((g35Graph n).induce (g35V3 n)).connectedComponentMk
    ⟨v28, (mem_g35V3_iff n v28).mpr (show (28 : ℕ) % 6 ≠ 0 by decide)⟩
  have ⟨_, he⟩ := stripComponent_data (n := n) (z := 28) le_rfl (by decide) (by omega)
    (by decide) (by decide) C ⟨0, by decide, rfl⟩ rfl
  rw [show min 5 ((2 * n - 28) / 6 + 1) = 5 by omega] at he; exact ⟨C, he⟩

private def smallStripStarts (n : ℕ) : Finset ℕ :=
  (Finset.Icc 28 (2 * n)).filter fun z ↦ z % 10 = 8 ∧ z % 6 ≠ 0 ∧ 2 * n < z + 24
private lemma mem_smallStripStarts_iff {n z : ℕ} :
    z ∈ smallStripStarts n ↔ 28 ≤ z ∧ z ≤ 2 * n ∧ z % 10 = 8 ∧ z % 6 ≠ 0 ∧ 2 * n < z + 24 := by
  simp only [smallStripStarts, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private lemma smallStripStarts_card_bounds {n : ℕ} (hn : 16 ≤ n) :
    1 ≤ (smallStripStarts n).card ∧ (smallStripStarts n).card ≤ 2 := by
  refine ⟨Finset.one_le_card.mpr ?_, ?_⟩
  · let q := (2 * n) / 30; let r := (2 * n) % 30
    have mk (z : ℕ) (h : 28 ≤ z ∧ z ≤ 2 * n ∧ z % 10 = 8 ∧ z % 6 ≠ 0 ∧ 2 * n < z + 24) :
        (smallStripStarts n).Nonempty := ⟨z, mem_smallStripStarts_iff.mpr h⟩
    exact if hr28 : r = 28 then mk (2 * n) ⟨by omega, le_rfl, by omega, by omega, by omega⟩
      else if hr8 : 8 ≤ r then mk (30 * q + 8) ⟨by omega, by omega, by omega, by omega, by omega⟩
      else mk (30 * (q - 1) + 28) ⟨by omega, by omega, by omega, by omega, by omega⟩
  · let s1 := (smallStripStarts n).filter (· % 30 = 8)
    let s2 := (smallStripStarts n).filter (· % 30 = 28)
    have hcov : smallStripStarts n ⊆ s1 ∪ s2 := fun z hz ↦ by
      rw [mem_smallStripStarts_iff] at hz
      simp only [Finset.mem_union, Finset.mem_filter, s1, s2, mem_smallStripStarts_iff]; omega
    have hs1 : s1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [s1, Finset.mem_filter, mem_smallStripStarts_iff] at ha hb; omega
    have hs2 : s2.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [s2, Finset.mem_filter, mem_smallStripStarts_iff] at ha hb; omega
    exact (Finset.card_le_card hcov).trans ((Finset.card_union_le s1 s2).trans (by omega))

private lemma small_strip_unique_start {z z' i : ℕ} (hz10 : z % 10 = 8) (hz10' : z' % 10 = 8)
    (hi5 : i < 5) (heq : z = z' + 6 * i) : z = z' := by omega

/-- For `16 ≤ n`, the number of connected components of `(g35Graph n).induce (g35V3 n)` of
cardinality `< 5` is at least `1` and at most `2`. -/
theorem g35_v3_small_component_count {n : ℕ} (hn : 16 ≤ n) :
    1 ≤ ({ C : ((g35Graph n).induce (g35V3 n)).ConnectedComponent | C.supp.ncard < 5 }).ncard ∧
      ({ C : ((g35Graph n).induce (g35V3 n)).ConnectedComponent |
        C.supp.ncard < 5 }).ncard ≤ 2 := by
  let H := (g35Graph n).induce (g35V3 n)
  let smallComps : Set H.ConnectedComponent := { C | C.supp.ncard < 5 }
  have compClass (C : smallComps) := (g35_v3_component_classification hn C.1).resolve_left (by
    have hC : C.1.supp.ncard < 5 := C.2
    rintro ⟨_, ⟨e0⟩⟩; have h10 := ncard_supp_eq_of_iso_pathGraph C.1 e0; omega)
  let mkZ (z : smallStripStarts n) : evenVertexSet n :=
    let hz := mem_smallStripStarts_iff.mp z.2
    ⟨z.1, (mem_evenVertexSet_iff n z.1).mpr ⟨Nat.even_iff.mpr (by omega), by omega, hz.2.1⟩⟩
  let toZ (C : smallComps) : smallStripStarts n := ⟨Classical.choose (compClass C), by
    rcases Classical.choose_spec (compClass C) with ⟨hz28, hz_le, _, hz10, hz6, _, ⟨e⟩⟩
    have hc := ncard_supp_eq_of_iso_pathGraph C.1 e; have hC : C.1.supp.ncard < 5 := C.2
    exact mem_smallStripStarts_iff.mpr ⟨hz28, hz_le, hz10, hz6, by omega⟩⟩
  let ofZ (z : smallStripStarts n) : smallComps :=
    let hz := mem_smallStripStarts_iff.mp z.2
    let Cz := H.connectedComponentMk ⟨mkZ z, (mem_g35V3_iff n _).mpr hz.2.2.2.1⟩
    ⟨Cz, by
      have ⟨_, ⟨e⟩⟩ := stripComponent_data hz.1 (Nat.even_iff.mpr (by omega)) hz.2.1
        hz.2.2.1 hz.2.2.2.1 Cz ⟨0, by decide, rfl⟩ rfl
      have hc := ncard_supp_eq_of_iso_pathGraph Cz e; change Cz.supp.ncard < 5; omega⟩
  have e : smallComps ≃ smallStripStarts n := ⟨toZ, ofZ, fun C ↦ Subtype.ext (by
    rcases Classical.choose_spec (compClass C) with ⟨_, _, _, _, hz6, hsupp, _⟩
    rcases (hsupp.symm ▸ ⟨0, by decide, rfl⟩ : mkZ (toZ C) ∈ Subtype.val '' C.1.supp) with
      ⟨w, hwC, hw_eq⟩
    rw [(Subtype.ext hw_eq : w = ⟨mkZ (toZ C),
      g35StripSet_subset_g35V3 (n := n) hz6 ⟨0, by decide, rfl⟩⟩)] at hwC
    exact (ConnectedComponent.mem_supp_iff C.1 _).mp hwC), fun z ↦ Subtype.ext (by
    have hz := mem_smallStripStarts_iff.mp z.2
    rcases Classical.choose_spec (compClass (ofZ z)) with ⟨_, _, _, hz10', _, hsupp', _⟩
    have hz_in : mkZ z ∈ Subtype.val '' (ofZ z).1.supp :=
      ⟨⟨mkZ z, (mem_g35V3_iff n _).mpr hz.2.2.2.1⟩, by rw [ConnectedComponent.mem_supp_iff], rfl⟩
    rw [hsupp', mem_g35StripSet_iff] at hz_in; rcases hz_in with ⟨i, hi5, hi_eq⟩
    exact (small_strip_unique_start hz.2.2.1 hz10' hi5 hi_eq).symm)⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact smallStripStarts_card_bounds hn

/-- **Boundary counterexample for `n ≤ 15`**: every connected component of
`(g35Graph n).induce (g35V3 n)` has cardinality at most `9`. -/
theorem g35_v3_component_ncard_le_nine_of_le_15 {n : ℕ} (hn : n ≤ 15)
    (C : ((g35Graph n).induce (g35V3 n)).ConnectedComponent) : C.supp.ncard ≤ 9 := by
  by_cases h28 : ∃ x ∈ C.supp, x.1.1 = 28
  · rcases h28 with ⟨x, hxC, hx28⟩
    have hiso : ∀ y : g35V3 n, ¬ ((g35Graph n).induce (g35V3 n)).Adj x y := fun y hadj ↦ by
      obtain ⟨_, _, _⟩ := evenVertexSet_props y.1; have := (mem_g35V3_iff n y.1).mp y.2
      rw [induce_adj, g35Graph_adj_v3_iff x.2 y.2] at hadj
      rcases hadj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hd6, h10s⟩
      · omega
      · omega
      · rw [isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 10), Nat.dvd_iff_mod_eq_zero]
          at h10s
        rcases le_total x.1.1 y.1.1 with hxy | hyx <;>
          [rw [Nat.dist_eq_sub_of_le hxy] at hd6; rw [Nat.dist_eq_sub_of_le_right hyx] at hd6] <;>
          omega
    have hsub : C.supp ⊆ {x} := fun y hyC ↦ by
      rcases C.reachable_of_mem_supp hxC hyC with ⟨w⟩
      cases w with | nil => rfl | cons hadj _ => exact (hiso _ hadj).elim
    exact (by simpa [Set.ncard_singleton] using Set.ncard_le_ncard hsub : C.supp.ncard ≤ 1).trans
      (by decide)
  · let F9 : Finset ℕ := {2, 4, 8, 10, 14, 16, 20, 22, 26}
    have hsub : Subtype.val '' (Subtype.val '' C.supp) ⊆ (F9 : Set ℕ) := by
      rintro _ ⟨_, ⟨x, hxC, rfl⟩, rfl⟩
      obtain ⟨_, _, _⟩ := evenVertexSet_props x.1; have := (mem_g35V3_iff n x.1).mp x.2
      have : x.1.1 ≠ 28 := fun h ↦ h28 ⟨x, hxC, h⟩
      simp only [F9, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]; omega
    rw [← Set.ncard_image_of_injective C.supp Subtype.val_injective,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_le_ncard hsub (Set.toFinite (F9 : Set ℕ))).trans (by
      rw [Set.ncard_coe_finset]; decide)

/-- **Boundary counterexample for `n ≤ 15`**: no connected component of
`(g35Graph n).induce (g35V3 n)` is isomorphic to `pathGraph 10`. -/
theorem g35_v3_no_p10_component_of_le_15 {n : ℕ} (hn : n ≤ 15)
    (C : ((g35Graph n).induce (g35V3 n)).ConnectedComponent) :
    IsEmpty (C.toSimpleGraph ≃g pathGraph 10) := ⟨fun e ↦ by
  have h10 := ncard_supp_eq_of_iso_pathGraph C e
  have h9 := g35_v3_component_ncard_le_nine_of_le_15 hn C; omega⟩

private def path9Val (i : Fin 9) : ℕ := initPathVal ⟨i.val + 1, by omega⟩
private lemma path9Val_props : ∀ i : Fin 9, (path9Val i % 2 = 0 ∧ 2 ≤ path9Val i ∧ path9Val i ≤ 26)
    ∧ path9Val i % 6 ≠ 0 ∧ (initPathIdx (path9Val i)).val - 1 = i.val := by decide

private lemma mem_path9_cases (v : g35V3 13) :
    v.1.1 = 26 ∨ v.1.1 = 20 ∨ v.1.1 = 14 ∨ v.1.1 = 8 ∨
      v.1.1 = 2 ∨ v.1.1 = 4 ∨ v.1.1 = 10 ∨ v.1.1 = 16 ∨ v.1.1 = 22 := by
  obtain ⟨_, _, _⟩ := evenVertexSet_props v.1; have := (mem_g35V3_iff 13 v.1).mp v.2; omega

private lemma path9_lt_nine (v : g35V3 13) : (initPathIdx v.1.1).val - 1 < 9 := by
  rcases mem_path9_cases v with h | h | h | h | h | h | h | h | h <;> simp [initPathIdx, h]

private lemma path9Val_idx_eq (v : g35V3 13) :
    path9Val ⟨(initPathIdx v.1.1).val - 1, path9_lt_nine v⟩ = v.1.1 ∧
    1 ≤ (initPathIdx v.1.1).val := by
  rcases mem_path9_cases v with h | h | h | h | h | h | h | h | h <;>
    simp [initPathIdx, path9Val, initPathVal, h]

/-- For `n = 13`, `(g35Graph 13).induce (g35V3 13)` is isomorphic to `pathGraph 9`. -/
def g35_induce_v3_iso_pathGraph_nine : (g35Graph 13).induce (g35V3 13) ≃g pathGraph 9 where
  toFun v := ⟨((match v.1.1 with
    | 32 => 0 | 26 => 1 | 20 => 2 | 14 => 3 | 8 => 4
    | 2 => 5  | 4 => 6  | 10 => 7 | 16 => 8 | _ => 9 : Fin 10)).val - 1,
    by exact path9_lt_nine v⟩
  invFun i := ⟨⟨match (⟨i.val + 1, by omega⟩ : Fin 10).val with
    | 0 => 32 | 1 => 26 | 2 => 20 | 3 => 14 | 4 => 8
    | 5 => 2  | 6 => 4  | 7 => 10 | 8 => 16 | _ => 22, by
      have hk := (path9Val_props i).1
      rw [mem_evenVertexSet_iff, Nat.even_iff]; exact ⟨hk.1, hk.2.1, hk.2.2⟩⟩,
    by exact (mem_g35V3_iff 13 _).mpr (path9Val_props i).2.1⟩
  left_inv v := by exact Subtype.ext (Subtype.ext (path9Val_idx_eq v).1)
  right_inv i := by exact Fin.ext (path9Val_props i).2.2
  map_rel_iff' {a b} := by
    change (pathGraph 9).Adj ⟨(initPathIdx a.1.1).val - 1, path9_lt_nine a⟩
      ⟨(initPathIdx b.1.1).val - 1, path9_lt_nine b⟩ ↔ (g35Graph 13).Adj a.1 b.1
    rw [pathGraph_adj, g35Graph_adj_iff_natAdj35Bool]; dsimp only
    have ha := path9Val_idx_eq a; have hb := path9Val_idx_eq b; conv_rhs => rw [← ha.1, ← hb.1]
    change _ ↔ natAdj35Bool (initPathVal ⟨(initPathIdx a.1.1).val - 1 + 1, _⟩)
      (initPathVal ⟨(initPathIdx b.1.1).val - 1 + 1, _⟩) = true
    rw [initPathVal_adj_iff, decide_eq_true_iff]; dsimp; omega

end InitialPathAndStrips

end Papers.arxiv_2501_02529
