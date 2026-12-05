module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, "Any fully graphic region of degree
sequences can be sampled rapidly", arXiv:2511.13564 (v1), https://arxiv.org/abs/2511.13564v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_13564/README.md. -/

public import Papers.arxiv_2511_13564.RefinedStructure
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases

/-!
# Case II Step 1: BFS Spanning Forest and Upward Twist (Section 2.5)

Formalization of Step 1 of Section 2.5 (`\label{sec:caseII}`, lines 779–1016) of
Erdős–Lippner–Nevo–Soukup under standard Lean axioms: when $R_i$ contains an edge, constructs a
canonical component-root partition $(R_i^1, R_i^0)$ and shortest-path parent
forest in $G[R_i]$, defines the upward-twist graph $G^\star$ (`caseTwoUpwardGraph`), establishes
its degree-sum invariance and neighborhood equations (`\label{eq:R}`, `\label{eq:R01}` on $R_i^0$),
and proves Lemma 2.18:
$D^\star + 1^{-p}_{-q} \in \mathbb{D}(n, \Sigma, c_1, c_2)$.

## Main declarations

* `Papers.arxiv_2511_13564.caseTwoCompRoot`, `Papers.arxiv_2511_13564.caseTwoRi1`,
  `Papers.arxiv_2511_13564.caseTwoRi0`, `Papers.arxiv_2511_13564.caseTwoParent`: BFS
  component roots and shortest-path parent forest in $G[R_i]$.
* `Papers.arxiv_2511_13564.caseTwoUpwardGraph`: the Step 1 upward-twist graph $G^\star$.
* `Papers.arxiv_2511_13564.caseTwoUpwardGraph_not_adj_caseTwoRi1`,
  `Papers.arxiv_2511_13564.caseTwoUpwardGraph_adj_jmsK_of_mem_caseTwoRi0`,
  `Papers.arxiv_2511_13564.caseTwoUpwardGraph_not_adj_parent`,
  `Papers.arxiv_2511_13564.caseTwoUpwardGraph_sum_ncard_eq`: structural and degree-sum
  properties of $G^\star$.
* `Papers.arxiv_2511_13564.caseTwoUpwardGraph_depressSeq_mem_simpleRegion`: Lemma 2.18.

## Source correspondence

`p-stable-final.tex` (`arXiv:2511.13564v1`, lines 779–1016):
* Step 1 component roots and upward twist (`\label{eq:R0iR1i}`, lines 833–956): `caseTwoCompRoot`,
  `caseTwoRi1`, `caseTwoRi0`, `caseTwoParent`, `caseTwoUpwardGraph`.
* Lemma 2.18 (`\label{th:Sou-5}`, lines 958–994):
  `caseTwoUpwardGraph_depressSeq_mem_simpleRegion`.
* Equations `\label{eq:R}` and `\label{eq:R01}` on $R_i^0$ (lines 1009–1015):
  `caseTwoUpwardGraph_not_adj_caseTwoRi1`, `caseTwoUpwardGraph_adj_jmsK_of_mem_caseTwoRi0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_13564

open Finset SimpleGraph

/-! ### Step 1: BFS parent forest in $G[R_i]$ and upward twist $G^\star$ -/

section StepOneForest

private lemma ne_of_disj {α : Type*} {A B : Finset α} (h : Disjoint A B) {a b : α}
    (ha : a ∈ A) (hb : b ∈ B) : a ≠ b :=
  fun hab ↦ Finset.disjoint_left.mp h ha (hab ▸ hb)

private lemma sym2_ne_of_adj_of_not_adj {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hcd : ¬ G.Adj c d) : s(a, b) ≠ s(c, d) := fun h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hcd hab; exact hcd hab.symm]

private lemma sym2_ne_of_mem_disj {α : Type*} {A B : Finset α} (h : Disjoint A B)
    {a b c d : α} (ha : a ∈ A) (hc : c ∈ B) (hd : d ∈ B) : s(a, b) ≠ s(c, d) := fun heq ↦ by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    exact Finset.disjoint_left.mp h ha (by assumption)

private lemma sym2_ne_of_mem_notMem {α : Type*} {S : Finset α} {a b c d : α}
    (ha : a ∈ S) (hc : c ∉ S) (hd : d ∉ S) : s(a, b) ≠ s(c, d) := fun heq ↦ by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction

/-- Canonical connected-component root of `u` in `G[refinedRi G p q vᵢ]`: the vertex of
smallest index in its connected component when `u ∈ refinedRi G p q vᵢ`, and `u` otherwise. -/
noncomputable def caseTwoCompRoot {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ u : Fin n) :
    Fin n := by
  classical
  exact if hu : u ∈ refinedRi G p q vᵢ then
    have hex : ∃ k : ℕ, ∃ hk : k < n, ∃ _ : (⟨k, hk⟩ : Fin n) ∈ refinedRi G p q vᵢ,
        (G.induce (refinedRi G p q vᵢ : Set (Fin n))).Reachable ⟨u, hu⟩ ⟨⟨k, hk⟩, ‹_›⟩ :=
      ⟨u.1, u.2, hu, SimpleGraph.Reachable.refl _⟩
    ⟨Nat.find hex, (Nat.find_spec hex).1⟩
  else u

private lemma caseTwoCompRoot_spec {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ u : Fin n}
    (hu : u ∈ refinedRi G p q vᵢ) :
    ∃ (hr : caseTwoCompRoot G p q vᵢ u ∈ refinedRi G p q vᵢ),
      (G.induce (refinedRi G p q vᵢ : Set (Fin n))).Reachable
        ⟨caseTwoCompRoot G p q vᵢ u, hr⟩ ⟨u, hu⟩ := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < n, ∃ _ : (⟨k, hk⟩ : Fin n) ∈ refinedRi G p q vᵢ,
      (G.induce (refinedRi G p q vᵢ : Set (Fin n))).Reachable ⟨u, hu⟩ ⟨⟨k, hk⟩, ‹_›⟩ :=
    ⟨u.1, u.2, hu, SimpleGraph.Reachable.refl _⟩
  obtain ⟨hk, hr, hreach⟩ := Nat.find_spec hex
  have heq : caseTwoCompRoot G p q vᵢ u = ⟨Nat.find hex, hk⟩ := by
    dsimp only [caseTwoCompRoot]; split_ifs; exact rfl
  refine ⟨heq ▸ hr, ?_⟩
  simpa only [heq] using hreach.symm

/-- Every vertex in `refinedRi G p q vᵢ` has its component root in `refinedRi G p q vᵢ`. -/
theorem caseTwoCompRoot_mem {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ u : Fin n}
    (hu : u ∈ refinedRi G p q vᵢ) : caseTwoCompRoot G p q vᵢ u ∈ refinedRi G p q vᵢ :=
  (caseTwoCompRoot_spec hu).1

/-- Every vertex in `refinedRi G p q vᵢ` is reachable from its component root in the induced
subgraph `G[refinedRi G p q vᵢ]`. -/
theorem caseTwoCompRoot_reachable {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ u : Fin n}
    (hu : u ∈ refinedRi G p q vᵢ) :
    (G.induce (refinedRi G p q vᵢ : Set (Fin n))).Reachable
      ⟨caseTwoCompRoot G p q vᵢ u, caseTwoCompRoot_mem hu⟩ ⟨u, hu⟩ :=
  (caseTwoCompRoot_spec hu).2

private lemma caseTwoCompRoot_val_le {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ u w : Fin n}
    (hu : u ∈ refinedRi G p q vᵢ) (hw : w ∈ refinedRi G p q vᵢ)
    (hreach : (G.induce (refinedRi G p q vᵢ : Set (Fin n))).Reachable ⟨u, hu⟩ ⟨w, hw⟩) :
    (caseTwoCompRoot G p q vᵢ u).1 ≤ w.1 := by
  classical
  have hle : (caseTwoCompRoot G p q vᵢ u).1 ≤ w.1 := by
    dsimp only [caseTwoCompRoot]; split_ifs
    exact Nat.find_le ⟨w.2, hw, hreach⟩
  exact hle

/-- Reachable vertices in `G[refinedRi G p q vᵢ]` share the same component root. -/
theorem caseTwoCompRoot_eq_of_reachable {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ u w : Fin n}
    (hu : u ∈ refinedRi G p q vᵢ) (hw : w ∈ refinedRi G p q vᵢ)
    (hreach : (G.induce (refinedRi G p q vᵢ : Set (Fin n))).Reachable ⟨u, hu⟩ ⟨w, hw⟩) :
    caseTwoCompRoot G p q vᵢ u = caseTwoCompRoot G p q vᵢ w := by
  refine Fin.ext (le_antisymm ?_ ?_)
  · exact caseTwoCompRoot_val_le hu (caseTwoCompRoot_mem hw)
      (hreach.trans (caseTwoCompRoot_reachable hw).symm)
  · exact caseTwoCompRoot_val_le hw (caseTwoCompRoot_mem hu)
      (hreach.symm.trans (caseTwoCompRoot_reachable hu).symm)

/-- Idempotence of `caseTwoCompRoot` on `refinedRi G p q vᵢ`. -/
theorem caseTwoCompRoot_idem {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ u : Fin n}
    (hu : u ∈ refinedRi G p q vᵢ) :
    caseTwoCompRoot G p q vᵢ (caseTwoCompRoot G p q vᵢ u) = caseTwoCompRoot G p q vᵢ u :=
  caseTwoCompRoot_eq_of_reachable (caseTwoCompRoot_mem hu) hu (caseTwoCompRoot_reachable hu)

/-- Adjacent vertices in `refinedRi G p q vᵢ` share the same component root. -/
theorem caseTwoCompRoot_eq_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ u w : Fin n}
    (hu : u ∈ refinedRi G p q vᵢ) (hw : w ∈ refinedRi G p q vᵢ) (hadj : G.Adj u w) :
    caseTwoCompRoot G p q vᵢ u = caseTwoCompRoot G p q vᵢ w :=
  caseTwoCompRoot_eq_of_reachable hu hw (SimpleGraph.Adj.reachable hadj)

/-- The set `Rᵢ¹` of component roots in `G[refinedRi G p q vᵢ]`. -/
noncomputable def caseTwoRi1 {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    Finset (Fin n) :=
  (refinedRi G p q vᵢ).filter fun u ↦ caseTwoCompRoot G p q vᵢ u = u

/-- Definitional equation for `caseTwoRi1`. -/
theorem caseTwoRi1_def {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    caseTwoRi1 G p q vᵢ =
      (refinedRi G p q vᵢ).filter fun u ↦ caseTwoCompRoot G p q vᵢ u = u := by
  rfl

/-- Membership in `caseTwoRi1 G p q vᵢ`. -/
@[simp, grind =]
theorem mem_caseTwoRi1_iff {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ u : Fin n} :
    u ∈ caseTwoRi1 G p q vᵢ ↔ u ∈ refinedRi G p q vᵢ ∧ caseTwoCompRoot G p q vᵢ u = u := by
  simp [caseTwoRi1]

/-- The set `Rᵢ⁰ = Rᵢ \ Rᵢ¹` of non-root vertices in `refinedRi G p q vᵢ`. -/
noncomputable def caseTwoRi0 {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    Finset (Fin n) :=
  refinedRi G p q vᵢ \ caseTwoRi1 G p q vᵢ

/-- Definitional equation for `caseTwoRi0`. -/
theorem caseTwoRi0_def {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    caseTwoRi0 G p q vᵢ = refinedRi G p q vᵢ \ caseTwoRi1 G p q vᵢ := by rfl

/-- Membership in `caseTwoRi0 G p q vᵢ`. -/
@[simp, grind =]
theorem mem_caseTwoRi0_iff {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ u : Fin n} :
    u ∈ caseTwoRi0 G p q vᵢ ↔ u ∈ refinedRi G p q vᵢ ∧ caseTwoCompRoot G p q vᵢ u ≠ u := by
  simp only [caseTwoRi0, Finset.mem_sdiff, mem_caseTwoRi1_iff, not_and]
  exact ⟨fun ⟨hu, hnot⟩ ↦ ⟨hu, hnot hu⟩, fun ⟨hu, hne⟩ ↦ ⟨hu, fun _ ↦ hne⟩⟩

/-- `caseTwoRi1 G p q vᵢ ⊆ refinedRi G p q vᵢ`. -/
theorem caseTwoRi1_subset_refinedRi {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    caseTwoRi1 G p q vᵢ ⊆ refinedRi G p q vᵢ := fun _ h ↦ (mem_caseTwoRi1_iff.mp h).1

/-- `caseTwoRi0 G p q vᵢ ⊆ refinedRi G p q vᵢ`. -/
theorem caseTwoRi0_subset_refinedRi {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    caseTwoRi0 G p q vᵢ ⊆ refinedRi G p q vᵢ := fun _ h ↦ (mem_caseTwoRi0_iff.mp h).1

/-- `caseTwoRi1 G p q vᵢ` and `caseTwoRi0 G p q vᵢ` are disjoint. -/
theorem disjoint_caseTwoRi1_caseTwoRi0 {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    Disjoint (caseTwoRi1 G p q vᵢ) (caseTwoRi0 G p q vᵢ) :=
  Finset.disjoint_left.mpr fun _ h1 h0 ↦ (mem_caseTwoRi0_iff.mp h0).2 (mem_caseTwoRi1_iff.mp h1).2

/-- Decomposition `refinedRi G p q vᵢ = caseTwoRi1 G p q vᵢ ∪ caseTwoRi0 G p q vᵢ`. -/
theorem caseTwoRi1_union_caseTwoRi0 {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n) :
    caseTwoRi1 G p q vᵢ ∪ caseTwoRi0 G p q vᵢ = refinedRi G p q vᵢ :=
  Finset.union_sdiff_of_subset (caseTwoRi1_subset_refinedRi G p q vᵢ)

/-- The component root of any `u ∈ refinedRi G p q vᵢ` belongs to `caseTwoRi1 G p q vᵢ`. -/
theorem caseTwoCompRoot_mem_caseTwoRi1 {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ u : Fin n}
    (hu : u ∈ refinedRi G p q vᵢ) : caseTwoCompRoot G p q vᵢ u ∈ caseTwoRi1 G p q vᵢ :=
  mem_caseTwoRi1_iff.mpr ⟨caseTwoCompRoot_mem hu, caseTwoCompRoot_idem hu⟩

/-- Whenever `refinedRi G p q vᵢ` is nonempty, `caseTwoRi1 G p q vᵢ` is nonempty. -/
theorem one_le_card_caseTwoRi1_of_nonempty {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ : Fin n}
    (hne : (refinedRi G p q vᵢ).Nonempty) : 1 ≤ (caseTwoRi1 G p q vᵢ).card :=
  let ⟨a, ha⟩ := hne
  Finset.card_pos.mpr ⟨caseTwoCompRoot G p q vᵢ a, caseTwoCompRoot_mem_caseTwoRi1 ha⟩

private lemma walk_exists_adj_len {V : Type*} {H : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (wk : H.Walk u v) :
    ∃ w : V, H.Adj u w ∧ ∃ tail : H.Walk w v, wk.length = tail.length + 1 := by
  cases wk with
  | nil => exact False.elim (hne rfl)
  | cons hadj tail => exact ⟨_, hadj, tail, rfl⟩

private lemma exists_parent_of_mem_caseTwoRi0 {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q vᵢ y : Fin n} (hy0 : y ∈ caseTwoRi0 G p q vᵢ) :
    ∃ w : Fin n, ∃ hw : w ∈ refinedRi G p q vᵢ, G.Adj y w ∧
      (G.induce (refinedRi G p q vᵢ : Set (Fin n))).dist
          ⟨caseTwoCompRoot G p q vᵢ y,
            caseTwoCompRoot_mem (caseTwoRi0_subset_refinedRi G p q vᵢ hy0)⟩
          ⟨w, hw⟩ + 1 =
        (G.induce (refinedRi G p q vᵢ : Set (Fin n))).dist
          ⟨caseTwoCompRoot G p q vᵢ y,
            caseTwoCompRoot_mem (caseTwoRi0_subset_refinedRi G p q vᵢ hy0)⟩
          ⟨y, caseTwoRi0_subset_refinedRi G p q vᵢ hy0⟩ := by
  set H := G.induce (refinedRi G p q vᵢ : Set (Fin n))
  have hy := caseTwoRi0_subset_refinedRi G p q vᵢ hy0
  have hry : caseTwoCompRoot G p q vᵢ y ≠ y := (mem_caseTwoRi0_iff.mp hy0).2
  set r : (refinedRi G p q vᵢ : Set (Fin n)) :=
    ⟨caseTwoCompRoot G p q vᵢ y, caseTwoCompRoot_mem hy⟩
  have hreach : H.Reachable r ⟨y, hy⟩ := caseTwoCompRoot_reachable hy
  obtain ⟨wk, hwk⟩ := hreach.exists_walk_length_eq_dist
  have hne_sub : (⟨y, hy⟩ : (refinedRi G p q vᵢ : Set (Fin n))) ≠ r :=
    fun heq ↦ hry (congrArg Subtype.val heq).symm
  obtain ⟨⟨w, hw⟩, hadj, tail, hlen⟩ := walk_exists_adj_len hne_sub wk.reverse
  have htail_len : tail.length + 1 = H.dist r ⟨y, hy⟩ := by simpa [hwk] using hlen.symm
  have hdist_le : H.dist r ⟨w, hw⟩ ≤ tail.length := by simpa using H.dist_le tail.reverse
  have hdist_ge : H.dist r ⟨y, hy⟩ ≤ H.dist r ⟨w, hw⟩ + 1 := by
    have h1 : H.dist ⟨w, hw⟩ ⟨y, hy⟩ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
    have htri := tail.reverse.reachable.dist_triangle_left ⟨y, hy⟩
    omega
  exact ⟨w, hw, hadj, by omega⟩

/-- Shortest-path BFS parent of `y ∈ caseTwoRi0 G p q vᵢ` in `G[refinedRi G p q vᵢ]`. -/
noncomputable def caseTwoParent {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ y : Fin n) : Fin n := by
  classical
  exact if hy0 : y ∈ caseTwoRi0 G p q vᵢ then
    Classical.choose (exists_parent_of_mem_caseTwoRi0 hy0)
  else y

/-- Every vertex `y ∈ caseTwoRi0 G p q vᵢ` has its BFS parent in `refinedRi G p q vᵢ`. -/
theorem caseTwoParent_mem_refinedRi {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ y : Fin n}
    (hy0 : y ∈ caseTwoRi0 G p q vᵢ) : caseTwoParent G p q vᵢ y ∈ refinedRi G p q vᵢ := by
  classical
  have h := Classical.choose_spec (exists_parent_of_mem_caseTwoRi0 hy0)
  dsimp only [caseTwoParent]; split_ifs
  exact h.1

/-- Every vertex `y ∈ caseTwoRi0 G p q vᵢ` is adjacent to its BFS parent in `G`. -/
theorem caseTwoParent_adj {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ y : Fin n}
    (hy0 : y ∈ caseTwoRi0 G p q vᵢ) : G.Adj y (caseTwoParent G p q vᵢ y) := by
  classical
  have h := Classical.choose_spec (exists_parent_of_mem_caseTwoRi0 hy0)
  dsimp only [caseTwoParent]; split_ifs
  exact h.2.1

/-- Every vertex `y ∈ caseTwoRi0 G p q vᵢ` is distinct from its BFS parent. -/
theorem caseTwoParent_ne {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ y : Fin n}
    (hy0 : y ∈ caseTwoRi0 G p q vᵢ) : y ≠ caseTwoParent G p q vᵢ y :=
  (caseTwoParent_adj hy0).ne

/-- A vertex `y ∈ caseTwoRi0 G p q vᵢ` and its BFS parent lie in the same component. -/
theorem caseTwoCompRoot_caseTwoParent {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ y : Fin n}
    (hy0 : y ∈ caseTwoRi0 G p q vᵢ) :
    caseTwoCompRoot G p q vᵢ (caseTwoParent G p q vᵢ y) = caseTwoCompRoot G p q vᵢ y :=
  caseTwoCompRoot_eq_of_adj (caseTwoParent_mem_refinedRi hy0)
    (caseTwoRi0_subset_refinedRi G p q vᵢ hy0) (caseTwoParent_adj hy0).symm

private lemma dist_caseTwoParent_add_one {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ y : Fin n}
    (hy0 : y ∈ caseTwoRi0 G p q vᵢ) :
    (G.induce (refinedRi G p q vᵢ : Set (Fin n))).dist
        ⟨caseTwoCompRoot G p q vᵢ y,
          caseTwoCompRoot_mem (caseTwoRi0_subset_refinedRi G p q vᵢ hy0)⟩
        ⟨caseTwoParent G p q vᵢ y, caseTwoParent_mem_refinedRi hy0⟩ + 1 =
      (G.induce (refinedRi G p q vᵢ : Set (Fin n))).dist
        ⟨caseTwoCompRoot G p q vᵢ y,
          caseTwoCompRoot_mem (caseTwoRi0_subset_refinedRi G p q vᵢ hy0)⟩
        ⟨y, caseTwoRi0_subset_refinedRi G p q vᵢ hy0⟩ := by
  classical
  have h := Classical.choose_spec (exists_parent_of_mem_caseTwoRi0 hy0)
  have hEq : caseTwoParent G p q vᵢ y = Classical.choose (exists_parent_of_mem_caseTwoRi0 hy0) := by
    dsimp only [caseTwoParent]; split_ifs; rfl
  convert h.2.2

/-- Forest edges `s(y, caseTwoParent G p q vᵢ y)` are uniquely indexed by `y ∈ caseTwoRi0`. -/
theorem eq_of_sym2_caseTwoParent_eq {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ y₁ y₂ : Fin n}
    (hy₁ : y₁ ∈ caseTwoRi0 G p q vᵢ) (hy₂ : y₂ ∈ caseTwoRi0 G p q vᵢ)
    (heq : s(y₁, caseTwoParent G p q vᵢ y₁) = s(y₂, caseTwoParent G p q vᵢ y₂)) :
    y₁ = y₂ := by
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have hy₁R := caseTwoRi0_subset_refinedRi G p q vᵢ hy₁
    have hy₂R := caseTwoRi0_subset_refinedRi G p q vᵢ hy₂
    have hadj : G.Adj y₁ y₂ := h2 ▸ caseTwoParent_adj hy₁
    have hroot : caseTwoCompRoot G p q vᵢ y₁ = caseTwoCompRoot G p q vᵢ y₂ :=
      caseTwoCompRoot_eq_of_adj hy₁R hy₂R hadj
    have hd1 := dist_caseTwoParent_add_one hy₁
    have hd2 := dist_caseTwoParent_add_one hy₂
    set r₁ : (refinedRi G p q vᵢ : Set (Fin n)) :=
      ⟨caseTwoCompRoot G p q vᵢ y₁, caseTwoCompRoot_mem hy₁R⟩
    have hpw1 : (⟨caseTwoParent G p q vᵢ y₁, caseTwoParent_mem_refinedRi hy₁⟩ :
        (refinedRi G p q vᵢ : Set (Fin n))) = ⟨y₂, hy₂R⟩ := Subtype.ext h2
    have hpw2 : (⟨caseTwoParent G p q vᵢ y₂, caseTwoParent_mem_refinedRi hy₂⟩ :
        (refinedRi G p q vᵢ : Set (Fin n))) = ⟨y₁, hy₁R⟩ := Subtype.ext h1.symm
    have hr21 : (⟨caseTwoCompRoot G p q vᵢ y₂, caseTwoCompRoot_mem hy₂R⟩ :
        (refinedRi G p q vᵢ : Set (Fin n))) = r₁ := Subtype.ext hroot.symm
    rw [hpw1] at hd1
    rw [hr21, hpw2] at hd2
    omega

/-- Every `G`-neighbor `w ∈ refinedRi G p q vᵢ` of a root `r ∈ caseTwoRi1 G p q vᵢ` lies in
`caseTwoRi0 G p q vᵢ` and has `r` as its BFS parent (`Γ_T(r) = Γ_{G[R_i]}(r)`). -/
theorem caseTwoParent_eq_of_adj_caseTwoRi1 {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q vᵢ r w : Fin n} (hr : r ∈ caseTwoRi1 G p q vᵢ) (hw : w ∈ refinedRi G p q vᵢ)
    (hadj : G.Adj r w) :
    w ∈ caseTwoRi0 G p q vᵢ ∧ caseTwoParent G p q vᵢ w = r := by
  have hrR := caseTwoRi1_subset_refinedRi G p q vᵢ hr
  have hroot_r : caseTwoCompRoot G p q vᵢ r = r := (mem_caseTwoRi1_iff.mp hr).2
  have hroot_w : caseTwoCompRoot G p q vᵢ w = r :=
    (caseTwoCompRoot_eq_of_adj hw hrR hadj.symm).trans hroot_r
  have hw0 : w ∈ caseTwoRi0 G p q vᵢ := mem_caseTwoRi0_iff.mpr ⟨hw, hroot_w.symm ▸ hadj.ne⟩
  refine ⟨hw0, ?_⟩
  set H := G.induce (refinedRi G p q vᵢ : Set (Fin n))
  have hd := dist_caseTwoParent_add_one hw0
  have h1 : H.dist ⟨r, hrR⟩ ⟨w, hw⟩ = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (show H.Adj ⟨r, hrR⟩ ⟨w, hw⟩ from hadj)
  have hrw_sub : (⟨caseTwoCompRoot G p q vᵢ w,
      caseTwoCompRoot_mem (caseTwoRi0_subset_refinedRi G p q vᵢ hw0)⟩ :
      (refinedRi G p q vᵢ : Set (Fin n))) = ⟨r, hrR⟩ := Subtype.ext hroot_w
  change H.dist _ ⟨caseTwoParent G p q vᵢ w, caseTwoParent_mem_refinedRi hw0⟩ + 1 =
    H.dist _ ⟨w, caseTwoRi0_subset_refinedRi G p q vᵢ hw0⟩ at hd
  rw [hrw_sub, h1] at hd
  have hd0 : H.dist ⟨r, hrR⟩ ⟨caseTwoParent G p q vᵢ w, caseTwoParent_mem_refinedRi hw0⟩ = 0 := by
    omega
  have hreach : H.Reachable ⟨r, hrR⟩
      ⟨caseTwoParent G p q vᵢ w, caseTwoParent_mem_refinedRi hw0⟩ := by
    have := caseTwoCompRoot_reachable (caseTwoParent_mem_refinedRi hw0)
    have hroot_pw : caseTwoCompRoot G p q vᵢ (caseTwoParent G p q vᵢ w) = r :=
      (caseTwoCompRoot_caseTwoParent hw0).trans hroot_w
    exact (Subtype.ext hroot_pw : (⟨_, _⟩ : (refinedRi G p q vᵢ : Set (Fin n))) = ⟨r, hrR⟩) ▸ this
  exact (congrArg Subtype.val (hreach.dist_eq_zero_iff.mp hd0)).symm

/-- The Step 1 upward-twist graph `G^⋆`, obtained from `G` by replacing each BFS forest edge
`s(y, caseTwoParent G p q vᵢ y)` (`y ∈ caseTwoRi0 G p q vᵢ`) with `s(y, vᵢ)`. -/
noncomputable def caseTwoUpwardGraph {n : ℕ} (G : SimpleGraph (Fin n))
    (p q vᵢ : Fin n) : SimpleGraph (Fin n) where
  Adj u w :=
    u ≠ w ∧
    ((G.Adj u w ∧ ∀ y ∈ caseTwoRi0 G p q vᵢ, s(u, w) ≠ s(y, caseTwoParent G p q vᵢ y)) ∨
      (∃ y ∈ caseTwoRi0 G p q vᵢ, s(u, w) = s(y, vᵢ)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [G.adj_comm, Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `caseTwoUpwardGraph G p q vᵢ`. -/
@[simp, grind =]
theorem caseTwoUpwardGraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ u w : Fin n) :
    (caseTwoUpwardGraph G p q vᵢ).Adj u w ↔
      u ≠ w ∧
      ((G.Adj u w ∧ ∀ y ∈ caseTwoRi0 G p q vᵢ, s(u, w) ≠ s(y, caseTwoParent G p q vᵢ y)) ∨
        (∃ y ∈ caseTwoRi0 G p q vᵢ, s(u, w) = s(y, vᵢ))) := by
  rfl

/-- In `caseTwoUpwardGraph`, no vertex of `refinedRi G p q vᵢ` is adjacent to any component
root in `caseTwoRi1 G p q vᵢ`. -/
theorem caseTwoUpwardGraph_not_adj_caseTwoRi1 {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q vᵢ u r : Fin n} (hvᵢK : vᵢ ∈ jmsK G p) (hu : u ∈ refinedRi G p q vᵢ)
    (hr : r ∈ caseTwoRi1 G p q vᵢ) :
    ¬ (caseTwoUpwardGraph G p q vᵢ).Adj u r := by
  rw [caseTwoUpwardGraph_adj]
  rintro ⟨_, ⟨hadj, hnot_del⟩ | ⟨y, _, heq⟩⟩
  · obtain ⟨hu0, hpu⟩ := caseTwoParent_eq_of_adj_caseTwoRi1 hr hu hadj.symm
    exact hnot_del u hu0 (by rw [hpu])
  · have hKR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.2.2.2.1
    have huR := refinedRi_subset_jmsR G p q vᵢ hu
    have hrR := refinedRi_subset_jmsR G p q vᵢ (caseTwoRi1_subset_refinedRi G p q vᵢ hr)
    exact (sym2_ne_of_mem_disj hKR hvᵢK huR hrR) (Sym2.eq_swap ▸ heq.symm)

/-- Every `w ∈ caseTwoRi0 G p q vᵢ` is adjacent in `caseTwoUpwardGraph G p q vᵢ` to every vertex
of `jmsK G p`. -/
theorem caseTwoUpwardGraph_adj_jmsK_of_mem_caseTwoRi0 {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q vᵢ w k : Fin n} (hw : w ∈ caseTwoRi0 G p q vᵢ) (hk : k ∈ jmsK G p) :
    (caseTwoUpwardGraph G p q vᵢ).Adj w k := by
  have hKR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.2.2.2.1
  have hwR : w ∈ jmsR G p q :=
    refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ hw)
  have hwk_ne : w ≠ k := ne_of_disj hKR.symm hwR hk
  rw [caseTwoUpwardGraph_adj]
  refine ⟨hwk_ne, ?_⟩
  by_cases hkv : k = vᵢ
  · exact Or.inr ⟨w, hw, by rw [hkv]⟩
  · refine Or.inl ⟨adj_of_mem_refinedRi_of_ne (caseTwoRi0_subset_refinedRi G p q vᵢ hw) hk hkv,
      fun y hy heq ↦ ?_⟩
    have hyR : y ∈ jmsR G p q :=
      refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ hy)
    have hpyR : caseTwoParent G p q vᵢ y ∈ jmsR G p q :=
      refinedRi_subset_jmsR G p q vᵢ (caseTwoParent_mem_refinedRi hy)
    exact sym2_ne_of_mem_disj hKR hk hyR hpyR (Sym2.eq_swap ▸ heq)

/-- Outside `refinedRi G p q vᵢ ∪ {vᵢ}`, `caseTwoUpwardGraph G p q vᵢ` has the exact same
neighborhood as `G`. -/
theorem caseTwoUpwardGraph_neighborSet_of_notMem {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q vᵢ w : Fin n} (hwRi : w ∉ refinedRi G p q vᵢ) (hwv : w ≠ vᵢ) :
    (caseTwoUpwardGraph G p q vᵢ).neighborSet w = G.neighborSet w := by
  ext u
  simp only [mem_neighborSet, caseTwoUpwardGraph_adj]
  refine ⟨?_, fun h ↦ ⟨h.ne, Or.inl ⟨h, fun y hy heq ↦ ?_⟩⟩⟩
  · rintro ⟨_, ⟨hadj, _⟩ | ⟨y, hy, heq⟩⟩
    · exact hadj
    · have hyR := caseTwoRi0_subset_refinedRi G p q vᵢ hy
      exact False.elim (sym2_ne_of_mem_notMem hyR hwRi (fun _ ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hwRi hyR
        · exact hwv rfl) heq.symm)
  · have hyR := caseTwoRi0_subset_refinedRi G p q vᵢ hy
    have hpyR := caseTwoParent_mem_refinedRi hy
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hwRi (by assumption)

/-- Away from `refinedRi G p q vᵢ`, the neighborhood of `vᵢ` in `caseTwoUpwardGraph G p q vᵢ`
equals its neighborhood in `G`. -/
theorem caseTwoUpwardGraph_neighborSet_sdiff_refinedRi {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q vᵢ : Fin n} (hvᵢK : vᵢ ∈ jmsK G p) :
    (caseTwoUpwardGraph G p q vᵢ).neighborSet vᵢ \ (refinedRi G p q vᵢ : Set (Fin n)) =
      G.neighborSet vᵢ \ (refinedRi G p q vᵢ : Set (Fin n)) := by
  have hKR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.2.2.2.1
  ext u
  simp only [Set.mem_sdiff, mem_neighborSet, Finset.mem_coe, caseTwoUpwardGraph_adj]
  refine ⟨fun ⟨⟨_, h⟩, huRi⟩ ↦ ⟨?_, huRi⟩,
    fun ⟨hG, huRi⟩ ↦ ⟨⟨hG.ne, Or.inl ⟨hG, fun y hy heq ↦ ?_⟩⟩, huRi⟩⟩
  · rcases h with ⟨hadj, _⟩ | ⟨y, hy, heq⟩
    · exact hadj
    · have hyR := refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ hy)
      rcases Sym2.eq_iff.mp heq with ⟨hv_eq, _⟩ | ⟨_, hu_eq⟩
      · exact False.elim (Finset.disjoint_left.mp hKR hvᵢK (hv_eq ▸ hyR))
      · exact False.elim (huRi (hu_eq ▸ caseTwoRi0_subset_refinedRi G p q vᵢ hy))
  · have hyR := refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ hy)
    have hpyR := refinedRi_subset_jmsR G p q vᵢ (caseTwoParent_mem_refinedRi hy)
    exact sym2_ne_of_mem_disj hKR hvᵢK hyR hpyR heq

/-- In `caseTwoUpwardGraph G p q vᵢ`, `vᵢ` has no neighbor in `caseTwoRi1 G p q vᵢ`. -/
theorem caseTwoUpwardGraph_not_adj_v_caseTwoRi1 {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q vᵢ r : Fin n} (hvᵢK : vᵢ ∈ jmsK G p) (hr : r ∈ caseTwoRi1 G p q vᵢ) :
    ¬ (caseTwoUpwardGraph G p q vᵢ).Adj vᵢ r := by
  have hrR := caseTwoRi1_subset_refinedRi G p q vᵢ hr
  rw [caseTwoUpwardGraph_adj]
  rintro ⟨_, ⟨hadj, _⟩ | ⟨y, hy, heq⟩⟩
  · exact not_adj_of_mem_refinedRi hrR hadj.symm
  · have hKR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.2.2.2.1
    have hr_not0 : r ∉ caseTwoRi0 G p q vᵢ :=
      Finset.disjoint_left.mp (disjoint_caseTwoRi1_caseTwoRi0 G p q vᵢ) hr
    rcases Sym2.eq_iff.mp heq with ⟨hv_eq, _⟩ | ⟨_, hy_eq⟩
    · exact Finset.disjoint_left.mp hKR hvᵢK
        (hv_eq ▸ refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ hy))
    · exact hr_not0 (hy_eq ▸ hy)

private noncomputable def upwardFold {n : ℕ} (G : SimpleGraph (Fin n)) (p q vᵢ : Fin n)
    (l : List (Fin n)) : SimpleGraph (Fin n) :=
  l.foldl (fun G' y ↦ hingeFlip G' y (caseTwoParent G p q vᵢ y) vᵢ) G

private lemma upwardFold_spec {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ : Fin n}
    (hvᵢK : vᵢ ∈ jmsK G p) :
    ∀ l : List (Fin n), l.Nodup → (∀ y ∈ l, y ∈ caseTwoRi0 G p q vᵢ) →
      (∀ u w, (upwardFold G p q vᵢ l).Adj u w ↔
        u ≠ w ∧ ((G.Adj u w ∧ ∀ y ∈ l, s(u, w) ≠ s(y, caseTwoParent G p q vᵢ y)) ∨
          (∃ y ∈ l, s(u, w) = s(y, vᵢ)))) ∧
      ∑ v : Fin n, ((upwardFold G p q vᵢ l).neighborSet v).ncard =
        ∑ v : Fin n, (G.neighborSet v).ncard := by
  have hKR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.2.2.2.1
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _ _
    refine ⟨fun u w ↦ ?_, rfl⟩
    simp only [upwardFold, List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false,
      IsEmpty.forall_iff]
    exact ⟨fun h ↦ ⟨h.ne, h, fun _ ↦ trivial⟩, fun h ↦ h.2.1⟩
  | append_singleton l y ih =>
    intro hnod hlmem
    have hlnod : l.Nodup := (List.nodup_append.mp hnod).1
    have hynot : y ∉ l := fun hyl ↦
      (List.nodup_append.mp hnod).2.2 y hyl y (List.mem_singleton.mpr rfl) rfl
    have hl' : ∀ z ∈ l, z ∈ caseTwoRi0 G p q vᵢ := fun z hz ↦ hlmem z (by simp [hz])
    have hy0 : y ∈ caseTwoRi0 G p q vᵢ := hlmem y (by simp)
    obtain ⟨ih_adj, ih_sum⟩ := ih hlnod hl'
    set G' := upwardFold G p q vᵢ l
    have hyR : y ∈ jmsR G p q :=
      refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ hy0)
    have hpyR : caseTwoParent G p q vᵢ y ∈ jmsR G p q :=
      refinedRi_subset_jmsR G p q vᵢ (caseTwoParent_mem_refinedRi hy0)
    have hyv_ne : y ≠ vᵢ := ne_of_disj hKR.symm hyR hvᵢK
    have hpyv_ne : caseTwoParent G p q vᵢ y ≠ vᵢ := ne_of_disj hKR.symm hpyR hvᵢK
    have hG'_adj : G'.Adj y (caseTwoParent G p q vᵢ y) := by
      rw [ih_adj]
      refine ⟨caseTwoParent_ne hy0, Or.inl ⟨caseTwoParent_adj hy0, fun z hz heq ↦ ?_⟩⟩
      exact hynot (eq_of_sym2_caseTwoParent_eq hy0 (hl' z hz) heq ▸ hz)
    have hG'_nadj : ¬ G'.Adj y vᵢ := by
      rw [ih_adj]
      rintro ⟨_, ⟨hadj, _⟩ | ⟨z, hz, heq⟩⟩
      · exact not_adj_of_mem_refinedRi (caseTwoRi0_subset_refinedRi G p q vᵢ hy0) hadj
      · rcases Sym2.eq_iff.mp heq with ⟨hyz, _⟩ | ⟨hyv, _⟩
        · exact hynot (hyz ▸ hz)
        · exact hyv_ne hyv
    have hfold_eq : upwardFold G p q vᵢ (l ++ [y]) =
        hingeFlip G' y (caseTwoParent G p q vᵢ y) vᵢ := by
      simp [upwardFold, G']
    rw [hfold_eq]
    refine ⟨fun u w ↦ ?_, ?_⟩
    · rw [hingeFlip_adj_of_ne G' hyv_ne, ih_adj]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro (⟨⟨huw, h⟩, hne_cur⟩ | heq_new)
        · refine ⟨huw, ?_⟩
          rcases h with ⟨hadj, hnot_l⟩ | ⟨z, hz, heqz⟩
          · exact Or.inl ⟨hadj, fun z hz ↦ by
              rcases hz with hzl | rfl <;> [exact hnot_l z hzl; exact hne_cur]⟩
          · exact Or.inr ⟨z, Or.inl hz, heqz⟩
        · refine ⟨fun heq ↦ ?_, Or.inr ⟨y, Or.inr rfl, heq_new⟩⟩
          subst heq
          have hdiag : (s(u, u) : Sym2 (Fin n)).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
          rw [heq_new, Sym2.mk_isDiag_iff] at hdiag
          exact hyv_ne hdiag
      · rintro ⟨huw, ⟨hadj, hnot⟩ | ⟨z, hzl | rfl, heqz⟩⟩
        · exact Or.inl ⟨⟨huw, Or.inl ⟨hadj, fun z hz ↦ hnot z (Or.inl hz)⟩⟩, hnot y (Or.inr rfl)⟩
        · refine Or.inl ⟨⟨huw, Or.inr ⟨z, hzl, heqz⟩⟩, fun heqy ↦ ?_⟩
          have hzR := refinedRi_subset_jmsR G p q vᵢ
            (caseTwoRi0_subset_refinedRi G p q vᵢ (hl' z hzl))
          exact (sym2_ne_of_mem_disj hKR hvᵢK hyR hpyR)
            (Sym2.eq_swap ▸ heqz.symm.trans heqy)
        · exact Or.inr heqz
    · have hnc := hingeFlip_ncard_neighborSet G' hpyv_ne hyv_ne hG'_adj hG'_nadj
      have hpos : 1 ≤ (G'.neighborSet (caseTwoParent G p q vᵢ y)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hG'_adj.symm⟩
      set G'' := hingeFlip G' y (caseTwoParent G p q vᵢ y) vᵢ
      have hsum_eq :
          ∑ v : Fin n, (G''.neighborSet v).ncard = ∑ v : Fin n, (G'.neighborSet v).ncard := by
        have hpy_mem :
            caseTwoParent G p q vᵢ y ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
        have hv_mem : vᵢ ∈ (Finset.univ : Finset (Fin n)).erase (caseTwoParent G p q vᵢ y) :=
          Finset.mem_erase.mpr ⟨hpyv_ne.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hpy_mem, ← Finset.add_sum_erase _ _ hv_mem]
        rw [← Finset.add_sum_erase _ (fun v ↦ (G'.neighborSet v).ncard) hpy_mem,
          ← Finset.add_sum_erase _ (fun v ↦ (G'.neighborSet v).ncard) hv_mem]
        have hrest : ∑ v ∈ ((Finset.univ : Finset (Fin n)).erase
              (caseTwoParent G p q vᵢ y)).erase vᵢ, (G''.neighborSet v).ncard =
            ∑ v ∈ ((Finset.univ : Finset (Fin n)).erase
              (caseTwoParent G p q vᵢ y)).erase vᵢ, (G'.neighborSet v).ncard :=
          Finset.sum_congr rfl fun v hv ↦ by
            rw [Finset.mem_erase, Finset.mem_erase] at hv
            exact hnc.2.2 v hv.2.1 hv.1
        rw [hnc.1, hnc.2.1, hrest]; omega
      exact hsum_eq.trans ih_sum

/-- `caseTwoUpwardGraph G p q vᵢ` preserves the total degree sum of `G`. -/
theorem caseTwoUpwardGraph_sum_ncard_eq {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ : Fin n}
    (hvᵢK : vᵢ ∈ jmsK G p) :
    ∑ v : Fin n, ((caseTwoUpwardGraph G p q vᵢ).neighborSet v).ncard =
      ∑ v : Fin n, (G.neighborSet v).ncard := by
  classical
  set l := (caseTwoRi0 G p q vᵢ).toList
  have hspec := upwardFold_spec (G := G) (p := p) (q := q) hvᵢK l (Finset.nodup_toList _)
    (fun y hy ↦ Finset.mem_toList.mp hy)
  have hgraph : upwardFold G p q vᵢ l = caseTwoUpwardGraph G p q vᵢ := by
    ext u w
    rw [hspec.1, caseTwoUpwardGraph_adj]
    simp only [l, Finset.mem_toList]
  rw [← hgraph]
  exact hspec.2

private lemma isPreWitnessTrail_six_of {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ v₅ : V} (hne0 : v₀ ≠ v₁) (hn0 : ¬ G.Adj v₀ v₁) (ha1 : G.Adj v₁ v₂)
    (hne2 : v₂ ≠ v₃) (hn2 : ¬ G.Adj v₂ v₃) (ha3 : G.Adj v₃ v₄) (hne4 : v₄ ≠ v₅)
    (hn4 : ¬ G.Adj v₄ v₅) (he02 : s(v₀, v₁) ≠ s(v₂, v₃)) (he04 : s(v₀, v₁) ≠ s(v₄, v₅))
    (he24 : s(v₂, v₃) ≠ s(v₄, v₅)) (he13 : s(v₁, v₂) ≠ s(v₃, v₄)) :
    IsPreWitnessTrail G v₀ v₅ [v₀, v₁, v₂, v₃, v₄, v₅] := by
  refine (isPreWitnessTrail_iff _ _ _ _).mpr ⟨?_, rfl, rfl, ⟨2, rfl⟩, by simp⟩
  rw [isAltTrail_iff]; refine ⟨by simp, fun k p hk ↦ ?_, ?_⟩
  · rcases k with _ | _ | _ | _ | _ | k
    · obtain rfl : (v₀, v₁) = p := Option.some.inj hk; exact ⟨hne0, by simp [hn0]⟩
    · obtain rfl : (v₁, v₂) = p := Option.some.inj hk; exact ⟨ha1.ne, by simp [ha1]⟩
    · obtain rfl : (v₂, v₃) = p := Option.some.inj hk; exact ⟨hne2, by simp [hn2]⟩
    · obtain rfl : (v₃, v₄) = p := Option.some.inj hk; exact ⟨ha3.ne, by simp [ha3]⟩
    · obtain rfl : (v₄, v₅) = p := Option.some.inj hk; exact ⟨hne4, by simp [hn4]⟩
    · simp at hk
  · simp [ (sym2_ne_of_adj_of_not_adj ha1 hn0).symm, he02,
      (sym2_ne_of_adj_of_not_adj ha3 hn0).symm, he04, sym2_ne_of_adj_of_not_adj ha1 hn2, he13,
      sym2_ne_of_adj_of_not_adj ha1 hn4, (sym2_ne_of_adj_of_not_adj ha3 hn2).symm, he24,
      sym2_ne_of_adj_of_not_adj ha3 hn4]

private lemma jmsR_eq_of_adj_refinedRi {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ : Fin n}
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t) (hvᵢK : vᵢ ∈ jmsK G p)
    (hRi_adj : ∃ a ∈ refinedRi G p q vᵢ, ∃ b ∈ refinedRi G p q vᵢ, G.Adj a b) :
    jmsR G p q = refinedR0 G p q ∪ refinedRi G p q vᵢ ∪ refinedRInf G p q := by
  obtain ⟨a, ha, b, hb, hab⟩ := hRi_adj
  have hempty : ∀ u ∈ jmsK G p, u ≠ vᵢ → refinedRi G p q u = ∅ := fun u _ huv ↦
    refinedRi_eq_empty_of_adj_refinedRi hnb hno11 huv ha hb hab
  have hbi : (jmsK G p).biUnion (refinedRi G p q) = refinedRi G p q vᵢ := by
    ext r; simp only [Finset.mem_biUnion]; constructor
    · rintro ⟨u, huK, hr_u⟩
      by_cases huv : u = vᵢ
      · exact huv ▸ hr_u
      · rw [hempty u huK huv] at hr_u; simp at hr_u
    · exact fun hr ↦ ⟨vᵢ, hvᵢK, hr⟩
  have h := jmsR_eq_refinedR0_union_biUnion_refinedRi_union_refinedRInf G p q
  rwa [hbi] at h

/-- For every `w ∈ refinedRi G p q vᵢ`, the degree of `w` in `caseTwoUpwardGraph` does not
exceed its degree in `G`. -/
theorem caseTwoUpwardGraph_ncard_le_of_mem_refinedRi {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q vᵢ w : Fin n} (hvᵢK : vᵢ ∈ jmsK G p) (hw : w ∈ refinedRi G p q vᵢ) :
    ((caseTwoUpwardGraph G p q vᵢ).neighborSet w).ncard ≤ (G.neighborSet w).ncard := by
  by_cases hw0 : w ∈ caseTwoRi0 G p q vᵢ
  · have hsub : (caseTwoUpwardGraph G p q vᵢ).neighborSet w ⊆
        insert vᵢ (G.neighborSet w \ {caseTwoParent G p q vᵢ w}) := by
      intro u hu
      rw [mem_neighborSet, caseTwoUpwardGraph_adj] at hu
      rcases hu.2 with ⟨hadj, hnot⟩ | ⟨y, hy, heq⟩
      · refine Set.mem_insert_of_mem _ ⟨hadj, fun hup ↦ ?_⟩
        exact hnot w hw0 (by rw [hup])
      · have hKR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.2.2.2.1
        have hwR := refinedRi_subset_jmsR G p q vᵢ hw
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hwv, _⟩
        · exact Set.mem_insert _ _
        · exact False.elim (Finset.disjoint_left.mp hKR hvᵢK (hwv ▸ hwR))
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hnot_mem : vᵢ ∉ G.neighborSet w \ {caseTwoParent G p q vᵢ w} :=
      fun h ↦ not_adj_of_mem_refinedRi hw h.1
    have hpw_mem : caseTwoParent G p q vᵢ w ∈ G.neighborSet w := caseTwoParent_adj hw0
    rw [Set.ncard_insert_of_notMem hnot_mem (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem hpw_mem] at hle
    have hpos : 0 < (G.neighborSet w).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨caseTwoParent G p q vᵢ w, hpw_mem⟩
    omega
  · have hsub : (caseTwoUpwardGraph G p q vᵢ).neighborSet w ⊆ G.neighborSet w := by
      intro u hu
      rw [mem_neighborSet, caseTwoUpwardGraph_adj] at hu
      rcases hu.2 with ⟨hadj, _⟩ | ⟨y, hy, heq⟩
      · exact hadj
      · have hKR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.2.2.2.1
        have hwR := refinedRi_subset_jmsR G p q vᵢ hw
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨hwv, _⟩
        · exact False.elim (hw0 hy)
        · exact False.elim (Finset.disjoint_left.mp hKR hvᵢK (hwv ▸ hwR))
    exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- For every `w ∈ refinedRi G p q vᵢ`,
`c₂ ≤ ((caseTwoUpwardGraph G p q vᵢ).neighborSet w).ncard`. -/
theorem caseTwoUpwardGraph_ncard_ge_of_mem_refinedRi {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q vᵢ w : Fin n} {G : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hw : w ∈ refinedRi G p q vᵢ) :
    c₂ ≤ ((caseTwoUpwardGraph G p q vᵢ).neighborSet w).ncard := by
  classical
  have hKR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.2.2.2.1
  have hwR := refinedRi_subset_jmsR G p q vᵢ hw
  have hsub : ((jmsX G p ∩ jmsX G w : Finset (Fin n)) : Set (Fin n)) ⊆
      (caseTwoUpwardGraph G p q vᵢ).neighborSet w := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_inter] at hk
    have hkK : k ∈ jmsK G p := mem_jmsK_iff.mpr (Or.inl hk.1)
    have hwk : G.Adj w k := mem_jmsX_iff.mp hk.2
    rw [mem_neighborSet, caseTwoUpwardGraph_adj]
    refine ⟨hwk.ne, Or.inl ⟨hwk, fun y hy heq ↦ ?_⟩⟩
    have hyR := refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ hy)
    have hpyR := refinedRi_subset_jmsR G p q vᵢ (caseTwoParent_mem_refinedRi hy)
    exact sym2_ne_of_mem_disj hKR hkK hyR hpyR (Sym2.eq_swap ▸ heq)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hle
  have hinter := Finset.card_inter_add_card_sdiff (jmsX G p) (jmsX G w)
  have hsdiff := card_sdiff_jmsX_le_one_of_mem_jmsR hwR
  have hXc₂ := (card_jmsX_ge hD hG).1
  omega

private lemma caseTwoUpwardGraph_ncard_v_ge {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q vᵢ : Fin n} {G : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t) (hvᵢK : vᵢ ∈ jmsK G p) :
    c₂ ≤ ((caseTwoUpwardGraph G p q vᵢ).neighborSet vᵢ).ncard := by
  classical
  have hno7 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 7 p q t :=
    fun ⟨t, ht⟩ ↦ hno11 ⟨t, ht.mono (by decide)⟩
  have hKR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.2.2.2.1
  have hK_cl := jms_isClique_jmsK hnb hno7
  have hsub : (((jmsK G p).erase vᵢ : Finset (Fin n)) : Set (Fin n)) ⊆
      (caseTwoUpwardGraph G p q vᵢ).neighborSet vᵢ := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_erase] at hk
    have hadj : G.Adj vᵢ k := hK_cl hvᵢK hk.2 hk.1.symm
    rw [mem_neighborSet, caseTwoUpwardGraph_adj]
    refine ⟨hk.1.symm, Or.inl ⟨hadj, fun y hy heq ↦ ?_⟩⟩
    have hyR := refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ hy)
    have hpyR := refinedRi_subset_jmsR G p q vᵢ (caseTwoParent_mem_refinedRi hy)
    exact sym2_ne_of_mem_disj hKR hvᵢK hyR hpyR heq
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, Finset.card_erase_of_mem hvᵢK] at hle
  have hXK : (jmsX G p).card ≤ (jmsK G p).card :=
    Finset.card_le_card fun x hx ↦ mem_jmsK_iff.mpr (Or.inl hx)
  have hXc₂ := (card_jmsX_ge hD hG).1
  omega

private lemma caseTwoUpwardGraph_ncard_v_le {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q vᵢ : Fin n} {G : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t) (hvᵢK : vᵢ ∈ jmsK G p)
    (hRi_adj : ∃ a ∈ refinedRi G p q vᵢ, ∃ b ∈ refinedRi G p q vᵢ, G.Adj a b) :
    ((caseTwoUpwardGraph G p q vᵢ).neighborSet vᵢ).ncard ≤ c₁ := by
  classical
  by_contra hlt
  have hc₁_lt : c₁ < ((caseTwoUpwardGraph G p q vᵢ).neighborSet vᵢ).ncard := by omega
  have hno7 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 7 p q t :=
    fun ⟨t, ht⟩ ↦ hno11 ⟨t, ht.mono (by decide)⟩
  obtain ⟨hSX, _, _, _, _, _, _, _, _, _, _, _, hKR, huniv, _, _, hK_cl, _, _⟩ :=
    jms_initial_structure hnb hno7
  have hX_two := (card_jmsX_ge hD hG).2
  have hvj_pos : 0 < ((jmsX G p).erase vᵢ).card := by
    by_cases hvix : vᵢ ∈ jmsX G p
    · rw [Finset.card_erase_of_mem hvix]; omega
    · rw [Finset.erase_eq_of_notMem hvix]; omega
  obtain ⟨vⱼ, hvj_er⟩ := Finset.card_pos.mp hvj_pos
  obtain ⟨hvj_ne, hvjX⟩ := Finset.mem_erase.mp hvj_er
  have hvjK : vⱼ ∈ jmsK G p := mem_jmsK_iff.mpr (Or.inl hvjX)
  have hvjS : vⱼ ∉ jmsS p q := Finset.disjoint_right.mp hSX hvjX
  have hvj_p : vⱼ ≠ p := fun h ↦ hvjS (mem_jmsS_iff.mpr (Or.inl h))
  have hvj_q : vⱼ ≠ q := fun h ↦ hvjS (mem_jmsS_iff.mpr (Or.inr h))
  have hDvj : (G.neighborSet vⱼ).ncard ≤ c₁ := by
    rw [mem_realizations_iff.mp hG vⱼ, perturbSeq_apply_of_ne D hvj_p hvj_q]
    exact ((mem_simpleRegion_iff.mp hD).2.1 vⱼ).2
  let Rᵢ := refinedRi G p q vᵢ
  let K := jmsK G p
  let N_star : Finset (Fin n) := Finset.univ.filter fun u ↦ (caseTwoUpwardGraph G p q vᵢ).Adj vᵢ u
  let N_j : Finset (Fin n) := Finset.univ.filter fun u ↦ G.Adj vⱼ u
  let N_i : Finset (Fin n) := Finset.univ.filter fun u ↦ G.Adj vᵢ u
  have hN_star_card : N_star.card = ((caseTwoUpwardGraph G p q vᵢ).neighborSet vᵢ).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [N_star, mem_neighborSet]
  have hN_j_card : N_j.card = (G.neighborSet vⱼ).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [N_j, mem_neighborSet]
  have hdisj_RK : Disjoint Rᵢ K := hKR.symm.mono_left (refinedRi_subset_jmsR G p q vᵢ)
  have hsplit : ∀ A : Finset (Fin n),
      A.card = (A ∩ Rᵢ).card + (A ∩ K).card + (A \ (Rᵢ ∪ K)).card := fun A ↦ by
    have h1 := Finset.card_inter_add_card_sdiff A (Rᵢ ∪ K)
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
      (hdisj_RK.mono Finset.inter_subset_right Finset.inter_subset_right)] at h1
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := hRi_adj
  have hRi1_pos : 1 ≤ (caseTwoRi1 G p q vᵢ).card :=
    one_le_card_caseTwoRi1_of_nonempty ⟨a, ha⟩
  have hNstar_Ri : (N_star ∩ Rᵢ).card ≤ Rᵢ.card - 1 := by
    have hsub : N_star ∩ Rᵢ ⊆ Rᵢ \ caseTwoRi1 G p q vᵢ := fun u hu ↦ by
      rw [Finset.mem_inter, Finset.mem_filter] at hu
      refine Finset.mem_sdiff.mpr ⟨hu.2, fun hu1 ↦ ?_⟩
      exact caseTwoUpwardGraph_not_adj_v_caseTwoRi1 hvᵢK hu1 hu.1.2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (caseTwoRi1_subset_refinedRi G p q vᵢ)] at hle
    change (N_star ∩ Rᵢ).card ≤ Rᵢ.card - (caseTwoRi1 G p q vᵢ).card at hle
    omega
  have hNstar_K : (N_star ∩ K).card ≤ K.card - 1 := by
    have hsub : N_star ∩ K ⊆ K.erase vᵢ := fun u hu ↦ by
      rw [Finset.mem_inter, Finset.mem_filter] at hu
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hu.2⟩
      exact (caseTwoUpwardGraph G p q vᵢ).loopless.irrefl vᵢ (heq ▸ hu.1.2)
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem hvᵢK] at hle
  have hNj_Ri : (N_j ∩ Rᵢ).card = Rᵢ.card := by
    have heq : N_j ∩ Rᵢ = Rᵢ := Finset.inter_eq_right.mpr fun u hu ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (adj_of_mem_refinedRi_of_ne hu hvjK hvj_ne).symm⟩
    rw [heq]
  have hNj_K : (N_j ∩ K).card = K.card - 1 := by
    have heq : N_j ∩ K = K.erase vⱼ := by
      ext u; simp only [N_j, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      exact ⟨fun ⟨hadj, huK⟩ ↦ ⟨hadj.ne.symm, huK⟩,
        fun ⟨hne, huK⟩ ↦ ⟨hK_cl hvjK huK hne.symm, huK⟩⟩
    rw [heq, Finset.card_erase_of_mem hvjK]
  have hNstar_sdiff : N_star \ (Rᵢ ∪ K) = N_i \ (Rᵢ ∪ K) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      N_star, N_i]
    have hs := caseTwoUpwardGraph_neighborSet_sdiff_refinedRi (G := G) (p := p) (q := q) hvᵢK
    have hu_iff : u ∉ Rᵢ →
        ((caseTwoUpwardGraph G p q vᵢ).Adj vᵢ u ↔ G.Adj vᵢ u) := fun huRi ↦ by
      have hmem : u ∈ (caseTwoUpwardGraph G p q vᵢ).neighborSet vᵢ \ (Rᵢ : Set (Fin n)) ↔
          u ∈ G.neighborSet vᵢ \ (Rᵢ : Set (Fin n)) := by rw [hs]
      simpa [Set.mem_sdiff, mem_neighborSet, Finset.mem_coe, huRi] using hmem
    constructor
    · rintro ⟨hadj, hnot⟩
      refine ⟨(hu_iff fun huRi ↦ hnot (Or.inl huRi)).mp hadj, hnot⟩
    · rintro ⟨hadj, hnot⟩
      refine ⟨(hu_iff fun huRi ↦ hnot (Or.inl huRi)).mpr hadj, hnot⟩
  have hRi_pos : 1 ≤ Rᵢ.card := Finset.card_pos.mpr ⟨a, ha⟩
  have hK_pos : 1 ≤ K.card := Finset.card_pos.mpr ⟨vᵢ, hvᵢK⟩
  have hsp_star := hsplit N_star
  have hsp_j := hsplit N_j
  rw [hNstar_sdiff] at hsp_star
  have hdiff_lt : (N_j \ (Rᵢ ∪ K)).card + 1 < (N_i \ (Rᵢ ∪ K)).card := by omega
  let A := (N_i \ (Rᵢ ∪ K)) \ (N_j \ (Rᵢ ∪ K))
  have hA_ge : 2 ≤ A.card := by
    have hcard := Finset.card_inter_add_card_sdiff (N_i \ (Rᵢ ∪ K)) (N_j \ (Rᵢ ∪ K))
    change ((N_i \ (Rᵢ ∪ K)) ∩ (N_j \ (Rᵢ ∪ K))).card + A.card = (N_i \ (Rᵢ ∪ K)).card at hcard
    have hinter_le : ((N_i \ (Rᵢ ∪ K)) ∩ (N_j \ (Rᵢ ∪ K))).card ≤ (N_j \ (Rᵢ ∪ K)).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨d₁, hd₁⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hd₀]; omega : 0 < (A.erase d₀).card)
  rw [Finset.mem_erase] at hd₁
  have hRpart := jmsR_eq_of_adj_refinedRi hnb hno11 hvᵢK ⟨a, ha, b, hb, hab⟩
  have hd_loc : ∀ d ∈ A, d ∈ jmsY G p ∪ refinedRInf G p q := fun d hd ↦ by
    rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_union] at hd
    have hd_ni : G.Adj vᵢ d := (Finset.mem_filter.mp hd.1.1).2
    have hd_notRi : d ∉ Rᵢ := fun h ↦ hd.1.2 (Or.inl h)
    have hd_notK : d ∉ K := fun h ↦ hd.1.2 (Or.inr h)
    have hd_nj : ¬ G.Adj vⱼ d := fun h ↦ hd.2 ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hd.1.2⟩
    have hd_notS : d ∉ jmsS p q := fun hdS ↦ by
      rcases mem_jmsS_iff.mp hdS with rfl | rfl
      · exact hd_nj (mem_jmsX_iff.mp hvjX).symm
      · exact hd_nj (mem_jmsX_iff.mp ((jmsX_eq_of_neighborSet_eq hnb) ▸ hvjX)).symm
    have hd_univ : d ∈ jmsS p q ∪ K ∪ jmsY G p ∪ jmsR G p q := by
      rw [huniv]; exact Finset.mem_univ _
    simp only [Finset.mem_union] at hd_univ
    rcases hd_univ with ((hdS | hdK) | hdY) | hdR
    · exact False.elim (hd_notS hdS)
    · exact False.elim (hd_notK hdK)
    · exact Finset.mem_union_left _ hdY
    · rw [hRpart, Finset.mem_union, Finset.mem_union] at hdR
      rcases hdR with (hdR0 | hdRi) | hdInf
      · exact False.elim (hd_nj ((mem_jmsX_iff.mp ((mem_refinedR0_iff.mp hdR0).2 hvjK)).symm))
      · exact False.elim (hd_notRi hdRi)
      · exact Finset.mem_union_right _ hdInf
  have hd_adj : ∀ d ∈ A, G.Adj vᵢ d := fun d hd ↦
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).1).2
  have hd_nadj : ∀ d ∈ A, ¬ G.Adj vⱼ d := fun d hd h ↦ by
    apply (Finset.mem_sdiff.mp hd).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).2
  have hY_le := card_inter_jmsY_le_one_of_adj_refinedRi hnb hno11 ha hb hab
  have hex_inf : ∃ d ∈ refinedRInf G p q, G.Adj vᵢ d ∧ ¬ G.Adj vⱼ d := by
    rcases Finset.mem_union.mp (hd_loc d₀ hd₀) with hd₀Y | hd₀Inf
    · rcases Finset.mem_union.mp (hd_loc d₁ hd₁.2) with hd₁Y | hd₁Inf
      · exfalso
        have hsub : ({d₀, d₁} : Finset (Fin n)) ⊆ jmsX G vᵢ ∩ jmsY G p := fun u hu ↦ by
          rcases Finset.mem_insert.mp hu with hu0 | hu1
          · rw [hu0]; exact Finset.mem_inter.mpr ⟨mem_jmsX_iff.mpr (hd_adj d₀ hd₀), hd₀Y⟩
          · rw [Finset.mem_singleton.mp hu1]
            exact Finset.mem_inter.mpr ⟨mem_jmsX_iff.mpr (hd_adj d₁ hd₁.2), hd₁Y⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hd₁.1.symm] at hle; omega
      · exact ⟨d₁, hd₁Inf, hd_adj d₁ hd₁.2, hd_nadj d₁ hd₁.2⟩
    · exact ⟨d₀, hd₀Inf, hd_adj d₀ hd₀, hd_nadj d₀ hd₀⟩
  obtain ⟨d, hdInf, hvid, hnvjd⟩ := hex_inf
  have hdR := refinedRInf_subset_jmsR G p q hdInf
  have haR := refinedRi_subset_jmsR G p q vᵢ ha
  have hbR := refinedRi_subset_jmsR G p q vᵢ hb
  have hd_notRi : d ∉ Rᵢ := Finset.disjoint_right.mp (disjoint_refinedRi_refinedRInf G p q vᵢ) hdInf
  have htr : IsPreWitnessTrail G vⱼ vᵢ [vⱼ, d, vᵢ, a, b, vᵢ] := by
    refine isPreWitnessTrail_six_of (ne_of_disj hKR hvjK hdR) hnvjd hvid.symm
      (ne_of_disj hKR hvᵢK haR) (fun h ↦ not_adj_of_mem_refinedRi ha h.symm) hab
      (ne_of_disj hKR.symm hbR hvᵢK) (not_adj_of_mem_refinedRi hb) ?_ ?_ ?_ ?_
    · exact fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨hv, _⟩ | ⟨hv, _⟩
        · exact hvj_ne hv
        · exact (ne_of_disj hKR hvjK haR) hv
    · exact fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨hv, _⟩ | ⟨hv, _⟩
        · exact (ne_of_disj hKR hvjK hbR) hv
        · exact hvj_ne hv
    · exact fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨hvb, _⟩ | ⟨_, hab'⟩
        · exact (ne_of_disj hKR hvᵢK hbR) hvb
        · exact hab.ne hab'
    · exact fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨hd_a, _⟩ | ⟨hd_b, _⟩
        · exact hd_notRi (hd_a ▸ ha)
        · exact hd_notRi (hd_b ▸ hb)
  refine no_preWitnessTrail_between_jmsK hnb hno11 hvjK hvᵢK hvj_ne htr fun w hw ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hvjK, hvᵢK, hdR, haR, hbR]

/-- **Step 1 degree-sequence preservation**: depressing the degree sequence of `caseTwoUpwardGraph`
at `(p, q)` keeps it in `simpleRegion n σ c₁ c₂`. -/
theorem caseTwoUpwardGraph_depressSeq_mem_simpleRegion {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q vᵢ : Fin n} {G : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t) (hvᵢK : vᵢ ∈ jmsK G p)
    (hRi_adj : ∃ a ∈ refinedRi G p q vᵢ, ∃ b ∈ refinedRi G p q vᵢ, G.Adj a b) :
    depressSeq (fun v ↦ ((caseTwoUpwardGraph G p q vᵢ).neighborSet v).ncard) p q ∈
      simpleRegion n σ c₁ c₂ := by
  have hno7 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 7 p q t :=
    fun ⟨t, ht⟩ ↦ hno11 ⟨t, ht.mono (by decide)⟩
  obtain ⟨_, _, _, hSR, _, _, _, _, _, _, hSK, _, _, _, _, _, _, _, _⟩ :=
    jms_initial_structure hnb hno7
  let D_star : Fin n → ℕ := fun v ↦ ((caseTwoUpwardGraph G p q vᵢ).neighborSet v).ncard
  let D' : Fin n → ℕ := depressSeq D_star p q
  have hnot_eq : ∀ s ∈ jmsS p q, D_star s = perturbSeq D p q s := fun s hs ↦ by
    have hs_notRi : s ∉ refinedRi G p q vᵢ := fun h ↦
      Finset.disjoint_left.mp hSR hs (refinedRi_subset_jmsR G p q vᵢ h)
    have hs_nev : s ≠ vᵢ := ne_of_disj hSK hs hvᵢK
    have hset := caseTwoUpwardGraph_neighborSet_of_notMem (G := G) (p := p) (q := q)
      hs_notRi hs_nev
    rw [show D_star s = ((caseTwoUpwardGraph G p q vᵢ).neighborSet s).ncard from rfl, hset,
      mem_realizations_iff.mp hG s]
  have hp_mem : p ∈ jmsS p q := mem_jmsS_iff.mpr (Or.inl rfl)
  have hq_mem : q ∈ jmsS p q := mem_jmsS_iff.mpr (Or.inr rfl)
  have hp1 : 1 ≤ D_star p := by
    have := (mem_simpleRegion_iff.mp hD).1.pos p
    rw [hnot_eq p hp_mem, perturbSeq_apply]; omega
  have hq1 : 1 ≤ D_star q := by
    have := (mem_simpleRegion_iff.mp hD).1.pos q
    rw [hnot_eq q hq_mem, perturbSeq_apply]; omega
  have hpq2 : p = q → 2 ≤ D_star p := fun hpq ↦ by
    have := (mem_simpleRegion_iff.mp hD).1.pos p
    subst hpq; rw [hnot_eq p hp_mem, perturbSeq_apply_self]; omega
  have hsum_star : ∑ v : Fin n, D_star v = ∑ v : Fin n, perturbSeq D p q v := by
    rw [show ∑ v : Fin n, D_star v = ∑ v : Fin n, (G.neighborSet v).ncard from
      caseTwoUpwardGraph_sum_ncard_eq hvᵢK]
    exact Finset.sum_congr rfl fun v _ ↦ mem_realizations_iff.mp hG v
  have hsum_eq : ∑ v : Fin n, D' v = σ := by
    have h1 := sum_depressSeq D_star hp1 hq1 hpq2
    have h2 := sum_perturbSeq D p q
    have h3 := (mem_simpleRegion_iff.mp hD).2.2
    change ∑ v : Fin n, D' v + 2 = ∑ v : Fin n, D_star v at h1
    rw [hsum_star, h2, h3] at h1
    omega
  have heven : Even (∑ v : Fin n, D' v) := by
    rw [hsum_eq, ← (mem_simpleRegion_iff.mp hD).2.2]
    exact (mem_simpleRegion_iff.mp hD).1.even_sum
  have hlt_n : ∀ v : Fin n, D_star v < n := fun v ↦ by
    classical
    have hsub : (caseTwoUpwardGraph G p q vᵢ).neighborSet v ⊆
        ((Finset.univ.erase v : Finset (Fin n)) : Set (Fin n)) := fun u hu ↦ by
      rw [mem_neighborSet] at hu
      rw [Finset.mem_coe, Finset.mem_erase]
      exact ⟨((caseTwoUpwardGraph G p q vᵢ).ne_of_adj hu).symm, Finset.mem_univ _⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin] at hle
    have hpos : 0 < n := Fin.pos v
    exact lt_of_le_of_lt hle (Nat.sub_lt hpos zero_lt_one)
  have hX_two := (card_jmsX_ge hD hG).2
  have hRi_pos1 : ∀ w ∈ refinedRi G p q vᵢ, 1 ≤ D_star w := fun w hw ↦ by
    classical
    have hwR := refinedRi_subset_jmsR G p q vᵢ hw
    have hsub : ((jmsX G p ∩ jmsX G w : Finset (Fin n)) : Set (Fin n)) ⊆
        (caseTwoUpwardGraph G p q vᵢ).neighborSet w := by
      have hKR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.2.2.2.1
      intro k hk
      rw [Finset.mem_coe, Finset.mem_inter] at hk
      have hkK : k ∈ jmsK G p := mem_jmsK_iff.mpr (Or.inl hk.1)
      have hwk : G.Adj w k := mem_jmsX_iff.mp hk.2
      rw [mem_neighborSet, caseTwoUpwardGraph_adj]
      refine ⟨hwk.ne, Or.inl ⟨hwk, fun y hy heq ↦ ?_⟩⟩
      have hyR := refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ hy)
      have hpyR := refinedRi_subset_jmsR G p q vᵢ (caseTwoParent_mem_refinedRi hy)
      exact sym2_ne_of_mem_disj hKR hkK hyR hpyR (Sym2.eq_swap ▸ heq)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at hle
    have hinter := Finset.card_inter_add_card_sdiff (jmsX G p) (jmsX G w)
    have hsdiff := card_sdiff_jmsX_le_one_of_mem_jmsR hwR
    change (jmsX G p ∩ jmsX G w).card ≤ D_star w at hle
    omega
  have hv_pos1 : 1 ≤ D_star vᵢ := by
    have hno7' : ¬ ∃ t : List (Fin n), IsWitnessTrail G 7 p q t := hno11.imp fun ⟨t, ht⟩ ↦
      ⟨t, ht.mono (by decide)⟩
    have hKR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.2.2.2.1
    have hK_cl := jms_isClique_jmsK hnb hno7'
    have hsub : (((jmsK G p).erase vᵢ : Finset (Fin n)) : Set (Fin n)) ⊆
        (caseTwoUpwardGraph G p q vᵢ).neighborSet vᵢ := by
      intro k hk
      rw [Finset.mem_coe, Finset.mem_erase] at hk
      have hadj : G.Adj vᵢ k := hK_cl hvᵢK hk.2 hk.1.symm
      rw [mem_neighborSet, caseTwoUpwardGraph_adj]
      refine ⟨hk.1.symm, Or.inl ⟨hadj, fun y hy heq ↦ ?_⟩⟩
      have hyR := refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ hy)
      have hpyR := refinedRi_subset_jmsR G p q vᵢ (caseTwoParent_mem_refinedRi hy)
      exact sym2_ne_of_mem_disj hKR hvᵢK hyR hpyR heq
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_erase_of_mem hvᵢK] at hle
    have hXK : (jmsX G p).card ≤ (jmsK G p).card :=
      Finset.card_le_card fun x hx ↦ mem_jmsK_iff.mpr (Or.inl hx)
    change (jmsK G p).card - 1 ≤ D_star vᵢ at hle
    omega
  have hRi_ge : ∀ w ∈ refinedRi G p q vᵢ, c₂ ≤ D_star w :=
    fun w hw ↦ caseTwoUpwardGraph_ncard_ge_of_mem_refinedRi hD hG hw
  have hRi_le : ∀ w ∈ refinedRi G p q vᵢ, D_star w ≤ c₁ := fun w hw ↦ by
    have hle := caseTwoUpwardGraph_ncard_le_of_mem_refinedRi hvᵢK hw
    have hw_notS : w ∉ jmsS p q :=
      Finset.disjoint_right.mp hSR (refinedRi_subset_jmsR G p q vᵢ hw)
    have hwp : w ≠ p := fun h ↦ hw_notS (mem_jmsS_iff.mpr (Or.inl h))
    have hwq : w ≠ q := fun h ↦ hw_notS (mem_jmsS_iff.mpr (Or.inr h))
    have hGw : (G.neighborSet w).ncard ≤ c₁ := by
      rw [mem_realizations_iff.mp hG w, perturbSeq_apply_of_ne D hwp hwq]
      exact ((mem_simpleRegion_iff.mp hD).2.1 w).2
    exact hle.trans hGw
  have hv_ge := caseTwoUpwardGraph_ncard_v_ge hD hG hnb hno11 hvᵢK
  have hv_le := caseTwoUpwardGraph_ncard_v_le hD hG hnb hno11 hvᵢK hRi_adj
  have hall : ∀ v : Fin n, (1 ≤ D' v ∧ D' v < n) ∧ (c₂ ≤ D' v ∧ D' v ≤ c₁) := fun v ↦ by
    by_cases hv_mem : v ∈ refinedRi G p q vᵢ ∨ v = vᵢ
    · have hv_notS : v ∉ jmsS p q := by
        rcases hv_mem with hvRi | rfl
        · exact Finset.disjoint_right.mp hSR (refinedRi_subset_jmsR G p q vᵢ hvRi)
        · exact Finset.disjoint_right.mp hSK hvᵢK
      have hvp : v ≠ p := fun h ↦ hv_notS (mem_jmsS_iff.mpr (Or.inl h))
      have hvq : v ≠ q := fun h ↦ hv_notS (mem_jmsS_iff.mpr (Or.inr h))
      have hD'_eq : D' v = D_star v := by simp [D', depressSeq_apply, hvp, hvq]
      rw [hD'_eq]
      rcases hv_mem with hvRi | rfl
      · exact ⟨⟨hRi_pos1 v hvRi, hlt_n v⟩, ⟨hRi_ge v hvRi, hRi_le v hvRi⟩⟩
      · exact ⟨⟨hv_pos1, hlt_n v⟩, ⟨hv_ge, hv_le⟩⟩
    · push Not at hv_mem
      have hset := caseTwoUpwardGraph_neighborSet_of_notMem (G := G) (p := p) (q := q)
        hv_mem.1 hv_mem.2
      have hD'_eq : D' v = D v := by
        simp only [D', depressSeq_apply]
        rw [show D_star v = (G.neighborSet v).ncard by simp [D_star, hset],
          mem_realizations_iff.mp hG v, perturbSeq_apply]
        omega
      rw [hD'_eq]
      exact ⟨⟨(mem_simpleRegion_iff.mp hD).1.pos v, (mem_simpleRegion_iff.mp hD).1.lt v⟩,
        (mem_simpleRegion_iff.mp hD).2.1 v⟩
  exact (mem_simpleRegion_iff).mpr
    ⟨(isDegreeSeq_iff _).mpr ⟨fun v ↦ (hall v).1, heven⟩, fun v ↦ (hall v).2, hsum_eq⟩

/-- In `caseTwoUpwardGraph G p q vᵢ`, every `z ∈ caseTwoRi0 G p q vᵢ` is non-adjacent to its
BFS parent `caseTwoParent G p q vᵢ z`. -/
theorem caseTwoUpwardGraph_not_adj_parent {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q vᵢ z : Fin n} (hvᵢK : vᵢ ∈ jmsK G p) (hz : z ∈ caseTwoRi0 G p q vᵢ) :
    ¬ (caseTwoUpwardGraph G p q vᵢ).Adj z (caseTwoParent G p q vᵢ z) := by
  rw [caseTwoUpwardGraph_adj]
  rintro ⟨_, ⟨_, hnot_del⟩ | ⟨y, hy, heq⟩⟩
  · exact hnot_del z hz rfl
  · have hKR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.2.2.2.1
    have hzR := refinedRi_subset_jmsR G p q vᵢ (caseTwoRi0_subset_refinedRi G p q vᵢ hz)
    have hpzR := refinedRi_subset_jmsR G p q vᵢ (caseTwoParent_mem_refinedRi hz)
    exact (sym2_ne_of_mem_disj hKR hvᵢK hzR hpzR) (Sym2.eq_swap ▸ heq.symm)

/-- When `refinedRi G p q vᵢ` contains an edge, `jmsR G p q` partitions into `refinedR0`,
`refinedRi G p q vᵢ`, and `refinedRInf`. -/
theorem caseTwo_jmsR_eq_of_adj_refinedRi {n : ℕ} {G : SimpleGraph (Fin n)} {p q vᵢ : Fin n}
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ t : List (Fin n), IsWitnessTrail G 11 p q t) (hvᵢK : vᵢ ∈ jmsK G p)
    (hRi_adj : ∃ a ∈ refinedRi G p q vᵢ, ∃ b ∈ refinedRi G p q vᵢ, G.Adj a b) :
    jmsR G p q = refinedR0 G p q ∪ refinedRi G p q vᵢ ∪ refinedRInf G p q :=
  jmsR_eq_of_adj_refinedRi hnb hno11 hvᵢK hRi_adj

end StepOneForest

end Papers.arxiv_2511_13564

