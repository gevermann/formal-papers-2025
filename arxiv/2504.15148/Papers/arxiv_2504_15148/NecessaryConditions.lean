module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehyun Lee, Melissa Keranen, "Uniformly
   resolvable decompositions of $K_v$ into $1$-factors and odd $n$-star factors",
   arXiv:2504.15148, https://arxiv.org/abs/2504.15148v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2504_15148.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necessary Conditions for $(K_2, K_{1, n})$-Uniformly Resolvable Decompositions

This module formalizes the degree, vertex-divisibility, and edge-counting identities for
$H$-factors and uniformly resolvable decompositions, culminating in the necessary arithmetic
conditions on $(v, r, s)$ for the existence of a $(K_2, K_{1, n})\text{-}\mathrm{URD}(v; r, s)$
when $n \ge 3$ is odd, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_15148.IsHFactor.exists_block_counts`,
  `Papers.arxiv_2504_15148.IsHFactor.card_dvd_card`,
  `Papers.arxiv_2504_15148.IsHFactor.card_mul_card_edgeFinset`,
  `Papers.arxiv_2504_15148.IsHFactor.exists_degree_eq`: block-count, vertex-divisibility,
  edge-cardinality, and degree-transfer laws for general $H$-factors on finite vertex sets.
- `Papers.arxiv_2504_15148.IsHFactor.k2Graph_even_card`,
  `Papers.arxiv_2504_15148.IsHFactor.k2Graph_degree_eq_one`,
  `Papers.arxiv_2504_15148.IsHFactor.k2Graph_two_mul_card_edgeFinset`: specialization to
  $1$-factors ($K_2$-factors).
- `Papers.arxiv_2504_15148.starK1n_degree_zero`,
  `Papers.arxiv_2504_15148.starK1n_degree_of_ne_zero`,
  `Papers.arxiv_2504_15148.starK1n_card_edgeFinset`,
  `Papers.arxiv_2504_15148.IsHFactor.starK1n_card_dvd`,
  `Papers.arxiv_2504_15148.IsHFactor.starK1n_edge_count`,
  `Papers.arxiv_2504_15148.IsHFactor.starK1n_degree_eq_or`: specialization to $n$-star factors
  ($K_{1, n}$-factors).
- `Papers.arxiv_2504_15148.urd_linear_necessary_eq`: the linear edge-counting identity
  $(n + 1) r + 2 n s = (n + 1)(v - 1)$.
- `Papers.arxiv_2504_15148.necessary_conditions_nat`,
  `Papers.arxiv_2504_15148.necessary_conditions`: full necessary conditions on $(v, r, s)$ in
  both natural-number and integer floor-bound / modular-congruence forms.

## Source correspondence

- Lemma 2.1 (`\label{ness}`, lines 121--154) and Equation (1) (`\label{eq1}`, line 134) of
  `main.tex` (`arXiv:2504.15148v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_15148

open SimpleGraph

/-! ### Block Partition Vertex, Degree, and Edge Transfer for `IsHFactor` -/

section HFactorCounting

variable {V W : Type*}

private noncomputable def blockEquiv {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    {B : Fin k → G.Subgraph} (eb : ∀ b, (B b).coe ≃g H)
    (hdisj : Pairwise (fun b₁ b₂ ↦ Disjoint (B b₁).verts (B b₂).verts))
    (hcov : (⋃ b, (B b).verts) = Set.univ) : Fin k × W ≃ V := by
  classical
  refine Equiv.ofBijective (fun p ↦ ((eb p.1).symm p.2).1) ⟨?_, ?_⟩
  · rintro ⟨b₁, w₁⟩ ⟨b₂, w₂⟩ heq
    dsimp only at heq
    have hb : b₁ = b₂ := by
      by_contra hne
      have hv₁ : ((eb b₁).symm w₁).1 ∈ (B b₁).verts := ((eb b₁).symm w₁).2
      have hv₂ : ((eb b₁).symm w₁).1 ∈ (B b₂).verts := heq ▸ ((eb b₂).symm w₂).2
      exact Set.disjoint_left.mp (hdisj hne) hv₁ hv₂
    subst hb
    have hsub : (eb b₁).symm w₁ = (eb b₁).symm w₂ := Subtype.ext heq
    exact Prod.ext rfl ((eb b₁).symm.injective hsub)
  · intro v
    have hv_mem : v ∈ ⋃ b, (B b).verts := by rw [hcov]; trivial
    obtain ⟨b, hv⟩ := Set.mem_iUnion.mp hv_mem
    refine ⟨(b, eb b ⟨v, hv⟩), ?_⟩
    simp

private def blockNeighborEquiv {G F : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    {B : Fin k → G.Subgraph} (eb : ∀ b, (B b).coe ≃g H)
    (hdisj : Pairwise (fun b₁ b₂ ↦ Disjoint (B b₁).verts (B b₂).verts))
    (hsup : (⨆ b, (B b).spanningCoe) = F) (b : Fin k) (u : (B b).verts) :
    F.neighborSet u.1 ≃ H.neighborSet (eb b u) := by
  have hadj_iff : ∀ w : V, F.Adj u.1 w ↔ (B b).Adj u.1 w := by
    intro w
    rw [← hsup, SimpleGraph.iSup_adj]
    refine ⟨fun ⟨b', hvw⟩ ↦ ?_, fun hvw ↦ ⟨b, hvw⟩⟩
    have hbb' : b = b' := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) u.2 ((B b').edge_vert hvw)
    exact hbb' ▸ hvw
  let e₁ : F.neighborSet u.1 ≃ (B b).coe.neighborSet u :=
    { toFun := fun w ↦ ⟨⟨w.1, (B b).edge_vert ((hadj_iff w.1).mp w.2).symm⟩,
        (hadj_iff w.1).mp w.2⟩
      invFun := fun w ↦ ⟨w.1.1, (hadj_iff w.1.1).mpr w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e₁.trans ((eb b).mapNeighborSet u)

/-- In a finite $H$-factor `F` of `G`, every vertex of `V` has the same degree in `F` as some
vertex of `W` in `H`. -/
theorem IsHFactor.exists_degree_eq [Fintype V] [Fintype W] {G F : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel F.Adj] [DecidableRel H.Adj]
    (hF : IsHFactor G H F) (v : V) : ∃ w : W, F.degree v = H.degree w := by
  obtain ⟨k, B, hiso, hdisj, hcov, hsup⟩ := isHFactor_iff.mp hF
  let eb : ∀ b, (B b).coe ≃g H := fun b ↦ Classical.choice (hiso b)
  have hv_mem : v ∈ ⋃ b, (B b).verts := by rw [hcov]; trivial
  obtain ⟨b, hv⟩ := Set.mem_iUnion.mp hv_mem
  refine ⟨eb b ⟨v, hv⟩, ?_⟩
  rw [← F.card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
  exact Fintype.card_congr (blockNeighborEquiv eb hdisj hsup b ⟨v, hv⟩)

/-- If `F` is an $H$-factor of `G` on finite vertex types, then there exists a block count `k`
with `Fintype.card V = k * Fintype.card W` and `F.edgeFinset.card = k * H.edgeFinset.card`. -/
theorem IsHFactor.exists_block_counts [Fintype V] [Fintype W] {G F : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel F.Adj] [DecidableRel H.Adj]
    (hF : IsHFactor G H F) :
    ∃ k : ℕ, Fintype.card V = k * Fintype.card W ∧
      F.edgeFinset.card = k * H.edgeFinset.card := by
  obtain ⟨k, B, hiso, hdisj, hcov, hsup⟩ := isHFactor_iff.mp hF
  let eb : ∀ b, (B b).coe ≃g H := fun b ↦ Classical.choice (hiso b)
  let φ : Fin k × W ≃ V := blockEquiv eb hdisj hcov
  refine ⟨k, ?_, ?_⟩
  · rw [← Fintype.card_congr φ, Fintype.card_prod, Fintype.card_fin]
  · have hdeg : ∀ (b : Fin k) (w : W), F.degree (φ (b, w)) = H.degree w := by
      intro b w
      let u : (B b).verts := (eb b).symm w
      have hφ : φ (b, w) = u.1 := rfl
      have hu : eb b u = w := (eb b).apply_symm_apply w
      rw [hφ, ← hu, ← F.card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
      exact Fintype.card_congr (blockNeighborEquiv eb hdisj hsup b u)
    have hsum : ∑ v : V, F.degree v = 2 * (k * H.edgeFinset.card) := by
      rw [← φ.sum_comp (fun v ↦ F.degree v), Fintype.sum_prod_type]
      simp_rw [hdeg, H.sum_degrees_eq_twice_card_edges]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [F.sum_degrees_eq_twice_card_edges] at hsum
    exact Nat.eq_of_mul_eq_mul_left zero_lt_two hsum

/-- In any $H$-factor on finite vertex types, `Fintype.card W` divides `Fintype.card V`. -/
theorem IsHFactor.card_dvd_card [Fintype V] [Fintype W] {G F : SimpleGraph V}
    {H : SimpleGraph W} (hF : IsHFactor G H F) :
    Fintype.card W ∣ Fintype.card V := by
  classical
  obtain ⟨k, hV, -⟩ := hF.exists_block_counts
  exact ⟨k, by rw [mul_comm]; exact hV⟩

/-- Cross-multiplied edge-count identity for an $H$-factor on finite vertex types. -/
theorem IsHFactor.card_mul_card_edgeFinset [Fintype V] [Fintype W] {G F : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel F.Adj] [DecidableRel H.Adj]
    (hF : IsHFactor G H F) :
    Fintype.card W * F.edgeFinset.card = H.edgeFinset.card * Fintype.card V := by
  obtain ⟨k, hV, hE⟩ := hF.exists_block_counts
  rw [hV, hE]
  ring

end HFactorCounting

/-! ### Specializations to $K_2$-Factors and $K_{1, n}$-Factors -/

section ModelFactors

variable {V : Type*}

/-- A finite graph admitting a `k2Graph`-factor has an even number of vertices. -/
theorem IsHFactor.k2Graph_even_card [Fintype V] {G F : SimpleGraph V}
    (hF : IsHFactor G k2Graph F) : Even (Fintype.card V) :=
  even_card_of_isKFactor_one (isHFactor_k2Graph_iff.mp hF)

/-- Every vertex in a `k2Graph`-factor has degree `1`. -/
theorem IsHFactor.k2Graph_degree_eq_one [Fintype V] {G F : SimpleGraph V}
    [DecidableRel F.Adj] (hF : IsHFactor G k2Graph F) (v : V) : F.degree v = 1 :=
  (isHFactor_k2Graph_iff.mp hF).degree_eq v

/-- Twice the number of edges in a `k2Graph`-factor equals `Fintype.card V`. -/
theorem IsHFactor.k2Graph_two_mul_card_edgeFinset [Fintype V] {G F : SimpleGraph V}
    [DecidableRel F.Adj] (hF : IsHFactor G k2Graph F) :
    2 * F.edgeFinset.card = Fintype.card V := by
  rw [← F.sum_degrees_eq_twice_card_edges]
  simp [hF.k2Graph_degree_eq_one]

private theorem degree_eq_of_eq {W : Type*} [Fintype W] {G₁ G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) (w : W) :
    G₁.degree w = G₂.degree w := by
  have henc : ((G₁.degree w : ℕ) : ℕ∞) = ((G₂.degree w : ℕ) : ℕ∞) := by
    rw [← G₁.encard_neighborSet w, ← G₂.encard_neighborSet w, h]
  exact Nat.cast_injective henc

/-- The center `0` of `starK1n n` has degree `n`. -/
theorem starK1n_degree_zero (n : ℕ) :
    (starK1n n).degree 0 = n := by
  rw [degree_eq_of_eq (starK1n_def n) 0, degree_starGraph_center, Fintype.card_fin]
  omega

/-- Every non-center vertex `i ≠ 0` of `starK1n n` has degree `1`. -/
theorem starK1n_degree_of_ne_zero {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ 0) :
    (starK1n n).degree i = 1 := by
  rw [degree_eq_of_eq (starK1n_def n) i, degree_starGraph_of_ne_center hi]

/-- The canonical $n$-star `starK1n n` has `n` edges. -/
theorem starK1n_card_edgeFinset (n : ℕ) :
    (starK1n n).edgeFinset.card = n := by
  have hsum := (starK1n n).sum_degrees_eq_twice_card_edges
  rw [Fin.sum_univ_succ, starK1n_degree_zero] at hsum
  have hleaves : ∀ j : Fin n, (starK1n n).degree j.succ = 1 :=
    fun j ↦ starK1n_degree_of_ne_zero (Fin.succ_ne_zero j)
  simp_rw [hleaves] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  omega

/-- If `G` admits a `starK1n n`-factor, then `n + 1` divides `Fintype.card V`. -/
theorem IsHFactor.starK1n_card_dvd [Fintype V] {G F : SimpleGraph V} {n : ℕ}
    (hF : IsHFactor G (starK1n n) F) : (n + 1) ∣ Fintype.card V := by
  simpa using hF.card_dvd_card

/-- If `F` is a `starK1n n`-factor on a finite vertex type, then
`(n + 1) * F.edgeFinset.card = n * Fintype.card V`. -/
theorem IsHFactor.starK1n_edge_count [Fintype V] {G F : SimpleGraph V}
    [DecidableRel F.Adj] {n : ℕ} (hF : IsHFactor G (starK1n n) F) :
    (n + 1) * F.edgeFinset.card = n * Fintype.card V := by
  have h := hF.card_mul_card_edgeFinset
  rwa [Fintype.card_fin, starK1n_card_edgeFinset] at h

/-- Every vertex in a `starK1n n`-factor has degree either `n` or `1`. -/
theorem IsHFactor.starK1n_degree_eq_or [Fintype V] {G F : SimpleGraph V}
    [DecidableRel F.Adj] {n : ℕ} (hF : IsHFactor G (starK1n n) F) (v : V) :
    F.degree v = n ∨ F.degree v = 1 := by
  obtain ⟨i, hi⟩ := hF.exists_degree_eq v
  by_cases h0 : i = 0
  · subst h0; exact Or.inl (hi.trans (starK1n_degree_zero n))
  · exact Or.inr (hi.trans (starK1n_degree_of_ne_zero h0))

end ModelFactors

/-! ### Edge-Counting Identity and Necessary Conditions -/

section Necessary

private theorem degree_eq_sum_of_disjoint_iSup {V ι : Type*} [Fintype V]
    [Fintype ι] {G : SimpleGraph V} {S : ι → SimpleGraph V}
    [DecidableRel G.Adj] [∀ a, DecidableRel (S a).Adj]
    (hd : Pairwise (fun a b ↦ Disjoint (S a) (S b))) (hsup : (⨆ a, S a) = G) (u : V) :
    G.degree u = ∑ a : ι, (S a).degree u := by
  classical
  have hfin : G.neighborFinset u = Finset.univ.biUnion fun a ↦ (S a).neighborFinset u := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      ← hsup, SimpleGraph.iSup_adj]
  have hdisj : ((Finset.univ : Finset ι) : Set ι).Pairwise
      fun a b ↦ Disjoint ((S a).neighborFinset u) ((S b).neighborFinset u) :=
    fun a _ b _ hab ↦ disjoint_neighborFinset_of_disjoint (S a) (S b) u (hd hab)
  rw [← G.card_neighborFinset_eq_degree, hfin, Finset.card_biUnion hdisj]
  simp_rw [card_neighborFinset_eq_degree]

private theorem card_edgeFinset_eq_sum_of_disjoint_iSup {V ι : Type*} [Fintype V]
    [Fintype ι] {G : SimpleGraph V} {S : ι → SimpleGraph V}
    [DecidableRel G.Adj] [∀ a, DecidableRel (S a).Adj]
    (hd : Pairwise (fun a b ↦ Disjoint (S a) (S b))) (hsup : (⨆ a, S a) = G) :
    G.edgeFinset.card = ∑ a : ι, (S a).edgeFinset.card := by
  have hdeg : ∑ u : V, G.degree u = ∑ a : ι, ∑ u : V, (S a).degree u := by
    simp_rw [degree_eq_sum_of_disjoint_iSup hd hsup]
    exact Finset.sum_comm
  rw [G.sum_degrees_eq_twice_card_edges] at hdeg
  simp_rw [(S _).sum_degrees_eq_twice_card_edges, ← Finset.mul_sum] at hdeg
  omega

private theorem two_mul_card_edgeFinset_completeGraph (V : Type*) [Fintype V] [DecidableEq V] :
    2 * (completeGraph V).edgeFinset.card = Fintype.card V * (Fintype.card V - 1) := by
  rw [← (completeGraph V).sum_degrees_eq_twice_card_edges]
  simp

/-- Linear edge-counting equation `(n + 1) * r + 2 * n * s = (n + 1) * (v - 1)` for any
`(K₂, K_{1, n})`-uniformly resolvable decomposition of `K_v` with `1 ≤ v`. -/
theorem urd_linear_necessary_eq {n v r s : ℕ} (hv : 1 ≤ v)
    (h : HasCompleteURD k2Graph (starK1n n) v r s) :
    (n + 1) * r + 2 * n * s = (n + 1) * (v - 1) := by
  classical
  obtain ⟨F₁, F₂, hU⟩ := hasURD_iff.mp (hasCompleteURD_iff.mp h)
  obtain ⟨hF₁, hF₂, hdisj, hsup⟩ := isURD_iff.mp hU
  have hedges : (completeGraph (Fin v)).edgeFinset.card =
      (∑ i : Fin r, (F₁ i).edgeFinset.card) + (∑ j : Fin s, (F₂ j).edgeFinset.card) := by
    rw [card_edgeFinset_eq_sum_of_disjoint_iSup hdisj hsup, Fintype.sum_sum_type]
    rfl
  have h1 : 2 * (n + 1) * (∑ i : Fin r, (F₁ i).edgeFinset.card) = (n + 1) * r * v := by
    calc
      2 * (n + 1) * (∑ i : Fin r, (F₁ i).edgeFinset.card)
          = (n + 1) * (2 * ∑ i : Fin r, (F₁ i).edgeFinset.card) := by ring
      _ = (n + 1) * ∑ i : Fin r, (2 * (F₁ i).edgeFinset.card) := by rw [Finset.mul_sum]
      _ = (n + 1) * ∑ _ : Fin r, v := by
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            simpa using (hF₁ i).k2Graph_two_mul_card_edgeFinset
      _ = (n + 1) * r * v := by simp [Finset.sum_const, smul_eq_mul]; ring
  have h2 : 2 * (n + 1) * (∑ j : Fin s, (F₂ j).edgeFinset.card) = 2 * n * s * v := by
    calc
      2 * (n + 1) * (∑ j : Fin s, (F₂ j).edgeFinset.card)
          = 2 * ∑ j : Fin s, ((n + 1) * (F₂ j).edgeFinset.card) := by
              rw [mul_assoc, Finset.mul_sum]
      _ = 2 * ∑ _ : Fin s, (n * v) := by
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            simpa using (hF₂ j).starK1n_edge_count
      _ = 2 * n * s * v := by simp [Finset.sum_const, smul_eq_mul]; ring
  have htop : 2 * (n + 1) * (completeGraph (Fin v)).edgeFinset.card =
      (n + 1) * (v - 1) * v := by
    have ht := two_mul_card_edgeFinset_completeGraph (Fin v)
    rw [Fintype.card_fin] at ht
    calc
      2 * (n + 1) * (completeGraph (Fin v)).edgeFinset.card
          = (n + 1) * (2 * (completeGraph (Fin v)).edgeFinset.card) := by ring
      _ = (n + 1) * (v * (v - 1)) := by rw [ht]
      _ = (n + 1) * (v - 1) * v := by ring
  have hmul : ((n + 1) * r + 2 * n * s) * v = ((n + 1) * (v - 1)) * v := by
    have hlin : 2 * (n + 1) * (completeGraph (Fin v)).edgeFinset.card =
        2 * (n + 1) * (∑ i : Fin r, (F₁ i).edgeFinset.card) +
          2 * (n + 1) * (∑ j : Fin s, (F₂ j).edgeFinset.card) := by
      rw [hedges, mul_add]
    rw [htop, h1, h2] at hlin
    linarith
  exact Nat.eq_of_mul_eq_mul_right hv hmul

/-- Natural-number necessary conditions for the existence of a `(K₂, K_{1, n})`-URD of `K_v`
when `n ≥ 3` is odd and `1 ≤ v`. -/
theorem necessary_conditions_nat {n v r s : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hv : 1 ≤ v)
    (h : HasCompleteURD k2Graph (starK1n n) v r s) :
    (∃ x : ℕ, x ≤ (v - 1) / (2 * n) ∧ s = (n + 1) * x ∧ r = v - 1 - 2 * n * x) ∧
      (0 < r → Even v) ∧ (0 < s → (n + 1) ∣ v) := by
  classical
  have heq1 := urd_linear_necessary_eq hv h
  obtain ⟨F₁, F₂, hU⟩ := hasURD_iff.mp (hasCompleteURD_iff.mp h)
  obtain ⟨hF₁, hF₂, hdisj, hsup⟩ := isURD_iff.mp hU
  rcases hn_odd with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  let u₀ : Fin v := ⟨0, hv⟩
  have hdeg_u₀ : v - 1 = r + ∑ j : Fin s, (F₂ j).degree u₀ := by
    have hd := degree_eq_sum_of_disjoint_iSup hdisj hsup u₀
    have htop_deg : (completeGraph (Fin v)).degree u₀ = v - 1 := by simp
    have hinl : ∀ i : Fin r, (Sum.elim F₁ F₂ (Sum.inl i)).degree u₀ = 1 :=
      fun i ↦ (hF₁ i).k2Graph_degree_eq_one u₀
    have hinr : ∀ j : Fin s, (Sum.elim F₁ F₂ (Sum.inr j)).degree u₀ = (F₂ j).degree u₀ :=
      fun j ↦ degree_eq_of_eq rfl u₀
    rw [htop_deg, Fintype.sum_sum_type] at hd
    simp_rw [hinl, hinr] at hd
    simpa using hd
  let X : Finset (Fin s) := Finset.univ.filter fun j ↦ (F₂ j).degree u₀ = 2 * m + 1
  let Y : Finset (Fin s) := Finset.univ.filter fun j ↦ (F₂ j).degree u₀ = 1
  have hXY_disj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro j hjX hjY
    rw [Finset.mem_filter] at hjX hjY
    omega
  have hXY_union : X ∪ Y = Finset.univ := by
    ext j
    simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (hF₂ j).starK1n_degree_eq_or u₀
  let x : ℕ := X.card
  let y : ℕ := Y.card
  have hxy_s : x + y = s := by
    have hc : (X ∪ Y).card = (Finset.univ : Finset (Fin s)).card := congrArg Finset.card hXY_union
    rw [Finset.card_union_of_disjoint hXY_disj, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hsum_F2 : (∑ j : Fin s, (F₂ j).degree u₀) = (2 * m + 1) * x + y := by
    rw [← hXY_union, Finset.sum_union hXY_disj]
    have hX : ∑ j ∈ X, (F₂ j).degree u₀ = (2 * m + 1) * x := by
      calc
        ∑ j ∈ X, (F₂ j).degree u₀ = ∑ _ ∈ X, (2 * m + 1) :=
            Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
        _ = (2 * m + 1) * x := by simp [x, Finset.sum_const, smul_eq_mul, mul_comm]
    have hY : ∑ j ∈ Y, (F₂ j).degree u₀ = y := by
      calc
        ∑ j ∈ Y, (F₂ j).degree u₀ = ∑ _ ∈ Y, 1 :=
            Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
        _ = y := by simp [y]
    rw [hX, hY]
  have hy_eq : y = (2 * m + 1) * x := by
    have hdeg_lin : r + ((2 * m + 1) * x + y) = v - 1 := by linarith
    have hz : ((2 * (m : ℤ)) : ℤ) * ((y : ℤ) - ((2 * (m : ℤ) + 1) * (x : ℤ))) = 0 := by
      have heq1_z : ((2 * (m : ℤ) + 1 + 1) * (r : ℤ)) +
          2 * (2 * (m : ℤ) + 1) * (s : ℤ) =
          (2 * (m : ℤ) + 1 + 1) * ((v - 1 : ℕ) : ℤ) := by exact_mod_cast heq1
      have hs_z : (x : ℤ) + (y : ℤ) = (s : ℤ) := by exact_mod_cast hxy_s
      have hr_z : (r : ℤ) = ((v - 1 : ℕ) : ℤ) - (2 * (m : ℤ) + 1) * (x : ℤ) - (y : ℤ) := by
        have hr_z0 : (r : ℤ) + ((2 * (m : ℤ) + 1) * (x : ℤ) + (y : ℤ)) =
            ((v - 1 : ℕ) : ℤ) := by exact_mod_cast hdeg_lin
        linarith
      calc
        (2 * (m : ℤ)) * ((y : ℤ) - (2 * (m : ℤ) + 1) * (x : ℤ))
            = ((2 * (m : ℤ) + 1 + 1) *
                  (((v - 1 : ℕ) : ℤ) - (2 * (m : ℤ) + 1) * (x : ℤ) - (y : ℤ)) +
                2 * (2 * (m : ℤ) + 1) * ((x : ℤ) + (y : ℤ))) -
                (2 * (m : ℤ) + 1 + 1) * ((v - 1 : ℕ) : ℤ) := by ring
        _ = ((2 * (m : ℤ) + 1 + 1) * (r : ℤ) + 2 * (2 * (m : ℤ) + 1) * (s : ℤ)) -
              (2 * (m : ℤ) + 1 + 1) * ((v - 1 : ℕ) : ℤ) := by rw [← hr_z, hs_z]
        _ = 0 := by linarith
    have hm_ne : (2 * (m : ℤ)) ≠ 0 := by omega
    have hyx_z : (y : ℤ) - (2 * (m : ℤ) + 1) * (x : ℤ) = 0 :=
      (mul_eq_zero.mp hz).resolve_left hm_ne
    have hyx_eq : (y : ℤ) = (((2 * m + 1) * x : ℕ) : ℤ) := by push_cast; linarith
    exact Int.ofNat.inj hyx_eq
  have hs_eq : s = (2 * m + 1 + 1) * x := by
    rw [← hxy_s, hy_eq]; ring
  have hr_sum : r + 2 * (2 * m + 1) * x = v - 1 := by
    have hmul2 : (2 * m + 1) * x + (2 * m + 1) * x = 2 * (2 * m + 1) * x := by ring
    linarith
  have hx_le : x ≤ (v - 1) / (2 * (2 * m + 1)) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have hcomm : x * (2 * (2 * m + 1)) = 2 * (2 * m + 1) * x := by ring
    linarith
  refine ⟨⟨x, hx_le, hs_eq, by omega⟩, ?_, ?_⟩
  · intro hr
    simpa using (hF₁ ⟨0, hr⟩).k2Graph_even_card
  · intro hs
    simpa using (hF₂ ⟨0, hs⟩).starK1n_card_dvd

/-- Necessary conditions for the existence of a $(K_2, K_{1, n})\text{-}\mathrm{URD}(v; r, s)$
when $n \ge 3$ is odd and $1 \le v$, in integer floor-bound and modular-congruence form. -/
theorem necessary_conditions {n v r s : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n) (hv : 1 ≤ v)
    (h : HasCompleteURD k2Graph (starK1n n) v r s) :
    (∃ x : ℤ, 0 ≤ x ∧ x ≤ ⌊((v : ℚ) - 1) / (2 * (n : ℚ))⌋ ∧
        (s : ℤ) = ((n : ℤ) + 1) * x ∧ (r : ℤ) = (v : ℤ) - 1 - 2 * (n : ℤ) * x) ∧
      (0 < r → v ≡ 0 [MOD 2]) ∧ (0 < s → v ≡ 0 [MOD (n + 1)]) := by
  obtain ⟨⟨x, hx_le, hs_eq, hr_eq⟩, heven, hdvd⟩ := necessary_conditions_nat hn_odd hn3 hv h
  have h2n_pos : 0 < 2 * n := by omega
  have h2nx_le : 2 * n * x ≤ v - 1 := by
    have hcomm : x * (2 * n) = 2 * n * x := by ring
    linarith [(Nat.le_div_iff_mul_le h2n_pos).mp hx_le]
  refine ⟨⟨(x : ℤ), Int.natCast_nonneg x, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [Int.le_floor, Int.cast_natCast, le_div_iff₀ (by positivity)]
    have hq : ((2 * n * x : ℕ) : ℚ) ≤ ((v - 1 : ℕ) : ℚ) := Nat.cast_le.mpr h2nx_le
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hv, Nat.cast_one] at hq
    linarith
  · exact_mod_cast hs_eq
  · have hrz : ((r : ℕ) : ℤ) = ((v - 1 - 2 * n * x : ℕ) : ℤ) := congrArg Nat.cast hr_eq
    rw [Int.ofNat_sub h2nx_le, Int.ofNat_sub hv] at hrz
    push_cast at hrz
    linarith
  · intro hr
    rw [Nat.modEq_zero_iff_dvd]
    exact even_iff_two_dvd.mp (heven hr)
  · intro hs
    rw [Nat.modEq_zero_iff_dvd]
    exact hdvd hs

end Necessary

end Papers.arxiv_2504_15148
