module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Aubian, Marthe Bonamy, Romain
   Bourneuf, Oscar Fontaine, Lucas Picasarri-Arrieta, "On cuts of small chromatic number in
   sparse graphs", arXiv:2510.01791, https://arxiv.org/abs/2510.01791v1, DOI:
   https://doi.org/10.1016/j.disc.2026.115052. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteIndependence
public import PaperLib.Combinatorics.SimpleGraph.ChromaticCut
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Chain-of-Cliques Construction and Separator Lower Bounds

This module formalizes the chain-of-cliques graph construction and quantitative parameter
selection from `arXiv:2510.01791` under standard Lean axioms. Starting from a bounded-degree
balanced bipartite graph `H` without large bi-holes (guaranteed by the
Axenovich–Sereni–Snyder–Weber theorem), we form a chain of `β` cliques `A₁, ..., A_β` of size `α`
with consecutive layers joined according to `H`, prove that every separator of the resulting graph
contains a `k`-clique (and hence induces a subgraph of chromatic number at least `k`), bound its
edge count and average degree, and establish both qualitative and explicit `Θ`-order quantitative
parameter bounds in `ε`.

## Main declarations

- `Papers.arxiv_2510_01791.thm_assw_bihole`: bounded-degree balanced bipartite graphs with no
  bi-hole of size at least `8 * (ln Δ / Δ) * n`.
- `Papers.arxiv_2510_01791.chainLayer`, `Papers.arxiv_2510_01791.chainGraph`: the `i`-th
  layer `A_i` and the `β × α` chain-of-cliques graph built from a bipartite template `H`.
- `Papers.arxiv_2510_01791.chainGraph_separator_contains_clique`,
  `Papers.arxiv_2510_01791.claim_chainGraph_separator_chromaticNumber_ge`: every separator of
  `chainGraph α β H` contains a `k`-clique and induces chromatic number at least `k`.
- `Papers.arxiv_2510_01791.card_edgeFinset_chainGraph_le`,
  `Papers.arxiv_2510_01791.averageDegree_chainGraph_le`,
  `Papers.arxiv_2510_01791.claim_chainGraph_averageDegree_lt`: upper bounds on the edge count
  and average degree of `chainGraph α β H`.
- `Papers.arxiv_2510_01791.exists_quantitative_assw_parameters`,
  `Papers.arxiv_2510_01791.exists_assw_parameters`,
  `Papers.arxiv_2510_01791.exists_large_graph_clique_separator_of_ge`: explicit quantitative
  `Θ((1/ε) ln(1/ε))` and `Θ((1/ε²) ln(1/ε))` parameter choices and arbitrarily large `n`-vertex
  witnesses on `Fin n`.

## Source correspondence

- `arXiv:2510.01791`, `\label{sec:proofs}` (`main.tex`, lines 245–307):
  - `\label{thm:ASSW}` (`main.tex`, lines 252–254): `thm_assw_bihole`.
  - Chain construction (`main.tex`, lines 270–274): `chainLayer`, `chainGraph`,
    `isClique_chainLayer`, `chainGraph_adj_succ`.
  - First claim (`main.tex`, lines 276–287): `chainGraph_separator_exists_antiComplete_step`,
    `chainGraph_separator_card_inter_ge`, `chainGraph_separator_contains_clique`,
    `claim_chainGraph_separator_chromaticNumber_ge`.
  - Second claim (`main.tex`, lines 289–300): `card_edgeFinset_chainGraph_le`,
    `averageDegree_chainGraph_le`, `claim_chainGraph_averageDegree_lt`.
  - Parameter selection and quantitative remark (`main.tex`, lines 263–264, 304–306):
    `exists_assw_parameters`, `exists_quantitative_assw_parameters`,
    `exists_large_graph_clique_separator_of_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_01791

/-! ### 1. Bounded-Degree Balanced Bipartite Graphs Without Large Bi-Holes -/

/-- For every integer `Δ ≥ 27` and every integer `n ≥ Δ / ln Δ`, there exists an `n × n` bipartite
graph `H ≤ completeBipartiteGraph (Fin n) (Fin n)` in which every vertex `Sum.inl a` has degree at
most `Δ` and `H` contains no bi-hole of size `k` whenever `8 * (ln Δ / Δ) * n ≤ k`. -/
theorem thm_assw_bihole {Δ n : ℕ} (hΔ : 27 ≤ Δ) (hn : (Δ : ℝ) / Real.log Δ ≤ n) :
    ∃ (H : SimpleGraph (Fin n ⊕ Fin n)) (_ : DecidableRel H.Adj),
      H ≤ completeBipartiteGraph (Fin n) (Fin n) ∧
        (∀ a : Fin n, H.degree (Sum.inl a) ≤ Δ) ∧
        ∀ k : ℕ, 8 * (Real.log Δ / Δ) * n ≤ k → ¬ H.HasBiHole k :=
  SimpleGraph.exists_bipartite_maxDegree_inl_le_and_not_hasBiHole hΔ hn

/-- Every bi-hole `(A', B')` of size `s` in a bipartite graph `H` satisfying the bi-hole absence
condition `∀ k, B ≤ k → ¬ H.HasBiHole k` has `s < B`. -/
private lemma lt_of_isBiHole_of_forall_not_hasBiHole {α : ℕ} {H : SimpleGraph (Fin α ⊕ Fin α)}
    {B : ℝ} (hno : ∀ k : ℕ, B ≤ k → ¬ H.HasBiHole k) {A' B' : Finset (Fin α)} {s : ℕ}
    (hbi : H.IsBiHole A' B' s) : (s : ℝ) < B := by
  by_contra hge
  exact hno s (le_of_not_gt hge) (SimpleGraph.hasBiHole_iff.mpr ⟨A', B', hbi⟩)

/-! ### 2. Chain-of-Cliques Graph Construction -/

/-- The `i`-th vertex layer `{p | p.1 = i}` of the `β × α` chain graph on `Fin β × Fin α`. -/
def chainLayer (α β : ℕ) (i : Fin β) : Set (Fin β × Fin α) :=
  {p | p.1 = i}

/-- Definitional expansion of `chainLayer`. -/
theorem chainLayer_def (α β : ℕ) (i : Fin β) :
    chainLayer α β i = {p | p.1 = i} := by
  rfl

/-- Membership characterization for `chainLayer`. -/
@[simp, grind =]
theorem mem_chainLayer_iff {α β : ℕ} {i : Fin β} {p : Fin β × Fin α} :
    p ∈ chainLayer α β i ↔ p.1 = i := by
  rfl

/-- Given integers `α, β` and a graph `H` on `Fin α ⊕ Fin α`, `chainGraph α β H` is the simple
graph on `Fin β × Fin α` in which each layer `{i} × Fin α` is a clique and consecutive layers
`{i} × Fin α` and `{i + 1} × Fin α` are joined according to `H` (mapping the `i`-th layer to
`Sum.inl` and the `(i + 1)`-th layer to `Sum.inr`). -/
def chainGraph (α β : ℕ) (H : SimpleGraph (Fin α ⊕ Fin α)) : SimpleGraph (Fin β × Fin α) where
  Adj p q :=
    (p.1 = q.1 ∧ p.2 ≠ q.2) ∨
      (p.1.val + 1 = q.1.val ∧ H.Adj (Sum.inl p.2) (Sum.inr q.2)) ∨
      (q.1.val + 1 = p.1.val ∧ H.Adj (Sum.inl q.2) (Sum.inr p.2))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | h12 | h21
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr h12)
    · exact Or.inr (Or.inl h21)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h2 rfl
    · omega
    · omega⟩

/-- Definitional expansion of `chainGraph`. -/
theorem chainGraph_def (α β : ℕ) (H : SimpleGraph (Fin α ⊕ Fin α)) :
    chainGraph α β H =
      { Adj := fun p q ↦
          (p.1 = q.1 ∧ p.2 ≠ q.2) ∨
            (p.1.val + 1 = q.1.val ∧ H.Adj (Sum.inl p.2) (Sum.inr q.2)) ∨
            (q.1.val + 1 = p.1.val ∧ H.Adj (Sum.inl q.2) (Sum.inr p.2))
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨h1, h2⟩ | h12 | h21
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr (Or.inr h12)
          · exact Or.inr (Or.inl h21)⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h2 rfl
          · omega
          · omega⟩ } := by
  rfl

/-- Adjacency characterization in `chainGraph α β H`. -/
@[simp, grind =]
theorem chainGraph_adj {α β : ℕ} {H : SimpleGraph (Fin α ⊕ Fin α)} {p q : Fin β × Fin α} :
    (chainGraph α β H).Adj p q ↔
      (p.1 = q.1 ∧ p.2 ≠ q.2) ∨
        (p.1.val + 1 = q.1.val ∧ H.Adj (Sum.inl p.2) (Sum.inr q.2)) ∨
        (q.1.val + 1 = p.1.val ∧ H.Adj (Sum.inl q.2) (Sum.inr p.2)) := by
  rfl

/-- Decidable adjacency on `chainGraph α β H` inherited from `DecidableRel H.Adj`. -/
instance instDecidableRelChainGraphAdj (α β : ℕ) (H : SimpleGraph (Fin α ⊕ Fin α))
    [DecidableRel H.Adj] : DecidableRel (chainGraph α β H).Adj :=
  fun _ _ ↦ decidable_of_iff _ chainGraph_adj.symm

/-- Every layer `chainLayer α β i` induces a clique in `chainGraph α β H`. -/
theorem isClique_chainLayer (α β : ℕ) (H : SimpleGraph (Fin α ⊕ Fin α)) (i : Fin β) :
    (chainGraph α β H).IsClique (chainLayer α β i) := by
  intro p hp q hq hpq
  rw [mem_chainLayer_iff] at hp hq
  rw [chainGraph_adj]
  refine Or.inl ⟨hp.trans hq.symm, fun h2 ↦ hpq ?_⟩
  exact Prod.ext (hp.trans hq.symm) h2

/-- Between consecutive layers `i` and `i + 1`, adjacency in `chainGraph α β H` coincides with
adjacency in `H` from `Sum.inl` to `Sum.inr`. -/
theorem chainGraph_adj_succ {α β : ℕ} (H : SimpleGraph (Fin α ⊕ Fin α)) (i : Fin β)
    (hi : i.val + 1 < β) (u v : Fin α) :
    (chainGraph α β H).Adj (i, u) (⟨i.val + 1, hi⟩, v) ↔ H.Adj (Sum.inl u) (Sum.inr v) := by
  rw [chainGraph_adj]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, hH⟩ | ⟨h3, _⟩)
    · have hval : i.val = i.val + 1 := congrArg Fin.val h1
      omega
    · exact hH
    · dsimp only at h3
      omega
  · intro hH
    exact Or.inr (Or.inl ⟨rfl, hH⟩)

/-! ### 3. Separator Anti-Completeness, Clique Containment, and Chromatic Lower Bound -/

private lemma reachable_induce_compl_of_fst_eq {α β : ℕ} {H : SimpleGraph (Fin α ⊕ Fin α)}
    {X : Set (Fin β × Fin α)} {p q : (Xᶜ : Set (Fin β × Fin α))} (h1 : p.1.1 = q.1.1) :
    ((chainGraph α β H).induce Xᶜ).Reachable p q := by
  by_cases hpq : p = q
  · rw [hpq]
  · refine SimpleGraph.Adj.reachable ?_
    change (chainGraph α β H).Adj p.1 q.1
    rw [chainGraph_adj]
    refine Or.inl ⟨h1, fun h2 ↦ hpq ?_⟩
    exact Subtype.ext (Prod.ext h1 h2)

/-- If `X` is a separator of `chainGraph α β H`, then `2 ≤ β` and there exists an index `i` with
`i + 1 < β` such that no edge of `chainGraph α β H` joins `chainLayer α β i \ X` to
`chainLayer α β (i + 1) \ X`. -/
theorem chainGraph_separator_exists_antiComplete_step {α β : ℕ}
    {H : SimpleGraph (Fin α ⊕ Fin α)} {X : Set (Fin β × Fin α)}
    (hsep : (chainGraph α β H).IsSeparator X) :
    2 ≤ β ∧ ∃ (i : Fin β) (hi : i.val + 1 < β),
      ∀ u v : Fin α, (i, u) ∉ X → (⟨i.val + 1, hi⟩, v) ∉ X →
        ¬ (chainGraph α β H).Adj (i, u) (⟨i.val + 1, hi⟩, v) := by
  rw [SimpleGraph.isSeparator_iff] at hsep
  have hβ : 2 ≤ β := by
    by_contra hlt
    apply hsep
    intro p q
    have hp := p.1.1.isLt
    have hq := q.1.1.isLt
    have h1 : p.1.1 = q.1.1 := Fin.ext (by omega)
    exact reachable_induce_compl_of_fst_eq h1
  refine ⟨hβ, ?_⟩
  by_contra hno
  push Not at hno
  apply hsep
  have hstep : ∀ (d : ℕ) (p q : (Xᶜ : Set (Fin β × Fin α))),
      p.1.1.val + d = q.1.1.val → ((chainGraph α β H).induce Xᶜ).Reachable p q := by
    intro d
    induction d with
    | zero =>
      intro p q hd
      exact reachable_induce_compl_of_fst_eq (Fin.ext (by omega))
    | succ d ih =>
      intro p q hd
      have hq_lt : q.1.1.val < β := q.1.1.isLt
      have hi : p.1.1.val + 1 < β := by omega
      obtain ⟨u, v, hu, hv, hadj⟩ := hno p.1.1 hi
      let r : (Xᶜ : Set (Fin β × Fin α)) := ⟨(p.1.1, u), hu⟩
      let s : (Xᶜ : Set (Fin β × Fin α)) := ⟨(⟨p.1.1.val + 1, hi⟩, v), hv⟩
      have hpr : ((chainGraph α β H).induce Xᶜ).Reachable p r :=
        reachable_induce_compl_of_fst_eq rfl
      have hrs : ((chainGraph α β H).induce Xᶜ).Reachable r s :=
        SimpleGraph.Adj.reachable hadj
      have hsq : ((chainGraph α β H).induce Xᶜ).Reachable s q :=
        ih s q (by dsimp only [s]; omega)
      exact (hpr.trans hrs).trans hsq
  intro p q
  by_cases hle : p.1.1.val ≤ q.1.1.val
  · exact hstep (q.1.1.val - p.1.1.val) p q (by omega)
  · exact (hstep (p.1.1.val - q.1.1.val) q p (by omega)).symm

private lemma card_filter_add_card_filter_not {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter fun a ↦ ¬ p a).card = Fintype.card α := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ a : α, (if p a then 1 else 0) + (if ¬ p a then 1 else 0) = 1 := fun a ↦ by
    by_cases ha : p a <;> simp [ha]
  simp_rw [h1]
  simp

/-- If every bi-hole in `H` has size strictly less than `8 * (ln Δ / Δ) * α`, then for every
separator `X` of `chainGraph α β H` there exists a layer `j : Fin β` intersecting `X` in at least
`α * (1 - 8 * (ln Δ / Δ))` vertices. -/
theorem chainGraph_separator_card_inter_ge {α β Δ : ℕ} {H : SimpleGraph (Fin α ⊕ Fin α)}
    (hbi : ∀ (A' B' : Finset (Fin α)) (s : ℕ),
      H.IsBiHole A' B' s → (s : ℝ) < 8 * (Real.log Δ / Δ) * α)
    {X : Set (Fin β × Fin α)} (hsep : (chainGraph α β H).IsSeparator X) :
    ∃ j : Fin β,
      let _ : DecidablePred (fun u : Fin α ↦ (j, u) ∈ X) := Classical.decPred _
      (α : ℝ) * (1 - 8 * (Real.log Δ / Δ)) ≤
        ((Finset.univ.filter fun u : Fin α ↦ (j, u) ∈ X).card : ℝ) := by
  classical
  obtain ⟨_, i, hi, hanti⟩ := chainGraph_separator_exists_antiComplete_step hsep
  let i' : Fin β := ⟨i.val + 1, hi⟩
  let A' : Finset (Fin α) := Finset.univ.filter fun u : Fin α ↦ (i, u) ∉ X
  let B' : Finset (Fin α) := Finset.univ.filter fun v : Fin α ↦ (i', v) ∉ X
  have hbiHole : H.IsBiHole A' B' (min A'.card B'.card) := by
    rw [SimpleGraph.isBiHole_iff]
    refine ⟨rfl, fun u hu v hv ↦ ?_⟩
    have hu' : (i, u) ∉ X := (Finset.mem_filter.mp hu).2
    have hv' : (i', v) ∉ X := (Finset.mem_filter.mp hv).2
    exact (chainGraph_adj_succ H i hi u v).not.mp (hanti u v hu' hv')
  have hmin_lt : ((min A'.card B'.card : ℕ) : ℝ) < 8 * (Real.log Δ / Δ) * α :=
    hbi A' B' (min A'.card B'.card) hbiHole
  rcases le_total A'.card B'.card with hAB | hBA
  · refine ⟨i, ?_⟩
    have hmin : min A'.card B'.card = A'.card := min_eq_left hAB
    rw [hmin] at hmin_lt
    have hsum : (Finset.univ.filter fun u : Fin α ↦ (i, u) ∈ X).card + A'.card = α := by
      simpa [A', Fintype.card_fin] using
        card_filter_add_card_filter_not (fun u : Fin α ↦ (i, u) ∈ X)
    have hsumR :
        ((Finset.univ.filter fun u : Fin α ↦ (i, u) ∈ X).card : ℝ) + (A'.card : ℝ) = (α : ℝ) := by
      exact_mod_cast hsum
    linarith
  · refine ⟨i', ?_⟩
    have hmin : min A'.card B'.card = B'.card := min_eq_right hBA
    rw [hmin] at hmin_lt
    have hsum : (Finset.univ.filter fun v : Fin α ↦ (i', v) ∈ X).card + B'.card = α := by
      simpa [B', Fintype.card_fin] using
        card_filter_add_card_filter_not (fun v : Fin α ↦ (i', v) ∈ X)
    have hsumR :
        ((Finset.univ.filter fun v : Fin α ↦ (i', v) ∈ X).card : ℝ) + (B'.card : ℝ) = (α : ℝ) := by
      exact_mod_cast hsum
    linarith

/-- If every bi-hole in `H` has size strictly less than `8 * (ln Δ / Δ) * α` and
`k ≤ α * (1 - 8 * (ln Δ / Δ))`, then every separator `X` of `chainGraph α β H` contains a clique of
size `k`. -/
theorem chainGraph_separator_contains_clique {α β Δ k : ℕ} {H : SimpleGraph (Fin α ⊕ Fin α)}
    (hbi : ∀ (A' B' : Finset (Fin α)) (s : ℕ),
      H.IsBiHole A' B' s → (s : ℝ) < 8 * (Real.log Δ / Δ) * α)
    (hk : (k : ℝ) ≤ (α : ℝ) * (1 - 8 * (Real.log Δ / Δ)))
    {X : Set (Fin β × Fin α)} (hsep : (chainGraph α β H).IsSeparator X) :
    ∃ K : Finset (Fin β × Fin α),
      (K : Set (Fin β × Fin α)) ⊆ X ∧ (chainGraph α β H).IsNClique k K := by
  classical
  obtain ⟨j, hj⟩ := chainGraph_separator_card_inter_ge hbi hsep
  have hk_nat : k ≤ (Finset.univ.filter fun u : Fin α ↦ (j, u) ∈ X).card := by
    exact_mod_cast hk.trans hj
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hk_nat
  let emb : Fin α ↪ Fin β × Fin α :=
    ⟨fun u ↦ (j, u), fun u₁ u₂ h ↦ (Prod.mk.inj h).2⟩
  refine ⟨S.map emb, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hp) with ⟨u, hu, rfl⟩
    exact (Finset.mem_filter.mp (hS_sub hu)).2
  · rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, by simp [hS_card]⟩
    refine (isClique_chainLayer α β H j).subset ?_
    intro p hp
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hp) with ⟨u, _, rfl⟩
    rw [mem_chainLayer_iff]
    rfl

private lemma le_chromaticNumber_induce_of_isNClique {V : Type*} {G : SimpleGraph V}
    {X : Set V} {k : ℕ} {K : Finset V} (hKX : (K : Set V) ⊆ X) (hK : G.IsNClique k K) :
    (k : ℕ∞) ≤ (G.induce X).chromaticNumber := by
  rw [SimpleGraph.isNClique_iff] at hK
  let f : (⊤ : SimpleGraph K) →g G.induce X :=
    { toFun := fun x ↦ ⟨x.1, hKX x.2⟩
      map_rel' := fun {x y} hxy ↦ hK.1 x.2 y.2 (Subtype.coe_ne_coe.mpr hxy) }
  have hmono := SimpleGraph.chromaticNumber_mono_of_hom f
  rw [SimpleGraph.chromaticNumber_top, Fintype.card_coe, hK.2] at hmono
  exact hmono

/-- Under the bi-hole upper bound on `H` and `k ≤ α * (1 - 8 * (ln Δ / Δ))`, every separator `X` of
`chainGraph α β H` induces a subgraph of chromatic number at least `k`. -/
theorem claim_chainGraph_separator_chromaticNumber_ge {α β Δ k : ℕ}
    {H : SimpleGraph (Fin α ⊕ Fin α)}
    (hbi : ∀ (A' B' : Finset (Fin α)) (s : ℕ),
      H.IsBiHole A' B' s → (s : ℝ) < 8 * (Real.log Δ / Δ) * α)
    (hk : (k : ℝ) ≤ (α : ℝ) * (1 - 8 * (Real.log Δ / Δ)))
    {X : Set (Fin β × Fin α)} (hsep : (chainGraph α β H).IsSeparator X) :
    (k : ℕ∞) ≤ ((chainGraph α β H).induce X).chromaticNumber := by
  obtain ⟨K, hKX, hK⟩ := chainGraph_separator_contains_clique hbi hk hsep
  exact le_chromaticNumber_induce_of_isNClique hKX hK

/-- Under the bi-hole upper bound on `H` and `k ≤ α * (1 - 8 * (ln Δ / Δ))`, `chainGraph α β H`
admits no separator inducing a subgraph of chromatic number strictly less than `k`. -/
theorem not_hasSmallChromaticCut_chainGraph {α β Δ k : ℕ} {H : SimpleGraph (Fin α ⊕ Fin α)}
    (hbi : ∀ (A' B' : Finset (Fin α)) (s : ℕ),
      H.IsBiHole A' B' s → (s : ℝ) < 8 * (Real.log Δ / Δ) * α)
    (hk : (k : ℝ) ≤ (α : ℝ) * (1 - 8 * (Real.log Δ / Δ))) :
    ¬ (chainGraph α β H).HasSmallChromaticCut k := by
  rw [SimpleGraph.hasSmallChromaticCut_iff]
  rintro ⟨X, hsep, hlt⟩
  exact (claim_chainGraph_separator_chromaticNumber_ge hbi hk hsep).not_gt hlt

/-! ### 4. Edge Count and Average Degree Bounds -/

private lemma card_filter_adj_inr_eq_degree_inl {α : ℕ} {H : SimpleGraph (Fin α ⊕ Fin α)}
    [DecidableRel H.Adj] (hH : H ≤ completeBipartiteGraph (Fin α) (Fin α)) (u : Fin α) :
    (Finset.univ.filter fun v : Fin α ↦ H.Adj (Sum.inl u) (Sum.inr v)).card =
      H.degree (Sum.inl u) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let emb : Fin α ↪ Fin α ⊕ Fin α := ⟨Sum.inr, Sum.inr_injective⟩
  have hmap :
      (Finset.univ.filter fun v : Fin α ↦ H.Adj (Sum.inl u) (Sum.inr v)).map emb =
        H.neighborFinset (Sum.inl u) := by
    ext w
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hw
      rcases w with v | v
      · exfalso
        have hcb : (completeBipartiteGraph (Fin α) (Fin α)).Adj (Sum.inl u) (Sum.inl v) := hH hw
        simp [completeBipartiteGraph] at hcb
      · exact ⟨v, hw, rfl⟩
  rw [← hmap, Finset.card_map]

private lemma sum_step_adj_le {α β Δ : ℕ} {H : SimpleGraph (Fin α ⊕ Fin α)}
    [DecidableRel H.Adj] (hH : H ≤ completeBipartiteGraph (Fin α) (Fin α))
    (hdeg : ∀ a : Fin α, H.degree (Sum.inl a) ≤ Δ) :
    (∑ p : Fin β × Fin α, ∑ q : Fin β × Fin α,
      if p.1.val + 1 = q.1.val ∧ H.Adj (Sum.inl p.2) (Sum.inr q.2) then 1 else 0) ≤
        β * (α * Δ) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ i : Fin β,
      (∑ u : Fin α, ∑ q : Fin β × Fin α,
        if i.val + 1 = q.1.val ∧ H.Adj (Sum.inl u) (Sum.inr q.2) then 1 else 0) ≤ α * Δ := by
    intro i
    by_cases hi : i.val + 1 < β
    · let j : Fin β := ⟨i.val + 1, hi⟩
      have hu_le : ∀ u : Fin α,
          (∑ q : Fin β × Fin α,
            if i.val + 1 = q.1.val ∧ H.Adj (Sum.inl u) (Sum.inr q.2) then 1 else 0) ≤ Δ := by
        intro u
        rw [Fintype.sum_prod_type]
        have hj_sum :
            (∑ k : Fin β, ∑ v : Fin α,
              if i.val + 1 = k.val ∧ H.Adj (Sum.inl u) (Sum.inr v) then 1 else 0) =
            ∑ v : Fin α, if H.Adj (Sum.inl u) (Sum.inr v) then 1 else 0 := by
          rw [Finset.sum_eq_single j]
          · refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hval : i.val + 1 = j.val := rfl
            simp [hval]
          · intro k _ hkj
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            have hne : i.val + 1 ≠ k.val := fun h ↦ hkj (Fin.ext h.symm)
            simp [hne]
          · simp
        rw [hj_sum, ← Finset.card_filter, card_filter_adj_inr_eq_degree_inl hH u]
        exact hdeg u
      calc
        (∑ u : Fin α, ∑ q : Fin β × Fin α,
            if i.val + 1 = q.1.val ∧ H.Adj (Sum.inl u) (Sum.inr q.2) then 1 else 0)
          ≤ ∑ _u : Fin α, Δ := Finset.sum_le_sum fun u _ ↦ hu_le u
        _ = α * Δ := by simp
    · have hzero :
          (∑ u : Fin α, ∑ q : Fin β × Fin α,
            if i.val + 1 = q.1.val ∧ H.Adj (Sum.inl u) (Sum.inr q.2) then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        have hq : q.1.val < β := q.1.isLt
        have hne : i.val + 1 ≠ q.1.val := by omega
        simp [hne]
      rw [hzero]
      exact Nat.zero_le _
  calc
    (∑ i : Fin β, ∑ u : Fin α, ∑ q : Fin β × Fin α,
        if i.val + 1 = q.1.val ∧ H.Adj (Sum.inl u) (Sum.inr q.2) then 1 else 0)
      ≤ ∑ _i : Fin β, α * Δ := Finset.sum_le_sum fun i _ ↦ hinner i
    _ = β * (α * Δ) := by simp

/-- If `H ≤ completeBipartiteGraph (Fin α) (Fin α)` has left degrees bounded by `Δ`, then
`chainGraph α β H` has at most `β * (α.choose 2 + α * Δ)` edges. -/
theorem card_edgeFinset_chainGraph_le {α β Δ : ℕ} {H : SimpleGraph (Fin α ⊕ Fin α)}
    [DecidableRel H.Adj] (hH : H ≤ completeBipartiteGraph (Fin α) (Fin α))
    (hdeg : ∀ a : Fin α, H.degree (Sum.inl a) ≤ Δ) :
    (chainGraph α β H).edgeFinset.card ≤ β * (α.choose 2 + α * Δ) := by
  have htwice :
      2 * (chainGraph α β H).edgeFinset.card =
        ∑ p : Fin β × Fin α, ∑ q : Fin β × Fin α,
          if (chainGraph α β H).Adj p q then 1 else 0 := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnf :
        (chainGraph α β H).neighborFinset p =
          Finset.univ.filter fun q : Fin β × Fin α ↦ (chainGraph α β H).Adj p q := by
      ext q
      simp [SimpleGraph.mem_neighborFinset]
    rw [hnf, Finset.card_filter]
  have hsplit : ∀ p q : Fin β × Fin α,
      (if (chainGraph α β H).Adj p q then 1 else 0) =
        (if p.1 = q.1 ∧ p.2 ≠ q.2 then 1 else 0) +
          (if p.1.val + 1 = q.1.val ∧ H.Adj (Sum.inl p.2) (Sum.inr q.2) then 1 else 0) +
          (if q.1.val + 1 = p.1.val ∧ H.Adj (Sum.inl q.2) (Sum.inr p.2) then 1 else 0) := by
    intro p q
    simp only [chainGraph_adj]
    by_cases h1 : p.1 = q.1 ∧ p.2 ≠ q.2
    · simp [h1]
    · by_cases h2 : p.1.val + 1 = q.1.val ∧ H.Adj (Sum.inl p.2) (Sum.inr q.2)
      · have h3 : ¬ (q.1.val + 1 = p.1.val ∧ H.Adj (Sum.inl q.2) (Sum.inr p.2)) := by omega
        simp [h1, h2, h3]
      · by_cases h3 : q.1.val + 1 = p.1.val ∧ H.Adj (Sum.inl q.2) (Sum.inr p.2)
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
  have hsum_split :
      (∑ p : Fin β × Fin α, ∑ q : Fin β × Fin α,
        if (chainGraph α β H).Adj p q then 1 else 0) =
      (∑ p : Fin β × Fin α, ∑ q : Fin β × Fin α, if p.1 = q.1 ∧ p.2 ≠ q.2 then 1 else 0) +
        (∑ p : Fin β × Fin α, ∑ q : Fin β × Fin α,
          if p.1.val + 1 = q.1.val ∧ H.Adj (Sum.inl p.2) (Sum.inr q.2) then 1 else 0) +
        (∑ p : Fin β × Fin α, ∑ q : Fin β × Fin α,
          if q.1.val + 1 = p.1.val ∧ H.Adj (Sum.inl q.2) (Sum.inr p.2) then 1 else 0) := by
    simp_rw [hsplit, Finset.sum_add_distrib]
  have hsum_clique :
      (∑ p : Fin β × Fin α, ∑ q : Fin β × Fin α, if p.1 = q.1 ∧ p.2 ≠ q.2 then 1 else 0) =
        2 * (β * α.choose 2) := by
    rw [Fintype.sum_prod_type]
    have hlayer : ∀ i : Fin β,
        (∑ u : Fin α, ∑ q : Fin β × Fin α, if i = q.1 ∧ u ≠ q.2 then 1 else 0) =
          2 * α.choose 2 := by
      intro i
      have hu : ∀ u : Fin α,
          (∑ q : Fin β × Fin α, if i = q.1 ∧ u ≠ q.2 then 1 else 0) = α - 1 := by
        intro u
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · simp only [true_and, ← Finset.card_filter]
          simp_rw [@ne_comm _ u]
          rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
            Fintype.card_fin]
        · intro j _ hji
          exact Finset.sum_eq_zero fun v _ ↦ by simp [hji.symm]
        · simp
      simp_rw [hu]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self α).two_dvd]
    simp_rw [hlayer]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hsum_symm :
      (∑ p : Fin β × Fin α, ∑ q : Fin β × Fin α,
        if q.1.val + 1 = p.1.val ∧ H.Adj (Sum.inl q.2) (Sum.inr p.2) then 1 else 0) =
      (∑ q : Fin β × Fin α, ∑ p : Fin β × Fin α,
        if q.1.val + 1 = p.1.val ∧ H.Adj (Sum.inl q.2) (Sum.inr p.2) then 1 else 0) :=
    Finset.sum_comm
  have hstep := sum_step_adj_le (β := β) hH hdeg
  rw [Nat.left_distrib]
  omega

/-- Real-valued edge upper bound on `chainGraph α β H`: at most
`β * (α * (α - 1) / 2 + α * Δ)` edges. -/
theorem card_edgeFinset_chainGraph_le_real {α β Δ : ℕ} {H : SimpleGraph (Fin α ⊕ Fin α)}
    [DecidableRel H.Adj] (hH : H ≤ completeBipartiteGraph (Fin α) (Fin α))
    (hdeg : ∀ a : Fin α, H.degree (Sum.inl a) ≤ Δ) :
    ((chainGraph α β H).edgeFinset.card : ℝ) ≤
      (β : ℝ) * ((α : ℝ) * ((α : ℝ) - 1) / 2 + (α : ℝ) * (Δ : ℝ)) := by
  have hnat : ((chainGraph α β H).edgeFinset.card : ℝ) ≤
      ((β * (α.choose 2 + α * Δ) : ℕ) : ℝ) := by
    exact_mod_cast card_edgeFinset_chainGraph_le (β := β) hH hdeg
  have hchoose : (α.choose 2 : ℝ) = (α : ℝ) * ((α : ℝ) - 1) / 2 := by
    rcases α with _ | α
    · norm_num
    · have hmul : 2 * (α + 1).choose 2 = (α + 1) * α := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (α + 1)).two_dvd
      have hmulR : (2 : ℝ) * ((α + 1).choose 2 : ℝ) = ((α + 1 : ℕ) : ℝ) * (α : ℝ) := by
        exact_mod_cast hmul
      push_cast at hmulR ⊢
      linarith
  push_cast at hnat
  rw [hchoose] at hnat
  exact hnat

/-- For `1 ≤ α` and `1 ≤ β`, if `H ≤ completeBipartiteGraph (Fin α) (Fin α)` has left degrees at
most `Δ`, then `chainGraph α β H` has average degree at most `α - 1 + 2 * Δ`. -/
theorem averageDegree_chainGraph_le {α β Δ : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {H : SimpleGraph (Fin α ⊕ Fin α)} [DecidableRel H.Adj]
    (hH : H ≤ completeBipartiteGraph (Fin α) (Fin α))
    (hdeg : ∀ a : Fin α, H.degree (Sum.inl a) ≤ Δ) :
    (chainGraph α β H).averageDegree ≤ (α : ℝ) - 1 + 2 * (Δ : ℝ) := by
  rw [SimpleGraph.averageDegree_def]
  have hcard : (Fintype.card (Fin β × Fin α) : ℝ) = (β : ℝ) * (α : ℝ) := by
    simp [Fintype.card_prod]
  rw [hcard]
  have hα_pos : (0 : ℝ) < (α : ℝ) := by positivity
  have hβ_pos : (0 : ℝ) < (β : ℝ) := by positivity
  have hprod_pos : (0 : ℝ) < (β : ℝ) * (α : ℝ) := mul_pos hβ_pos hα_pos
  rw [div_le_iff₀ hprod_pos]
  have hedge := card_edgeFinset_chainGraph_le_real (β := β) hH hdeg
  calc
    2 * ((chainGraph α β H).edgeFinset.card : ℝ)
      ≤ 2 * ((β : ℝ) * ((α : ℝ) * ((α : ℝ) - 1) / 2 + (α : ℝ) * (Δ : ℝ))) := by linarith
    _ = ((α : ℝ) - 1 + 2 * (Δ : ℝ)) * ((β : ℝ) * (α : ℝ)) := by ring

/-- Under `0 < ε`, `1 ≤ k`, `1 ≤ β`, `α = ⌈(1 + ε / 2) * k⌉₊`, and `2 * Δ ≤ (ε / 2) * k`, any
chain graph `chainGraph α β H` built from a bipartite `H` of left maximum degree at most `Δ` has
average degree strictly less than `2 * ((1 + ε) * (k / 2))`. -/
theorem claim_chainGraph_averageDegree_lt {α β Δ k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hk : 1 ≤ k) (hβ : 1 ≤ β) (hα : α = Nat.ceil ((1 + ε / 2) * (k : ℝ)))
    (hΔ : 2 * (Δ : ℝ) ≤ (ε / 2) * (k : ℝ))
    {H : SimpleGraph (Fin α ⊕ Fin α)} [DecidableRel H.Adj]
    (hH : H ≤ completeBipartiteGraph (Fin α) (Fin α))
    (hdeg : ∀ a : Fin α, H.degree (Sum.inl a) ≤ Δ) :
    (chainGraph α β H).averageDegree < 2 * ((1 + ε) * ((k : ℝ) / 2)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hx_pos : 0 < (1 + ε / 2) * (k : ℝ) := by positivity
  have hα_pos : 1 ≤ α := by
    rw [hα]
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr hx_pos)
  have havg_le := averageDegree_chainGraph_le hα_pos hβ hH hdeg
  have hceil_lt : (α : ℝ) < (1 + ε / 2) * (k : ℝ) + 1 := by
    rw [hα]
    exact Nat.ceil_lt_add_one hx_pos.le
  linarith

/-! ### 5. Quantitative Parameter Selection and Arbitrarily Large Clique-Separator Graphs -/

private lemma two_div_three_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  have hexp2 : Real.exp 2 < 8 := by
    have h1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hlt : (Real.exp 1) ^ 2 < (2.72 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.72 : ℝ) ^ 2 < 8 by norm_num]
  have hlog8 : (2 : ℝ) < Real.log 8 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
    norm_num
  linarith

private lemma three_lt_log_of_27_le {Δ : ℕ} (hΔ : 27 ≤ Δ) : (3 : ℝ) < Real.log Δ := by
  have hexp3 : Real.exp 3 < (27 : ℝ) := by
    have h1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hlt : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.72 : ℝ) ^ 3 < 27 by norm_num]
  have hΔ_real : (27 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (lt_of_lt_of_le hexp3 hΔ_real)

/-- Quantitative parameter selection: there exist universal positive constants `c₁, C₁, c₂, C₂ > 0`
such that for every `ε` with `0 < ε ≤ 1 / 2`, one can choose integers
`Δ = Θ((1 / ε) * ln (1 / ε))` and `k₀ = Θ((1 / ε²) * ln (1 / ε))` satisfying all conditions of
the chain-of-cliques proof for every `k ≥ k₀`. -/
theorem exists_quantitative_assw_parameters :
    ∃ c₁ C₁ c₂ C₂ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∃ Δ k₀ : ℕ,
          c₁ * ((1 / ε) * Real.log (1 / ε)) ≤ (Δ : ℝ) ∧
          (Δ : ℝ) ≤ C₁ * ((1 / ε) * Real.log (1 / ε)) ∧
          c₂ * ((1 / ε ^ 2) * Real.log (1 / ε)) ≤ (k₀ : ℝ) ∧
          (k₀ : ℝ) ≤ C₂ * ((1 / ε ^ 2) * Real.log (1 / ε)) ∧
          27 ≤ Δ ∧
          1 / (1 + ε / 2) ≤ 1 - 8 * (Real.log Δ / Δ) ∧
          ∀ k : ℕ, k₀ ≤ k →
            2 * (Δ : ℝ) ≤ (ε / 2) * (k : ℝ) ∧
              (Δ : ℝ) / Real.log Δ ≤ (1 + ε / 2) * (k : ℝ) := by
  refine ⟨300, 301, 1200, 1205, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro ε hε hε_half
  let u : ℝ := 1 / ε
  have hu_ge_two : (2 : ℝ) ≤ u := by
    rw [show (2 : ℝ) = 1 / (1 / 2 : ℝ) by norm_num]
    exact one_div_le_one_div_of_le hε hε_half
  have hu_pos : 0 < u := by positivity
  have hlog2 : (2 : ℝ) / 3 < Real.log 2 := two_div_three_lt_log_two
  have hlogu_ge : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu_ge_two
  have hlogu_gt : (2 : ℝ) / 3 < Real.log u := lt_of_lt_of_le hlog2 hlogu_ge
  have hlogu_pos : 0 < Real.log u := by linarith
  have hulogu_gt_one : 1 < u * Real.log u := by nlinarith
  have hu2logu_gt_one : 1 < u ^ 2 * Real.log u := by nlinarith
  let Δ : ℕ := Nat.ceil (300 * (u * Real.log u))
  let k₀ : ℕ := Nat.ceil (4 * u * (Δ : ℝ))
  have hΔ_ge : 300 * (u * Real.log u) ≤ (Δ : ℝ) := Nat.le_ceil _
  have hΔ_lt_add : (Δ : ℝ) < 300 * (u * Real.log u) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hΔ_le : (Δ : ℝ) ≤ 301 * (u * Real.log u) := by linarith
  have hΔ_gt_400 : (400 : ℝ) < (Δ : ℝ) := by nlinarith
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by linarith
  have hΔ_27 : 27 ≤ Δ := by
    have : (27 : ℝ) ≤ (Δ : ℝ) := by linarith
    exact_mod_cast this
  have hk₀_ge_raw : 4 * u * (Δ : ℝ) ≤ (k₀ : ℝ) := Nat.le_ceil _
  have hk₀_lt_add : (k₀ : ℝ) < 4 * u * (Δ : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hu2_eq : (1 / ε ^ 2) * Real.log (1 / ε) = u ^ 2 * Real.log u := by
    dsimp [u]
    ring
  have hk₀_ge : 1200 * ((1 / ε ^ 2) * Real.log (1 / ε)) ≤ (k₀ : ℝ) := by
    rw [hu2_eq]
    nlinarith
  have hk₀_le : (k₀ : ℝ) ≤ 1205 * ((1 / ε ^ 2) * Real.log (1 / ε)) := by
    rw [hu2_eq]
    nlinarith
  have hΔ_lt_pow : (Δ : ℝ) < u ^ 11 := by
    have h301 : (301 : ℝ) < u ^ 9 := by
      have hpow : (2 : ℝ) ^ 9 ≤ u ^ 9 := pow_le_pow_left₀ (by norm_num) hu_ge_two 9
      linarith [show (301 : ℝ) < (2 : ℝ) ^ 9 by norm_num]
    have hlogu_lt_u : Real.log u < u := by
      linarith [Real.log_le_sub_one_of_pos hu_pos]
    have h1 : 301 * (u * Real.log u) < u ^ 9 * (u * u) := by
      have hmul1 : u * Real.log u < u * u := mul_lt_mul_of_pos_left hlogu_lt_u hu_pos
      have hmul2 : 301 * (u * Real.log u) < u ^ 9 * (u * Real.log u) :=
        mul_lt_mul_of_pos_right h301 (mul_pos hu_pos hlogu_pos)
      have hmul3 : u ^ 9 * (u * Real.log u) < u ^ 9 * (u * u) :=
        mul_lt_mul_of_pos_left hmul1 (by positivity)
      exact lt_trans hmul2 hmul3
    calc
      (Δ : ℝ) ≤ 301 * (u * Real.log u) := hΔ_le
      _ < u ^ 9 * (u * u) := h1
      _ = u ^ 11 := by ring
  have hlogΔ_lt : Real.log Δ < 11 * Real.log u := by
    have hlt := Real.log_lt_log hΔ_pos hΔ_lt_pow
    rwa [Real.log_pow, Nat.cast_ofNat] at hlt
  have hratio : 1 / (1 + ε / 2) ≤ 1 - 8 * (Real.log Δ / (Δ : ℝ)) := by
    have h24 : 24 * u * Real.log Δ < (Δ : ℝ) := by nlinarith
    have hdiv1 : 8 * (Real.log Δ / (Δ : ℝ)) < 1 / (3 * u) := by
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hu_inv : 1 / (3 * u) = ε / 3 := by
      dsimp [u]
      field_simp
    rw [hu_inv] at hdiv1
    have hfrac : ε / 3 ≤ 1 - 1 / (1 + ε / 2) := by
      have hpos : 0 < 1 + ε / 2 := by linarith
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hpos]
      nlinarith
    linarith
  refine ⟨Δ, k₀, hΔ_ge, hΔ_le, hk₀_ge, hk₀_le, hΔ_27, hratio, ?_⟩
  intro k hk
  have hk_real : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_ge : 4 * u * (Δ : ℝ) ≤ (k : ℝ) := hk₀_ge_raw.trans hk_real
  constructor
  · have hmul : (ε / 2) * (4 * u * (Δ : ℝ)) = 2 * (Δ : ℝ) := by
      dsimp [u]
      field_simp
      ring
    nlinarith
  · have hlogΔ_gt_three : (3 : ℝ) < Real.log Δ := three_lt_log_of_27_le hΔ_27
    have hdiv_le : (Δ : ℝ) / Real.log Δ ≤ (Δ : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hΔ_le_k : (Δ : ℝ) ≤ (k : ℝ) := by nlinarith
    have hk_le_mul : (k : ℝ) ≤ (1 + ε / 2) * (k : ℝ) := by nlinarith
    exact hdiv_le.trans (hΔ_le_k.trans hk_le_mul)

/-- For every `ε > 0`, there exist `Δ ≥ 27` and a threshold `K₀` such that
`1 / (1 + ε / 2) ≤ 1 - 8 * (ln Δ / Δ)` and every integer `k ≥ K₀` satisfies `1 ≤ k`,
`2 * Δ ≤ (ε / 2) * k`, and `Δ / ln Δ ≤ (1 + ε / 2) * k`. -/
theorem exists_assw_parameters {ε : ℝ} (hε : 0 < ε) :
    ∃ Δ K₀ : ℕ,
      27 ≤ Δ ∧
      1 / (1 + ε / 2) ≤ 1 - 8 * (Real.log Δ / Δ) ∧
      ∀ k : ℕ, K₀ ≤ k →
        1 ≤ k ∧
          2 * (Δ : ℝ) ≤ (ε / 2) * (k : ℝ) ∧
          (Δ : ℝ) / Real.log Δ ≤ (1 + ε / 2) * (k : ℝ) := by
  obtain ⟨c₁, C₁, c₂, C₂, _, _, _, _, hquant⟩ := exists_quantitative_assw_parameters
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  obtain ⟨Δ, k₀, _, _, _, _, hΔ_27, hratio', hk₀⟩ := hquant ε' hε'_pos hε'_half
  have hratio : 1 / (1 + ε / 2) ≤ 1 - 8 * (Real.log Δ / Δ) := by
    have h1 : 1 / (1 + ε / 2) ≤ 1 / (1 + ε' / 2) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    exact h1.trans hratio'
  refine ⟨Δ, max k₀ 1, hΔ_27, hratio, ?_⟩
  intro k hk
  have hk_ge_k₀ : k₀ ≤ k := (le_max_left k₀ 1).trans hk
  have hk_ge_one : 1 ≤ k := (le_max_right k₀ 1).trans hk
  obtain ⟨h1, h2⟩ := hk₀ k hk_ge_k₀
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  refine ⟨hk_ge_one, ?_, ?_⟩
  · exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hk_nonneg)
  · exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) hk_nonneg)

/-- Combining the bounded-degree bi-hole theorem with the chain-of-cliques separator and average
degree bounds: under the parameter conditions on `(ε, Δ, k)`, for every `N : ℕ` there exists an
`n`-vertex simple graph `G` on `Fin n` with `N ≤ n`, `G.averageDegree < (1 + ε) * k`, and every
separator of `G` containing a `k`-clique (hence inducing chromatic number at least `k`, so
`¬ G.HasSmallChromaticCut k`). -/
theorem exists_large_graph_clique_separator_of_ge {ε : ℝ} {Δ k : ℕ}
    (hε : 0 < ε) (hΔ : 27 ≤ Δ)
    (hΔε : 1 / (1 + ε / 2) ≤ 1 - 8 * (Real.log Δ / Δ))
    (hk : 1 ≤ k) (hkΔ : 2 * (Δ : ℝ) ≤ (ε / 2) * (k : ℝ))
    (hklog : (Δ : ℝ) / Real.log Δ ≤ (1 + ε / 2) * (k : ℝ)) (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      N ≤ n ∧
        G.averageDegree < (1 + ε) * (k : ℝ) ∧
        (∀ X : Set (Fin n), G.IsSeparator X →
          (∃ K : Finset (Fin n), (K : Set (Fin n)) ⊆ X ∧ G.IsNClique k K) ∧
            (k : ℕ∞) ≤ (G.induce X).chromaticNumber) ∧
        ¬ G.HasSmallChromaticCut k := by
  let α : ℕ := Nat.ceil ((1 + ε / 2) * (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hx_pos : 0 < (1 + ε / 2) * (k : ℝ) := by positivity
  have hα_ge : (1 + ε / 2) * (k : ℝ) ≤ (α : ℝ) := Nat.le_ceil _
  have hα_one : 1 ≤ α := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hx_pos)
  have hα_log : (Δ : ℝ) / Real.log Δ ≤ (α : ℝ) := hklog.trans hα_ge
  obtain ⟨H, instH, hH_bip, hH_deg, hH_no_bihole⟩ := thm_assw_bihole hΔ hα_log
  have hbi : ∀ (A' B' : Finset (Fin α)) (s : ℕ),
      H.IsBiHole A' B' s → (s : ℝ) < 8 * (Real.log Δ / Δ) * α :=
    fun _ _ _ h ↦ lt_of_isBiHole_of_forall_not_hasBiHole hH_no_bihole h
  have hk_clique : (k : ℝ) ≤ (α : ℝ) * (1 - 8 * (Real.log Δ / Δ)) := by
    have hpos1 : 0 < 1 + ε / 2 := by linarith
    have hpos_inv : 0 ≤ 1 / (1 + ε / 2) := by positivity
    have hα_nonneg : (0 : ℝ) ≤ (α : ℝ) := Nat.cast_nonneg α
    calc
      (k : ℝ) = ((1 + ε / 2) * (k : ℝ)) * (1 / (1 + ε / 2)) := by field_simp
      _ ≤ (α : ℝ) * (1 / (1 + ε / 2)) := mul_le_mul_of_nonneg_right hα_ge hpos_inv
      _ ≤ (α : ℝ) * (1 - 8 * (Real.log Δ / Δ)) := mul_le_mul_of_nonneg_left hΔε hα_nonneg
  let β : ℕ := max 2 N
  have hβ_one : 1 ≤ β := by omega
  let n : ℕ := β * α
  have hN_le : N ≤ n := by
    calc
      N ≤ β := le_max_right 2 N
      _ = β * 1 := (Nat.mul_one β).symm
      _ ≤ β * α := Nat.mul_le_mul_left β hα_one
  let e : Fin β × Fin α ≃ Fin n := finProdFinEquiv
  let G₀ : SimpleGraph (Fin β × Fin α) := chainGraph α β H
  let G : SimpleGraph (Fin n) := G₀.comap e.symm
  let instG : DecidableRel G.Adj := fun u v ↦
    decidable_of_iff (G₀.Adj (e.symm u) (e.symm v)) SimpleGraph.comap_adj.symm
  let iso : G₀ ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro p q
        simp [G, SimpleGraph.comap_adj] }
  have havg : G.averageDegree < (1 + ε) * (k : ℝ) := by
    have havg_eq : G.averageDegree = G₀.averageDegree := iso.symm.averageDegree_eq
    have havg₀ :=
      claim_chainGraph_averageDegree_lt hε hk hβ_one rfl hkΔ hH_bip hH_deg
    linarith
  have hsep_all : ∀ X : Set (Fin n), G.IsSeparator X →
      (∃ K : Finset (Fin n), (K : Set (Fin n)) ⊆ X ∧ G.IsNClique k K) ∧
        (k : ℕ∞) ≤ (G.induce X).chromaticNumber := by
    intro X hsepX
    let Y : Set (Fin β × Fin α) := e ⁻¹' X
    have himg : (iso '' Y : Set (Fin n)) = X := e.image_preimage X
    have hsepY : G₀.IsSeparator Y := by
      rw [← iso.isSeparator_iff, himg]
      exact hsepX
    obtain ⟨K₀, hK₀Y, hK₀⟩ := chainGraph_separator_contains_clique hbi hk_clique hsepY
    let K : Finset (Fin n) := K₀.map e.toEmbedding
    have hKX : (K : Set (Fin n)) ⊆ X := by
      intro x hx
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨p, hp, rfl⟩
      exact hK₀Y hp
    have hK_clique : G.IsNClique k K := by
      rw [SimpleGraph.isNClique_iff] at hK₀ ⊢
      refine ⟨?_, by simp [K, hK₀.2]⟩
      intro x hx y hy hxy
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨p, hp, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h ↦ hxy (congrArg e h)
      exact (iso.map_rel_iff).mpr (hK₀.1 hp hq hpq)
    exact ⟨⟨K, hKX, hK_clique⟩, le_chromaticNumber_induce_of_isNClique hKX hK_clique⟩
  have hno_cut : ¬ G.HasSmallChromaticCut k := by
    rw [SimpleGraph.hasSmallChromaticCut_iff]
    rintro ⟨X, hsepX, hlt⟩
    exact (hsep_all X hsepX).2.not_gt hlt
  exact ⟨n, G, instG, hN_le, havg, hsep_all, hno_cut⟩

end Papers.arxiv_2510_01791
