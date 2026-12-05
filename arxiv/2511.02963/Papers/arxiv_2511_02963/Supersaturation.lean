module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walner Mendonça, Meysam Miralaei,
   Guilherme O. Mota, "Graphs with asymmetric Ramsey properties", arXiv:2511.02963v1,
   https://arxiv.org/abs/2511.02963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_02963/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2511_02963.RandomModel

import PaperLib.Combinatorics.Ramsey.DiagonalBounds
import Mathlib.Data.Nat.Choose.Cast

/-!
# Clique Ramsey Supersaturation and Random Hyperedge Spanning Bounds

This module establishes two-color clique Ramsey supersaturation, the deterministic hyperedge
spanning relation $J \sqsubset \mathcal{H}$, and Markov spanning-probability bounds in binomial
random uniform hypergraphs under standard Lean axioms after Walner Mendonça, Meysam Miralaei, and
Guilherme O. Mota, *"Graphs with asymmetric Ramsey properties"*, `arXiv:2511.02963v1`
(`https://arxiv.org/abs/2511.02963v1`):

1. **Clique Ramsey Supersaturation**: two-color clique supersaturation
   `exists_ramsey_clique_supersaturation` on complete graphs for all `s : ℕ` and `2 ≤ k` via
   subset double-counting over `SimpleGraph.cliqueRamsey s (k - 1)`.
2. **Hyperedge Spanning Relation ($J \sqsubset \mathcal{H}$)**: `IsSpannedByHyperedges` witnessing
   an injection `J.edgeSet ↪ H.edges` covering each graph edge by a distinct hyperedge, together
   with monotonicity, candidate-hyperedge locality (`isSpannedByHyperedges_iff_filter` and
   `isSpannedByHyperedges_iff_of_inter_eq`), and spanning-subgraph extraction from per-hyperedge
   selected edges (`exists_le_isSpannedByHyperedges_of_forall_edges`).
3. **Random Hyperedge Spanning Upper Bound**: exact counting of `s`-sets containing a fixed graph
   edge (`card_filter_edges_complete_superset_edge`), the spanning-tuple count observable
   `spanningTupleCount`, the equivalence `isSpannedByHyperedges_iff_one_le_spanningTupleCount`,
   the expected spanning-tuple bound `integral_spanningTupleCount_le`, and the resulting Markov
   probability upper bounds `binomialRandom_real_isSpannedByHyperedges_le`,
   `binomialRandom_real_isSpannedByHyperedges_fin_le`, and
   `binomialRandom_real_isSpannedByHyperedges_map_fin_le`.

## Main declarations

- `Papers.arxiv_2511_02963.exists_ramsey_clique_supersaturation`.
- `Papers.arxiv_2511_02963.IsSpannedByHyperedges`,
  `Papers.arxiv_2511_02963.isSpannedByHyperedges_def`,
  `Papers.arxiv_2511_02963.isSpannedByHyperedges_iff`,
  `Papers.arxiv_2511_02963.bot_isSpannedByHyperedges`,
  `Papers.arxiv_2511_02963.IsSpannedByHyperedges.mono_left`,
  `Papers.arxiv_2511_02963.IsSpannedByHyperedges.mono_right`,
  `Papers.arxiv_2511_02963.isSpannedByHyperedges_iff_filter`,
  `Papers.arxiv_2511_02963.isSpannedByHyperedges_iff_of_inter_eq`,
  `Papers.arxiv_2511_02963.exists_le_isSpannedByHyperedges_of_forall_edges`.
- `Papers.arxiv_2511_02963.card_filter_edges_complete_superset_edge`,
  `Papers.arxiv_2511_02963.card_filter_edges_complete_of_mem_edgeSet`,
  `Papers.arxiv_2511_02963.spanningTupleCount`,
  `Papers.arxiv_2511_02963.spanningTupleCount_def`,
  `Papers.arxiv_2511_02963.isSpannedByHyperedges_iff_one_le_spanningTupleCount`,
  `Papers.arxiv_2511_02963.integral_spanningTupleCount_le`,
  `Papers.arxiv_2511_02963.binomialRandom_real_isSpannedByHyperedges_le`,
  `Papers.arxiv_2511_02963.binomialRandom_real_isSpannedByHyperedges_fin_le`,
  `Papers.arxiv_2511_02963.binomialRandom_real_isSpannedByHyperedges_map_le`,
  `Papers.arxiv_2511_02963.binomialRandom_real_isSpannedByHyperedges_map_fin_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.02963v1`, Section 2.1):
- Clique Ramsey supersaturation `\label{thm_RS}` (`lines 348–355`):
  `exists_ramsey_clique_supersaturation`.
- Hyperedge spanning relation $J \sqsubset \mathcal{H}$ (`lines 358–362, 446–464`):
  `IsSpannedByHyperedges` and locality/extraction API (`isSpannedByHyperedges_iff_filter`,
  `exists_le_isSpannedByHyperedges_of_forall_edges`).
- Random hyperedge spanning bound `\label{lem:quasi}` (`lines 369–382`): `spanningTupleCount`,
  `integral_spanningTupleCount_le`, `binomialRandom_real_isSpannedByHyperedges_le`,
  `binomialRandom_real_isSpannedByHyperedges_fin_le`, and
  `binomialRandom_real_isSpannedByHyperedges_map_fin_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02963

open SimpleGraph TauCeti TauCeti.UniformHypergraph MeasureTheory ProbabilityTheory Finset
open scoped Finset SimpleGraph ProbabilityTheory unitInterval

/-! ### 1. Clique Ramsey Supersaturation -/

private lemma pow_le_two_pow_mul_factorial_mul_choose {v n : ℕ} (hvn : 2 * v ≤ n) :
    (n : ℝ) ^ v ≤ (2 : ℝ) ^ v * (v.factorial : ℝ) * (n.choose v : ℝ) := by
  have hnat : n ^ v ≤ 2 ^ v * (v.factorial * n.choose v) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    calc n ^ v
        = ∏ _i ∈ Finset.range v, n := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range v, (2 * (n - i)) :=
          Finset.prod_le_prod fun i hi ↦ by have hlt : i < v := Finset.mem_range.mp hi; omega
      _ = 2 ^ v * ∏ i ∈ Finset.range v, (n - i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hcast : (n : ℝ) ^ v ≤ (2 : ℝ) ^ v * ((v.factorial : ℝ) * (n.choose v : ℝ)) := by
    exact_mod_cast hnat
  linarith

private lemma choose_le_pow_self (n k : ℕ) : n.choose k ≤ n ^ k :=
  (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans
    ((Nat.descFactorial_eq_factorial_mul_choose n k).symm.trans_le (Nat.descFactorial_le_pow n k))

private lemma card_powersetCard_filter_subset {V : Type*} [Fintype V] [DecidableEq V]
    {a b : ℕ} {A : Finset V} (hA : #A = a) (hab : a ≤ b) :
    #(((Finset.univ : Finset V).powersetCard b).filter (A ⊆ ·)) =
      (Fintype.card V - a).choose (b - a) := by
  have hbij : #(((Finset.univ : Finset V).powersetCard b).filter (A ⊆ ·)) =
      #(((Finset.univ : Finset V) \ A).powersetCard (b - a)) := by
    refine Finset.card_bij (fun W _ ↦ W \ A) ?_ ?_ ?_
    · intro W hW
      rcases Finset.mem_filter.mp hW with ⟨hWc, hAW⟩
      refine Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ W) Finset.Subset.rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hAW, (Finset.mem_powersetCard.mp hWc).2, hA]
    · intro W₁ hW₁ W₂ hW₂ hEq
      rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hW₁).2,
        ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hW₂).2, hEq]
    · intro B hB
      rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
      have hdisj : Disjoint A B := Disjoint.mono_right hBsub disjoint_sdiff_self_right
      refine ⟨A ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩,
        Finset.union_sdiff_cancel_left hdisj⟩
      rw [Finset.card_union_of_disjoint hdisj, hA, hBcard, Nat.add_sub_cancel' hab]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
    Finset.card_univ, hA]

/-- **Clique Ramsey Supersaturation**: for all natural numbers `s` and `2 ≤ k`, there exist
`δ > 0` and `n₀ : ℕ` such that for all `n ≥ n₀`, every `Fin 2`-edge-labeling `C` of the complete
graph on `Fin n` contains strictly more than `δ * n ^ s` cliques of size `s` in color `0` or
strictly more than `δ * n ^ (k - 1)` cliques of size `k - 1` in color `1`. -/
theorem exists_ramsey_clique_supersaturation {s k : ℕ} (hk : 2 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ C : (⊤ : SimpleGraph (Fin n)).EdgeLabeling (Fin 2),
        δ * (n : ℝ) ^ s < (#((C.labelGraph 0).cliqueFinset s) : ℝ) ∨
        δ * (n : ℝ) ^ (k - 1) < (#((C.labelGraph 1).cliqueFinset (k - 1)) : ℝ) := by
  let r := k - 1
  have hr : 1 ≤ r := Nat.sub_pos_of_lt hk
  let N := max (cliqueRamsey s r) (max s r)
  have hR_le : cliqueRamsey s r ≤ N := le_max_left _ _
  have hs_le : s ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hr_le : r ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hN_pos : 0 < N := lt_of_lt_of_le hr hr_le
  let δ : ℝ := 1 / (4 * (2 : ℝ) ^ N * (N.factorial : ℝ))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, 2 * N, fun n hn C ↦ ?_⟩
  by_contra! hnot
  rcases hnot with ⟨hle₀, hle₁⟩
  let G₀ := C.labelGraph 0
  let G₁ := C.labelGraph 1
  let Nsets := (Finset.univ : Finset (Fin n)).powersetCard N
  have hRamsey : (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin r)) :=
    cliqueRamsey_le_iff.mp hR_le
  have hcov : Nsets ⊆
      ((G₀.cliqueFinset s).biUnion fun A ↦ Nsets.filter (A ⊆ ·)) ∪
        ((G₁.cliqueFinset r).biUnion fun B ↦ Nsets.filter (B ⊆ ·)) := by
    intro W hW
    have hWcard : #W = N := (Finset.mem_powersetCard.mp hW).2
    let ψ : Fin N ≃ ↥W := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hWcard])).symm
    let emb : Fin N ↪ Fin n := ψ.toEmbedding.trans (Function.Embedding.subtype _)
    let homEmb : (⊤ : SimpleGraph (Fin N)) →g (⊤ : SimpleGraph (Fin n)) :=
      ⟨emb, fun {_ _} hne ↦ emb.injective.ne hne⟩
    have hmap_cl : ∀ {m : ℕ} (c : Fin 2)
        (f : Copy (⊤ : SimpleGraph (Fin m)) ((C.pullback homEmb).labelGraph c)),
        Finset.univ.map (f.toEmbedding.trans emb) ∈ (C.labelGraph c).cliqueFinset m ∧
          Finset.univ.map (f.toEmbedding.trans emb) ⊆ W := fun c f ↦ by
      refine ⟨mem_cliqueFinset_iff.mpr ⟨fun u hu v hv huv ↦ ?_, ?_⟩, fun x hx ↦ ?_⟩
      · rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨a, _, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨b, _, rfl⟩
        have hab : a ≠ b := fun h ↦ huv (by simp [h])
        have hadj' := f.toHom.map_adj ((top_adj a b).mpr hab)
        rw [EdgeLabeling.labelGraph_adj] at hadj' ⊢
        exact ⟨emb.injective.ne (f.injective.ne hab), hadj'.2⟩
      · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      · rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩; exact (ψ (f a)).2
    rcases isEdgeRamsey₂_iff.mp hRamsey (C.pullback homEmb) with h₀ | h₁
    · obtain ⟨f₀⟩ := h₀
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨_, (hmap_cl 0 f₀).1, Finset.mem_filter.mpr ⟨hW, (hmap_cl 0 f₀).2⟩⟩)
    · obtain ⟨f₁⟩ := h₁
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨_, (hmap_cl 1 f₁).1, Finset.mem_filter.mpr ⟨hW, (hmap_cl 1 f₁).2⟩⟩)
  have hcount : n.choose N ≤
      #(G₀.cliqueFinset s) * (n - s).choose (N - s) +
        #(G₁.cliqueFinset r) * (n - r).choose (N - r) := by
    calc n.choose N
        = #Nsets := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ ≤ #(((G₀.cliqueFinset s).biUnion fun A ↦ Nsets.filter (A ⊆ ·)) ∪
            ((G₁.cliqueFinset r).biUnion fun B ↦ Nsets.filter (B ⊆ ·))) :=
          Finset.card_le_card hcov
      _ ≤ #((G₀.cliqueFinset s).biUnion fun A ↦ Nsets.filter (A ⊆ ·)) +
            #((G₁.cliqueFinset r).biUnion fun B ↦ Nsets.filter (B ⊆ ·)) :=
          Finset.card_union_le _ _
      _ ≤ (∑ A ∈ G₀.cliqueFinset s, #(Nsets.filter (A ⊆ ·))) +
            (∑ B ∈ G₁.cliqueFinset r, #(Nsets.filter (B ⊆ ·))) :=
          Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ = #(G₀.cliqueFinset s) * (n - s).choose (N - s) +
            #(G₁.cliqueFinset r) * (n - r).choose (N - r) := by
          have hs_sum : ∑ A ∈ G₀.cliqueFinset s, #(Nsets.filter (A ⊆ ·)) =
              #(G₀.cliqueFinset s) * (n - s).choose (N - s) := by
            rw [Finset.sum_congr rfl fun A hA ↦ by
              simpa [Fintype.card_fin] using
                card_powersetCard_filter_subset (mem_cliqueFinset_iff.mp hA).card_eq hs_le,
              Finset.sum_const, smul_eq_mul]
          have hr_sum : ∑ B ∈ G₁.cliqueFinset r, #(Nsets.filter (B ⊆ ·)) =
              #(G₁.cliqueFinset r) * (n - r).choose (N - r) := by
            rw [Finset.sum_congr rfl fun B hB ↦ by
              simpa [Fintype.card_fin] using
                card_powersetCard_filter_subset (mem_cliqueFinset_iff.mp hB).card_eq hr_le,
              Finset.sum_const, smul_eq_mul]
          rw [hs_sum, hr_sum]
  have hch_s : ((n - s).choose (N - s) : ℝ) ≤ (n : ℝ) ^ (N - s) := by
    exact_mod_cast (choose_le_pow_self (n - s) (N - s)).trans
      (Nat.pow_le_pow_left (Nat.sub_le n s) (N - s))
  have hch_r : ((n - r).choose (N - r) : ℝ) ≤ (n : ℝ) ^ (N - r) := by
    exact_mod_cast (choose_le_pow_self (n - r) (N - r)).trans
      (Nat.pow_le_pow_left (Nat.sub_le n r) (N - r))
  have hcount_R : (n.choose N : ℝ) ≤ 2 * δ * (n : ℝ) ^ N := by
    calc (n.choose N : ℝ)
        ≤ (#(G₀.cliqueFinset s) : ℝ) * ((n - s).choose (N - s) : ℝ) +
            (#(G₁.cliqueFinset r) : ℝ) * ((n - r).choose (N - r) : ℝ) := by
          exact_mod_cast hcount
      _ ≤ (δ * (n : ℝ) ^ s) * (n : ℝ) ^ (N - s) +
            (δ * (n : ℝ) ^ r) * (n : ℝ) ^ (N - r) :=
          add_le_add (mul_le_mul hle₀ hch_s (Nat.cast_nonneg _) (by positivity))
            (mul_le_mul hle₁ hch_r (Nat.cast_nonneg _) (by positivity))
      _ = δ * ((n : ℝ) ^ s * (n : ℝ) ^ (N - s)) +
            δ * ((n : ℝ) ^ r * (n : ℝ) ^ (N - r)) := by ring
      _ = 2 * δ * (n : ℝ) ^ N := by
          rw [← pow_add, ← pow_add, Nat.add_sub_of_le hs_le, Nat.add_sub_of_le hr_le]; ring
  have hnv := pow_le_two_pow_mul_factorial_mul_choose hn
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.mul_pos zero_lt_two hN_pos) hn
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ N := pow_pos (Nat.cast_pos.mpr hn_pos) N
  have hmul := mul_le_mul_of_nonneg_left hcount_R
    (show 0 ≤ (2 : ℝ) ^ N * (N.factorial : ℝ) by positivity)
  have hrhs : ((2 : ℝ) ^ N * (N.factorial : ℝ)) * (2 * δ * (n : ℝ) ^ N) =
      (1 / 2 : ℝ) * (n : ℝ) ^ N := by
    dsimp only [δ]
    have hne : (2 : ℝ) ^ N * (N.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hne]
    ring
  linarith

/-! ### 2. Deterministic Hyperedge Spanning Relation ($J \sqsubset \mathcal{H}$) -/

/-- A simple graph `J` on `V` *is spanned by hyperedges* of an `s`-uniform hypergraph `H` on `V`
($J \sqsubset \mathcal{H}$) if there exists an injection `f : J.edgeSet ↪ H.edges` assigning each
edge `e` of `J` to a distinct hyperedge `f e ∈ H.edges` containing both endpoints of `e`. -/
def IsSpannedByHyperedges {s : ℕ} {V : Type*} (J : SimpleGraph V)
    (H : UniformHypergraph s V) : Prop :=
  ∃ f : J.edgeSet ↪ H.edges, ∀ (e : J.edgeSet) {v : V}, v ∈ e.1 → v ∈ (f e).1

/-- Definitional unfolding of `IsSpannedByHyperedges`. -/
theorem isSpannedByHyperedges_def {s : ℕ} {V : Type*} (J : SimpleGraph V)
    (H : UniformHypergraph s V) :
    IsSpannedByHyperedges J H =
      (∃ f : J.edgeSet ↪ H.edges, ∀ (e : J.edgeSet) {v : V}, v ∈ e.1 → v ∈ (f e).1) := by
  rfl

/-- Witness characterization of `IsSpannedByHyperedges`. -/
@[grind =]
theorem isSpannedByHyperedges_iff {s : ℕ} {V : Type*} {J : SimpleGraph V}
    {H : UniformHypergraph s V} :
    IsSpannedByHyperedges J H ↔
      ∃ f : J.edgeSet ↪ H.edges, ∀ (e : J.edgeSet) {v : V}, v ∈ e.1 → v ∈ (f e).1 := Iff.rfl

/-- The empty graph `⊥` is vacuously spanned by hyperedges of any `s`-uniform hypergraph `H`. -/
@[simp]
theorem bot_isSpannedByHyperedges {s : ℕ} {V : Type*} (H : UniformHypergraph s V) :
    IsSpannedByHyperedges (⊥ : SimpleGraph V) H :=
  ⟨⟨fun e ↦ False.elim (by simpa using e.2), fun e ↦ False.elim (by simpa using e.2)⟩,
    fun e ↦ False.elim (by simpa using e.2)⟩

/-- Downward monotonicity of `IsSpannedByHyperedges` in the spanned graph `J`. -/
theorem IsSpannedByHyperedges.mono_left {s : ℕ} {V : Type*} {J₁ J₂ : SimpleGraph V}
    {H : UniformHypergraph s V} (hJ : J₁ ≤ J₂) (h : IsSpannedByHyperedges J₂ H) :
    IsSpannedByHyperedges J₁ H := by
  obtain ⟨f, hf⟩ := h
  let inc : J₁.edgeSet ↪ J₂.edgeSet :=
    ⟨fun e ↦ ⟨e.1, SimpleGraph.edgeSet_mono hJ e.2⟩,
      fun _ _ hEq ↦ Subtype.ext (Subtype.mk.inj hEq)⟩
  exact ⟨inc.trans f, fun e {_} hv ↦ hf (inc e) hv⟩

/-- Upward monotonicity of `IsSpannedByHyperedges` in the hypergraph `H`. -/
theorem IsSpannedByHyperedges.mono_right {s : ℕ} {V : Type*} {J : SimpleGraph V}
    {H₁ H₂ : UniformHypergraph s V} (hH : H₁.edges ⊆ H₂.edges)
    (h : IsSpannedByHyperedges J H₁) : IsSpannedByHyperedges J H₂ := by
  obtain ⟨f, hf⟩ := h
  let inc : H₁.edges ↪ H₂.edges :=
    ⟨fun E ↦ ⟨E.1, hH E.2⟩, fun _ _ hEq ↦ Subtype.ext (Subtype.mk.inj hEq)⟩
  exact ⟨f.trans inc, fun e {_} hv ↦ hf e hv⟩

/-- **Locality of `IsSpannedByHyperedges`**: `IsSpannedByHyperedges J H` depends only on the
subhypergraph of `H` retaining candidate `s`-sets in `(complete s V).edges` that contain at least
one edge of `J`. -/
theorem isSpannedByHyperedges_iff_filter {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (J : SimpleGraph V) [DecidableRel J.Adj] (H : UniformHypergraph s V) :
    IsSpannedByHyperedges J H ↔
      IsSpannedByHyperedges J
        ⟨((complete s V).edges.filter
            fun E ↦ ∃ e ∈ J.edgeSet, ∀ v ∈ e, v ∈ E).filter (· ∈ H.edges),
          fun E hE ↦ H.edge_card E (Finset.mem_filter.mp hE).2⟩ := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun h ↦ h.mono_right fun _ hE ↦ (Finset.mem_filter.mp hE).2⟩
  refine ⟨⟨fun e ↦ ⟨(f e).1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨mem_edges_complete.mpr (H.edge_card (f e).1 (f e).2),
      ⟨e.1, e.2, fun _ hv ↦ hf e hv⟩⟩, (f e).2⟩⟩,
    fun _ _ hEq ↦ f.injective (Subtype.ext (Subtype.mk.inj hEq))⟩,
    fun e {_} hv ↦ hf e hv⟩

/-- Two hypergraphs `H₁, H₂` agreeing on the candidate `s`-sets that contain at least one edge of
`J` satisfy `IsSpannedByHyperedges J H₁ ↔ IsSpannedByHyperedges J H₂`. -/
theorem isSpannedByHyperedges_iff_of_inter_eq {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (J : SimpleGraph V) [DecidableRel J.Adj] {H₁ H₂ : UniformHypergraph s V}
    (h : H₁.edges ∩ ((complete s V).edges.filter fun E ↦ ∃ e ∈ J.edgeSet, ∀ v ∈ e, v ∈ E) =
      H₂.edges ∩ ((complete s V).edges.filter fun E ↦ ∃ e ∈ J.edgeSet, ∀ v ∈ e, v ∈ E)) :
    IsSpannedByHyperedges J H₁ ↔ IsSpannedByHyperedges J H₂ := by
  rw [isSpannedByHyperedges_iff_filter J H₁, isSpannedByHyperedges_iff_filter J H₂]
  set ℱ := (complete s V).edges.filter fun E ↦ ∃ e ∈ J.edgeSet, ∀ v ∈ e, v ∈ E
  have hflt : ℱ.filter (· ∈ H₁.edges) = ℱ.filter (· ∈ H₂.edges) := by
    rw [Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.inter_comm, h,
      Finset.inter_comm]
  exact iff_of_eq (congrArg (IsSpannedByHyperedges J) (UniformHypergraph.ext hflt))

/-- Selecting one edge of `G` inside every hyperedge of `H` yields a spanning subgraph `G₀ ≤ G`
with `IsSpannedByHyperedges G₀ H`. -/
theorem exists_le_isSpannedByHyperedges_of_forall_edges {s : ℕ} {V : Type*}
    {G : SimpleGraph V} {H : UniformHypergraph s V}
    (h : ∀ E ∈ H.edges, ∃ u ∈ E, ∃ v ∈ E, G.Adj u v) :
    ∃ G₀ ≤ G, IsSpannedByHyperedges G₀ H := by
  let pick : H.edges → Sym2 V := fun E ↦
    let u := (h E.1 E.2).choose
    let hu := (h E.1 E.2).choose_spec
    let v := hu.2.choose
    s(u, v)
  have hpick_adj : ∀ E : H.edges, pick E ∈ G.edgeSet := fun E ↦ by
    dsimp only [pick]
    rw [mem_edgeSet]
    exact (h E.1 E.2).choose_spec.2.choose_spec.2
  have hpick_sub : ∀ (E : H.edges) {w : V}, w ∈ pick E → w ∈ E.1 := by
    intro E w hw
    dsimp only [pick] at hw
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact (h E.1 E.2).choose_spec.1
    · exact (h E.1 E.2).choose_spec.2.choose_spec.1
  set G₀ := SimpleGraph.fromEdgeSet (Set.range pick) with hG₀_def
  have hG₀_le : G₀ ≤ G := by
    rw [hG₀_def, SimpleGraph.fromEdgeSet_le]
    rintro _ ⟨⟨E, rfl⟩, _⟩
    exact hpick_adj E
  have hrange : G₀.edgeSet ⊆ Set.range pick := by
    rw [hG₀_def, SimpleGraph.edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  have hmem_range : ∀ e : G₀.edgeSet, ∃ E : H.edges, pick E = e.1 := fun e ↦ hrange e.2
  refine ⟨G₀, hG₀_le, ⟨⟨fun e ↦ (hmem_range e).choose, fun e₁ e₂ hEq ↦ ?_⟩, fun e {w} hw ↦ ?_⟩⟩
  · have hEq' : (hmem_range e₁).choose = (hmem_range e₂).choose := hEq
    exact Subtype.ext ((hmem_range e₁).choose_spec.symm.trans
      ((congrArg pick hEq').trans (hmem_range e₂).choose_spec))
  · rw [← (hmem_range e).choose_spec] at hw
    exact hpick_sub _ hw

/-! ### 3. Spanning-Tuple Counting and Random Hyperedge Spanning Bound -/

/-- Exact number of `s`-element subsets of `V` containing a fixed non-diagonal unordered pair
`e : Sym2 V`, equal to `(Fintype.card V - 2).choose (s - 2)` whenever `2 ≤ s`. -/
theorem card_filter_edges_complete_superset_edge {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hs : 2 ≤ s) {e : Sym2 V} (he : ¬ e.IsDiag) :
    #((complete s V).edges.filter fun E ↦ ∀ v ∈ e, v ∈ E) =
      (Fintype.card V - 2).choose (s - 2) := by
  induction e using Sym2.ind with
  | _ u w =>
    have huw : u ≠ w := by simpa [Sym2.mk_isDiag_iff] using he
    have heq : ((complete s V).edges.filter fun E ↦ ∀ v ∈ s(u, w), v ∈ E) =
        ((Finset.univ : Finset V).powersetCard s).filter (({u, w} : Finset V) ⊆ ·) := by
      ext E
      simp only [Finset.mem_filter, mem_edges_complete, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
        Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rw [heq, card_powersetCard_filter_subset (Finset.card_pair huw) hs]

/-- Exact number of candidate `s`-edges in `complete s V` containing a fixed edge `e ∈ J.edgeSet`
of a simple graph `J`, equal to `(Fintype.card V - 2).choose (s - 2)` for `2 ≤ s`. -/
theorem card_filter_edges_complete_of_mem_edgeSet {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hs : 2 ≤ s) {J : SimpleGraph V} {e : Sym2 V} (he : e ∈ J.edgeSet) :
    #((complete s V).edges.filter fun E ↦ ∀ v ∈ e, v ∈ E) =
      (Fintype.card V - 2).choose (s - 2) :=
  card_filter_edges_complete_superset_edge hs (J.not_isDiag_of_mem_edgeSet he)

/-- Number of injective spanning hyperedge assignments `f : J.edgeSet ↪ H.edges` covering each
edge of `J` by a distinct hyperedge of `H`. -/
noncomputable def spanningTupleCount {s : ℕ} {V : Type*} (J : SimpleGraph V)
    (H : UniformHypergraph s V) : ℕ :=
  Nat.card {f : J.edgeSet ↪ H.edges // ∀ (e : J.edgeSet) {v : V}, v ∈ e.1 → v ∈ (f e).1}

/-- Definitional unfolding of `spanningTupleCount`. -/
theorem spanningTupleCount_def {s : ℕ} {V : Type*} (J : SimpleGraph V)
    (H : UniformHypergraph s V) :
    spanningTupleCount J H =
      Nat.card {f : J.edgeSet ↪ H.edges //
        ∀ (e : J.edgeSet) {v : V}, v ∈ e.1 → v ∈ (f e).1} := by
  rfl

/-- `IsSpannedByHyperedges J H` holds if and only if `1 ≤ spanningTupleCount J H`. -/
theorem isSpannedByHyperedges_iff_one_le_spanningTupleCount {s : ℕ} {V : Type*}
    (J : SimpleGraph V) (H : UniformHypergraph s V) :
    IsSpannedByHyperedges J H ↔ 1 ≤ spanningTupleCount J H := by
  have hfin : Finite {f : J.edgeSet ↪ H.edges //
      ∀ (e : J.edgeSet) {v : V}, v ∈ e.1 → v ∈ (f e).1} := by
    by_cases hne : Nonempty (J.edgeSet ↪ H.edges)
    · obtain ⟨g⟩ := hne
      have : Finite J.edgeSet := Finite.of_injective g g.injective
      exact Subtype.finite
    · have : IsEmpty (J.edgeSet ↪ H.edges) := not_nonempty_iff.mp hne
      exact Subtype.finite
  rw [spanningTupleCount_def, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Nat.card_pos_iff,
    isSpannedByHyperedges_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨⟨⟨f, hf⟩⟩, hfin⟩, fun ⟨⟨⟨f, hf⟩⟩, _⟩ ↦ ⟨f, hf⟩⟩

private def ambientSpanningTuples (s : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (J : SimpleGraph V) [DecidableRel J.Adj] :
    Finset (J.edgeFinset → (complete s V).edges) :=
  Finset.univ.filter fun g ↦
    Function.Injective g ∧ ∀ (e : J.edgeFinset), ∀ v ∈ e.1, v ∈ (g e).1

private lemma spanningTupleCount_eq_card_filter {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (J : SimpleGraph V) [DecidableRel J.Adj] (H : UniformHypergraph s V) :
    spanningTupleCount J H =
      #((ambientSpanningTuples s J).filter fun g ↦ ∀ e, (g e).1 ∈ H.edges) := by
  let S := {f : J.edgeSet ↪ H.edges // ∀ (e : J.edgeSet) {v : V}, v ∈ e.1 → v ∈ (f e).1}
  let T := ((ambientSpanningTuples s J).filter fun g ↦ ∀ e, (g e).1 ∈ H.edges)
  let equiv : S ≃ ↥T :=
    { toFun := fun ⟨f, hf⟩ ↦
        ⟨fun e ↦ ⟨(f ⟨e.1, J.mem_edgeFinset.mp e.2⟩).1,
            mem_edges_complete.mpr (H.edge_card _ (f ⟨e.1, J.mem_edgeFinset.mp e.2⟩).2)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun e₁ e₂ hEq ↦ by
              have hval : (f ⟨e₁.1, J.mem_edgeFinset.mp e₁.2⟩).1 =
                  (f ⟨e₂.1, J.mem_edgeFinset.mp e₂.2⟩).1 := Subtype.mk.inj hEq
              have hinj := f.injective (Subtype.ext hval)
              exact Subtype.ext (Subtype.mk.inj hinj),
            fun e v hv ↦ hf ⟨e.1, J.mem_edgeFinset.mp e.2⟩ hv⟩,
            fun e ↦ (f ⟨e.1, J.mem_edgeFinset.mp e.2⟩).2⟩⟩
      invFun := fun ⟨g, hg⟩ ↦
        let hg₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
        let hgH := (Finset.mem_filter.mp hg).2
        ⟨⟨fun e ↦ ⟨(g ⟨e.1, J.mem_edgeFinset.mpr e.2⟩).1, hgH ⟨e.1, J.mem_edgeFinset.mpr e.2⟩⟩,
          fun e₁ e₂ hEq ↦ by
            have hval : g ⟨e₁.1, J.mem_edgeFinset.mpr e₁.2⟩ =
                g ⟨e₂.1, J.mem_edgeFinset.mpr e₂.2⟩ := Subtype.ext (Subtype.mk.inj hEq)
            exact Subtype.ext (Subtype.mk.inj (hg₁.1 hval))⟩,
          fun e {v} hv ↦ hg₁.2 ⟨e.1, J.mem_edgeFinset.mpr e.2⟩ v hv⟩
      left_inv := fun ⟨f, _⟩ ↦ by ext e; rfl
      right_inv := fun ⟨g, _⟩ ↦ by ext e; rfl }
  rw [spanningTupleCount_def, Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma card_ambientSpanningTuples_le {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hs : 2 ≤ s) (J : SimpleGraph V) [DecidableRel J.Adj] :
    #(ambientSpanningTuples s J) ≤
      ((Fintype.card V - 2).choose (s - 2)) ^ #J.edgeFinset := by
  let cand : J.edgeFinset → Finset (complete s V).edges := fun e ↦
    (complete s V).edges.attach.filter fun E ↦ ∀ v ∈ e.1, v ∈ E.1
  have hsub : ambientSpanningTuples s J ⊆ Fintype.piFinset cand := fun g hg ↦
    Fintype.mem_piFinset.mpr fun e ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hg).2.2 e⟩
  have hcand_card :
      ∀ e : J.edgeFinset, #(cand e) = (Fintype.card V - 2).choose (s - 2) := fun e ↦ by
    have hbij : #(cand e) = #((complete s V).edges.filter fun E ↦ ∀ v ∈ e.1, v ∈ E) :=
      Finset.card_bij (fun E _ ↦ E.1)
        (fun E hE ↦ Finset.mem_filter.mpr ⟨E.2, (Finset.mem_filter.mp hE).2⟩)
        (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
        fun E hE ↦ ⟨⟨E, (Finset.mem_filter.mp hE).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hE).2⟩, rfl⟩
    rw [hbij, card_filter_edges_complete_of_mem_edgeSet hs (J.mem_edgeFinset.mp e.2)]
  calc #(ambientSpanningTuples s J)
      ≤ #(Fintype.piFinset cand) := Finset.card_le_card hsub
    _ = ∏ e : J.edgeFinset, #(cand e) := Fintype.card_piFinset cand
    _ = ((Fintype.card V - 2).choose (s - 2)) ^ #J.edgeFinset := by
        simp_rw [hcand_card, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- Expected number of spanning hyperedge tuples of `J` in `binomialRandom s V p` is at most
`(((Fintype.card V - 2).choose (s - 2) : ℝ) * p) ^ #J.edgeFinset` whenever `2 ≤ s`. -/
theorem integral_spanningTupleCount_le {s : ℕ} {V : Type*} [Fintype V]
    (hs : 2 ≤ s) (p : unitInterval) (J : SimpleGraph V) [DecidableRel J.Adj] :
    ∫ H, (spanningTupleCount J H : ℝ) ∂(binomialRandom s V p) ≤
      (((Fintype.card V - 2).choose (s - 2) : ℝ) * (p : ℝ)) ^ #J.edgeFinset := by
  classical
  let μ := binomialRandom s V p
  let 𝒯 := ambientSpanningTuples s J
  let B : (J.edgeFinset → (complete s V).edges) → Finset (Finset V) :=
    fun g ↦ Finset.univ.image fun e ↦ (g e).1
  have hpoint : ∀ H : UniformHypergraph s V, (spanningTupleCount J H : ℝ) =
      ∑ g ∈ 𝒯, Set.indicator {H : UniformHypergraph s V | B g ⊆ H.edges} (fun _ ↦ (1 : ℝ)) H := by
    intro H
    rw [spanningTupleCount_eq_card_filter J H, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hiff : (∀ e : J.edgeFinset, (g e).1 ∈ H.edges) ↔ B g ⊆ H.edges := by
      simp [B, Finset.image_subset_iff]
    by_cases hB : B g ⊆ H.edges
    · have hmem : H ∈ {H : UniformHypergraph s V | B g ⊆ H.edges} := hB
      rw [Set.indicator_of_mem hmem,
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hiff.mpr hB)), Nat.cast_one]
    · have hnmem : H ∉ {H : UniformHypergraph s V | B g ⊆ H.edges} := hB
      rw [Set.indicator_of_notMem hnmem,
        ite_eq_right_iff.mpr fun hpos ↦ False.elim (hB (hiff.mp hpos)), Nat.cast_zero]
  have hint_term : ∀ g ∈ 𝒯,
      ∫ H, Set.indicator {H : UniformHypergraph s V | B g ⊆ H.edges} (fun _ ↦ (1 : ℝ)) H ∂μ =
        (p : ℝ) ^ #J.edgeFinset := by
    intro g hg
    have hB_sub : B g ⊆ (complete s V).edges := fun E hE ↦ by
      rcases Finset.mem_image.mp hE with ⟨e, _, rfl⟩; exact (g e).2
    have hB_card : #(B g) = #J.edgeFinset := by
      have hinj' : Function.Injective (fun e : J.edgeFinset ↦ (g e).1) :=
        Subtype.val_injective.comp (Finset.mem_filter.mp hg).2.1
      rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_coe]
    have hind : ∫ H, Set.indicator {H : UniformHypergraph s V | B g ⊆ H.edges} (fun _ ↦ (1 : ℝ)) H
          ∂μ = μ.real {H : UniformHypergraph s V | B g ⊆ H.edges} :=
      integral_indicator_one MeasurableSet.of_discrete
    rw [hind, binomialRandom_real_subset p hB_sub, hB_card]
  have hexact : ∫ H, (spanningTupleCount J H : ℝ) ∂μ = (#𝒯 : ℝ) * (p : ℝ) ^ #J.edgeFinset := by
    calc ∫ H, (spanningTupleCount J H : ℝ) ∂μ
        = ∑ H : UniformHypergraph s V, (μ.real {H}) • ∑ g ∈ 𝒯,
            Set.indicator {H : UniformHypergraph s V | B g ⊆ H.edges} (fun _ ↦ (1 : ℝ)) H := by
          rw [integral_fintype Integrable.of_finite]
          exact Finset.sum_congr rfl fun H _ ↦ by rw [hpoint H]
      _ = ∑ g ∈ 𝒯, ∑ H : UniformHypergraph s V, (μ.real {H}) •
            Set.indicator {H : UniformHypergraph s V | B g ⊆ H.edges} (fun _ ↦ (1 : ℝ)) H := by
          simp_rw [Finset.smul_sum]; exact Finset.sum_comm
      _ = ∑ g ∈ 𝒯, ∫ H,
            Set.indicator {H : UniformHypergraph s V | B g ⊆ H.edges} (fun _ ↦ (1 : ℝ)) H ∂μ :=
          Finset.sum_congr rfl fun g _ ↦ (integral_fintype Integrable.of_finite).symm
      _ = (#𝒯 : ℝ) * (p : ℝ) ^ #J.edgeFinset := by
          rw [Finset.sum_congr rfl hint_term, Finset.sum_const, nsmul_eq_mul]
  rw [hexact, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_ambientSpanningTuples_le hs J)
    (pow_nonneg p.2.1 _)

/-- **Markov upper bound on random hyperedge spanning**: for `2 ≤ s` and any simple graph `J` on
a finite vertex type `V`, the probability under `binomialRandom s V p` that `J` is spanned by
hyperedges is at most `(p * ((Fintype.card V - 2).choose (s - 2))) ^ J.edgeSet.ncard`. -/
theorem binomialRandom_real_isSpannedByHyperedges_le {s : ℕ} {V : Type*} [Fintype V]
    (hs : 2 ≤ s) (p : unitInterval) (J : SimpleGraph V) :
    (binomialRandom s V p).real {H | IsSpannedByHyperedges J H} ≤
      ((p : ℝ) * ((Fintype.card V - 2).choose (s - 2) : ℝ)) ^ J.edgeSet.ncard := by
  classical
  let μ := binomialRandom s V p
  let E : Set (UniformHypergraph s V) := {H | IsSpannedByHyperedges J H}
  have hle_pt : ∀ H : UniformHypergraph s V,
      Set.indicator E (fun _ ↦ (1 : ℝ)) H ≤ (spanningTupleCount J H : ℝ) := fun H ↦ by
    by_cases hH : H ∈ E
    · simp only [Set.indicator_of_mem hH]
      exact_mod_cast (isSpannedByHyperedges_iff_one_le_spanningTupleCount J H).mp hH
    · simp only [Set.indicator_of_notMem hH]; exact Nat.cast_nonneg _
  have hncard : J.edgeSet.ncard = #J.edgeFinset := by
    rw [← J.coe_edgeFinset, Set.ncard_coe_finset]
  have hind : μ.real E = ∫ H, Set.indicator E (fun _ ↦ (1 : ℝ)) H ∂μ :=
    (integral_indicator_one MeasurableSet.of_discrete).symm
  change μ.real E ≤ _
  rw [hind, hncard, mul_comm (p : ℝ)]
  exact (integral_mono Integrable.of_finite Integrable.of_finite hle_pt).trans
    (integral_spanningTupleCount_le hs p J)

/-- Specialization of `binomialRandom_real_isSpannedByHyperedges_le` to graphs on `Fin n`. -/
theorem binomialRandom_real_isSpannedByHyperedges_fin_le {s n : ℕ} (hs : 2 ≤ s)
    (p : unitInterval) (J : SimpleGraph (Fin n)) :
    (binomialRandom s (Fin n) p).real {H | IsSpannedByHyperedges J H} ≤
      ((p : ℝ) * ((n - 2).choose (s - 2) : ℝ)) ^ J.edgeSet.ncard := by
  simpa [Fintype.card_fin] using binomialRandom_real_isSpannedByHyperedges_le (V := Fin n) hs p J

/-- Random hyperedge-spanning bound for a graph `J : SimpleGraph W` embedded into `V` along
`ι : W ↪ V` ($V(J) \subseteq V(\mathcal{H})$), preserving `J.edgeSet.ncard`. -/
theorem binomialRandom_real_isSpannedByHyperedges_map_le {s : ℕ} {W V : Type*} [Fintype V]
    (hs : 2 ≤ s) (p : unitInterval) (ι : W ↪ V) (J : SimpleGraph W) :
    (binomialRandom s V p).real {H | IsSpannedByHyperedges (J.map ι) H} ≤
      ((p : ℝ) * ((Fintype.card V - 2).choose (s - 2) : ℝ)) ^ J.edgeSet.ncard := by
  have hncard : (J.map ι).edgeSet.ncard = J.edgeSet.ncard := by
    rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ ι.sym2Map.injective]
  simpa [hncard] using binomialRandom_real_isSpannedByHyperedges_le hs p (J.map ι)

/-- Specialization of `binomialRandom_real_isSpannedByHyperedges_map_le` to `V = Fin n`, covering
graphs `J` on any embedded vertex subset `ι : W ↪ Fin n`. -/
theorem binomialRandom_real_isSpannedByHyperedges_map_fin_le {s n : ℕ} {W : Type*} (hs : 2 ≤ s)
    (p : unitInterval) (ι : W ↪ Fin n) (J : SimpleGraph W) :
    (binomialRandom s (Fin n) p).real {H | IsSpannedByHyperedges (J.map ι) H} ≤
      ((p : ℝ) * ((n - 2).choose (s - 2) : ℝ)) ^ J.edgeSet.ncard := by
  simpa [Fintype.card_fin] using
    binomialRandom_real_isSpannedByHyperedges_map_le (V := Fin n) hs p ι J

end Papers.arxiv_2511_02963

end
