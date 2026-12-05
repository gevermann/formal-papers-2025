module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanne Santos, Mykhaylo Tyomkyn, "The
   Brown-Erdős-Sós conjecture in dense triple systems", arXiv:2508.09841,
   https://arxiv.org/abs/2508.09841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.SixThreeDensity
public import PaperLib.Combinatorics.Hypergraph.LinearBerge
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Combinatorics.TrianglePacking.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

/-!
# Core Definitions for the Brown-Erdős-Sós Conjecture in Dense Triple Systems

This module defines the paper's combinatorial objects on top of the canonical carriers
`TauCeti.UniformHypergraph` (`primalGraph`, `IsLinear`, `BrownErdosSosConjecture`) and
`SimpleGraph` (`triangleCount`, `averageDegree`, `ConnectedComponent`):

- `linearDensity`: the linear density `d^{lin}(H) = 3 * e(H) / choose(n, 2)` of a `3`-graph;
- `HasConfig`: existence of a `(k + 3, k)`-configuration (`k` edges spanning at most `k + 3`
  vertices), together with its equivalence to `H.induce` formulations;
- `BESCLinearConjecture`: Conjecture 1.1 (`conj:besclinear`) and its equivalence with
  `TauCeti.UniformHypergraph.BrownErdosSosConjecture`;
- `cherryCount` (`κ_cherry`) of a finite simple graph (complementing `SimpleGraph.triangleCount`);
- `card_primalGraph_edgeFinset`, `BowTieVertex`, `bowTieGraph` (`B_H`), and `IsDenseComponent`.

## Main declarations

- `Papers.arxiv_2508_09841.linearDensity`
- `Papers.arxiv_2508_09841.HasConfig`
- `Papers.arxiv_2508_09841.BESCLinearConjecture`
- `Papers.arxiv_2508_09841.bescLinearConjecture_iff_brownErdosSosConjecture`
- `Papers.arxiv_2508_09841.cherryCount`
- `Papers.arxiv_2508_09841.card_primalGraph_edgeFinset`
- `Papers.arxiv_2508_09841.BowTieVertex`
- `Papers.arxiv_2508_09841.bowTieGraph`
- `Papers.arxiv_2508_09841.IsDenseComponent`
-/

public section

namespace Papers.arxiv_2508_09841

open Finset TauCeti

/-! ### Linear density and `(k + 3, k)`-configurations -/

section ConfigsAndDensity

variable {V : Type*}

/-- The linear density `d^{lin}(H) = 3 e(H) / choose(|V|, 2)` of a `3`-uniform hypergraph
(`BES_dense.tex`, Section 1). -/
noncomputable def linearDensity [Fintype V] (H : UniformHypergraph 3 V) : ℝ :=
  (3 * (#H.edges : ℝ)) / (((Fintype.card V).choose 2 : ℕ) : ℝ)

/-- Definitional unfolding of `linearDensity`. -/
lemma linearDensity_def [Fintype V] (H : UniformHypergraph 3 V) :
    linearDensity H = (3 * (#H.edges : ℝ)) / (((Fintype.card V).choose 2 : ℕ) : ℝ) := by rfl

/-- Linear density is always nonnegative. -/
lemma linearDensity_nonneg [Fintype V] (H : UniformHypergraph 3 V) : 0 ≤ linearDensity H := by
  rw [linearDensity_def]
  positivity

/-- For any linear `3`-graph, the linear density is at most `1`. -/
lemma linearDensity_le_one [Fintype V] {H : UniformHypergraph 3 V} (hH : H.IsLinear) :
    linearDensity H ≤ 1 := by
  rw [linearDensity_def]
  have hle : (3 * (#H.edges : ℝ)) ≤ (((Fintype.card V).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast hH.three_mul_card_edges_le
  exact div_le_one_of_le₀ hle (by positivity)

/-- `H` contains a `(k + 3, k)`-configuration: a set of `k` edges whose union has at most `k + 3`
vertices (`BES_dense.tex`, Section 1). -/
def HasConfig [DecidableEq V] (H : UniformHypergraph 3 V) (k : ℕ) : Prop :=
  ∃ F ⊆ H.edges, #F = k ∧ #(F.biUnion id) ≤ k + 3

/-- Definitional unfolding of `HasConfig`. -/
lemma hasConfig_def [DecidableEq V] (H : UniformHypergraph 3 V) (k : ℕ) :
    HasConfig H k = (∃ F ⊆ H.edges, #F = k ∧ #(F.biUnion id) ≤ k + 3) := by rfl

/-- Characterization of `HasConfig`. -/
@[simp]
lemma hasConfig_iff [DecidableEq V] {H : UniformHypergraph 3 V} {k : ℕ} :
    HasConfig H k ↔ ∃ F ⊆ H.edges, #F = k ∧ #(F.biUnion id) ≤ k + 3 := by rfl

/-- `HasConfig H k` is equivalent to the existence of a vertex set `S` of size at most `k + 3`
inducing at least `k` edges of `H`. -/
theorem hasConfig_iff_exists_induce [DecidableEq V] {H : UniformHypergraph 3 V} {k : ℕ} :
    HasConfig H k ↔ ∃ S : Finset V, #S ≤ k + 3 ∧ k ≤ #(H.induce S).edges := by
  constructor
  · rintro ⟨F, hFH, hFcard, hVcard⟩
    refine ⟨F.biUnion id, hVcard, ?_⟩
    have hsub : F ⊆ (H.induce (F.biUnion id)).edges := by
      intro e he
      rw [UniformHypergraph.mem_induce_edges_iff]
      refine ⟨hFH he, ?_⟩
      intro x hx
      exact mem_biUnion.mpr ⟨e, he, hx⟩
    exact hFcard ▸ card_le_card hsub
  · rintro ⟨S, hScard, hEcard⟩
    obtain ⟨F, hFsub, hFcard⟩ := exists_subset_card_eq hEcard
    refine ⟨F, ?_, hFcard, ?_⟩
    · intro e he
      exact (UniformHypergraph.mem_induce_edges_iff.mp (hFsub he)).1
    · refine (card_le_card ?_).trans hScard
      intro x hx
      rcases mem_biUnion.mp hx with ⟨e, he, hxe⟩
      exact (UniformHypergraph.mem_induce_edges_iff.mp (hFsub he)).2 hxe

/-- Monotonicity of `HasConfig` under hypergraph edge inclusion. -/
theorem HasConfig.mono [DecidableEq V] {H₁ H₂ : UniformHypergraph 3 V} {k : ℕ}
    (hsub : H₁.edges ⊆ H₂.edges) (h : HasConfig H₁ k) : HasConfig H₂ k := by
  rcases h with ⟨F, hF, hcard, hv⟩
  exact ⟨F, hF.trans hsub, hcard, hv⟩

/-- Transporting `HasConfig` along a vertex equivalence via `UniformHypergraph.mapEquiv`. -/
theorem hasConfig_mapEquiv [DecidableEq V] {W : Type*} [DecidableEq W]
    (e : V ≃ W) {H : UniformHypergraph 3 V} {k : ℕ} :
    HasConfig (H.mapEquiv e) k ↔ HasConfig H k := by
  have hbi : ∀ (F : Finset (Finset V)),
      (F.image (Finset.image e)).biUnion id = (F.biUnion id).image e := by
    intro F
    ext w
    simp only [mem_biUnion, mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, hw⟩
      rcases mem_image.mp hw with ⟨v, hv, rfl⟩
      exact ⟨v, ⟨g, hg, hv⟩, rfl⟩
    · rintro ⟨v, ⟨g, hg, hv⟩, rfl⟩
      exact ⟨g.image e, ⟨g, hg, rfl⟩, mem_image_of_mem e hv⟩
  have hbi_symm : ∀ (F' : Finset (Finset W)),
      (F'.image (Finset.image e.symm)).biUnion id = (F'.biUnion id).image e.symm := by
    intro F'
    ext v
    simp only [mem_biUnion, mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, hv⟩
      rcases mem_image.mp hv with ⟨w, hw, rfl⟩
      exact ⟨w, ⟨f, hf, hw⟩, rfl⟩
    · rintro ⟨w, ⟨f, hf, hw⟩, rfl⟩
      exact ⟨f.image e.symm, ⟨f, hf, rfl⟩, mem_image_of_mem e.symm hw⟩
  constructor
  · rintro ⟨F', hF'H, hF'card, hV'card⟩
    refine ⟨F'.image (Finset.image e.symm), ?_, ?_, ?_⟩
    · intro g hg
      rcases mem_image.mp hg with ⟨f, hf, rfl⟩
      have hmem := UniformHypergraph.mem_mapEquiv_edges_iff.mp (hF'H hf)
      convert hmem using 1
      ext v; simp [Equiv.symm_apply_eq]
    · rw [card_image_of_injective _ (Finset.image_injective e.symm.injective), hF'card]
    · rw [hbi_symm, card_image_of_injective _ e.symm.injective]
      exact hV'card
  · rintro ⟨F, hFH, hFcard, hVcard⟩
    refine ⟨F.image (Finset.image e), ?_, ?_, ?_⟩
    · intro f hf
      rcases mem_image.mp hf with ⟨g, hg, rfl⟩
      rw [UniformHypergraph.mem_mapEquiv_edges_iff]
      have heq : (g.image e).map e.symm.toEmbedding = g := by
        ext x; simp
      rw [heq]
      exact hFH hg
    · rw [card_image_of_injective _ (Finset.image_injective e.injective), hFcard]
    · rw [hbi, card_image_of_injective _ e.injective]
      exact hVcard

/-- The linear-density restatement of the Brown-Erdős-Sós conjecture for all `k ≥ 4`: for every
`0 < δ ≤ 1`, every sufficiently large linear `3`-graph with `linearDensity H ≥ δ` contains a
`(k + 3, k)`-configuration. -/
def BESCLinearConjecture : Prop :=
  ∀ ⦃k : ℕ⦄, 4 ≤ k → ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ 1 →
    ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ ≤ n →
      ∀ H : UniformHypergraph 3 (Fin n), H.IsLinear → δ ≤ linearDensity H → HasConfig H k

/-- Definitional unfolding of `BESCLinearConjecture`. -/
lemma bescLinearConjecture_def :
    BESCLinearConjecture =
      (∀ ⦃k : ℕ⦄, 4 ≤ k → ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ 1 →
        ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ ≤ n →
          ∀ H : UniformHypergraph 3 (Fin n), H.IsLinear → δ ≤ linearDensity H → HasConfig H k) :=
  by rfl

/-- The linear-density restatement `BESCLinearConjecture` is equivalent to the canonical
`TauCeti.UniformHypergraph.BrownErdosSosConjecture` (using the proved `k = 3` Ruzsa-Szemerédi
base case `brownErdosSosConjectureAt_three`). -/
theorem bescLinearConjecture_iff_brownErdosSosConjecture :
    BESCLinearConjecture ↔ UniformHypergraph.BrownErdosSosConjecture := by
  rw [UniformHypergraph.brownErdosSosConjecture_iff_forall_linear]
  constructor
  · intro hBESC k hk
    by_cases hk3 : k = 3
    · subst hk3
      exact UniformHypergraph.brownErdosSosConjectureAt_iff_linear.mp
        UniformHypergraph.brownErdosSosConjectureAt_three
    · have hk4 : 4 ≤ k := by omega
      rename_i c
      intro hc
      by_cases hc_big : (1 : ℝ) / 6 < c
      · refine ⟨2, fun {n} hn H hlin hE ↦ ?_⟩
        have h6 : (6 : ℝ) * (#H.edges : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
          have := hlin.six_mul_card_edges_le (V := Fin n)
          simp only [Fintype.card_fin] at this
          have hn1 : 1 ≤ n := by omega
          have hcast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
          exact_mod_cast hcast ▸ (Nat.cast_le (α := ℝ)).mpr this
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        nlinarith
      · push Not at hc_big
        have hδpos : 0 < 6 * c := by linarith
        have hδle : 6 * c ≤ 1 := by linarith
        obtain ⟨n₀, hn₀⟩ := hBESC hk4 hδpos hδle
        refine ⟨max n₀ (k + 3), fun {n} hn H hlin hE ↦ ?_⟩
        have hnn0 : n₀ ≤ n := le_trans (le_max_left _ _) (le_of_lt hn)
        have hnk : k + 3 ≤ n := le_trans (le_max_right _ _) (le_of_lt hn)
        have hn2 : 2 ≤ n := by omega
        have hchoose_pos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by
          have : 0 < n.choose 2 := Nat.choose_pos hn2
          exact_mod_cast this
        have hchoose_le : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
          have h2c : 2 * n.choose 2 = n * (n - 1) := by
            rw [Nat.choose_two_right]
            exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
          have hn1 : 1 ≤ n := by omega
          have hcast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
          have : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
            rw [← hcast, ← h2c]; push_cast; ring
          nlinarith
        have hdens : 6 * c ≤ linearDensity H := by
          rw [linearDensity_def, Fintype.card_fin, le_div_iff₀ hchoose_pos]
          nlinarith
        obtain ⟨S, hSle, hEind⟩ := hasConfig_iff_exists_induce.mp (hn₀ hnn0 H hlin hdens)
        obtain ⟨T, hST, hTcard⟩ := exists_superset_card_eq hSle (by simpa using hnk)
        refine ⟨T, hTcard, hEind.trans (card_le_card ?_)⟩
        intro e he
        rw [UniformHypergraph.mem_induce_edges_iff] at he ⊢
        exact ⟨he.1, he.2.trans hST⟩
  · intro hLin k hk4 δ hδpos _
    have hc : 0 < δ / 12 := by linarith
    have hk3 : 3 ≤ k := by omega
    have hL : UniformHypergraph.LinearBrownErdosSosConjectureAt k := hLin hk3
    rw [UniformHypergraph.linearBrownErdosSosConjectureAt_def] at hL
    obtain ⟨n₀, hn₀⟩ := hL hc
    refine ⟨max (n₀ + 1) 3, fun {n} hn H hlin hdens ↦ ?_⟩
    have hn_gt : n₀ < n := by
      have : n₀ + 1 ≤ n := le_trans (le_max_left _ _) hn
      omega
    have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
    have h2c : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hchoose_pos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by
      have : 0 < n.choose 2 := Nat.choose_pos (by omega)
      exact_mod_cast this
    rw [linearDensity_def, Fintype.card_fin, le_div_iff₀ hchoose_pos] at hdens
    have hnn1 : ((n : ℝ) ^ 2) / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      nlinarith
    have hchoose_ge : (n : ℝ) ^ 2 / 4 ≤ ((n.choose 2 : ℕ) : ℝ) := by
      have hn1 : 1 ≤ n := by omega
      have hcast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
      have h2eq : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        rw [← hcast, ← h2c]; push_cast; ring
      linarith
    have hE : (δ / 12) * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) := by
      nlinarith
    obtain ⟨S, hScard, hEind⟩ := hn₀ hn_gt H hlin hE
    exact hasConfig_iff_exists_induce.mpr ⟨S, le_of_eq hScard, hEind⟩

end ConfigsAndDensity

/-! ### Cherry counts in finite simple graphs -/

section GraphCounts

variable {V : Type*}

/-- The set of cherries (subgraph copies of the `3`-vertex path `P_3`, indexed by center vertex
and unordered pair of distinct neighbors) in a finite simple graph `G`. -/
def cherryFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (V × Finset V) :=
  univ.biUnion fun v ↦ ((G.neighborFinset v).powersetCard 2).image (v, ·)

/-- Membership characterization for `cherryFinset`. -/
lemma mem_cherryFinset_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V × Finset V} :
    x ∈ cherryFinset G ↔ x.2.card = 2 ∧ ∀ u ∈ x.2, G.Adj x.1 u := by
  simp only [cherryFinset, mem_biUnion, mem_univ, true_and, mem_image, Finset.mem_powersetCard]
  constructor
  · rintro ⟨v, ⟨p, ⟨hp, hcard⟩, hv⟩⟩
    cases hv
    refine ⟨hcard, fun u hu ↦ (G.mem_neighborFinset v u).mp (hp hu)⟩
  · rintro ⟨hcard, hadj⟩
    refine ⟨x.1, x.2, ⟨fun u hu ↦ (G.mem_neighborFinset x.1 u).mpr (hadj u hu), hcard⟩, rfl⟩

/-- The number of cherries `κ_cherry(G)` in a finite simple graph `G`
(`BES_dense.tex`, Section 2). -/
noncomputable def cherryCount (G : SimpleGraph V) : ℕ :=
  ({x : V × Finset V | x.2.card = 2 ∧ ∀ u ∈ x.2, G.Adj x.1 u} : Set (V × Finset V)).ncard

/-- Definitional unfolding of `cherryCount`. -/
lemma cherryCount_def (G : SimpleGraph V) :
    cherryCount G =
      ({x : V × Finset V | x.2.card = 2 ∧ ∀ u ∈ x.2, G.Adj x.1 u} : Set (V × Finset V)).ncard :=
  by rfl

/-- `cherryCount G` equals `#(cherryFinset G)` for any decidability instances. -/
lemma cherryCount_eq_card_cherryFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    cherryCount G = #(cherryFinset G) := by
  classical
  rw [cherryCount_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  congr 1
  ext x
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_cherryFinset_iff]

/-- Exact formula `κ_cherry(G) = ∑ v, choose(d_G(v), 2)` (`BES_dense.tex:286`). -/
theorem cherryCount_eq_sum_choose [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    cherryCount G = ∑ v : V, (G.degree v).choose 2 := by
  classical
  rw [cherryCount_eq_card_cherryFinset, cherryFinset]
  rw [card_biUnion]
  · refine sum_congr rfl fun v _ ↦ ?_
    rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), card_powersetCard,
      SimpleGraph.card_neighborFinset_eq_degree]
  · intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases mem_image.mp hx₁ with ⟨_, _, rfl⟩
    rcases mem_image.mp hx₂ with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

end GraphCounts

/-! ### Primal graph edge count and bow-tie graph of a `3`-graph -/

section BowTieAndPrimal

variable {V : Type*}

/-- In a linear `3`-graph `H`, the primal `2`-section satisfies `e(U_H) = 3 * e(H)`. -/
theorem card_primalGraph_edgeFinset [Fintype V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) [DecidableRel H.primalGraph.Adj] :
    #H.primalGraph.edgeFinset = 3 * #H.edges := by
  classical
  have hhand := H.primalGraph.sum_degrees_eq_twice_card_edges
  have hsum_deg : ∑ v : V, H.primalGraph.degree v = 2 * ∑ v : V, H.degree v := by
    rw [mul_sum]
    refine sum_congr rfl fun v _ ↦ hH.primalGraph_degree_eq_two_mul v
  have hHsum : ∑ v : V, H.degree v = 3 * #H.edges := H.sum_degree_eq_mul_card_edges
  omega

/-- A vertex of the bow-tie graph `B_H`: an unordered pair `pair = {e, f}` of edges of `H` with
`|e ∩ f| = 1` (`BES_dense.tex:221-223`). -/
@[ext]
structure BowTieVertex [DecidableEq V] (H : UniformHypergraph 3 V) where
  /-- The unordered pair `{e, f}` of edges of `H`. -/
  pair : Finset (Finset V)
  /-- `pair` is a `2`-element subset of `H.edges`. -/
  mem_powersetCard : pair ∈ H.edges.powersetCard 2
  /-- The two edges in `pair` intersect in exactly one vertex. -/
  exists_inter_one : ∃ e f, pair = {e, f} ∧ #(e ∩ f) = 1

/-- Decidable equality on `BowTieVertex H`. -/
instance instDecidableEqBowTieVertex [DecidableEq V]
    (H : UniformHypergraph 3 V) : DecidableEq (BowTieVertex H) :=
  fun u v ↦ decidable_of_iff (u.pair = v.pair)
    ⟨fun h ↦ BowTieVertex.ext h, fun h ↦ congrArg BowTieVertex.pair h⟩

/-- Finiteness of `BowTieVertex H`. -/
noncomputable instance instFintypeBowTieVertex [DecidableEq V]
    (H : UniformHypergraph 3 V) : Fintype (BowTieVertex H) := by
  classical
  let s : Finset (Finset (Finset V)) :=
    (H.edges.powersetCard 2).filter fun p ↦ ∃ e f, p = {e, f} ∧ #(e ∩ f) = 1
  let e : BowTieVertex H ≃ {p : Finset (Finset V) // p ∈ s} :=
    { toFun := fun u ↦ ⟨u.pair, mem_filter.mpr ⟨u.mem_powersetCard, u.exists_inter_one⟩⟩
      invFun := fun x ↦ ⟨x.1, (mem_filter.mp x.2).1, (mem_filter.mp x.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Unpack a bow-tie vertex as a pair `{e, f}` of distinct edges of `H` intersecting in `1`
vertex. -/
lemma BowTieVertex.exists_pair [DecidableEq V] {H : UniformHypergraph 3 V}
    (u : BowTieVertex H) :
    ∃ e f : Finset V, u.pair = {e, f} ∧ e ∈ H.edges ∧ f ∈ H.edges ∧ e ≠ f ∧ #(e ∩ f) = 1 := by
  rcases u.exists_inter_one with ⟨e, f, hEq, hinter⟩
  rcases Finset.mem_powersetCard.mp u.mem_powersetCard with ⟨hsub, hcard⟩
  have he : e ∈ H.edges := hsub (hEq ▸ mem_insert_self e {f})
  have hf : f ∈ H.edges := hsub (hEq ▸ mem_insert_of_mem (mem_singleton_self f))
  have hne : e ≠ f := by
    intro h
    subst h
    rw [hEq, pair_eq_singleton, card_singleton] at hcard
    omega
  exact ⟨e, f, hEq, he, hf, hne, hinter⟩

/-- Construct a `BowTieVertex H` from two edges `e, f ∈ H.edges` with `|e ∩ f| = 1`. -/
def BowTieVertex.mkPair [DecidableEq V] {H : UniformHypergraph 3 V}
    {e f : Finset V} (he : e ∈ H.edges) (hf : f ∈ H.edges) (hinter : #(e ∩ f) = 1) :
    BowTieVertex H where
  pair := {e, f}
  mem_powersetCard := by
    have hne : e ≠ f := by
      intro h
      subst h
      rw [inter_self, H.edge_card e he] at hinter
      omega
    refine Finset.mem_powersetCard.mpr ⟨?_, card_pair hne⟩
    intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · exact he
    · exact (mem_singleton.mp hg) ▸ hf
  exists_inter_one := ⟨e, f, rfl, hinter⟩

/-- The underlying pair of `BowTieVertex.mkPair`. -/
@[simp]
lemma BowTieVertex.mkPair_pair [DecidableEq V] {H : UniformHypergraph 3 V}
    {e f : Finset V} (he : e ∈ H.edges) (hf : f ∈ H.edges) (hinter : #(e ∩ f) = 1) :
    (BowTieVertex.mkPair he hf hinter).pair = {e, f} := by rfl

/-- The bow-tie graph `B_H` of a `3`-graph `H` (`BES_dense.tex:221-227`): two bow-ties `{e, f}`
and `{f, g}` are adjacent iff `|e ∩ f| = |f ∩ g| = |e ∩ g| = 1` and `e ∩ f ∩ g = ∅`. -/
def bowTieGraph [DecidableEq V] (H : UniformHypergraph 3 V) : SimpleGraph (BowTieVertex H) where
  Adj u v :=
    ∃ e f g : Finset V,
      u.pair = {e, f} ∧ v.pair = {f, g} ∧
      #(e ∩ f) = 1 ∧ #(f ∩ g) = 1 ∧ #(e ∩ g) = 1 ∧ (e ∩ f ∩ g) = ∅
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨e, f, g, hu, hv, hef, hfg, heg, hemp⟩
    refine ⟨g, f, e, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv, pair_comm]
    · rw [hu, pair_comm]
    · rwa [inter_comm]
    · rwa [inter_comm]
    · rwa [inter_comm]
    · rw [← hemp]; ext x; simp [and_assoc, and_comm]⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨e, f, g, hu1, hu2, hef, _, _, hemp⟩
    rcases u.exists_pair with ⟨e', f', hu', _, _, hne', _⟩
    have heq : ({e, f} : Finset (Finset V)) = {f, g} := hu1.symm.trans hu2
    have hnef : e ≠ f := by
      intro h; subst h
      rw [hu1, pair_eq_singleton] at hu'
      have := congrArg Finset.card hu'
      rw [card_singleton, card_pair hne'] at this
      omega
    have hge : g = e := by
      have hgmem : g ∈ ({e, f} : Finset (Finset V)) :=
        heq ▸ mem_insert_of_mem (mem_singleton_self g)
      rcases mem_insert.mp hgmem with h | h
      · exact h
      · have hf' := mem_singleton.mp h
        subst hf'
        rw [pair_eq_singleton] at heq
        have := congrArg Finset.card heq
        rw [card_pair hnef, card_singleton] at this
        omega
    rw [hge] at hemp
    have : e ∩ f ∩ e = e ∩ f := by ext x; simp
    rw [this] at hemp
    rw [hemp, card_empty] at hef
    omega⟩

/-- Adjacency characterization for `bowTieGraph`. -/
@[simp]
lemma bowTieGraph_adj_iff [DecidableEq V] {H : UniformHypergraph 3 V}
    {u v : BowTieVertex H} :
    (bowTieGraph H).Adj u v ↔
      ∃ e f g : Finset V,
        u.pair = {e, f} ∧ v.pair = {f, g} ∧
        #(e ∩ f) = 1 ∧ #(f ∩ g) = 1 ∧ #(e ∩ g) = 1 ∧ (e ∩ f ∩ g) = ∅ := by rfl

/-- A connected component `C` of `B_H` is *dense* if `d^{avg}(C) ≥ 6` (`BES_dense.tex:350`). -/
def IsDenseComponent [DecidableEq V] (H : UniformHypergraph 3 V)
    (C : (bowTieGraph H).ConnectedComponent) : Prop :=
  ∀ [Fintype C] [DecidableRel C.toSimpleGraph.Adj], (6 : ℝ) ≤ C.toSimpleGraph.averageDegree

/-- Definitional unfolding of `IsDenseComponent`. -/
lemma isDenseComponent_def [DecidableEq V] (H : UniformHypergraph 3 V)
    (C : (bowTieGraph H).ConnectedComponent) :
    IsDenseComponent H C =
      (∀ [Fintype C] [DecidableRel C.toSimpleGraph.Adj], (6 : ℝ) ≤ C.toSimpleGraph.averageDegree) :=
  by rfl

private lemma averageDegree_congr_inst {W : Type*} (G : SimpleGraph W)
    (hF1 hF2 : Fintype W) (hD1 hD2 : DecidableRel G.Adj) :
    @SimpleGraph.averageDegree W hF1 G hD1 = @SimpleGraph.averageDegree W hF2 G hD2 := by
  have hsub : hF1 = hF2 := Subsingleton.elim _ _
  have hsubD : hD1 = hD2 := Subsingleton.elim _ _
  subst hsub; subst hsubD; rfl

/-- Characterization of `IsDenseComponent` for any `Fintype` and `DecidableRel` instances. -/
lemma isDenseComponent_iff [DecidableEq V] {H : UniformHypergraph 3 V}
    (C : (bowTieGraph H).ConnectedComponent) [Fintype C] [DecidableRel C.toSimpleGraph.Adj] :
    IsDenseComponent H C ↔ (6 : ℝ) ≤ C.toSimpleGraph.averageDegree := by
  constructor
  · intro h
    exact h
  · intro h _ _
    rw [averageDegree_congr_inst C.toSimpleGraph _ _ _ _]
    exact h

/-- A connected component `C` of `B_H` is dense iff `3 * |C| ≤ e(C)`. -/
theorem isDenseComponent_iff_three_mul_card_le [DecidableEq V] {H : UniformHypergraph 3 V}
    (C : (bowTieGraph H).ConnectedComponent) [Fintype C] [DecidableRel C.toSimpleGraph.Adj] :
    IsDenseComponent H C ↔ 3 * Fintype.card C ≤ #C.toSimpleGraph.edgeFinset := by
  rw [isDenseComponent_iff, SimpleGraph.averageDegree_def]
  have hne : Nonempty C := C.nonempty_supp.to_subtype
  have hpos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hpos]
  constructor
  · intro h
    have : (3 * Fintype.card C : ℝ) ≤ (#C.toSimpleGraph.edgeFinset : ℝ) := by linarith
    exact_mod_cast this
  · intro h
    have : (3 * Fintype.card C : ℝ) ≤ (#C.toSimpleGraph.edgeFinset : ℝ) := by exact_mod_cast h
    linarith

end BowTieAndPrimal

end Papers.arxiv_2508_09841
