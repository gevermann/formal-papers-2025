module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hicham Saber, Tariq Alraqad, Akbar Ali,
   Abdulaziz M. Alanazi, Zahid Raza, "On a Conjecture Concerning the Complementary Second Zagreb
   Index", arXiv:2501.01295 (v1), https://arxiv.org/abs/2501.01295. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DegreeComplexity
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.TopologicalIndex.Degree

/-!
# Core Definitions, Split Joins, Conjecture Predicates, and Degree-Fiber Decomposition

Foundational definitions and structural lemmas (under standard Lean axioms) for the formalization
of H. Saber, T. Alraqad, A. Ali, A. M. Alanazi, and Z. Raza, *On a Conjecture Concerning the
Complementary Second Zagreb Index* (`arXiv:2501.01295v1`):

1. **Complementary second Zagreb index ($cM_2(G)$)**: real-valued `complementarySecondZagrebIndex`
   via `SimpleGraph.edgeDegreeSum` and natural-valued `complementarySecondZagrebIndexNat`,
   decidability independence, nonnegativity, `⊥`/`⊤`/regular evaluations, zero and connected-zero
   characterizations, graph-isomorphism invariance, and the twice-index neighborhood identity.
2. **Split join graph $K_k + \overline{K}_{n - k}$**: `splitCliqueIndepJoin`, vertex count,
   connectedness, summand vertex degrees, maximum and minimum degrees, degree finset, and exact
   real and natural $cM_2$ formulas.
3. **Maximum-degree vertex set $M(G)$ and connected $cM_2$-maximizers**: `maxDegreeVerts`,
   `IsConnectedCM2Maximizer`, polymorphic order-preserving maximization across finite vertex types,
   `Fin n` characterization, and existence of connected $cM_2$-maximizers.
4. **Furtula–Oz conjecture and optimal clique-order problem**: ceiling bound equivalence
   `natCast_lt_ceil_div_two_iff`, `FurtulaOzConjectureFor`, `FurtulaOzConjecture`,
   `IsFurtulaOzOptimalCliqueOrder` (with decidability and polynomial equivalence), and equivalences
   linking the conjecture and optimal clique-order problem.
5. **$\ell$-degreed graphs and degree-fiber decomposition**: `HasNumDegrees`, `IsBidegreed`,
   `IsTridegreed`, `degreeFiber`, `interFiberEdges`, `interFiberEdgeCount`, universal-degree fiber
   product identity, and the ordered degree-fiber expansion of $cM_2(G)$ with bidegreed and
   tridegreed specializations.

## Main declarations

- `Papers.arxiv_2501_01295.complementarySecondZagrebIndex`,
  `Papers.arxiv_2501_01295.complementarySecondZagrebIndexNat`
- `Papers.arxiv_2501_01295.splitCliqueIndepJoin`,
  `Papers.arxiv_2501_01295.card_verts_splitCliqueIndepJoin`,
  `Papers.arxiv_2501_01295.complementarySecondZagrebIndex_splitCliqueIndepJoin`
- `Papers.arxiv_2501_01295.maxDegreeVerts`,
  `Papers.arxiv_2501_01295.IsConnectedCM2Maximizer`,
  `Papers.arxiv_2501_01295.exists_isConnectedCM2Maximizer`
- `Papers.arxiv_2501_01295.natCast_lt_ceil_div_two_iff`,
  `Papers.arxiv_2501_01295.natCast_lt_ceil_div_two_iff_lt_div`,
  `Papers.arxiv_2501_01295.FurtulaOzConjectureFor`,
  `Papers.arxiv_2501_01295.FurtulaOzConjecture`,
  `Papers.arxiv_2501_01295.IsFurtulaOzOptimalCliqueOrder`
- `Papers.arxiv_2501_01295.HasNumDegrees`, `Papers.arxiv_2501_01295.IsBidegreed`,
  `Papers.arxiv_2501_01295.IsTridegreed`, `Papers.arxiv_2501_01295.degreeFiber`,
  `Papers.arxiv_2501_01295.interFiberEdges`, `Papers.arxiv_2501_01295.interFiberEdgeCount`,
  `Papers.arxiv_2501_01295.complementarySecondZagrebIndex_eq_sum_fin_interFiberEdgeCount`,
  `Papers.arxiv_2501_01295.complementarySecondZagrebIndex_eq_sum_range_interFiberEdgeCount`

## Source correspondence

- Section 1, CSZ index definition (lines 167–170): `complementarySecondZagrebIndex`,
  `complementarySecondZagrebIndexNat`, `cast_complementarySecondZagrebIndexNat`.
- Section 1, join $K_k + \overline{K}_{n-k}$ and Figure 1 (lines 172–185):
  `splitCliqueIndepJoin`, `card_verts_splitCliqueIndepJoin`,
  `complementarySecondZagrebIndex_splitCliqueIndepJoin`.
- Section 1, Conjecture 1 (lines 175–177): `natCast_lt_ceil_div_two_iff`,
  `natCast_lt_ceil_div_two_iff_lt_div`, `FurtulaOzConjectureFor`, `FurtulaOzConjecture`.
- Section 1, Problem 1 (lines 192–196): `IsFurtulaOzOptimalCliqueOrder`,
  `isConnectedCM2Maximizer_splitCliqueIndepJoin_iff`,
  `exists_maximizer_iso_splitCliqueIndepJoin_iff`.
- Section 2, maximum-degree set $M(G)$ and $n$-order connected maximizers (lines 206, 253–255):
  `maxDegreeVerts`, `IsConnectedCM2Maximizer`, `exists_isConnectedCM2Maximizer`.
- Section 2, $\ell$-degreed, bidegreed, and tridegreed graphs (lines 304–306):
  `HasNumDegrees`, `IsBidegreed`, `IsTridegreed`.
- Section 2, Eq. (6) (lines 402–406): `degreeFiber`, `interFiberEdges`,
  `interFiberEdgeCount`, `complementarySecondZagrebIndex_eq_sum_fin_interFiberEdgeCount`,
  `complementarySecondZagrebIndex_eq_sum_range_interFiberEdgeCount`,
  `complementarySecondZagrebIndex_eq_of_degreeFinset_pair`,
  `complementarySecondZagrebIndex_eq_of_degreeFinset_triple`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2501_01295

/-! ### 1. Complementary Second Zagreb Index ($cM_2(G)$) -/

section CSZIndex
variable {V W : Type*} [Fintype V]

/-- The **complementary second Zagreb index** (CSZ index) of a finite simple graph `G`,
defined as $cM_2(G) = \sum_{uv \in E(G)} |d_u(G)^2 - d_v(G)^2|$. -/
@[nolint defsWithUnderscore]
def complementarySecondZagrebIndex (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.edgeDegreeSum (fun x y ↦ |(x : ℝ) ^ 2 - (y : ℝ) ^ 2|) (fun _ _ ↦ abs_sub_comm _ _)

/-- Definitional unfolding of `complementarySecondZagrebIndex` via `SimpleGraph.edgeDegreeSum`. -/
theorem complementarySecondZagrebIndex_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    complementarySecondZagrebIndex G =
      G.edgeDegreeSum (fun x y ↦ |(x : ℝ) ^ 2 - (y : ℝ) ^ 2|) (fun _ _ ↦ abs_sub_comm _ _) := by
  rfl

/-- Explicit sum over `G.edgeFinset` for `complementarySecondZagrebIndex`. -/
theorem complementarySecondZagrebIndex_eq_sum_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    complementarySecondZagrebIndex G =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ |(G.degree u : ℝ) ^ 2 - (G.degree v : ℝ) ^ 2|,
        fun _ _ ↦ abs_sub_comm _ _⟩ e := by
  rw [complementarySecondZagrebIndex_def, G.edgeDegreeSum_def, G.edgeWeightSum_def]

/-- Natural-valued complementary second Zagreb index
$\sum_{uv \in E(G)} |d_u(G)^2 - d_v(G)^2| \in \mathbb{N}$. -/
@[nolint defsWithUnderscore]
def complementarySecondZagrebIndexNat (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ Int.natAbs ((G.degree u : ℤ) ^ 2 - (G.degree v : ℤ) ^ 2),
      fun _ _ ↦ by dsimp only; rw [← neg_sub, Int.natAbs_neg]⟩ e

/-- Definitional unfolding of `complementarySecondZagrebIndexNat`. -/
theorem complementarySecondZagrebIndexNat_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    complementarySecondZagrebIndexNat G =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ Int.natAbs ((G.degree u : ℤ) ^ 2 - (G.degree v : ℤ) ^ 2),
          fun _ _ ↦ by dsimp only; rw [← neg_sub, Int.natAbs_neg]⟩ e := by
  rfl

/-- Casting `complementarySecondZagrebIndexNat G` to `ℝ` recovers
`complementarySecondZagrebIndex G`. -/
@[simp, norm_cast]
theorem cast_complementarySecondZagrebIndexNat (G : SimpleGraph V) [DecidableRel G.Adj] :
    (complementarySecondZagrebIndexNat G : ℝ) = complementarySecondZagrebIndex G := by
  rw [complementarySecondZagrebIndexNat_def, complementarySecondZagrebIndex_eq_sum_edgeFinset,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
    change (((Int.natAbs ((G.degree u : ℤ) ^ 2 - (G.degree v : ℤ) ^ 2) : ℕ) : ℤ) : ℝ) =
      |(G.degree u : ℝ) ^ 2 - (G.degree v : ℝ) ^ 2|
    rw [Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl

/-- Every finite simple graph has a natural-number value of $cM_2(G)$. -/
theorem exists_nat_complementarySecondZagrebIndex (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ m : ℕ, complementarySecondZagrebIndex G = m :=
  ⟨complementarySecondZagrebIndexNat G, (cast_complementarySecondZagrebIndexNat G).symm⟩

/-- Independence of `complementarySecondZagrebIndex` from the `DecidableRel G.Adj` instance. -/
theorem complementarySecondZagrebIndex_congr_decidable (G : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel G.Adj) :
    @complementarySecondZagrebIndex V _ G inst₁ =
      @complementarySecondZagrebIndex V _ G inst₂ := by rw [Subsingleton.elim inst₁ inst₂]

/-- Independence of `complementarySecondZagrebIndexNat` from the `DecidableRel G.Adj` instance. -/
theorem complementarySecondZagrebIndexNat_congr_decidable (G : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel G.Adj) :
    @complementarySecondZagrebIndexNat V _ G inst₁ =
      @complementarySecondZagrebIndexNat V _ G inst₂ := by rw [Subsingleton.elim inst₁ inst₂]

/-- Order comparison of `complementarySecondZagrebIndex` via `complementarySecondZagrebIndexNat`. -/
theorem complementarySecondZagrebIndex_le_iff_nat_le [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    complementarySecondZagrebIndex G ≤ complementarySecondZagrebIndex H ↔
      complementarySecondZagrebIndexNat G ≤ complementarySecondZagrebIndexNat H := by
  rw [← cast_complementarySecondZagrebIndexNat G, ← cast_complementarySecondZagrebIndexNat H,
    Nat.cast_le]

/-- Strict comparison of `complementarySecondZagrebIndex` via `complementarySecondZagrebIndexNat`.
-/
theorem complementarySecondZagrebIndex_lt_iff_nat_lt [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    complementarySecondZagrebIndex G < complementarySecondZagrebIndex H ↔
      complementarySecondZagrebIndexNat G < complementarySecondZagrebIndexNat H := by
  rw [← cast_complementarySecondZagrebIndexNat G, ← cast_complementarySecondZagrebIndexNat H,
    Nat.cast_lt]

/-- The complementary second Zagreb index is nonnegative on every finite simple graph. -/
theorem complementarySecondZagrebIndex_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ complementarySecondZagrebIndex G :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ abs_nonneg _

/-- Any graph on a subsingleton vertex type has complementary second Zagreb index `0`. -/
theorem complementarySecondZagrebIndex_eq_zero_of_subsingleton [Subsingleton V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : complementarySecondZagrebIndex G = 0 :=
  G.edgeDegreeSum_eq_zero_of_subsingleton _ _

@[simp, grind =] theorem complementarySecondZagrebIndex_bot :
    complementarySecondZagrebIndex (⊥ : SimpleGraph V) = 0 := SimpleGraph.edgeDegreeSum_bot _ _

@[simp, grind =] theorem complementarySecondZagrebIndexNat_bot :
    complementarySecondZagrebIndexNat (⊥ : SimpleGraph V) = 0 := by
  apply Nat.cast_injective (R := ℝ); simp

/-- Every `d`-regular finite simple graph has complementary second Zagreb index `0`. -/
theorem complementarySecondZagrebIndex_eq_zero_of_isRegularOfDegree (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d) :
    complementarySecondZagrebIndex G = 0 := by
  rw [complementarySecondZagrebIndex_def, h.edgeDegreeSum_eq]; simp

/-- Every regular finite simple graph has complementary second Zagreb index `0`. -/
theorem complementarySecondZagrebIndex_eq_zero_of_isRegular (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.IsRegular) : complementarySecondZagrebIndex G = 0 := by
  rcases G.isRegular_iff.mp h with ⟨d, hd⟩
  exact complementarySecondZagrebIndex_eq_zero_of_isRegularOfDegree G hd

@[simp, grind =] theorem complementarySecondZagrebIndex_top [DecidableEq V] :
    complementarySecondZagrebIndex (⊤ : SimpleGraph V) = 0 :=
  complementarySecondZagrebIndex_eq_zero_of_isRegular _ SimpleGraph.isRegular_top

@[simp, grind =] theorem complementarySecondZagrebIndexNat_top [DecidableEq V] :
    complementarySecondZagrebIndexNat (⊤ : SimpleGraph V) = 0 := by
  apply Nat.cast_injective (R := ℝ); simp

/-- $cM_2(G) = 0$ if and only if adjacent vertices in `G` always have equal degree. -/
theorem complementarySecondZagrebIndex_eq_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    complementarySecondZagrebIndex G = 0 ↔ ∀ u v : V, G.Adj u v → G.degree u = G.degree v := by
  rw [complementarySecondZagrebIndex_eq_sum_edgeFinset,
    Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ by
      induction e using Sym2.ind with | _ _ _ => exact abs_nonneg _)]
  refine ⟨fun h u v huv ↦ ?_, fun h e he ↦ ?_⟩
  · have he := h s(u, v) (G.mem_edgeFinset.mpr huv)
    change |(G.degree u : ℝ) ^ 2 - (G.degree v : ℝ) ^ 2| = 0 at he
    have hnat : G.degree u ^ 2 = G.degree v ^ 2 := by
      exact_mod_cast sub_eq_zero.mp (abs_eq_zero.mp he)
    nlinarith
  · induction e using Sym2.ind with | _ u v =>
      change |(G.degree u : ℝ) ^ 2 - (G.degree v : ℝ) ^ 2| = 0
      rw [h u v (G.mem_edgeFinset.mp he), sub_self, abs_zero]

/-- A connected finite simple graph has $cM_2(G) = 0$ if and only if it is regular. -/
theorem connected_complementarySecondZagrebIndex_eq_zero_iff_isRegular (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) :
    complementarySecondZagrebIndex G = 0 ↔ G.IsRegular := by
  refine ⟨fun h0 ↦ ?_, complementarySecondZagrebIndex_eq_zero_of_isRegular G⟩
  have hadj := (complementarySecondZagrebIndex_eq_zero_iff G).mp h0
  obtain ⟨v₀⟩ := hconn.nonempty
  refine G.isRegular_iff.mpr ⟨G.degree v₀, fun v ↦ ?_⟩
  obtain ⟨p⟩ := hconn.preconnected v v₀
  induction p with
  | nil => rfl
  | @cons a b _ hab _ ih => exact (hadj a b hab).trans ih

/-- Graph isomorphisms preserve `complementarySecondZagrebIndex`. -/
theorem iso_complementarySecondZagrebIndex_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    complementarySecondZagrebIndex G = complementarySecondZagrebIndex H := e.edgeDegreeSum_eq _ _

/-- Graph isomorphisms preserve `complementarySecondZagrebIndexNat`. -/
theorem iso_complementarySecondZagrebIndexNat_eq [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    complementarySecondZagrebIndexNat G = complementarySecondZagrebIndexNat H := by
  apply Nat.cast_injective (R := ℝ); simpa using iso_complementarySecondZagrebIndex_eq e

private lemma two_mul_sum_edgeFinset_lift (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, w u v := by
  classical
  let S : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ G.Adj p.1 p.2
  have hS_right : ∑ p ∈ S, w p.1 p.2 = ∑ u : V, ∑ v ∈ G.neighborFinset u, w u v := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext v; simp [G.mem_neighborFinset]) fun _ _ ↦ rfl
  have hfib_sum : (∑ e ∈ G.edgeFinset, ∑ p ∈ S with s(p.1, p.2) = e, w p.1 p.2) =
      ∑ p ∈ S, w p.1 p.2 :=
    Finset.sum_fiberwise_of_maps_to
      (fun p hp ↦ G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2) _
  have hS_left : ∑ p ∈ S, w p.1 p.2 = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e := by
    rw [← hfib_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have hfib : S.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨_, h⟩ ↦ h, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
      have hne : (u, v) ≠ (v, u) := fun h ↦ G.ne_of_adj huv (Prod.mk.inj h).1
      rw [hfib, Finset.sum_pair hne, hw v u]; change w u v + w u v = 2 * w u v; ring
  exact hS_left.symm.trans hS_right

/-- Twice the complementary second Zagreb index equals the ordered adjacent-pair sum over all
vertex neighborhoods. -/
theorem two_mul_complementarySecondZagrebIndex_eq_sum_univ (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * complementarySecondZagrebIndex G =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, |(G.degree u : ℝ) ^ 2 - (G.degree v : ℝ) ^ 2| := by
  rw [complementarySecondZagrebIndex_eq_sum_edgeFinset]
  exact two_mul_sum_edgeFinset_lift G _ (fun _ _ ↦ abs_sub_comm _ _)

end CSZIndex

/-! ### 2. Split Join Graph $K_k + \overline{K}_{n - k}$ -/

section SplitJoin

/-- The split join graph $K_k + \overline{K}_{n - k}$ on `Fin k ⊕ Fin (n - k)`, formed as the
complete join of `⊤` on `Fin k` and `⊥` on `Fin (n - k)`. -/
@[expose, nolint defsWithUnderscore]
def splitCliqueIndepJoin (n k : ℕ) : SimpleGraph (Fin k ⊕ Fin (n - k)) :=
  (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))

/-- Definitional unfolding of `splitCliqueIndepJoin` as `(⊤ : SimpleGraph (Fin k)).join ⊥`. -/
theorem splitCliqueIndepJoin_def (n k : ℕ) :
    splitCliqueIndepJoin n k = (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))) := by
  rfl

/-- Decidability of adjacency in `splitCliqueIndepJoin n k`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelSplitCliqueIndepJoinAdj (n k : ℕ) :
    DecidableRel (splitCliqueIndepJoin n k).Adj :=
  SimpleGraph.instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin k)) (⊥ : SimpleGraph (Fin (n - k)))

@[simp, grind =] theorem splitCliqueIndepJoin_adj_inl {n k : ℕ} (i j : Fin k) :
    (splitCliqueIndepJoin n k).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := by
  rw [splitCliqueIndepJoin_def, SimpleGraph.join_adj_inl, SimpleGraph.top_adj]

@[simp] theorem splitCliqueIndepJoin_adj_inr {n k : ℕ} (i j : Fin (n - k)) :
    ¬ (splitCliqueIndepJoin n k).Adj (Sum.inr i) (Sum.inr j) := by
  rw [splitCliqueIndepJoin_def, SimpleGraph.join_adj_inr, SimpleGraph.bot_adj]; exact not_false

@[simp, grind .] theorem splitCliqueIndepJoin_adj_inl_inr {n k : ℕ} (i : Fin k)
    (j : Fin (n - k)) : (splitCliqueIndepJoin n k).Adj (Sum.inl i) (Sum.inr j) := by
  rw [splitCliqueIndepJoin_def]; exact SimpleGraph.join_adj_inl_inr i j

@[simp, grind .] theorem splitCliqueIndepJoin_adj_inr_inl {n k : ℕ} (j : Fin (n - k))
    (i : Fin k) : (splitCliqueIndepJoin n k).Adj (Sum.inr j) (Sum.inl i) := by
  rw [splitCliqueIndepJoin_def]; exact SimpleGraph.join_adj_inr_inl j i

/-- For `k ≤ n`, `splitCliqueIndepJoin n k` has order `n`. -/
theorem card_verts_splitCliqueIndepJoin {n k : ℕ} (hk : k ≤ n) :
    Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
  simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-- Whenever `1 ≤ k`, `splitCliqueIndepJoin n k` is connected. -/
theorem connected_splitCliqueIndepJoin {n k : ℕ} (hk : 1 ≤ k) :
    (splitCliqueIndepJoin n k).Connected := by
  let u₀ : Fin k ⊕ Fin (n - k) := Sum.inl ⟨0, hk⟩
  have : Nonempty (Fin k ⊕ Fin (n - k)) := ⟨u₀⟩
  have hreach : ∀ x : Fin k ⊕ Fin (n - k), (splitCliqueIndepJoin n k).Reachable u₀ x := by
    rintro (i | j)
    · by_cases hi : (⟨0, hk⟩ : Fin k) = i
      · rw [← hi]
      · exact SimpleGraph.Adj.reachable ((splitCliqueIndepJoin_adj_inl _ _).mpr hi)
    · exact SimpleGraph.Adj.reachable (splitCliqueIndepJoin_adj_inl_inr _ j)
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

private lemma neighborFinset_splitCliqueIndepJoin_inl {n k : ℕ} (i : Fin k) :
    (splitCliqueIndepJoin n k).neighborFinset (Sum.inl i) =
      ((Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  ext (x | y) <;> simp [SimpleGraph.mem_neighborFinset, eq_comm]

private lemma disjoint_map_inl_inr {α β : Type*} (s : Finset α) (t : Finset β) :
    Disjoint (s.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (α ⊕ β))
      (t.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  rw [Finset.disjoint_left]; intro x h₁ h₂
  rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
  rcases Finset.mem_map.mp h₂ with ⟨_, _, hb⟩
  exact Sum.inl_ne_inr hb.symm

/-- Every clique vertex `Sum.inl i` in `splitCliqueIndepJoin n k` (`k ≤ n`) has degree `n - 1`. -/
theorem degree_splitCliqueIndepJoin_inl {n k : ℕ} (hk : k ≤ n) (i : Fin k) :
    (splitCliqueIndepJoin n k).degree (Sum.inl i) = n - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_splitCliqueIndepJoin_inl,
    Finset.card_union_of_disjoint (disjoint_map_inl_inr _ _), Finset.card_map, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Finset.card_fin]
  have := i.pos; omega

/-- Every independent-set vertex `Sum.inr j` in `splitCliqueIndepJoin n k` has degree `k`. -/
@[simp] theorem degree_splitCliqueIndepJoin_inr (n k : ℕ) (j : Fin (n - k)) :
    (splitCliqueIndepJoin n k).degree (Sum.inr j) = k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (splitCliqueIndepJoin n k).neighborFinset (Sum.inr j) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (x | y) <;> simp [SimpleGraph.mem_neighborFinset]
  rw [hset, Finset.card_map, Finset.card_fin]

/-- For `1 ≤ k` and `k ≤ n`, the maximum degree of `splitCliqueIndepJoin n k` is `n - 1`. -/
theorem maxDegree_splitCliqueIndepJoin {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (splitCliqueIndepJoin n k).maxDegree = n - 1 := by
  let G := splitCliqueIndepJoin n k
  apply le_antisymm
  · apply G.maxDegree_le_of_forall_degree_le
    rintro (i | j)
    · rw [degree_splitCliqueIndepJoin_inl hkn i]
    · rw [degree_splitCliqueIndepJoin_inr]; have := j.pos; omega
  · exact (degree_splitCliqueIndepJoin_inl hkn ⟨0, hk⟩) ▸ G.degree_le_maxDegree (Sum.inl ⟨0, hk⟩)

/-- For `k + 1 ≤ n`, the minimum degree of `splitCliqueIndepJoin n k` is `k`. -/
theorem minDegree_splitCliqueIndepJoin {n k : ℕ} (hkn : k + 1 ≤ n) :
    (splitCliqueIndepJoin n k).minDegree = k := by
  let G := splitCliqueIndepJoin n k
  let j₀ : Fin (n - k) := ⟨0, by omega⟩
  have : Nonempty (Fin k ⊕ Fin (n - k)) := ⟨Sum.inr j₀⟩
  apply le_antisymm
  · exact (G.minDegree_le_degree (Sum.inr j₀)).trans_eq (degree_splitCliqueIndepJoin_inr n k j₀)
  · apply G.le_minDegree_of_forall_le_degree
    rintro (i | j)
    · have hkn' : k ≤ n := by omega
      rw [degree_splitCliqueIndepJoin_inl hkn' i]; omega
    · rw [degree_splitCliqueIndepJoin_inr]

/-- For `1 ≤ k` and `k + 1 ≤ n`, `(splitCliqueIndepJoin n k).degreeFinset = {k, n - 1}`. -/
theorem degreeFinset_splitCliqueIndepJoin {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    (splitCliqueIndepJoin n k).degreeFinset = {k, n - 1} := by
  have hkn' : k ≤ n := by omega
  ext d
  simp only [SimpleGraph.mem_degreeFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun hd ↦ ?_⟩
  · rintro ⟨i | j, rfl⟩
    · exact Or.inr (degree_splitCliqueIndepJoin_inl hkn' i)
    · exact Or.inl (degree_splitCliqueIndepJoin_inr n k j)
  · rcases hd with hdk | hdn
    · exact ⟨Sum.inr ⟨0, by omega⟩, (degree_splitCliqueIndepJoin_inr n k _).trans hdk.symm⟩
    · exact ⟨Sum.inl ⟨0, hk⟩, (degree_splitCliqueIndepJoin_inl hkn' ⟨0, hk⟩).trans hdn.symm⟩

/-- Exact formula for $cM_2(K_k + \overline{K}_{n - k})$ in terms of natural-number casts for
all `k ≤ n`. -/
theorem complementarySecondZagrebIndex_splitCliqueIndepJoin {n k : ℕ} (hkn : k ≤ n) :
    complementarySecondZagrebIndex (splitCliqueIndepJoin n k) =
      (k : ℝ) * ((n - k : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) := by
  let G := splitCliqueIndepJoin n k
  have htwo := two_mul_complementarySecondZagrebIndex_eq_sum_univ G
  rw [Fintype.sum_sum_type] at htwo
  have hleft : ∑ i : Fin k, ∑ v ∈ G.neighborFinset (Sum.inl i),
      |(G.degree (Sum.inl i) : ℝ) ^ 2 - (G.degree v : ℝ) ^ 2| =
      (k : ℝ) * ((n - k : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) := by
    have hin : ∀ i : Fin k, ∑ v ∈ G.neighborFinset (Sum.inl i),
        |(G.degree (Sum.inl i) : ℝ) ^ 2 - (G.degree v : ℝ) ^ 2| =
        ((n - k : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) := fun i ↦ by
      rw [neighborFinset_splitCliqueIndepJoin_inl, Finset.sum_union (disjoint_map_inl_inr _ _),
        Finset.sum_map, Finset.sum_map]
      dsimp only [Function.Embedding.coeFn_mk]
      have hzero : ∑ x ∈ Finset.univ.erase i,
          |(G.degree (Sum.inl i) : ℝ) ^ 2 - (G.degree (Sum.inl x) : ℝ) ^ 2| = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          rw [degree_splitCliqueIndepJoin_inl hkn i, degree_splitCliqueIndepJoin_inl hkn x,
            sub_self, abs_zero]
      have hcongr : ∀ y : Fin (n - k),
          |(G.degree (Sum.inl i) : ℝ) ^ 2 - (G.degree (Sum.inr y) : ℝ) ^ 2| =
            ((n - 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2 := fun y ↦ by
        rw [degree_splitCliqueIndepJoin_inl hkn i, degree_splitCliqueIndepJoin_inr]
        have hy : k ≤ n - 1 := by have := y.pos; omega
        exact abs_of_nonneg (sub_nonneg.mpr
          (pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hy) 2))
      rw [hzero, zero_add, Finset.sum_congr rfl (fun y _ ↦ hcongr y), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun i _ ↦ hin i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hright : ∑ j : Fin (n - k), ∑ v ∈ G.neighborFinset (Sum.inr j),
      |(G.degree (Sum.inr j) : ℝ) ^ 2 - (G.degree v : ℝ) ^ 2| =
      (k : ℝ) * ((n - k : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) := by
    have hin : ∀ j : Fin (n - k), ∑ v ∈ G.neighborFinset (Sum.inr j),
        |(G.degree (Sum.inr j) : ℝ) ^ 2 - (G.degree v : ℝ) ^ 2| =
        (k : ℝ) * (((n - 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) := fun j ↦ by
      have hset : G.neighborFinset (Sum.inr j) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext (x | y) <;> simp [G, SimpleGraph.mem_neighborFinset]
      rw [hset, Finset.sum_map]; dsimp only [Function.Embedding.coeFn_mk]
      have hcongr : ∀ i : Fin k,
          |(G.degree (Sum.inr j) : ℝ) ^ 2 - (G.degree (Sum.inl i) : ℝ) ^ 2| =
            ((n - 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2 := fun i ↦ by
        rw [abs_sub_comm, degree_splitCliqueIndepJoin_inl hkn i, degree_splitCliqueIndepJoin_inr]
        have hj : k ≤ n - 1 := by have := j.pos; omega
        exact abs_of_nonneg (sub_nonneg.mpr
          (pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hj) 2))
      rw [Finset.sum_congr rfl (fun i _ ↦ hcongr i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun j _ ↦ hin j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hleft, hright] at htwo; linarith

/-- Real-polynomial formula $cM_2(K_k + \overline{K}_{n - k}) = k(n - k)((n - 1)^2 - k^2)$
for `k ≤ n`. -/
theorem complementarySecondZagrebIndex_splitCliqueIndepJoin_real {n k : ℕ} (hkn : k ≤ n) :
    complementarySecondZagrebIndex (splitCliqueIndepJoin n k) =
      (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (((n : ℝ) - 1) ^ 2 - (k : ℝ) ^ 2) := by
  rw [complementarySecondZagrebIndex_splitCliqueIndepJoin hkn]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hn1 : 1 ≤ n := by omega
    rw [Nat.cast_sub hkn, Nat.cast_sub hn1, Nat.cast_one]

/-- Exact natural-number formula $cM_2(K_k + \overline{K}_{n - k}) = k(n - k)((n - 1)^2 - k^2)$
in `ℕ` for `k ≤ n`. -/
theorem complementarySecondZagrebIndexNat_splitCliqueIndepJoin {n k : ℕ} (hkn : k ≤ n) :
    complementarySecondZagrebIndexNat (splitCliqueIndepJoin n k) =
      k * (n - k) * ((n - 1) ^ 2 - k ^ 2) := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · have h0 := complementarySecondZagrebIndex_splitCliqueIndepJoin (le_refl k)
    rw [← cast_complementarySecondZagrebIndexNat] at h0
    simp only [tsub_self, Nat.cast_zero, mul_zero, zero_mul, Nat.cast_eq_zero] at h0; simp [h0]
  · have hsq : k ^ 2 ≤ (n - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    apply Nat.cast_injective (R := ℝ)
    rw [cast_complementarySecondZagrebIndexNat,
      complementarySecondZagrebIndex_splitCliqueIndepJoin hkn]
    push_cast [hsq]; rfl

end SplitJoin

/-! ### 3. Maximum-Degree Vertex Set $M(G)$ and Connected Order-$n$ $cM_2$-Maximizers -/

section Maximizers
variable {V W : Type*} [Fintype V]

/-- The finset $M(G)$ of vertices of `G` attaining the maximum degree $\Delta(G)$. -/
@[nolint defsWithUnderscore]
def maxDegreeVerts (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun u ↦ G.degree u = G.maxDegree

/-- Definitional unfolding of `maxDegreeVerts`. -/
theorem maxDegreeVerts_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxDegreeVerts G = Finset.univ.filter fun u ↦ G.degree u = G.maxDegree := by rfl

/-- Independence of `maxDegreeVerts` from the `DecidableRel G.Adj` instance. -/
theorem maxDegreeVerts_congr_decidable (G : SimpleGraph V) (inst₁ inst₂ : DecidableRel G.Adj) :
    @maxDegreeVerts V _ G inst₁ = @maxDegreeVerts V _ G inst₂ := by
  rw [Subsingleton.elim inst₁ inst₂]

@[simp, grind =] theorem mem_maxDegreeVerts_iff (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    u ∈ maxDegreeVerts G ↔ G.degree u = G.maxDegree := by simp [maxDegreeVerts_def]

/-- On a nonempty finite vertex type, `maxDegreeVerts G` is nonempty. -/
theorem maxDegreeVerts_nonempty [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (maxDegreeVerts G).Nonempty := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  exact ⟨v, (mem_maxDegreeVerts_iff G v).mpr hv.symm⟩

/-- On a nonempty finite vertex type, `1 ≤ #(maxDegreeVerts G)`. -/
theorem one_le_card_maxDegreeVerts [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    1 ≤ #(maxDegreeVerts G) := Finset.Nonempty.card_pos (maxDegreeVerts_nonempty G)

/-- The number of maximum-degree vertices of `G` is at most `Fintype.card V`. -/
theorem card_maxDegreeVerts_le_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(maxDegreeVerts G) ≤ Fintype.card V := Finset.card_filter_le _ _

private lemma iso_maxDegree_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) : G.maxDegree = H.maxDegree := by
  cases isEmpty_or_nonempty V
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    simp
  · apply le_antisymm
    · apply G.maxDegree_le_of_forall_degree_le
      intro v; rw [← e.degree_eq v]; exact H.degree_le_maxDegree (e v)
    · apply H.maxDegree_le_of_forall_degree_le
      intro w
      have hw : H.degree w = G.degree (e.symm w) := by
        rw [← e.degree_eq (e.symm w), e.apply_symm_apply]
      rw [hw]; exact G.degree_le_maxDegree (e.symm w)

/-- Graph isomorphisms map `maxDegreeVerts G` bijectively onto `maxDegreeVerts H`. -/
theorem iso_map_maxDegreeVerts [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (maxDegreeVerts G).map e.toEquiv.toEmbedding = maxDegreeVerts H := by
  ext w
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_maxDegreeVerts_iff]
  refine ⟨?_, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
  · rintro ⟨v, hv, rfl⟩
    change H.degree (e v) = H.maxDegree
    rw [e.degree_eq v, hv, iso_maxDegree_eq e]
  · rw [← e.degree_eq (e.symm w), e.apply_symm_apply, hw, iso_maxDegree_eq e]

/-- Graph isomorphisms preserve the cardinality `|M(G)|` of `maxDegreeVerts`. -/
theorem iso_card_maxDegreeVerts_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    #(maxDegreeVerts G) = #(maxDegreeVerts H) := by
  rw [← iso_map_maxDegreeVerts e, Finset.card_map]

/-- For `1 ≤ k` and `k + 2 ≤ n`, `maxDegreeVerts (splitCliqueIndepJoin n k)` is the clique summand.
-/
theorem maxDegreeVerts_splitCliqueIndepJoin {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    maxDegreeVerts (splitCliqueIndepJoin n k) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
  have hkn' : k ≤ n := by omega
  ext (i | j)
  · simp [mem_maxDegreeVerts_iff, degree_splitCliqueIndepJoin_inl hkn',
      maxDegree_splitCliqueIndepJoin hk hkn']
  · simp only [mem_maxDegreeVerts_iff, degree_splitCliqueIndepJoin_inr,
      maxDegree_splitCliqueIndepJoin hk hkn', Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false]
    omega

/-- For `1 ≤ k` and `k + 2 ≤ n`, `#(maxDegreeVerts (splitCliqueIndepJoin n k)) = k`. -/
theorem card_maxDegreeVerts_splitCliqueIndepJoin {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    #(maxDegreeVerts (splitCliqueIndepJoin n k)) = k := by
  rw [maxDegreeVerts_splitCliqueIndepJoin hk hkn, Finset.card_map, Finset.card_fin]

/-- Two split joins in the bidegreed range `1 ≤ kᵢ` and `kᵢ + 2 ≤ n` are isomorphic only if
`k₁ = k₂`. -/
theorem eq_of_splitCliqueIndepJoin_iso {n k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hkn₁ : k₁ + 2 ≤ n)
    (hk₂ : 1 ≤ k₂) (hkn₂ : k₂ + 2 ≤ n)
    (e : splitCliqueIndepJoin n k₁ ≃g splitCliqueIndepJoin n k₂) : k₁ = k₂ := by
  have hcard := iso_card_maxDegreeVerts_eq e
  rwa [card_maxDegreeVerts_splitCliqueIndepJoin hk₁ hkn₁,
    card_maxDegreeVerts_splitCliqueIndepJoin hk₂ hkn₂] at hcard

/-- A finite simple graph `G` on `V` is a **connected $cM_2$-maximizer** if `G` is connected and
$cM_2(H) \le cM_2(G)$ for every connected graph `H` on `V`. -/
@[nolint defsWithUnderscore]
def IsConnectedCM2Maximizer (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
    H.Connected → complementarySecondZagrebIndex H ≤ complementarySecondZagrebIndex G

/-- Definitional unfolding of `IsConnectedCM2Maximizer`. -/
theorem isConnectedCM2Maximizer_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsConnectedCM2Maximizer G =
      (G.Connected ∧ ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
        H.Connected → complementarySecondZagrebIndex H ≤ complementarySecondZagrebIndex G) := by
  rfl

@[grind =] theorem isConnectedCM2Maximizer_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsConnectedCM2Maximizer G ↔
      G.Connected ∧ ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
        H.Connected → complementarySecondZagrebIndex H ≤ complementarySecondZagrebIndex G :=
  Iff.rfl

/-- Independence of `IsConnectedCM2Maximizer` from the `DecidableRel G.Adj` instance. -/
theorem isConnectedCM2Maximizer_congr_decidable (G : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel G.Adj) :
    @IsConnectedCM2Maximizer V _ G inst₁ ↔ @IsConnectedCM2Maximizer V _ G inst₂ := by
  rw [Subsingleton.elim inst₁ inst₂]

/-- Every connected $cM_2$-maximizer is connected. -/
theorem IsConnectedCM2Maximizer.connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConnectedCM2Maximizer G) : G.Connected := hG.1

/-- Every connected graph `H` on `V` has $cM_2(H) \le cM_2(G)$ when `G` is a maximizer on `V`. -/
theorem IsConnectedCM2Maximizer.le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConnectedCM2Maximizer G) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : H.Connected) :
    complementarySecondZagrebIndex H ≤ complementarySecondZagrebIndex G := hG.2 H hH

/-- Natural-valued optimality inequality for a connected $cM_2$-maximizer `G`. -/
theorem IsConnectedCM2Maximizer.nat_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConnectedCM2Maximizer G) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : H.Connected) :
    complementarySecondZagrebIndexNat H ≤ complementarySecondZagrebIndexNat G :=
  (complementarySecondZagrebIndex_le_iff_nat_le H G).mp (hG.le H hH)

private lemma iso_connected_iff {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) : G.Connected ↔ H.Connected := by
  refine ⟨fun hG ↦ ?_, fun hH ↦ ?_⟩
  · have : Nonempty β := hG.nonempty.map e
    exact ⟨fun x y ↦ let ⟨p⟩ := hG.preconnected (e.symm x) (e.symm y)
      ⟨(p.map e.toHom).copy (e.apply_symm_apply x) (e.apply_symm_apply y)⟩⟩
  · have : Nonempty α := hH.nonempty.map e.symm
    exact ⟨fun x y ↦ let ⟨p⟩ := hH.preconnected (e x) (e y)
      ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply x) (e.symm_apply_apply y)⟩⟩

/-- Polymorphic optimality: a connected $cM_2$-maximizer `G` on `V` dominates every connected
graph `H` on any finite vertex type `W` with `Fintype.card W = Fintype.card V`. -/
theorem IsConnectedCM2Maximizer.le_of_card_eq [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConnectedCM2Maximizer G) (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = Fintype.card V) (hH : H.Connected) :
    complementarySecondZagrebIndex H ≤ complementarySecondZagrebIndex G := by
  classical
  let eqv : V ≃ W := Fintype.equivOfCardEq hcard.symm
  let f : H.comap eqv ≃g H := ⟨eqv, Iff.rfl⟩
  exact (iso_complementarySecondZagrebIndex_eq f).symm.trans_le
    (hG.le _ ((iso_connected_iff f).mpr hH))

/-- Graph isomorphisms preserve and reflect `IsConnectedCM2Maximizer`. -/
theorem iso_isConnectedCM2Maximizer_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsConnectedCM2Maximizer G ↔ IsConnectedCM2Maximizer H := by
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e.toEquiv.symm
  refine ⟨fun hG ↦ ⟨(iso_connected_iff e).mp hG.connected, fun K _ hK ↦ ?_⟩,
    fun hH ↦ ⟨(iso_connected_iff e).mpr hH.connected, fun K _ hK ↦ ?_⟩⟩
  · rw [← iso_complementarySecondZagrebIndex_eq e]; exact hG.le_of_card_eq K hcard hK
  · rw [iso_complementarySecondZagrebIndex_eq e]; exact hH.le_of_card_eq K hcard.symm hK

/-- Equivalence between `IsConnectedCM2Maximizer G` on `V` (`|V| = n`) and maximality over
connected graphs on `Fin n`. -/
theorem isConnectedCM2Maximizer_iff_fin (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (hn : Fintype.card V = n) :
    IsConnectedCM2Maximizer G ↔
      G.Connected ∧ ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.Connected → complementarySecondZagrebIndex H ≤ complementarySecondZagrebIndex G := by
  refine ⟨fun hG ↦ ⟨hG.connected, fun H _ hH ↦
    hG.le_of_card_eq H ((Fintype.card_fin n).trans hn.symm) hH⟩, fun ⟨hconn, hle⟩ ↦ ⟨hconn, ?_⟩⟩
  intro H _ hH; classical
  let eqv : Fin n ≃ V := (Fintype.equivFinOfCardEq hn).symm
  let f : H.comap eqv ≃g H := ⟨eqv, Iff.rfl⟩
  rw [← iso_complementarySecondZagrebIndex_eq f]; exact hle _ ((iso_connected_iff f).mpr hH)

end Maximizers

/-- Every nonempty finite vertex type `V` admits a connected $cM_2$-maximizer. -/
theorem exists_isConnectedCM2Maximizer_of_nonempty (V : Type*) [Fintype V] [Nonempty V] :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj), IsConnectedCM2Maximizer G := by
  classical
  let S : Finset (SimpleGraph V) := Finset.univ.filter fun G ↦ G.Connected
  have htop : (⊤ : SimpleGraph V).Connected := ⟨fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; exact SimpleGraph.Reachable.refl x
    · exact SimpleGraph.Adj.reachable ((SimpleGraph.top_adj x y).mpr hxy)⟩
  have hS : S.Nonempty := ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop⟩⟩
  obtain ⟨G, hGS, hmax⟩ := Finset.exists_max_image S (fun G ↦ complementarySecondZagrebIndex G) hS
  refine ⟨G, inferInstance, (Finset.mem_filter.mp hGS).2, fun H instH hH ↦ ?_⟩
  rw [complementarySecondZagrebIndex_congr_decidable H instH (Classical.decRel H.Adj)]
  exact hmax H (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩)

/-- For every `n ≥ 1`, there exists a connected $cM_2$-maximizer on `Fin n`. -/
theorem exists_isConnectedCM2Maximizer (n : ℕ) (hn : 1 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), IsConnectedCM2Maximizer G := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact exists_isConnectedCM2Maximizer_of_nonempty (Fin n)

/-! ### 4. Furtula–Oz Conjecture and Optimal Clique-Order Problem -/

section ConjectureAndProblem

/-- For natural numbers `k` and `n`, `(k : ℤ) < ⌈(n : ℝ) / 2⌉` holds iff `2 * k < n`. -/
@[simp] theorem natCast_lt_ceil_div_two_iff {k n : ℕ} :
    ((k : ℤ) < ⌈(n : ℝ) / 2⌉) ↔ 2 * k < n := by
  rw [Int.lt_ceil]; push_cast
  refine ⟨fun h ↦ by exact_mod_cast (by linarith : 2 * (k : ℝ) < (n : ℝ)), fun h ↦ ?_⟩
  have h' : 2 * (k : ℝ) < (n : ℝ) := by exact_mod_cast h
  linarith

/-- Equivalence between `(k : ℤ) < ⌈(n : ℝ) / 2⌉` and `k < (n + 1) / 2`. -/
theorem natCast_lt_ceil_div_two_iff_lt_div {k n : ℕ} :
    ((k : ℤ) < ⌈(n : ℝ) / 2⌉) ↔ k < (n + 1) / 2 := by rw [natCast_lt_ceil_div_two_iff]; omega

/-- The **Furtula–Oz conjecture at order `n`**: every connected $cM_2$-maximizer of order `n` is
isomorphic to $K_k + \overline{K}_{n - k}$ for some `k` with $k < \lceil n / 2 \rceil$. -/
@[nolint defsWithUnderscore]
def FurtulaOzConjectureFor (n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → IsConnectedCM2Maximizer G →
      ∃ k : ℕ, (k : ℤ) < ⌈(n : ℝ) / 2⌉ ∧ Nonempty (G ≃g splitCliqueIndepJoin n k)

/-- Definitional unfolding of `FurtulaOzConjectureFor`. -/
theorem furtulaOzConjectureFor_def (n : ℕ) :
    FurtulaOzConjectureFor n =
      (∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n → IsConnectedCM2Maximizer G →
          ∃ k : ℕ, (k : ℤ) < ⌈(n : ℝ) / 2⌉ ∧ Nonempty (G ≃g splitCliqueIndepJoin n k)) := by
  rfl

/-- Equivalence between `FurtulaOzConjectureFor n` and its `SimpleGraph (Fin n)` specialization. -/
theorem furtulaOzConjectureFor_iff_fin (n : ℕ) :
    FurtulaOzConjectureFor n ↔
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsConnectedCM2Maximizer G →
        ∃ k : ℕ, (k : ℤ) < ⌈(n : ℝ) / 2⌉ ∧ Nonempty (G ≃g splitCliqueIndepJoin n k) := by
  refine ⟨fun h G _ hG ↦ h G (Fintype.card_fin n) hG, fun h {V} _ G _ hcard hG ↦ ?_⟩
  classical
  let eqv : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let f : G.comap eqv ≃g G := ⟨eqv, Iff.rfl⟩
  obtain ⟨k, hk, ⟨g⟩⟩ := h (G.comap eqv) ((iso_isConnectedCM2Maximizer_iff f).mpr hG)
  exact ⟨k, hk, ⟨f.symm.trans g⟩⟩

/-- The **Furtula–Oz conjecture** (Furtula and Oz, *MATCH Commun. Math. Comput. Chem.* 93 (2025),
247–263): for every $n \ge 5$, `FurtulaOzConjectureFor n` holds. -/
@[nolint defsWithUnderscore]
def FurtulaOzConjecture : Prop := ∀ n : ℕ, 5 ≤ n → FurtulaOzConjectureFor n

/-- Definitional unfolding of `FurtulaOzConjecture`. -/
theorem furtulaOzConjecture_def :
    FurtulaOzConjecture = ∀ n : ℕ, 5 ≤ n → FurtulaOzConjectureFor n := by rfl

@[grind =] theorem furtulaOzConjecture_iff :
    FurtulaOzConjecture ↔ ∀ n : ℕ, 5 ≤ n → FurtulaOzConjectureFor n := Iff.rfl

/-- Equivalence between `FurtulaOzConjecture` and its `SimpleGraph (Fin n)` formulation. -/
theorem furtulaOzConjecture_iff_fin :
    FurtulaOzConjecture ↔
      ∀ n : ℕ, 5 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        IsConnectedCM2Maximizer G →
          ∃ k : ℕ, (k : ℤ) < ⌈(n : ℝ) / 2⌉ ∧ Nonempty (G ≃g splitCliqueIndepJoin n k) := by
  simp only [furtulaOzConjecture_iff, furtulaOzConjectureFor_iff_fin]

/-- Optimality predicate for the clique order `k` in $K_k + \overline{K}_{n - k}$ as a function of
`n`: `1 ≤ k ≤ n - 1` and `splitCliqueIndepJoin n k` maximizes $cM_2$ over `1 ≤ j ≤ n - 1`. -/
@[nolint defsWithUnderscore]
def IsFurtulaOzOptimalCliqueOrder (n k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n - 1 ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
      complementarySecondZagrebIndex (splitCliqueIndepJoin n j) ≤
        complementarySecondZagrebIndex (splitCliqueIndepJoin n k)

/-- Definitional unfolding of `IsFurtulaOzOptimalCliqueOrder`. -/
theorem isFurtulaOzOptimalCliqueOrder_def (n k : ℕ) :
    IsFurtulaOzOptimalCliqueOrder n k =
      (1 ≤ k ∧ k ≤ n - 1 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
        complementarySecondZagrebIndex (splitCliqueIndepJoin n j) ≤
          complementarySecondZagrebIndex (splitCliqueIndepJoin n k)) := by rfl

/-- Polynomial natural-number characterization of `IsFurtulaOzOptimalCliqueOrder n k`. -/
theorem isFurtulaOzOptimalCliqueOrder_iff_poly {n k : ℕ} :
    IsFurtulaOzOptimalCliqueOrder n k ↔
      1 ≤ k ∧ k ≤ n - 1 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
        j * (n - j) * ((n - 1) ^ 2 - j ^ 2) ≤ k * (n - k) * ((n - 1) ^ 2 - k ^ 2) := by
  rw [isFurtulaOzOptimalCliqueOrder_def]
  refine and_congr_right fun hk1 ↦ and_congr_right fun hk2 ↦ ?_
  have hkn : k ≤ n := by omega
  refine forall_congr' fun j ↦ imp_congr_right fun hj1 ↦ imp_congr_right fun hj2 ↦ ?_
  have hjn : j ≤ n := by omega
  rw [complementarySecondZagrebIndex_le_iff_nat_le,
    complementarySecondZagrebIndexNat_splitCliqueIndepJoin hjn,
    complementarySecondZagrebIndexNat_splitCliqueIndepJoin hkn]

/-- Decidability of `IsFurtulaOzOptimalCliqueOrder n k` via `Finset.Icc 1 (n - 1)`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsFurtulaOzOptimalCliqueOrder (n k : ℕ) :
    Decidable (IsFurtulaOzOptimalCliqueOrder n k) :=
  decidable_of_iff
    (1 ≤ k ∧ k ≤ n - 1 ∧ ∀ j ∈ Finset.Icc 1 (n - 1),
      j * (n - j) * ((n - 1) ^ 2 - j ^ 2) ≤ k * (n - k) * ((n - 1) ^ 2 - k ^ 2))
    (by rw [isFurtulaOzOptimalCliqueOrder_iff_poly]; simp only [Finset.mem_Icc, and_imp])

/-- For `n ≥ 3`, whenever a connected $cM_2$-maximizer `G` of order `n` is isomorphic to
`splitCliqueIndepJoin n k`, `IsFurtulaOzOptimalCliqueOrder n k` and `k + 2 ≤ n` hold. -/
theorem isFurtulaOzOptimalCliqueOrder_of_maximizer_iso {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ} (hn : 3 ≤ n)
    (hcard : Fintype.card V = n) (hG : IsConnectedCM2Maximizer G)
    (e : G ≃g splitCliqueIndepJoin n k) :
    IsFurtulaOzOptimalCliqueOrder n k ∧ k + 2 ≤ n := by
  have hkn : k ≤ n := by
    have hc := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_sum, Fintype.card_fin] at hc; omega
  have hpos1 : 0 < complementarySecondZagrebIndexNat (splitCliqueIndepJoin n 1) := by
    have hn1 : 1 ≤ n := by omega
    rw [complementarySecondZagrebIndexNat_splitCliqueIndepJoin hn1]
    have h2 : 2 ≤ n - 1 := by omega
    have hsq : 1 < (n - 1) ^ 2 := by nlinarith
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hle1 : complementarySecondZagrebIndex (splitCliqueIndepJoin n 1) ≤
      complementarySecondZagrebIndex (splitCliqueIndepJoin n k) := by
    rw [← iso_complementarySecondZagrebIndex_eq e]
    exact hG.le_of_card_eq (splitCliqueIndepJoin n 1)
      ((card_verts_splitCliqueIndepJoin (by omega)).trans hcard.symm)
      (connected_splitCliqueIndepJoin (le_refl 1))
  have hposk : 0 < complementarySecondZagrebIndexNat (splitCliqueIndepJoin n k) :=
    lt_of_lt_of_le hpos1 ((complementarySecondZagrebIndex_le_iff_nat_le _ _).mp hle1)
  rw [complementarySecondZagrebIndexNat_splitCliqueIndepJoin hkn] at hposk
  have hk1 : 1 ≤ k := by
    by_contra hk0; have hk0' : k = 0 := by omega
    subst hk0'; simp at hposk
  have hk2 : k + 2 ≤ n := by
    by_contra hbig
    rcases (by omega : k = n - 1 ∨ k = n) with rfl | rfl <;> simp at hposk
  refine ⟨⟨hk1, by omega, fun j hj1 hj2 ↦ ?_⟩, hk2⟩
  rw [← iso_complementarySecondZagrebIndex_eq e]
  exact hG.le_of_card_eq (splitCliqueIndepJoin n j)
    ((card_verts_splitCliqueIndepJoin (by omega)).trans hcard.symm)
    (connected_splitCliqueIndepJoin hj1)

/-- Assuming `FurtulaOzConjectureFor n` (`5 ≤ n`), `splitCliqueIndepJoin n k` (`k ≤ n`) is a
connected $cM_2$-maximizer if and only if `IsFurtulaOzOptimalCliqueOrder n k`. -/
theorem isConnectedCM2Maximizer_splitCliqueIndepJoin_iff {n k : ℕ} (hn : 5 ≤ n)
    (hconj : FurtulaOzConjectureFor n) :
    (k ≤ n ∧ IsConnectedCM2Maximizer (splitCliqueIndepJoin n k)) ↔
      IsFurtulaOzOptimalCliqueOrder n k := by
  refine ⟨fun ⟨hkn, hmax⟩ ↦ (isFurtulaOzOptimalCliqueOrder_of_maximizer_iso (by omega)
    (card_verts_splitCliqueIndepJoin hkn) hmax SimpleGraph.Iso.refl).1, ?_⟩
  rintro ⟨hk1, hk2, hopt⟩
  have hkn : k ≤ n := by omega
  refine ⟨hkn, (isConnectedCM2Maximizer_iff_fin _ (card_verts_splitCliqueIndepJoin hkn)).mpr
    ⟨connected_splitCliqueIndepJoin hk1, fun H _ hH ↦ ?_⟩⟩
  obtain ⟨G₀, instG₀, hG₀⟩ := exists_isConnectedCM2Maximizer n (by omega)
  let _ : DecidableRel G₀.Adj := instG₀
  obtain ⟨k₀, _, ⟨e₀⟩⟩ := (furtulaOzConjectureFor_iff_fin n).mp hconj G₀ hG₀
  have hk₀_opt := (isFurtulaOzOptimalCliqueOrder_of_maximizer_iso (by omega)
    (Fintype.card_fin n) hG₀ e₀).1
  exact (hG₀.le H hH).trans
    ((iso_complementarySecondZagrebIndex_eq e₀).trans_le (hopt k₀ hk₀_opt.1 hk₀_opt.2.1))

/-- Assuming `FurtulaOzConjectureFor n` (`5 ≤ n`), some connected $cM_2$-maximizer on `Fin n` is
isomorphic to `splitCliqueIndepJoin n k` if and only if `IsFurtulaOzOptimalCliqueOrder n k`. -/
theorem exists_maximizer_iso_splitCliqueIndepJoin_iff {n k : ℕ} (hn : 5 ≤ n)
    (hconj : FurtulaOzConjectureFor n) :
    (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsConnectedCM2Maximizer G ∧ Nonempty (G ≃g splitCliqueIndepJoin n k)) ↔
      IsFurtulaOzOptimalCliqueOrder n k := by
  refine ⟨?_, fun hopt ↦ ?_⟩
  · rintro ⟨G, instG, hG, ⟨e⟩⟩
    let _ : DecidableRel G.Adj := instG
    exact (isFurtulaOzOptimalCliqueOrder_of_maximizer_iso (by omega)
      (Fintype.card_fin n) hG e).1
  · have ⟨hkn, hmax⟩ := (isConnectedCM2Maximizer_splitCliqueIndepJoin_iff hn hconj).mpr hopt
    classical
    let eqv : Fin n ≃ Fin k ⊕ Fin (n - k) :=
      Fintype.equivOfCardEq ((Fintype.card_fin n).trans (card_verts_splitCliqueIndepJoin hkn).symm)
    let e : (splitCliqueIndepJoin n k).comap eqv ≃g splitCliqueIndepJoin n k := ⟨eqv, Iff.rfl⟩
    exact ⟨_, inferInstance, (iso_isConnectedCM2Maximizer_iff e).mpr hmax, ⟨e⟩⟩

end ConjectureAndProblem

/-! ### 5. $\ell$-Degreed Graphs and Degree-Fiber Decomposition -/

section DegreeFibers
variable {V W : Type*} [Fintype V]

/-- A finite simple graph `G` is **$\ell$-degreed** if `G.degreeComplexity = ℓ`. -/
@[nolint defsWithUnderscore]
def HasNumDegrees (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) : Prop :=
  G.degreeComplexity = ℓ

/-- Definitional unfolding of `HasNumDegrees`. -/
theorem hasNumDegrees_def (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) :
    HasNumDegrees G ℓ = (G.degreeComplexity = ℓ) := by rfl

@[simp, grind =] theorem hasNumDegrees_iff (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) :
    HasNumDegrees G ℓ ↔ G.degreeComplexity = ℓ := Iff.rfl

/-- Equivalence between `HasNumDegrees G ℓ` and `#G.degreeFinset = ℓ`. -/
theorem hasNumDegrees_iff_card_degreeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) :
    HasNumDegrees G ℓ ↔ #G.degreeFinset = ℓ := by rw [hasNumDegrees_iff, G.degreeComplexity_def]

/-- Independence of `HasNumDegrees` from the `DecidableRel G.Adj` instance. -/
theorem hasNumDegrees_congr_decidable (G : SimpleGraph V) (inst₁ inst₂ : DecidableRel G.Adj)
    (ℓ : ℕ) : @HasNumDegrees V _ G inst₁ ℓ ↔ @HasNumDegrees V _ G inst₂ ℓ := by
  rw [Subsingleton.elim inst₁ inst₂]

/-- On a nonempty finite vertex type, `G` is `1`-degreed if and only if `G` is regular. -/
theorem hasNumDegrees_one_iff_isRegular [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasNumDegrees G 1 ↔ G.IsRegular := by
  rw [hasNumDegrees_iff, G.degreeComplexity_eq_one_iff_isRegularOfDegree, G.isRegular_iff]

/-- A finite simple graph `G` is **bidegreed** if it has exactly `2` distinct vertex degrees. -/
@[nolint defsWithUnderscore]
def IsBidegreed (G : SimpleGraph V) [DecidableRel G.Adj] : Prop := HasNumDegrees G 2

/-- Definitional unfolding of `IsBidegreed`. -/
theorem isBidegreed_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsBidegreed G = HasNumDegrees G 2 := by rfl

@[simp, grind =] theorem isBidegreed_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsBidegreed G ↔ G.degreeComplexity = 2 := Iff.rfl

/-- A finite simple graph `G` is **tridegreed** if it has exactly `3` distinct vertex degrees. -/
@[nolint defsWithUnderscore]
def IsTridegreed (G : SimpleGraph V) [DecidableRel G.Adj] : Prop := HasNumDegrees G 3

/-- Definitional unfolding of `IsTridegreed`. -/
theorem isTridegreed_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTridegreed G = HasNumDegrees G 3 := by rfl

@[simp, grind =] theorem isTridegreed_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTridegreed G ↔ G.degreeComplexity = 3 := Iff.rfl

/-- Graph isomorphisms preserve and reflect `HasNumDegrees`. -/
theorem iso_hasNumDegrees_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (ℓ : ℕ) :
    HasNumDegrees G ℓ ↔ HasNumDegrees H ℓ := by
  rw [hasNumDegrees_iff, hasNumDegrees_iff, e.degreeComplexity_eq]

/-- Graph isomorphisms preserve and reflect `IsBidegreed`. -/
theorem iso_isBidegreed_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsBidegreed G ↔ IsBidegreed H := iso_hasNumDegrees_iff e 2

/-- Graph isomorphisms preserve and reflect `IsTridegreed`. -/
theorem iso_isTridegreed_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsTridegreed G ↔ IsTridegreed H := iso_hasNumDegrees_iff e 3

/-- Explicit ordered-pair degree-finset characterization of bidegreed graphs. -/
theorem isBidegreed_iff_exists_degreeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsBidegreed G ↔ ∃ d₁ d₂ : ℕ, d₁ < d₂ ∧ G.degreeFinset = {d₁, d₂} := by
  rw [isBidegreed_iff, G.degreeComplexity_def, Finset.card_eq_two]
  refine ⟨?_, fun ⟨d₁, d₂, hlt, hset⟩ ↦ ⟨d₁, d₂, ne_of_lt hlt, hset⟩⟩
  rintro ⟨a, b, hab, hset⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, hset⟩
  · exact ⟨b, a, hgt, by rw [Finset.pair_comm]; exact hset⟩

/-- Every bidegreed graph has a nonempty vertex type. -/
theorem IsBidegreed.nonempty {G : SimpleGraph V} [DecidableRel G.Adj] (h : IsBidegreed G) :
    Nonempty V := by
  by_contra hemp
  have h0 := G.degreeComplexity_eq_zero_iff.mpr (not_nonempty_iff.mp hemp)
  rw [isBidegreed_iff] at h; omega

/-- Every bidegreed graph satisfies `G.minDegree < G.maxDegree` and
`G.degreeFinset = {G.minDegree, G.maxDegree}`. -/
theorem IsBidegreed.minDegree_lt_maxDegree_and_degreeFinset_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsBidegreed G) :
    G.minDegree < G.maxDegree ∧ G.degreeFinset = {G.minDegree, G.maxDegree} := by
  have : Nonempty V := h.nonempty
  have hne_deg : G.minDegree ≠ G.maxDegree := fun heq ↦ by
    have h1 := G.degreeComplexity_eq_one_iff_minDegree_eq_maxDegree.mpr heq
    rw [isBidegreed_iff] at h; omega
  have hsub : ({G.minDegree, G.maxDegree} : Finset ℕ) ⊆ G.degreeFinset := fun d hd ↦ by
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact G.minDegree_mem_degreeFinset
    · rw [Finset.mem_singleton.mp hd']; exact G.maxDegree_mem_degreeFinset
  have hcard : #G.degreeFinset ≤ #({G.minDegree, G.maxDegree} : Finset ℕ) := by
    rw [Finset.card_pair hne_deg, ← G.degreeComplexity_def]; rw [isBidegreed_iff] at h; omega
  exact ⟨lt_of_le_of_ne G.minDegree_le_maxDegree hne_deg,
    (Finset.eq_of_subset_of_card_le hsub hcard).symm⟩

/-- Every vertex in a bidegreed graph has degree equal to `G.minDegree` or `G.maxDegree`. -/
theorem IsBidegreed.degree_eq_minDegree_or_maxDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : IsBidegreed G) (v : V) : G.degree v = G.minDegree ∨ G.degree v = G.maxDegree := by
  have hv := G.degree_mem_degreeFinset v
  rwa [h.minDegree_lt_maxDegree_and_degreeFinset_eq.2, Finset.mem_insert,
    Finset.mem_singleton] at hv

/-- Equivalence between `IsBidegreed G` and `G.minDegree < G.maxDegree` with
`G.degreeFinset = {G.minDegree, G.maxDegree}`. -/
theorem isBidegreed_iff_degreeFinset_eq_minDegree_maxDegree (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsBidegreed G ↔ G.minDegree < G.maxDegree ∧ G.degreeFinset = {G.minDegree, G.maxDegree} :=
  ⟨IsBidegreed.minDegree_lt_maxDegree_and_degreeFinset_eq,
    fun ⟨hlt, hset⟩ ↦ (isBidegreed_iff_exists_degreeFinset G).mpr ⟨_, _, hlt, hset⟩⟩

/-- For `1 ≤ k` and `k + 2 ≤ n`, `splitCliqueIndepJoin n k` is bidegreed. -/
theorem isBidegreed_splitCliqueIndepJoin {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    IsBidegreed (splitCliqueIndepJoin n k) :=
  (isBidegreed_iff_exists_degreeFinset _).mpr
    ⟨k, n - 1, by omega, degreeFinset_splitCliqueIndepJoin hk (by omega)⟩

private lemma exists_sorted_triple_of_triple {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ∃ d₁ d₂ d₃ : ℕ, d₁ < d₂ ∧ d₂ < d₃ ∧ ({a, b, c} : Finset ℕ) = {d₁, d₂, d₃} := by
  have hperm : ∀ x y z : ℕ, ({x, y, z} : Finset ℕ) = {a, b, c} → x < y → y < z →
      ∃ d₁ d₂ d₃ : ℕ, d₁ < d₂ ∧ d₂ < d₃ ∧ ({a, b, c} : Finset ℕ) = {d₁, d₂, d₃} :=
    fun x y z hset hxy hyz ↦ ⟨x, y, z, hxy, hyz, hset.symm⟩
  rcases lt_or_gt_of_ne hab with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne hac with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hbc with h₃ | h₃
  · exact hperm a b c rfl h₁ h₃
  · exact hperm a c b (by ext; simp; tauto) h₂ h₃
  · omega
  · exact hperm c a b (by ext; simp; tauto) h₂ h₁
  · exact hperm b a c (by ext; simp; tauto) h₁ h₂
  · omega
  · exact hperm b c a (by ext; simp; tauto) h₃ h₂
  · exact hperm c b a (by ext; simp; tauto) h₃ h₁

/-- Explicit ordered-triple degree-finset characterization of tridegreed graphs. -/
theorem isTridegreed_iff_exists_degreeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTridegreed G ↔ ∃ d₁ d₂ d₃ : ℕ, d₁ < d₂ ∧ d₂ < d₃ ∧ G.degreeFinset = {d₁, d₂, d₃} := by
  rw [isTridegreed_iff, G.degreeComplexity_def, Finset.card_eq_three]
  refine ⟨?_, fun ⟨d₁, d₂, d₃, h₁₂, h₂₃, hset⟩ ↦
    ⟨d₁, d₂, d₃, by omega, by omega, by omega, hset⟩⟩
  rintro ⟨a, b, c, hab, hac, hbc, hset⟩
  obtain ⟨d₁, d₂, d₃, h₁₂, h₂₃, heq⟩ := exists_sorted_triple_of_triple hab hac hbc
  exact ⟨d₁, d₂, d₃, h₁₂, h₂₃, hset.trans heq⟩

/-- The **degree fiber** $V_d = \{u \in V(G) : d_u(G) = d\}$ of vertices of degree `d` in `G`. -/
@[nolint defsWithUnderscore]
def degreeFiber (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Finset V :=
  Finset.univ.filter fun u ↦ G.degree u = d

/-- Definitional unfolding of `degreeFiber`. -/
theorem degreeFiber_def (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    degreeFiber G d = Finset.univ.filter fun u ↦ G.degree u = d := by rfl

@[simp, grind =] theorem mem_degreeFiber_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (u : V) : u ∈ degreeFiber G d ↔ G.degree u = d := by simp [degreeFiber_def]

/-- The degree fiber at `G.maxDegree` coincides with `maxDegreeVerts G`. -/
theorem degreeFiber_maxDegree_eq_maxDegreeVerts (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeFiber G G.maxDegree = maxDegreeVerts G := by rfl

/-- Distinct degrees have disjoint degree fibers. -/
theorem disjoint_degreeFiber (G : SimpleGraph V) [DecidableRel G.Adj] {d₁ d₂ : ℕ}
    (hne : d₁ ≠ d₂) : Disjoint (degreeFiber G d₁) (degreeFiber G d₂) :=
  Finset.disjoint_left.mpr fun _ hu₁ hu₂ ↦
    hne (((mem_degreeFiber_iff G d₁ _).mp hu₁).symm.trans ((mem_degreeFiber_iff G d₂ _).mp hu₂))

/-- The disjoint union of `degreeFiber G d` over `d ∈ G.degreeFinset` is `Finset.univ`. -/
theorem biUnion_degreeFinset_degreeFiber [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.degreeFinset.biUnion (degreeFiber G) = Finset.univ := by
  ext u
  simp only [Finset.mem_biUnion, G.mem_degreeFinset_iff, mem_degreeFiber_iff, Finset.mem_univ,
    iff_true]
  exact ⟨G.degree u, ⟨u, rfl⟩, rfl⟩

/-- The sum of fiber cardinalities `#(degreeFiber G d)` over `d ∈ G.degreeFinset` equals `|V|`. -/
theorem sum_degreeFinset_card_degreeFiber (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ d ∈ G.degreeFinset, #(degreeFiber G d) = Fintype.card V := by
  classical
  rw [← Finset.card_biUnion (fun d₁ _ d₂ _ hne ↦ disjoint_degreeFiber G hne),
    biUnion_degreeFinset_degreeFiber, Finset.card_univ]

/-- For every vertex `u`, `G.degree u = ∑ d ∈ G.degreeFinset, #(G.neighborFinset u ∩ V_d)`. -/
theorem degree_eq_sum_degreeFinset_card_neighborFinset_inter [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    G.degree u = ∑ d ∈ G.degreeFinset, #(G.neighborFinset u ∩ degreeFiber G d) := by
  rw [← G.card_neighborFinset_eq_degree, ← Finset.card_biUnion]
  · congr 1; ext v
    simp only [Finset.mem_biUnion, G.mem_degreeFinset_iff, Finset.mem_inter, mem_degreeFiber_iff]
    exact ⟨fun hv ↦ ⟨G.degree v, ⟨v, rfl⟩, hv, rfl⟩, fun ⟨_, _, hv, _⟩ ↦ hv⟩
  · exact fun _ _ _ _ hne ↦ Disjoint.mono inf_le_right inf_le_right (disjoint_degreeFiber G hne)

/-- The finset of edges of `G` having one endpoint in `degreeFiber G d₁` and the other in
`degreeFiber G d₂`. -/
@[nolint defsWithUnderscore]
def interFiberEdges (G : SimpleGraph V) [DecidableRel G.Adj] (d₁ d₂ : ℕ) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦
        decide ((G.degree u = d₁ ∧ G.degree v = d₂) ∨ (G.degree u = d₂ ∧ G.degree v = d₁)),
      fun _ _ ↦ by dsimp only; simp only [decide_eq_decide]; tauto⟩ e = true

/-- Definitional unfolding of `interFiberEdges`. -/
theorem interFiberEdges_def (G : SimpleGraph V) [DecidableRel G.Adj] (d₁ d₂ : ℕ) :
    interFiberEdges G d₁ d₂ =
      G.edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun u v ↦
            decide ((G.degree u = d₁ ∧ G.degree v = d₂) ∨ (G.degree u = d₂ ∧ G.degree v = d₁)),
          fun _ _ ↦ by dsimp only; simp only [decide_eq_decide]; tauto⟩ e = true := by rfl

@[simp] theorem mk_mem_interFiberEdges_iff (G : SimpleGraph V) [DecidableRel G.Adj] (d₁ d₂ : ℕ)
    (u v : V) :
    s(u, v) ∈ interFiberEdges G d₁ d₂ ↔
      G.Adj u v ∧
        ((G.degree u = d₁ ∧ G.degree v = d₂) ∨ (G.degree u = d₂ ∧ G.degree v = d₁)) := by
  rw [interFiberEdges_def, Finset.mem_filter, G.mem_edgeFinset]
  change G.Adj u v ∧
    decide ((G.degree u = d₁ ∧ G.degree v = d₂) ∨ (G.degree u = d₂ ∧ G.degree v = d₁)) = true ↔ _
  rw [decide_eq_true_eq]

/-- Characterization of `interFiberEdges G d₁ d₂` as
$\{uv \in E(G) : u \in V_{d_1},\, v \in V_{d_2}\}$. -/
@[grind =] theorem mem_interFiberEdges_iff (G : SimpleGraph V) [DecidableRel G.Adj] (d₁ d₂ : ℕ)
    (e : Sym2 V) :
    e ∈ interFiberEdges G d₁ d₂ ↔
      e ∈ G.edgeFinset ∧ ∃ u ∈ degreeFiber G d₁, ∃ v ∈ degreeFiber G d₂, e = s(u, v) := by
  induction e using Sym2.ind with | _ x y =>
    rw [mk_mem_interFiberEdges_iff, G.mem_edgeFinset]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨x, (mem_degreeFiber_iff G d₁ x).mpr hx, y, (mem_degreeFiber_iff G d₂ y).mpr hy, rfl⟩
      · exact ⟨y, (mem_degreeFiber_iff G d₁ y).mpr hy, x, (mem_degreeFiber_iff G d₂ x).mpr hx,
          Sym2.eq_swap⟩
    · rintro ⟨u, hu, v, hv, heq⟩
      rw [mem_degreeFiber_iff] at hu hv
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hv, hu⟩

/-- Symmetry of `interFiberEdges` in the two degrees. -/
theorem interFiberEdges_comm (G : SimpleGraph V) [DecidableRel G.Adj] (d₁ d₂ : ℕ) :
    interFiberEdges G d₁ d₂ = interFiberEdges G d₂ d₁ := by
  ext e; induction e using Sym2.ind with | _ u v => simp only [mk_mem_interFiberEdges_iff]; tauto

/-- The number $a_{i,j} = |\{uv \in E(G) : u \in V_{d_1},\, v \in V_{d_2}\}|$ of edges between
`degreeFiber G d₁` and `degreeFiber G d₂`. -/
@[nolint defsWithUnderscore]
def interFiberEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (d₁ d₂ : ℕ) : ℕ :=
  #(interFiberEdges G d₁ d₂)

/-- Definitional unfolding of `interFiberEdgeCount`. -/
theorem interFiberEdgeCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (d₁ d₂ : ℕ) :
    interFiberEdgeCount G d₁ d₂ = #(interFiberEdges G d₁ d₂) := by rfl

/-- Symmetry of `interFiberEdgeCount` in `d₁` and `d₂`. -/
theorem interFiberEdgeCount_comm (G : SimpleGraph V) [DecidableRel G.Adj] (d₁ d₂ : ℕ) :
    interFiberEdgeCount G d₁ d₂ = interFiberEdgeCount G d₂ d₁ := by
  rw [interFiberEdgeCount_def, interFiberEdgeCount_def, interFiberEdges_comm]

/-- For distinct degrees `d₁ ≠ d₂`, `interFiberEdgeCount G d₁ d₂` equals the number of adjacent
ordered pairs in `degreeFiber G d₁ ×ˢ degreeFiber G d₂`. -/
theorem interFiberEdgeCount_eq_card_filter_product (G : SimpleGraph V) [DecidableRel G.Adj]
    {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) :
    interFiberEdgeCount G d₁ d₂ =
      #((degreeFiber G d₁ ×ˢ degreeFiber G d₂).filter fun p ↦ G.Adj p.1 p.2) := by
  symm; rw [interFiberEdgeCount_def]
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun ⟨u, v⟩ hp ↦ ?_)
    (fun ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq ↦ ?_) (fun e he ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, mem_degreeFiber_iff] at hp
    exact (mk_mem_interFiberEdges_iff G d₁ d₂ u v).mpr ⟨hp.2, Or.inl hp.1⟩
  · simp only [Finset.mem_filter, Finset.mem_product, mem_degreeFiber_iff] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (hp₁.1.1.symm.trans hp₂.1.2) hne
  · rcases (mem_interFiberEdges_iff G d₁ d₂ e).mp he with ⟨heE, u, hu, v, hv, rfl⟩
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩,
      G.mem_edgeFinset.mp heE⟩, rfl⟩

/-- Upper bound $a_{i,j} \le |V_i| \cdot |V_j|$ for distinct degrees `d₁ ≠ d₂`. -/
theorem interFiberEdgeCount_le_mul_card_degreeFiber (G : SimpleGraph V) [DecidableRel G.Adj]
    {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) :
    interFiberEdgeCount G d₁ d₂ ≤ #(degreeFiber G d₁) * #(degreeFiber G d₂) := by
  rw [interFiberEdgeCount_eq_card_filter_product G hne]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _)

/-- For `d₁ ≠ d₂`, `interFiberEdgeCount G d₁ d₂ = ∑ u ∈ V_{d₁}, #(N_G(u) ∩ V_{d₂})`. -/
theorem interFiberEdgeCount_eq_sum_card_neighborFinset_inter [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) :
    interFiberEdgeCount G d₁ d₂ =
      ∑ u ∈ degreeFiber G d₁, #(G.neighborFinset u ∩ degreeFiber G d₂) := by
  rw [interFiberEdgeCount_eq_card_filter_product G hne, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  exact congrArg Finset.card (by ext v; simp [G.mem_neighborFinset, and_comm])

/-- Every vertex in `degreeFiber G (|V| - 1)` is adjacent to every vertex in `degreeFiber G d`
whenever `d < |V| - 1`, giving `interFiberEdgeCount G d (|V| - 1) = |V_d| * |V_{|V| - 1}|`. -/
theorem interFiberEdgeCount_card_sub_one (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : d < Fintype.card V - 1) :
    interFiberEdgeCount G d (Fintype.card V - 1) =
      #(degreeFiber G d) * #(degreeFiber G (Fintype.card V - 1)) := by
  rw [interFiberEdgeCount_eq_card_filter_product G (ne_of_lt hd)]
  have hfilt : ((degreeFiber G d ×ˢ degreeFiber G (Fintype.card V - 1)).filter
      fun p ↦ G.Adj p.1 p.2) = degreeFiber G d ×ˢ degreeFiber G (Fintype.card V - 1) := by
    refine Finset.filter_eq_self.mpr fun ⟨u, v⟩ hp ↦ ?_
    simp only [Finset.mem_product, mem_degreeFiber_iff] at hp
    have huv : v ≠ u := fun hvu ↦ by subst hvu; omega
    exact (((G.degree_eq_card_sub_one v).mp hp.2) huv).symm
  rw [hfilt, Finset.card_product]

/-- **Degree-fiber decomposition of $cM_2(G)$** (indexed by `Fin t`, natural-valued): if
`d : Fin t → ℕ` is strictly increasing and `G.degreeFinset = Finset.univ.image d`, then
$cM_2(G) = \sum_{i < j} a_{i,j} (d_j^2 - d_i^2)$ in `ℕ`. -/
theorem complementarySecondZagrebIndexNat_eq_sum_fin_interFiberEdgeCount (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} {d : Fin t → ℕ} (hd_mono : StrictMono d)
    (hd_set : G.degreeFinset = Finset.univ.image d) :
    complementarySecondZagrebIndexNat G =
      ∑ i : Fin t, ∑ j ∈ Finset.univ.filter (i < ·),
        interFiberEdgeCount G (d i) (d j) * (d j ^ 2 - d i ^ 2) := by
  classical
  let w : Sym2 V → ℕ :=
    Sym2.lift ⟨fun u v ↦ Int.natAbs ((G.degree u : ℤ) ^ 2 - (G.degree v : ℤ) ^ 2),
      fun _ _ ↦ by dsimp only; rw [← neg_sub, Int.natAbs_neg]⟩
  let E_neq : Finset (Sym2 V) :=
    G.edgeFinset.filter fun e ↦
      Sym2.lift ⟨fun u v ↦ decide (G.degree u ≠ G.degree v),
        fun _ _ ↦ by dsimp only; simp only [ne_comm]⟩ e = true
  let P : Finset (Fin t × Fin t) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 < p.2
  have hsum_neq : complementarySecondZagrebIndexNat G = ∑ e ∈ E_neq, w e := by
    rw [complementarySecondZagrebIndexNat_def]; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot ↦ ?_
    simp only [E_neq, Finset.mem_filter] at hnot; push Not at hnot
    have hf := hnot he
    induction e using Sym2.ind with | _ u v =>
      have hdeg_eq : G.degree u = G.degree v := by
        by_contra hne; exact hf (decide_eq_true hne)
      change Int.natAbs ((G.degree u : ℤ) ^ 2 - (G.degree v : ℤ) ^ 2) = 0
      rw [hdeg_eq, sub_self, Int.natAbs_zero]
  have hbiU : P.biUnion (fun p ↦ interFiberEdges G (d p.1) (d p.2)) = E_neq := by
    ext e; rw [Finset.mem_biUnion]
    induction e using Sym2.ind with | _ u v =>
      simp only [P, E_neq, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        mk_mem_interFiberEdges_iff, G.mem_edgeFinset]
      change (∃ a : Fin t × Fin t, a.1 < a.2 ∧ G.Adj u v ∧
          ((G.degree u = d a.1 ∧ G.degree v = d a.2) ∨
            (G.degree u = d a.2 ∧ G.degree v = d a.1))) ↔
        G.Adj u v ∧ decide (G.degree u ≠ G.degree v) = true
      rw [decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨i, j⟩, hij, huv, (⟨hu, hv⟩ | ⟨hu, hv⟩)⟩
        · exact ⟨huv, by rw [hu, hv]; exact ne_of_lt (hd_mono hij)⟩
        · exact ⟨huv, by rw [hu, hv]; exact ne_of_gt (hd_mono hij)⟩
      · rintro ⟨huv, hne⟩
        rcases Finset.mem_image.mp (hd_set ▸ G.degree_mem_degreeFinset u) with ⟨a, _, ha⟩
        rcases Finset.mem_image.mp (hd_set ▸ G.degree_mem_degreeFinset v) with ⟨b, _, hb⟩
        rcases lt_or_gt_of_ne (fun h : a = b ↦ hne (by rw [← ha, ← hb, h])) with hlt | hgt
        · exact ⟨(a, b), hlt, huv, Or.inl ⟨ha.symm, hb.symm⟩⟩
        · exact ⟨(b, a), hgt, huv, Or.inr ⟨ha.symm, hb.symm⟩⟩
  have hdisj : (P : Set (Fin t × Fin t)).PairwiseDisjoint
      (fun p ↦ interFiberEdges G (d p.1) (d p.2)) := by
    rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ hpne
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at hp₁ hp₂
    have hd₁ : d i₁ < d j₁ := hd_mono hp₁
    have hd₂ : d i₂ < d j₂ := hd_mono hp₂
    change Disjoint (interFiberEdges G (d i₁) (d j₁)) (interFiberEdges G (d i₂) (d j₂))
    rw [Finset.disjoint_left]; intro e he₁ he₂
    induction e using Sym2.ind with | _ u v =>
      rw [mk_mem_interFiberEdges_iff] at he₁ he₂
      have hmin₁ : min (G.degree u) (G.degree v) = d i₁ ∧
          max (G.degree u) (G.degree v) = d j₁ := by
        rcases he₁.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv] <;> constructor <;> omega
      have hmin₂ : min (G.degree u) (G.degree v) = d i₂ ∧
          max (G.degree u) (G.degree v) = d j₂ := by
        rcases he₂.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv] <;> constructor <;> omega
      exact hpne (Prod.ext (hd_mono.injective (hmin₁.1.symm.trans hmin₂.1))
        (hd_mono.injective (hmin₁.2.symm.trans hmin₂.2)))
  rw [hsum_neq, ← hbiU, Finset.sum_biUnion hdisj]
  have hterm : ∀ p ∈ P, ∑ e ∈ interFiberEdges G (d p.1) (d p.2), w e =
      interFiberEdgeCount G (d p.1) (d p.2) * (d p.2 ^ 2 - d p.1 ^ 2) := by
    rintro ⟨i, j⟩ hp
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    have hsq : d i ^ 2 ≤ d j ^ 2 := Nat.pow_le_pow_left (le_of_lt (hd_mono hp)) 2
    have hsub : (d j : ℤ) ^ 2 - (d i : ℤ) ^ 2 = ((d j ^ 2 - d i ^ 2 : ℕ) : ℤ) := by
      push_cast [hsq]; rfl
    have hconst : ∀ e ∈ interFiberEdges G (d i) (d j), w e = d j ^ 2 - d i ^ 2 := fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
        rw [mk_mem_interFiberEdges_iff] at he
        change Int.natAbs ((G.degree u : ℤ) ^ 2 - (G.degree v : ℤ) ^ 2) = d j ^ 2 - d i ^ 2
        rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hu, hv, ← neg_sub, Int.natAbs_neg, hsub, Int.natAbs_natCast]
        · rw [hu, hv, hsub, Int.natAbs_natCast]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← interFiberEdgeCount_def, smul_eq_mul]
  rw [Finset.sum_congr rfl hterm]
  simp only [P, Finset.sum_filter, Finset.sum_product]

/-- **Degree-fiber decomposition of $cM_2(G)$** (indexed by `Fin t`): if `d : Fin t → ℕ` is
strictly increasing and `G.degreeFinset = Finset.univ.image d`, then
$cM_2(G) = \sum_{i < j} a_{i,j} (d_j^2 - d_i^2)$ in `ℝ`. -/
theorem complementarySecondZagrebIndex_eq_sum_fin_interFiberEdgeCount (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} {d : Fin t → ℕ} (hd_mono : StrictMono d)
    (hd_set : G.degreeFinset = Finset.univ.image d) :
    complementarySecondZagrebIndex G =
      ∑ i : Fin t, ∑ j ∈ Finset.univ.filter (i < ·),
        (interFiberEdgeCount G (d i) (d j) : ℝ) * ((d j : ℝ) ^ 2 - (d i : ℝ) ^ 2) := by
  rw [← cast_complementarySecondZagrebIndexNat,
    complementarySecondZagrebIndexNat_eq_sum_fin_interFiberEdgeCount G hd_mono hd_set, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hsq : d i ^ 2 ≤ d j ^ 2 :=
    Nat.pow_le_pow_left (le_of_lt (hd_mono (Finset.mem_filter.mp hj).2)) 2
  push_cast [hsq]; rfl

/-- **Degree-fiber decomposition of $cM_2(G)$** (range/interval form): if `d : ℕ → ℕ` is strictly
increasing on `Set.Iio t` and `G.degreeFinset = (Finset.range t).image d`, then
$cM_2(G) = \sum_{i = 0}^{t - 2} \sum_{j = i + 1}^{t - 1} a_{i,j} (d_j^2 - d_i^2)$. -/
theorem complementarySecondZagrebIndex_eq_sum_range_interFiberEdgeCount (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} {d : ℕ → ℕ} (hd_mono : StrictMonoOn d (Set.Iio t))
    (hd_set : G.degreeFinset = (Finset.range t).image d) :
    complementarySecondZagrebIndex G =
      ∑ i ∈ Finset.range (t - 1), ∑ j ∈ Finset.Ico (i + 1) t,
        (interFiberEdgeCount G (d i) (d j) : ℝ) * ((d j : ℝ) ^ 2 - (d i : ℝ) ^ 2) := by
  let df : Fin t → ℕ := fun i ↦ d i.val
  have hdf_mono : StrictMono df := fun i j hij ↦ hd_mono i.isLt j.isLt hij
  have hdf_set : G.degreeFinset = Finset.univ.image df := by
    rw [hd_set]; ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and, df]
    exact ⟨fun ⟨i, hi, hxi⟩ ↦ ⟨⟨i, hi⟩, hxi⟩, fun ⟨i, hxi⟩ ↦ ⟨i.val, i.isLt, hxi⟩⟩
  rw [complementarySecondZagrebIndex_eq_sum_fin_interFiberEdgeCount G hdf_mono hdf_set]
  have hfin_to_range :
      (∑ i : Fin t, ∑ j ∈ Finset.univ.filter (i < ·),
        (interFiberEdgeCount G (df i) (df j) : ℝ) * ((df j : ℝ) ^ 2 - (df i : ℝ) ^ 2)) =
      ∑ i ∈ Finset.range t, ∑ j ∈ Finset.Ico (i + 1) t,
        (interFiberEdgeCount G (d i) (d j) : ℝ) * ((d j : ℝ) ^ 2 - (d i : ℝ) ^ 2) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
      (fun _ _ _ _ hval ↦ Fin.ext hval)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hfin_to_range]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · let F : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.Ico (i + 1) t,
      (interFiberEdgeCount G (d i) (d j) : ℝ) * ((d j : ℝ) ^ 2 - (d i : ℝ) ^ 2)
    have ht_split : (t - 1) + 1 = t := by omega
    have hsplit : ∑ i ∈ Finset.range t, F i = ∑ i ∈ Finset.range (t - 1), F i + F (t - 1) := by
      conv_lhs => rw [← ht_split]
      exact Finset.sum_range_succ F (t - 1)
    have hF_zero : F (t - 1) = 0 := by
      dsimp only [F]; rw [ht_split, Finset.Ico_self, Finset.sum_empty]
    change ∑ i ∈ Finset.range t, F i = ∑ i ∈ Finset.range (t - 1), F i
    rw [hsplit, hF_zero, add_zero]

/-- **Bidegreed specialization of the degree-fiber formula** (natural-valued): if
`G.degreeFinset = {d₁, d₂}` with `d₁ < d₂`, then
`complementarySecondZagrebIndexNat G = interFiberEdgeCount G d₁ d₂ * (d₂ ^ 2 - d₁ ^ 2)`. -/
theorem complementarySecondZagrebIndexNat_eq_of_degreeFinset_pair (G : SimpleGraph V)
    [DecidableRel G.Adj] {d₁ d₂ : ℕ} (hd : d₁ < d₂) (hset : G.degreeFinset = {d₁, d₂}) :
    complementarySecondZagrebIndexNat G = interFiberEdgeCount G d₁ d₂ * (d₂ ^ 2 - d₁ ^ 2) := by
  let f : Fin 2 → ℕ := ![d₁, d₂]
  have hf_mono : StrictMono f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact hd
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  have hf_set : G.degreeFinset = Finset.univ.image f := by
    rw [hset]; ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [f] at hi <;> tauto⟩
    rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  rw [complementarySecondZagrebIndexNat_eq_sum_fin_interFiberEdgeCount G hf_mono hf_set,
    Fin.sum_univ_two]
  have h0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
  have h1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
  simp [h0, h1, f]

/-- **Bidegreed specialization of the degree-fiber formula** (real-valued): if
`G.degreeFinset = {d₁, d₂}` with `d₁ < d₂`, then $cM_2(G) = a_{1,2} (d_2^2 - d_1^2)$. -/
theorem complementarySecondZagrebIndex_eq_of_degreeFinset_pair (G : SimpleGraph V)
    [DecidableRel G.Adj] {d₁ d₂ : ℕ} (hd : d₁ < d₂) (hset : G.degreeFinset = {d₁, d₂}) :
    complementarySecondZagrebIndex G =
      (interFiberEdgeCount G d₁ d₂ : ℝ) * ((d₂ : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) := by
  rw [← cast_complementarySecondZagrebIndexNat,
    complementarySecondZagrebIndexNat_eq_of_degreeFinset_pair G hd hset]
  have hsq : d₁ ^ 2 ≤ d₂ ^ 2 := Nat.pow_le_pow_left (le_of_lt hd) 2
  push_cast [hsq]; rfl

/-- For any bidegreed graph `G`, $cM_2(G) = a_{\delta, \Delta} (\Delta(G)^2 - \delta(G)^2)$. -/
theorem IsBidegreed.complementarySecondZagrebIndex_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : IsBidegreed G) :
    complementarySecondZagrebIndex G =
      (interFiberEdgeCount G G.minDegree G.maxDegree : ℝ) *
        ((G.maxDegree : ℝ) ^ 2 - (G.minDegree : ℝ) ^ 2) := by
  rcases h.minDegree_lt_maxDegree_and_degreeFinset_eq with ⟨hlt, hset⟩
  exact complementarySecondZagrebIndex_eq_of_degreeFinset_pair G hlt hset

/-- **Tridegreed specialization of the degree-fiber formula** (natural-valued): if
`G.degreeFinset = {d₁, d₂, d₃}` with `d₁ < d₂ < d₃`, then
$cM_2(G) = a_{1,2}(d_2^2 - d_1^2) + a_{1,3}(d_3^2 - d_1^2) + a_{2,3}(d_3^2 - d_2^2)$. -/
theorem complementarySecondZagrebIndexNat_eq_of_degreeFinset_triple (G : SimpleGraph V)
    [DecidableRel G.Adj] {d₁ d₂ d₃ : ℕ} (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃)
    (hset : G.degreeFinset = {d₁, d₂, d₃}) :
    complementarySecondZagrebIndexNat G =
      interFiberEdgeCount G d₁ d₂ * (d₂ ^ 2 - d₁ ^ 2) +
        interFiberEdgeCount G d₁ d₃ * (d₃ ^ 2 - d₁ ^ 2) +
        interFiberEdgeCount G d₂ d₃ * (d₃ ^ 2 - d₂ ^ 2) := by
  let f : Fin 3 → ℕ := ![d₁, d₂, d₃]
  have hf_mono : StrictMono f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact hd₁₂
    · exact hd₁₂.trans hd₂₃
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact hd₂₃
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  have hf_set : G.degreeFinset = Finset.univ.image f := by
    rw [hset]; ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [f] at hi <;> tauto⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  rw [complementarySecondZagrebIndexNat_eq_sum_fin_interFiberEdgeCount G hf_mono hf_set,
    Fin.sum_univ_three]
  have h0 : Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} := by decide
  have h1 : Finset.univ.filter ((1 : Fin 3) < ·) = {2} := by decide
  have h2 : Finset.univ.filter ((2 : Fin 3) < ·) = ∅ := by decide
  rw [h0, h1, h2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_singleton,
    Finset.sum_empty]
  simp [f]

/-- **Tridegreed specialization of the degree-fiber formula** (real-valued): if
`G.degreeFinset = {d₁, d₂, d₃}` with `d₁ < d₂ < d₃`, then
$cM_2(G) = a_{1,2}(d_2^2 - d_1^2) + a_{1,3}(d_3^2 - d_1^2) + a_{2,3}(d_3^2 - d_2^2)$. -/
theorem complementarySecondZagrebIndex_eq_of_degreeFinset_triple (G : SimpleGraph V)
    [DecidableRel G.Adj] {d₁ d₂ d₃ : ℕ} (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃)
    (hset : G.degreeFinset = {d₁, d₂, d₃}) :
    complementarySecondZagrebIndex G =
      (interFiberEdgeCount G d₁ d₂ : ℝ) * ((d₂ : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) +
        (interFiberEdgeCount G d₁ d₃ : ℝ) * ((d₃ : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) +
        (interFiberEdgeCount G d₂ d₃ : ℝ) * ((d₃ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) := by
  rw [← cast_complementarySecondZagrebIndexNat,
    complementarySecondZagrebIndexNat_eq_of_degreeFinset_triple G hd₁₂ hd₂₃ hset]
  have hsq₁₂ : d₁ ^ 2 ≤ d₂ ^ 2 := Nat.pow_le_pow_left (le_of_lt hd₁₂) 2
  have hsq₁₃ : d₁ ^ 2 ≤ d₃ ^ 2 := Nat.pow_le_pow_left (le_of_lt (hd₁₂.trans hd₂₃)) 2
  have hsq₂₃ : d₂ ^ 2 ≤ d₃ ^ 2 := Nat.pow_le_pow_left (le_of_lt hd₂₃) 2
  push_cast [hsq₁₂, hsq₁₃, hsq₂₃]; rfl

end DegreeFibers

end Papers.arxiv_2501_01295
