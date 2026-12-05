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

public import PaperLib.Combinatorics.SimpleGraph.ChromaticCut
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fin.SuccPred
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Extremal Threshold $\ell_k$, Small-$k$ Bounds, Conjectures, and Minimal Counterexamples

This module formalizes the introductory theory, general bounds, extremal constructions, low-$k$
values, motivating conjectures, and minimal-counterexample stable-set reduction for cuts of small
chromatic number in sparse finite graphs under standard Lean axioms:

1. **Admissible thresholds and $\ell_k$ (`IsAdmissibleThreshold`, `ell`)**:
   A real number $\ell$ is admissible for $k$ if every sufficiently large finite simple graph of
   average degree strictly less than $2\ell$ admits a vertex separator inducing a subgraph of
   chromatic number strictly less than $k$. We establish equivalence with universe-polymorphic
   quantification over arbitrary `Fintype` vertex types, downward monotonicity, nonemptiness, and
   the supremum threshold $\ell_k$.
2. **General bounds $\frac{k}{2} \le \ell_k \le k$ and clique-join-independent sharpness**:
   Using minimum-degree neighborhood separators we prove `(k : ℝ) / 2 ≤ ell k`, and using the
   $n$-vertex join `figGraph k n hkn` of a $k$-clique with an $(n - k)$-independent set we prove
   that every separator contains a $k$-clique and has chromatic number at least $k$, yielding
   `ell k ≤ k` together with the general counterexample upper-bound criteria
   `ell_le_of_forall_exists_counterexample_le` and `ell_le_of_forall_exists_counterexample`.
3. **Exact small-$k$ values and conjectures ($k = 0, 1, 2, 3$ and general $k$)**:
   We establish `ell 0 = 0`, `ell 1 = 1` (via connectivity edge bounds and cycle graphs),
   Chen–Yu's stable-cut threshold and `ell 2 = 2`, the $3n - 6$ extremal construction and
   conditional `ell 3 = 3` under `SimpleGraph.BipartiteCutConjecture`, and `BoldCutConjecture`
   together with its conditional consequence `ell k = k`.
4. **Minimal-counterexample quotient reduction (`smallest_counterexample_clique_or_bound`)**:
   In a vertex-minimal graph $G$ satisfying $\ell |V(G)| - |E(G)| > c$ with no cut of chromatic
   number less than $k$, identifying the color classes of an optimal coloring of $G[X]$ into
   single vertices shows that every vertex subset $X$ is either a clique or satisfies
   $\ell |X| - |E(G[X])| > \ell t - \frac{t(t - 1)}{2}$ where $t = \chi(G[X])$.

## Source correspondence (`main.tex`)

- `main.tex:122`: `IsAdmissibleThreshold`, `ell`
- `main.tex:124–176`: `exists_neighborhood_separator_of_averageDegree_lt`,
  `isAdmissibleThreshold_half`, `figGraph`, `card_edgeFinset_figGraph`,
  `averageDegree_figGraph_lt`, `figGraph_separator_contains_clique`, `half_le_ell`, `ell_le_self`
- `main.tex:178`: `ell_one_eq`
- `main.tex:182–184`: `thm_k_eq_two`, `ell_two_eq`
- `main.tex:190–192`: `exists_no_bipartite_cut_eq_three_mul_sub_six`,
  `ell_three_eq_of_bipartiteCutConjecture`
- `main.tex:198–205`: `BoldCutConjecture`, `ell_eq_of_boldCutConjecture`
- `main.tex:242` (Footnote 2): `smallest_counterexample_clique_or_bound`
-/

public section

namespace Papers.arxiv_2510_01791

/-! ### 1. Admissible Thresholds and Definition of $\ell_k$ -/

/-- A real number `ℓ` is an admissible average-degree half-threshold for chromatic bound `k` if
there exists an order threshold `N₀` such that every simple graph on `Fin n` (`n ≥ N₀`) with
average degree strictly less than `2 * ℓ` admits a cut of chromatic number strictly less than
`k`. -/
def IsAdmissibleThreshold (k : ℕ) (ℓ : ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.averageDegree < 2 * ℓ → G.HasSmallChromaticCut k

/-- Definitional expansion of `IsAdmissibleThreshold`. -/
theorem isAdmissibleThreshold_def (k : ℕ) (ℓ : ℝ) :
    IsAdmissibleThreshold k ℓ =
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.averageDegree < 2 * ℓ → G.HasSmallChromaticCut k := by
  rfl

@[simp, grind =]
theorem isAdmissibleThreshold_iff {k : ℕ} {ℓ : ℝ} :
    IsAdmissibleThreshold k ℓ ↔
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.averageDegree < 2 * ℓ → G.HasSmallChromaticCut k := by
  rfl

/-- Universe-polymorphic characterization of `IsAdmissibleThreshold` quantifying over all finite
vertex types `V : Type u`. -/
theorem isAdmissibleThreshold_iff_forall_fintype.{u} {k : ℕ} {ℓ : ℝ} :
    IsAdmissibleThreshold k ℓ ↔
      ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V → G.averageDegree < 2 * ℓ → G.HasSmallChromaticCut k := by
  rw [isAdmissibleThreshold_iff]
  refine ⟨fun ⟨N₀, hN₀⟩ ↦ ⟨N₀, fun V _ G _ hV havg ↦ ?_⟩,
    fun ⟨N₀, hN₀⟩ ↦ ⟨N₀, fun n hn G _ havg ↦ ?_⟩⟩
  · classical
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    let φ : G' ≃g G := ⟨e.symm, Iff.rfl⟩
    have havg' : G'.averageDegree < 2 * ℓ := by rwa [φ.averageDegree_eq]
    exact φ.hasSmallChromaticCut_iff.mp (hN₀ (Fintype.card V) hV G' havg')
  · classical
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap e
    let φ : G' ≃g G := ⟨e, Iff.rfl⟩
    have hcard : N₀ ≤ Fintype.card (ULift.{u} (Fin n)) := by simpa using hn
    have havg' : G'.averageDegree < 2 * ℓ := by rwa [φ.averageDegree_eq]
    exact φ.hasSmallChromaticCut_iff.mp (hN₀ (ULift.{u} (Fin n)) G' hcard havg')

/-- Downward monotonicity of `IsAdmissibleThreshold` in the threshold parameter `ℓ`. -/
theorem IsAdmissibleThreshold.anti {k : ℕ} {ℓ₁ ℓ₂ : ℝ} (hℓ : ℓ₁ ≤ ℓ₂)
    (h : IsAdmissibleThreshold k ℓ₂) : IsAdmissibleThreshold k ℓ₁ := by
  rw [isAdmissibleThreshold_iff] at h ⊢
  obtain ⟨N₀, hN₀⟩ := h
  exact ⟨N₀, fun n hn G _ havg ↦ hN₀ n hn G (by linarith)⟩

/-- Every nonpositive real number `ℓ ≤ 0` is vacuously admissible since `0 ≤ G.averageDegree`. -/
theorem isAdmissibleThreshold_of_nonpos {k : ℕ} {ℓ : ℝ} (hℓ : ℓ ≤ 0) :
    IsAdmissibleThreshold k ℓ := by
  rw [isAdmissibleThreshold_iff]
  refine ⟨0, fun n _ G _ havg ↦ ?_⟩
  have hnn : 0 ≤ G.averageDegree := G.averageDegree_nonneg
  linarith

/-- The set of admissible thresholds for any `k : ℕ` is nonempty (it contains `0`). -/
theorem isAdmissibleThreshold_nonempty (k : ℕ) :
    {ℓ : ℝ | IsAdmissibleThreshold k ℓ}.Nonempty :=
  ⟨0, isAdmissibleThreshold_of_nonpos le_rfl⟩

/-- The extremal threshold `ell k` ($\ell_k$), defined as the supremum of all `ℓ : ℝ` such that
every sufficiently large finite graph of average degree `< 2 * ℓ` admits a separator of chromatic
number `< k`. -/
noncomputable def ell (k : ℕ) : ℝ :=
  sSup {ℓ : ℝ | IsAdmissibleThreshold k ℓ}

/-- Definitional expansion of `ell`. -/
theorem ell_def (k : ℕ) :
    ell k = sSup {ℓ : ℝ | IsAdmissibleThreshold k ℓ} := by
  rfl

/-! ### 2. General Lower and Upper Bounds and Extremal Join Construction -/

/-- Every finite simple graph `G` on at least `k + 1` vertices (`1 ≤ k`) with average degree
strictly less than `k` contains a vertex `v` of degree at most `k - 1` whose open neighborhood is a
separator inducing a subgraph of chromatic number strictly less than `k`. -/
theorem exists_neighborhood_separator_of_averageDegree_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hV : k + 1 ≤ Fintype.card V)
    (havg : G.averageDegree < (k : ℝ)) :
    ∃ v : V, G.degree v ≤ k - 1 ∧ G.IsSeparator (G.neighborSet v) ∧
      (G.induce (G.neighborSet v)).chromaticNumber < k := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv_lt⟩ := G.exists_degree_lt_of_averageDegree_lt havg
  have hv_le : G.degree v ≤ k - 1 := by omega
  have hex_w : ∃ w ∉ G.neighborSet v, w ≠ v := by
    have hcard : (insert v (G.neighborFinset v)).card ≤ k := by
      calc (insert v (G.neighborFinset v)).card
          ≤ (G.neighborFinset v).card + 1 := Finset.card_insert_le v (G.neighborFinset v)
        _ = G.degree v + 1 := by rw [G.card_neighborFinset_eq_degree]
        _ ≤ k := by omega
    have hlt : (insert v (G.neighborFinset v)).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]
      omega
    obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_insert, G.mem_neighborFinset, not_or] at hw
    exact ⟨w, hw.2, hw.1⟩
  refine ⟨v, hv_le,
    SimpleGraph.isSeparator_neighborSet Set.Subset.rfl G.notMem_neighborSet_self hex_w, ?_⟩
  calc (G.induce (G.neighborSet v)).chromaticNumber
      ≤ Fintype.card (G.neighborSet v) := SimpleGraph.chromaticNumber_le_card
    _ = G.degree v := by rw [G.card_neighborSet_eq_degree]
    _ < k := by exact_mod_cast hv_lt

/-- The threshold `(k : ℝ) / 2` is admissible for every `k : ℕ`. -/
theorem isAdmissibleThreshold_half (k : ℕ) : IsAdmissibleThreshold k ((k : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using isAdmissibleThreshold_of_nonpos (k := 0) le_rfl
  · rw [isAdmissibleThreshold_iff]
    refine ⟨k + 1, fun n hn G _ havg ↦ ?_⟩
    have hV : k + 1 ≤ Fintype.card (Fin n) := by simpa using hn
    have havg' : G.averageDegree < (k : ℝ) := by linarith
    obtain ⟨v, -, hsep, hchi⟩ := exists_neighborhood_separator_of_averageDegree_lt hk hV havg'
    exact SimpleGraph.hasSmallChromaticCut_iff.mpr ⟨G.neighborSet v, hsep, hchi⟩

/-- Canonical vertex equivalence between `Fin k ⊕ Fin (n - k)` and `Fin n` for `k ≤ n`. -/
private def figVertEquiv (k n : ℕ) (hkn : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))

/-- The `n`-vertex extremal graph (`k ≤ n`) obtained by joining a `k`-clique completely to an
independent set of size `n - k`, transported from `SimpleGraph.cliqueJoinIndep k (n - k)` to
`Fin n` along `finSumFinEquiv` and `finCongr`. -/
def figGraph (k n : ℕ) (hkn : k ≤ n) : SimpleGraph (Fin n) :=
  (SimpleGraph.cliqueJoinIndep k (n - k)).comap
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))).symm

/-- Definitional expansion of `figGraph`. -/
theorem figGraph_def (k n : ℕ) (hkn : k ≤ n) :
    figGraph k n hkn =
      (SimpleGraph.cliqueJoinIndep k (n - k)).comap
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))).symm := by
  rfl

/-- Decidable adjacency instance on `figGraph k n hkn`. -/
instance instDecidableRelFigGraphAdj (k n : ℕ) (hkn : k ≤ n) :
    DecidableRel (figGraph k n hkn).Adj := by
  rw [figGraph_def]; infer_instance

/-- Graph isomorphism between `SimpleGraph.cliqueJoinIndep k (n - k)` and `figGraph k n hkn`. -/
def figGraphIso (k n : ℕ) (hkn : k ≤ n) :
    SimpleGraph.cliqueJoinIndep k (n - k) ≃g figGraph k n hkn where
  toEquiv := figVertEquiv k n hkn
  map_rel_iff' := fun {x y} ↦ by
    rw [figGraph_def]
    change (SimpleGraph.cliqueJoinIndep k (n - k)).Adj
      ((figVertEquiv k n hkn).symm (figVertEquiv k n hkn x))
      ((figVertEquiv k n hkn).symm (figVertEquiv k n hkn y)) ↔ _
    simp

@[simp, grind =]
theorem figGraph_adj {k n : ℕ} (hkn : k ≤ n) {u v : Fin n} :
    (figGraph k n hkn).Adj u v ↔ u ≠ v ∧ (u.val < k ∨ v.val < k) := by
  let φ := figGraphIso k n hkn
  have hu : u = φ (φ.symm u) := (φ.apply_symm_apply u).symm
  have hv : v = φ (φ.symm v) := (φ.apply_symm_apply v).symm
  have hval_inl : ∀ i : Fin k, (φ (Sum.inl i)).val = i.val := fun i ↦ by
    simp [φ, figGraphIso, figVertEquiv]
  have hval_inr : ∀ a : Fin (n - k), (φ (Sum.inr a)).val = k + a.val := fun a ↦ by
    simp [φ, figGraphIso, figVertEquiv]
  rw [hu, hv, φ.map_rel_iff]
  rcases φ.symm u with i | a <;> rcases φ.symm v with j | b
  · simp [φ.injective.ne_iff, hval_inl, i.isLt]
  · simp [hval_inl, i.isLt]
  · simp [hval_inl, j.isLt]
  · simp [φ.injective.ne_iff, hval_inr]

/-- Twice the number of edges of `figGraph k n hkn` equals `2 * k * n - k * (k + 1)`. -/
theorem two_mul_card_edgeFinset_figGraph {k n : ℕ} (hkn : k ≤ n) :
    2 * (figGraph k n hkn).edgeFinset.card = 2 * k * n - k * (k + 1) := by
  rw [← (figGraphIso k n hkn).card_edgeFinset_eq]
  exact SimpleGraph.two_mul_card_edgeFinset_cliqueJoinIndep hkn

/-- Exact real edge count of `figGraph k n hkn`: `k * n - k * (k + 1) / 2`. -/
theorem card_edgeFinset_figGraph {k n : ℕ} (hkn : k ≤ n) :
    ((figGraph k n hkn).edgeFinset.card : ℝ) =
      (k : ℝ) * (n : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  have h2 := two_mul_card_edgeFinset_figGraph hkn
  have hle : k * (k + 1) ≤ 2 * k * n := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · calc k * (k + 1) ≤ k * (2 * n) := Nat.mul_le_mul_left k (by omega)
        _ = 2 * k * n := by ring
  have hsub : ((2 * (figGraph k n hkn).edgeFinset.card : ℕ) : ℝ) =
      ((2 * k * n - k * (k + 1) : ℕ) : ℝ) := congrArg Nat.cast h2
  rw [Nat.cast_sub hle] at hsub
  push_cast at hsub
  linarith

/-- For `1 ≤ k` and `k ≤ n`, `figGraph k n hkn` has average degree strictly less than `2 * k`. -/
theorem averageDegree_figGraph_lt {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (figGraph k n hkn).averageDegree < 2 * (k : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [SimpleGraph.averageDegree_def, Fintype.card_fin, div_lt_iff₀ hn_pos,
    card_edgeFinset_figGraph hkn]
  nlinarith

/-- Every separator `X` of `figGraph k n hkn` contains a `k`-clique `K ⊆ X` and induces a subgraph
of chromatic number at least `k`. -/
theorem figGraph_separator_contains_clique {k n : ℕ} (hkn : k ≤ n) {X : Set (Fin n)}
    (hsep : (figGraph k n hkn).IsSeparator X) :
    (∃ K : Finset (Fin n), (K : Set (Fin n)) ⊆ X ∧ (figGraph k n hkn).IsNClique k K) ∧
      (k : ℕ∞) ≤ ((figGraph k n hkn).induce X).chromaticNumber := by
  let φ := figGraphIso k n hkn
  let Y : Set (Fin k ⊕ Fin (n - k)) := φ.symm '' X
  have hXY : φ '' Y = X := by ext v; simp [Y, φ.apply_symm_apply]
  have hsepY : (SimpleGraph.cliqueJoinIndep k (n - k)).IsSeparator Y :=
    φ.isSeparator_iff.mp (hXY.symm ▸ hsep)
  have hmem : ∀ i : Fin k, φ (Sum.inl i) ∈ X := fun i ↦ by
    rw [← hXY]; exact ⟨Sum.inl i, SimpleGraph.mem_of_isSeparator_cliqueJoinIndep hsepY i, rfl⟩
  let emb : Fin k ↪ Fin n :=
    ⟨fun i ↦ φ (Sum.inl i), fun _ _ hij ↦ Sum.inl_injective (φ.injective hij)⟩
  let K : Finset (Fin n) := Finset.univ.map emb
  refine ⟨⟨K, fun v hv ↦ ?_, ?_, by simp [K]⟩, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv; exact hmem i
  · intro u hu v hv huv
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hv
    have hij : i ≠ j := fun h ↦ huv (congrArg emb h)
    exact φ.map_rel_iff.mpr ((SimpleGraph.cliqueJoinIndep_adj_inl (k := k) (m := n - k)).mpr hij)
  · let f : (⊤ : SimpleGraph (Fin k)) →g (figGraph k n hkn).induce X :=
      { toFun := fun i ↦ ⟨emb i, hmem i⟩
        map_rel' := fun {i j} hij ↦
          φ.map_rel_iff.mpr ((SimpleGraph.cliqueJoinIndep_adj_inl (k := k) (m := n - k)).mpr hij) }
    simpa using SimpleGraph.chromaticNumber_mono_of_hom f

/-- `figGraph k n hkn` admits no cut of chromatic number strictly less than `k`. -/
theorem not_hasSmallChromaticCut_figGraph {k n : ℕ} (hkn : k ≤ n) :
    ¬ (figGraph k n hkn).HasSmallChromaticCut k := by
  rw [SimpleGraph.hasSmallChromaticCut_iff]
  rintro ⟨X, hsep, hchi⟩
  exact (figGraph_separator_contains_clique hkn hsep).2.not_gt hchi

/-- For `1 ≤ k`, `(k : ℝ)` itself is not an admissible threshold because `figGraph k n` has
average degree strictly less than `2 * k` and no cut of chromatic number `< k`. -/
theorem not_isAdmissibleThreshold_self {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsAdmissibleThreshold k (k : ℝ) := by
  rw [isAdmissibleThreshold_iff]
  rintro ⟨N₀, hN₀⟩
  exact not_hasSmallChromaticCut_figGraph (le_max_right N₀ k)
    (hN₀ (max N₀ k) (le_max_left N₀ k) (figGraph k (max N₀ k) (le_max_right N₀ k))
      (averageDegree_figGraph_lt hk (le_max_right N₀ k)))

/-- No real number `ℓ > k` is an admissible threshold for `k`. -/
theorem not_isAdmissibleThreshold_of_gt (k : ℕ) {ℓ : ℝ} (hℓ : (k : ℝ) < ℓ) :
    ¬ IsAdmissibleThreshold k ℓ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [isAdmissibleThreshold_iff]
    rintro ⟨N₀, hN₀⟩
    have havg : (⊥ : SimpleGraph (Fin N₀)).averageDegree < 2 * ℓ := by
      rw [SimpleGraph.averageDegree_bot]; linarith
    exact SimpleGraph.not_hasSmallChromaticCut_zero _ (hN₀ N₀ le_rfl ⊥ havg)
  · exact fun hadm ↦ not_isAdmissibleThreshold_self hk (hadm.anti hℓ.le)

/-- The set of admissible thresholds for `k` is bounded above (by `k`). -/
theorem isAdmissibleThreshold_bddAbove (k : ℕ) :
    BddAbove {ℓ : ℝ | IsAdmissibleThreshold k ℓ} :=
  ⟨(k : ℝ), fun _ hℓ ↦ by by_contra! hgt; exact not_isAdmissibleThreshold_of_gt k hgt hℓ⟩

/-- Every admissible threshold `ℓ` for `k` is at most `ell k`. -/
theorem le_ell_of_isAdmissibleThreshold {k : ℕ} {ℓ : ℝ} (h : IsAdmissibleThreshold k ℓ) :
    ℓ ≤ ell k :=
  le_csSup (isAdmissibleThreshold_bddAbove k) h

/-- Non-strict upper-bound criterion for `ell k`: if there exist arbitrarily large finite graphs of
average degree at most `2 * ℓ` having no cut of chromatic number strictly less than `k`, then
`ell k ≤ ℓ`. -/
theorem ell_le_of_forall_exists_counterexample_le {k : ℕ} {ℓ : ℝ}
    (h : ∀ N : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      N ≤ n ∧ G.averageDegree ≤ 2 * ℓ ∧ ¬ G.HasSmallChromaticCut k) :
    ell k ≤ ℓ := by
  rw [ell_def]
  refine csSup_le (isAdmissibleThreshold_nonempty k) fun ℓ' hℓ' ↦ ?_
  by_contra! hlt
  obtain ⟨N₀, hN₀⟩ := isAdmissibleThreshold_iff.mp hℓ'
  obtain ⟨n, G, inst, hn, havg, hnocut⟩ := h N₀
  exact hnocut (@hN₀ n hn G inst (by linarith))

/-- Strict upper-bound criterion for `ell k`: if there exist arbitrarily large finite graphs of
average degree strictly less than `2 * ℓ` having no cut of chromatic number strictly less than `k`,
then `ell k ≤ ℓ`. -/
theorem ell_le_of_forall_exists_counterexample {k : ℕ} {ℓ : ℝ}
    (h : ∀ N : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      N ≤ n ∧ G.averageDegree < 2 * ℓ ∧ ¬ G.HasSmallChromaticCut k) :
    ell k ≤ ℓ :=
  ell_le_of_forall_exists_counterexample_le fun N ↦ by
    obtain ⟨n, G, inst, hn, havg, hnocut⟩ := h N
    exact ⟨n, G, inst, hn, havg.le, hnocut⟩

/-- General lower bound `(k : ℝ) / 2 ≤ ell k`. -/
theorem half_le_ell (k : ℕ) : (k : ℝ) / 2 ≤ ell k :=
  le_ell_of_isAdmissibleThreshold (isAdmissibleThreshold_half k)

/-- General upper bound `ell k ≤ (k : ℝ)`. -/
theorem ell_le_self (k : ℕ) : ell k ≤ (k : ℝ) := by
  rw [ell_def]
  exact csSup_le (isAdmissibleThreshold_nonempty k) fun _ hℓ ↦ by
    by_contra! hgt; exact not_isAdmissibleThreshold_of_gt k hgt hℓ

/-! ### 3. Small Cases ($k = 0, 1, 2, 3$) and Motivating Conjectures -/

/-- Helper bridge from a linear edge-count threshold `|E(G)| < ℓ₀ * n - c` (`n ≥ N₁`) to the
asymptotic average-degree lower bound `ℓ₀ ≤ ell k`. -/
private lemma le_ell_of_edge_threshold {k N₁ : ℕ} {ℓ₀ c : ℝ}
    (h : ∀ n ≥ N₁, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (G.edgeFinset.card : ℝ) < ℓ₀ * (n : ℝ) - c → G.HasSmallChromaticCut k) :
    ℓ₀ ≤ ell k := by
  by_contra! hlt
  let ℓ : ℝ := (ell k + ℓ₀) / 2
  have hℓ_gt : ell k < ℓ := by dsimp [ℓ]; linarith
  have hℓ_lt : ℓ < ℓ₀ := by dsimp [ℓ]; linarith
  let ε : ℝ := ℓ₀ - ℓ
  have hε : 0 < ε := sub_pos.mpr hℓ_lt
  obtain ⟨M, hM⟩ := exists_nat_gt (|c| / ε)
  have hc_le : c ≤ ε * (M : ℝ) := by linarith [(div_lt_iff₀ hε).mp hM, le_abs_self c]
  have hadm : IsAdmissibleThreshold k ℓ := by
    rw [isAdmissibleThreshold_iff]
    refine ⟨max (max N₁ 1) M, fun n hn G _ havg ↦ ?_⟩
    have hn_N₁ : N₁ ≤ n := (le_trans (le_max_left N₁ 1) (le_max_left _ M)).trans hn
    have hn_one : 1 ≤ n := (le_trans (le_max_right N₁ 1) (le_max_left _ M)).trans hn
    have hn_M : M ≤ n := (le_max_right (max N₁ 1) M).trans hn
    have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_one
    have heq := G.averageDegree_mul_card_eq_two_mul_card_edgeFinset
    rw [Fintype.card_fin] at heq
    have hlt_mul : G.averageDegree * (n : ℝ) < 2 * ℓ * (n : ℝ) :=
      mul_lt_mul_of_pos_right havg (Nat.cast_pos.mpr hn_one)
    have hc_n : c ≤ ε * (n : ℝ) :=
      hc_le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn_M) hε.le)
    have hdiff : ℓ * (n : ℝ) = ℓ₀ * (n : ℝ) - ε * (n : ℝ) := by dsimp [ε]; ring
    exact h n hn_N₁ G (by linarith)
  exact (le_ell_of_isAdmissibleThreshold hadm).not_gt hℓ_gt

/-- Exact threshold at `k = 0`: `ell 0 = 0`. -/
theorem ell_zero_eq : ell 0 = 0 :=
  le_antisymm (by simpa using ell_le_self 0) (by simpa using half_le_ell 0)

/-- For `3 ≤ n`, the cycle graph `SimpleGraph.cycleGraph n` has average degree `2`. -/
private lemma averageDegree_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).averageDegree = 2 := by
  rw [SimpleGraph.averageDegree_def, SimpleGraph.card_edgeFinset_cycleGraph_of_three_le hn,
    Fintype.card_fin, mul_div_cancel_right₀ 2 (Nat.cast_ne_zero.mpr (by omega))]

/-- Exact threshold at `k = 1`: `ell 1 = 1`, proved via the `< n - 1` disconnectedness bound and
the cycle-graph sharpness witness `SimpleGraph.cycleGraph n` (`3 ≤ n`) of average degree `2`. -/
theorem ell_one_eq : ell 1 = 1 := by
  refine le_antisymm (ell_le_of_forall_exists_counterexample_le fun N ↦ ?_) ?_
  · refine ⟨max N 3, SimpleGraph.cycleGraph (max N 3), inferInstance, le_max_left N 3, ?_,
      SimpleGraph.not_hasSmallChromaticCut_one_cycleGraph _⟩
    rw [averageDegree_cycleGraph_of_three_le (le_max_right N 3)]; norm_num
  · refine le_ell_of_edge_threshold (N₁ := 2) (c := 1) fun n hn G _ hedge ↦ ?_
    have hedge_nat : G.edgeFinset.card < Fintype.card (Fin n) - 1 := by
      rw [Fintype.card_fin]
      have hcast : ((n - 1 : ℕ) : ℝ) = 1 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, one_mul]
      exact_mod_cast hedge.trans_eq hcast.symm
    exact SimpleGraph.hasSmallChromaticCut_one_of_card_edgeFinset_lt (by simpa using hn) hedge_nat

/-- Chen–Yu's stable-cut edge-density theorem and sharpness (`k = 2`): every finite simple graph
`G` with `|E(G)| < 2 * |V(G)| - 3` admits an independent separator (`HasSmallChromaticCut 2`),
whereas for every `n ≥ 2` there exists an `n`-vertex graph with `2 * n - 3` edges and no cut of
chromatic number strictly less than `2`. -/
theorem thm_k_eq_two.{u} :
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (G.edgeFinset.card : ℝ) < 2 * (Fintype.card V : ℝ) - 3 →
        (∃ X : Set V, G.IsSeparator X ∧ G.IsIndepSet X) ∧ G.HasSmallChromaticCut 2) ∧
    (∀ n ≥ 2, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      (G.edgeFinset.card : ℝ) = 2 * (n : ℝ) - 3 ∧ ¬ G.HasSmallChromaticCut 2) := by
  refine ⟨fun {V} _ G _ hedge ↦ ?_, fun n hn ↦ ?_⟩
  · have hcard2 : 2 ≤ Fintype.card V := by
      by_contra! hlt
      have hle1 : (Fintype.card V : ℝ) ≤ 1 := by exact_mod_cast (by omega : Fintype.card V ≤ 1)
      linarith [Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]
    have hedge_nat : G.edgeFinset.card < 2 * Fintype.card V - 3 := by
      have hcast : ((2 * Fintype.card V - 3 : ℕ) : ℝ) = 2 * (Fintype.card V : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ 2 * Fintype.card V)]; push_cast; ring
      exact_mod_cast hedge.trans_eq hcast.symm
    have hex := SimpleGraph.exists_isIndepSet_separator_of_card_edgeFinset_lt hedge_nat
    exact ⟨hex, SimpleGraph.hasSmallChromaticCut_two_iff.mpr hex⟩
  · refine ⟨figGraph 2 n hn, inferInstance, ?_, not_hasSmallChromaticCut_figGraph hn⟩
    rw [card_edgeFinset_figGraph hn]; norm_num

/-- Exact threshold at `k = 2`: `ell 2 = 2`. -/
theorem ell_two_eq : ell 2 = 2 := by
  refine le_antisymm (by simpa using ell_le_self 2) ?_
  refine le_ell_of_edge_threshold (N₁ := 2) (c := 3) fun n _ G _ hedge ↦ ?_
  exact (thm_k_eq_two.1 G (by rwa [Fintype.card_fin])).2

/-- Extremal construction for `k = 3`: for every `n ≥ 3`, there exists a simple graph on `Fin n`
with `3 * n - 6` edges and no bipartite cut (`¬ G.HasSmallChromaticCut 3`). -/
theorem exists_no_bipartite_cut_eq_three_mul_sub_six {n : ℕ} (hn : 3 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.edgeFinset.card = 3 * n - 6 ∧ ¬ G.HasSmallChromaticCut 3 := by
  refine ⟨figGraph 3 n hn, inferInstance, ?_, not_hasSmallChromaticCut_figGraph hn⟩
  have hreal := card_edgeFinset_figGraph (k := 3) (n := n) hn
  have hcast : ((3 * n - 6 : ℕ) : ℝ) = (3 : ℝ) * (n : ℝ) - (3 : ℝ) * ((3 : ℝ) + 1) / 2 := by
    rw [Nat.cast_sub (by omega : 6 ≤ 3 * n)]; push_cast; norm_num
  exact_mod_cast hreal.trans hcast.symm

/-- Conditional threshold at `k = 3`: assuming `SimpleGraph.BipartiteCutConjecture`, `ell 3 = 3`. -/
theorem ell_three_eq_of_bipartiteCutConjecture (h : SimpleGraph.BipartiteCutConjecture) :
    ell 3 = 3 := by
  refine le_antisymm (by simpa using ell_le_self 3) ?_
  refine le_ell_of_edge_threshold (N₁ := 2) (c := 6) fun n hn G _ hedge ↦ ?_
  have hedge_nat : G.edgeFinset.card < 3 * Fintype.card (Fin n) - 6 := by
    rw [Fintype.card_fin]
    have hcast : ((3 * n - 6 : ℕ) : ℝ) = 3 * (n : ℝ) - 6 := by
      rw [Nat.cast_sub (by omega : 6 ≤ 3 * n)]; push_cast; ring
    exact_mod_cast hedge.trans_eq hcast.symm
  exact SimpleGraph.bipartiteCutConjecture_iff.mp h (Fin n) G hedge_nat

/-- The general edge-density conjecture (disproved asymptotically by the main theorem): for every
`k : ℕ`, `n ≥ k`, and `G : SimpleGraph (Fin n)` with `|E(G)| < k * n - k * (k + 1) / 2`, `G`
admits a separator of chromatic number strictly less than `k`. -/
def BoldCutConjecture : Prop :=
  ∀ (k : ℕ) (n : ℕ), k ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (G.edgeFinset.card : ℝ) < (k : ℝ) * (n : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 →
      G.HasSmallChromaticCut k

/-- Definitional expansion of `BoldCutConjecture`. -/
theorem boldCutConjecture_def :
    BoldCutConjecture =
      ∀ (k : ℕ) (n : ℕ), k ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (G.edgeFinset.card : ℝ) < (k : ℝ) * (n : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 →
          G.HasSmallChromaticCut k := by
  rfl

@[simp, grind =]
theorem boldCutConjecture_iff :
    BoldCutConjecture ↔
      ∀ (k : ℕ) (n : ℕ), k ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (G.edgeFinset.card : ℝ) < (k : ℝ) * (n : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 →
          G.HasSmallChromaticCut k := by
  rfl

/-- Universe-polymorphic equivalence for `BoldCutConjecture` quantifying over arbitrary finite
vertex types `V : Type u`. -/
theorem boldCutConjecture_iff_forall_fintype.{u} :
    BoldCutConjecture ↔
      ∀ (k : ℕ) (V : Type u) [Fintype V], k ≤ Fintype.card V →
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
          (G.edgeFinset.card : ℝ) <
            (k : ℝ) * (Fintype.card V : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 →
            G.HasSmallChromaticCut k := by
  rw [boldCutConjecture_iff]
  refine ⟨fun h k V _ hkV G _ hedge ↦ ?_, fun h k n hkn G _ hedge ↦ ?_⟩
  · classical
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    let φ : G' ≃g G := ⟨e.symm, Iff.rfl⟩
    have hedge' : (G'.edgeFinset.card : ℝ) <
        (k : ℝ) * (Fintype.card V : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 := by
      rwa [φ.card_edgeFinset_eq]
    exact φ.hasSmallChromaticCut_iff.mp (h k (Fintype.card V) hkV G' hedge')
  · classical
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap e
    let φ : G' ≃g G := ⟨e, Iff.rfl⟩
    have hkV : k ≤ Fintype.card (ULift.{u} (Fin n)) := by simpa using hkn
    have hedge' : (G'.edgeFinset.card : ℝ) <
        (k : ℝ) * (Fintype.card (ULift.{u} (Fin n)) : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 := by
      rw [φ.card_edgeFinset_eq, Fintype.card_ulift, Fintype.card_fin]; exact hedge
    exact φ.hasSmallChromaticCut_iff.mp (h k (ULift.{u} (Fin n)) hkV G' hedge')

/-- Assuming `BoldCutConjecture`, `ell k = k` holds for every `k : ℕ`. -/
theorem ell_eq_of_boldCutConjecture (h : BoldCutConjecture) (k : ℕ) :
    ell k = (k : ℝ) :=
  le_antisymm (ell_le_self k) <|
    le_ell_of_edge_threshold (N₁ := k) (c := (k : ℝ) * ((k : ℝ) + 1) / 2)
      fun n hkn G _ hedge ↦ boldCutConjecture_iff.mp h k n hkn G hedge

/-! ### 4. Minimal Counterexample Quotient Reduction -/

/-- In a vertex-minimal graph `G` on `Fin n` satisfying `c < ℓ * n - |E(G)|` and admitting no cut
of chromatic number strictly less than `k`, identifying the color classes of an optimal coloring of
`G[X]` into single vertices shows that every subset `X : Finset (Fin n)` is either a clique in `G`
or satisfies `ℓ * t - t * (t - 1) / 2 < ℓ * |X| - |E(G[X])|`, where
`t = (G.induce X).chromaticNumber.toNat`. -/
theorem smallest_counterexample_clique_or_bound {k n : ℕ} {ℓ c : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : c < ℓ * (n : ℝ) - (G.edgeFinset.card : ℝ))
    (hnocut : ¬ G.HasSmallChromaticCut k)
    (hmin : ∀ m < n, ∀ (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj],
      c < ℓ * (m : ℝ) - (G'.edgeFinset.card : ℝ) → G'.HasSmallChromaticCut k)
    (X : Finset (Fin n)) :
    let t := (G.induce (X : Set (Fin n))).chromaticNumber.toNat
    G.IsClique (X : Set (Fin n)) ∨
      ℓ * (t : ℝ) - (t : ℝ) * ((t : ℝ) - 1) / 2 <
        ℓ * (X.card : ℝ) - ((G.induce (X : Set (Fin n))).edgeFinset.card : ℝ) := by
  intro t
  by_cases hcliq : G.IsClique (X : Set (Fin n))
  · exact Or.inl hcliq
  refine Or.inr ?_
  set eG : ℕ := G.edgeFinset.card with heG_def
  set eX : ℕ := (G.induce (X : Set (Fin n))).edgeFinset.card with heX_def
  classical
  let SX : Set (Fin n) := (X : Set (Fin n))
  let HX : SimpleGraph SX := G.induce SX
  have heG_eq : G.edgeFinset.card = eG := by rw [heG_def, SimpleGraph.edgeFinset_card]
  have heX_eq : HX.edgeFinset.card = eX := by rw [heX_def, SimpleGraph.edgeFinset_card]
  have hcard_SX : Fintype.card SX = X.card := Fintype.card_coe X
  have hc_t : HX.Colorable t := HX.colorable_chromaticNumber_of_fintype
  have hchi_le : HX.chromaticNumber ≤ (X.card : ℕ∞) := by
    simpa [hcard_SX] using (SimpleGraph.chromaticNumber_le_card (G := HX))
  have hchi_ne_top : HX.chromaticNumber ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hchi_le (ENat.natCast_lt_top X.card))
  have ht_coe : (t : ℕ∞) = HX.chromaticNumber := ENat.natCast_toNat hchi_ne_top
  have ht_le_X : t ≤ X.card := by exact_mod_cast (ht_coe.trans_le hchi_le)
  have ht_ne_X : t ≠ X.card := fun hEq ↦ by
    have hchi_eq : HX.chromaticNumber = (Fintype.card SX : ℕ∞) := by rw [← ht_coe, hEq, hcard_SX]
    exact hcliq (SimpleGraph.induce_eq_top.mp (SimpleGraph.chromaticNumber_eq_card_iff.mp hchi_eq))
  have ht_lt_X : t < X.card := lt_of_le_of_ne ht_le_X ht_ne_X
  have ht_pos : 1 ≤ t := by
    by_contra! ht0
    have hempty : IsEmpty SX := SimpleGraph.colorable_zero_iff.mp ((by omega : t = 0) ▸ hc_t)
    exact hcliq (SimpleGraph.IsClique.of_subsingleton fun a ha _ _ ↦ isEmptyElim (⟨a, ha⟩ : SX))
  have hX_le_n : X.card ≤ n := by simpa using Finset.card_le_univ X
  let C : HX.Coloring (Fin t) := hc_t.toColoring (by simp)
  have hC_surj : Function.Surjective C :=
    (SimpleGraph.chromaticNumber_eq_iff_forall_surjective hc_t).mp ht_coe.symm C
  let W : Type := (SXᶜ : Set (Fin n)) ⊕ Fin t
  let π : Fin n → W := fun v ↦ if hv : v ∈ SX then Sum.inr (C ⟨v, hv⟩) else Sum.inl ⟨v, hv⟩
  have hπ_in : ∀ {v : Fin n} (hv : v ∈ SX), π v = Sum.inr (C ⟨v, hv⟩) := fun hv ↦ by
    dsimp only [π]; split_ifs; rfl
  have hπ_out : ∀ {v : Fin n} (hv : v ∉ SX), π v = Sum.inl ⟨v, hv⟩ := fun hv ↦ by
    dsimp only [π]; split_ifs; rfl
  have hπ_surj : Function.Surjective π := by
    rintro (⟨v, hv⟩ | i)
    · exact ⟨v, hπ_out hv⟩
    · obtain ⟨⟨v, hv⟩, hCv⟩ := hC_surj i
      exact ⟨v, (hπ_in hv).trans (congrArg Sum.inr hCv)⟩
  have hπ_ne_of_adj : ∀ {u v : Fin n}, G.Adj u v → π u ≠ π v := by
    intro u v hadj hEq
    by_cases hu : u ∈ SX <;> by_cases hv : v ∈ SX
    · rw [hπ_in hu, hπ_in hv] at hEq
      exact C.valid (show HX.Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj) (Sum.inr.inj hEq)
    · rw [hπ_in hu, hπ_out hv] at hEq; nomatch hEq
    · rw [hπ_out hu, hπ_in hv] at hEq; nomatch hEq
    · rw [hπ_out hu, hπ_out hv] at hEq
      exact hadj.ne (congrArg Subtype.val (Sum.inl.inj hEq))
  let H : SimpleGraph W :=
    { Adj := fun a b ↦ a ≠ b ∧ ∃ u v : Fin n, π u = a ∧ π v = b ∧ G.Adj u v
      symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ ↦ ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let πHom : G →g H :=
    { toFun := π, map_rel' := fun {u v} hadj ↦ ⟨hπ_ne_of_adj hadj, u, v, rfl, rfl, hadj⟩ }
  have hH_nocut : ¬ H.HasSmallChromaticCut k := by
    rw [SimpleGraph.hasSmallChromaticCut_iff]
    rintro ⟨Y, hYsep, hYchi⟩
    let Z : Set (Fin n) := π ⁻¹' Y
    have hZsep : G.IsSeparator Z := by
      rw [SimpleGraph.isSeparator_iff] at hYsep ⊢
      intro hprec
      apply hYsep
      intro a b
      obtain ⟨u, hu⟩ := hπ_surj a.1
      obtain ⟨v, hv⟩ := hπ_surj b.1
      have huZ : u ∈ Zᶜ := fun hZ ↦ a.2 (hu ▸ hZ)
      have hvZ : v ∈ Zᶜ := fun hZ ↦ b.2 (hv ▸ hZ)
      let fCompl : G.induce Zᶜ →g H.induce Yᶜ :=
        { toFun := fun x ↦ ⟨π x.1, x.2⟩, map_rel' := fun hadj ↦ πHom.map_rel hadj }
      obtain ⟨p⟩ := hprec ⟨u, huZ⟩ ⟨v, hvZ⟩
      have hreach := (p.map fCompl).reachable
      have ha_eq : fCompl ⟨u, huZ⟩ = a := Subtype.ext hu
      have hb_eq : fCompl ⟨v, hvZ⟩ = b := Subtype.ext hv
      rwa [ha_eq, hb_eq] at hreach
    let fZ : G.induce Z →g H.induce Y :=
      { toFun := fun x ↦ ⟨π x.1, x.2⟩, map_rel' := fun hadj ↦ πHom.map_rel hadj }
    have hZchi : (G.induce Z).chromaticNumber < k :=
      (SimpleGraph.chromaticNumber_mono_of_hom fZ).trans_lt hYchi
    exact hnocut (SimpleGraph.hasSmallChromaticCut_iff.mpr ⟨Z, hZsep, hZchi⟩)
  have hcard_compl : Fintype.card (SXᶜ : Set (Fin n)) = n - X.card := by
    rw [← Set.toFinset_card, Set.toFinset_compl, Finset.toFinset_coe, Finset.card_compl,
      Fintype.card_fin]
  let m : ℕ := Fintype.card W
  have hm_eq : m = n - X.card + t := by
    dsimp [m, W]; rw [Fintype.card_sum, hcard_compl, Fintype.card_fin]
  have hm_lt : m < n := by omega
  let eW : W ≃ Fin m := Fintype.equivFin W
  let G' : SimpleGraph (Fin m) := H.comap eW.symm
  let φ : G' ≃g H := ⟨eW.symm, Iff.rfl⟩
  have hG'_nocut : ¬ G'.HasSmallChromaticCut k := fun h ↦ hH_nocut (φ.hasSmallChromaticCut_iff.mp h)
  have hH_pot_le : ℓ * (m : ℝ) - (H.edgeFinset.card : ℝ) ≤ c := by
    by_contra! hgt
    have hG'_gt : c < ℓ * (m : ℝ) - (G'.edgeFinset.card : ℝ) := by rwa [φ.card_edgeFinset_eq]
    exact hG'_nocut (hmin m hm_lt G' hG'_gt)
  let EX : Finset (Sym2 (Fin n)) := HX.edgeFinset.image (Sym2.map Subtype.val)
  have hEX_card : EX.card = HX.edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hEX_sub : EX ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    exact G.mem_edgeFinset.mpr (HX.mem_edgeFinset.mp hab)
  have hsdiff_G : (G.edgeFinset \ EX).card + HX.edgeFinset.card = G.edgeFinset.card := by
    rw [← hEX_card]; exact Finset.card_sdiff_add_card_eq_card hEX_sub
  let Einr : Finset (Sym2 W) := (⊤ : SimpleGraph (Fin t)).edgeFinset.image (Sym2.map Sum.inr)
  have hEinr_card : Einr.card = t.choose 2 := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective Sum.inr_injective)]
    simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin t)
  have hsdiff_H_sub : H.edgeFinset \ Einr ⊆ (G.edgeFinset \ EX).image (Sym2.map π) := by
    intro e he
    obtain ⟨heH, heNotInr⟩ := Finset.mem_sdiff.mp he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hne, u, v, hu, hv, hadj⟩ := H.mem_edgeFinset.mp heH
      refine Finset.mem_image.mpr
        ⟨s(u, v), Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr hadj, ?_⟩, by simp [hu, hv]⟩
      intro huvEX
      obtain ⟨⟨x, y⟩, -, hxyEq⟩ := Finset.mem_image.mp huvEX
      have hmem : u ∈ SX ∧ v ∈ SX := by
        change s(x.1, y.1) = s(u, v) at hxyEq
        rcases Sym2.eq_iff.mp hxyEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨x.2, y.2⟩
        · exact ⟨y.2, x.2⟩
      have ha_inr : a = Sum.inr (C ⟨u, hmem.1⟩) := hu.symm.trans (hπ_in hmem.1)
      have hb_inr : b = Sum.inr (C ⟨v, hmem.2⟩) := hv.symm.trans (hπ_in hmem.2)
      have hCne : C ⟨u, hmem.1⟩ ≠ C ⟨v, hmem.2⟩ := fun hC ↦
        hne (ha_inr.trans ((congrArg Sum.inr hC).trans hb_inr.symm))
      exact heNotInr (Finset.mem_image.mpr ⟨s(C ⟨u, hmem.1⟩, C ⟨v, hmem.2⟩),
        (⊤ : SimpleGraph (Fin t)).mem_edgeFinset.mpr hCne, by simp [ha_inr, hb_inr]⟩)
  have hH_edges_le : H.edgeFinset.card ≤ (G.edgeFinset \ EX).card + t.choose 2 := by
    have hunion : H.edgeFinset ⊆ (H.edgeFinset \ Einr) ∪ Einr := fun e he ↦
      if h : e ∈ Einr then Finset.mem_union_right _ h
      else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, h⟩)
    calc H.edgeFinset.card
        ≤ ((H.edgeFinset \ Einr) ∪ Einr).card := Finset.card_le_card hunion
      _ ≤ (H.edgeFinset \ Einr).card + Einr.card := Finset.card_union_le _ _
      _ ≤ ((G.edgeFinset \ EX).image (Sym2.map π)).card + t.choose 2 := by
          rw [hEinr_card]; exact Nat.add_le_add_right (Finset.card_le_card hsdiff_H_sub) _
      _ ≤ (G.edgeFinset \ EX).card + t.choose 2 := Nat.add_le_add_right Finset.card_image_le _
  have hH_HX_le : H.edgeFinset.card + eX ≤ eG + t.choose 2 := by omega
  have hH_HX_real :
      (H.edgeFinset.card : ℝ) + (eX : ℝ) ≤ (eG : ℝ) + (t.choose 2 : ℝ) := by
    exact_mod_cast hH_HX_le
  have hchoose_real : (t.choose 2 : ℝ) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
    have h2 : 2 * t.choose 2 = t * (t - 1) :=
      Nat.choose_two_right t ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
    have h2r : (2 : ℝ) * (t.choose 2 : ℝ) = (t : ℝ) * ((t - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_sub ht_pos, Nat.cast_one] at h2r
    linarith
  have hm_real : (m : ℝ) = (n : ℝ) - (X.card : ℝ) + (t : ℝ) := by
    rw [hm_eq, Nat.cast_add, Nat.cast_sub hX_le_n]
  have hH_pot_exp :
      ℓ * (n : ℝ) - ℓ * (X.card : ℝ) + ℓ * (t : ℝ) - (H.edgeFinset.card : ℝ) ≤ c := by
    rw [hm_real] at hH_pot_le
    linarith [show ℓ * ((n : ℝ) - (X.card : ℝ) + (t : ℝ)) =
      ℓ * (n : ℝ) - ℓ * (X.card : ℝ) + ℓ * (t : ℝ) by ring]
  linarith

end Papers.arxiv_2510_01791
