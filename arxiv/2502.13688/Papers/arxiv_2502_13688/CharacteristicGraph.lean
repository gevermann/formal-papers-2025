module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Reza Deylam Salehi, Vijith Kumar
   Kizhakke Purakkal, Derya Malak, "Non-Linear Function Computation Broadcast", arXiv:2502.13688
   (v1), https://arxiv.org/abs/2502.13688v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.GraphEntropy.OrProduct
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2502_13688.InfoCalculus

/-!
# Characteristic Graphs, Union Broadcast Graphs, and Broadcast Models

This module formalizes Section II of Deylam Salehi, Kizhakke Purakkal, and
Malak, *Non-Linear Function Computation Broadcast* (`arXiv:2502.13688v1`):

1. **Source characteristic graphs and maximal independent sets (Definition 1)**:
   Point-to-point characteristic graph $G_f$ (`charGraph`), maximal independent sets $\Gamma(G)$
   (`maxIndepSetFinset`), extension of every independent set to a maximal independent set,
   unambiguous fiber decoding on independent sets, and the Orlitsky–Roche point-to-point rate
   functional (`pointToPointRate`, Equation 2 `\label{eq:Rate_ach}`) with exact Markov-chain
   factorization $W - X - Y$.
2. **Union graphs (Definition 2), $n$-th OR powers, and $K$-user
   computation broadcast models**:
   Binary union graph $G_{f_1 \cup f_2} = G_{f_1} \sqcup G_{f_2}$ (`unionGraph`, Equation 3
   `\label{Union_graph_def_eq}`), canonical $n$-th OR power `SimpleGraph.orPow` (from
   `PaperLib.InformationTheory.Entropy.GraphEntropy.OrProduct`) with product MIS closure,
   $K$-user computation broadcast model `BroadcastModel` (with standing alphabet bound
   `two_le_base : 2 ≤ base`) and dataset specialization `BroadcastModel.ofDatasets`, lossless
   recovery condition $H_q(f_i^n \mid M, \mathcal{S}_i^n) = 0$ (Equation 1
   `\label{Recovery_condition}`), broadcast union graph $G_{\cup_{i=1}^K f_i}$, and the equivalence
   between joint lossless recovery and independent-set support fibers (Equation 4
   `\label{eq-com-rate-main-mutual-info}`).

## Main declarations

- `Papers.arxiv_2502_13688.charGraph`, `Papers.arxiv_2502_13688.maxIndepSetFinset`,
  `Papers.arxiv_2502_13688.unionGraph`
- `Papers.arxiv_2502_13688.isIndepSet_pi_orPow`,
  `Papers.arxiv_2502_13688.maximal_isIndepSet_pi_orPow`
- `Papers.arxiv_2502_13688.BroadcastModel`, `Papers.arxiv_2502_13688.BroadcastModel.ofDatasets`,
  `Papers.arxiv_2502_13688.BroadcastModel.SatisfiesRecovery`,
  `Papers.arxiv_2502_13688.BroadcastModel.SatisfiesJointRecovery`,
  `Papers.arxiv_2502_13688.BroadcastModel.SatisfiesBlockRecovery`,
  `Papers.arxiv_2502_13688.BroadcastModel.userCharGraph`,
  `Papers.arxiv_2502_13688.BroadcastModel.broadcastGraph`,
  `Papers.arxiv_2502_13688.BroadcastModel.isIndepSet_fiber_of_satisfiesJointRecovery`,
  `Papers.arxiv_2502_13688.BroadcastModel.satisfiesRecovery_of_isIndepSet`
- `Papers.arxiv_2502_13688.IsValidPointToPointMISChannel`,
  `Papers.arxiv_2502_13688.pointToPointRate`,
  `Papers.arxiv_2502_13688.BroadcastModel.userPointToPointRate`

## Source correspondence

- `main_V_online.tex`, Section II:
  - `\label{Recovery_condition}` (Eq. 1): `BroadcastModel.SatisfiesRecovery`,
    `BroadcastModel.SatisfiesJointRecovery`, `BroadcastModel.SatisfiesBlockRecovery`
  - `\label{def-char-graph}` (Definition 1): `charGraph`, `charGraph_adj`,
    `BroadcastModel.userCharGraph`, `BroadcastModel.userCharGraph_eq_charGraph`
  - `\label{eq:Rate_ach}` (Eq. 2): `IsValidPointToPointMISChannel`, `pointToPointRateSet`,
    `pointToPointRate`, `BroadcastModel.userPointToPointRate`
  - `\label{def:union_graph}` (Definition 2) and `\label{Union_graph_def_eq}` (Eq. 3):
    `unionGraph`, `unionGraph_adj`, `edgeSet_unionGraph`, `BroadcastModel.broadcastGraph`
  - `\label{eq-com-rate-main-mutual-info}` (Eq. 4): `BroadcastModel.IsValidMISChannel`,
    `BroadcastModel.IsValidMISEncoding`, `BroadcastModel.satisfiesRecovery_of_isIndepSet`,
    `BroadcastModel.satisfiesJointRecovery_of_isValidMISChannel`

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory SimpleGraph

namespace Papers.arxiv_2502_13688

/-! ### 1. Source characteristic graphs (Definition 1) and MISs -/

section CharacteristicGraphs

variable {X Y Z V : Type*}

/-- **Definition 1: Source characteristic graph $G_f$**.
Given a source random variable $X$ and side information $Y$ with joint distribution
`P : PMF (X × Y)` and a demand function `f : X × Y → Z`, two vertices $x, x' \in X$ are adjacent
in $G_f$ if and only if there exists $y \in Y$ such that $f(x, y) \ne f(x', y)$ and
$P(x, y) \cdot P(x', y) > 0$. -/
def charGraph (P : PMF (X × Y)) (f : X × Y → Z) : SimpleGraph X where
  Adj x x' := ∃ y : Y, f (x, y) ≠ f (x', y) ∧ 0 < P (x, y) * P (x', y)
  symm := ⟨fun _ _ ⟨y, hne, hpos⟩ ↦ ⟨y, hne.symm, mul_comm (P (_, y)) (P (_, y)) ▸ hpos⟩⟩
  loopless := ⟨fun _ ⟨_, hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization in the source characteristic graph `charGraph P f`. -/
@[simp, grind =] theorem charGraph_adj (P : PMF (X × Y)) (f : X × Y → Z) (x x' : X) :
    (charGraph P f).Adj x x' ↔ ∃ y : Y, f (x, y) ≠ f (x', y) ∧ 0 < P (x, y) * P (x', y) := by
  rfl

/-- Equivalently, $x$ and $x'$ are adjacent in `charGraph P f` iff there exists $y \in Y$ with
$P(x, y) \ne 0$, $P(x', y) \ne 0$, and $f(x, y) \ne f(x', y)$. -/
theorem charGraph_adj_iff_ne_zero (P : PMF (X × Y)) (f : X × Y → Z) (x x' : X) :
    (charGraph P f).Adj x x' ↔
      ∃ y : Y, f (x, y) ≠ f (x', y) ∧ P (x, y) ≠ 0 ∧ P (x', y) ≠ 0 := by
  simp only [charGraph_adj, pos_iff_ne_zero, mul_ne_zero_iff]

/-- If $W \subseteq X$ is an independent set of the characteristic graph $G_f$, then any two
vertices $x, x' \in W$ compatible with the same side information $y \in Y$ under $P$ yield the
same function value $f(x, y) = f(x', y)$. -/
theorem eq_of_isIndepSet_charGraph {P : PMF (X × Y)} {f : X × Y → Z} {W : Set X}
    (hW : (charGraph P f).IsIndepSet W) {x x' : X} {y : Y}
    (hx : x ∈ W) (hx' : x' ∈ W) (hpx : P (x, y) ≠ 0) (hpx' : P (x', y) ≠ 0) :
    f (x, y) = f (x', y) := by
  by_contra hne
  have hxne : x ≠ x' := fun h ↦ hne (h ▸ rfl)
  exact hW hx hx' hxne ⟨y, hne, pos_iff_ne_zero.mpr (mul_ne_zero hpx hpx')⟩

/-- The finset $\Gamma(G)$ of all maximal independent sets (MISs) of a finite simple graph `G`. -/
def maxIndepSetFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset V) :=
  Finset.univ.filter fun W : Finset V ↦
    G.IsIndepSet (W : Set V) ∧ ∀ v : V, v ∉ W → ∃ u ∈ W, G.Adj v u

/-- Definitional unfolding of `maxIndepSetFinset`. -/
lemma maxIndepSetFinset_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxIndepSetFinset G =
      Finset.univ.filter fun W : Finset V ↦
        G.IsIndepSet (W : Set V) ∧ ∀ v : V, v ∉ W → ∃ u ∈ W, G.Adj v u := by rfl

/-- Membership characterization for `maxIndepSetFinset G`: $W \in \Gamma(G)$ iff $W$ is an
independent set and every vertex outside $W$ is adjacent to at least one vertex in $W$. -/
@[simp, grind =] theorem mem_maxIndepSetFinset_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : Finset V} :
    W ∈ maxIndepSetFinset G ↔
      G.IsIndepSet (W : Set V) ∧ ∀ v : V, v ∉ W → ∃ u ∈ W, G.Adj v u := by
  rw [maxIndepSetFinset_def]
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ W))

/-- Equivalently, $W \in \Gamma(G)$ (`maxIndepSetFinset G`) if and only if $(W : \mathrm{Set}\,V)$
is maximal with respect to `G.IsIndepSet` (`Maximal G.IsIndepSet (W : Set V)`). -/
theorem mem_maxIndepSetFinset_iff_maximal [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : Finset V} :
    W ∈ maxIndepSetFinset G ↔ Maximal G.IsIndepSet (W : Set V) := by
  rw [mem_maxIndepSetFinset_iff, isMaximalIndepSet_iff]
  refine and_congr_right fun hInd ↦ ⟨fun hMax T hT hWT v hvT ↦ ?_, fun hMax v hvW ↦ ?_⟩
  · by_contra hvW
    obtain ⟨u, huW, huv⟩ := hMax v hvW
    exact hT hvT (hWT huW) huv.ne huv
  · by_contra! hNoAdj
    have hInsert : G.IsIndepSet (insert v (W : Set V)) := by
      rw [← G.isClique_compl, isClique_insert]
      refine ⟨G.isClique_compl.mpr hInd, fun u huW hne ↦ ?_⟩
      rw [compl_adj]
      exact ⟨hne, hNoAdj u huW⟩
    exact hvW (hMax (insert v (W : Set V)) hInsert (Set.subset_insert v _) (Set.mem_insert v _))

/-- Every independent finset $I$ in a finite simple graph $G$ is contained in a maximal
independent set $W \in \Gamma(G)$ (`maxIndepSetFinset G`). -/
theorem exists_mem_maxIndepSetFinset_of_isIndepSet [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    ∃ W ∈ maxIndepSetFinset G, I ⊆ W := by
  let S : Finset (Finset V) :=
    Finset.univ.filter fun W : Finset V ↦ I ⊆ W ∧ G.IsIndepSet (W : Set V)
  have hne : S.Nonempty :=
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, Finset.Subset.refl I, hI⟩⟩
  obtain ⟨W, hWmax⟩ := S.exists_maximal hne
  obtain ⟨_, hIW, hWind⟩ := Finset.mem_filter.mp hWmax.1
  refine ⟨W, (mem_maxIndepSetFinset_iff G).mpr ⟨hWind, fun v hvW ↦ ?_⟩, hIW⟩
  by_contra! hNoAdj
  have hInsInd : G.IsIndepSet ((insert v W : Finset V) : Set V) := by
    rw [Finset.coe_insert, ← G.isClique_compl, isClique_insert]
    exact ⟨G.isClique_compl.mpr hWind, fun u huW hne ↦ ⟨hne, hNoAdj u huW⟩⟩
  have hInsMem : insert v W ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIW.trans (Finset.subset_insert v W), hInsInd⟩
  exact hvW (hWmax.2 hInsMem (Finset.subset_insert v W) (Finset.mem_insert_self v W))

/-- Every vertex $v \in V$ of a finite simple graph $G$ belongs to at least one maximal
independent set $W \in \Gamma(G)$ (`maxIndepSetFinset G`). -/
theorem exists_mem_maxIndepSetFinset_mem [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∃ W ∈ maxIndepSetFinset G, v ∈ W := by
  have hsing : G.IsIndepSet (({v} : Finset V) : Set V) := by
    rw [Finset.coe_singleton, ← G.isClique_compl]; exact isClique_singleton v
  obtain ⟨W, hW, hvW⟩ := exists_mem_maxIndepSetFinset_of_isIndepSet G hsing
  exact ⟨W, hW, Finset.singleton_subset_iff.mp hvW⟩

end CharacteristicGraphs

/-! ### 2. Union graphs (Definition 2), OR powers, and broadcast model -/

section UnionAndBroadcast

variable {V : Type*}

/-- **Definition 2 (`\label{def:union_graph}`, Eq. 3 `\label{Union_graph_def_eq}`)**:
The union graph $G_{f_1 \cup f_2} = G(\mathcal{V}, \mathcal{E}_1 \cup \mathcal{E}_2)$ of two
characteristic graphs $G_1$ and $G_2$ on the same vertex set $\mathcal{V}$. -/
def unionGraph (G₁ G₂ : SimpleGraph V) : SimpleGraph V := G₁ ⊔ G₂

/-- Definitional unfolding of `unionGraph`. -/
lemma unionGraph_def (G₁ G₂ : SimpleGraph V) : unionGraph G₁ G₂ = G₁ ⊔ G₂ := by rfl

/-- Adjacency in `unionGraph G₁ G₂` is the disjunction of adjacency in `G₁` and `G₂`. -/
@[simp, grind =] theorem unionGraph_adj (G₁ G₂ : SimpleGraph V) (u v : V) :
    (unionGraph G₁ G₂).Adj u v ↔ G₁.Adj u v ∨ G₂.Adj u v := by
  rw [unionGraph_def]; exact sup_adj G₁ G₂ u v

/-- The edge set of `unionGraph G₁ G₂` is the union $\mathcal{E}_1 \cup \mathcal{E}_2$
(Equation 3). -/
@[simp] theorem edgeSet_unionGraph (G₁ G₂ : SimpleGraph V) :
    (unionGraph G₁ G₂).edgeSet = G₁.edgeSet ∪ G₂.edgeSet := by
  rw [unionGraph_def]; exact edgeSet_sup G₁ G₂

/-- A subset $W \subseteq V$ is an independent set of `unionGraph G₁ G₂` if and only if it is
simultaneously an independent set of both $G_1$ and $G_2$. -/
theorem isIndepSet_unionGraph_iff (G₁ G₂ : SimpleGraph V) (W : Set V) :
    (unionGraph G₁ G₂).IsIndepSet W ↔ G₁.IsIndepSet W ∧ G₂.IsIndepSet W := by
  simp only [isIndepSet_iff, Set.Pairwise, unionGraph_adj, not_or]
  exact ⟨fun h ↦ ⟨fun u hu v hv hne ↦ (h hu hv hne).1, fun u hu v hv hne ↦ (h hu hv hne).2⟩,
    fun ⟨h₁, h₂⟩ u hu v hv hne ↦ ⟨h₁ hu hv hne, h₂ hu hv hne⟩⟩

/-- A Cartesian product $\prod_{t \in [n]} W_t$ of independent sets $W_t$ of $G$ is an independent
set of the canonical $n$-th OR power `G.orPow n` (Section II, line 228). -/
theorem isIndepSet_pi_orPow {G : SimpleGraph V} {n : ℕ} {W : Fin n → Set V}
    (hW : ∀ t : Fin n, G.IsIndepSet (W t)) :
    (G.orPow n).IsIndepSet (Set.pi Set.univ W) := by
  intro x hx x' hx' _ hadj
  obtain ⟨t, ht⟩ := SimpleGraph.orPow_adj.mp hadj
  exact hW t (hx t trivial) (hx' t trivial) (G.ne_of_adj ht) ht

/-- A Cartesian product $\prod_{t \in [n]} W_t$ of maximal independent sets $W_t$ of $G$ is a
maximal independent set of the canonical $n$-th OR power `G.orPow n`. -/
theorem maximal_isIndepSet_pi_orPow {G : SimpleGraph V} {n : ℕ} {W : Fin n → Set V}
    (hW : ∀ t : Fin n, Maximal G.IsIndepSet (W t)) :
    Maximal (G.orPow n).IsIndepSet (Set.pi Set.univ W) := by
  rw [isMaximalIndepSet_iff]
  refine ⟨isIndepSet_pi_orPow fun t ↦ (hW t).1, fun T hT hsub x hxT t _ ↦ ?_⟩
  have hne : ∀ s : Fin n, (W s).Nonempty := fun s ↦ by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hMaxS := (isMaximalIndepSet_iff.mp (hW s)).2
    have hv : x s ∈ W s :=
      hMaxS {x s} (by rw [← G.isClique_compl]; exact isClique_singleton (x s))
        (hEmpty ▸ Set.empty_subset _) (Set.mem_singleton (x s))
    rw [hEmpty] at hv; exact hv
  choose w₀ hw₀ using hne
  have hInsert : G.IsIndepSet (insert (x t) (W t)) := by
    rw [← G.isClique_compl, isClique_insert]
    refine ⟨G.isClique_compl.mpr (hW t).1, fun u hu hne_xu ↦ ?_⟩
    rw [compl_adj]
    refine ⟨hne_xu, fun hadj ↦ ?_⟩
    classical
    let y : Fin n → V := Function.update w₀ t u
    have hyW : y ∈ Set.pi Set.univ W := fun s _ ↦ by
      dsimp [y]; by_cases hst : s = t
      · subst hst; simpa using hu
      · simpa [Function.update_of_ne hst] using hw₀ s
    have hxy_ne : x ≠ y := fun hxy ↦ hne_xu (by simpa [y] using congrFun hxy t)
    exact hT hxT (hsub hyW) hxy_ne
      (SimpleGraph.orPow_adj.mpr ⟨t, by simpa [y] using hadj⟩)
  exact (isMaximalIndepSet_iff.mp (hW t)).2 (insert (x t) (W t)) hInsert
    (Set.subset_insert _ _) (Set.mem_insert _ _)

/-- **$K$-user computation broadcast model** (Section II, Figure 1):
- `base` ($q \ge 2$): alphabet / field cardinality base for entropy $H_q$,
- `two_le_base`: standing alphabet size hypothesis $2 \le q$ (`main_V_online.tex:106`),
- `pmf` ($P_{X_{[N]}}$): joint probability mass function of the master node's datasets,
- `sideInfo` ($\mathcal{S}_i$): side information available at each user $i \in K$,
- `demand` ($f_i$): function demanded by each user $i \in K$. -/
@[ext]
structure BroadcastModel (K : Type*) (X : Type*) (S : K → Type*) (Z : K → Type*) where
  /-- Alphabet / field order $q \ge 2$ used as the logarithm base in $H_q$. -/
  base : ℕ
  /-- Standing assumption $q \ge 2$ (`main_V_online.tex:106`). -/
  two_le_base : 2 ≤ base
  /-- Joint distribution $P_{X_{[N]}}$ of the master node's source datasets. -/
  pmf : PMF X
  /-- Side-information map $\mathcal{S}_i : X \to S_i$ available to user $i \in K$. -/
  sideInfo : ∀ i : K, X → S i
  /-- Function demand $f_i : X \to Z_i$ requested by user $i \in K$. -/
  demand : ∀ i : K, X → Z i

/-- Canonical $K$-user computation broadcast constructor for $N$ datasets
$X_{[N]} = (X_1, \dots, X_N) \in (\mathrm{Fin}\,N \to \alpha)$, where each user $i \in K$ observes
a subset of dataset coordinates $S_i \subseteq [N]$ ($\mathcal{S}_i \subseteq X_{[N]}$) and demands
$f_i(X_1, \dots, X_N)$. -/
def BroadcastModel.ofDatasets {K α : Type*} {N : ℕ} (q : ℕ) (hq : 2 ≤ q)
    (P : PMF (Fin N → α)) (S : K → Finset (Fin N)) (f : K → (Fin N → α) → α) :
    BroadcastModel K (Fin N → α) (fun i ↦ (S i → α)) (fun _ ↦ α) where
  base := q
  two_le_base := hq
  pmf := P
  sideInfo _ x j := x j.1
  demand := f

/-- **Equation (1)**: Single-letter lossless recovery condition
$H_q(f_i \mid M, \mathcal{S}_i) = 0$ for every user $i \in K$ under a deterministic broadcast
message `M : X → μ`. -/
def BroadcastModel.SatisfiesRecovery {K X μ : Type*} {S Z : K → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)] [Fintype μ]
    (B : BroadcastModel K X S Z) (M : X → μ) : Prop :=
  ∀ i : K, condEntropyBase B.base B.pmf (B.demand i) (fun x ↦ (M x, B.sideInfo i x)) = 0

/-- Definitional unfolding of `BroadcastModel.SatisfiesRecovery`. -/
lemma BroadcastModel.satisfiesRecovery_def {K X μ : Type*} {S Z : K → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)] [Fintype μ]
    (B : BroadcastModel K X S Z) (M : X → μ) :
    B.SatisfiesRecovery M =
      (∀ i : K, condEntropyBase B.base B.pmf (B.demand i) (fun x ↦ (M x, B.sideInfo i x)) = 0) := by
  rfl

/-- Logical equivalence for `BroadcastModel.SatisfiesRecovery`. -/
@[simp, grind =] theorem BroadcastModel.satisfiesRecovery_iff {K X μ : Type*} {S Z : K → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)] [Fintype μ]
    (B : BroadcastModel K X S Z) (M : X → μ) :
    B.SatisfiesRecovery M ↔
      ∀ i : K, condEntropyBase B.base B.pmf (B.demand i) (fun x ↦ (M x, B.sideInfo i x)) = 0 := by
  rfl

/-- Joint-distribution lossless recovery condition $H_q(f_i(X) \mid U, \mathcal{S}_i(X)) = 0$ for
all $i \in K$ under an arbitrary joint PMF `P_XU : PMF (X × U)` with marginal
`P_XU.map Prod.fst = B.pmf`. -/
def BroadcastModel.SatisfiesJointRecovery {K X U : Type*} {S Z : K → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)] [Fintype U]
    (B : BroadcastModel K X S Z) (P_XU : PMF (X × U)) : Prop :=
  P_XU.map Prod.fst = B.pmf ∧
    ∀ i : K, condEntropyBase B.base P_XU (fun xu ↦ B.demand i xu.1)
      (fun xu ↦ (xu.2, B.sideInfo i xu.1)) = 0

/-- Logical equivalence for `BroadcastModel.SatisfiesJointRecovery`. -/
@[simp, grind =] theorem BroadcastModel.satisfiesJointRecovery_iff {K X U : Type*}
    {S Z : K → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)] [Fintype U]
    (B : BroadcastModel K X S Z) (P_XU : PMF (X × U)) :
    B.SatisfiesJointRecovery P_XU ↔
      P_XU.map Prod.fst = B.pmf ∧
        ∀ i : K, condEntropyBase B.base P_XU (fun xu ↦ B.demand i xu.1)
          (fun xu ↦ (xu.2, B.sideInfo i xu.1)) = 0 := by
  rfl

/-- The $n$-block i.i.d. extension of a $K$-user computation broadcast model `B`:
master data $X_{[N]}^n \sim P_{X_{[N]}}^{\otimes n}$, user side information $\mathcal{S}_i^n$,
and user sequence demands $f_i^n = (f_i(X_{1,t}, \dots, X_{N,t}))_{t \in [n]}$. -/
def BroadcastModel.blockModel {K X : Type*} {S Z : K → Type*}
    (B : BroadcastModel K X S Z) (n : ℕ) :
    BroadcastModel K (Fin n → X) (fun i ↦ (Fin n → S i)) (fun i ↦ (Fin n → Z i)) where
  base := B.base
  two_le_base := B.two_le_base
  pmf := PMF.pi fun _ : Fin n ↦ B.pmf
  sideInfo i x t := B.sideInfo i (x t)
  demand i x t := B.demand i (x t)

/-- Field projections of `B.blockModel n`. -/
@[simp] theorem BroadcastModel.blockModel_base {K X : Type*} {S Z : K → Type*}
    (B : BroadcastModel K X S Z) (n : ℕ) : (B.blockModel n).base = B.base := by rfl

/-- PMF projection of `B.blockModel n`. -/
@[simp] theorem BroadcastModel.blockModel_pmf {K X : Type*} {S Z : K → Type*}
    (B : BroadcastModel K X S Z) (n : ℕ) :
    (B.blockModel n).pmf = PMF.pi fun _ : Fin n ↦ B.pmf := by rfl

/-- Side-information projection of `B.blockModel n`. -/
@[simp] theorem BroadcastModel.blockModel_sideInfo {K X : Type*} {S Z : K → Type*}
    (B : BroadcastModel K X S Z) (n : ℕ) (i : K) (x : Fin n → X) (t : Fin n) :
    (B.blockModel n).sideInfo i x t = B.sideInfo i (x t) := by rfl

/-- Demand projection of `B.blockModel n`. -/
@[simp] theorem BroadcastModel.blockModel_demand {K X : Type*} {S Z : K → Type*}
    (B : BroadcastModel K X S Z) (n : ℕ) (i : K) (x : Fin n → X) (t : Fin n) :
    (B.blockModel n).demand i x t = B.demand i (x t) := by rfl

/-- **Equation (1)** for $n$ i.i.d. realizations:
$H_q(f_i^n \mid M, \mathcal{S}_i^n) = 0$ for all $i \in K$. -/
def BroadcastModel.SatisfiesBlockRecovery {K X μ : Type*} {S Z : K → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)] [Fintype μ]
    (B : BroadcastModel K X S Z) (n : ℕ) (M : (Fin n → X) → μ) : Prop :=
  (B.blockModel n).SatisfiesRecovery M

/-- Logical equivalence for `BroadcastModel.SatisfiesBlockRecovery`. -/
@[simp, grind =] theorem BroadcastModel.satisfiesBlockRecovery_iff {K X μ : Type*}
    {S Z : K → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)] [Fintype μ]
    (B : BroadcastModel K X S Z) (n : ℕ) (M : (Fin n → X) → μ) :
    B.SatisfiesBlockRecovery n M ↔ (B.blockModel n).SatisfiesRecovery M := by rfl

/-- User $i$'s characteristic graph $G_{f_i}$ in a computation broadcast model `B`:
two source configurations $x, x' \in X$ are adjacent in $G_{f_i}$ iff they have positive probability
under `B.pmf`, yield the same side information $\mathcal{S}_i(x) = \mathcal{S}_i(x')$, and produce
distinct demand values $f_i(x) \ne f_i(x')$. -/
def BroadcastModel.userCharGraph {K X : Type*} {S Z : K → Type*}
    (B : BroadcastModel K X S Z) (i : K) : SimpleGraph X where
  Adj x x' := B.demand i x ≠ B.demand i x' ∧ B.sideInfo i x = B.sideInfo i x' ∧
    B.pmf x ≠ 0 ∧ B.pmf x' ≠ 0
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.symm, h2.symm, h4, h3⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1 rfl⟩

/-- Adjacency characterization for `B.userCharGraph i`. -/
@[simp, grind =] theorem BroadcastModel.userCharGraph_adj {K X : Type*} {S Z : K → Type*}
    (B : BroadcastModel K X S Z) (i : K) (x x' : X) :
    (B.userCharGraph i).Adj x x' ↔
      B.demand i x ≠ B.demand i x' ∧ B.sideInfo i x = B.sideInfo i x' ∧
        B.pmf x ≠ 0 ∧ B.pmf x' ≠ 0 := by rfl

instance BroadcastModel.instDecidableRelUserCharGraphAdj {K X : Type*} {S Z : K → Type*}
    [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) (i : K) [DecidablePred fun x ↦ B.pmf x ≠ 0] :
    DecidableRel (B.userCharGraph i).Adj :=
  fun _ _ ↦ decidable_of_iff _ (B.userCharGraph_adj i _ _).symm

/-- `B.userCharGraph i` coincides with Definition 1 (`charGraph`) applied to the joint PMF of
$(X, \mathcal{S}_i(X))$ and demand $f_i(X)$. -/
theorem BroadcastModel.userCharGraph_eq_charGraph {K X : Type*} {S Z : K → Type*}
    (B : BroadcastModel K X S Z) (i : K) :
    B.userCharGraph i =
      charGraph (B.pmf.map fun x ↦ (x, B.sideInfo i x)) (fun xy ↦ B.demand i xy.1) := by
  ext x x'
  rw [userCharGraph_adj, charGraph_adj_iff_ne_zero]
  have hpmf : ∀ (a : X) (y : S i),
      (B.pmf.map fun z ↦ (z, B.sideInfo i z)) (a, y) ≠ 0 ↔ B.pmf a ≠ 0 ∧ B.sideInfo i a = y := by
    intro a y
    rw [PMF.map_apply, tsum_eq_single a]
    · by_cases hy : y = B.sideInfo i a
      · subst hy; simp
      · have hy' : B.sideInfo i a ≠ y := Ne.symm hy
        simp [hy, hy']
    · intro z hza; simp [hza.symm]
  simp_rw [hpmf]
  refine ⟨fun ⟨hd, hs, hx, hx'⟩ ↦ ⟨B.sideInfo i x', hd, ⟨hx, hs⟩, ⟨hx', rfl⟩⟩,
    fun ⟨_, hd, ⟨hx, hs⟩, ⟨hx', hs'⟩⟩ ↦ ⟨hd, hs.trans hs'.symm, hx, hx'⟩⟩

/-- **The $K$-user broadcast union graph $G_{\cup_{i=1}^K f_i}$** (Section II, line 225):
the union graph $\bigsqcup_{i \in K} G_{f_i}$ over all users $i \in K$. -/
def BroadcastModel.broadcastGraph {K X : Type*} {S Z : K → Type*}
    (B : BroadcastModel K X S Z) : SimpleGraph X :=
  ⨆ i : K, B.userCharGraph i

/-- Two source configurations $x, x' \in X$ are adjacent in `B.broadcastGraph`
($G_{\cup_{i=1}^K f_i}$) if and only if they are adjacent in $G_{f_i}$ for at least one user
$i \in K$. -/
@[simp, grind =] theorem BroadcastModel.broadcastGraph_adj {K X : Type*} {S Z : K → Type*}
    (B : BroadcastModel K X S Z) (x x' : X) :
    B.broadcastGraph.Adj x x' ↔ ∃ i : K, (B.userCharGraph i).Adj x x' := by
  change (⨆ i : K, B.userCharGraph i).Adj x x' ↔ _
  rw [iSup_adj]

instance BroadcastModel.instDecidableRelBroadcastGraphAdj {K X : Type*} {S Z : K → Type*}
    [Fintype K] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0] :
    DecidableRel B.broadcastGraph.Adj :=
  fun x x' ↦ decidable_of_iff (∃ i : K, (B.userCharGraph i).Adj x x')
    (B.broadcastGraph_adj x x').symm

/-- A subset $W \subseteq X$ is an independent set of `B.broadcastGraph`
($G_{\cup_{i=1}^K f_i}$) if and only if it is an independent set of $G_{f_i}$ for every user
$i \in K$. -/
theorem BroadcastModel.isIndepSet_broadcastGraph_iff
    {K X : Type*} {S Z : K → Type*} (B : BroadcastModel K X S Z) (W : Set X) :
    B.broadcastGraph.IsIndepSet W ↔ ∀ i : K, (B.userCharGraph i).IsIndepSet W := by
  simp only [isIndepSet_iff, Set.Pairwise, broadcastGraph_adj, not_exists]
  exact ⟨fun h i u hu v hv hne ↦ h hu hv hne i, fun h u hu v hv hne i ↦ h i hu hv hne⟩

/-- On any independent set $W$ of `B.broadcastGraph` ($G_{\cup_{i=1}^K f_i}$), two source
realizations $x, x' \in W$ with positive probability and identical side information
$\mathcal{S}_i(x) = \mathcal{S}_i(x')$ at user $i$ have identical demand value
$f_i(x) = f_i(x')$. -/
theorem BroadcastModel.demand_eq_of_isIndepSet_broadcastGraph
    {K X : Type*} {S Z : K → Type*} (B : BroadcastModel K X S Z) {W : Set X}
    (hW : B.broadcastGraph.IsIndepSet W) (i : K) {x x' : X}
    (hx : x ∈ W) (hx' : x' ∈ W) (hpx : B.pmf x ≠ 0) (hpx' : B.pmf x' ≠ 0)
    (hs : B.sideInfo i x = B.sideInfo i x') :
    B.demand i x = B.demand i x' := by
  by_contra hne
  have hxne : x ≠ x' := fun h ↦ hne (h ▸ rfl)
  exact (B.isIndepSet_broadcastGraph_iff W).mp hW i hx hx' hxne ⟨hne, hs, hpx, hpx'⟩

/-- Conversely, for any joint distribution `P_XU : PMF (X × U)` satisfying joint lossless recovery
`B.SatisfiesJointRecovery P_XU`, the support fiber $\{x \in X \mid P_{X,U}(x, u) \ne 0\}$ of every
auxiliary symbol $u \in U$ is an independent set of `B.broadcastGraph`. -/
theorem BroadcastModel.isIndepSet_fiber_of_satisfiesJointRecovery
    {K X U : Type*} {S Z : K → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)] [Fintype U]
    (B : BroadcastModel K X S Z) {P_XU : PMF (X × U)}
    (hP : B.SatisfiesJointRecovery P_XU) (u : U) :
    B.broadcastGraph.IsIndepSet {x : X | P_XU (x, u) ≠ 0} := by
  rw [B.isIndepSet_broadcastGraph_iff]
  intro i x₁ hx₁ x₂ hx₂ _ hadj
  obtain ⟨hd_ne, hs_eq, _, _⟩ := (B.userCharGraph_adj i x₁ x₂).mp hadj
  have hrec := (condEntropyBase_eq_zero_iff_support B.two_le_base P_XU
    (fun xu ↦ B.demand i xu.1) (fun xu ↦ (xu.2, B.sideInfo i xu.1))).mp (hP.2 i)
  exact hd_ne (hrec (x₁, u) (x₂, u) hx₁ hx₂ (Prod.ext rfl hs_eq))

/-- **Zero-error recovery from independent-set encodings (Section II, lines 225–227)**:
If `M : X → μ` has the property that every fiber $M^{-1}(m)$ is an independent set of
$G_{\cup_{i=1}^K f_i}$, then $M$ satisfies the lossless recovery condition Eq. (1):
$$H_q(f_i \mid M, \mathcal{S}_i) = 0 \quad \forall i \in K.$$ -/
theorem BroadcastModel.satisfiesRecovery_of_isIndepSet
    {K X μ : Type*} {S Z : K → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)]
    [Fintype μ] (B : BroadcastModel K X S Z) (M : X → μ)
    (hInd : ∀ m : μ, B.broadcastGraph.IsIndepSet (M ⁻¹' {m})) :
    B.SatisfiesRecovery M := by
  intro i
  rw [condEntropyBase_eq_zero_iff_support B.two_le_base]
  intro x₁ x₂ hx₁ hx₂ hMS
  obtain ⟨hM, hS⟩ := Prod.mk.injEq .. ▸ hMS
  exact B.demand_eq_of_isIndepSet_broadcastGraph (hInd (M x₁)) i rfl hM.symm hx₁ hx₂ hS

/-- A deterministic MIS encoding $W : X \to \mathrm{Finset}\,X$ on `B` assigns to every $x$ in the
support of `B.pmf` a maximal independent set $W(x) \in \Gamma(G_{\cup_{i=1}^K f_i})$
containing $x$. -/
def BroadcastModel.IsValidMISEncoding {K X : Type*} {S Z : K → Type*}
    [Fintype K] [Fintype X] [DecidableEq X] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0]
    (W : X → Finset X) : Prop :=
  ∀ x : X, B.pmf x ≠ 0 → W x ∈ maxIndepSetFinset B.broadcastGraph ∧ x ∈ W x

/-- Logical equivalence for `BroadcastModel.IsValidMISEncoding`. -/
@[simp, grind =] theorem BroadcastModel.isValidMISEncoding_iff {K X : Type*} {S Z : K → Type*}
    [Fintype K] [Fintype X] [DecidableEq X] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0]
    (W : X → Finset X) :
    B.IsValidMISEncoding W ↔
      ∀ x : X, B.pmf x ≠ 0 → W x ∈ maxIndepSetFinset B.broadcastGraph ∧ x ∈ W x := by rfl

/-- Every deterministic MIS encoding $W : X \to \mathrm{Finset}\,X$ satisfies the lossless recovery
condition Eq. (1) ($H_q(f_i \mid W, \mathcal{S}_i) = 0$ for all $i \in K$). -/
theorem BroadcastModel.IsValidMISEncoding.satisfiesRecovery {K X : Type*} {S Z : K → Type*}
    [Fintype K] [Fintype X] [DecidableEq X] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0]
    {W : X → Finset X} (hW : B.IsValidMISEncoding W) :
    B.SatisfiesRecovery W := by
  intro i
  rw [condEntropyBase_eq_zero_iff_support B.two_le_base]
  intro x₁ x₂ hx₁ hx₂ hWS
  obtain ⟨hWeq, hSeq⟩ := Prod.mk.injEq .. ▸ hWS
  obtain ⟨hW₁, hx₁mem⟩ := hW x₁ hx₁
  obtain ⟨_, hx₂mem⟩ := hW x₂ hx₂
  have hInd : B.broadcastGraph.IsIndepSet (W x₁ : Set X) :=
    ((mem_maxIndepSetFinset_iff B.broadcastGraph).mp hW₁).1
  exact B.demand_eq_of_isIndepSet_broadcastGraph hInd i hx₁mem (hWeq ▸ hx₂mem) hx₁ hx₂ hSeq

/-- A joint distribution `P_XW : PMF (X × Finset X)` is a valid MIS test channel
($X_{[N]} \in W \in \Gamma(G_{\cup_{i=1}^K f_i})$, Section II line 238 & Theorem 1 Eq. 9) if its
$X$-marginal is `B.pmf` and every pair $(x, w)$ in the support of `P_XW` satisfies
$w \in \Gamma(G_{\cup_{i=1}^K f_i})$ and $x \in w$. -/
def BroadcastModel.IsValidMISChannel {K X : Type*} {S Z : K → Type*}
    [Fintype K] [Fintype X] [DecidableEq X] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0]
    (P_XW : PMF (X × Finset X)) : Prop :=
  P_XW.map Prod.fst = B.pmf ∧
    ∀ (x : X) (w : Finset X), P_XW (x, w) ≠ 0 →
      w ∈ maxIndepSetFinset B.broadcastGraph ∧ x ∈ w

/-- Logical equivalence for `BroadcastModel.IsValidMISChannel`. -/
@[simp, grind =] theorem BroadcastModel.isValidMISChannel_iff {K X : Type*} {S Z : K → Type*}
    [Fintype K] [Fintype X] [DecidableEq X] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0]
    (P_XW : PMF (X × Finset X)) :
    B.IsValidMISChannel P_XW ↔
      P_XW.map Prod.fst = B.pmf ∧
        ∀ (x : X) (w : Finset X), P_XW (x, w) ≠ 0 →
          w ∈ maxIndepSetFinset B.broadcastGraph ∧ x ∈ w := by rfl

/-- Every valid MIS test channel $P_{X, W}$ satisfies the joint lossless recovery condition Eq. (1):
$H_q(f_i(X) \mid W, \mathcal{S}_i(X)) = 0$ for all $i \in K$. -/
theorem BroadcastModel.satisfiesJointRecovery_of_isValidMISChannel
    {K X : Type*} {S Z : K → Type*}
    [Fintype K] [Fintype X] [DecidableEq X] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0]
    {P_XW : PMF (X × Finset X)} (hP : B.IsValidMISChannel P_XW) :
    B.SatisfiesJointRecovery P_XW := by
  refine ⟨hP.1, fun i ↦ ?_⟩
  rw [condEntropyBase_eq_zero_iff_support B.two_le_base]
  intro ⟨x₁, w₁⟩ ⟨x₂, w₂⟩ h₁ h₂ hWS
  dsimp only at hWS
  obtain ⟨hwEq, hSEq⟩ := Prod.mk.injEq .. ▸ hWS
  obtain ⟨hw₁, hx₁w₁⟩ := hP.2 x₁ w₁ h₁
  obtain ⟨_, hx₂w₂⟩ := hP.2 x₂ w₂ h₂
  have hInd : B.broadcastGraph.IsIndepSet (w₁ : Set X) :=
    ((mem_maxIndepSetFinset_iff B.broadcastGraph).mp hw₁).1
  have hpx₁ : B.pmf x₁ ≠ 0 := by
    rw [← hP.1, PMF.map_apply]
    intro h0
    exact h₁ (by simpa using tsum_eq_zero_iff.mp h0 (x₁, w₁))
  have hpx₂ : B.pmf x₂ ≠ 0 := by
    rw [← hP.1, PMF.map_apply]
    intro h0
    exact h₂ (by simpa using tsum_eq_zero_iff.mp h0 (x₂, w₂))
  exact B.demand_eq_of_isIndepSet_broadcastGraph hInd i hx₁w₁ (hwEq ▸ hx₂w₂) hpx₁ hpx₂ hSEq

/-- Every deterministic MIS encoding `W : X → Finset X` induces a valid MIS test channel
`B.pmf.map fun x ↦ (x, W x)` on `X × Finset X`. -/
theorem BroadcastModel.IsValidMISEncoding.isValidMISChannel
    {K X : Type*} {S Z : K → Type*}
    [Fintype K] [Fintype X] [DecidableEq X] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0]
    {W : X → Finset X} (hW : B.IsValidMISEncoding W) :
    B.IsValidMISChannel (B.pmf.map fun x ↦ (x, W x)) := by
  refine ⟨by rw [PMF.map_comp, show Prod.fst ∘ (fun x : X ↦ (x, W x)) = id from rfl, PMF.map_id],
    fun x w hne ↦ ?_⟩
  rw [PMF.map_apply, tsum_eq_single x] at hne
  · by_cases hw : w = W x
    · subst hw; simp only [ite_true] at hne; exact hW x hne
    · exfalso; exact hne (by simp [hw])
  · intro x' hne'; simp [Ne.symm hne']

end UnionAndBroadcast

/-! ### 3. Point-to-point Orlitsky–Roche rate functional (Equation 2) -/

section PointToPointRate

variable {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y]

/-- A joint distribution `P_XYW : PMF ((X × Y) × Finset X)` is a valid point-to-point Orlitsky–Roche
MIS channel for `(P : PMF (X × Y), f : X × Y → Z)` if:
1. its $(X, Y)$-marginal is `P`,
2. $W - X - Y$ forms a Markov chain via exact conditional-independence factorization
   $P_X(x) \cdot P_{X,Y,W}(x, y, w) = P_{X,Y}(x, y) \cdot P_{X,W}(x, w)$, and
3. every $((x, y), w)$ in the support of `P_XYW` satisfies $w \in \Gamma(G_f)$ and $x \in w$. -/
def IsValidPointToPointMISChannel (P : PMF (X × Y)) (f : X × Y → Z)
    [DecidableRel (charGraph P f).Adj] (P_XYW : PMF ((X × Y) × Finset X)) : Prop :=
  P_XYW.map Prod.fst = P ∧
    (∀ (x : X) (y : Y) (w : Finset X),
      P_XYW.map (fun xyw ↦ xyw.1.1) x * P_XYW ((x, y), w) =
        P (x, y) * P_XYW.map (fun xyw ↦ (xyw.1.1, xyw.2)) (x, w)) ∧
    ∀ (x : X) (y : Y) (w : Finset X), P_XYW ((x, y), w) ≠ 0 →
      w ∈ maxIndepSetFinset (charGraph P f) ∧ x ∈ w

/-- For any base $q \ge 2$, the Markov factorization in `IsValidPointToPointMISChannel` is
equivalent to vanishing conditional mutual information $I_q(Y; W \mid X) = 0$. -/
theorem isValidPointToPointMISChannel_iff_condMutualInfoBase_eq_zero
    {q : ℕ} (hq : 2 ≤ q) (P : PMF (X × Y)) (f : X × Y → Z)
    [DecidableRel (charGraph P f).Adj] (P_XYW : PMF ((X × Y) × Finset X)) :
    IsValidPointToPointMISChannel P f P_XYW ↔
      P_XYW.map Prod.fst = P ∧
        condMutualInfoBase q P_XYW (fun xyw ↦ xyw.1.2) (fun xyw ↦ xyw.2)
          (fun xyw ↦ xyw.1.1) = 0 ∧
        ∀ (x : X) (y : Y) (w : Finset X), P_XYW ((x, y), w) ≠ 0 →
          w ∈ maxIndepSetFinset (charGraph P f) ∧ x ∈ w := by
  refine and_congr_right fun hmarg ↦ and_congr_left fun _ ↦ ?_
  rw [condMutualInfoBase_eq_zero_iff_factor hq]
  have hmap_triple : ∀ (y : Y) (w : Finset X) (x : X),
      P_XYW.map (fun xyw ↦ ((xyw.1.2, xyw.2), xyw.1.1)) ((y, w), x) = P_XYW ((x, y), w) := by
    intro y w x
    rw [PMF.map_apply, tsum_eq_single ((x, y), w)]
    · simp
    · intro ⟨⟨x', y'⟩, w'⟩ hne
      have hne' : ((y, w), x) ≠ ((y', w'), x') := fun h ↦ hne <| by
        have h1 := Prod.mk.injEq .. ▸ h
        have h2 := Prod.mk.injEq .. ▸ h1.1
        exact Prod.ext (Prod.ext h1.2.symm h2.1.symm) h2.2.symm
      rw [ite_eq_right hne']
  have hmap_yx : ∀ (y : Y) (x : X),
      P_XYW.map (fun xyw ↦ (xyw.1.2, xyw.1.1)) (y, x) = P (x, y) := by
    intro y x
    rw [← hmarg, PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ⟨⟨x', y'⟩, w'⟩ ↦ ?_
    by_cases hxy : (x, y) = (x', y')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hxy
      simp
    · have hne : (y, x) ≠ (y', x') := fun h ↦
        hxy (Prod.ext (Prod.mk.injEq .. ▸ h).2 (Prod.mk.injEq .. ▸ h).1)
      simp [hxy, hne]
  have hmap_wx : ∀ (w : Finset X) (x : X),
      P_XYW.map (fun xyw ↦ (xyw.2, xyw.1.1)) (w, x) =
        P_XYW.map (fun xyw ↦ (xyw.1.1, xyw.2)) (x, w) := by
    intro w x
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ⟨⟨x', y'⟩, w'⟩ ↦ ?_
    by_cases hwx : (w, x) = (w', x')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hwx
      simp
    · have hne : (x, w) ≠ (x', w') := fun h ↦
        hwx (Prod.ext (Prod.mk.injEq .. ▸ h).2 (Prod.mk.injEq .. ▸ h).1)
      simp [hwx, hne]
  simp_rw [hmap_triple, hmap_yx, hmap_wx]
  exact ⟨fun h y w x ↦ h x y w, fun h x y w ↦ h y w x⟩

/-- The set of achievable point-to-point rates $I_q(X; W \mid Y)$ over all valid MIS channels
$W - X - Y$ with $X \in W \in \Gamma(G_f)$ (Equation 2). -/
def pointToPointRateSet (q : ℕ) (P : PMF (X × Y)) (f : X × Y → Z)
    [DecidableRel (charGraph P f).Adj] : Set ℝ :=
  {r : ℝ | ∃ P_XYW : PMF ((X × Y) × Finset X),
    IsValidPointToPointMISChannel P f P_XYW ∧
      r = condMutualInfoBase q P_XYW (fun xyw ↦ xyw.1.1) (fun xyw ↦ xyw.2) (fun xyw ↦ xyw.1.2)}

/-- **Equation (2)**: Point-to-point Orlitsky–Roche rate
$$\inf_{\substack{W - X - Y \\ X \in W \in \Gamma(G_f)}} I_q(X; W \mid Y).$$ -/
def pointToPointRate (q : ℕ) (P : PMF (X × Y)) (f : X × Y → Z)
    [DecidableRel (charGraph P f).Adj] : ℝ :=
  sInf (pointToPointRateSet q P f)

/-- Definitional unfolding of `pointToPointRate`. -/
lemma pointToPointRate_def (q : ℕ) (P : PMF (X × Y)) (f : X × Y → Z)
    [DecidableRel (charGraph P f).Adj] :
    pointToPointRate q P f = sInf (pointToPointRateSet q P f) := by rfl

/-- Membership characterization for `pointToPointRateSet`. -/
@[simp, grind =] theorem mem_pointToPointRateSet_iff (q : ℕ) (P : PMF (X × Y)) (f : X × Y → Z)
    [DecidableRel (charGraph P f).Adj] (r : ℝ) :
    r ∈ pointToPointRateSet q P f ↔
      ∃ P_XYW : PMF ((X × Y) × Finset X),
        IsValidPointToPointMISChannel P f P_XYW ∧
          r = condMutualInfoBase q P_XYW (fun xyw ↦ xyw.1.1) (fun xyw ↦ xyw.2)
            (fun xyw ↦ xyw.1.2) := by rfl

omit [Fintype Y] in
/-- Logical equivalence for `IsValidPointToPointMISChannel`. -/
@[simp, grind =] theorem isValidPointToPointMISChannel_iff (P : PMF (X × Y)) (f : X × Y → Z)
    [DecidableRel (charGraph P f).Adj] (P_XYW : PMF ((X × Y) × Finset X)) :
    IsValidPointToPointMISChannel P f P_XYW ↔
      P_XYW.map Prod.fst = P ∧
        (∀ (x : X) (y : Y) (w : Finset X),
          P_XYW.map (fun xyw ↦ xyw.1.1) x * P_XYW ((x, y), w) =
            P (x, y) * P_XYW.map (fun xyw ↦ (xyw.1.1, xyw.2)) (x, w)) ∧
        ∀ (x : X) (y : Y) (w : Finset X), P_XYW ((x, y), w) ≠ 0 →
          w ∈ maxIndepSetFinset (charGraph P f) ∧ x ∈ w := by rfl

/-- First-order quantifier characterization of `W ∈ maxIndepSetFinset G` avoiding power-set
enumeration. -/
theorem mem_maxIndepSetFinset_iff_forall {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : Finset V} :
    W ∈ maxIndepSetFinset G ↔
      (∀ u ∈ W, ∀ v ∈ W, u ≠ v → ¬G.Adj u v) ∧
        ∀ v : V, v ∉ W → ∃ u ∈ W, G.Adj v u := by
  simp only [mem_maxIndepSetFinset_iff, isIndepSet_iff, Set.Pairwise, Finset.mem_coe]

/-- Every rate in `pointToPointRateSet q P f` is nonnegative. -/
theorem pointToPointRateSet_bddBelow (q : ℕ) (P : PMF (X × Y)) (f : X × Y → Z)
    [DecidableRel (charGraph P f).Adj] :
    BddBelow (pointToPointRateSet q P f) :=
  ⟨0, fun _ ⟨P_XYW, _, hr⟩ ↦ hr ▸ condMutualInfoBase_nonneg q P_XYW _ _ _⟩

/-- Every valid point-to-point MIS channel upper-bounds `pointToPointRate q P f`. -/
theorem pointToPointRate_le_of_isValidPointToPointMISChannel (q : ℕ) (P : PMF (X × Y))
    (f : X × Y → Z) [DecidableRel (charGraph P f).Adj] {P_XYW : PMF ((X × Y) × Finset X)}
    (hP : IsValidPointToPointMISChannel P f P_XYW) :
    pointToPointRate q P f ≤
      condMutualInfoBase q P_XYW (fun xyw ↦ xyw.1.1) (fun xyw ↦ xyw.2) (fun xyw ↦ xyw.1.2) :=
  csInf_le (pointToPointRateSet_bddBelow q P f) ⟨P_XYW, hP, rfl⟩

/-- `pointToPointRateSet q P f` is always nonempty (witnessed by choosing for each $x \in X$ a
maximal independent set $W(x) \in \Gamma(G_f)$ containing $x$). -/
theorem pointToPointRateSet_nonempty (q : ℕ) (P : PMF (X × Y)) (f : X × Y → Z)
    [DecidableRel (charGraph P f).Adj] :
    (pointToPointRateSet q P f).Nonempty := by
  choose W hW using fun x : X ↦ exists_mem_maxIndepSetFinset_mem (charGraph P f) x
  let P_XYW : PMF ((X × Y) × Finset X) := P.map fun xy ↦ (xy, W xy.1)
  have hmarg : P_XYW.map Prod.fst = P := by
    rw [PMF.map_comp, show Prod.fst ∘ (fun xy : X × Y ↦ (xy, W xy.1)) = id from rfl, PMF.map_id]
  have hmarkov : ∀ (x : X) (y : Y) (w : Finset X),
      P_XYW.map (fun xyw ↦ xyw.1.1) x * P_XYW ((x, y), w) =
        P (x, y) * P_XYW.map (fun xyw ↦ (xyw.1.1, xyw.2)) (x, w) := by
    intro x y w
    have h1 : P_XYW ((x, y), w) = if w = W x then P (x, y) else 0 := by
      rw [PMF.map_apply, tsum_eq_single (x, y)]
      · by_cases hw : w = W x <;> simp [hw]
      · intro xy' hne; simp [Ne.symm hne]
    have h2 : P_XYW.map (fun xyw ↦ (xyw.1.1, xyw.2)) (x, w) =
        if w = W x then P_XYW.map (fun xyw ↦ xyw.1.1) x else 0 := by
      rw [PMF.map_comp, PMF.map_comp, PMF.map_apply, PMF.map_apply]
      by_cases hw : w = W x
      · subst hw
        rw [ite_eq_left rfl]
        refine tsum_congr fun ⟨x', y'⟩ ↦ ?_
        by_cases hx : x = x'
        · subst hx; simp
        · simp [hx]
      · rw [ite_eq_right hw, tsum_eq_zero_iff]
        intro ⟨x', y'⟩
        by_cases hx : x = x'
        · subst hx; simp [hw]
        · simp [hx]
    rw [h1, h2]
    by_cases hw : w = W x
    · simp [hw, mul_comm]
    · simp [hw]
  refine ⟨condMutualInfoBase q P_XYW (fun xyw ↦ xyw.1.1) (fun xyw ↦ xyw.2) (fun xyw ↦ xyw.1.2),
    P_XYW, ⟨hmarg, hmarkov, ?_⟩, rfl⟩
  intro x y w hne
  rw [PMF.map_apply, tsum_eq_single (x, y)] at hne
  · by_cases hw : w = W x
    · subst hw; exact hW x
    · exfalso; exact hne (by simp [hw])
  · intro xy' hne'; simp [Ne.symm hne']

/-- The point-to-point Orlitsky–Roche rate `pointToPointRate q P f` is nonnegative. -/
theorem pointToPointRate_nonneg (q : ℕ) (P : PMF (X × Y)) (f : X × Y → Z)
    [DecidableRel (charGraph P f).Adj] :
    0 ≤ pointToPointRate q P f :=
  Real.sInf_nonneg fun _ ⟨P_XYW, _, hr⟩ ↦ hr ▸ condMutualInfoBase_nonneg q P_XYW _ _ _

/-- User $i$'s point-to-point Orlitsky–Roche rate functional in a $K$-user broadcast model `B`:
$$R_i^{\mathrm{p2p}} = \inf_{\substack{X \in W_i \in \Gamma(G_{f_i})}}
  I_q(X; W_i \mid \mathcal{S}_i),$$
defined via Equation (2) (`pointToPointRate`) on the joint distribution of $(X, \mathcal{S}_i(X))$
and user $i$'s demand $f_i(X)$. -/
def BroadcastModel.userPointToPointRate {K : Type*} {S Z : K → Type*}
    [∀ i, Fintype (S i)] (B : BroadcastModel K X S Z) (i : K)
    [DecidableRel (charGraph (B.pmf.map fun x ↦ (x, B.sideInfo i x))
      (fun xy ↦ B.demand i xy.1)).Adj] : ℝ :=
  pointToPointRate B.base (B.pmf.map fun x ↦ (x, B.sideInfo i x)) (fun xy ↦ B.demand i xy.1)

/-- Definitional unfolding of `BroadcastModel.userPointToPointRate`. -/
lemma BroadcastModel.userPointToPointRate_def {K : Type*} {S Z : K → Type*}
    [∀ i, Fintype (S i)] (B : BroadcastModel K X S Z) (i : K)
    [DecidableRel (charGraph (B.pmf.map fun x ↦ (x, B.sideInfo i x))
      (fun xy ↦ B.demand i xy.1)).Adj] :
    B.userPointToPointRate i =
      pointToPointRate B.base (B.pmf.map fun x ↦ (x, B.sideInfo i x))
        (fun xy ↦ B.demand i xy.1) := by rfl

end PointToPointRate

end Papers.arxiv_2502_13688
