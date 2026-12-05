module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Cavalar, Mika Göös, Artur Riazanov,
   Anastasia Sofronova, Dmitry Sokolov, "Monotone Circuit Complexity of Matching",
   arXiv:2507.16105, https://arxiv.org/abs/2507.16105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import PaperLib.Combinatorics.SetFamily.RobustSunflower
public import PaperLib.Computability.Complexity.OddFactor

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Monotone Circuit Complexity of Matching

Defines the bipartite perfect matching predicate (`HasPerfectMatching`, `matchBool`) and odd-factor
predicate (`oddBipartiteBool`) on `Fin n × Fin n → Bool` bridged directly to
`Cslib.Circuits.bipartitePerfectMatching`, `PaperLib.Complexity.bipartiteMatrixGraph`,
`PaperLib.Complexity.bipartiteOddFactorSlice`, and Mathlib's
`SimpleGraph.Subgraph.IsPerfectMatching`, together with partial matchings in $K_{n,n}$
(`IsPartialMatching`), monotone matching-term DNFs (`termEval`, `dnfEval`, `IsWidthDNF`,
`IsRSmall`, `IsKRDNF`), the odd cut distribution $\mathcal{D}_0$ (`oddColorings`, `cutGraph`,
`oddCutProb`, `d0PMF`), the uniform perfect matching distribution $\mathcal{D}_1$ (`permGraph`,
`matchingProb`, `d1PMF`), the mixture distribution $\mathcal{D}$ (`mixProb`, `mixPMF`, `suppD`), and
$\varepsilon$-matching sunflowers (`IsMatchingSunflower`), proved under standard Lean axioms.
-/

namespace Papers.arxiv_2507_16105

public section

open scoped BigOperators ENNReal Finset
open PaperLib

/-! ### 1. Bipartite Perfect Matching and Odd Factor on $K_{n,n}$ -/

/-- A bipartite matrix `x : Fin n × Fin n → Bool` has a perfect matching iff there exists a
bijection `π : Equiv.Perm (Fin n)` selecting present edges `(i, π i)` (1:1 recall of
`Cslib.Circuits.BipartiteMatching.HasPerfectMatching`). -/
abbrev HasPerfectMatching (n : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  Cslib.Circuits.BipartiteMatching.HasPerfectMatching x

/-- `HasPerfectMatching n x` coincides with existence of a canonical Mathlib
`SimpleGraph.Subgraph.IsPerfectMatching` in `PaperLib.Complexity.bipartiteMatrixGraph x`. -/
theorem hasPerfectMatching_iff_exists_isPerfectMatching (n : ℕ) (x : Fin n × Fin n → Bool) :
    HasPerfectMatching n x ↔
      ∃ H : (PaperLib.Complexity.bipartiteMatrixGraph x).Subgraph, H.IsPerfectMatching := by
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨{
      verts := Set.univ
      Adj := fun u v ↦ match u, v with
        | .inl i, .inr j => j = π i
        | .inr j, .inl i => j = π i
        | _, _ => False
      adj_sub := by
        intro u v huv
        rcases u with i | j <;> rcases v with k | l <;> try exact False.elim huv
        · subst huv
          exact (PaperLib.Complexity.bipartiteMatrixGraph_adj_inl_inr x i (π i)).mpr (hπ i)
        · subst huv
          exact (PaperLib.Complexity.bipartiteMatrixGraph_adj_inr_inl x (π k) k).mpr (hπ k)
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun u v h ↦ by rcases u with _ | _ <;> rcases v with _ | _ <;> exact h⟩ },
      SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun v ↦ ?_⟩
    rcases v with i | j
    · refine ⟨.inr (π i), rfl, fun w hw ↦ ?_⟩
      rcases w with _ | l
      · exact False.elim hw
      · exact congrArg Sum.inr hw
    · refine ⟨.inl (π.symm j), (π.apply_symm_apply j).symm, fun w hw ↦ ?_⟩
      rcases w with k | _
      · exact congrArg Sum.inl (π.symm_apply_eq.mpr hw).symm
      · exact False.elim hw
  · rintro ⟨H, hH⟩
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hH
    have hexL : ∀ i : Fin n, ∃ j : Fin n, H.Adj (.inl i) (.inr j) := fun i ↦ by
      obtain ⟨w, hw, _⟩ := hH (.inl i)
      rcases w with k | j
      · exact False.elim
          (PaperLib.Complexity.not_bipartiteMatrixGraph_adj_inl_inl x i k (H.adj_sub hw))
      · exact ⟨j, hw⟩
    have hexR : ∀ j : Fin n, ∃ i : Fin n, H.Adj (.inl i) (.inr j) := fun j ↦ by
      obtain ⟨w, hw, _⟩ := hH (.inr j)
      rcases w with i | l
      · exact ⟨i, H.adj_symm hw⟩
      · exact False.elim
          (PaperLib.Complexity.not_bipartiteMatrixGraph_adj_inr_inr x j l (H.adj_sub hw))
    choose f hf using hexL
    choose g hg using hexR
    refine ⟨{
      toFun := f
      invFun := g
      left_inv := fun i ↦ by
        obtain ⟨_, _, huniq⟩ := hH (.inr (f i))
        have h1 := huniq (.inl i) (H.adj_symm (hf i))
        have h2 := huniq (.inl (g (f i))) (H.adj_symm (hg (f i)))
        exact Sum.inl.inj (h2.trans h1.symm)
      right_inv := fun j ↦ by
        obtain ⟨_, _, huniq⟩ := hH (.inl (g j))
        have h1 := huniq (.inr (f (g j))) (hf (g j))
        have h2 := huniq (.inr j) (hg j)
        exact Sum.inr.inj (h1.trans h2.symm) },
      fun i ↦
        (PaperLib.Complexity.bipartiteMatrixGraph_adj_inl_inr x i (f i)).mp (H.adj_sub (hf i))⟩

/-- Boolean decision function $\mathrm{Match}_n \colon \{0,1\}^{n \times n} \to \{0,1\}$ for
bipartite perfect matching on $K_{n,n}$. -/
def matchBool (n : ℕ) (x : Fin n × Fin n → Bool) : Bool :=
  decide (HasPerfectMatching n x)

/-- Characterization of `matchBool n x = true`. -/
theorem matchBool_eq_true_iff (n : ℕ) (x : Fin n × Fin n → Bool) :
    matchBool n x = true ↔ HasPerfectMatching n x :=
  decide_eq_true_iff

/-- Encoding a matrix `Fin n × Fin n → Bool` as a `BitString (n * n)` via `finProdFinEquiv`. -/
def matrixToBitString {n : ℕ} (x : Fin n × Fin n → Bool) : Cslib.BitString (n * n) :=
  fun k ↦ x (finProdFinEquiv.symm k)

/-- Indexing `matrixToBitString x` at `finProdFinEquiv e` recovers `x e`. -/
@[simp]
theorem matrixToBitString_finProdFinEquiv {n : ℕ} (x : Fin n × Fin n → Bool) (e : Fin n × Fin n) :
    matrixToBitString x (finProdFinEquiv e) = x e := by
  simp [matrixToBitString]

/-- Left inverse between `matrixToBitString` and `Cslib.Circuits.BipartiteMatching.graph`. -/
@[simp]
theorem graph_matrixToBitString {n : ℕ} (x : Fin n × Fin n → Bool) :
    Cslib.Circuits.BipartiteMatching.graph (matrixToBitString x) = x := by
  funext e
  simp [Cslib.Circuits.BipartiteMatching.graph, matrixToBitString]

/-- Right inverse between `matrixToBitString` and `Cslib.Circuits.BipartiteMatching.graph`. -/
@[simp]
theorem matrixToBitString_graph {n : ℕ} (z : Cslib.BitString (n * n)) :
    matrixToBitString (Cslib.Circuits.BipartiteMatching.graph z) = z := by
  funext k
  exact congrArg z (finProdFinEquiv.apply_symm_apply k)

/-- `matchBool n` on `BipartiteMatching.graph z` is definitionally
`Cslib.Circuits.bipartitePerfectMatching n z`. -/
theorem matchBool_graph_eq_bipartitePerfectMatching (n : ℕ) (z : Cslib.BitString (n * n)) :
    matchBool n (Cslib.Circuits.BipartiteMatching.graph z) =
      Cslib.Circuits.bipartitePerfectMatching n z := by
  rfl

/-- `matchBool n` is monotone in edge indicators. -/
theorem monotone_matchBool (n : ℕ) : Monotone (matchBool n) := by
  intro x y hxy
  by_cases hx : HasPerfectMatching n x
  · have hy : HasPerfectMatching n y := hx.mono hxy
    rw [(matchBool_eq_true_iff n x).mpr hx, (matchBool_eq_true_iff n y).mpr hy]
  · rw [Bool.eq_false_iff.mpr fun h ↦ hx ((matchBool_eq_true_iff n x).mp h)]
    exact Bool.false_le _

/-- Boolean decision function $\mathrm{Odd}_n \colon \{0,1\}^{n \times n} \to \{0,1\}$ for
existence of a spanning odd-degree subgraph in `bipartiteMatrixGraph x`. -/
noncomputable def oddBipartiteBool (n : ℕ) (x : Fin n × Fin n → Bool) : Bool :=
  by classical exact decide (PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph
    (PaperLib.Complexity.bipartiteMatrixGraph x))

/-- Characterization of `oddBipartiteBool n x = true`. -/
theorem oddBipartiteBool_eq_true_iff (n : ℕ) (x : Fin n × Fin n → Bool) :
    oddBipartiteBool n x = true ↔
      PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph
        (PaperLib.Complexity.bipartiteMatrixGraph x) := by
  unfold oddBipartiteBool
  classical exact decide_eq_true_iff

/-- `oddBipartiteBool n` on `BipartiteMatching.graph z` equals
`PaperLib.Complexity.bipartiteOddFactorSlice (n * n) z`. -/
theorem oddBipartiteBool_graph_eq_bipartiteOddFactorSlice (n : ℕ) (z : Cslib.BitString (n * n)) :
    oddBipartiteBool n (Cslib.Circuits.BipartiteMatching.graph z) =
      PaperLib.Complexity.bipartiteOddFactorSlice (n * n) z := by
  unfold oddBipartiteBool
  exact (PaperLib.Complexity.bipartiteOddFactorSlice_sq n z).symm

/-- `oddBipartiteBool n` is monotone. -/
theorem monotone_oddBipartiteBool (n : ℕ) : Monotone (oddBipartiteBool n) := by
  intro x y hxy
  rw [← graph_matrixToBitString x, ← graph_matrixToBitString y,
    oddBipartiteBool_graph_eq_bipartiteOddFactorSlice,
    oddBipartiteBool_graph_eq_bipartiteOddFactorSlice]
  exact PaperLib.Complexity.monotone_bipartiteOddFactorSlice (n * n)
    fun k ↦ hxy (finProdFinEquiv.symm k)

/-- Every bipartite graph with a perfect matching admits a spanning odd-degree subgraph (of degree
`1` at every vertex). -/
theorem oddBipartiteBool_eq_true_of_matchBool {n : ℕ} {x : Fin n × Fin n → Bool}
    (hx : matchBool n x = true) : oddBipartiteBool n x = true := by
  rw [oddBipartiteBool_eq_true_iff, PaperLib.SimpleGraph.hasOddDegreeSpanningSubgraph_iff]
  obtain ⟨H, hH⟩ := (hasPerfectMatching_iff_exists_isPerfectMatching n x).mp
    ((matchBool_eq_true_iff n x).mp hx)
  refine ⟨H, hH.2, fun v ↦ ⟨Set.toFinite _, ?_⟩⟩
  obtain ⟨w, hw, huniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hH v
  have hset : H.neighborSet v = {w} := by
    ext u
    simp only [SimpleGraph.Subgraph.mem_neighborSet, Set.mem_singleton_iff]
    exact ⟨fun hu ↦ huniq u hu, fun hu ↦ hu ▸ hw⟩
  rw [hset, Set.ncard_singleton]
  exact odd_one

/-! ### 2. Partial Matchings in $K_{n,n}$ and Monotone Matching-Term DNFs -/

/-- A finset `M : Finset (Fin n × Fin n)` is a partial matching in $K_{n,n}$ if distinct pairs in
`M` share neither left nor right endpoint. -/
def IsPartialMatching {n : ℕ} (M : Finset (Fin n × Fin n)) : Prop :=
  (M : Set (Fin n × Fin n)).Pairwise fun e₁ e₂ ↦ e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

/-- Decidability of `IsPartialMatching`. -/
instance instDecidableIsPartialMatching {n : ℕ} (M : Finset (Fin n × Fin n)) :
    Decidable (IsPartialMatching M) :=
  decidable_of_iff (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (by simp [IsPartialMatching, Set.Pairwise])

/-- Explicit quantifier characterization of `IsPartialMatching`. -/
theorem isPartialMatching_iff {n : ℕ} {M : Finset (Fin n × Fin n)} :
    IsPartialMatching M ↔ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
  simp [IsPartialMatching, Set.Pairwise]

/-- Equivalence with `Cslib.Circuits.BipartiteMatching.IsMatching`. -/
theorem isPartialMatching_iff_cslib_isMatching {n : ℕ} (M : Finset (Fin n × Fin n)) :
    IsPartialMatching M ↔ Cslib.Circuits.BipartiteMatching.IsMatching M := by
  rw [isPartialMatching_iff, Cslib.Circuits.BipartiteMatching.IsMatching]
  constructor
  · intro h e₁ he₁ e₂ he₂ hor
    by_contra hne
    rcases hor with h1 | h2
    · exact (h e₁ he₁ e₂ he₂ hne).1 h1
    · exact (h e₁ he₁ e₂ he₂ hne).2 h2
  · intro h e₁ he₁ e₂ he₂ hne
    exact ⟨fun h1 ↦ hne (h e₁ he₁ e₂ he₂ (Or.inl h1)),
      fun h2 ↦ hne (h e₁ he₁ e₂ he₂ (Or.inr h2))⟩

/-- The empty edge set is a partial matching. -/
@[simp]
theorem isPartialMatching_empty (n : ℕ) :
    IsPartialMatching (∅ : Finset (Fin n × Fin n)) := by
  simp [IsPartialMatching]

/-- Every singleton edge set is a partial matching. -/
theorem isPartialMatching_singleton {n : ℕ} (e : Fin n × Fin n) :
    IsPartialMatching ({e} : Finset (Fin n × Fin n)) := by
  simp [isPartialMatching_iff]

/-- Subsets of partial matchings are partial matchings. -/
theorem IsPartialMatching.subset {n : ℕ} {M N : Finset (Fin n × Fin n)}
    (hN : IsPartialMatching N) (hMN : M ⊆ N) : IsPartialMatching M :=
  isPartialMatching_iff.mpr fun e₁ he₁ e₂ he₂ hne ↦
    isPartialMatching_iff.mp hN e₁ (hMN he₁) e₂ (hMN he₂) hne

/-- Injectivity of `Prod.fst` on a partial matching. -/
theorem IsPartialMatching.injOn_fst {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : IsPartialMatching M) :
    Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) := fun e₁ he₁ e₂ he₂ hfst ↦ by
  by_contra hne
  exact (isPartialMatching_iff.mp hM e₁ he₁ e₂ he₂ hne).1 hfst

/-- Injectivity of `Prod.snd` on a partial matching. -/
theorem IsPartialMatching.injOn_snd {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : IsPartialMatching M) :
    Set.InjOn Prod.snd (M : Set (Fin n × Fin n)) := fun e₁ he₁ e₂ he₂ hsnd ↦ by
  by_contra hne
  exact (isPartialMatching_iff.mp hM e₁ he₁ e₂ he₂ hne).2 hsnd

/-- Every partial matching in $K_{n,n}$ has at most `n` edges. -/
theorem IsPartialMatching.card_le {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : IsPartialMatching M) : M.card ≤ n := by
  have hinj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂ :=
    fun e₁ he₁ e₂ he₂ h ↦ hM.injOn_fst he₁ he₂ h
  calc M.card = (M.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := Finset.card_fin n

/-- Subgraph of $K_{n,n}$ (`bipartiteMatrixGraph fun _ ↦ true`) spanned by the incident vertices
and edges of `M : Finset (Fin n × Fin n)`. -/
def partialMatchingSubgraph {n : ℕ} (M : Finset (Fin n × Fin n)) :
    (PaperLib.Complexity.bipartiteMatrixGraph fun _ : Fin n × Fin n ↦ true).Subgraph where
  verts := {v | match v with | .inl i => ∃ j, (i, j) ∈ M | .inr j => ∃ i, (i, j) ∈ M}
  Adj u v := match u, v with
    | .inl i, .inr j => (i, j) ∈ M
    | .inr j, .inl i => (i, j) ∈ M
    | _, _ => False
  adj_sub {u v} h := by rcases u with _ | _ <;> rcases v with _ | _ <;> simp_all
  edge_vert {u v} h := by
    rcases u with i | j <;> rcases v with k | l <;> try exact False.elim h
    · exact ⟨l, h⟩
    · exact ⟨k, h⟩
  symm := ⟨fun u v h ↦ by rcases u with _ | _ <;> rcases v with _ | _ <;> exact h⟩

/-- Equivalence with Mathlib's `SimpleGraph.Subgraph.IsMatching`. -/
theorem isPartialMatching_iff_subgraph_isMatching {n : ℕ} (M : Finset (Fin n × Fin n)) :
    IsPartialMatching M ↔ (partialMatchingSubgraph M).IsMatching := by
  rw [isPartialMatching_iff_cslib_isMatching, Cslib.Circuits.BipartiteMatching.IsMatching,
    SimpleGraph.Subgraph.IsMatching]
  constructor
  · intro hM v hv
    rcases v with i | j
    · obtain ⟨j, hij⟩ := hv
      refine ⟨.inr j, hij, fun w hw ↦ ?_⟩
      rcases w with _ | j'
      · exact False.elim hw
      · exact congrArg Sum.inr (Prod.ext_iff.mp (hM _ hw _ hij (Or.inl rfl))).2
    · obtain ⟨i, hij⟩ := hv
      refine ⟨.inl i, hij, fun w hw ↦ ?_⟩
      rcases w with i' | _
      · exact congrArg Sum.inl (Prod.ext_iff.mp (hM _ hw _ hij (Or.inr rfl))).1
      · exact False.elim hw
  · intro hSub e₁ he₁ e₂ he₂ hor
    rcases hor with h1 | h2
    · have huniq := (hSub (v := .inl e₁.1) ⟨e₁.2, he₁⟩).unique (y₁ := .inr e₁.2)
        (y₂ := .inr e₂.2) he₁ (h1.symm ▸ he₂)
      exact Prod.ext h1 (Sum.inr.inj huniq)
    · have huniq := (hSub (v := .inr e₁.2) ⟨e₁.1, he₁⟩).unique (y₁ := .inl e₁.1)
        (y₂ := .inl e₂.1) he₁ (h2.symm ▸ he₂)
      exact Prod.ext (Sum.inl.inj huniq) h2

/-- Finset of all partial matchings in $K_{n,n}$. -/
def allPartialMatchings (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n × Fin n))).filter IsPartialMatching

/-- Membership in `allPartialMatchings n`. -/
@[simp]
theorem mem_allPartialMatchings {n : ℕ} {M : Finset (Fin n × Fin n)} :
    M ∈ allPartialMatchings n ↔ IsPartialMatching M := by
  simp [allPartialMatchings]

/-- Finset $\mathcal{P}_\ell$ of all $\ell$-matchings in $K_{n,n}$. -/
def partialMatchingsOfSize (n ℓ : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (allPartialMatchings n).filter (fun M ↦ M.card = ℓ)

/-- Membership in `partialMatchingsOfSize n ℓ`. -/
theorem mem_partialMatchingsOfSize {n ℓ : ℕ} {M : Finset (Fin n × Fin n)} :
    M ∈ partialMatchingsOfSize n ℓ ↔ IsPartialMatching M ∧ M.card = ℓ := by
  simp [partialMatchingsOfSize]

/-- Monomial conjunction $t_M(x) = \bigwedge_{e \in M} x_e$ on a set of edges `M`. -/
def termEval {n : ℕ} (M : Finset (Fin n × Fin n)) (x : Fin n × Fin n → Bool) : Bool :=
  decide (∀ e ∈ M, x e = true)

/-- Characterization of `termEval M x = true`. -/
theorem termEval_eq_true_iff {n : ℕ} {M : Finset (Fin n × Fin n)}
    {x : Fin n × Fin n → Bool} : termEval M x = true ↔ ∀ e ∈ M, x e = true :=
  decide_eq_true_iff

/-- Evaluating the empty edge term always returns `true`. -/
@[simp]
theorem termEval_empty {n : ℕ} (x : Fin n × Fin n → Bool) :
    termEval (∅ : Finset (Fin n × Fin n)) x = true := by
  simp [termEval]

/-- Evaluating a singleton edge term returns that edge's indicator. -/
@[simp]
theorem termEval_singleton {n : ℕ} (e : Fin n × Fin n) (x : Fin n × Fin n → Bool) :
    termEval ({e} : Finset (Fin n × Fin n)) x = x e := by
  simp [termEval]

/-- Antitonicity of `termEval` in the edge set `M`. -/
theorem termEval_mono_subset {n : ℕ} {M N : Finset (Fin n × Fin n)} (hMN : M ⊆ N)
    (x : Fin n × Fin n → Bool) : termEval N x ≤ termEval M x :=
  Bool.le_iff_imp.mpr fun h ↦ termEval_eq_true_iff.mpr fun e he ↦
    termEval_eq_true_iff.mp h e (hMN he)

/-- Monotonicity of `termEval M` in the input graph `x`. -/
theorem monotone_termEval {n : ℕ} (M : Finset (Fin n × Fin n)) :
    Monotone (termEval M) := by
  intro x y hxy
  exact Bool.le_iff_imp.mpr fun h ↦ termEval_eq_true_iff.mpr fun e he ↦
    Bool.eq_true_of_true_le ((termEval_eq_true_iff.mp h e he) ▸ hxy e)

/-- Evaluating the union of two edge sets is the Boolean conjunction of their evaluations. -/
theorem termEval_union_eq {n : ℕ} (M₁ M₂ : Finset (Fin n × Fin n)) (x : Fin n × Fin n → Bool) :
    termEval (M₁ ∪ M₂) x = (termEval M₁ x && termEval M₂ x) := by
  apply Bool.eq_iff_iff.mpr
  simp [termEval_eq_true_iff, Finset.mem_union, or_imp, forall_and]

/-- Monotone matching-term DNF $F_{\mathcal{M}}(x) = \bigvee_{M \in \mathcal{M}} t_M(x)$. -/
def dnfEval {n : ℕ} (ℳ : Finset (Finset (Fin n × Fin n)))
    (x : Fin n × Fin n → Bool) : Bool :=
  decide (∃ M ∈ ℳ, termEval M x = true)

/-- Characterization of `dnfEval ℳ x = true`. -/
theorem dnfEval_eq_true_iff {n : ℕ} {ℳ : Finset (Finset (Fin n × Fin n))}
    {x : Fin n × Fin n → Bool} : dnfEval ℳ x = true ↔ ∃ M ∈ ℳ, termEval M x = true :=
  decide_eq_true_iff

/-- Evaluating the empty DNF returns `false`. -/
@[simp]
theorem dnfEval_empty {n : ℕ} (x : Fin n × Fin n → Bool) :
    dnfEval (∅ : Finset (Finset (Fin n × Fin n))) x = false := by
  simp [dnfEval]

/-- Evaluating a singleton DNF `{M}` equals `termEval M x`. -/
@[simp]
theorem dnfEval_singleton {n : ℕ} (M : Finset (Fin n × Fin n)) (x : Fin n × Fin n → Bool) :
    dnfEval ({M} : Finset (Finset (Fin n × Fin n))) x = termEval M x := by
  simp [dnfEval]

/-- Monotonicity of `dnfEval` with respect to family inclusion. -/
theorem dnfEval_mono_subset {n : ℕ} {ℳ 𝒩 : Finset (Finset (Fin n × Fin n))} (hsub : ℳ ⊆ 𝒩)
    (x : Fin n × Fin n → Bool) : dnfEval ℳ x ≤ dnfEval 𝒩 x :=
  Bool.le_iff_imp.mpr fun h ↦ by
    obtain ⟨M, hM, ht⟩ := dnfEval_eq_true_iff.mp h
    exact dnfEval_eq_true_iff.mpr ⟨M, hsub hM, ht⟩

/-- Monotonicity of `dnfEval ℳ` in the input graph `x`. -/
theorem monotone_dnfEval {n : ℕ} (ℳ : Finset (Finset (Fin n × Fin n))) :
    Monotone (dnfEval ℳ) := by
  intro x y hxy
  exact Bool.le_iff_imp.mpr fun h ↦ by
    obtain ⟨M, hM, ht⟩ := dnfEval_eq_true_iff.mp h
    exact dnfEval_eq_true_iff.mpr ⟨M, hM,
      Bool.eq_true_of_true_le (ht ▸ monotone_termEval M hxy)⟩

/-- Disjunction rule for `dnfEval` on a union of families. -/
theorem dnfEval_union_eq {n : ℕ} (ℳ₁ ℳ₂ : Finset (Finset (Fin n × Fin n)))
    (x : Fin n × Fin n → Bool) :
    dnfEval (ℳ₁ ∪ ℳ₂) x = (dnfEval ℳ₁ x || dnfEval ℳ₂ x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [dnfEval_eq_true_iff, Bool.or_eq_true, Finset.mem_union]
  exact ⟨fun ⟨M, hM, ht⟩ ↦ hM.elim (fun h ↦ Or.inl ⟨M, h, ht⟩) (fun h ↦ Or.inr ⟨M, h, ht⟩),
    fun h ↦ h.elim (fun ⟨M, h, ht⟩ ↦ ⟨M, Or.inl h, ht⟩) (fun ⟨M, h, ht⟩ ↦ ⟨M, Or.inr h, ht⟩)⟩

/-- A family `ℳ` consists solely of partial matchings. -/
@[expose] def IsMatchingFamily {n : ℕ} (ℳ : Finset (Finset (Fin n × Fin n))) : Prop :=
  ∀ M ∈ ℳ, IsPartialMatching M

/-- The empty DNF family is a matching family. -/
@[simp]
theorem isMatchingFamily_empty (n : ℕ) :
    IsMatchingFamily (∅ : Finset (Finset (Fin n × Fin n))) := by
  simp [IsMatchingFamily]

/-- Width-$k$ matching DNF condition: every matching in `ℳ` has at most `k` edges. -/
@[expose] def IsWidthDNF (k : ℕ) {n : ℕ} (ℳ : Finset (Finset (Fin n × Fin n))) : Prop :=
  ∀ M ∈ ℳ, M.card ≤ k

/-- The empty DNF family has width `k` for every `k`. -/
@[simp]
theorem isWidthDNF_empty (k n : ℕ) :
    IsWidthDNF k (∅ : Finset (Finset (Fin n × Fin n))) := by
  simp [IsWidthDNF]

/-- $r$-smallness of a matching family `ℳ`: for every `ℓ : ℕ`, `#(ℳ ∩ 𝒫_ℓ) ≤ r ^ ℓ`. -/
@[expose] def IsRSmall (r : ℝ) {n : ℕ} (ℳ : Finset (Finset (Fin n × Fin n))) : Prop :=
  ∀ ℓ : ℕ, ((ℳ.filter fun M ↦ M.card = ℓ).card : ℝ) ≤ r ^ ℓ

/-- A $(k, r)$-DNF is a matching family that has width `k` and is `r`-small. -/
@[expose] def IsKRDNF (k : ℕ) (r : ℝ) {n : ℕ} (ℳ : Finset (Finset (Fin n × Fin n))) : Prop :=
  IsMatchingFamily ℳ ∧ IsWidthDNF k ℳ ∧ IsRSmall r ℳ

/-! ### 3. Odd Cut Distribution $\mathcal{D}_0$, Matching Distribution $\mathcal{D}_1$,
and Mixture $\mathcal{D}$ -/

/-- Complement rule for `PaperLib.SetFamily.cubeProb`. -/
theorem cubeProb_not {X : Type*} [Fintype X] (P : (X → Bool) → Prop) :
    PaperLib.SetFamily.cubeProb (fun x : X → Bool ↦ ¬ P x) =
      1 - PaperLib.SetFamily.cubeProb P := by
  classical
  rw [PaperLib.SetFamily.cubeProb_eq_card_filter_div,
    PaperLib.SetFamily.cubeProb_eq_card_filter_div]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card X := by positivity
  have hsumNat := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (X → Bool))) P
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at hsumNat
  rw [eq_sub_iff_add_eq, add_comm, ← add_div, div_eq_one_iff_eq hpos.ne']
  exact_mod_cast hsumNat

/-- Vertex colorings `c : Fin n ⊕ Fin n → Bool` with an odd number of `true`s. -/
def oddColorings (n : ℕ) : Finset (Fin n ⊕ Fin n → Bool) :=
  Finset.univ.filter fun c ↦ Odd (Cslib.BitString.weight c)

/-- Membership characterization for `oddColorings n`. -/
theorem mem_oddColorings_iff {n : ℕ} {c : Fin n ⊕ Fin n → Bool} :
    c ∈ oddColorings n ↔ Odd (Cslib.BitString.weight c) := by
  simp [oddColorings]

/-- Toggling vertex `.inl 0` flips the parity of `Cslib.BitString.weight c`, proving that
`#(oddColorings n) * 2 = 2 ^ (2 * n)` for `1 ≤ n`. -/
theorem card_oddColorings {n : ℕ} (hn : 1 ≤ n) :
    (oddColorings n).card * 2 = 2 ^ (2 * n) := by
  let v₀ : Fin n ⊕ Fin n := .inl ⟨0, hn⟩
  let flip : (Fin n ⊕ Fin n → Bool) → (Fin n ⊕ Fin n → Bool) :=
    fun c v ↦ if v = v₀ then !c v₀ else c v
  have hflip_invol : ∀ c, flip (flip c) = c := fun c ↦ by
    ext v; by_cases hv : v = v₀ <;> simp [flip, hv]
  have hflip_odd : ∀ c,
      Odd (Cslib.BitString.weight (flip c)) ↔ ¬ Odd (Cslib.BitString.weight c) := fun c ↦ by
    let S := Finset.univ.filter (fun v : Fin n ⊕ Fin n ↦ c v = true)
    let S' := Finset.univ.filter (fun v : Fin n ⊕ Fin n ↦ flip c v = true)
    have hhw : Cslib.BitString.weight c = S.card := rfl
    have hhw' : Cslib.BitString.weight (flip c) = S'.card := rfl
    by_cases hv : c v₀ = true
    · have hvS : v₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      have hS' : S' = S.erase v₀ := by
        ext v; simp only [S', S, flip, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase,
          true_and]
        by_cases hvv : v = v₀ <;> simp [hvv, hv]
      rw [hhw, hhw', hS', ← Finset.card_erase_add_one hvS, Nat.odd_add_one, not_not]
    · have hvS : v₀ ∉ S := by simp [S, hv]
      have hv_f : c v₀ = false := Bool.eq_false_iff.mpr hv
      have hS' : S' = insert v₀ S := by
        ext v; simp only [S', S, flip, Finset.mem_filter, Finset.mem_univ, Finset.mem_insert,
          true_and]
        by_cases hvv : v = v₀ <;> simp [hvv, hv_f]
      rw [hhw, hhw', hS', Finset.card_insert_of_notMem hvS, Nat.odd_add_one]
  let evenC := Finset.univ.filter fun c : Fin n ⊕ Fin n → Bool ↦ ¬ Odd (Cslib.BitString.weight c)
  have hbij : (oddColorings n).card = evenC.card :=
    Finset.card_bij (fun c _ ↦ flip c)
      (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hflip_odd, not_not]; exact mem_oddColorings_iff.mp hc⟩)
      (fun c₁ _ c₂ _ h ↦ by simpa [hflip_invol] using congrArg flip h)
      (fun c hc ↦ ⟨flip c, mem_oddColorings_iff.mpr ((hflip_odd c).mpr
        (Finset.mem_filter.mp hc).2), hflip_invol c⟩)
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n ⊕ Fin n → Bool)))
    (p := fun c ↦ Odd (Cslib.BitString.weight c))
  have hodd_eq : Finset.univ.filter
      (fun c : Fin n ⊕ Fin n → Bool ↦ Odd (Cslib.BitString.weight c)) = oddColorings n := rfl
  have heven_eq : Finset.univ.filter
      (fun c : Fin n ⊕ Fin n → Bool ↦ ¬ Odd (Cslib.BitString.weight c)) = evenC := rfl
  rw [hodd_eq, heven_eq, ← hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_bool, ← two_mul, ← mul_two] at htot
  simpa [mul_comm] using htot

/-- Nonemptiness of `oddColorings n` for `1 ≤ n`. -/
theorem oddColorings_nonempty {n : ℕ} (hn : 1 ≤ n) : (oddColorings n).Nonempty := by
  have h := card_oddColorings hn
  rw [Finset.card_pos.symm]
  have hpow : 0 < 2 ^ (2 * n) := by positivity
  omega

/-- Bipartite graph on $K_{n,n}$ induced by vertex coloring `c : Fin n ⊕ Fin n → Bool`,
connecting `(i, j)` iff `c (.inl i) = c (.inr j)` (Definition 1, `def:odd-cut`). -/
def cutGraph (n : ℕ) (c : Fin n ⊕ Fin n → Bool) : Fin n × Fin n → Bool :=
  fun e ↦ decide (c (.inl e.1) = c (.inr e.2))

/-- Evaluation of `cutGraph n c` on `(i, j)` as a Boolean equality test. -/
theorem cutGraph_eq_true_iff {n : ℕ} {c : Fin n ⊕ Fin n → Bool} {i j : Fin n} :
    cutGraph n c (i, j) = true ↔ c (.inl i) = c (.inr j) :=
  decide_eq_true_iff

/-- Every coloring `c ∈ oddColorings n` induces a graph `cutGraph n c` with `oddBipartiteBool`
equal to `false` (and hence also `matchBool` equal to `false`, so $\mathcal{D}_0$ is supported on
$\mathrm{Match}_n^{-1}(0)$ and $\mathrm{Odd}_n^{-1}(0)$). -/
theorem oddBipartiteBool_cutGraph_eq_false {n : ℕ} {c : Fin n ⊕ Fin n → Bool}
    (hc : c ∈ oddColorings n) : oddBipartiteBool n (cutGraph n c) = false := by
  classical
  rw [mem_oddColorings_iff] at hc
  by_contra htrue
  have hodd : PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph
      (PaperLib.Complexity.bipartiteMatrixGraph (cutGraph n c)) :=
    (oddBipartiteBool_eq_true_iff n (cutGraph n c)).mp (Bool.eq_true_of_not_eq_false htrue)
  rw [PaperLib.SimpleGraph.hasOddDegreeSpanningSubgraph_iff_even_connectedComponent_card] at hodd
  let A : Finset (Fin n ⊕ Fin n) := Finset.univ.filter fun v ↦ c v = true
  have hA_odd : Odd A.card := hc
  have hA_ne : A.Nonempty := Finset.card_pos.mp hA_odd.pos
  let AL := Finset.univ.filter fun i : Fin n ↦ c (.inl i) = true
  let AR := Finset.univ.filter fun j : Fin n ↦ c (.inr j) = true
  let G := PaperLib.Complexity.bipartiteMatrixGraph (cutGraph n c)
  have hreach_color : ∀ {u v : Fin n ⊕ Fin n}, G.Reachable u v → c u = c v := by
    intro u v ⟨w⟩
    induction w with
    | nil => rfl
    | @cons x y z hadj _ ih =>
      have hxy : c x = c y := by
        rcases x with i | j <;> rcases y with k | l <;>
          simp only [G, PaperLib.Complexity.bipartiteMatrixGraph_adj_inl_inr,
            PaperLib.Complexity.bipartiteMatrixGraph_adj_inr_inl,
            PaperLib.Complexity.not_bipartiteMatrixGraph_adj_inl_inl,
            PaperLib.Complexity.not_bipartiteMatrixGraph_adj_inr_inr,
            cutGraph, decide_eq_true_iff] at hadj
        · exact hadj
        · exact hadj.symm
      exact hxy.trans ih
  by_cases hL : AL.Nonempty
  · by_cases hR : AR.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hL
      have hsupp : (G.connectedComponentMk (.inl i₀)).supp = (A : Set (Fin n ⊕ Fin n)) := by
        ext v
        simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.eq, Finset.mem_coe, A, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro h; rw [hreach_color h]; exact (Finset.mem_filter.mp hi₀).2
        · intro hv
          have hi₀' : c (.inl i₀) = true := (Finset.mem_filter.mp hi₀).2
          rcases v with i | j
          · obtain ⟨j₀, hj₀⟩ := hR
            have hj₀' : c (.inr j₀) = true := (Finset.mem_filter.mp hj₀).2
            have hadj1 : G.Adj (.inl i₀) (.inr j₀) := by
              simp [G, cutGraph, hi₀', hj₀']
            have hadj2 : G.Adj (.inr j₀) (.inl i) := by
              simp [G, cutGraph, hv, hj₀']
            exact (hadj1.reachable.trans hadj2.reachable).symm
          · have hadj : G.Adj (.inl i₀) (.inr j) := by
              simp [G, cutGraph, hi₀', hv]
            exact hadj.reachable.symm
      have hev := hodd (G.connectedComponentMk (.inl i₀))
      rw [hsupp, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hev
      exact Nat.not_odd_iff_even.mpr hev hA_odd
    · obtain ⟨i₀, hi₀⟩ := hL
      have hsupp : (G.connectedComponentMk (.inl i₀)).supp = {(.inl i₀)} := by
        ext v
        simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.eq, Set.mem_singleton_iff]
        refine ⟨fun h ↦ ?_, fun hv ↦ hv ▸ SimpleGraph.Reachable.refl _⟩
        obtain ⟨w⟩ := h.symm
        cases w with
        | nil => rfl
        | @cons _ b _ hadj _ =>
          rcases b with _ | j
          · simp [G] at hadj
          · simp only [G, PaperLib.Complexity.bipartiteMatrixGraph_adj_inl_inr, cutGraph,
              decide_eq_true_iff] at hadj
            have hjT : c (.inr j) = true := hadj.symm.trans (Finset.mem_filter.mp hi₀).2
            exact False.elim (hR ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT⟩⟩)
      have hev := hodd (G.connectedComponentMk (.inl i₀))
      rw [hsupp, Nat.card_coe_set_eq, Set.ncard_singleton] at hev
      exact absurd hev (by decide)
  · have hR : AR.Nonempty := by
      obtain ⟨v, hv⟩ := hA_ne
      rcases v with i | j
      · exact False.elim (hL ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hv).2⟩⟩)
      · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩⟩
    obtain ⟨j₀, hj₀⟩ := hR
    have hsupp : (G.connectedComponentMk (.inr j₀)).supp = {(.inr j₀)} := by
      ext v
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun hv ↦ hv ▸ SimpleGraph.Reachable.refl _⟩
      obtain ⟨w⟩ := h.symm
      cases w with
      | nil => rfl
      | @cons _ b _ hadj _ =>
        rcases b with i | _
        · simp only [G, PaperLib.Complexity.bipartiteMatrixGraph_adj_inr_inl, cutGraph,
            decide_eq_true_iff] at hadj
          have hiT : c (.inl i) = true := hadj.trans (Finset.mem_filter.mp hj₀).2
          exact False.elim (hL ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiT⟩⟩)
        · simp [G] at hadj
    have hev := hodd (G.connectedComponentMk (.inr j₀))
    rw [hsupp, Nat.card_coe_set_eq, Set.ncard_singleton] at hev
    exact absurd hev (by decide)

/-- Every coloring `c ∈ oddColorings n` induces a graph `cutGraph n c` with `matchBool = false`. -/
theorem matchBool_cutGraph_eq_false {n : ℕ} {c : Fin n ⊕ Fin n → Bool}
    (hc : c ∈ oddColorings n) : matchBool n (cutGraph n c) = false := by
  by_contra hm
  have hodd := oddBipartiteBool_eq_true_of_matchBool (Bool.eq_true_of_not_eq_false hm)
  rw [oddBipartiteBool_cutGraph_eq_false hc] at hodd
  cases hodd

/-- Probability of an event `E` under the odd cut distribution $\mathcal{D}_0$. -/
@[expose] noncomputable def oddCutProb (n : ℕ) (E : (Fin n × Fin n → Bool) → Prop) : ℝ :=
  by classical exact (#((oddColorings n).filter fun c ↦ E (cutGraph n c)) : ℝ) /
    (#(oddColorings n) : ℝ)

private lemma oddCutProb_eq_card_div (n : ℕ) (E : (Fin n × Fin n → Bool) → Prop)
    [DecidablePred fun c ↦ E (cutGraph n c)] :
    oddCutProb n E =
      (#((oddColorings n).filter fun c ↦ E (cutGraph n c)) : ℝ) / (#(oddColorings n) : ℝ) := by
  unfold oddCutProb; congr 3; ext c; simp

/-- Nonnegativity of `oddCutProb`. -/
theorem oddCutProb_nonneg (n : ℕ) (E : (Fin n × Fin n → Bool) → Prop) : 0 ≤ oddCutProb n E := by
  classical rw [oddCutProb_eq_card_div]; positivity

/-- Upper bound `oddCutProb n E ≤ 1`. -/
theorem oddCutProb_le_one (n : ℕ) (E : (Fin n × Fin n → Bool) → Prop) : oddCutProb n E ≤ 1 := by
  classical
  rw [oddCutProb_eq_card_div]
  by_cases h0 : (oddColorings n).card = 0
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h0)]
    exact_mod_cast Finset.card_filter_le _ _

/-- Congruence for `oddCutProb` on `oddColorings n`. -/
theorem oddCutProb_congr {n : ℕ} {E₁ E₂ : (Fin n × Fin n → Bool) → Prop}
    (h : ∀ c ∈ oddColorings n, E₁ (cutGraph n c) ↔ E₂ (cutGraph n c)) :
    oddCutProb n E₁ = oddCutProb n E₂ := by
  classical
  simp only [oddCutProb_eq_card_div]
  congr 3
  ext c
  simp only [Finset.mem_filter, and_congr_right_iff]
  exact h c

/-- Monotonicity of `oddCutProb` under event implication. -/
theorem oddCutProb_mono {n : ℕ} {E₁ E₂ : (Fin n × Fin n → Bool) → Prop}
    (h : ∀ c ∈ oddColorings n, E₁ (cutGraph n c) → E₂ (cutGraph n c)) :
    oddCutProb n E₁ ≤ oddCutProb n E₂ := by
  classical
  rw [oddCutProb_eq_card_div, oddCutProb_eq_card_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun c hc ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,
      h c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2⟩

/-- Complement rule for `oddCutProb` (`1 ≤ n`). -/
theorem oddCutProb_not {n : ℕ} (hn : 1 ≤ n) (E : (Fin n × Fin n → Bool) → Prop) :
    oddCutProb n (fun x ↦ ¬ E x) = 1 - oddCutProb n E := by
  classical
  rw [oddCutProb_eq_card_div, oddCutProb_eq_card_div]
  have hpos : (0 : ℝ) < ((oddColorings n).card : ℝ) :=
    Nat.cast_pos.mpr (oddColorings_nonempty hn).card_pos
  have hsum : (#((oddColorings n).filter fun c ↦ E (cutGraph n c)) : ℝ) +
      (#((oddColorings n).filter fun c ↦ ¬ E (cutGraph n c)) : ℝ) =
      ((oddColorings n).card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := oddColorings n)
      (fun c ↦ E (cutGraph n c))
  rw [eq_sub_iff_add_eq, add_comm, ← add_div, hsum, div_self hpos.ne']

/-- Binary union bound for `oddCutProb`. -/
theorem oddCutProb_or_le (n : ℕ) (E₁ E₂ : (Fin n × Fin n → Bool) → Prop) :
    oddCutProb n (fun x ↦ E₁ x ∨ E₂ x) ≤ oddCutProb n E₁ + oddCutProb n E₂ := by
  classical
  rw [oddCutProb_eq_card_div, oddCutProb_eq_card_div, oddCutProb_eq_card_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : (oddColorings n).filter (fun c ↦ E₁ (cutGraph n c) ∨ E₂ (cutGraph n c)) ⊆
      (oddColorings n).filter (fun c ↦ E₁ (cutGraph n c)) ∪
        (oddColorings n).filter (fun c ↦ E₂ (cutGraph n c)) := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcO, h1 | h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcO, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcO, h2⟩)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Finite union bound for `oddCutProb`. -/
theorem oddCutProb_exists_finset_le {κ : Type*} (n : ℕ) (s : Finset κ)
    (E : κ → (Fin n × Fin n → Bool) → Prop) :
    oddCutProb n (fun x ↦ ∃ a ∈ s, E a x) ≤ ∑ a ∈ s, oddCutProb n (E a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [oddCutProb_eq_card_div]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hc : oddCutProb n (fun x ↦ ∃ b ∈ insert a s, E b x) =
        oddCutProb n (fun x ↦ E a x ∨ ∃ b ∈ s, E b x) :=
      oddCutProb_congr fun c _ ↦ by simp [Finset.mem_insert]
    rw [hc]
    exact (oddCutProb_or_le n _ _).trans (add_le_add le_rfl ih)

/-- Conditioning on the odd-weight subset of $\{0,1\}^{2n}$ (`1 ≤ n`, measure $1/2$) at most
doubles any event's probability under `PaperLib.SetFamily.cubeProb`. -/
theorem oddCutProb_le_two_mul_cubeProb {n : ℕ} (hn : 1 ≤ n)
    (E : (Fin n × Fin n → Bool) → Prop) :
    oddCutProb n E ≤ 2 * PaperLib.SetFamily.cubeProb (fun c ↦ E (cutGraph n c)) := by
  classical
  have hCube : PaperLib.SetFamily.cubeProb (fun c ↦ E (cutGraph n c)) =
      (#(Finset.univ.filter fun c : Fin n ⊕ Fin n → Bool ↦ E (cutGraph n c)) : ℝ) /
        (2 : ℝ) ^ (n + n) := by
    rw [PaperLib.SetFamily.cubeProb_eq_card_filter_div, Fintype.card_sum, Fintype.card_fin]
  rw [oddCutProb_eq_card_div, hCube]
  have hcard : (oddColorings n).card * 2 = 2 ^ (n + n) := by
    simpa [two_mul] using card_oddColorings hn
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + n) := by positivity
  have hodd_pos : (0 : ℝ) < ((oddColorings n).card : ℝ) := by
    have : 0 < 2 ^ (n + n) := by positivity
    have : 0 < (oddColorings n).card := by omega
    exact_mod_cast this
  have hle : #((oddColorings n).filter fun c ↦ E (cutGraph n c)) ≤
      #(Finset.univ.filter fun c : Fin n ⊕ Fin n → Bool ↦ E (cutGraph n c)) :=
    Finset.card_le_card fun c hc ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩
  have hEq : ((oddColorings n).card : ℝ) * 2 = (2 : ℝ) ^ (n + n) := by exact_mod_cast hcard
  calc (#((oddColorings n).filter fun c ↦ E (cutGraph n c)) : ℝ) / ((oddColorings n).card : ℝ)
      = 2 * (#((oddColorings n).filter fun c ↦ E (cutGraph n c)) : ℝ) /
          (((oddColorings n).card : ℝ) * 2) := by field_simp
    _ = 2 * (#((oddColorings n).filter fun c ↦ E (cutGraph n c)) : ℝ) / (2 : ℝ) ^ (n + n) := by
        rw [hEq]
    _ ≤ 2 * (#(Finset.univ.filter fun c : Fin n ⊕ Fin n → Bool ↦ E (cutGraph n c)) : ℝ) /
          (2 : ℝ) ^ (n + n) := by
        refine div_le_div_of_nonneg_right ?_ hpos.le
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) zero_le_two
    _ = 2 * ((#(Finset.univ.filter fun c ↦ E (cutGraph n c)) : ℝ) / (2 : ℝ) ^ (n + n)) := by
        ring

/-- Bipartite graph induced by a bijection `π : Equiv.Perm (Fin n)`. -/
def permGraph {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin n × Fin n → Bool :=
  fun e ↦ decide (π e.1 = e.2)

/-- Characterization of `permGraph π (i, j) = true`. -/
theorem permGraph_eq_true_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {i j : Fin n} :
    permGraph π (i, j) = true ↔ π i = j :=
  decide_eq_true_iff

/-- Every `permGraph π` has a perfect matching. -/
theorem matchBool_permGraph_eq_true {n : ℕ} (π : Equiv.Perm (Fin n)) :
    matchBool n (permGraph π) = true := by
  rw [matchBool_eq_true_iff]
  exact ⟨π, fun i ↦ by simp [permGraph]⟩

/-- Every `permGraph π` admits a spanning odd-degree subgraph. -/
theorem oddBipartiteBool_permGraph_eq_true {n : ℕ} (π : Equiv.Perm (Fin n)) :
    oddBipartiteBool n (permGraph π) = true :=
  oddBipartiteBool_eq_true_of_matchBool (matchBool_permGraph_eq_true π)

/-- Probability of an event `E` under the uniform perfect-matching distribution $\mathcal{D}_1$. -/
noncomputable def matchingProb (n : ℕ) (E : (Fin n × Fin n → Bool) → Prop) : ℝ :=
  by classical exact (#((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    fun π ↦ E (permGraph π)) : ℝ) / (Nat.factorial n : ℝ)

/-- Explicit finite-counting ratio for `matchingProb n E`. -/
theorem matchingProb_eq_card_div (n : ℕ) (E : (Fin n × Fin n → Bool) → Prop)
    [DecidablePred fun π ↦ E (permGraph π)] :
    matchingProb n E =
      (#((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ E (permGraph π)) : ℝ) /
        (Nat.factorial n : ℝ) := by
  unfold matchingProb; congr 3; ext π; simp

/-- Nonnegativity of `matchingProb`. -/
theorem matchingProb_nonneg (n : ℕ) (E : (Fin n × Fin n → Bool) → Prop) : 0 ≤ matchingProb n E := by
  classical rw [matchingProb_eq_card_div]; positivity

/-- Upper bound `matchingProb n E ≤ 1`. -/
theorem matchingProb_le_one (n : ℕ) (E : (Fin n × Fin n → Bool) → Prop) : matchingProb n E ≤ 1 := by
  classical
  rw [matchingProb_eq_card_div, div_le_one (by exact_mod_cast Nat.factorial_pos n)]
  have hle : #((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ E (permGraph π)) ≤
      Nat.factorial n := by
    calc _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_filter_le _ _
      _ = Nat.factorial n := by simp [Fintype.card_perm]
  exact_mod_cast hle

/-- Congruence for `matchingProb` over permutation graphs. -/
theorem matchingProb_congr {n : ℕ} {E₁ E₂ : (Fin n × Fin n → Bool) → Prop}
    (h : ∀ π : Equiv.Perm (Fin n), E₁ (permGraph π) ↔ E₂ (permGraph π)) :
    matchingProb n E₁ = matchingProb n E₂ := by
  classical
  simp only [matchingProb_eq_card_div]
  congr 3
  ext π
  simp [h π]

/-- Complement rule for `matchingProb`. -/
theorem matchingProb_not (n : ℕ) (E : (Fin n × Fin n → Bool) → Prop) :
    matchingProb n (fun x ↦ ¬ E x) = 1 - matchingProb n E := by
  classical
  rw [matchingProb_eq_card_div, matchingProb_eq_card_div]
  have hpos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsum : (#((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ E (permGraph π)) : ℝ) +
      (#((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ ¬ E (permGraph π)) : ℝ) =
      (Nat.factorial n : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (fun π ↦ E (permGraph π))
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h
    exact_mod_cast h
  rw [eq_sub_iff_add_eq, add_comm, ← add_div, hsum, div_self hpos.ne']

/-- Monotonicity of `matchingProb` under event implication on permutation graphs. -/
theorem matchingProb_mono {n : ℕ} {E₁ E₂ : (Fin n × Fin n → Bool) → Prop}
    (h : ∀ π : Equiv.Perm (Fin n), E₁ (permGraph π) → E₂ (permGraph π)) :
    matchingProb n E₁ ≤ matchingProb n E₂ := by
  classical
  rw [matchingProb_eq_card_div, matchingProb_eq_card_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun π hπ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h π (Finset.mem_filter.mp hπ).2⟩

/-- Binary union bound for `matchingProb`. -/
theorem matchingProb_or_le (n : ℕ) (E₁ E₂ : (Fin n × Fin n → Bool) → Prop) :
    matchingProb n (fun x ↦ E₁ x ∨ E₂ x) ≤ matchingProb n E₁ + matchingProb n E₂ := by
  classical
  rw [matchingProb_eq_card_div, matchingProb_eq_card_div, matchingProb_eq_card_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun π ↦ E₁ (permGraph π) ∨ E₂ (permGraph π)) ⊆
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π ↦ E₁ (permGraph π)) ∪
        (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π ↦ E₂ (permGraph π)) := by
    intro π hπ
    rcases Finset.mem_filter.mp hπ with ⟨_, h1 | h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Finite union bound for `matchingProb`. -/
theorem matchingProb_exists_finset_le {κ : Type*} (n : ℕ) (s : Finset κ)
    (E : κ → (Fin n × Fin n → Bool) → Prop) :
    matchingProb n (fun x ↦ ∃ a ∈ s, E a x) ≤ ∑ a ∈ s, matchingProb n (E a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matchingProb_eq_card_div]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hcongr : matchingProb n (fun x ↦ ∃ b ∈ insert a s, E b x) =
        matchingProb n (fun x ↦ E a x ∨ ∃ b ∈ s, E b x) :=
      matchingProb_congr fun _ ↦ by simp [Finset.mem_insert]
    rw [hcongr]
    exact (matchingProb_or_le n _ _).trans (add_le_add le_rfl ih)

/-- Mixture distribution $\mathcal{D} = (\mathcal{D}_0 + \mathcal{D}_1) / 2$ on `E`. -/
noncomputable def mixProb (n : ℕ) (E : (Fin n × Fin n → Bool) → Prop) : ℝ :=
  (oddCutProb n E + matchingProb n E) / 2

/-- Twice `mixProb n E` equals the sum of its $\mathcal{D}_0$ and $\mathcal{D}_1$ probabilities. -/
theorem two_mul_mixProb (n : ℕ) (E : (Fin n × Fin n → Bool) → Prop) :
    2 * mixProb n E = oddCutProb n E + matchingProb n E := by
  unfold mixProb
  ring

/-- Complement rule for `mixProb` (`1 ≤ n`). -/
theorem mixProb_not {n : ℕ} (hn : 1 ≤ n) (E : (Fin n × Fin n → Bool) → Prop) :
    mixProb n (fun x ↦ ¬ E x) = 1 - mixProb n E := by
  unfold mixProb
  rw [oddCutProb_not hn, matchingProb_not]
  ring

/-- PMF realization of $\mathcal{D}_0$ (`1 ≤ n`). -/
noncomputable def d0PMF (n : ℕ) (hn : 1 ≤ n) : PMF (Fin n × Fin n → Bool) :=
  (Cslib.Probability.PMF.uniformOfFinset (oddColorings n) (oddColorings_nonempty hn)).map
    (cutGraph n)

/-- PMF realization of $\mathcal{D}_1$. -/
noncomputable def d1PMF (n : ℕ) : PMF (Fin n × Fin n → Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (permGraph (n := n))

/-- PMF realization of $\mathcal{D} = (\mathcal{D}_0 + \mathcal{D}_1) / 2$ (`1 ≤ n`). -/
noncomputable def mixPMF (n : ℕ) (hn : 1 ≤ n) : PMF (Fin n × Fin n → Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).bind
    fun b ↦ if b then d1PMF n else d0PMF n hn

/-- Support of the mixture distribution $\mathcal{D}$ on `BitString (n * n)`. -/
def suppD (n : ℕ) : Set (Cslib.BitString (n * n)) :=
  {z | (∃ c ∈ oddColorings n, Cslib.Circuits.BipartiteMatching.graph z = cutGraph n c) ∨
       (∃ π : Equiv.Perm (Fin n), Cslib.Circuits.BipartiteMatching.graph z = permGraph π)}

/-- Every odd-cut graph belongs to `suppD n`. -/
theorem matrixToBitString_cutGraph_mem_suppD {n : ℕ} {c : Fin n ⊕ Fin n → Bool}
    (hc : c ∈ oddColorings n) : matrixToBitString (cutGraph n c) ∈ suppD n :=
  Or.inl ⟨c, hc, graph_matrixToBitString _⟩

/-- Every permutation graph belongs to `suppD n`. -/
theorem matrixToBitString_permGraph_mem_suppD {n : ℕ} (π : Equiv.Perm (Fin n)) :
    matrixToBitString (permGraph π) ∈ suppD n :=
  Or.inr ⟨π, graph_matrixToBitString _⟩

private lemma mem_support_uniformOfFintype (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    a ∈ (Cslib.Probability.PMF.uniformOfFintype α).support := by
  rw [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Identification of `suppD n` with the preimage of `(mixPMF n hn).support` under
`BipartiteMatching.graph`. -/
theorem suppD_eq_preimage_support_mixPMF {n : ℕ} (hn : 1 ≤ n) :
    suppD n = {z | Cslib.Circuits.BipartiteMatching.graph z ∈ (mixPMF n hn).support} := by
  ext z
  simp only [suppD, Set.mem_ofPred_eq, mixPMF, PMF.mem_support_bind_iff,
    mem_support_uniformOfFintype, true_and,
    Cslib.Probability.PMF.mem_support_uniformOfFinset_iff,
    Bool.exists_bool, Bool.false_eq_true, ↓reduceIte, d0PMF, d1PMF, PMF.mem_support_map_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨c, hc, hEq⟩ ↦ Or.inl ⟨c, hc, hEq.symm⟩)
      (fun ⟨π, hEq⟩ ↦ Or.inr ⟨π, hEq.symm⟩),
    fun h ↦ h.elim (fun ⟨c, hc, hEq⟩ ↦ Or.inl ⟨c, hc, hEq.symm⟩)
      (fun ⟨π, hEq⟩ ↦ Or.inr ⟨π, hEq.symm⟩)⟩

/-- **Support Agreement (`main.tex:505`)**: $\mathrm{Odd}_n(z) = \mathrm{Match}_n(z)$ for every
input $z \in \mathrm{supp}(\mathcal{D})$. -/
theorem bipartiteOddFactorSlice_eq_bipartitePerfectMatching_on_suppD {n : ℕ}
    {z : Cslib.BitString (n * n)} (hz : z ∈ suppD n) :
    PaperLib.Complexity.bipartiteOddFactorSlice (n * n) z =
      Cslib.Circuits.bipartitePerfectMatching n z := by
  rw [← oddBipartiteBool_graph_eq_bipartiteOddFactorSlice,
    ← matchBool_graph_eq_bipartitePerfectMatching]
  rcases hz with ⟨c, hc, hEq⟩ | ⟨π, hEq⟩
  · rw [hEq, oddBipartiteBool_cutGraph_eq_false hc, matchBool_cutGraph_eq_false hc]
  · rw [hEq, oddBipartiteBool_permGraph_eq_true π, matchBool_permGraph_eq_true π]

/-! ### 4. Matching Sunflowers (`eq:match-sunflower`) -/

/-- A family `ℳ` of partial matchings in $K_{n,n}$ is an *`ε`-matching sunflower*
(`eq:match-sunflower`, `main.tex:140-145`) if `2 ≤ ℳ.card` and under $\mathcal{D}_0$, with
probability at least `1 - ε`, there is `M ∈ ℳ` whose non-core edges
`M \ PaperLib.SetFamily.familyCore ℳ` are all present (monochromatic under the odd cut coloring). -/
@[expose] def IsMatchingSunflower {n : ℕ} (ε : ℝ)
    (ℳ : Finset (Finset (Fin n × Fin n))) : Prop :=
  2 ≤ ℳ.card ∧
    1 - ε ≤ oddCutProb n
      fun x ↦ ∃ M ∈ ℳ, termEval (M \ PaperLib.SetFamily.familyCore ℳ) x = true

/-- Monotonicity of `IsMatchingSunflower` in the error parameter `ε`. -/
theorem IsMatchingSunflower.mono_eps {n : ℕ} {ε₁ ε₂ : ℝ} {ℳ : Finset (Finset (Fin n × Fin n))}
    (hε : ε₁ ≤ ε₂) (h : IsMatchingSunflower ε₁ ℳ) : IsMatchingSunflower ε₂ ℳ :=
  ⟨h.1, by linarith [h.2]⟩

/-- Every `ε`-matching sunflower has cardinality at least `2`. -/
theorem IsMatchingSunflower.card_ge_two {n : ℕ} {ε : ℝ} {ℳ : Finset (Finset (Fin n × Fin n))}
    (h : IsMatchingSunflower ε ℳ) : 2 ≤ ℳ.card :=
  h.1

/-- Non-vacuity witness on $K_{2,2}$: `matchBool` and `oddBipartiteBool` agree on `permGraph 1`
(`true`) and on `cutGraph 2 (fun v ↦ v = .inl 0)` (`false`). -/
theorem defs_witness_fin2 :
    matchBool 2 (permGraph (1 : Equiv.Perm (Fin 2))) = true ∧
    oddBipartiteBool 2 (permGraph (1 : Equiv.Perm (Fin 2))) = true ∧
    matchBool 2 (cutGraph 2 fun v ↦ decide (v = .inl 0)) = false ∧
    oddBipartiteBool 2 (cutGraph 2 fun v ↦ decide (v = .inl 0)) = false := by
  have hc : (fun v : Fin 2 ⊕ Fin 2 ↦ decide (v = .inl 0)) ∈ oddColorings 2 := by
    rw [mem_oddColorings_iff]
    change Odd (Finset.univ.filter fun v : Fin 2 ⊕ Fin 2 ↦ decide (v = .inl 0) = true).card
    rw [show Finset.univ.filter (fun v : Fin 2 ⊕ Fin 2 ↦ decide (v = .inl 0) = true) = {.inl 0}
      from by ext v; simp, Finset.card_singleton]
    exact odd_one
  exact ⟨matchBool_permGraph_eq_true 1, oddBipartiteBool_permGraph_eq_true 1,
    matchBool_cutGraph_eq_false hc, oddBipartiteBool_cutGraph_eq_false hc⟩

end

end Papers.arxiv_2507_16105
