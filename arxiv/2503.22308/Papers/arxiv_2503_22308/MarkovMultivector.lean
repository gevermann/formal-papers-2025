module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Woukeng, "Persistent homology of
   Morse decomposition in Markov chains based on combinatorial multivector fields",
   arXiv:2503.22308 (v1), https://arxiv.org/abs/2503.22308v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.Dynamics.Topological.MultivectorField
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Markov Cell Complexes, Threshold Multivector Fields, and Coarsening Filtrations

Formalizes Sections 2.2, 2.4, and 3.1 of Donald Woukeng, *Persistent homology of Morse
decomposition in Markov chains based on combinatorial multivector fields* (`arXiv:2503.22308v1`),
under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2503_22308.engelking_locallyClosed_equivalences`,
  `Papers.arxiv_2503_22308.engelking_locallyClosed_biInter`,
  `Papers.arxiv_2503_22308.finite_poset_alexandroff_duality`,
  `Papers.arxiv_2503_22308.poset_isLocallyClosed_iff_ordConnected`.
- `Papers.arxiv_2503_22308.markovDistribution`, `Papers.arxiv_2503_22308.prelimMarkovMatrix`.
- `Papers.arxiv_2503_22308.MarkovCell`, `Papers.arxiv_2503_22308.markovCellEquivSum`,
  `Papers.arxiv_2503_22308.markovMultivectorField`, `Papers.arxiv_2503_22308.markovCellCongr`.
- `Papers.arxiv_2503_22308.algStep1Init`, `Papers.arxiv_2503_22308.algStep2Candidates`,
  `Papers.arxiv_2503_22308.OverlapMergeStep`,
  `Papers.arxiv_2503_22308.algStep3_strata_eq_markovMultivectorField`,
  `Papers.arxiv_2503_22308.markovMultivectorField_coarsens_of_le`.
- `Papers.arxiv_2503_22308.alg1LiteralEdge`,
  `Papers.arxiv_2503_22308.alg1MissingEdgeCounterexample`,
  `Papers.arxiv_2503_22308.alg1Literal_omits_reverse_edge`,
  `Papers.arxiv_2503_22308.alg1UnguardedZeroMergeCounterexample`,
  `Papers.arxiv_2503_22308.alg1Literal_unguarded_zero_reverse_merge`.

## Source correspondence
- Sections 2.2 (`main.tex:263–287`), 2.4 (`main.tex:377–458`), and 3.1 (`main.tex:480–553`).

## Formalization Notes
- Literal `Algorithm 1` pseudocode (`main.tex:488–516`):
  - `main.tex:488, 494, 499` restricts `E` to directed edges `P(N_i → N_j) > 0` with `i < j`,
    omitting undirected edges `{i, j}` (`i < j`) where `P_{i, j} = 0 < P_{j, i}` (disproved by
    `alg1Literal_omits_reverse_edge`, vs. the undirected support `P_{i, j} > 0 ∨ P_{j, i} > 0` in
    `main.tex:547`).
  - `main.tex:504` omits the lower guard `0 < P(N_j → N_i)` before checking `P(N_j → N_i) ≤ γ`,
    falsely merging state `j` when `P_{j, i} = 0 ≤ γ` (disproved by
    `alg1Literal_unguarded_zero_reverse_merge`).
-/

public section
namespace Papers.arxiv_2503_22308
open Relation Set Topology TopologicalSpace
open scoped Matrix

/-! ### Topological and poset preliminaries -/

theorem engelking_locallyClosed_equivalences {X : Type*} [TopologicalSpace X] (A : Set X) :
    (IsLocallyClosed A ↔ IsClosed (mouth A)) ∧
      (IsLocallyClosed A ↔ ∃ F₁ F₂, IsClosed F₁ ∧ IsClosed F₂ ∧ A = F₁ \ F₂) ∧
      (IsLocallyClosed A ↔ ∃ U F, IsOpen U ∧ IsClosed F ∧ A = U ∩ F) :=
  ⟨isLocallyClosed_iff_isClosed_mouth,
    Topology.isClosedDiff_iff_isLocallyClosed.symm.trans Topology.isClosedDiff_iff,
    isLocallyClosed_iff_exists_inter_isOpen_isClosed⟩
theorem engelking_locallyClosed_biInter {X ι : Type*} [TopologicalSpace X] {s : Set ι}
    (hs : s.Finite) {A : ι → Set X} (hA : ∀ i ∈ s, IsLocallyClosed (A i)) :
    IsLocallyClosed (⋂ i ∈ s, A i) := IsLocallyClosed.biInter hs hA
theorem finite_poset_alexandroff_duality (X : Type*) [Finite X] [t : TopologicalSpace X]
    [T0Space X] :
    @Topology.upperSet X (@specializationOrder X t _).toPreorder = t ∧
      ∀ p : PartialOrder X, @specializationOrder X (@Topology.upperSet X p.toPreorder)
        (@t0Space_upperSet X p) = p :=
  ⟨upperSet_specializationOrder X, fun p ↦ @specializationOrder_upperSet X p⟩
theorem poset_closure_eq {X : Type*} [Finite X] [t : TopologicalSpace X] [T0Space X]
    (A : Set X) :
    closure A = {x : X | ∃ a ∈ A, (@specializationOrder X t _).le x a} := by
  have hc := @closure_upperSet X (@specializationOrder X t _).toPreorder A
  rwa [upperSet_specializationOrder X] at hc
theorem poset_boundary_eq {X : Type*} [Finite X] [t : TopologicalSpace X] [T0Space X]
    (A : Set X) :
    frontier A = {x : X | (∃ a ∈ A, (@specializationOrder X t _).le x a) ∧
      (∃ b ∈ univ \ A, (@specializationOrder X t _).le x b)} := by
  have hf := @frontier_upperSet X (@specializationOrder X t _).toPreorder A
  rw [upperSet_specializationOrder X] at hf; ext x; simp [hf]
theorem poset_isLocallyClosed_iff_ordConnected {X : Type*} [Finite X] [t : TopologicalSpace X]
    [T0Space X] {A : Set X} :
    IsLocallyClosed A ↔ @Set.OrdConnected X (@specializationOrder X t _).toPreorder A := by
  have hl := @isLocallyClosed_upperSet_iff_ordConnected X
    (@specializationOrder X t _).toPreorder A
  rwa [upperSet_specializationOrder X] at hl

/-! ### Discrete-time Markov chains and transition diagrams -/

section MarkovChains
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- The $n$-step state distribution $\mathbf{p}(n) = \mathbf{p}(0) P^n$ of a Markov chain. -/
def markovDistribution (P : Matrix S S ℝ) (p₀ : S → ℝ) (n : ℕ) : S → ℝ := p₀ ᵥ* (P ^ n)
theorem markovDistribution_def (P : Matrix S S ℝ) (p₀ : S → ℝ) (n : ℕ) :
    markovDistribution P p₀ n = p₀ ᵥ* (P ^ n) := by rfl
@[simp] theorem markovDistribution_zero (P : Matrix S S ℝ) (p₀ : S → ℝ) :
    markovDistribution P p₀ 0 = p₀ := by simp [markovDistribution]
theorem markovDistribution_succ (P : Matrix S S ℝ) (p₀ : S → ℝ) (n : ℕ) :
    markovDistribution P p₀ (n + 1) = markovDistribution P p₀ n ᵥ* P := by
  rw [markovDistribution, markovDistribution, pow_succ, Matrix.vecMul_vecMul]
theorem markovDistribution_nonneg {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (n : ℕ) (j : S) : 0 ≤ markovDistribution P p₀ n j :=
  markovDistribution_def P p₀ n ▸
    Matrix.nonneg_vecMul_of_mem_rowStochastic (Submonoid.pow_mem _ hP n) hp₀ j
theorem sum_markovDistribution_eq_one {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {p₀ : S → ℝ} (hsum : ∑ i, p₀ i = 1) (n : ℕ) : ∑ j, markovDistribution P p₀ n j = 1 := by
  have h1 : p₀ ⬝ᵥ 1 = 1 := by simpa [dotProduct_one] using hsum
  simpa [markovDistribution, dotProduct_one] using
    Matrix.vecMul_dotProduct_one_eq_one_rowStochastic (Submonoid.pow_mem _ hP n) h1
end MarkovChains

/-- Directed transition relation $i \to j$ in the transition diagram of $P$ ($P_{i, j} > 0$). -/
def hasTransition {S : Type*} (P : Matrix S S ℝ) (i j : S) : Prop := 0 < P i j
theorem hasTransition_def {S : Type*} (P : Matrix S S ℝ) (i j : S) :
    hasTransition P i j = (0 < P i j) := by rfl
@[simp, grind =] theorem hasTransition_iff {S : Type*} {P : Matrix S S ℝ} {i j : S} :
    hasTransition P i j ↔ 0 < P i j := Iff.rfl

/-- Concrete three-state row-stochastic transition matrix for the transition diagram example. -/
noncomputable def prelimMarkovMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 3, 1 / 3, 1 / 3], ![1 / 2, 1 / 2, 0], ![1, 0, 0]]
theorem prelimMarkovMatrix_def :
    prelimMarkovMatrix = Matrix.of ![![1 / 3, 1 / 3, 1 / 3], ![1 / 2, 1 / 2, 0], ![1, 0, 0]] := by
  rfl
theorem prelimMarkovMatrix_mem_rowStochastic :
    prelimMarkovMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [prelimMarkovMatrix],
      fun i ↦ by fin_cases i <;> norm_num [prelimMarkovMatrix, Fin.sum_univ_three]⟩
theorem setOf_hasTransition_prelimMarkovMatrix :
    {p : Fin 3 × Fin 3 | hasTransition prelimMarkovMatrix p.1 p.2} =
      {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)} := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [prelimMarkovMatrix]

/-! ### Markov cell complex, face order, and Alexandroff topology -/

section MarkovCellSpace
variable {S : Type*}
/-- Undirected transition-support graph on $S$ with edges $i \ne j$ where $P_{i,j} > 0 \vee
P_{j,i} > 0$. -/
def markovSupportGraph (P : Matrix S S ℝ) : SimpleGraph S where
  Adj i j := i ≠ j ∧ (0 < P i j ∨ 0 < P j i)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
@[simp, grind =] theorem markovSupportGraph_adj {P : Matrix S S ℝ} {i j : S} :
    (markovSupportGraph P).Adj i j ↔ i ≠ j ∧ (0 < P i j ∨ 0 < P j i) := Iff.rfl
/-- The 1-dimensional abstract simplicial complex of a Markov transition matrix $P$. -/
def markovSimplicialComplex (P : Matrix S S ℝ) : AbstractSimplicialComplex S :=
  (markovSupportGraph P).cliqueComplex.skeleton 1
theorem markovSimplicialComplex_def (P : Matrix S S ℝ) :
    markovSimplicialComplex P = (markovSupportGraph P).cliqueComplex.skeleton 1 := by rfl
theorem card_le_two_of_mem_markovSimplicialComplex {P : Matrix S S ℝ} {σ : Finset S}
    (hσ : σ ∈ markovSimplicialComplex P) : σ.card ≤ 2 :=
  (AbstractSimplicialComplex.mem_skeleton.mp hσ).2
private lemma cons_mem_markovSimplicialComplex {P : Matrix S S ℝ} {i j : S} (hne : i ≠ j)
    (hpos : 0 < P i j ∨ 0 < P j i) :
    Finset.cons i {j} (Finset.notMem_singleton.mpr hne) ∈ markovSimplicialComplex P := by
  rw [markovSimplicialComplex, AbstractSimplicialComplex.mem_skeleton,
    SimpleGraph.mem_cliqueComplex_iff]
  refine ⟨⟨⟨i, Finset.mem_cons_self i {j}⟩, fun u hu v hv huv ↦ ?_⟩, by simp⟩
  simp only [Finset.coe_cons, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    first | exact (huv rfl).elim | exact ⟨hne, hpos⟩ | exact ⟨hne.symm, hpos.symm⟩
theorem mem_markovSimplicialComplex_iff [DecidableEq S] {P : Matrix S S ℝ} {σ : Finset S} :
    σ ∈ markovSimplicialComplex P ↔
      (∃ i : S, σ = {i}) ∨ (∃ i j : S, i ≠ j ∧ (0 < P i j ∨ 0 < P j i) ∧ σ = {i, j}) := by
  refine ⟨fun hσ ↦ ?_, by rintro (⟨i, rfl⟩ | ⟨i, j, hne, hpos, rfl⟩); exacts [
    (markovSimplicialComplex P).singleton_mem i,
    (by simpa [Finset.cons_eq_insert] using cons_mem_markovSimplicialComplex hne hpos)]⟩
  rw [markovSimplicialComplex, AbstractSimplicialComplex.mem_skeleton,
    SimpleGraph.mem_cliqueComplex_iff] at hσ
  obtain ⟨⟨hne_σ, hcl⟩, hcard⟩ := hσ; have hc1 := Finset.one_le_card.mpr hne_σ
  obtain h1 | h2 : σ.card = 1 ∨ σ.card = 2 := by omega
  · exact Or.inl (Finset.card_eq_one.mp h1)
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
    exact Or.inr ⟨i, j, hij, (hcl (by simp) (by simp) hij).2, rfl⟩

/-- Face poset of states and undirected positive-probability transitions of $P$. -/
abbrev MarkovCell (P : Matrix S S ℝ) : Type _ := TauCeti.SetLike.Face (markovSimplicialComplex P)
/-- Canonical Alexandroff upper-set topology on `MarkovCell P`. -/
scoped instance instTopologicalSpaceMarkovCell (P : Matrix S S ℝ) :
    TopologicalSpace (MarkovCell P) := Topology.upperSet (MarkovCell P)
/-- `MarkovCell P` is Alexandrov-discrete. -/
scoped instance instAlexandrovDiscreteMarkovCell (P : Matrix S S ℝ) :
    AlexandrovDiscrete (MarkovCell P) :=
  @Topology.IsUpperSet.toAlexandrovDiscrete (MarkovCell P) _
    (Topology.upperSet (MarkovCell P)) _
/-- `MarkovCell P` is a $T_0$ space. -/
scoped instance instT0SpaceMarkovCell (P : Matrix S S ℝ) : T0Space (MarkovCell P) :=
  t0Space_upperSet (MarkovCell P)

/-- The 0-cell (vertex) $\{i\}$ in `MarkovCell P` associated with state $i \in S$. -/
def vertexCell (P : Matrix S S ℝ) (i : S) : MarkovCell P :=
  ⟨{i}, (markovSimplicialComplex P).singleton_mem i⟩
theorem vertexCell_def (P : Matrix S S ℝ) (i : S) :
    vertexCell P i = ⟨{i}, (markovSimplicialComplex P).singleton_mem i⟩ := by rfl
@[simp] theorem vertexCell_val (P : Matrix S S ℝ) (i : S) :
    (vertexCell P i : Finset S) = {i} := by rfl
theorem vertexCell_injective (P : Matrix S S ℝ) : Function.Injective (vertexCell P) :=
  fun _ _ h ↦ Finset.singleton_injective (congrArg Subtype.val h)
@[simp] theorem vertexCell_inj {P : Matrix S S ℝ} {i j : S} :
    vertexCell P i = vertexCell P j ↔ i = j := (vertexCell_injective P).eq_iff

/-- The 1-cell (undirected transition edge) $\{i, j\}$ in `MarkovCell P`. -/
def edgeCell (P : Matrix S S ℝ) {i j : S} (hne : i ≠ j) (hpos : 0 < P i j ∨ 0 < P j i) :
    MarkovCell P :=
  ⟨Finset.cons i {j} (Finset.notMem_singleton.mpr hne), cons_mem_markovSimplicialComplex hne hpos⟩
@[simp] theorem edgeCell_val [DecidableEq S] (P : Matrix S S ℝ) {i j : S} (hne : i ≠ j)
    (hpos : 0 < P i j ∨ 0 < P j i) : (edgeCell P hne hpos : Finset S) = {i, j} := by simp [edgeCell]
@[simp] theorem mem_edgeCell_val_iff {P : Matrix S S ℝ} {i j k : S} (hne : i ≠ j)
    (hpos : 0 < P i j ∨ 0 < P j i) : k ∈ (edgeCell P hne hpos : Finset S) ↔ k = i ∨ k = j := by
  simp [edgeCell]
@[simp] theorem card_edgeCell (P : Matrix S S ℝ) {i j : S} (hne : i ≠ j)
    (hpos : 0 < P i j ∨ 0 < P j i) : (edgeCell P hne hpos : Finset S).card = 2 := by simp [edgeCell]
theorem edgeCell_symm (P : Matrix S S ℝ) {i j : S} (hne : i ≠ j) (hpos : 0 < P i j ∨ 0 < P j i) :
    edgeCell P hne.symm hpos.symm = edgeCell P hne hpos := Subtype.ext (by ext k; simp [or_comm])
theorem vertexCell_ne_edgeCell (P : Matrix S S ℝ) (k : S) {i j : S} (hne : i ≠ j)
    (hpos : 0 < P i j ∨ 0 < P j i) : vertexCell P k ≠ edgeCell P hne hpos := by
  intro h; have hc := congrArg (fun c : MarkovCell P ↦ (c : Finset S).card) h; simp at hc
theorem edgeCell_eq_edgeCell_iff {P : Matrix S S ℝ} {i j i' j' : S} (hne : i ≠ j)
    (hpos : 0 < P i j ∨ 0 < P j i) (hne' : i' ≠ j') (hpos' : 0 < P i' j' ∨ 0 < P j' i') :
    edgeCell P hne hpos = edgeCell P hne' hpos' ↔ (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [rfl, edgeCell_symm P _ _]⟩
  have hi : i ∈ (edgeCell P hne' hpos' : Finset S) := by rw [← h]; simp
  have hj : j ∈ (edgeCell P hne' hpos' : Finset S) := by rw [← h]; simp
  rw [mem_edgeCell_val_iff] at hi hj; rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    first | exact (hne rfl).elim | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
theorem markovCell_eq_vertex_or_edge {P : Matrix S S ℝ} (c : MarkovCell P) :
    (∃ i : S, c = vertexCell P i) ∨
      (∃ (i j : S) (hne : i ≠ j) (hpos : 0 < P i j ∨ 0 < P j i), c = edgeCell P hne hpos) := by
  classical
  rcases mem_markovSimplicialComplex_iff.mp c.2 with ⟨i, hi⟩ | ⟨i, j, hne, hpos, hij⟩
  · exact Or.inl ⟨i, Subtype.ext hi⟩
  · exact Or.inr ⟨i, j, hne, hpos, Subtype.ext (by rw [hij, edgeCell_val])⟩

/-- Bijection between `MarkovCell P` on a linearly ordered state space $S$ and $S \oplus E_<$. -/
noncomputable def markovCellEquivSum [LinearOrder S] (P : Matrix S S ℝ) :
    MarkovCell P ≃ S ⊕ {p : S × S // p.1 < p.2 ∧ (0 < P p.1 p.2 ∨ 0 < P p.2 p.1)} :=
  (Equiv.ofBijective (Sum.elim (vertexCell P) fun p ↦ edgeCell P p.2.1.ne p.2.2)
    ⟨by rintro (i | ⟨⟨i, j⟩, hij, hp⟩) (i' | ⟨⟨i', j'⟩, hij', hp'⟩) h
        · exact congrArg Sum.inl (vertexCell_inj.mp h)
        · exact (vertexCell_ne_edgeCell P i hij'.ne hp' h).elim
        · exact (vertexCell_ne_edgeCell P i' hij.ne hp h.symm).elim
        · exact ((edgeCell_eq_edgeCell_iff hij.ne hp hij'.ne hp').mp h).elim
            (by rintro ⟨rfl, rfl⟩; rfl) (by rintro ⟨rfl, rfl⟩; exact (lt_asymm hij hij').elim),
      fun c ↦ by
        rcases markovCell_eq_vertex_or_edge c with ⟨i, rfl⟩ | ⟨i, j, hne, hp, rfl⟩
        · exact ⟨Sum.inl i, rfl⟩
        · exact (lt_or_gt_of_ne hne).elim (fun hij ↦ ⟨Sum.inr ⟨(i, j), hij, hp⟩, rfl⟩)
            fun hji ↦ ⟨Sum.inr ⟨(j, i), hji, hp.symm⟩, edgeCell_symm P hne hp⟩⟩).symm
@[simp] theorem markovCellEquivSum_symm_inl [LinearOrder S] (P : Matrix S S ℝ) (i : S) :
    (markovCellEquivSum P).symm (Sum.inl i) = vertexCell P i := by rfl
@[simp] theorem markovCellEquivSum_symm_inr [LinearOrder S] (P : Matrix S S ℝ)
    (p : {p : S × S // p.1 < p.2 ∧ (0 < P p.1 p.2 ∨ 0 < P p.2 p.1)}) :
    (markovCellEquivSum P).symm (Sum.inr p) = edgeCell P p.2.1.ne p.2.2 := by rfl
@[simp] theorem markovCellEquivSum_vertexCell [LinearOrder S] (P : Matrix S S ℝ) (i : S) :
    markovCellEquivSum P (vertexCell P i) = Sum.inl i :=
  (markovCellEquivSum P).symm.injective (by simp)
@[simp] theorem markovCellEquivSum_edgeCell_of_lt [LinearOrder S] (P : Matrix S S ℝ) {i j : S}
    (hlt : i < j) (hpos : 0 < P i j ∨ 0 < P j i) :
    markovCellEquivSum P (edgeCell P hlt.ne hpos) = Sum.inr ⟨(i, j), hlt, hpos⟩ :=
  (markovCellEquivSum P).symm.injective (by simp)
theorem le_iff_subset {P : Matrix S S ℝ} {x y : MarkovCell P} :
    x ≤ y ↔ (x : Finset S) ⊆ (y : Finset S) := Iff.rfl
@[simp] theorem vertexCell_le_edgeCell_iff {P : Matrix S S ℝ} {k i j : S} (hne : i ≠ j)
    (hpos : 0 < P i j ∨ 0 < P j i) : vertexCell P k ≤ edgeCell P hne hpos ↔ k = i ∨ k = j := by
  rw [le_iff_subset, vertexCell_val, Finset.singleton_subset_iff, mem_edgeCell_val_iff]
@[simp] theorem not_edgeCell_le_vertexCell {P : Matrix S S ℝ} {i j k : S} (hne : i ≠ j)
    (hpos : 0 < P i j ∨ 0 < P j i) : ¬ edgeCell P hne hpos ≤ vertexCell P k := by
  intro hle; have hc := Finset.card_le_card hle; simp at hc
theorem markovCell_height_le_one (P : Matrix S S ℝ) (x y z : MarkovCell P)
    (hxy : x ≤ y) (hyz : y ≤ z) : x = y ∨ y = z := by
  have hx1 := Finset.one_le_card.mpr
    (SimpleGraph.mem_cliqueComplex_iff.mp (AbstractSimplicialComplex.mem_skeleton.mp x.2).1).1
  by_cases h : (x : Finset S).card = (y : Finset S).card
  · exact Or.inl (Subtype.ext (Finset.eq_of_subset_of_card_le hxy h.ge))
  · have := Finset.card_le_card hxy; have := Finset.card_le_card hyz
    have := card_le_two_of_mem_markovSimplicialComplex z.2
    exact Or.inr (Subtype.ext (Finset.eq_of_subset_of_card_le hyz (by omega)))
theorem isLocallyClosed_markovCell (P : Matrix S S ℝ) (A : Set (MarkovCell P)) :
    IsLocallyClosed A :=
  isLocallyClosed_upperSet_of_height_le_one (markovCell_height_le_one P) A
@[simp] theorem Iic_vertexCell (P : Matrix S S ℝ) (i : S) :
    Iic (vertexCell P i) = {vertexCell P i} := by
  ext x; rcases markovCell_eq_vertex_or_edge x with ⟨k, rfl⟩ | ⟨u, v, hne, hpos, rfl⟩
  · simp [le_iff_subset]
  · simp [(vertexCell_ne_edgeCell P i hne hpos).symm]
theorem closure_singleton_vertexCell (P : Matrix S S ℝ) (i : S) :
    closure ({vertexCell P i} : Set (MarkovCell P)) = {vertexCell P i} := by simp
@[simp] theorem mouth_singleton_vertexCell (P : Matrix S S ℝ) (i : S) :
    mouth ({vertexCell P i} : Set (MarkovCell P)) = ∅ := by
  rw [mouth_def, closure_singleton_vertexCell, sdiff_self]
@[simp] theorem Iic_edgeCell (P : Matrix S S ℝ) {i j : S} (hne : i ≠ j)
    (hpos : 0 < P i j ∨ 0 < P j i) :
    Iic (edgeCell P hne hpos) = {edgeCell P hne hpos, vertexCell P i, vertexCell P j} := by
  ext x; rcases markovCell_eq_vertex_or_edge x with ⟨k, rfl⟩ | ⟨u, v, hne', hpos', rfl⟩
  · simp [vertexCell_ne_edgeCell]
  · simp only [mem_Iic, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun hle ↦ Or.inl (Subtype.ext (Finset.eq_of_subset_of_card_le hle (by simp))), ?_⟩
    rintro (h | h | h); exacts [h.le, (vertexCell_ne_edgeCell P i hne' hpos' h.symm).elim,
      (vertexCell_ne_edgeCell P j hne' hpos' h.symm).elim]
theorem closure_singleton_edgeCell (P : Matrix S S ℝ) {i j : S} (hne : i ≠ j)
    (hpos : 0 < P i j ∨ 0 < P j i) : closure ({edgeCell P hne hpos} : Set (MarkovCell P)) =
      {edgeCell P hne hpos, vertexCell P i, vertexCell P j} := by simp
@[simp] theorem mouth_singleton_edgeCell (P : Matrix S S ℝ) {i j : S} (hne : i ≠ j)
    (hpos : 0 < P i j ∨ 0 < P j i) :
    mouth ({edgeCell P hne hpos} : Set (MarkovCell P)) = {vertexCell P i, vertexCell P j} := by
  rw [mouth_def, closure_singleton_edgeCell]; ext x
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  exact ⟨by rintro ⟨rfl | rfl | rfl, hn⟩; exacts [(hn rfl).elim, Or.inl rfl, Or.inr rfl],
    by rintro (rfl | rfl) <;> exact ⟨by simp, vertexCell_ne_edgeCell P _ hne hpos⟩⟩
end MarkovCellSpace

/-! ### Threshold merge relation, multivector field construction, and support congruence -/
section MultivectorConstruction
variable {S : Type*}
/-- Symmetric elementary threshold-merge generator between $N_i$ and $e_{i, j}$ for $0 < P_{i, j}
\le \gamma$. -/
def DirectMerge (P : Matrix S S ℝ) (γ : ℝ) (x y : MarkovCell P) : Prop :=
  ∃ (i j : S) (hne : i ≠ j) (hpos : 0 < P i j ∨ 0 < P j i), 0 < P i j ∧ P i j ≤ γ ∧
    ((x = vertexCell P i ∧ y = edgeCell P hne hpos) ∨
      (x = edgeCell P hne hpos ∧ y = vertexCell P i))
theorem directMerge_def (P : Matrix S S ℝ) (γ : ℝ) (x y : MarkovCell P) :
    DirectMerge P γ x y = ∃ (i j : S) (hne : i ≠ j) (hpos : 0 < P i j ∨ 0 < P j i),
      0 < P i j ∧ P i j ≤ γ ∧ ((x = vertexCell P i ∧ y = edgeCell P hne hpos) ∨
        (x = edgeCell P hne hpos ∧ y = vertexCell P i)) := by rfl
@[grind =] theorem directMerge_iff {P : Matrix S S ℝ} {γ : ℝ} {x y : MarkovCell P} :
    DirectMerge P γ x y ↔
      ∃ (i j : S) (hne : i ≠ j) (hpos : 0 < P i j ∨ 0 < P j i), 0 < P i j ∧ P i j ≤ γ ∧
        ((x = vertexCell P i ∧ y = edgeCell P hne hpos) ∨
          (x = edgeCell P hne hpos ∧ y = vertexCell P i)) := Iff.rfl
theorem DirectMerge.symm {P : Matrix S S ℝ} {γ : ℝ} {x y : MarkovCell P}
    (h : DirectMerge P γ x y) : DirectMerge P γ y x := by
  rcases h with ⟨i, j, hne, hpos, hij₀, hijγ, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
  · exact ⟨i, j, hne, hpos, hij₀, hijγ, Or.inr ⟨hy, hx⟩⟩
  · exact ⟨i, j, hne, hpos, hij₀, hijγ, Or.inl ⟨hy, hx⟩⟩
theorem directMerge_vertexCell_edgeCell {P : Matrix S S ℝ} {γ : ℝ} {i j : S}
    (hne : i ≠ j) (hpos : 0 < P i j ∨ 0 < P j i) (hij₀ : 0 < P i j) (hijγ : P i j ≤ γ) :
    DirectMerge P γ (vertexCell P i) (edgeCell P hne hpos) :=
  ⟨i, j, hne, hpos, hij₀, hijγ, Or.inl ⟨rfl, rfl⟩⟩
@[simp] theorem directMerge_vertexCell_edgeCell_iff {P : Matrix S S ℝ} {γ : ℝ} {k i j : S}
    (hne : i ≠ j) (hpos : 0 < P i j ∨ 0 < P j i) :
    DirectMerge P γ (vertexCell P k) (edgeCell P hne hpos) ↔
      (k = i ∧ 0 < P i j ∧ P i j ≤ γ) ∨ (k = j ∧ 0 < P j i ∧ P j i ≤ γ) := by
  refine ⟨?_, by rintro (⟨rfl, hij₀, hijγ⟩ | ⟨rfl, hji₀, hjiγ⟩); exacts [
    directMerge_vertexCell_edgeCell hne hpos hij₀ hijγ,
    edgeCell_symm P hne hpos ▸ directMerge_vertexCell_edgeCell hne.symm hpos.symm hji₀ hjiγ]⟩
  rintro ⟨u, _, hne', hpos', huv₀, huvγ, ⟨hk, he⟩ | ⟨hk, _⟩⟩
  · have hku := vertexCell_inj.mp hk; subst hku
    rcases (edgeCell_eq_edgeCell_iff hne hpos hne' hpos').mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, huv₀, huvγ⟩
    · exact Or.inr ⟨rfl, huv₀, huvγ⟩
  · exact (vertexCell_ne_edgeCell P k hne' hpos' hk).elim
@[simp] theorem directMerge_edgeCell_vertexCell_iff {P : Matrix S S ℝ} {γ : ℝ} {i j k : S}
    (hne : i ≠ j) (hpos : 0 < P i j ∨ 0 < P j i) :
    DirectMerge P γ (edgeCell P hne hpos) (vertexCell P k) ↔
      (k = i ∧ 0 < P i j ∧ P i j ≤ γ) ∨ (k = j ∧ 0 < P j i ∧ P j i ≤ γ) :=
  ⟨fun h ↦ (directMerge_vertexCell_edgeCell_iff hne hpos).mp h.symm,
    fun h ↦ ((directMerge_vertexCell_edgeCell_iff hne hpos).mpr h).symm⟩
@[simp] theorem not_directMerge_vertexCell_vertexCell {P : Matrix S S ℝ} {γ : ℝ} {i j : S} :
    ¬ DirectMerge P γ (vertexCell P i) (vertexCell P j) := by
  rintro ⟨_, _, hne, hpos, _, _, ⟨_, h⟩ | ⟨h, _⟩⟩ <;> exact vertexCell_ne_edgeCell P _ hne hpos h
@[simp] theorem not_directMerge_edgeCell_edgeCell {P : Matrix S S ℝ} {γ : ℝ} {i j i' j' : S}
    (hne : i ≠ j) (hpos : 0 < P i j ∨ 0 < P j i) (hne' : i' ≠ j')
    (hpos' : 0 < P i' j' ∨ 0 < P j' i') :
    ¬ DirectMerge P γ (edgeCell P hne hpos) (edgeCell P hne' hpos') := by
  rintro ⟨u, _, _, _, _, _, ⟨h, _⟩ | ⟨_, h⟩⟩ <;> exact vertexCell_ne_edgeCell P u _ _ h.symm
/-- Equivalence relation on `MarkovCell P` generated by `DirectMerge P γ`. -/
def MergeEquiv (P : Matrix S S ℝ) (γ : ℝ) : Setoid (MarkovCell P) := EqvGen.setoid (DirectMerge P γ)
theorem mergeEquiv_def (P : Matrix S S ℝ) (γ : ℝ) :
    MergeEquiv P γ = EqvGen.setoid (DirectMerge P γ) := by rfl
@[simp] theorem mergeEquiv_iff {P : Matrix S S ℝ} {γ : ℝ} {x y : MarkovCell P} :
    MergeEquiv P γ x y ↔ EqvGen (DirectMerge P γ) x y := Iff.rfl
/-- Combinatorial multivector field $\mathcal{V}_\gamma$ on `MarkovCell P` whose strata are the
equivalence classes of `MergeEquiv P γ`. -/
def markovMultivectorField (P : Matrix S S ℝ) (γ : ℝ) :
    CombinatorialMultivectorField (MarkovCell P) where
  strata := {W : Set (MarkovCell P) | ∃ x : MarkovCell P, W = {y | MergeEquiv P γ x y}}
  nonempty_of_mem := by rintro W ⟨x, rfl⟩; exact ⟨x, (MergeEquiv P γ).refl' x⟩
  isLocallyClosed_of_mem W _ := isLocallyClosed_markovCell P W
  pairwiseDisjoint := by
    rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hne; refine disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
    ext w; exact ⟨(MergeEquiv P γ).trans' ((MergeEquiv P γ).trans' hz₂
      ((MergeEquiv P γ).symm' hz₁)), (MergeEquiv P γ).trans' ((MergeEquiv P γ).trans' hz₁
      ((MergeEquiv P γ).symm' hz₂))⟩
  sUnion_eq_univ := eq_univ_of_forall fun x ↦ mem_sUnion.mpr ⟨_, ⟨x, rfl⟩, (MergeEquiv P γ).refl' x⟩
theorem markovMultivectorField_strata (P : Matrix S S ℝ) (γ : ℝ) :
    (markovMultivectorField P γ).strata =
      {W : Set (MarkovCell P) | ∃ x : MarkovCell P, W = {y | MergeEquiv P γ x y}} := by rfl
@[simp] theorem markovMultivectorField_block (P : Matrix S S ℝ) (γ : ℝ) (x : MarkovCell P) :
    (markovMultivectorField P γ).block x = {y | MergeEquiv P γ x y} :=
  ((markovMultivectorField P γ).eq_block_of_mem ⟨x, rfl⟩ ((MergeEquiv P γ).refl' x)).symm
@[grind =] theorem mem_markovMultivectorField_block_iff {P : Matrix S S ℝ} {γ : ℝ}
    {x y : MarkovCell P} :
    y ∈ (markovMultivectorField P γ).block x ↔ EqvGen (DirectMerge P γ) x y := by simp
theorem markovMultivectorField_block_of_lt_pos {P : Matrix S S ℝ} {γ : ℝ}
    (hγ : ∀ i j : S, i ≠ j → 0 < P i j → γ < P i j) (x : MarkovCell P) :
    (markovMultivectorField P γ).block x = {x} := by
  have hle : MergeEquiv P γ ≤ ⊥ := Setoid.eqvGen_le fun _ _ ⟨i, j, hne, _, hij₀, hijγ, _⟩ ↦
    (not_lt_of_ge hijγ (hγ i j hne hij₀)).elim
  rw [markovMultivectorField_block]; ext y
  exact ⟨fun h ↦ (hle h).symm, fun h ↦ h ▸ (MergeEquiv P γ).refl' x⟩
theorem markovMultivectorField_block_of_nonpos (P : Matrix S S ℝ) {γ : ℝ} (hγ : γ ≤ 0)
    (x : MarkovCell P) : (markovMultivectorField P γ).block x = {x} :=
  markovMultivectorField_block_of_lt_pos (fun _ _ _ hpos ↦ lt_of_le_of_lt hγ hpos) x
private lemma markovSimplicialComplex_eq_of_support_iff {P P' : Matrix S S ℝ}
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j)) :
    markovSimplicialComplex P = markovSimplicialComplex P' := by
  have hg : markovSupportGraph P = markovSupportGraph P' := by
    ext i j; exact and_congr_right fun hne ↦ or_congr (hsupp i j hne) (hsupp j i hne.symm)
  rw [markovSimplicialComplex, markovSimplicialComplex, hg]
/-- Canonical order isomorphism `MarkovCell P ≃o MarkovCell P'` from matching supports. -/
def markovCellCongr {P P' : Matrix S S ℝ}
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j)) : MarkovCell P ≃o MarkovCell P' where
  toFun c := ⟨c.1, markovSimplicialComplex_eq_of_support_iff hsupp ▸ c.2⟩
  invFun c := ⟨c.1, (markovSimplicialComplex_eq_of_support_iff hsupp).symm ▸ c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl
/-- Canonical Alexandroff homeomorphism `MarkovCell P ≃ₜ MarkovCell P'` from matching supports. -/
def markovCellHomeomorph {P P' : Matrix S S ℝ}
    (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j)) : MarkovCell P ≃ₜ MarkovCell P' :=
  (markovCellCongr hsupp).toEquiv.toHomeomorph fun U ↦
    ⟨fun h _ _ hxy hx ↦ by
      simpa using h ((markovCellCongr hsupp).symm.monotone hxy) (by simpa using hx),
     fun h _ _ hxy hx ↦ h ((markovCellCongr hsupp).monotone hxy) hx⟩
section SupportCongrSimp
variable {P P' : Matrix S S ℝ} (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j))
@[simp] theorem markovCellCongr_val (c : MarkovCell P) :
    (markovCellCongr hsupp c : Finset S) = (c : Finset S) := by rfl
@[simp] theorem markovCellCongr_symm :
    (markovCellCongr hsupp).symm = markovCellCongr (fun i j hne ↦ (hsupp i j hne).symm) := by rfl
@[simp] theorem markovCellCongr_vertexCell (i : S) :
    markovCellCongr hsupp (vertexCell P i) = vertexCell P' i := by rfl
@[simp] theorem markovCellCongr_edgeCell {i j : S} (hne : i ≠ j) (hpos : 0 < P i j ∨ 0 < P j i) :
    markovCellCongr hsupp (edgeCell P hne hpos) =
      edgeCell P' hne ((or_congr (hsupp i j hne) (hsupp j i hne.symm)).mp hpos) := by rfl
@[simp] theorem coe_markovCellHomeomorph :
    ⇑(markovCellHomeomorph hsupp) = ⇑(markovCellCongr hsupp) := by rfl
end SupportCongrSimp
private lemma markovCellCongr_directMerge_fwd {P₁ P₂ : Matrix S S ℝ} {γ₁ γ₂ : ℝ}
    (hs : ∀ i j : S, i ≠ j → (0 < P₁ i j ↔ 0 < P₂ i j))
    (ht : ∀ i j : S, i ≠ j → (0 < P₁ i j ∧ P₁ i j ≤ γ₁ ↔ 0 < P₂ i j ∧ P₂ i j ≤ γ₂))
    {a b : MarkovCell P₁} (h : DirectMerge P₁ γ₁ a b) :
    DirectMerge P₂ γ₂ (markovCellCongr hs a) (markovCellCongr hs b) := by
  rcases h with ⟨i, j, hne, hpos, hij₀, hijγ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
  · obtain ⟨hij₀', hijγ'⟩ := (ht i j hne).mp ⟨hij₀, hijγ⟩
    exact ⟨i, j, hne, (or_congr (hs i j hne) (hs j i hne.symm)).mp hpos, hij₀', hijγ', by simp⟩
section SupportCongrAPI
variable {P P' : Matrix S S ℝ} (hsupp : ∀ i j : S, i ≠ j → (0 < P i j ↔ 0 < P' i j))
theorem markovCellCongr_image_closure (A : Set (MarkovCell P)) :
    markovCellCongr hsupp '' closure A = closure (markovCellCongr hsupp '' A) :=
  (markovCellHomeomorph hsupp).image_closure A
theorem markovCellCongr_image_mouth (A : Set (MarkovCell P)) :
    markovCellCongr hsupp '' mouth A = mouth (markovCellCongr hsupp '' A) := by
  rw [mouth_def, mouth_def, image_sdiff (markovCellCongr hsupp).injective,
    markovCellCongr_image_closure]
theorem markovCellCongr_directMerge_iff {γ γ' : ℝ}
    (hthr : ∀ i j : S, i ≠ j → (0 < P i j ∧ P i j ≤ γ ↔ 0 < P' i j ∧ P' i j ≤ γ'))
    {x y : MarkovCell P} :
    DirectMerge P' γ' (markovCellCongr hsupp x) (markovCellCongr hsupp y) ↔
      DirectMerge P γ x y := by
  refine ⟨fun h ↦ ?_, markovCellCongr_directMerge_fwd hsupp hthr⟩
  have h' := markovCellCongr_directMerge_fwd
    (fun i j hne ↦ (hsupp i j hne).symm) (fun i j hne ↦ (hthr i j hne).symm) h
  rwa [← markovCellCongr_symm hsupp, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply] at h'
theorem markovCellCongr_mergeEquiv_iff {γ γ' : ℝ}
    (hthr : ∀ i j : S, i ≠ j → (0 < P i j ∧ P i j ≤ γ ↔ 0 < P' i j ∧ P' i j ≤ γ'))
    {x y : MarkovCell P} :
    MergeEquiv P' γ' (markovCellCongr hsupp x) (markovCellCongr hsupp y) ↔
      MergeEquiv P γ x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ @Setoid.eqvGen_le _ _ ((MergeEquiv _ _).comap (markovCellCongr hsupp))
    (fun _ _ hd ↦ EqvGen.rel _ _ ((markovCellCongr_directMerge_iff hsupp hthr).mpr hd)) _ _ h⟩
  exact @Setoid.eqvGen_le _ _ ((MergeEquiv P γ).comap (markovCellCongr hsupp).symm)
    (fun a b hd ↦ EqvGen.rel _ _ (by
      have h' := markovCellCongr_directMerge_fwd
        (fun i j hne ↦ (hsupp i j hne).symm) (fun i j hne ↦ (hthr i j hne).symm) hd
      rwa [← markovCellCongr_symm hsupp] at h')) _ _ h
theorem markovCellCongr_image_block {γ γ' : ℝ}
    (hthr : ∀ i j : S, i ≠ j → (0 < P i j ∧ P i j ≤ γ ↔ 0 < P' i j ∧ P' i j ≤ γ'))
    (x : MarkovCell P) :
    markovCellCongr hsupp '' (markovMultivectorField P γ).block x =
      (markovMultivectorField P' γ').block (markovCellCongr hsupp x) := by
  ext y'; obtain ⟨y, rfl⟩ := (markovCellCongr hsupp).surjective y'
  rw [markovMultivectorField_block, markovMultivectorField_block,
    (markovCellCongr hsupp).injective.mem_set_image]
  exact (markovCellCongr_mergeEquiv_iff hsupp hthr).symm
theorem markovCellCongr_image_strata {γ γ' : ℝ}
    (hthr : ∀ i j : S, i ≠ j → (0 < P i j ∧ P i j ≤ γ ↔ 0 < P' i j ∧ P' i j ≤ γ')) :
    (fun W ↦ markovCellCongr hsupp '' W) '' (markovMultivectorField P γ).strata =
      (markovMultivectorField P' γ').strata := by
  rw [← (markovMultivectorField P γ).range_block_eq_strata,
    ← (markovMultivectorField P' γ').range_block_eq_strata]
  ext W'; simp only [mem_image, mem_range]
  refine ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, (markovCellCongr_image_block hsupp hthr x).symm⟩,
    by rintro ⟨x', rfl⟩; obtain ⟨x, rfl⟩ := (markovCellCongr hsupp).surjective x'
       exact ⟨_, ⟨x, rfl⟩, markovCellCongr_image_block hsupp hthr x⟩⟩
end SupportCongrAPI
end MultivectorConstruction

/-! ### Algorithm 1, iterative overlap resolution, and the filtration theorem -/

/-- Step 1 of Algorithm 1 on a linearly ordered state space $S$. -/
def algStep1Init {S : Type*} [LinearOrder S] (P : Matrix S S ℝ) : Set (Set (MarkovCell P)) :=
  (range fun i : S ↦ ({vertexCell P i} : Set (MarkovCell P))) ∪
    {W | ∃ (i j : S) (hlt : i < j) (hpos : 0 < P i j ∨ 0 < P j i), W = {edgeCell P hlt.ne hpos}}
theorem algStep1Init_def {S : Type*} [LinearOrder S] (P : Matrix S S ℝ) :
    algStep1Init P = (range fun i : S ↦ ({vertexCell P i} : Set (MarkovCell P))) ∪
      {W | ∃ (i j : S) (hlt : i < j) (hpos : 0 < P i j ∨ 0 < P j i),
        W = {edgeCell P hlt.ne hpos}} := by rfl
@[simp] theorem algStep1Init_eq_range_singleton {S : Type*} [LinearOrder S] (P : Matrix S S ℝ) :
    algStep1Init P = range fun x : MarkovCell P ↦ ({x} : Set (MarkovCell P)) := by
  ext W; simp only [algStep1Init, mem_union, mem_range, mem_ofPred_eq]
  refine ⟨by rintro (⟨i, rfl⟩ | ⟨i, j, hlt, hpos, rfl⟩); exacts [⟨_, rfl⟩, ⟨_, rfl⟩], ?_⟩
  rintro ⟨x, rfl⟩; rcases markovCell_eq_vertex_or_edge x with ⟨i, rfl⟩ | ⟨i, j, hne, hpos, rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact (lt_or_gt_of_ne hne).elim (fun hij ↦ Or.inr ⟨i, j, hij, hpos, rfl⟩)
      fun hji ↦ Or.inr ⟨j, i, hji, hpos.symm, by rw [edgeCell_symm]⟩

/-- Step 2 candidate family of Algorithm 1 at threshold $\gamma$. -/
def algStep2Candidates {S : Type*} [LinearOrder S] (P : Matrix S S ℝ) (γ : ℝ) :
    Set (Set (MarkovCell P)) :=
  algStep1Init P ∪ {W | ∃ (i j : S) (hne : i ≠ j) (hpos : 0 < P i j ∨ 0 < P j i),
    0 < P i j ∧ P i j ≤ γ ∧ W = {vertexCell P i, edgeCell P hne hpos}}
theorem algStep2Candidates_def {S : Type*} [LinearOrder S] (P : Matrix S S ℝ) (γ : ℝ) :
    algStep2Candidates P γ = algStep1Init P ∪
      {W | ∃ (i j : S) (hne : i ≠ j) (hpos : 0 < P i j ∨ 0 < P j i),
        0 < P i j ∧ P i j ≤ γ ∧ W = {vertexCell P i, edgeCell P hne hpos}} := by rfl
/-- Elementary Step 3 overlap-merging transition replacing overlapping $A \ne B$ by $A \cup B$. -/
def OverlapMergeStep {X : Type*} (ℱ ℱ' : Set (Set X)) : Prop :=
  ∃ A ∈ ℱ, ∃ B ∈ ℱ, A ≠ B ∧ (A ∩ B).Nonempty ∧ ℱ' = (ℱ \ {A, B}) ∪ {A ∪ B}
theorem overlapMergeStep_def {X : Type*} (ℱ ℱ' : Set (Set X)) :
    OverlapMergeStep ℱ ℱ' =
      (∃ A ∈ ℱ, ∃ B ∈ ℱ, A ≠ B ∧ (A ∩ B).Nonempty ∧ ℱ' = (ℱ \ {A, B}) ∪ {A ∪ B}) := by rfl
private def CoverRel {X : Type*} (ℱ : Set (Set X)) (x y : X) : Prop := ∃ A ∈ ℱ, x ∈ A ∧ y ∈ A
private lemma overlapMergeStar_invariants {X : Type*} {ℱ₀ ℱ : Set (Set X)}
    (hsteps : ReflTransGen OverlapMergeStep ℱ₀ ℱ)
    (hne₀ : ∀ W ∈ ℱ₀, W.Nonempty) (hcov₀ : ⋃₀ ℱ₀ = univ) :
    (∀ W ∈ ℱ, W.Nonempty) ∧ ⋃₀ ℱ = univ ∧
      EqvGen.setoid (CoverRel ℱ) = EqvGen.setoid (CoverRel ℱ₀) := by
  induction hsteps with
  | refl => exact ⟨hne₀, hcov₀, rfl⟩
  | @tail G _ _ hstep ih =>
    obtain ⟨hne, hcov, heqv⟩ := ih; rcases hstep with ⟨A, hA, B, hB, _, ⟨z, hzA, hzB⟩, rfl⟩
    let G' := (G \ {A, B}) ∪ {A ∪ B}
    have hsubG : ∀ W ∈ G, ∃ W' ∈ G', W ⊆ W' := fun W hWG ↦ by
      by_cases hWA : W = A; · exact ⟨A ∪ B, Or.inr rfl, hWA ▸ subset_union_left⟩
      by_cases hWB : W = B; · exact ⟨A ∪ B, Or.inr rfl, hWB ▸ subset_union_right⟩
      exact ⟨W, Or.inl ⟨hWG, by simp [hWA, hWB]⟩, Subset.rfl⟩
    refine ⟨fun W hW ↦ hW.elim (fun h ↦ hne W h.1) (fun h ↦ h ▸ ⟨z, Or.inl hzA⟩),
      eq_univ_of_forall fun x ↦ let ⟨W, hWG, hxW⟩ := mem_sUnion.mp (hcov ▸ mem_univ x)
        let ⟨W', hW', hs⟩ := hsubG W hWG; mem_sUnion.mpr ⟨W', hW', hs hxW⟩, ?_⟩
    rw [← heqv]; refine le_antisymm (Setoid.eqvGen_le fun u v ⟨W, hW, hu, hv⟩ ↦
      hW.elim (fun h ↦ EqvGen.rel _ _ ⟨W, h.1, hu, hv⟩) fun h ↦ by
        subst h; exact EqvGen.trans _ _ _
          (hu.elim (fun h ↦ EqvGen.rel _ _ ⟨A, hA, h, hzA⟩)
            (fun h ↦ EqvGen.rel _ _ ⟨B, hB, h, hzB⟩))
          (hv.elim (fun h ↦ EqvGen.rel _ _ ⟨A, hA, hzA, h⟩)
            (fun h ↦ EqvGen.rel _ _ ⟨B, hB, hzB, h⟩)))
      (Setoid.eqvGen_le fun u v ⟨W, hW, hu, hv⟩ ↦
        let ⟨W', hW', hs⟩ := hsubG W hW; EqvGen.rel _ _ ⟨W', hW', hs hu, hs hv⟩)
theorem algStep3_exists_terminal {S : Type*} [Finite S] [LinearOrder S] (P : Matrix S S ℝ)
    (γ : ℝ) : ∃ ℱ, ReflTransGen OverlapMergeStep (algStep2Candidates P γ) ℱ ∧
      ℱ.PairwiseDisjoint id := by
  classical
  let R := {ℱ | ReflTransGen OverlapMergeStep (algStep2Candidates P γ) ℱ}
  let wf := InvImage.wf (fun ℱ : Set (Set (MarkovCell P)) ↦ (Set.toFinite ℱ).toFinset.card)
    wellFounded_lt
  have hne : R.Nonempty := ⟨algStep2Candidates P γ, .refl⟩
  refine ⟨wf.min R hne, wf.min_mem R hne, ?_⟩
  by_contra hdisj; unfold Set.PairwiseDisjoint Set.Pairwise at hdisj; push Not at hdisj
  obtain ⟨A, hA, B, hB, hAB, hinter⟩ := hdisj
  rw [not_disjoint_iff_nonempty_inter, id_eq, id_eq] at hinter
  let ℱ₀ := wf.min R hne; let F₀ := (Set.toFinite ℱ₀).toFinset
  let ℱ₁ : Set (Set (MarkovCell P)) := (ℱ₀ \ {A, B}) ∪ {A ∪ B}
  refine wf.not_lt_min R (ReflTransGen.tail (wf.min_mem R hne) ⟨A, hA, B, hB, hAB, hinter, rfl⟩) ?_
  change (Set.toFinite ℱ₁).toFinset.card < F₀.card
  have hsub : (Set.toFinite ℱ₁).toFinset ⊆ insert (A ∪ B) ((F₀.erase A).erase B) := by
    intro W; simp only [ℱ₁, F₀, Set.Finite.mem_toFinset, mem_union, mem_sdiff, mem_insert_iff,
      mem_singleton_iff, Finset.mem_insert, Finset.mem_erase]; tauto
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_insert_le (A ∪ B) ((F₀.erase A).erase B)
  have hc3 : ((F₀.erase A).erase B).card + 1 = (F₀.erase A).card :=
    Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hAB.symm, (Set.Finite.mem_toFinset _).mpr hB⟩)
  have hc4 : (F₀.erase A).card + 1 = F₀.card :=
    Finset.card_erase_add_one ((Set.Finite.mem_toFinset _).mpr hA)
  omega
theorem algStep3_strata_eq_markovMultivectorField {S : Type*} [LinearOrder S]
    (P : Matrix S S ℝ) (γ : ℝ) {ℱ : Set (Set (MarkovCell P))}
    (hsteps : ReflTransGen OverlapMergeStep (algStep2Candidates P γ) ℱ)
    (hdisj : ℱ.PairwiseDisjoint id) : ℱ = (markovMultivectorField P γ).strata := by
  have hne₀ : ∀ W ∈ algStep2Candidates P γ, W.Nonempty := by
    rintro W (hW | ⟨i, _, _, _, _, _, rfl⟩)
    · rw [algStep1Init_eq_range_singleton] at hW; obtain ⟨x, rfl⟩ := hW; exact ⟨x, rfl⟩
    · exact ⟨vertexCell P i, by simp⟩
  have hcov₀ : ⋃₀ algStep2Candidates P γ = univ := eq_univ_of_forall fun x ↦
    mem_sUnion.mpr ⟨{x}, Or.inl (by rw [algStep1Init_eq_range_singleton]; exact ⟨x, rfl⟩), rfl⟩
  obtain ⟨hneℱ, hcovℱ, heqvℱ⟩ := overlapMergeStar_invariants hsteps hne₀ hcov₀
  let V' : CombinatorialMultivectorField (MarkovCell P) :=
    ⟨ℱ, hneℱ, fun W _ ↦ isLocallyClosed_markovCell P W, hdisj, hcovℱ⟩
  have hblk_iff : ∀ x y, y ∈ V'.block x ↔ CoverRel ℱ x y := fun x y ↦
    ⟨fun hy ↦ ⟨V'.block x, V'.block_mem_strata x, V'.mem_block x, hy⟩,
      fun ⟨W, hW, hx, hy⟩ ↦ V'.eq_block_of_mem hW hx ▸ hy⟩
  have hker : Setoid.ker V'.block = EqvGen.setoid (CoverRel ℱ) := le_antisymm
    (fun u v (h : V'.block u = V'.block v) ↦
      EqvGen.rel _ _ ((hblk_iff u v).mp (h ▸ V'.mem_block v)))
    (Setoid.eqvGen_le fun u v huv ↦ (V'.block_eq_of_mem ((hblk_iff u v).mpr huv)).symm)
  have heqv₀ : EqvGen.setoid (CoverRel (algStep2Candidates P γ)) = MergeEquiv P γ :=
    le_antisymm (Setoid.eqvGen_le fun u v ⟨W, hW, hu, hv⟩ ↦ hW.elim
      (fun hW₁ ↦ by
        rw [algStep1Init_eq_range_singleton] at hW₁; obtain ⟨z, rfl⟩ := hW₁
        simp only [mem_singleton_iff] at hu hv; subst hu hv; exact EqvGen.refl _)
      fun ⟨i, j, hne, hpos, hij₀, hijγ, hWeq⟩ ↦ by
        subst hWeq; simp only [mem_insert_iff, mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact EqvGen.refl _
        · exact EqvGen.rel _ _ (directMerge_vertexCell_edgeCell hne hpos hij₀ hijγ)
        · exact EqvGen.symm _ _
            (EqvGen.rel _ _ (directMerge_vertexCell_edgeCell hne hpos hij₀ hijγ))
        · exact EqvGen.refl _)
      (Setoid.eqvGen_le fun _ _ ⟨i, j, hne, hpos, hij₀, hijγ, hend⟩ ↦ by
        rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact EqvGen.rel _ _
          ⟨{vertexCell P i, edgeCell P hne hpos}, Or.inr ⟨i, j, hne, hpos, hij₀, hijγ, rfl⟩,
            by simp, by simp⟩)
  have hsetoid := Setoid.ext_iff.mp (hker.trans (heqvℱ.trans heqv₀))
  have hblk : V'.block = (markovMultivectorField P γ).block := by
    ext x y; rw [markovMultivectorField_block]
    exact ⟨fun hy ↦ (hsetoid x y).mp (V'.block_eq_of_mem hy).symm,
      fun hm ↦ (hsetoid x y).mpr hm ▸ V'.mem_block y⟩
  change V'.strata = _; rw [← V'.range_block_eq_strata,
    ← (markovMultivectorField P γ).range_block_eq_strata, hblk]
theorem markovMultivectorField_valid {S : Type*} (P : Matrix S S ℝ) (γ : ℝ) (x : MarkovCell P) :
    ∃! W : Set (MarkovCell P),
      W ∈ (markovMultivectorField P γ).strata ∧ IsLocallyClosed W ∧ x ∈ W :=
  ⟨(markovMultivectorField P γ).block x,
    ⟨(markovMultivectorField P γ).block_mem_strata x,
      (markovMultivectorField P γ).isLocallyClosed_block x,
      (markovMultivectorField P γ).mem_block x⟩,
    fun _ ⟨hW, _, hxW⟩ ↦ (markovMultivectorField P γ).eq_block_of_mem hW hxW⟩
theorem markovMultivectorField_coarsens_of_le {S : Type*} (P : Matrix S S ℝ) {γ₁ γ₂ : ℝ}
    (hγ : γ₁ ≤ γ₂) :
    (markovMultivectorField P γ₂).Coarsens (markovMultivectorField P γ₁) := by
  have hle : MergeEquiv P γ₁ ≤ MergeEquiv P γ₂ := Setoid.eqvGen_mono
    fun _ _ ⟨i, j, hne, hpos, hij₀, hijγ₁, hend⟩ ↦ ⟨i, j, hne, hpos, hij₀, hijγ₁.trans hγ, hend⟩
  rw [CombinatorialMultivectorField.coarsens_iff_block_subset]
  intro x y hy; simp only [markovMultivectorField_block, mem_ofPred_eq] at hy ⊢; exact hle hy
theorem markovMultivectorField_coarsens_of_lt {S : Type*} (P : Matrix S S ℝ) {γ₁ γ₂ : ℝ}
    (hγ : γ₁ < γ₂) :
    (markovMultivectorField P γ₂).Coarsens (markovMultivectorField P γ₁) :=
  markovMultivectorField_coarsens_of_le P hγ.le

/-! ### Literal pseudocode discrepancy counterexamples -/

/-- Directed positive-probability edge predicate $P_{i, j} > 0$ on state space $S$. -/
def alg1LiteralEdge {S : Type*} (P : Matrix S S ℝ) (i j : S) : Prop := 0 < P i j
theorem alg1LiteralEdge_def {S : Type*} (P : Matrix S S ℝ) (i j : S) :
    alg1LiteralEdge P i j = (0 < P i j) := by rfl
@[simp] theorem alg1LiteralEdge_iff {S : Type*} {P : Matrix S S ℝ} {i j : S} :
    alg1LiteralEdge P i j ↔ 0 < P i j := Iff.rfl

/-- Two-state row-stochastic transition matrix with $P_{0, 1} = 0$ and $P_{1, 0} = 1 / 2$. -/
noncomputable def alg1MissingEdgeCounterexample : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 0], ![1 / 2, 1 / 2]]
theorem alg1MissingEdgeCounterexample_def :
    alg1MissingEdgeCounterexample = Matrix.of ![![(1 : ℝ), 0], ![1 / 2, 1 / 2]] := by rfl
theorem alg1MissingEdgeCounterexample_mem_rowStochastic :
    alg1MissingEdgeCounterexample ∈ Matrix.rowStochastic ℝ (Fin 2) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [alg1MissingEdgeCounterexample],
      fun i ↦ by fin_cases i <;> norm_num [alg1MissingEdgeCounterexample, Fin.sum_univ_two]⟩

theorem alg1Literal_omits_reverse_edge :
    let P := alg1MissingEdgeCounterexample
    let hpos : 0 < P 0 1 ∨ 0 < P 1 0 := Or.inr (by norm_num [P, alg1MissingEdgeCounterexample])
    edgeCell P (by decide : (0 : Fin 2) ≠ 1) hpos ∈
        (markovMultivectorField P (1 / 2)).block (vertexCell P 1) ∧
      {edgeCell P (by decide : (0 : Fin 2) ≠ 1) hpos} ∈ algStep1Init P ∧
      ∀ i j : Fin 2, i < j → ¬ alg1LiteralEdge P i j := by
  intro P hpos
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_markovMultivectorField_block_iff]
    refine EqvGen.rel _ _ ?_
    rw [← edgeCell_symm P (by decide : (0 : Fin 2) ≠ 1) hpos]
    exact directMerge_vertexCell_edgeCell (by decide : (1 : Fin 2) ≠ 0) hpos.symm
      (by norm_num [P, alg1MissingEdgeCounterexample])
      (by norm_num [P, alg1MissingEdgeCounterexample])
  · rw [algStep1Init_eq_range_singleton]
    exact ⟨_, rfl⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num [P, alg1MissingEdgeCounterexample]

/-- Two-state row-stochastic transition matrix with $P_{0, 1} = 1 / 2$ and $P_{1, 0} = 0$. -/
noncomputable def alg1UnguardedZeroMergeCounterexample : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![0, 1]]
theorem alg1UnguardedZeroMergeCounterexample_def :
    alg1UnguardedZeroMergeCounterexample = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![0, 1]] := by
  rfl
theorem alg1UnguardedZeroMergeCounterexample_mem_rowStochastic :
    alg1UnguardedZeroMergeCounterexample ∈ Matrix.rowStochastic ℝ (Fin 2) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [alg1UnguardedZeroMergeCounterexample],
      fun i ↦ by
        fin_cases i <;> norm_num [alg1UnguardedZeroMergeCounterexample, Fin.sum_univ_two]⟩

theorem alg1Literal_unguarded_zero_reverse_merge :
    let P := alg1UnguardedZeroMergeCounterexample
    ((0 : Fin 2) < 1 ∧ alg1LiteralEdge P 0 1 ∧ P 1 0 ≤ (0 : ℝ)) ∧
      (markovMultivectorField P 0).block (vertexCell P 1) = {vertexCell P 1} ∧
      ∀ W ∈ algStep2Candidates P 0, vertexCell P 1 ∈ W → W = {vertexCell P 1} := by
  intro P
  refine ⟨⟨by decide, by norm_num [P, alg1UnguardedZeroMergeCounterexample],
      by norm_num [P, alg1UnguardedZeroMergeCounterexample]⟩,
    markovMultivectorField_block_of_nonpos P le_rfl (vertexCell P 1), fun W hW hv1 ↦ ?_⟩
  rcases hW with h1 | ⟨_, _, _, _, hij0, hijle, _⟩
  · rw [algStep1Init_eq_range_singleton] at h1
    obtain ⟨x, rfl⟩ := h1
    simp only [mem_singleton_iff] at hv1
    rw [hv1]
  · exact (not_le_of_gt hij0 hijle).elim
end Papers.arxiv_2503_22308
