module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar Rahmatullaev, Akbarkhuja
   Tukhtabaev, "Gibbs measure for mixed spins and mixed types model", arXiv:2511.01507,
   https://arxiv.org/abs/2511.01507. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sym

/-!
# Cayley Trees, $(2, q)$-Ising-Potts Gibbs Measures, and Compatibility Equations

Section 2 of M. Rahmatullaev and A. Tukhtabaev, *"Gibbs measure for mixed spins and mixed types
model"*, `arXiv:2511.01507v1`, formalized under standard Lean axioms.

## Main declarations

* Trees: `ballFinset`, `shellFinset`, `edgeFinsetInBall`, `directSuccessors`, `nearestNeighbors`,
  `downNeighbors`, `dist_regularTreeRoot_eq_depth`, `card_directSuccessors_regularTreeRoot`,
  `card_directSuccessors_of_ne_root`.
* Hamiltonian: `refPotts`, `refSpin`, `concatConfig`, `concatConfigEquiv`, `symm_ising_prod`,
  `symm_potts_prod`, `isingPottsHamiltonian`, and specializations (`_alpha_zero`, `_J_I_zero`,
  `_alpha_one`, `_J_P_zero`, `isingPottsHamiltonian_alpha_one_eq_isingHamiltonian`).
* Measures: `boltzmannWeight`, `partitionFunction`, `finiteGibbsMeasure`, `IsConsistent`,
  `isConsistent_iff_sum`, `splittingGibbsMeasure`, `existsUnique_splittingGibbsMeasure`,
  `splittingGibbsMeasureFromOne`, `existsUnique_splittingGibbsMeasureFromOne`.
* Compatibility: `thetaI`, `thetaP`, `zField`, `SatisfiesCompatEq`,
  `isConsistent_iff_forall_mem_shellFinset`, `forall_isConsistent_iff`,
  `forall_two_le_isConsistent_iff`, `counterexample_isConsistent_one_translationInvariant`.

## Source correspondence

`Ising-Potts.tex` (`arXiv:2511.01507` v1, lines 147–366): tree
balls/shells, Eq. (1), Eq. (2), Remark 1, Eqs. (3)–(5), Kolmogorov
extension, and Theorem 1.
-/

public section

namespace Papers.arxiv_2511_01507

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal

/-! ### Rooted trees, balls, shells, edges, and the Cayley tree -/

section TreeCombinatorics

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] (x₀ : V)

/-- The closed ball $V_n = \{x \in V \mid d(x, x_0) \le n\}$ of radius $n$ around $x_0$. -/
@[expose] noncomputable def ballFinset (n : ℕ) : Finset V := hG.ballFinset x₀ n

/-- Definitional unfolding of `ballFinset`. -/
theorem ballFinset_def (n : ℕ) : ballFinset hG x₀ n = hG.ballFinset x₀ n := rfl

/-- Membership in `ballFinset hG x₀ n` is equivalent to `G.dist x₀ v ≤ n`. -/
@[simp, grind =] theorem mem_ballFinset_iff {n : ℕ} {v : V} : v ∈ ballFinset hG x₀ n ↔
    G.dist x₀ v ≤ n := by rw [ballFinset_def, hG.mem_ballFinset_iff, vertexLength_def]

/-- The closed ball of radius $0$ around $x_0$ is $\{x_0\}$. -/
@[simp] theorem ballFinset_zero : ballFinset hG x₀ 0 = {x₀} := by
  ext v; simp [hG.connected.dist_eq_zero_iff, eq_comm]

/-- The root $x_0$ lies in every closed ball `ballFinset hG x₀ n`. -/
theorem root_mem_ballFinset (n : ℕ) : x₀ ∈ ballFinset hG x₀ n := by simp

/-- Every closed ball `ballFinset hG x₀ n` is nonempty. -/
theorem ballFinset_nonempty (n : ℕ) : (ballFinset hG x₀ n).Nonempty :=
  ⟨x₀, root_mem_ballFinset hG x₀ n⟩

/-- Closed balls are monotone in the radius. -/
theorem ballFinset_mono {m n : ℕ} (hmn : m ≤ n) : ballFinset hG x₀ m ⊆ ballFinset hG x₀ n :=
  fun _ hv ↦ by simp only [mem_ballFinset_iff] at hv ⊢; omega

/-- The sphere (shell) $W_n = \{x \in V \mid d(x, x_0) = n\}$ at distance $n$ from $x_0$. -/
@[expose] noncomputable def shellFinset (n : ℕ) : Finset V :=
  @Finset.filter V (fun x ↦ G.dist x₀ x = n) (Classical.decPred _) (ballFinset hG x₀ n)

/-- Membership in `shellFinset hG x₀ n` is equivalent to `G.dist x₀ v = n`. -/
@[simp, grind =] theorem mem_shellFinset_iff {n : ℕ} {v : V} :
    v ∈ shellFinset hG x₀ n ↔ G.dist x₀ v = n := by
  simp only [shellFinset, Finset.mem_filter, mem_ballFinset_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_eq h, h⟩⟩

/-- The shell at radius $0$ is $\{x_0\}$. -/
@[simp] theorem shellFinset_zero : shellFinset hG x₀ 0 = {x₀} := by
  ext v; simp [hG.connected.dist_eq_zero_iff, eq_comm]

/-- Every shell $W_n$ is contained in $V_n$. -/
theorem shellFinset_subset_ballFinset (n : ℕ) : shellFinset hG x₀ n ⊆ ballFinset hG x₀ n :=
  fun _ hv ↦ by rw [mem_shellFinset_iff] at hv; rw [mem_ballFinset_iff]; omega

/-- For $n \ge 1$, $V_{n-1}$ and $W_n$ are disjoint. -/
theorem disjoint_ballFinset_shellFinset {n : ℕ} (_hn : 1 ≤ n) :
    Disjoint (ballFinset hG x₀ (n - 1)) (shellFinset hG x₀ n) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rw [mem_ballFinset_iff] at h1; rw [mem_shellFinset_iff] at h2; omega

/-- For $n \ge 1$, a vertex in $V_n \setminus V_{n-1}$ lies in $W_n$. -/
theorem mem_shellFinset_of_mem_ballFinset_notMem {n : ℕ} (hn : 1 ≤ n) {v : V}
    (hv : v ∈ ballFinset hG x₀ n) (hv' : v ∉ ballFinset hG x₀ (n - 1)) :
    v ∈ shellFinset hG x₀ n := by rw [mem_ballFinset_iff] at hv hv'; rw [mem_shellFinset_iff]; omega

/-- For $n \ge 1$, $V_n = V_{n-1} \sqcup W_n$. -/
theorem ballFinset_eq_disjUnion {n : ℕ} (hn : 1 ≤ n) : ballFinset hG x₀ n =
    (ballFinset hG x₀ (n - 1)).disjUnion (shellFinset hG x₀ n)
      (disjoint_ballFinset_shellFinset hG x₀ hn) := by
  ext v; simp only [Finset.mem_disjUnion, mem_ballFinset_iff, mem_shellFinset_iff]; omega

/-- The finite set $S(x)$ of direct successors (children) of $x$ relative to $x_0$. -/
@[expose] noncomputable def directSuccessors (x : V) : Finset V := hG.childrenFinset x₀ x

/-- Definitional unfolding of `directSuccessors`. -/
theorem directSuccessors_def (x : V) : directSuccessors hG x₀ x = hG.childrenFinset x₀ x := rfl

/-- Membership in `directSuccessors hG x₀ x` is equivalent to `hG.IsChild x₀ x y`. -/
@[simp, grind =] theorem mem_directSuccessors_iff {x y : V} :
    y ∈ directSuccessors hG x₀ x ↔ hG.IsChild x₀ x y := hG.mem_childrenFinset_iff

/-- Metric characterization of `directSuccessors`. -/
theorem mem_directSuccessors_iff_dist {x y : V} : y ∈ directSuccessors hG x₀ x ↔
    G.Adj x y ∧ G.dist x₀ y = G.dist x₀ x + 1 := by
  rw [mem_directSuccessors_iff, hG.isChild_iff_adj_and_dist_eq]

/-- For $x \in W_n$, $y \in S(x)$ iff $y \in W_{n+1}$ and $d(x, y) = 1$. -/
theorem mem_directSuccessors_of_mem_shellFinset {x : V} {n : ℕ} (hx : x ∈ shellFinset hG x₀ n)
    {y : V} : y ∈ directSuccessors hG x₀ x ↔ y ∈ shellFinset hG x₀ (n + 1) ∧ G.dist x y = 1 := by
  rw [mem_shellFinset_iff] at hx
  rw [mem_directSuccessors_iff_dist, mem_shellFinset_iff, dist_eq_one_iff_adj, hx, and_comm]

/-- Distinct vertices have disjoint sets of direct successors. -/
theorem disjoint_directSuccessors {x₁ x₂ : V} (hne : x₁ ≠ x₂) : Disjoint (directSuccessors hG x₀ x₁)
    (directSuccessors hG x₀ x₂) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ hne
  (((mem_directSuccessors_iff hG x₀).mp h1).unique_parent ((mem_directSuccessors_iff hG x₀).mp h2))

/-- For $n \ge 1$, every $y \in W_n$ has parent in $W_{n-1}$ and lies in $S(\mathrm{parent}(y))$.
-/
theorem treeParent_mem_shellFinset {n : ℕ} (hn : 1 ≤ n) {y : V} (hy : y ∈ shellFinset hG x₀ n) :
    hG.treeParent x₀ y ∈ shellFinset hG x₀ (n - 1) ∧
      y ∈ directSuccessors hG x₀ (hG.treeParent x₀ y) := by
  rw [mem_shellFinset_iff] at hy; have hne : y ≠ x₀ := by rintro rfl; simp at hy; omega
  have hdist := hG.vertexLength_treeParent_add_one hne
  rw [vertexLength_def, vertexLength_def] at hdist
  exact ⟨(mem_shellFinset_iff hG x₀).mpr (by omega),
    (mem_directSuccessors_iff hG x₀).mpr (hG.isChild_treeParent hne)⟩

/-- For $n \ge 1$, $W_n$ is the disjoint union of $S(x)$ over $x \in W_{n-1}$. -/
theorem shellFinset_eq_biUnion_directSuccessors {n : ℕ} (hn : 1 ≤ n) :
    shellFinset hG x₀ n = @Finset.biUnion V V (Classical.decEq V) (shellFinset hG x₀ (n - 1))
        (directSuccessors hG x₀) := by
  classical ext y; simp only [Finset.mem_biUnion, mem_directSuccessors_iff]
  refine ⟨fun hy ↦ let ⟨hx, hy'⟩ := treeParent_mem_shellFinset hG x₀ hn hy
      ⟨hG.treeParent x₀ y, hx, (mem_directSuccessors_iff hG x₀).mp hy'⟩, fun ⟨_, hx, hxy⟩ ↦ ?_⟩
  rw [mem_shellFinset_iff] at hx ⊢
  have := hxy.vertexLength_eq; rw [vertexLength_def, vertexLength_def] at this; omega

/-- The nearest-neighbor finset $S_1(x) = \{y \in V \mid d(x, y) = 1\}$. -/
@[expose] def nearestNeighbors (G : SimpleGraph V) [G.LocallyFinite] (x : V) : Finset V :=
  G.neighborFinset x

/-- Membership in `nearestNeighbors G x` is equivalent to `G.dist x y = 1`. -/
@[simp, grind =] theorem mem_nearestNeighbors_iff {G : SimpleGraph V} [G.LocallyFinite] {x y : V} :
    y ∈ nearestNeighbors G x ↔ G.dist x y = 1 := by
  rw [nearestNeighbors, mem_neighborFinset, dist_eq_one_iff_adj]

/-- The downward neighbor set $x\downarrow = S_1(x) \setminus S(x)$. -/
@[expose] noncomputable def downNeighbors (x : V) : Finset V := by
  classical exact nearestNeighbors G x \ directSuccessors hG x₀ x

/-- Membership in `downNeighbors hG x₀ x`. -/
@[simp, grind =] theorem mem_downNeighbors_iff {x y : V} : y ∈ downNeighbors hG x₀ x ↔
    G.Adj x y ∧ ¬hG.IsChild x₀ x y := by
  classical rw [downNeighbors, Finset.mem_sdiff, mem_nearestNeighbors_iff, dist_eq_one_iff_adj,
    mem_directSuccessors_iff]

/-- The root $x_0$ has empty downward neighbor set $x_0\downarrow = \emptyset$. -/
@[simp] theorem downNeighbors_root : downNeighbors hG x₀ x₀ = ∅ := by
  ext y; simp only [mem_downNeighbors_iff, hG.isChild_def, Finset.notMem_empty, iff_false]
  exact fun ⟨hadj, hnot⟩ ↦ hnot ⟨hadj, hG.isAncestor_root x₀ y⟩

/-- Every non-root $x \ne x_0$ has downward neighbor set $\{hG.\mathrm{treeParent}\,x_0\,x\}$. -/
theorem downNeighbors_of_ne {x : V} (hx : x ≠ x₀) :
    downNeighbors hG x₀ x = {hG.treeParent x₀ x} := by
  ext y; simp only [mem_downNeighbors_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hadj, hnot⟩ ↦ ?_, fun h ↦ h ▸ ?_⟩
  · rcases (hG.adj_iff_isChild_or_isChild (o := x₀)).mp hadj with hchild | hpar
    · exact absurd hchild hnot
    · exact ((hG.treeParent_eq_iff hx).mpr hpar).symm
  · have hpar := hG.isChild_treeParent hx
    refine ⟨hpar.adj.symm, fun hc ↦ ?_⟩
    have := hpar.vertexLength_eq; have := hc.vertexLength_eq; omega

/-- The finite set $L_n = \{\langle x, y \rangle \in L \mid x, y \in V_n\}$ of edges in $V_n$. -/
@[expose] noncomputable def edgeFinsetInBall (n : ℕ) : Finset (Sym2 V) :=
  @Finset.filter (Sym2 V) (fun e ↦ e ∈ G.edgeSet) (Classical.decPred _) (ballFinset hG x₀ n).sym2

/-- Membership of `s(u, v)` in `edgeFinsetInBall hG x₀ n`. -/
@[simp, grind =] theorem mk_mem_edgeFinsetInBall_iff {n : ℕ} {u v : V} :
    s(u, v) ∈ edgeFinsetInBall hG x₀ n ↔
      u ∈ ballFinset hG x₀ n ∧ v ∈ ballFinset hG x₀ n ∧ G.Adj u v := by
  simp only [edgeFinsetInBall, Finset.mem_filter, Finset.mk_mem_sym2_iff, mem_edgeSet, and_assoc]

/-- The edge set $L_0$ inside $\{x_0\}$ is empty. -/
@[simp] theorem edgeFinsetInBall_zero : edgeFinsetInBall hG x₀ 0 = ∅ := by
  ext e; induction e using Sym2.ind with
  | _ u v =>
    simp only [mk_mem_edgeFinsetInBall_iff, ballFinset_zero, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro rfl rfl hadj; exact hadj.ne rfl

/-- Edge sets `edgeFinsetInBall` are monotone in the radius. -/
theorem edgeFinsetInBall_mono {m n : ℕ} (hmn : m ≤ n) :
    edgeFinsetInBall hG x₀ m ⊆ edgeFinsetInBall hG x₀ n := fun e he ↦ by
  induction e using Sym2.ind with
  | _ u v =>
    rw [mk_mem_edgeFinsetInBall_iff] at he ⊢
    exact ⟨ballFinset_mono hG x₀ hmn he.1, ballFinset_mono hG x₀ hmn he.2.1, he.2.2⟩

/-- The boundary layer of edges connecting $W_{n-1}$ to $W_n$ for $n \ge 1$. -/
@[expose] noncomputable def boundaryEdgeFinset (n : ℕ) : Finset (Sym2 V) := by
  classical exact (shellFinset hG x₀ (n - 1)).biUnion fun x ↦
    (directSuccessors hG x₀ x).image fun y ↦ s(x, y)

private lemma boundaryEdgeFinset_mem_iff {u v : V} {n : ℕ} :
    s(u, v) ∈ boundaryEdgeFinset hG x₀ n ↔
      (u ∈ shellFinset hG x₀ (n - 1) ∧ v ∈ directSuccessors hG x₀ u) ∨
        (v ∈ shellFinset hG x₀ (n - 1) ∧ u ∈ directSuccessors hG x₀ v) := by
  classical simp only [boundaryEdgeFinset, Finset.mem_biUnion, Finset.mem_image, Sym2.eq_iff]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1 ▸ hx, h1 ▸ h2 ▸ hy⟩)
      (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1 ▸ hx, h1 ▸ h2 ▸ hy⟩),
    fun h ↦ h.elim (fun ⟨hu, hv⟩ ↦ ⟨u, hu, v, hv, Or.inl ⟨rfl, rfl⟩⟩)
      (fun ⟨hv, hu⟩ ↦ ⟨v, hv, u, hu, Or.inr ⟨rfl, rfl⟩⟩)⟩

/-- For $n \ge 1$, $L_{n-1}$ and the boundary edge layer are disjoint. -/
theorem disjoint_edgeFinsetInBall_boundaryEdgeFinset {n : ℕ} (_hn : 1 ≤ n) :
    Disjoint (edgeFinsetInBall hG x₀ (n - 1)) (boundaryEdgeFinset hG x₀ n) :=
  Finset.disjoint_left.mpr fun e he1 he2 ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      rw [mk_mem_edgeFinsetInBall_iff] at he1; rw [boundaryEdgeFinset_mem_iff] at he2
      rcases he2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · rw [mem_shellFinset_iff] at hu; rw [mem_directSuccessors_iff_dist] at hv
        have := (mem_ballFinset_iff hG x₀).mp he1.2.1; omega
      · rw [mem_shellFinset_iff] at hv; rw [mem_directSuccessors_iff_dist] at hu
        have := (mem_ballFinset_iff hG x₀).mp he1.1; omega

/-- For $n \ge 1$, $L_n = L_{n-1} \sqcup \partial L_n$. -/
theorem edgeFinsetInBall_eq_disjUnion {n : ℕ} (hn : 1 ≤ n) :
    edgeFinsetInBall hG x₀ n = (edgeFinsetInBall hG x₀ (n - 1)).disjUnion
        (boundaryEdgeFinset hG x₀ n) (disjoint_edgeFinsetInBall_boundaryEdgeFinset hG x₀ hn) := by
  ext e; induction e using Sym2.ind with | _ u v =>
  rw [Finset.mem_disjUnion, mk_mem_edgeFinsetInBall_iff, mk_mem_edgeFinsetInBall_iff,
    boundaryEdgeFinset_mem_iff]
  refine ⟨fun ⟨hu, hv, hadj⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_ballFinset_iff] at hu hv
    rcases (hG.adj_iff_isChild_or_isChild (o := x₀)).mp hadj with huv | hvu
    · have := (hG.isChild_iff_adj_and_dist_eq.mp huv).2
      by_cases hle : G.dist x₀ v ≤ n - 1
      · exact Or.inl ⟨(mem_ballFinset_iff hG x₀).mpr (by omega),
          (mem_ballFinset_iff hG x₀).mpr hle, hadj⟩
      · exact Or.inr (Or.inl ⟨(mem_shellFinset_iff hG x₀).mpr (by omega),
          (mem_directSuccessors_iff hG x₀).mpr huv⟩)
    · have := (hG.isChild_iff_adj_and_dist_eq.mp hvu).2
      by_cases hle : G.dist x₀ u ≤ n - 1
      · exact Or.inl ⟨(mem_ballFinset_iff hG x₀).mpr hle,
          (mem_ballFinset_iff hG x₀).mpr (by omega), hadj⟩
      · exact Or.inr (Or.inr ⟨(mem_shellFinset_iff hG x₀).mpr (by omega),
          (mem_directSuccessors_iff hG x₀).mpr hvu⟩)
  · rcases h with ⟨hu, hv, hadj⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact ⟨ballFinset_mono hG x₀ (Nat.sub_le n 1) hu,
        ballFinset_mono hG x₀ (Nat.sub_le n 1) hv, hadj⟩
    · rw [mem_shellFinset_iff] at hu; rw [mem_directSuccessors_iff_dist] at hv
      exact ⟨(mem_ballFinset_iff hG x₀).mpr (by omega),
        (mem_ballFinset_iff hG x₀).mpr (by omega), hv.1⟩
    · rw [mem_shellFinset_iff] at hv; rw [mem_directSuccessors_iff_dist] at hu
      exact ⟨(mem_ballFinset_iff hG x₀).mpr (by omega),
        (mem_ballFinset_iff hG x₀).mpr (by omega), hu.1.symm⟩

/-- Splitting a symmetric edge sum over $L_n$ ($n \ge 1$) into $L_{n-1}$ plus boundary sum. -/
theorem sum_edgeFinsetInBall_eq_add {M : Type*} [AddCommMonoid M]
    {n : ℕ} (hn : 1 ≤ n) (f : V → V → M) (hf : ∀ x y, f x y = f y x) :
    (∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨f, hf⟩ e) =
      (∑ e ∈ edgeFinsetInBall hG x₀ (n - 1), Sym2.lift ⟨f, hf⟩ e) +
        ∑ x ∈ shellFinset hG x₀ (n - 1), ∑ y ∈ directSuccessors hG x₀ x, f x y := by
  classical
  rw [edgeFinsetInBall_eq_disjUnion hG x₀ hn, Finset.sum_disjUnion]; congr 1
  change (∑ e ∈ (shellFinset hG x₀ (n - 1)).biUnion
      (fun x ↦ (directSuccessors hG x₀ x).image (fun y ↦ s(x, y))), Sym2.lift ⟨f, hf⟩ e) = _
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_image fun _ _ _ _ h ↦
      (Sym2.eq_iff.mp h).elim (fun h' ↦ h'.2) (fun h' ↦ h'.2.trans h'.1)]
    simp only [Sym2.lift_mk]
  · intro x₁ hx₁ x₂ hx₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro e he₁ he₂
    rw [Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨y₁, hy₁, rfl⟩; rcases he₂ with ⟨y₂, hy₂, heq⟩
    simp only [Finset.mem_coe, mem_shellFinset_iff] at hx₁ hx₂
    rw [mem_directSuccessors_iff_dist] at hy₁ hy₂
    exact (Sym2.eq_iff.mp heq).elim (fun h' ↦ hne h'.1.symm)
      (fun h' ↦ by have := h'.1 ▸ hx₂; omega)

/-! ### Cayley tree $\Gamma^k$ (`regularTreeGraph (k + 1)`) -/

private lemma depth_le_add_walk_length {k : ℕ} :
    ∀ {u w : RegularTreeBranch k} (p : (regularTreeBranchGraph k).Walk u w),
      w.depth ≤ u.depth + p.length
  | _, _, .nil => le_rfl
  | _, _, .cons hadj tail => by
    have hstep : ∀ {a b : RegularTreeBranch k},
        (regularTreeBranchGraph k).Adj a b → b.depth ≤ a.depth + 1 := fun hab ↦ by
      rcases regularTreeBranchGraph_adj.mp hab with hba | hab'
      · rw [RegularTreeBranch.depth_of_parent_eq_some hba]
      · rw [RegularTreeBranch.depth_of_parent_eq_some hab']; omega
    have := depth_le_add_walk_length tail; have := hstep hadj; rw [Walk.length_cons]; omega

private lemma exists_walk_from_base_length_eq_depth {k : ℕ} (v : RegularTreeBranch k) :
    ∃ p : (regularTreeBranchGraph k).Walk RegularTreeBranch.base v, p.length = v.depth := by
  cases v with
  | base => exact ⟨.nil, rfl⟩
  | branch j l =>
    induction l with
    | nil => exact ⟨.cons (regularTreeBranchGraph_adj.mpr (Or.inl rfl)) .nil, rfl⟩
    | cons _ _ ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨p.concat (regularTreeBranchGraph_adj.mpr (Or.inl rfl)), by simp [hp]⟩

/-- Distance from `regularTreeRoot (k + 1)` in `regularTreeGraph (k + 1)` equals `v.depth`. -/
theorem dist_regularTreeRoot_eq_depth (k : ℕ) (v : RegularTreeBranch k) :
    (regularTreeGraph (k + 1)).dist (regularTreeRoot (k + 1)) v = v.depth := by
  change (regularTreeBranchGraph k).dist RegularTreeBranch.base v = v.depth; apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_from_base_length_eq_depth v
    simpa [hp] using SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := (isTree_regularTreeGraph (k + 1)).connected.exists_walk_length_eq_dist
      (RegularTreeBranch.base : RegularTreeVertex (k + 1)) v
    change (regularTreeBranchGraph k).Walk RegularTreeBranch.base v at p
    have hle := depth_le_add_walk_length p; rw [RegularTreeBranch.depth_base, zero_add] at hle
    change v.depth ≤ (regularTreeBranchGraph k).dist RegularTreeBranch.base v
    change p.length = (regularTreeBranchGraph k).dist RegularTreeBranch.base v at hp; omega

/-- Direct successors of `regularTreeRoot (k + 1)` in `regularTreeGraph (k + 1)`. -/
theorem directSuccessors_regularTreeRoot (k : ℕ) :
    directSuccessors (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
        (regularTreeRoot (k + 1)) = (Finset.univ : Finset (Fin (k + 1))).image
        fun j ↦ (RegularTreeBranch.branch j [] : RegularTreeVertex (k + 1)) := by
  ext y; let r : RegularTreeVertex (k + 1) := regularTreeRoot (k + 1)
  change y ∈ directSuccessors (isTree_regularTreeGraph (k + 1)) r r ↔ _
  have hdr : (regularTreeGraph (k + 1)).dist r r = 0 := dist_self
  rw [mem_directSuccessors_iff_dist, dist_regularTreeRoot_eq_depth k y, hdr]
  let S : Finset (RegularTreeBranch k) :=
    (Finset.univ : Finset (Fin (k + 1))).image fun j' ↦ RegularTreeBranch.branch j' []
  rcases (y : RegularTreeBranch k) with _ | ⟨j, l⟩
  · change (regularTreeBranchGraph k).Adj .base .base ∧ _ ↔ RegularTreeBranch.base ∈ S; simp [S]
  · cases l with
    | nil =>
      change (regularTreeBranchGraph k).Adj .base (.branch j []) ∧ _ ↔
        RegularTreeBranch.branch j [] ∈ S
      simp only [S, regularTreeBranchGraph_adj, RegularTreeBranch.parent_branch_nil,
        RegularTreeBranch.parent_base, RegularTreeBranch.depth_branch, List.length_nil,
        Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ ⟨j, rfl⟩, fun ⟨_, h⟩ ↦ by cases h; exact ⟨Or.inl trivial, trivial⟩⟩
    | cons c l =>
      change (regularTreeBranchGraph k).Adj .base (.branch j (c :: l)) ∧ _ ↔
        RegularTreeBranch.branch j (c :: l) ∈ S
      simp [S, regularTreeBranchGraph_adj]

/-- The root of `regularTreeGraph (k + 1)` has `k + 1` direct successors. -/
theorem card_directSuccessors_regularTreeRoot (k : ℕ) :
    (directSuccessors (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
      (regularTreeRoot (k + 1))).card = k + 1 := by
  rw [directSuccessors_regularTreeRoot]
  change ((Finset.univ : Finset (Fin (k + 1))).image
    fun j ↦ RegularTreeBranch.branch j []).card = k + 1
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl), Finset.card_fin]

/-- Direct successors of a non-root vertex `RegularTreeBranch.branch j l`. -/
theorem directSuccessors_regularTreeBranch (k : ℕ) (j : Fin (k + 1)) (l : List (Fin k)) :
    directSuccessors (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
        (RegularTreeBranch.branch j l) = (Finset.univ : Finset (Fin k)).image
        fun c ↦ (RegularTreeBranch.branch j (c :: l) : RegularTreeVertex (k + 1)) := by
  ext y; let r : RegularTreeVertex (k + 1) := regularTreeRoot (k + 1)
  let x : RegularTreeVertex (k + 1) := RegularTreeBranch.branch j l
  change y ∈ directSuccessors (isTree_regularTreeGraph (k + 1)) r x ↔ _
  rw [mem_directSuccessors_iff_dist, dist_regularTreeRoot_eq_depth k y,
    dist_regularTreeRoot_eq_depth k _]
  let y' : RegularTreeBranch k := y
  change (regularTreeBranchGraph k).Adj (.branch j l) y' ∧
      y'.depth = (RegularTreeBranch.branch j l).depth + 1 ↔
    y' ∈ (Finset.univ : Finset (Fin k)).image fun c ↦ RegularTreeBranch.branch j (c :: l)
  rw [regularTreeBranchGraph_adj]; constructor
  · rintro ⟨hpar | hchild, hdep⟩
    · cases hy : y' with
      | base => simp [hy] at hdep
      | branch _ l' => cases l' with
        | nil => simp [hy] at hdep
        | cons c _ =>
          simp only [hy, RegularTreeBranch.parent_branch_cons, Option.some.injEq] at hpar
          cases hpar; exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
    · have hlt := RegularTreeBranch.depth_of_parent_eq_some hchild
      simp only [RegularTreeBranch.depth_branch] at hlt hdep; omega
  · intro hmem; rcases Finset.mem_image.mp hmem with ⟨c, _, hy⟩
    refine ⟨Or.inl ?_, ?_⟩ <;> simp [← hy]

/-- Every non-root vertex of `regularTreeGraph (k + 1)` has `k` direct successors. -/
theorem card_directSuccessors_of_ne_root (k : ℕ) {x : RegularTreeVertex (k + 1)}
    (hx : x ≠ regularTreeRoot (k + 1)) :
    (directSuccessors (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1)) x).card = k := by
  change (x : RegularTreeBranch k) ≠ RegularTreeBranch.base at hx
  cases h : (x : RegularTreeBranch k) with
  | base => exact absurd h hx
  | branch j l =>
    trans ((Finset.univ : Finset (Fin k)).image fun c ↦ RegularTreeBranch.branch j (c :: l)).card
    · exact congrArg Finset.card (directSuccessors_regularTreeBranch k j l)
    · rw [Finset.card_image_of_injective _ (fun _ _ h' ↦ by cases h'; rfl), Finset.card_fin]

end TreeCombinatorics

/-! ### Spins, configuration concatenation, and the $(2, q)$-Ising-Potts Hamiltonian -/

section HamiltonianAndSpins

/-- Reference Potts spin state ($q \in \{1, \dots, q\}$) in `Fin q`. -/
@[expose] def refPotts (q : ℕ) [NeZero q] : Fin q := ⟨q - 1, Nat.sub_lt (NeZero.pos q) Nat.one_pos⟩

/-- Definitional unfolding of `refPotts`. -/
theorem refPotts_def (q : ℕ) [NeZero q] :
    refPotts q = ⟨q - 1, Nat.sub_lt (NeZero.pos q) Nat.one_pos⟩ := rfl

/-- Reference single-site spin pair `(-1, q)` represented as `(false, refPotts q)`. -/
@[expose] def refSpin (q : ℕ) [NeZero q] : Bool × Fin q := (false, refPotts q)

/-- Definitional unfolding of `refSpin`. -/
theorem refSpin_def (q : ℕ) [NeZero q] : refSpin q = (false, refPotts q) := rfl

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] (x₀ : V)

/-- Total extension of a finite-volume configuration `A → Bool × Fin q` to `V → Bool × Fin q`. -/
@[expose] noncomputable def extendConfig {q : ℕ} [NeZero q] (A : Finset V) (σ : A → Bool × Fin q)
    (v : V) : Bool × Fin q := by classical exact if hv : v ∈ A then σ ⟨v, hv⟩ else refSpin q

/-- Evaluating `extendConfig` inside `A`. -/
@[simp, grind =] theorem extendConfig_of_mem {q : ℕ} [NeZero q] {A : Finset V}
    (σ : A → Bool × Fin q) {v : V} (hv : v ∈ A) : extendConfig A σ v = σ ⟨v, hv⟩ := by
  classical simp only [extendConfig]; split_ifs; rfl

/-- Evaluating `extendConfig` outside `A`. -/
@[simp, grind =] theorem extendConfig_of_notMem {q : ℕ} [NeZero q] {A : Finset V}
    (σ : A → Bool × Fin q) {v : V} (hv : v ∉ A) : extendConfig A σ v = refSpin q := by
  classical simp only [extendConfig]; split_ifs; rfl

/-- Concatenation of configurations on $V_{n-1}$ and $W_n$ to $V_n = V_{n-1} \sqcup W_n$. -/
@[expose] noncomputable def concatConfig {q : ℕ} {n : ℕ} (hn : 1 ≤ n)
    (σ₁ : ballFinset hG x₀ (n - 1) → Bool × Fin q) (σ₂ : shellFinset hG x₀ n → Bool × Fin q) :
    ballFinset hG x₀ n → Bool × Fin q := by
  classical
  exact fun v ↦ if hv : v.1 ∈ ballFinset hG x₀ (n - 1) then σ₁ ⟨v.1, hv⟩
    else σ₂ ⟨v.1, mem_shellFinset_of_mem_ballFinset_notMem hG x₀ hn v.2 hv⟩

/-- Evaluating `concatConfig` on $V_{n-1}$. -/
@[simp, grind =] theorem concatConfig_of_mem_ball {q : ℕ} {n : ℕ} (hn : 1 ≤ n)
    (σ₁ : ballFinset hG x₀ (n - 1) → Bool × Fin q) (σ₂ : shellFinset hG x₀ n → Bool × Fin q)
    {v : V} (hv : v ∈ ballFinset hG x₀ (n - 1)) :
    concatConfig hG x₀ hn σ₁ σ₂ ⟨v, ballFinset_mono hG x₀ (Nat.sub_le n 1) hv⟩ = σ₁ ⟨v, hv⟩ := by
  classical simp only [concatConfig]; split_ifs; rfl

/-- Evaluating `concatConfig` on $W_n$. -/
@[simp, grind =] theorem concatConfig_of_mem_shell {q : ℕ} {n : ℕ} (hn : 1 ≤ n)
    (σ₁ : ballFinset hG x₀ (n - 1) → Bool × Fin q) (σ₂ : shellFinset hG x₀ n → Bool × Fin q)
    {v : V} (hv : v ∈ shellFinset hG x₀ n) :
    concatConfig hG x₀ hn σ₁ σ₂ ⟨v, shellFinset_subset_ballFinset hG x₀ n hv⟩ = σ₂ ⟨v, hv⟩ := by
  classical have := Finset.disjoint_right.mp (disjoint_ballFinset_shellFinset hG x₀ hn) hv
  simp only [concatConfig]; split_ifs; rfl

/-- Restricting `concatConfig hn σ₁ σ₂` to $V_{n-1}$ recovers `σ₁`. -/
@[simp] theorem restrict_concatConfig_ball {q : ℕ} {n : ℕ} (hn : 1 ≤ n)
    (σ₁ : ballFinset hG x₀ (n - 1) → Bool × Fin q) (σ₂ : shellFinset hG x₀ n → Bool × Fin q) :
    Finset.restrict₂ (π := fun _ ↦ Bool × Fin q) (ballFinset_mono hG x₀ (Nat.sub_le n 1))
        (concatConfig hG x₀ hn σ₁ σ₂) = σ₁ :=
  funext fun ⟨_, hv⟩ ↦ concatConfig_of_mem_ball hG x₀ hn σ₁ σ₂ hv

/-- Restricting `concatConfig hn σ₁ σ₂` to $W_n$ recovers `σ₂`. -/
@[simp] theorem restrict_concatConfig_shell {q : ℕ} {n : ℕ} (hn : 1 ≤ n)
    (σ₁ : ballFinset hG x₀ (n - 1) → Bool × Fin q) (σ₂ : shellFinset hG x₀ n → Bool × Fin q) :
    Finset.restrict₂ (π := fun _ ↦ Bool × Fin q) (shellFinset_subset_ballFinset hG x₀ n)
        (concatConfig hG x₀ hn σ₁ σ₂) = σ₂ :=
  funext fun ⟨_, hv⟩ ↦ concatConfig_of_mem_shell hG x₀ hn σ₁ σ₂ hv

/-- Equivalence $\Omega_{V_{n-1}} \times \Omega_{W_n} \simeq \Omega_{V_n}$ via `concatConfig`. -/
noncomputable def concatConfigEquiv {q : ℕ} {n : ℕ} (hn : 1 ≤ n) :
    (ballFinset hG x₀ (n - 1) → Bool × Fin q) × (shellFinset hG x₀ n → Bool × Fin q) ≃
      (ballFinset hG x₀ n → Bool × Fin q) where
  toFun p := concatConfig hG x₀ hn p.1 p.2
  invFun σ :=
    (Finset.restrict₂ (π := fun _ ↦ Bool × Fin q) (ballFinset_mono hG x₀ (Nat.sub_le n 1)) σ,
      Finset.restrict₂ (π := fun _ ↦ Bool × Fin q) (shellFinset_subset_ballFinset hG x₀ n) σ)
  left_inv p := by ext <;> simp
  right_inv σ := by
    funext ⟨v, hv⟩; classical
    by_cases hv' : v ∈ ballFinset hG x₀ (n - 1)
    · simpa only [Finset.restrict₂_def] using concatConfig_of_mem_ball hG x₀ hn _ _ hv'
    · simpa only [Finset.restrict₂_def] using concatConfig_of_mem_shell hG x₀ hn _ _
        (mem_shellFinset_of_mem_ballFinset_notMem hG x₀ hn hv hv')

/-- Symmetry of the Ising nearest-neighbor interaction weight under swapping endpoints. -/
lemma symm_ising_prod {q : ℕ} (J_I : V → V → ℝ) (hJI : ∀ x y, J_I x y = J_I y x)
    (σ : V → Bool × Fin q) (x y : V) : J_I x y * isingSpin (σ x).1 * isingSpin (σ y).1 =
      J_I y x * isingSpin (σ y).1 * isingSpin (σ x).1 := by rw [hJI x y]; ring

/-- Symmetry of the Potts nearest-neighbor interaction weight under swapping endpoints. -/
lemma symm_potts_prod {q : ℕ} (J_P : V → V → ℝ) (hJP : ∀ x y, J_P x y = J_P y x)
    (σ : V → Bool × Fin q) (x y : V) : (J_P x y * if (σ x).2 = (σ y).2 then 1 else 0) =
      (J_P y x * if (σ y).2 = (σ x).2 then 1 else 0) := by simp only [hJP x y, eq_comm]

/-- Hamiltonian $H_n(\sigma_n, s_n)$ of the $(2, q)$-Ising-Potts model on $V_n$. -/
@[expose] noncomputable def isingPottsHamiltonian {q : ℕ} [NeZero q]
    (J_I J_P : V → V → ℝ) (hJI : ∀ x y, J_I x y = J_I y x) (hJP : ∀ x y, J_P x y = J_P y x)
    (α : ℝ) (n : ℕ) (σ : ballFinset hG x₀ n → Bool × Fin q) : ℝ :=
  -α * ∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦
      J_I x y * isingSpin (extendConfig _ σ x).1 * isingSpin (extendConfig _ σ y).1,
      symm_ising_prod J_I hJI _⟩ e -
    (1 - α) * ∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦
      J_P x y * if (extendConfig _ σ x).2 = (extendConfig _ σ y).2 then 1 else 0,
      symm_potts_prod J_P hJP _⟩ e

/-- Definitional unfolding of `isingPottsHamiltonian`. -/
theorem isingPottsHamiltonian_def {q : ℕ} [NeZero q] (J_I J_P : V → V → ℝ)
    (hJI : ∀ x y, J_I x y = J_I y x) (hJP : ∀ x y, J_P x y = J_P y x) (α : ℝ) (n : ℕ)
    (σ : ballFinset hG x₀ n → Bool × Fin q) :
    isingPottsHamiltonian hG x₀ J_I J_P hJI hJP α n σ =
      -α * ∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦
          J_I x y * isingSpin (extendConfig _ σ x).1 * isingSpin (extendConfig _ σ y).1,
          symm_ising_prod J_I hJI _⟩ e -
        (1 - α) * ∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦
          J_P x y * if (extendConfig _ σ x).2 = (extendConfig _ σ y).2 then 1 else 0,
          symm_potts_prod J_P hJP _⟩ e := rfl

/-- Pure Potts specialization when $\alpha = 0$. -/
theorem isingPottsHamiltonian_alpha_zero {q : ℕ} [NeZero q] (J_I J_P : V → V → ℝ)
    (hJI : ∀ x y, J_I x y = J_I y x) (hJP : ∀ x y, J_P x y = J_P y x) (n : ℕ)
    (σ : ballFinset hG x₀ n → Bool × Fin q) :
    isingPottsHamiltonian hG x₀ J_I J_P hJI hJP 0 n σ = -∑ e ∈ edgeFinsetInBall hG x₀ n,
      Sym2.lift ⟨fun x y ↦ J_P x y *
        if (extendConfig _ σ x).2 = (extendConfig _ σ y).2 then 1 else 0,
        symm_potts_prod J_P hJP _⟩ e := by simp [isingPottsHamiltonian_def]

/-- Potts specialization when $J_I = 0$: reduces to Potts scaled by $(1 - \alpha)$. -/
theorem isingPottsHamiltonian_J_I_zero {q : ℕ} [NeZero q] (J_P : V → V → ℝ)
    (hJP : ∀ x y, J_P x y = J_P y x) (α : ℝ) (n : ℕ) (σ : ballFinset hG x₀ n → Bool × Fin q) :
    isingPottsHamiltonian hG x₀ (fun _ _ ↦ 0) J_P (fun _ _ ↦ rfl) hJP α n σ =
      -(1 - α) * ∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦
        J_P x y * if (extendConfig _ σ x).2 = (extendConfig _ σ y).2 then 1 else 0,
        symm_potts_prod J_P hJP _⟩ e := by
  rw [isingPottsHamiltonian_def, Finset.sum_eq_zero fun e _ ↦ by induction e using Sym2.ind; simp]
  ring

/-- Pure Ising specialization when $\alpha = 1$. -/
theorem isingPottsHamiltonian_alpha_one {q : ℕ} [NeZero q] (J_I J_P : V → V → ℝ)
    (hJI : ∀ x y, J_I x y = J_I y x) (hJP : ∀ x y, J_P x y = J_P y x) (n : ℕ)
    (σ : ballFinset hG x₀ n → Bool × Fin q) :
    isingPottsHamiltonian hG x₀ J_I J_P hJI hJP 1 n σ = -∑ e ∈ edgeFinsetInBall hG x₀ n,
      Sym2.lift ⟨fun x y ↦ J_I x y * isingSpin (extendConfig _ σ x).1 *
        isingSpin (extendConfig _ σ y).1, symm_ising_prod J_I hJI _⟩ e := by
  simp [isingPottsHamiltonian_def]

/-- Ising specialization when $J_P = 0$: reduces to Ising scaled by $\alpha$. -/
theorem isingPottsHamiltonian_J_P_zero {q : ℕ} [NeZero q] (J_I : V → V → ℝ)
    (hJI : ∀ x y, J_I x y = J_I y x) (α : ℝ) (n : ℕ) (σ : ballFinset hG x₀ n → Bool × Fin q) :
    isingPottsHamiltonian hG x₀ J_I (fun _ _ ↦ 0) hJI (fun _ _ ↦ rfl) α n σ =
      -α * ∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦ J_I x y *
        isingSpin (extendConfig _ σ x).1 * isingSpin (extendConfig _ σ y).1,
        symm_ising_prod J_I hJI _⟩ e := by
  rw [isingPottsHamiltonian_def, show (∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦
      (0 : ℝ) * if (extendConfig _ σ x).2 = (extendConfig _ σ y).2 then 1 else 0,
      symm_potts_prod _ (fun _ _ ↦ rfl) _⟩ e) = 0 from
    Finset.sum_eq_zero fun e _ ↦ by induction e using Sym2.ind; simp]; ring

private lemma sum_edgeFinsetInBall_eq_half_matrix_sum
    (n : ℕ) (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x) :
    ∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨f, hf⟩ e =
      (1 / 2 : ℝ) * ∑ u : ballFinset hG x₀ n, ∑ v : ballFinset hG x₀ n,
        @ite _ (G.Adj u.1 v.1) (Classical.propDecidable _) (f u.1 v.1) 0 := by
  classical
  let F : V → V → ℝ := fun u v ↦ @ite _ (G.Adj u v) (Classical.propDecidable _) (f u v) 0
  have htwice : 2 * (∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨f, hf⟩ e) =
      ∑ u : ballFinset hG x₀ n, ∑ v : ballFinset hG x₀ n, F u.1 v.1 := by
    have hs : (∑ u : ballFinset hG x₀ n, ∑ v : ballFinset hG x₀ n, F u.1 v.1) =
        ∑ u ∈ ballFinset hG x₀ n, ∑ v ∈ ballFinset hG x₀ n, F u v := by
      simp_rw [fun u : V ↦ Finset.sum_coe_sort (ballFinset hG x₀ n) (fun v ↦ F u v)]
      exact Finset.sum_coe_sort _ (fun u ↦ ∑ v ∈ ballFinset hG x₀ n, F u v)
    rw [hs, ← Finset.sum_product', (Finset.sum_filter _ _).symm]
    let S := (ballFinset hG x₀ n ×ˢ ballFinset hG x₀ n).filter (fun p ↦ G.Adj p.1 p.2)
    have hfib : (∑ p ∈ S, f p.1 p.2) =
        ∑ e ∈ edgeFinsetInBall hG x₀ n, ∑ p ∈ S.filter (fun p ↦ s(p.1, p.2) = e), f p.1 p.2 := by
      symm; refine Finset.sum_fiberwise_of_maps_to (fun p hp ↦ ?_) _
      simp only [S, Finset.mem_filter, Finset.mem_product] at hp
      exact (mk_mem_edgeFinsetInBall_iff hG x₀).mpr ⟨hp.1.1, hp.1.2, hp.2⟩
    rw [hfib, Finset.mul_sum]; refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      rw [mk_mem_edgeFinsetInBall_iff] at he
      have hpair : S.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩; simp only [S, Finset.mem_filter, Finset.mem_product, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨⟨h1 ▸ he.1, h2 ▸ he.2.1⟩,
            h1 ▸ h2 ▸ he.2.2⟩, Or.inl ⟨h1, h2⟩⟩) (fun ⟨h1, h2⟩ ↦ ⟨⟨⟨h1 ▸ he.2.1, h2 ▸ he.1⟩,
            h1 ▸ h2 ▸ he.2.2.symm⟩, Or.inr ⟨h1, h2⟩⟩)⟩
      rw [hpair, Finset.sum_pair (fun h ↦ he.2.2.ne (Prod.mk.inj h).1), Sym2.lift_mk, hf v u,
        two_mul]
  convert congrArg ((1 / 2 : ℝ) * ·) htwice using 1; ring

private lemma neg_scale_sum_edge_eq_isingHamiltonian {q : ℕ} [NeZero q] (J_I : V → V → ℝ)
    (hJI : ∀ x y, J_I x y = J_I y x) (c : ℝ) (n : ℕ) (σ : ballFinset hG x₀ n → Bool × Fin q) :
    -c * ∑ e ∈ edgeFinsetInBall hG x₀ n, Sym2.lift ⟨fun x y ↦ J_I x y *
        isingSpin (extendConfig _ σ x).1 * isingSpin (extendConfig _ σ y).1,
        symm_ising_prod J_I hJI _⟩ e =
      let _ : Fintype (ballFinset hG x₀ n) := inferInstance
      let J_adj : Matrix (ballFinset hG x₀ n) (ballFinset hG x₀ n) ℝ :=
        Matrix.of fun u v ↦ @ite _ (G.Adj u.1 v.1) (Classical.propDecidable _) (c * J_I u.1 v.1) 0
      ProbabilityTheory.isingHamiltonian J_adj 0 (fun u ↦ (σ u).1) := by
  classical dsimp only; rw [ProbabilityTheory.isingHamiltonian_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, Matrix.of_apply]
  rw [sum_edgeFinsetInBall_eq_half_matrix_sum hG x₀ n _ (symm_ising_prod J_I hJI _)]
  have hmat : (∑ u : ballFinset hG x₀ n, ∑ v : ballFinset hG x₀ n,
        (@ite _ (G.Adj u.1 v.1) (Classical.propDecidable _) (c * J_I u.1 v.1) 0) *
          isingSpin (σ u).1 * isingSpin (σ v).1) = c * ∑ u : ballFinset hG x₀ n,
        ∑ v : ballFinset hG x₀ n, @ite _ (G.Adj u.1 v.1) (Classical.propDecidable _)
          (J_I u.1 v.1 * isingSpin (extendConfig _ σ u.1).1 *
            isingSpin (extendConfig _ σ v.1).1) 0 := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [extendConfig_of_mem _ u.2, extendConfig_of_mem _ v.2]; split_ifs <;> ring
  rw [hmat]; ring

/-- For $\alpha = 1$, `isingPottsHamiltonian` equals `isingHamiltonian` on $V_n$. -/
theorem isingPottsHamiltonian_alpha_one_eq_isingHamiltonian {q : ℕ} [NeZero q]
    (J_I J_P : V → V → ℝ) (hJI : ∀ x y, J_I x y = J_I y x) (hJP : ∀ x y, J_P x y = J_P y x)
    (n : ℕ) (σ : ballFinset hG x₀ n → Bool × Fin q) :
    isingPottsHamiltonian hG x₀ J_I J_P hJI hJP 1 n σ =
      let _ : Fintype (ballFinset hG x₀ n) := inferInstance
      let J_adj : Matrix (ballFinset hG x₀ n) (ballFinset hG x₀ n) ℝ :=
        Matrix.of fun u v ↦ @ite _ (G.Adj u.1 v.1) (Classical.propDecidable _) (J_I u.1 v.1) 0
      ProbabilityTheory.isingHamiltonian J_adj 0 (fun u ↦ (σ u).1) := by
  rw [isingPottsHamiltonian_alpha_one]
  simpa using neg_scale_sum_edge_eq_isingHamiltonian hG x₀ J_I hJI 1 n σ

/-- For $J_P = 0$, `isingPottsHamiltonian` equals `isingHamiltonian` with coupling $\alpha J_I$.
-/
theorem isingPottsHamiltonian_J_P_zero_eq_isingHamiltonian {q : ℕ} [NeZero q]
    (J_I : V → V → ℝ) (hJI : ∀ x y, J_I x y = J_I y x) (α : ℝ) (n : ℕ)
    (σ : ballFinset hG x₀ n → Bool × Fin q) :
    isingPottsHamiltonian hG x₀ J_I (fun _ _ ↦ 0) hJI (fun _ _ ↦ rfl) α n σ =
      let _ : Fintype (ballFinset hG x₀ n) := inferInstance
      let J_adj : Matrix (ballFinset hG x₀ n) (ballFinset hG x₀ n) ℝ :=
        Matrix.of fun u v ↦ @ite _ (G.Adj u.1 v.1) (Classical.propDecidable _) (α * J_I u.1 v.1) 0
      ProbabilityTheory.isingHamiltonian J_adj 0 (fun u ↦ (σ u).1) := by
  rw [isingPottsHamiltonian_J_P_zero]
  exact neg_scale_sum_edge_eq_isingHamiltonian hG x₀ J_I hJI α n σ

/-- Recursive decomposition of $H_n(\sigma_{n-1} \vee \sigma_{[n]})$ for $n \ge 1$. -/
theorem isingPottsHamiltonian_concatConfig {q : ℕ} [NeZero q] (J_I J_P : V → V → ℝ)
    (hJI : ∀ x y, J_I x y = J_I y x) (hJP : ∀ x y, J_P x y = J_P y x) (α : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (σ₁ : ballFinset hG x₀ (n - 1) → Bool × Fin q) (σ₂ : shellFinset hG x₀ n → Bool × Fin q) :
    isingPottsHamiltonian hG x₀ J_I J_P hJI hJP α n (concatConfig hG x₀ hn σ₁ σ₂) =
      isingPottsHamiltonian hG x₀ J_I J_P hJI hJP α (n - 1) σ₁ -
        α * ∑ x ∈ shellFinset hG x₀ (n - 1), ∑ y ∈ directSuccessors hG x₀ x,
          J_I x y * isingSpin (extendConfig _ σ₁ x).1 * isingSpin (extendConfig _ σ₂ y).1 -
        (1 - α) * ∑ x ∈ shellFinset hG x₀ (n - 1), ∑ y ∈ directSuccessors hG x₀ x,
          J_P x y * if (extendConfig _ σ₁ x).2 = (extendConfig _ σ₂ y).2 then 1 else 0 := by
  classical
  let σV := extendConfig (ballFinset hG x₀ n) (concatConfig hG x₀ hn σ₁ σ₂)
  let σ₁V := extendConfig (ballFinset hG x₀ (n - 1)) σ₁
  let σ₂V := extendConfig (shellFinset hG x₀ n) σ₂
  have hσV_ball : ∀ {x : V}, x ∈ ballFinset hG x₀ (n - 1) → σV x = σ₁V x := fun hx ↦ by
    dsimp only [σV, σ₁V]; rw [extendConfig_of_mem _ (ballFinset_mono hG x₀ (Nat.sub_le n 1) hx),
      extendConfig_of_mem _ hx, concatConfig_of_mem_ball hG x₀ hn σ₁ σ₂ hx]
  have hσV_shell : ∀ {y : V}, y ∈ shellFinset hG x₀ n → σV y = σ₂V y := fun hy ↦ by
    dsimp only [σV, σ₂V]; rw [extendConfig_of_mem _ (shellFinset_subset_ballFinset hG x₀ n hy),
      extendConfig_of_mem _ hy, concatConfig_of_mem_shell hG x₀ hn σ₁ σ₂ hy]
  have hI_prev : (∑ e ∈ edgeFinsetInBall hG x₀ (n - 1), Sym2.lift ⟨fun x y ↦ J_I x y *
        isingSpin (σV x).1 * isingSpin (σV y).1, symm_ising_prod J_I hJI _⟩ e) =
      ∑ e ∈ edgeFinsetInBall hG x₀ (n - 1), Sym2.lift ⟨fun x y ↦ J_I x y *
        isingSpin (σ₁V x).1 * isingSpin (σ₁V y).1, symm_ising_prod J_I hJI _⟩ e :=
    Finset.sum_congr rfl fun e he ↦ by induction e using Sym2.ind with | _ u v =>
      rw [mk_mem_edgeFinsetInBall_iff] at he
      simp only [Sym2.lift_mk, hσV_ball he.1, hσV_ball he.2.1]
  have hP_prev : (∑ e ∈ edgeFinsetInBall hG x₀ (n - 1), Sym2.lift ⟨fun x y ↦ J_P x y *
        if (σV x).2 = (σV y).2 then 1 else 0, symm_potts_prod J_P hJP _⟩ e) =
      ∑ e ∈ edgeFinsetInBall hG x₀ (n - 1), Sym2.lift ⟨fun x y ↦ J_P x y *
        if (σ₁V x).2 = (σ₁V y).2 then 1 else 0, symm_potts_prod J_P hJP _⟩ e :=
    Finset.sum_congr rfl fun e he ↦ by induction e using Sym2.ind with | _ u v =>
      rw [mk_mem_edgeFinsetInBall_iff] at he
      simp only [Sym2.lift_mk, hσV_ball he.1, hσV_ball he.2.1]
  have hbd : ∀ {x y : V}, x ∈ shellFinset hG x₀ (n - 1) → y ∈ directSuccessors hG x₀ x →
      σV x = σ₁V x ∧ σV y = σ₂V y := fun hx hy ↦ ⟨hσV_ball (shellFinset_subset_ballFinset hG x₀
    (n - 1) hx), hσV_shell (by rw [shellFinset_eq_biUnion_directSuccessors hG x₀ hn]
                               exact Finset.mem_biUnion.mpr ⟨_, hx, hy⟩)⟩
  have hI_bd : (∑ x ∈ shellFinset hG x₀ (n - 1), ∑ y ∈ directSuccessors hG x₀ x,
        J_I x y * isingSpin (σV x).1 * isingSpin (σV y).1) =
      ∑ x ∈ shellFinset hG x₀ (n - 1), ∑ y ∈ directSuccessors hG x₀ x,
        J_I x y * isingSpin (σ₁V x).1 * isingSpin (σ₂V y).1 := Finset.sum_congr rfl fun x hx ↦
    Finset.sum_congr rfl fun y hy ↦ by rw [(hbd hx hy).1, (hbd hx hy).2]
  have hP_bd : (∑ x ∈ shellFinset hG x₀ (n - 1), ∑ y ∈ directSuccessors hG x₀ x,
        J_P x y * if (σV x).2 = (σV y).2 then 1 else 0) =
      ∑ x ∈ shellFinset hG x₀ (n - 1), ∑ y ∈ directSuccessors hG x₀ x,
        J_P x y * if (σ₁V x).2 = (σ₂V y).2 then 1 else 0 := Finset.sum_congr rfl fun x hx ↦
    Finset.sum_congr rfl fun y hy ↦ by rw [(hbd hx hy).1, (hbd hx hy).2]
  rw [isingPottsHamiltonian_def, isingPottsHamiltonian_def]; change -α * _ - (1 - α) * _ = _
  rw [sum_edgeFinsetInBall_eq_add hG x₀ hn _ (symm_ising_prod J_I hJI σV),
    sum_edgeFinsetInBall_eq_add hG x₀ hn _ (symm_potts_prod J_P hJP σV),
    hI_prev, hP_prev, hI_bd, hP_bd]; ring

end HamiltonianAndSpins

/-! ### Finite-volume Gibbs measures, consistency, and Kolmogorov extension -/

section FiniteGibbsAndKolmogorov

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] (x₀ : V)
variable {q : ℕ} [NeZero q] (J_I J_P : V → V → ℝ) (hJI : ∀ x y, J_I x y = J_I y x)
  (hJP : ∀ x y, J_P x y = J_P y x) (α β : ℝ) (h : V → Bool × Fin q → ℝ)

/-- Unnormalized finite-volume Boltzmann weight on $V_n$. -/
@[expose] noncomputable def boltzmannWeight (n : ℕ) (σ : ballFinset hG x₀ n → Bool × Fin q) : ℝ :=
  Real.exp (-β * isingPottsHamiltonian hG x₀ J_I J_P hJI hJP α n σ +
    ∑ x ∈ shellFinset hG x₀ n, h x (extendConfig (ballFinset hG x₀ n) σ x))

/-- Definitional unfolding of `boltzmannWeight`. -/
theorem boltzmannWeight_def (n : ℕ) (σ : ballFinset hG x₀ n → Bool × Fin q) :
    boltzmannWeight hG x₀ J_I J_P hJI hJP α β h n σ = Real.exp (-β * isingPottsHamiltonian hG
      x₀ J_I J_P hJI hJP α n σ + ∑ x ∈ shellFinset hG x₀ n,
        h x (extendConfig (ballFinset hG x₀ n) σ x)) := rfl

/-- Every finite-volume Boltzmann weight is strictly positive. -/
theorem boltzmannWeight_pos (n : ℕ) (σ : ballFinset hG x₀ n → Bool × Fin q) :
    0 < boltzmannWeight hG x₀ J_I J_P hJI hJP α β h n σ := Real.exp_pos _

/-- Finite-volume partition function $Z_n$. -/
@[expose] noncomputable def partitionFunction (n : ℕ) : ℝ :=
  @Finset.sum (ballFinset hG x₀ n → Bool × Fin q) ℝ _
    (@Finset.univ _ (Fintype.ofFinite _)) (boltzmannWeight hG x₀ J_I J_P hJI hJP α β h n)

/-- Definitional unfolding of `partitionFunction`. -/
theorem partitionFunction_def (n : ℕ) : partitionFunction hG x₀ J_I J_P hJI hJP α β h n =
    @Finset.sum (ballFinset hG x₀ n → Bool × Fin q) ℝ _
      (@Finset.univ _ (Fintype.ofFinite _)) (boltzmannWeight hG x₀ J_I J_P hJI hJP α β h n) := rfl

/-- The partition function $Z_n$ is strictly positive for all $n \in \mathbb{N}$. -/
theorem partitionFunction_pos (n : ℕ) : 0 < partitionFunction hG x₀ J_I J_P hJI hJP α β h n := by
  let _ : Fintype (ballFinset hG x₀ n → Bool × Fin q) := Fintype.ofFinite _
  let _ : Nonempty (ballFinset hG x₀ n → Bool × Fin q) := ⟨fun _ ↦ refSpin q⟩
  exact Finset.sum_pos (fun σ _ ↦ boltzmannWeight_pos hG x₀ J_I J_P hJI hJP α β h n σ)
    Finset.univ_nonempty

/-- Finite-volume Gibbs probability measure $\mu_n$ on $\Omega_{V_n}$. -/
@[expose] noncomputable def finiteGibbsMeasure (n : ℕ) :
    Measure (ballFinset hG x₀ n → Bool × Fin q) :=
  @latticeGibbsMeasure (ballFinset hG x₀ n → Bool × Fin q) (Fintype.ofFinite _) _
    (boltzmannWeight hG x₀ J_I J_P hJI hJP α β h n)

/-- `finiteGibbsMeasure` is a probability measure on $\Omega_{V_n}$. -/
instance instIsProbabilityMeasureFiniteGibbsMeasure (n : ℕ) :
    IsProbabilityMeasure (finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h n) := by
  let _ : Fintype (ballFinset hG x₀ n → Bool × Fin q) := Fintype.ofFinite _
  exact isProbabilityMeasure_latticeGibbsMeasure (fun σ ↦ (boltzmannWeight_pos hG x₀ J_I J_P hJI
    hJP α β h n σ).le) (partitionFunction_pos hG x₀ J_I J_P hJI hJP α β h n)

/-- Real singleton probability $\mu_n(\{\sigma\}) = w_n(\sigma) / Z_n$. -/
@[simp, grind =] theorem finiteGibbsMeasure_real_singleton (n : ℕ)
    (σ : ballFinset hG x₀ n → Bool × Fin q) :
    (finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h n).real {σ} =
      boltzmannWeight hG x₀ J_I J_P hJI hJP α β h n σ /
        partitionFunction hG x₀ J_I J_P hJI hJP α β h n := by
  let _ : Fintype (ballFinset hG x₀ n → Bool × Fin q) := Fintype.ofFinite _; classical
  change (latticeGibbsMeasure (boltzmannWeight hG x₀ J_I J_P hJI hJP α β h n)).real {σ} = _
  rw [latticeGibbsMeasure_real_apply (fun η ↦ (boltzmannWeight_pos hG x₀ J_I J_P hJI hJP α β h n
    η).le)]; simp [partitionFunction_def]

/-- `ℝ≥0∞`-valued singleton mass of $\sigma$ under `finiteGibbsMeasure`. -/
@[simp, grind =] theorem finiteGibbsMeasure_singleton (n : ℕ)
    (σ : ballFinset hG x₀ n → Bool × Fin q) : finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h n
      {σ} = ENNReal.ofReal (boltzmannWeight hG x₀ J_I J_P hJI hJP α β h n σ /
        partitionFunction hG x₀ J_I J_P hJI hJP α β h n) := by
  have hreal := finiteGibbsMeasure_real_singleton hG x₀ J_I J_P hJI hJP α β h n σ
  rw [measureReal_def] at hreal; rw [← hreal, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Consistency at radius $n$: pushing $\mu_n$ forward to $\Omega_{V_{n-1}}$ gives $\mu_{n-1}$. -/
@[expose] def IsConsistent (n : ℕ) : Prop :=
  (finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h n).map
      (Finset.restrict₂ (π := fun _ ↦ Bool × Fin q) (ballFinset_mono hG x₀ (Nat.sub_le n 1))) =
    finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h (n - 1)

/-- Definitional unfolding of `IsConsistent`. -/
theorem isConsistent_def (n : ℕ) : IsConsistent hG x₀ J_I J_P hJI hJP α β h n ↔
    (finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h n).map
        (Finset.restrict₂ (π := fun _ ↦ Bool × Fin q) (ballFinset_mono hG x₀ (Nat.sub_le n 1))) =
      finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h (n - 1) := Iff.rfl

/-- Consistency at $n = 0$ holds trivially. -/
@[simp] theorem isConsistent_zero : IsConsistent hG x₀ J_I J_P hJI hJP α β h 0 := by
  rw [isConsistent_def]; exact Measure.map_id

/-- Equivalence between `IsConsistent` and finite-sum marginalization for $n \ge 1$. -/
theorem isConsistent_iff_sum {n : ℕ} (hn : 1 ≤ n) :
    IsConsistent hG x₀ J_I J_P hJI hJP α β h n ↔
      ∀ σ₁ : ballFinset hG x₀ (n - 1) → Bool × Fin q,
        (@Finset.sum (shellFinset hG x₀ n → Bool × Fin q) ℝ _
          (@Finset.univ _ (Fintype.ofFinite _)) fun σ₂ ↦
            (finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h n).real
              {concatConfig hG x₀ hn σ₁ σ₂}) =
          (finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h (n - 1)).real {σ₁} := by
  classical
  let _ : Fintype (shellFinset hG x₀ n → Bool × Fin q) := Fintype.ofFinite _
  let res := Finset.restrict₂ (π := fun _ ↦ Bool × Fin q) (ballFinset_mono hG x₀ (Nat.sub_le n 1))
  let μn := finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h n
  let μprev := finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h (n - 1)
  have hfiber (σ₁ : ballFinset hG x₀ (n - 1) → Bool × Fin q) : res ⁻¹' {σ₁} = Set.range
      (fun σ₂ : shellFinset hG x₀ n → Bool × Fin q ↦ concatConfig hG x₀ hn σ₁ σ₂) := by
    ext σ; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range]
    refine ⟨fun hres ↦ ⟨Finset.restrict₂ (π := fun _ ↦ Bool × Fin q)
        (shellFinset_subset_ballFinset hG x₀ n) σ, ?_⟩,
      fun ⟨_, h⟩ ↦ h ▸ restrict_concatConfig_ball hG x₀ hn σ₁ _⟩
    have hr := (concatConfigEquiv hG x₀ hn).right_inv σ
    dsimp only [concatConfigEquiv] at hr; simpa only [res, ← hres] using hr
  have hinj (σ₁ : ballFinset hG x₀ (n - 1) → Bool × Fin q) :
      Function.Injective (fun σ₂ : shellFinset hG x₀ n → Bool × Fin q ↦
        concatConfig hG x₀ hn σ₁ σ₂) := fun _ _ hab ↦ by
    simpa only [restrict_concatConfig_shell] using congrArg
      (Finset.restrict₂ (π := fun _ ↦ Bool × Fin q) (shellFinset_subset_ballFinset hG x₀ n)) hab
  have hmap_real (σ₁ : ballFinset hG x₀ (n - 1) → Bool × Fin q) : (μn.map res).real {σ₁} =
      ∑ σ₂ : shellFinset hG x₀ n → Bool × Fin q, μn.real {concatConfig hG x₀ hn σ₁ σ₂} := by
    have hrange : Set.range (fun σ₂ : shellFinset hG x₀ n → Bool × Fin q ↦
        concatConfig hG x₀ hn σ₁ σ₂) = ⋃ σ₂ ∈ (Finset.univ : Finset
          (shellFinset hG x₀ n → Bool × Fin q)), {concatConfig hG x₀ hn σ₁ σ₂} := by ext; simp
    rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_singleton σ₁), hfiber,
      hrange, measure_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr fun h ↦
        hab ((hinj σ₁) h)) (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μn _)]; rfl
  constructor
  · intro hcons σ₁; rw [← hmap_real σ₁]; exact congrArg (fun m ↦ m.real {σ₁}) hcons
  · intro hsum; rw [isConsistent_def]; ext s _
    have hs_union (m : Measure (ballFinset hG x₀ (n - 1) → Bool × Fin q)) :
        m s = ∑ σ₁ ∈ s.toFinset, m {σ₁} := by
      nth_rw 1 [show s = ⋃ σ₁ ∈ s.toFinset, ({σ₁} : Set _) by ext; simp]
      exact measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ measurableSet_singleton _)
    rw [hs_union (μn.map res), hs_union μprev]; refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    have hreal : (μn.map res).real {σ₁} = μprev.real {σ₁} := by rw [hmap_real σ₁, hsum σ₁]
    rw [measureReal_def, measureReal_def] at hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

private lemma map_ballFinset_restrict₂_of_consistent_ge
    {n₀ : ℕ} (hcons : ∀ n, n₀ + 1 ≤ n → IsConsistent hG x₀ J_I J_P hJI hJP α β h n)
    {m n : ℕ} (hm : n₀ ≤ m) (hmn : m ≤ n) :
    (finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h n).map
        (Finset.restrict₂ (π := fun _ ↦ Bool × Fin q) (ballFinset_mono hG x₀ hmn)) =
      finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h m := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact Measure.map_id
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact Measure.map_id
    · have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt
      have hstep :=
        (isConsistent_def hG x₀ J_I J_P hJI hJP α β h (k + 1)).mp (hcons (k + 1) (by omega))
      have hcomp : Finset.restrict₂ (π := fun _ ↦ Bool × Fin q) (ballFinset_mono hG x₀ hmn) =
          Finset.restrict₂ (π := fun _ ↦ Bool × Fin q) (ballFinset_mono hG x₀ hmk) ∘
            Finset.restrict₂ (π := fun _ ↦ Bool × Fin q)
              (ballFinset_mono hG x₀ (Nat.sub_le (k + 1) 1)) := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hstep]; exact ih hmk

private noncomputable def radiusOf (G : SimpleGraph V) (x₀ : V) (n₀ : ℕ) (J : Finset V) : ℕ :=
  max n₀ (J.sup fun v ↦ G.dist x₀ v)

private lemma subset_ballFinset_radiusOf (n₀ : ℕ) (J : Finset V) :
    J ⊆ ballFinset hG x₀ (radiusOf G x₀ n₀ J) := fun _ hv ↦ by
  rw [mem_ballFinset_iff]
  exact le_trans (Finset.le_sup (f := fun v ↦ G.dist x₀ v) hv) (le_max_right _ _)

omit [G.LocallyFinite] in
private lemma radiusOf_mono (n₀ : ℕ) {J I : Finset V} (hJI : J ⊆ I) :
    radiusOf G x₀ n₀ J ≤ radiusOf G x₀ n₀ I := max_le_max_left n₀ (Finset.sup_mono hJI)

private noncomputable def ballProjectiveFamily (n₀ : ℕ) (J : Finset V) :
    Measure (∀ _ : J, Bool × Fin q) :=
  (finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h (radiusOf G x₀ n₀ J)).map
    (Finset.restrict₂ (π := fun _ ↦ Bool × Fin q) (subset_ballFinset_radiusOf hG x₀ n₀ J))

private lemma ballProjectiveFamily_eq_map_of_le
    {n₀ : ℕ} (hcons : ∀ n, n₀ + 1 ≤ n → IsConsistent hG x₀ J_I J_P hJI hJP α β h n)
    {J : Finset V} {N : ℕ} (hN : radiusOf G x₀ n₀ J ≤ N) (hJN : J ⊆ ballFinset hG x₀ N) :
    ballProjectiveFamily hG x₀ J_I J_P hJI hJP α β h n₀ J =
      (finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h N).map
        (Finset.restrict₂ (π := fun _ ↦ Bool × Fin q) hJN) := by
  have hm := map_ballFinset_restrict₂_of_consistent_ge hG x₀ J_I J_P hJI hJP α β h hcons
    (m := radiusOf G x₀ n₀ J) (le_max_left n₀ _) hN
  rw [ballProjectiveFamily, ← hm, Measure.map_map (by fun_prop) (by fun_prop)]; rfl

private lemma isProjectiveMeasureFamily_ballProjectiveFamily
    {n₀ : ℕ} (hcons : ∀ n, n₀ + 1 ≤ n → IsConsistent hG x₀ J_I J_P hJI hJP α β h n) :
    IsProjectiveMeasureFamily (α := fun _ : V ↦ Bool × Fin q)
      (ballProjectiveFamily hG x₀ J_I J_P hJI hJP α β h n₀) := fun I J hJI_sub ↦ by
  rw [ballProjectiveFamily_eq_map_of_le hG x₀ J_I J_P hJI hJP α β h hcons (radiusOf_mono x₀ n₀
    hJI_sub) (hJI_sub.trans (subset_ballFinset_radiusOf hG x₀ n₀ I)), ballProjectiveFamily,
    Measure.map_map (by fun_prop) (by fun_prop)]; rfl

private lemma ballProjectiveFamily_ballFinset
    {n₀ : ℕ} (hcons : ∀ n, n₀ + 1 ≤ n → IsConsistent hG x₀ J_I J_P hJI hJP α β h n)
    {n : ℕ} (hn : n₀ ≤ n) : ballProjectiveFamily hG x₀ J_I J_P hJI hJP α β h n₀
      (ballFinset hG x₀ n) = finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h n := by
  rw [ballProjectiveFamily_eq_map_of_le hG x₀ J_I J_P hJI hJP α β h hcons
    (max_le hn (Finset.sup_le fun _ hv ↦ (mem_ballFinset_iff hG x₀).mp hv)) Subset.rfl]
  exact Measure.map_id

private noncomputable def splittingGibbsMeasureAux
    (n₀ : ℕ) (hcons : ∀ n, n₀ + 1 ≤ n → IsConsistent hG x₀ J_I J_P hJI hJP α β h n) :
    Measure (V → Bool × Fin q) :=
  let _ : ∀ J, IsProbabilityMeasure (ballProjectiveFamily hG x₀ J_I J_P hJI hJP α β h n₀ J) :=
    fun J ↦ by dsimp only [ballProjectiveFamily]; infer_instance
  MeasureTheory.projectiveLimitExtension (ballProjectiveFamily hG x₀ J_I J_P hJI hJP α β h n₀)
    (isProjectiveMeasureFamily_ballProjectiveFamily hG x₀ J_I J_P hJI hJP α β h hcons)

private lemma existsUnique_splittingGibbsMeasureAux
    (n₀ : ℕ) (hcons : ∀ n, n₀ + 1 ≤ n → IsConsistent hG x₀ J_I J_P hJI hJP α β h n) :
    IsProbabilityMeasure (splittingGibbsMeasureAux hG x₀ J_I J_P hJI hJP α β h n₀ hcons) ∧
      (∀ n : ℕ, n₀ ≤ n → (splittingGibbsMeasureAux hG x₀ J_I J_P hJI hJP α β h n₀ hcons).map
          (ballFinset hG x₀ n).restrict = finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h n) ∧
      (∀ μ : Measure (V → Bool × Fin q), (∀ n : ℕ, n₀ ≤ n → μ.map (ballFinset hG x₀ n).restrict =
          finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h n) →
        μ = splittingGibbsMeasureAux hG x₀ J_I J_P hJI hJP α β h n₀ hcons) := by
  let _ : ∀ J, IsProbabilityMeasure (ballProjectiveFamily hG x₀ J_I J_P hJI hJP α β h n₀ J) :=
    fun J ↦ by dsimp only [ballProjectiveFamily]; infer_instance
  refine ⟨MeasureTheory.instIsProbabilityMeasureProjectiveLimit _ _, fun n hn ↦ ?_,
    fun μ hμ ↦ MeasureTheory.projectiveLimit_eq_of_isProjectiveLimit
      (isProjectiveMeasureFamily_ballProjectiveFamily hG x₀ J_I J_P hJI hJP α β h hcons) fun J ↦ ?_⟩
  · rw [splittingGibbsMeasureAux, MeasureTheory.map_restrict_projectiveLimit,
      ballProjectiveFamily_ballFinset hG x₀ J_I J_P hJI hJP α β h hcons hn]
  · let N := radiusOf G x₀ n₀ J; have hJN := subset_ballFinset_radiusOf hG x₀ n₀ J
    have hcomp : J.restrict (π := fun _ ↦ Bool × Fin q) =
        Finset.restrict₂ (π := fun _ ↦ Bool × Fin q) hJN ∘ (ballFinset hG x₀ N).restrict := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      hμ N (le_max_left n₀ _ : n₀ ≤ radiusOf G x₀ n₀ J)]
    exact (ballProjectiveFamily_eq_map_of_le hG x₀ J_I J_P hJI hJP α β h hcons le_rfl hJN).symm

/-- Unique splitting Gibbs probability measure on $\Omega_V$ from consistency for $n \ge 1$. -/
noncomputable def splittingGibbsMeasure (hcons : ∀ n, 1 ≤ n → IsConsistent hG x₀ J_I J_P hJI hJP
    α β h n) : Measure (V → Bool × Fin q) :=
  splittingGibbsMeasureAux hG x₀ J_I J_P hJI hJP α β h 0 hcons

/-- `splittingGibbsMeasure` is a probability measure on $\Omega_V$. -/
instance instIsProbabilityMeasureSplittingGibbsMeasure
    (hcons : ∀ n, 1 ≤ n → IsConsistent hG x₀ J_I J_P hJI hJP α β h n) :
    IsProbabilityMeasure (splittingGibbsMeasure hG x₀ J_I J_P hJI hJP α β h hcons) :=
  (existsUnique_splittingGibbsMeasureAux hG x₀ J_I J_P hJI hJP α β h 0 hcons).1

/-- Restricting `splittingGibbsMeasure` to $V_n$ recovers $\mu_n$ for all $n \ge 0$. -/
theorem map_ballFinset_restrict_splittingGibbsMeasure
    (hcons : ∀ n, 1 ≤ n → IsConsistent hG x₀ J_I J_P hJI hJP α β h n) (n : ℕ) :
    (splittingGibbsMeasure hG x₀ J_I J_P hJI hJP α β h hcons).map (ballFinset hG x₀ n).restrict =
      finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h n :=
  (existsUnique_splittingGibbsMeasureAux hG x₀ J_I J_P hJI hJP α β h 0 hcons).2.1 n (Nat.zero_le n)

/-- Cylinder probability $\mu(\{(\sigma, s) \mid_{V_n} = (\sigma_n, s_n)\}) =
\mu_n(\sigma_n, s_n)$. -/
theorem splittingGibbsMeasure_cylinder
    (hcons : ∀ n, 1 ≤ n → IsConsistent hG x₀ J_I J_P hJI hJP α β h n) (n : ℕ)
    (σ_n : ballFinset hG x₀ n → Bool × Fin q) : splittingGibbsMeasure hG x₀ J_I J_P hJI hJP α β h
      hcons {ω : V → Bool × Fin q | (ballFinset hG x₀ n).restrict ω = σ_n} =
      finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h n {σ_n} := by
  rw [← map_ballFinset_restrict_splittingGibbsMeasure hG x₀ J_I J_P hJI hJP α β h hcons n,
    Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton σ_n)]; rfl

/-- Existence and uniqueness of the splitting Gibbs measure matching $\mu_n$ for all $n \ge 0$. -/
theorem existsUnique_splittingGibbsMeasure
    (hcons : ∀ n, 1 ≤ n → IsConsistent hG x₀ J_I J_P hJI hJP α β h n) :
    ∃! μ : Measure (V → Bool × Fin q), IsProbabilityMeasure μ ∧ ∀ n : ℕ,
        μ.map (ballFinset hG x₀ n).restrict = finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h n :=
  ⟨splittingGibbsMeasure hG x₀ J_I J_P hJI hJP α β h hcons,
    ⟨inferInstance, map_ballFinset_restrict_splittingGibbsMeasure hG x₀ J_I J_P hJI hJP α β h
      hcons⟩, fun _ ⟨_, hμ⟩ ↦ (existsUnique_splittingGibbsMeasureAux hG x₀ J_I J_P hJI hJP α β h
        0 hcons).2.2 _ fun n _ ↦ hμ n⟩

/-- Unique splitting Gibbs probability measure on $\Omega_V$ from consistency for $n \ge 2$. -/
noncomputable def splittingGibbsMeasureFromOne (hcons : ∀ n, 2 ≤ n → IsConsistent hG x₀ J_I J_P
    hJI hJP α β h n) : Measure (V → Bool × Fin q) :=
  splittingGibbsMeasureAux hG x₀ J_I J_P hJI hJP α β h 1 hcons

/-- `splittingGibbsMeasureFromOne` is a probability measure on $\Omega_V$. -/
instance instIsProbabilityMeasureSplittingGibbsMeasureFromOne
    (hcons : ∀ n, 2 ≤ n → IsConsistent hG x₀ J_I J_P hJI hJP α β h n) :
    IsProbabilityMeasure (splittingGibbsMeasureFromOne hG x₀ J_I J_P hJI hJP α β h hcons) :=
  (existsUnique_splittingGibbsMeasureAux hG x₀ J_I J_P hJI hJP α β h 1 hcons).1

/-- Restricting `splittingGibbsMeasureFromOne` to $V_n$ recovers $\mu_n$ for $n \ge 1$. -/
theorem map_ballFinset_restrict_splittingGibbsMeasureFromOne
    (hcons : ∀ n, 2 ≤ n → IsConsistent hG x₀ J_I J_P hJI hJP α β h n) {n : ℕ} (hn : 1 ≤ n) :
    (splittingGibbsMeasureFromOne hG x₀ J_I J_P hJI hJP α β h hcons).map
        (ballFinset hG x₀ n).restrict = finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h n :=
  (existsUnique_splittingGibbsMeasureAux hG x₀ J_I J_P hJI hJP α β h 1 hcons).2.1 n hn

/-- Existence and uniqueness of the splitting Gibbs measure matching $\mu_n$ for $n \ge 1$,
assuming consistency for $n \ge 2$. -/
theorem existsUnique_splittingGibbsMeasureFromOne
    (hcons : ∀ n, 2 ≤ n → IsConsistent hG x₀ J_I J_P hJI hJP α β h n) :
    ∃! μ : Measure (V → Bool × Fin q), IsProbabilityMeasure μ ∧ ∀ n : ℕ, 1 ≤ n →
        μ.map (ballFinset hG x₀ n).restrict = finiteGibbsMeasure hG x₀ J_I J_P hJI hJP α β h n :=
  ⟨splittingGibbsMeasureFromOne hG x₀ J_I J_P hJI hJP α β h hcons, ⟨inferInstance, fun _ hn ↦
    map_ballFinset_restrict_splittingGibbsMeasureFromOne hG x₀ J_I J_P hJI hJP α β h hcons hn⟩,
    fun _ ⟨_, hμ⟩ ↦ (existsUnique_splittingGibbsMeasureAux hG x₀ J_I J_P hJI hJP α β h 1
      hcons).2.2 _ hμ⟩

end FiniteGibbsAndKolmogorov

/-! ### Compatibility equations (Theorem 1) and the $n = 1$ root boundary example -/

section CompatibilityEquations

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] (x₀ : V)

/-- Ising edge interaction parameter $\theta_I(x, y) = \exp(\beta J_I(x, y))$. -/
@[expose] noncomputable def thetaI (β : ℝ) (J_I : V → V → ℝ) (x y : V) : ℝ :=
  Real.exp (β * J_I x y)

/-- Definitional unfolding of `thetaI`. -/
theorem thetaI_def (β : ℝ) (J_I : V → V → ℝ) (x y : V) :
    thetaI β J_I x y = Real.exp (β * J_I x y) := rfl

/-- `thetaI` is strictly positive everywhere. -/
theorem thetaI_pos (β : ℝ) (J_I : V → V → ℝ) (x y : V) : 0 < thetaI β J_I x y := Real.exp_pos _

/-- Potts edge interaction parameter $\theta_P(x, y) = \exp(\beta J_P(x, y))$. -/
@[expose] noncomputable def thetaP (β : ℝ) (J_P : V → V → ℝ) (x y : V) : ℝ :=
  Real.exp (β * J_P x y)

/-- Definitional unfolding of `thetaP`. -/
theorem thetaP_def (β : ℝ) (J_P : V → V → ℝ) (x y : V) :
    thetaP β J_P x y = Real.exp (β * J_P x y) := rfl

/-- `thetaP` is strictly positive everywhere. -/
theorem thetaP_pos (β : ℝ) (J_P : V → V → ℝ) (x y : V) : 0 < thetaP β J_P x y := Real.exp_pos _

/-- Reduced boundary field ratio $z_{i, j, x} = \exp(h_{i, j, x} - h_{-1, q, x})$. -/
@[expose] noncomputable def zField {q : ℕ} [NeZero q] (h : V → Bool × Fin q → ℝ)
    (x : V) (i : Bool) (j : Fin q) : ℝ := Real.exp (h x (i, j) - h x (refSpin q))

/-- Definitional unfolding of `zField`. -/
theorem zField_def {q : ℕ} [NeZero q] (h : V → Bool × Fin q → ℝ) (x : V) (i : Bool) (j : Fin q) :
    zField h x i j = Real.exp (h x (i, j) - h x (refSpin q)) := rfl

/-- At the reference spin $(-1, q)$, `zField` equals $1$. -/
@[simp, grind =] theorem zField_ref {q : ℕ} [NeZero q] (h : V → Bool × Fin q → ℝ) (x : V) :
    zField h x false (refPotts q) = 1 := by simp [zField, refSpin]

/-- `zField` is strictly positive everywhere. -/
theorem zField_pos {q : ℕ} [NeZero q] (h : V → Bool × Fin q → ℝ) (x : V) (i : Bool) (j : Fin q) :
    0 < zField h x i j := Real.exp_pos _

/-- Single-child factor appearing on the right-hand side of the compatibility equation. -/
@[expose] noncomputable def compatFactor {q : ℕ} [NeZero q]
    (J_I J_P : V → V → ℝ) (α β : ℝ) (h : V → Bool × Fin q → ℝ)
    (x y : V) (i : Bool) (j : Fin q) : ℝ :=
  ((thetaI β J_I x y) ^ (α * (1 - isingSpin i)) *
    ((∑ v : Fin q, ((thetaI β J_I x y) ^ (2 * α * isingSpin i) * zField h y true v +
        zField h y false v)) +
      ((thetaP β J_P x y) ^ (1 - α) - 1) *
        ((thetaI β J_I x y) ^ (2 * α * isingSpin i) * zField h y true j + zField h y false j))) /
  (∑ v ∈ Finset.univ.erase (refPotts q),
      (zField h y true v + (thetaI β J_I x y) ^ (2 * α) * zField h y false v) +
    (thetaP β J_P x y) ^ (1 - α) * (zField h y true (refPotts q) + (thetaI β J_I x y) ^ (2 * α)))

/-- Compatibility equation for the $(2, q)$-Ising-Potts model at vertex $x \in V$. -/
@[expose] def SatisfiesCompatEq {q : ℕ} [NeZero q] (J_I J_P : V → V → ℝ) (α β : ℝ)
    (h : V → Bool × Fin q → ℝ) (x : V) : Prop :=
  ∀ (i : Bool) (j : Fin q),
    zField h x i j = ∏ y ∈ directSuccessors hG x₀ x, compatFactor J_I J_P α β h x y i j

/-- Definitional unfolding of `SatisfiesCompatEq`. -/
theorem satisfiesCompatEq_def {q : ℕ} [NeZero q] (J_I J_P : V → V → ℝ) (α β : ℝ)
    (h : V → Bool × Fin q → ℝ) (x : V) : SatisfiesCompatEq hG x₀ J_I J_P α β h x ↔
      ∀ (i : Bool) (j : Fin q), zField h x i j =
        ∏ y ∈ directSuccessors hG x₀ x, compatFactor J_I J_P α β h x y i j := Iff.rfl

private noncomputable def compatKernel {q : ℕ} (J_I J_P : V → V → ℝ) (α β : ℝ)
    (h : V → Bool × Fin q → ℝ) (x y : V) (i : Bool) (j : Fin q) : ℝ :=
  ∑ uv : Bool × Fin q, Real.exp (β * α * J_I x y * isingSpin i * isingSpin uv.1 +
    β * (1 - α) * J_P x y * (if j = uv.2 then 1 else 0) + h y uv)

private lemma compatKernel_pos {q : ℕ} [NeZero q] (J_I J_P : V → V → ℝ) (α β : ℝ)
    (h : V → Bool × Fin q → ℝ) (x y : V) (i : Bool) (j : Fin q) :
    0 < compatKernel J_I J_P α β h x y i j :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma compatKernel_eq_factor_mul {q : ℕ} [NeZero q]
    (J_I J_P : V → V → ℝ) (α β : ℝ) (h : V → Bool × Fin q → ℝ) (x y : V) (i : Bool) (j : Fin q) :
    compatKernel J_I J_P α β h x y i j = Real.exp (h y (refSpin q) - β * α * J_I x y) *
      ((thetaI β J_I x y) ^ (α * (1 - isingSpin i)) *
        ((∑ v : Fin q, ((thetaI β J_I x y) ^ (2 * α * isingSpin i) * zField h y true v +
            zField h y false v)) +
          ((thetaP β J_P x y) ^ (1 - α) - 1) *
            ((thetaI β J_I x y) ^ (2 * α * isingSpin i) * zField h y true j +
              zField h y false j))) := by
  let c := Real.exp (h y (refSpin q) - β * α * J_I x y)
  let t1 := (thetaI β J_I x y) ^ (α * (1 - isingSpin i))
  let t2 := (thetaI β J_I x y) ^ (2 * α * isingSpin i)
  let p := (thetaP β J_P x y) ^ (1 - α)
  have hterm : ∀ v : Fin q, (Real.exp (β * α * J_I x y * isingSpin i * isingSpin true +
          β * (1 - α) * J_P x y * (if j = v then 1 else 0) + h y (true, v)) +
        Real.exp (β * α * J_I x y * isingSpin i * isingSpin false +
          β * (1 - α) * J_P x y * (if j = v then 1 else 0) + h y (false, v))) =
      c * t1 * ((t2 * zField h y true v + zField h y false v) +
        if j = v then (p - 1) * (t2 * zField h y true v + zField h y false v) else 0) := by
    intro v
    have hc_true : c * t1 * (t2 * zField h y true v) = Real.exp (β * α * J_I x y * isingSpin i *
        isingSpin true + h y (true, v)) := by
      simp only [c, t1, t2, thetaI, zField, ← Real.exp_mul, ← Real.exp_add, isingSpin_true]; congr 1
      ring
    have hc_false : c * t1 * zField h y false v = Real.exp (β * α * J_I x y * isingSpin i *
        isingSpin false + h y (false, v)) := by
      simp only [c, t1, thetaI, zField, ← Real.exp_mul, ← Real.exp_add, isingSpin_false]; congr 1
      ring
    by_cases hjv : j = v
    · subst hjv; simp only [ite_true, mul_one]
      have hp_true : c * t1 * (p * (t2 * zField h y true j)) = Real.exp (β * α * J_I x y *
          isingSpin i * isingSpin true + β * (1 - α) * J_P x y + h y (true, j)) := by
        simp only [c, t1, t2, p, thetaI, thetaP, zField, ← Real.exp_mul, ← Real.exp_add,
          isingSpin_true]; congr 1; ring
      have hp_false : c * t1 * (p * zField h y false j) = Real.exp (β * α * J_I x y *
          isingSpin i * isingSpin false + β * (1 - α) * J_P x y + h y (false, j)) := by
        simp only [c, t1, p, thetaI, thetaP, zField, ← Real.exp_mul, ← Real.exp_add,
          isingSpin_false]; congr 1; ring
      rw [← hp_true, ← hp_false]; ring
    · simp only [hjv, ite_false, mul_zero, add_zero]; rw [← hc_true, ← hc_false]; ring
  rw [compatKernel, Fintype.sum_prod_type_right]
  simp_rw [Fintype.sum_bool, hterm, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]; dsimp only [c, t1, t2, p]; rw [mul_assoc]

private lemma compatKernel_ref_eq_factor_mul {q : ℕ} [NeZero q]
    (J_I J_P : V → V → ℝ) (α β : ℝ) (h : V → Bool × Fin q → ℝ) (x y : V) :
    compatKernel J_I J_P α β h x y false (refPotts q) =
      Real.exp (h y (refSpin q) - β * α * J_I x y) *
        (∑ v ∈ Finset.univ.erase (refPotts q),
            (zField h y true v + (thetaI β J_I x y) ^ (2 * α) * zField h y false v) +
          (thetaP β J_P x y) ^ (1 - α) *
            (zField h y true (refPotts q) + (thetaI β J_I x y) ^ (2 * α))) := by
  rw [compatKernel_eq_factor_mul]; congr 1
  have h2a : (thetaI β J_I x y) ^ (α * (1 - isingSpin false)) = (thetaI β J_I x y) ^ (2 * α) := by
    simp only [isingSpin_false]; congr 1; ring
  have hinv :
      (thetaI β J_I x y) ^ (2 * α) * (thetaI β J_I x y) ^ (2 * α * isingSpin false) = 1 := by
    simp only [thetaI, ← Real.exp_mul, ← Real.exp_add, isingSpin_false]
    convert Real.exp_zero using 2; ring
  rw [h2a, ← Finset.add_sum_erase (Finset.univ : Finset (Fin q)) _ (Finset.mem_univ (refPotts q)),
    zField_ref]
  have hdist : (thetaI β J_I x y) ^ (2 * α) * ∑ v ∈ Finset.univ.erase (refPotts q),
        ((thetaI β J_I x y) ^ (2 * α * isingSpin false) * zField h y true v + zField h y false v) =
      ∑ v ∈ Finset.univ.erase (refPotts q),
        (zField h y true v + (thetaI β J_I x y) ^ (2 * α) * zField h y false v) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    trans ((thetaI β J_I x y) ^ (2 * α) * (thetaI β J_I x y) ^ (2 * α * isingSpin false)) *
        zField h y true v + (thetaI β J_I x y) ^ (2 * α) * zField h y false v
    · ring
    · rw [hinv, one_mul]
  trans (thetaI β J_I x y) ^ (2 * α) * ∑ v ∈ Finset.univ.erase (refPotts q),
        ((thetaI β J_I x y) ^ (2 * α * isingSpin false) * zField h y true v + zField h y false v) +
      (thetaP β J_P x y) ^ (1 - α) *
        (((thetaI β J_I x y) ^ (2 * α) * (thetaI β J_I x y) ^ (2 * α * isingSpin false)) *
          zField h y true (refPotts q) + (thetaI β J_I x y) ^ (2 * α))
  · ring
  · rw [hdist, hinv, one_mul]

private lemma compatKernel_div_ref_eq {q : ℕ} [NeZero q]
    (J_I J_P : V → V → ℝ) (α β : ℝ) (h : V → Bool × Fin q → ℝ) (x y : V) (i : Bool) (j : Fin q) :
    compatKernel J_I J_P α β h x y i j / compatKernel J_I J_P α β h x y false (refPotts q) =
      compatFactor J_I J_P α β h x y i j := by
  rw [compatKernel_eq_factor_mul, compatKernel_ref_eq_factor_mul]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

/-- Piecewise characterization of `SatisfiesCompatEq` on spins $(i, j) \ne (-1, q)$. -/
theorem satisfiesCompatEq_iff_ne_ref {q : ℕ} [NeZero q]
    (J_I J_P : V → V → ℝ) (α β : ℝ) (h : V → Bool × Fin q → ℝ) (x : V) :
    SatisfiesCompatEq hG x₀ J_I J_P α β h x ↔
      (∀ (i : Bool) (j : Fin q), (i, j) ≠ refSpin q →
        zField h x i j = ∏ y ∈ directSuccessors hG x₀ x, compatFactor J_I J_P α β h x y i j) ∧
      zField h x false (refPotts q) = 1 := by
  refine ⟨fun hx ↦ ⟨fun i j _ ↦ hx i j, zField_ref h x⟩, fun ⟨hne, _⟩ i j ↦ ?_⟩
  by_cases h_ref : (i, j) = refSpin q
  · have hi : i = false := congrArg Prod.fst h_ref
    have hj : j = refPotts q := congrArg Prod.snd h_ref
    subst hi hj; rw [zField_ref]; symm; exact Finset.prod_eq_one fun y _ ↦ by
      rw [← compatKernel_div_ref_eq]
      exact div_self (compatKernel_pos J_I J_P α β h x y false (refPotts q)).ne'
  · exact hne i j h_ref

private lemma sum_shell_boltzmannWeight {q : ℕ} [NeZero q] (J_I J_P : V → V → ℝ)
    (hJI : ∀ x y, J_I x y = J_I y x) (hJP : ∀ x y, J_P x y = J_P y x) (α β : ℝ)
    (h : V → Bool × Fin q → ℝ) {n : ℕ} (hn : 1 ≤ n) (σ₁ : ballFinset hG x₀ (n - 1) → Bool × Fin q) :
    (@Finset.sum (shellFinset hG x₀ n → Bool × Fin q) ℝ _
      (@Finset.univ _ (Fintype.ofFinite _)) fun σ₂ ↦
        boltzmannWeight hG x₀ J_I J_P hJI hJP α β h n (concatConfig hG x₀ hn σ₁ σ₂)) =
      Real.exp (-β * isingPottsHamiltonian hG x₀ J_I J_P hJI hJP α (n - 1) σ₁) *
        ∏ x ∈ shellFinset hG x₀ (n - 1), ∏ y ∈ directSuccessors hG x₀ x,
          compatKernel J_I J_P α β h x y (extendConfig (ballFinset hG x₀ (n - 1)) σ₁ x).1
            (extendConfig (ballFinset hG x₀ (n - 1)) σ₁ x).2 := by
  classical
  let σ₁V := extendConfig (ballFinset hG x₀ (n - 1)) σ₁
  let F : shellFinset hG x₀ n → Bool × Fin q → ℝ := fun y uv ↦
    let x := hG.treeParent x₀ y.1
    Real.exp (β * α * J_I x y.1 * isingSpin (σ₁V x).1 * isingSpin uv.1 +
      β * (1 - α) * J_P x y.1 * (if (σ₁V x).2 = uv.2 then 1 else 0) + h y.1 uv)
  have hweight (σ₂ : shellFinset hG x₀ n → Bool × Fin q) :
      boltzmannWeight hG x₀ J_I J_P hJI hJP α β h n (concatConfig hG x₀ hn σ₁ σ₂) =
        Real.exp (-β * isingPottsHamiltonian hG x₀ J_I J_P hJI hJP α (n - 1) σ₁) *
          ∏ y : shellFinset hG x₀ n, F y (σ₂ y) := by
    rw [boltzmannWeight_def, isingPottsHamiltonian_concatConfig hG x₀ J_I J_P hJI hJP α hn σ₁ σ₂]
    let σ₂V := extendConfig (shellFinset hG x₀ n) σ₂
    let g : V → V → ℝ := fun x y ↦ β * α * J_I x y * isingSpin (σ₁V x).1 * isingSpin (σ₂V y).1 +
      β * (1 - α) * J_P x y * (if (σ₁V x).2 = (σ₂V y).2 then 1 else 0)
    have hbi : (∑ x ∈ shellFinset hG x₀ (n - 1), ∑ y ∈ directSuccessors hG x₀ x, g x y) =
        ∑ y ∈ shellFinset hG x₀ n, g (hG.treeParent x₀ y) y := by
      rw [shellFinset_eq_biUnion_directSuccessors hG x₀ hn, Finset.sum_biUnion
        (fun _ _ _ _ hne ↦ disjoint_directSuccessors hG x₀ hne)]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y hy ↦ by
        rw [mem_directSuccessors_iff] at hy; rw [hG.isAncestor_treeParent_of_isChild hy]
    have hsum_g : (∑ x ∈ shellFinset hG x₀ (n - 1), ∑ y ∈ directSuccessors hG x₀ x, g x y) =
        β * α * (∑ x ∈ shellFinset hG x₀ (n - 1), ∑ y ∈ directSuccessors hG x₀ x,
          J_I x y * isingSpin (σ₁V x).1 * isingSpin (σ₂V y).1) + β * (1 - α) *
          (∑ x ∈ shellFinset hG x₀ (n - 1), ∑ y ∈ directSuccessors hG x₀ x,
            J_P x y * if (σ₁V x).2 = (σ₂V y).2 then 1 else 0) := by
      simp_rw [g, Finset.sum_add_distrib, Finset.mul_sum]; congr 1 <;>
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hre : -β * (isingPottsHamiltonian hG x₀ J_I J_P hJI hJP α (n - 1) σ₁ -
          α * ∑ x ∈ shellFinset hG x₀ (n - 1), ∑ y ∈ directSuccessors hG x₀ x,
            J_I x y * isingSpin (σ₁V x).1 * isingSpin (σ₂V y).1 -
          (1 - α) * ∑ x ∈ shellFinset hG x₀ (n - 1), ∑ y ∈ directSuccessors hG x₀ x,
            J_P x y * if (σ₁V x).2 = (σ₂V y).2 then 1 else 0) =
        -β * isingPottsHamiltonian hG x₀ J_I J_P hJI hJP α (n - 1) σ₁ +
          ∑ x ∈ shellFinset hG x₀ (n - 1), ∑ y ∈ directSuccessors hG x₀ x, g x y := by
      rw [hsum_g]; ring
    rw [hre, hbi, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_coe_sort (shellFinset hG x₀ n)]
    have harg : (∑ y : shellFinset hG x₀ n, (g (hG.treeParent x₀ y.1) y.1 +
          h y.1 (extendConfig (ballFinset hG x₀ n) (concatConfig hG x₀ hn σ₁ σ₂) y.1))) =
        ∑ y : shellFinset hG x₀ n, (β * α * J_I (hG.treeParent x₀ y.1) y.1 *
            isingSpin (σ₁V (hG.treeParent x₀ y.1)).1 * isingSpin (σ₂ y).1 +
          β * (1 - α) * J_P (hG.treeParent x₀ y.1) y.1 *
            (if (σ₁V (hG.treeParent x₀ y.1)).2 = (σ₂ y).2 then 1 else 0) + h y.1 (σ₂ y)) :=
      Finset.sum_congr rfl fun y _ ↦ by
        have hV : extendConfig (ballFinset hG x₀ n) (concatConfig hG x₀ hn σ₁ σ₂) y.1 = σ₂ y := by
          rw [extendConfig_of_mem _ (shellFinset_subset_ballFinset hG x₀ n y.2),
            concatConfig_of_mem_shell hG x₀ hn σ₁ σ₂ y.2]
        dsimp only [g, σ₂V]; simp only [extendConfig_of_mem _ y.2, hV]
    rw [harg, Real.exp_add, Real.exp_sum]
  have hprod : (∏ y : shellFinset hG x₀ n, ∑ uv : Bool × Fin q, F y uv) =
      ∏ x ∈ shellFinset hG x₀ (n - 1), ∏ y ∈ directSuccessors hG x₀ x,
        compatKernel J_I J_P α β h x y (σ₁V x).1 (σ₁V x).2 := by
    trans ∏ y ∈ shellFinset hG x₀ n, compatKernel J_I J_P α β h (hG.treeParent x₀ y) y
        (σ₁V (hG.treeParent x₀ y)).1 (σ₁V (hG.treeParent x₀ y)).2
    · exact Finset.prod_coe_sort (shellFinset hG x₀ n) fun y ↦ compatKernel J_I J_P α β h
        (hG.treeParent x₀ y) y (σ₁V (hG.treeParent x₀ y)).1 (σ₁V (hG.treeParent x₀ y)).2
    · rw [shellFinset_eq_biUnion_directSuccessors hG x₀ hn, Finset.prod_biUnion
        (fun _ _ _ _ hne ↦ disjoint_directSuccessors hG x₀ hne)]
      exact Finset.prod_congr rfl fun x _ ↦ Finset.prod_congr rfl fun y hy ↦ by
        rw [mem_directSuccessors_iff] at hy; rw [hG.isAncestor_treeParent_of_isChild hy]
  trans ∑ σ₂ : shellFinset hG x₀ n → Bool × Fin q, Real.exp (-β * isingPottsHamiltonian hG x₀ J_I
      J_P hJI hJP α (n - 1) σ₁) * ∏ y : shellFinset hG x₀ n, F y (σ₂ y)
  · convert Finset.sum_congr rfl fun σ₂ _ ↦ hweight σ₂
  · rw [← Finset.mul_sum, ← Fintype.prod_sum F, hprod]

/-- Consistency at radius $n \ge 1$ holds iff the compatibility equation holds on $W_{n-1}$. -/
theorem isConsistent_iff_forall_mem_shellFinset {q : ℕ} [NeZero q] (J_I J_P : V → V → ℝ)
    (hJI : ∀ x y, J_I x y = J_I y x) (hJP : ∀ x y, J_P x y = J_P y x) (α β : ℝ)
    (h : V → Bool × Fin q → ℝ) {n : ℕ} (hn : 1 ≤ n) : IsConsistent hG x₀ J_I J_P hJI hJP α β
      h n ↔ ∀ x ∈ shellFinset hG x₀ (n - 1), SatisfiesCompatEq hG x₀ J_I J_P α β h x := by
  classical
  let _ : Fintype (ballFinset hG x₀ (n - 1) → Bool × Fin q) := Fintype.ofFinite _
  let _ : Fintype (shellFinset hG x₀ n → Bool × Fin q) := Fintype.ofFinite _
  let _ : Fintype (ballFinset hG x₀ n → Bool × Fin q) := Fintype.ofFinite _
  let Zn := partitionFunction hG x₀ J_I J_P hJI hJP α β h n
  let Zprev := partitionFunction hG x₀ J_I J_P hJI hJP α β h (n - 1)
  have hZn : 0 < Zn := partitionFunction_pos hG x₀ J_I J_P hJI hJP α β h n
  have hZprev : 0 < Zprev := partitionFunction_pos hG x₀ J_I J_P hJI hJP α β h (n - 1)
  let K : V → Bool × Fin q → ℝ := fun x uv ↦
    ∏ y ∈ directSuccessors hG x₀ x, compatKernel J_I J_P α β h x y uv.1 uv.2
  have hK_pos : ∀ x uv, 0 < K x uv := fun x uv ↦
    Finset.prod_pos fun y _ ↦ compatKernel_pos J_I J_P α β h x y uv.1 uv.2
  rw [isConsistent_iff_sum hG x₀ J_I J_P hJI hJP α β h hn]; constructor
  · intro hsum x hx i j
    have hprod_eq : ∀ σ₁ : ballFinset hG x₀ (n - 1) → Bool × Fin q,
        ∏ u ∈ shellFinset hG x₀ (n - 1), Real.exp (h u (extendConfig _ σ₁ u)) =
          (Zprev / Zn) * ∏ u ∈ shellFinset hG x₀ (n - 1), K u (extendConfig _ σ₁ u) := fun σ₁ ↦ by
      have hσ := hsum σ₁; simp only [finiteGibbsMeasure_real_singleton, ← Finset.sum_div] at hσ
      rw [sum_shell_boltzmannWeight hG x₀ J_I J_P hJI hJP α β h hn σ₁, boltzmannWeight_def,
        Real.exp_add, Real.exp_sum] at hσ
      change (Real.exp (-β * _) * ∏ u ∈ shellFinset hG x₀ (n - 1), K u (extendConfig _ σ₁ u)) /
        Zn = (Real.exp (-β * _) * ∏ u ∈ shellFinset hG x₀ (n - 1),
          Real.exp (h u (extendConfig _ σ₁ u))) / Zprev at hσ
      field_simp [hZn.ne', hZprev.ne', Real.exp_ne_zero _] at hσ ⊢; linarith [hσ]
    let σ₁ : ballFinset hG x₀ (n - 1) → Bool × Fin q :=
      fun u ↦ if u.1 = x then (i, j) else refSpin q
    let σ₂ : ballFinset hG x₀ (n - 1) → Bool × Fin q := fun _ ↦ refSpin q
    have hagree : ∀ g : V → Bool × Fin q → ℝ, (∏ u ∈ (shellFinset hG x₀ (n - 1)).erase x,
          g u (extendConfig _ σ₁ u)) = ∏ u ∈ (shellFinset hG x₀ (n - 1)).erase x,
          g u (extendConfig _ σ₂ u) := fun g ↦ Finset.prod_congr rfl fun u hu ↦ by
      have hub := shellFinset_subset_ballFinset hG x₀ (n - 1) (Finset.mem_erase.mp hu).2
      simp only [extendConfig_of_mem _ hub, σ₁, σ₂,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hu).1]
    have hx_ball := shellFinset_subset_ballFinset hG x₀ (n - 1) hx
    have h1 := hprod_eq σ₁; have h2 := hprod_eq σ₂
    rw [← Finset.mul_prod_erase _ _ hx, ← Finset.mul_prod_erase _ _ hx,
      extendConfig_of_mem _ hx_ball] at h1 h2
    simp only [σ₁, σ₂, ite_true] at h1 h2
    have hratio : Real.exp (h x (i, j)) / Real.exp (h x (refSpin q)) =
        K x (i, j) / K x (refSpin q) := by
      have h12 := congrArg₂ (· / ·) h1 h2
      rw [hagree (fun u uv ↦ Real.exp (h u uv)), hagree K,
        mul_div_mul_right _ _ (Finset.prod_pos fun _ _ ↦ Real.exp_pos _).ne',
        mul_div_mul_left _ _ (div_pos hZprev hZn).ne',
        mul_div_mul_right _ _ (Finset.prod_pos fun u _ ↦ hK_pos u _).ne'] at h12; exact h12
    rw [zField_def, Real.exp_sub, hratio]; dsimp only [K, refSpin]; rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun y _ ↦ compatKernel_div_ref_eq J_I J_P α β h x y i j
  · intro hcompat
    let a : V → ℝ := fun x ↦ K x (refSpin q) * Real.exp (-h x (refSpin q))
    have ha_eq : ∀ x ∈ shellFinset hG x₀ (n - 1), ∀ uv : Bool × Fin q,
        K x uv = a x * Real.exp (h x uv) := fun x hx ⟨i, j⟩ ↦ by
      have hratio : K x (i, j) / K x (refSpin q) = zField h x i j := by
        dsimp only [K, refSpin]; rw [← Finset.prod_div_distrib, hcompat x hx i j]
        exact Finset.prod_congr rfl fun y _ ↦ compatKernel_div_ref_eq J_I J_P α β h x y i j
      have hmul := congrArg (· * K x (refSpin q)) hratio
      rw [div_mul_cancel₀ _ (hK_pos x _).ne', zField_def, Real.exp_sub] at hmul
      rw [hmul]; dsimp only [a]; rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
    let A : ℝ := ∏ x ∈ shellFinset hG x₀ (n - 1), a x
    have hA_pos : 0 < A := Finset.prod_pos fun x _ ↦ mul_pos (hK_pos x _) (Real.exp_pos _)
    have hboltz_sum : ∀ σ₁ : ballFinset hG x₀ (n - 1) → Bool × Fin q,
        (@Finset.sum (shellFinset hG x₀ n → Bool × Fin q) ℝ _
          (@Finset.univ _ (Fintype.ofFinite _)) fun σ₂ ↦ boltzmannWeight hG x₀ J_I J_P hJI hJP
            α β h n (concatConfig hG x₀ hn σ₁ σ₂)) =
          A * boltzmannWeight hG x₀ J_I J_P hJI hJP α β h (n - 1) σ₁ := fun σ₁ ↦ by
      rw [sum_shell_boltzmannWeight hG x₀ J_I J_P hJI hJP α β h hn σ₁, boltzmannWeight_def,
        Real.exp_add, Real.exp_sum]
      have hprod_eq : (∏ x ∈ shellFinset hG x₀ (n - 1), K x (extendConfig _ σ₁ x)) =
          A * ∏ x ∈ shellFinset hG x₀ (n - 1), Real.exp (h x (extendConfig _ σ₁ x)) := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun x hx ↦ ha_eq x hx _
      change Real.exp (-β * _) * ∏ x ∈ shellFinset hG x₀ (n - 1), K x (extendConfig _ σ₁ x) = _
      rw [hprod_eq]; ring
    have hZ_eq : Zn = A * Zprev := by
      trans ∑ p : (ballFinset hG x₀ (n - 1) → Bool × Fin q) × (shellFinset hG x₀ n → Bool × Fin q),
          boltzmannWeight hG x₀ J_I J_P hJI hJP α β h n (concatConfig hG x₀ hn p.1 p.2)
      · exact (Fintype.sum_equiv (concatConfigEquiv hG x₀ hn) _ _ fun _ ↦ rfl).symm
      · rw [Fintype.sum_prod_type]
        trans ∑ σ₁, A * boltzmannWeight hG x₀ J_I J_P hJI hJP α β h (n - 1) σ₁
        · exact Finset.sum_congr rfl fun σ₁ _ ↦ hboltz_sum σ₁
        · rw [← Finset.mul_sum]; rfl
    intro σ₁; simp only [finiteGibbsMeasure_real_singleton, ← Finset.sum_div, hboltz_sum σ₁]
    change (A * boltzmannWeight hG x₀ J_I J_P hJI hJP α β h (n - 1) σ₁) / Zn = _
    rw [hZ_eq, mul_div_mul_left _ _ hA_pos.ne']

/-- **All-radius compatibility equivalence**: consistency for all $n \ge 1$ holds iff
`SatisfiesCompatEq` holds at every vertex $x \in V$ (including the root $x_0$). -/
theorem forall_isConsistent_iff {q : ℕ} [NeZero q] (J_I J_P : V → V → ℝ)
    (hJI : ∀ x y, J_I x y = J_I y x) (hJP : ∀ x y, J_P x y = J_P y x) (α β : ℝ)
    (h : V → Bool × Fin q → ℝ) : (∀ n, 1 ≤ n → IsConsistent hG x₀ J_I J_P hJI hJP α β h n) ↔
      ∀ x : V, SatisfiesCompatEq hG x₀ J_I J_P α β h x := by
  refine ⟨fun hcons x ↦ ?_, fun hcompat n hn ↦ (isConsistent_iff_forall_mem_shellFinset hG x₀
    J_I J_P hJI hJP α β h hn).mpr fun x _ ↦ hcompat x⟩
  exact (isConsistent_iff_forall_mem_shellFinset hG x₀ J_I J_P hJI hJP α β h
    (Nat.le_add_left 1 (G.dist x₀ x))).mp (hcons _ (Nat.le_add_left 1 _)) x
    ((mem_shellFinset_iff hG x₀).mpr (Nat.add_sub_cancel (G.dist x₀ x) 1).symm)

/-- **Non-root compatibility equivalence**: consistency for all $n \ge 2$ holds iff
`SatisfiesCompatEq` holds at every non-root vertex $x \ne x_0$. -/
theorem forall_two_le_isConsistent_iff {q : ℕ} [NeZero q] (J_I J_P : V → V → ℝ)
    (hJI : ∀ x y, J_I x y = J_I y x) (hJP : ∀ x y, J_P x y = J_P y x) (α β : ℝ)
    (h : V → Bool × Fin q → ℝ) : (∀ n, 2 ≤ n → IsConsistent hG x₀ J_I J_P hJI hJP α β h n) ↔
      ∀ x : V, x ≠ x₀ → SatisfiesCompatEq hG x₀ J_I J_P α β h x := by
  refine ⟨fun hcons x hx ↦ ?_, fun hcompat n hn ↦ (isConsistent_iff_forall_mem_shellFinset hG x₀
    J_I J_P hJI hJP α β h (by omega : 1 ≤ n)).mpr fun x hx ↦ hcompat x (by
      rw [mem_shellFinset_iff] at hx; rintro rfl; rw [dist_self] at hx; omega)⟩
  have hpos : 0 < G.dist x₀ x := hG.connected.pos_dist_of_ne hx.symm
  exact (isConsistent_iff_forall_mem_shellFinset hG x₀ J_I J_P hJI hJP α β h
    (by omega : 1 ≤ G.dist x₀ x + 1)).mp (hcons (G.dist x₀ x + 1) (by omega)) x
    ((mem_shellFinset_iff hG x₀).mpr (Nat.add_sub_cancel (G.dist x₀ x) 1).symm)

private noncomputable def ceField : RegularTreeVertex 3 → Bool × Fin 3 → ℝ :=
  fun _ p ↦ if p.2 = refPotts 3 then 0 else Real.log (1 / 4)

private lemma ceField_zField (x : RegularTreeVertex 3) (i : Bool) (j : Fin 3) :
    zField ceField x i j = if j = refPotts 3 then 1 else 1 / 4 := by
  rw [zField_def, ceField, ceField, refSpin_def]; simp only [ite_true, sub_zero]
  split_ifs <;> [simp; exact Real.exp_log (by norm_num)]

private lemma ce_compatFactor (x y : RegularTreeVertex 3) (i : Bool) (j : Fin 3) :
    compatFactor (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ Real.log 16) (1 / 2 : ℝ) (1 : ℝ)
        ceField x y i j = if j = refPotts 3 then 1 else 1 / 2 := by
  let θ := thetaI 1 (fun _ _ ↦ (1 : ℝ)) x y
  have hθP : (thetaP 1 (fun _ _ ↦ Real.log 16) x y) ^ (1 - (1 / 2 : ℝ)) = 4 := by
    rw [thetaP_def, one_mul, Real.exp_log (by norm_num), show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hθI : θ ^ (1 / 2 * (1 - isingSpin i)) * (θ ^ (2 * (1 / 2) * isingSpin i) + 1) =
      1 + θ ^ (2 * (1 / 2 : ℝ)) := by
    simp only [θ, thetaI_def, one_mul, ← Real.exp_mul]; cases i
    · simp only [isingSpin_false, mul_add, ← Real.exp_add, mul_one]
      rw [show (1 / 2 : ℝ) * (1 - -1) + 2 * (1 / 2) * -1 = 0 by ring,
        show (1 / 2 : ℝ) * (1 - -1) = 2 * (1 / 2) by ring, Real.exp_zero, add_comm]
    · simp only [isingSpin_true]; norm_num; ring
  have h0 : (0 : Fin 3) ≠ refPotts 3 := by decide
  have h1 : (1 : Fin 3) ≠ refPotts 3 := by decide
  have hz : (∑ v : Fin 3, (θ ^ (2 * (1 / 2) * isingSpin i) * zField ceField y true v +
      zField ceField y false v)) = (θ ^ (2 * (1 / 2) * isingSpin i) + 1) * (3 / 2) := by
    simp_rw [ceField_zField]; rw [Fin.sum_univ_three]
    simp only [h0, h1, show (2 : Fin 3) = refPotts 3 from rfl, ite_true, ite_false]; ring
  have hden : (∑ v ∈ Finset.univ.erase (refPotts 3), (zField ceField y true v +
          θ ^ (2 * (1 / 2 : ℝ)) * zField ceField y false v) + (thetaP 1 (fun _ _ ↦ Real.log 16)
          x y) ^ (1 - (1 / 2 : ℝ)) * (zField ceField y true (refPotts 3) +
            θ ^ (2 * (1 / 2 : ℝ)))) = (1 + θ ^ (2 * (1 / 2 : ℝ))) * (9 / 2) := by
    have herase : Finset.univ.erase (refPotts 3) = ({0, 1} : Finset (Fin 3)) := by decide
    simp only [herase, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), ceField_zField, hθP,
      h0, h1, ite_true, ite_false]; ring
  have hnum : ∀ k : ℝ, θ ^ (1 / 2 * (1 - isingSpin i)) * ((θ ^ (2 * (1 / 2) * isingSpin i) + 1) *
        (3 / 2) + (4 - 1) * (θ ^ (2 * (1 / 2) * isingSpin i) * k + k)) =
      (1 + θ ^ (2 * (1 / 2 : ℝ))) * (3 / 2 + 3 * k) := fun k ↦ by
    trans (θ ^ (1 / 2 * (1 - isingSpin i)) * (θ ^ (2 * (1 / 2) * isingSpin i) + 1)) *
      (3 / 2 + 3 * k)
    · ring
    · rw [hθI]
  have hpos : 0 < 1 + θ ^ (2 * (1 / 2 : ℝ)) := by
    linarith [Real.rpow_pos_of_pos (thetaI_pos 1 (fun _ _ ↦ (1 : ℝ)) x y) (2 * (1 / 2))]
  rw [compatFactor, show thetaI 1 (fun _ _ ↦ (1 : ℝ)) x y = θ from rfl, hden, hz, hθP]
  simp_rw [ceField_zField]; split_ifs <;> [rw [hnum 1, mul_div_mul_left _ _ hpos.ne'];
    rw [hnum (1 / 4), mul_div_mul_left _ _ hpos.ne']] <;> norm_num

/-- **Root-compatibility counterexample ($k = 2$, $q = 3$)**: on `regularTreeGraph 3` with
$q = 3$, $\alpha = 1/2$, $\beta = 1$, $J_I = 1$, $J_P = \log 16$, and constant `ceField`,
compatibility holds on $V \setminus \{x_0\}$ (and for $n \ge 2$) yet fails at $x_0$ and $n = 1$.
-/
theorem counterexample_isConsistent_one_translationInvariant :
    ∃ (J_I J_P : RegularTreeVertex 3 → RegularTreeVertex 3 → ℝ)
      (hJI : ∀ x y, J_I x y = J_I y x) (hJP : ∀ x y, J_P x y = J_P y x)
      (α β : ℝ) (h : RegularTreeVertex 3 → Bool × Fin 3 → ℝ),
      (0 < α ∧ α < 1 ∧ 0 < β) ∧ (∀ x y, h x = h y) ∧
      (∀ x : RegularTreeVertex 3, x ≠ regularTreeRoot 3 →
        SatisfiesCompatEq (isTree_regularTreeGraph 3) (regularTreeRoot 3) J_I J_P α β h x) ∧
      (∀ n : ℕ, 2 ≤ n →
        IsConsistent (isTree_regularTreeGraph 3) (regularTreeRoot 3) J_I J_P hJI hJP α β h n) ∧
      (¬ SatisfiesCompatEq (isTree_regularTreeGraph 3) (regularTreeRoot 3)
        J_I J_P α β h (regularTreeRoot 3)) ∧
      (¬ IsConsistent (isTree_regularTreeGraph 3) (regularTreeRoot 3)
        J_I J_P hJI hJP α β h 1) := by
  let hT := isTree_regularTreeGraph 3; let x₀ := regularTreeRoot 3
  let J_I : RegularTreeVertex 3 → RegularTreeVertex 3 → ℝ := fun _ _ ↦ 1
  let J_P : RegularTreeVertex 3 → RegularTreeVertex 3 → ℝ := fun _ _ ↦ Real.log 16
  have hnonroot : ∀ x : RegularTreeVertex 3, x ≠ x₀ →
      SatisfiesCompatEq hT x₀ J_I J_P (1 / 2) 1 ceField x := fun x hx i j ↦ by
    rw [ceField_zField, Finset.prod_congr rfl fun y _ ↦ ce_compatFactor x y i j,
      Finset.prod_const, card_directSuccessors_of_ne_root 2 hx]; split_ifs <;> norm_num
  have hnotroot : ¬ SatisfiesCompatEq hT x₀ J_I J_P (1 / 2) 1 ceField x₀ := fun hroot ↦ by
    have h0 := hroot true (0 : Fin 3); have h0ne : (0 : Fin 3) ≠ refPotts 3 := by decide
    rw [ceField_zField, Finset.prod_congr rfl fun y _ ↦ ce_compatFactor x₀ y true 0,
      Finset.prod_const, card_directSuccessors_regularTreeRoot 2] at h0
    simp only [h0ne, ite_false] at h0; norm_num at h0
  refine ⟨J_I, J_P, (fun _ _ ↦ rfl), (fun _ _ ↦ rfl), (1 / 2 : ℝ), (1 : ℝ), ceField,
    ⟨by norm_num, by norm_num, by norm_num⟩, (fun _ _ ↦ rfl), hnonroot,
    (forall_two_le_isConsistent_iff hT x₀ J_I J_P _ _ (1 / 2) 1 ceField).mpr hnonroot,
    hnotroot, fun hcons1 ↦ hnotroot ((isConsistent_iff_forall_mem_shellFinset hT x₀ J_I J_P
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (1 / 2) 1 ceField le_rfl).mp hcons1 x₀
      (by rw [shellFinset_zero, Finset.mem_singleton]))⟩

end CompatibilityEquations

end Papers.arxiv_2511_01507
