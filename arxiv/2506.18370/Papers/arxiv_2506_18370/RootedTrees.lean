module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor J. Maciá, "Galton-Watson
   processes, simple varieties of trees and Khinchin families", arXiv:2506.18370,
   https://arxiv.org/abs/2506.18370. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.TreeLukasiewicz.OrderedTree
public import PaperLib.Probability.BranchingProcess.PolishTree
public import Mathlib.Probability.HasLaw

/-!
# Rooted Plane Trees, Polish Ultrametric Space, and Galton–Watson Processes

This module formalizes Section 3 of `arXiv:2506.18370` (Víctor J. Maciá, *"Galton-Watson
processes, simple varieties of trees and Khinchin families"*):

1. **Combinatorial class of rooted plane trees (Section 3.1)**:
   `FiniteOrderedTree`, the single-node tree `treeSingle`, ordered root-branching `treeJoin`,
   the node-count size function `treeNodeCount`, the combinatorial specification bijection
   `finiteOrderedTreeEquivSeq : FiniteOrderedTree ≃ (Σ k : ℕ, Fin k → FiniteOrderedTree)`
   witnessing $\mathcal{G} = \mathcal{Z} \times \mathrm{SEQ}(\mathcal{G})$, and the equivalence
   `finiteOrderedTreeEquivFinPlaneTree` with finite `ProbabilityTheory.PlaneTree`s.
2. **Polish ultrametric space of locally finite plane trees (Section 3.2)**:
   the partition $\mathbb{T} = \mathcal{G} \cup \mathcal{G}_\infty$ into `finitePlaneTreeSet`
   and `infinitePlaneTreeSet`, countability of $\mathcal{G}$, Borel measurability, the supremum
   truncation-depth formula for $\delta(t, t') = 2^{-\sup\{h : r_h(t) = r_h(t')\}}$, and the
   `PolishSpace` and `IsUltrametricDist` instances on `ProbabilityTheory.PlaneTree`.
3. **Galton–Watson processes (Section 3.3)**:
   the generation-$n$ population law `gwPopulationLaw` (starting from $Z_0 = 1$,
   $Z_1 = Y \sim \mu$), `HasLaw` identification with Ulam–Harris generation sizes, the minimal
   fixed-point characterization `gwExtinctionProb_isLeast_tsum` for $q = \sum_{k \ge 0} p_k q^k$,
   the criticality phase dichotomy ($m < 1$, $m = 1$ with $p_1 < 1$, $m > 1$), and singleton weights
   on finite and infinite plane trees under `ProbabilityTheory.gwPlaneTreeMeasure`
   (`gwTreeWeight_eq_orderedTreeWeight`).

## Main declarations

- `Papers.arxiv_2506_18370.FiniteOrderedTree`, `Papers.arxiv_2506_18370.treeSingle`,
  `Papers.arxiv_2506_18370.treeJoin`, `Papers.arxiv_2506_18370.treeNodeCount`,
  `Papers.arxiv_2506_18370.finiteOrderedTreeEquivSeq`,
  `Papers.arxiv_2506_18370.finiteOrderedTreeEquivFinPlaneTree`.
- `Papers.arxiv_2506_18370.finitePlaneTreeSet`,
  `Papers.arxiv_2506_18370.infinitePlaneTreeSet`,
  `Papers.arxiv_2506_18370.planeTree_dist_eq_two_pow_neg_sSup`,
  `Papers.arxiv_2506_18370.planeTree_polishSpace`,
  `Papers.arxiv_2506_18370.planeTree_ultrametric`.
- `Papers.arxiv_2506_18370.gwPopulationLaw`,
  `Papers.arxiv_2506_18370.hasLaw_ulamHarrisGenSize_gwPopulationLaw`,
  `Papers.arxiv_2506_18370.hasLaw_ulamHarrisGenSize_succ_gwPopulationLaw`,
  `Papers.arxiv_2506_18370.gwFixedPointEq`,
  `Papers.arxiv_2506_18370.gwExtinctionProb_isLeast_tsum`,
  `Papers.arxiv_2506_18370.gwExtinctionProb_eq_one_of_subcritical`,
  `Papers.arxiv_2506_18370.gwExtinctionProb_eq_one_of_critical`,
  `Papers.arxiv_2506_18370.gwExtinctionProb_lt_one_of_supercritical`,
  `Papers.arxiv_2506_18370.gwTreeWeight_eq_orderedTreeWeight`,
  `Papers.arxiv_2506_18370.gwPlaneTreeMeasure_singleton_finite_eq_weight`,
  `Papers.arxiv_2506_18370.gwPlaneTreeMeasure_singleton_infinite_eq_zero`.

## Source correspondence

- Section 3.1 (`main.tex:326-341`): `FiniteOrderedTree`,
  `treeSingle`, `treeJoin`, `treeNodeCount`, `finiteOrderedTreeEquivSeq`,
  `finiteOrderedTreeEquivFinPlaneTree`.
- Section 3.2 (`main.tex:343-351`): `finitePlaneTreeSet`,
  `infinitePlaneTreeSet`, `finitePlaneTreeSet_union_infinitePlaneTreeSet`,
  `disjoint_finitePlaneTreeSet_infinitePlaneTreeSet`, `countable_finitePlaneTreeSet`,
  `measurableSet_finitePlaneTreeSet`, `measurableSet_infinitePlaneTreeSet`,
  `bddAbove_trunc_eq_set`, `sSup_trunc_eq_set_eq_commonDepth`,
  `planeTree_dist_eq_two_pow_neg_sSup`, `planeTree_polishSpace`, `planeTree_ultrametric`.
- Section 3.3 (`main.tex:385-396`): `gwPopulationLaw`,
  `hasLaw_ulamHarrisGenSize_gwPopulationLaw`,
  `hasLaw_ulamHarrisGenSize_succ_gwPopulationLaw`, `gwFixedPointEq`,
  `gwExtinctionProb_isLeast_tsum`, `gwExtinctionProb_eq_one_of_subcritical`,
  `gwExtinctionProb_eq_one_of_critical`, `gwExtinctionProb_lt_one_of_supercritical`,
  `gwTreeWeight_eq_orderedTreeWeight`,
  `gwPlaneTreeMeasure_singleton_finite_eq_weight`,
  `gwPlaneTreeMeasure_singleton_infinite_eq_zero`.

## Formalization notes

In `gwExtinctionProb_eq_one_of_critical`, the standard non-degenerate condition
$\mu(\{1\}) < 1$ is included explicitly; `isCriticalOffspring_dirac_one` and
`gwExtinctionProb_dirac_one_sharpness` record the Dirac unit case $\delta_1$ ($m = 1$, $p_1 = 1$,
$q = 0$).
-/

public section

namespace Papers.arxiv_2506_18370

open Filter MeasureTheory ProbabilityTheory Set

/-! ### Combinatorial Class of Rooted Plane Trees -/

section CombinatorialTrees

/-- The combinatorial class $\mathcal{G}$ of finite rooted plane trees, represented by finite
sets of Ulam–Harris words satisfying `ProbabilityTheory.IsRootedOrderedTree`. -/
abbrev FiniteOrderedTree := { V : Finset (List ℕ) // IsRootedOrderedTree V }

/-- The single-node rooted plane tree `{[]}`. -/
def treeSingle : FiniteOrderedTree :=
  ⟨{[]}, isRootedOrderedTree_singleton_nil⟩

/-- Definitional unfolding of `treeSingle`. -/
theorem treeSingle_def :
    treeSingle = ⟨{[]}, isRootedOrderedTree_singleton_nil⟩ := by
  rw [treeSingle]

/-- Underlying Ulam–Harris vertex set of `treeSingle`. -/
@[simp, grind =]
theorem treeSingle_val : treeSingle.1 = {[]} := by
  rw [treeSingle]

/-- Attach an ordered $k$-tuple of finite rooted plane trees as children of a fresh root. -/
def treeJoin (k : ℕ) (F : Fin k → FiniteOrderedTree) : FiniteOrderedTree :=
  ⟨treeBranch k fun i ↦ (F i).1, IsRootedOrderedTree.treeBranch fun i ↦ (F i).2⟩

/-- Definitional unfolding of `treeJoin`. -/
theorem treeJoin_def (k : ℕ) (F : Fin k → FiniteOrderedTree) :
    treeJoin k F =
      ⟨treeBranch k fun i ↦ (F i).1, IsRootedOrderedTree.treeBranch fun i ↦ (F i).2⟩ := by
  rw [treeJoin]

/-- Underlying Ulam–Harris vertex set of `treeJoin k F`. -/
@[simp, grind =]
theorem treeJoin_val (k : ℕ) (F : Fin k → FiniteOrderedTree) :
    (treeJoin k F).1 = treeBranch k fun i ↦ (F i).1 := by
  rw [treeJoin]

/-- Attaching zero subtrees produces the single-node tree `treeSingle`. -/
@[simp]
theorem treeJoin_zero (F : Fin 0 → FiniteOrderedTree) : treeJoin 0 F = treeSingle := by
  apply Subtype.ext
  ext w
  cases w with
  | nil => simp [treeBranch_def]
  | cons j r => simp [cons_mem_treeBranch_iff]

/-- Injectivity characterization for `treeJoin`. -/
theorem treeJoin_eq_iff {k₁ k₂ : ℕ} {F₁ : Fin k₁ → FiniteOrderedTree}
    {F₂ : Fin k₂ → FiniteOrderedTree} :
    treeJoin k₁ F₁ = treeJoin k₂ F₂ ↔
      ∃ h : k₁ = k₂, ∀ i : Fin k₁, F₁ i = F₂ (i.cast h) := by
  have hraw := treeBranch_eq_iff (fun i ↦ (F₁ i).2) (fun i ↦ (F₂ i).2)
  rw [Subtype.ext_iff, treeJoin_val, treeJoin_val]
  constructor
  · intro heq
    rcases hraw.mp heq with ⟨hk, hsub⟩
    exact ⟨hk, fun i ↦ Subtype.ext (hsub i)⟩
  · rintro ⟨hk, hsub⟩
    exact hraw.mpr ⟨hk, fun i ↦ congrArg Subtype.val (hsub i)⟩

/-- The size function $|\cdot|$ on `FiniteOrderedTree`, counting the number of vertices. -/
def treeNodeCount (T : FiniteOrderedTree) : ℕ :=
  T.1.card

/-- Definitional unfolding of `treeNodeCount`. -/
theorem treeNodeCount_def (T : FiniteOrderedTree) : treeNodeCount T = T.1.card := by
  rw [treeNodeCount]

/-- Pointwise evaluation of `treeNodeCount`. -/
@[simp, grind =]
theorem treeNodeCount_apply (T : FiniteOrderedTree) : treeNodeCount T = T.1.card := by
  rw [treeNodeCount]

/-- Every finite rooted ordered tree has at least one vertex (the root). -/
theorem one_le_treeNodeCount (T : FiniteOrderedTree) : 1 ≤ treeNodeCount T :=
  one_le_card_of_isRootedOrderedTree T.2

/-- The single-node tree has size `1`. -/
theorem treeNodeCount_treeSingle : treeNodeCount treeSingle = 1 := by
  simp

/-- Vertex cardinality of `treeJoin k F` equals one plus the sum of subtree cardinalities. -/
theorem card_treeJoin (k : ℕ) (F : Fin k → FiniteOrderedTree) :
    (treeJoin k F).1.card = 1 + ∑ i : Fin k, (F i).1.card :=
  card_treeBranch k fun i ↦ (F i).1

/-- Size additivity under `treeJoin`: $|T| = 1 + \sum_{i=0}^{k-1} |T_i|$. -/
theorem treeNodeCount_treeJoin (k : ℕ) (F : Fin k → FiniteOrderedTree) :
    treeNodeCount (treeJoin k F) = 1 + ∑ i : Fin k, treeNodeCount (F i) :=
  card_treeJoin k F

/-- Combinatorial specification equivalence $\mathcal{G} \simeq \mathcal{Z} \times
\mathrm{SEQ}(\mathcal{G})$ decomposing a rooted plane tree into its root degree and ordered
tuple of child subtrees. -/
def finiteOrderedTreeEquivSeq : FiniteOrderedTree ≃ Σ k : ℕ, Fin k → FiniteOrderedTree where
  toFun T :=
    ⟨treeOffspringCount T.1 [], fun i ↦
      ⟨treeSubtree T.1 [(i : ℕ)],
        T.2.treeSubtree (T.2.snoc_mem_iff_lt_treeOffspringCount.mpr i.isLt)⟩⟩
  invFun p := treeJoin p.1 p.2
  left_inv T := Subtype.ext (eq_treeBranch_root T.2).symm
  right_inv p := by
    rcases p with ⟨k, F⟩
    have hk : treeOffspringCount (treeJoin k F).1 [] = k :=
      treeOffspringCount_treeBranch_nil fun i ↦ (F i).2
    refine Sigma.ext hk ((Fin.heq_fun_iff hk).mpr fun i ↦ Subtype.ext ?_)
    exact treeSubtree_singleton_treeBranch (fun j ↦ (F j).2) (i.cast hk)

/-- Forward evaluation of `finiteOrderedTreeEquivSeq`. -/
@[simp]
theorem finiteOrderedTreeEquivSeq_apply (T : FiniteOrderedTree) :
    finiteOrderedTreeEquivSeq T =
      ⟨treeOffspringCount T.1 [], fun i ↦
        ⟨treeSubtree T.1 [(i : ℕ)],
          T.2.treeSubtree (T.2.snoc_mem_iff_lt_treeOffspringCount.mpr i.isLt)⟩⟩ := by
  rw [finiteOrderedTreeEquivSeq]
  rfl

/-- Inverse evaluation of `finiteOrderedTreeEquivSeq`. -/
@[simp]
theorem finiteOrderedTreeEquivSeq_symm_apply (p : Σ k : ℕ, Fin k → FiniteOrderedTree) :
    finiteOrderedTreeEquivSeq.symm p = treeJoin p.1 p.2 := by
  rw [finiteOrderedTreeEquivSeq]
  rfl

/-- Structural induction on `FiniteOrderedTree` matching the recursive definition from `treeSingle`
and positive-arity `treeJoin`. -/
theorem finiteOrderedTree_ind {P : FiniteOrderedTree → Prop} (hsingle : P treeSingle)
    (hjoin : ∀ (k : ℕ), 0 < k → ∀ (F : Fin k → FiniteOrderedTree),
      (∀ i : Fin k, P (F i)) → P (treeJoin k F))
    (T : FiniteOrderedTree) : P T := by
  have hstrong : ∀ n : ℕ, ∀ S : FiniteOrderedTree, treeNodeCount S ≤ n → P S := by
    intro n
    induction n with
    | zero =>
      intro S hS
      have h1 := one_le_treeNodeCount S
      omega
    | succ n ih =>
      intro S hS
      rcases heq_eq : finiteOrderedTreeEquivSeq S with ⟨k, F⟩
      have heq : S = treeJoin k F := by
        calc
          S = finiteOrderedTreeEquivSeq.symm (finiteOrderedTreeEquivSeq S) :=
            (finiteOrderedTreeEquivSeq.symm_apply_apply S).symm
          _ = finiteOrderedTreeEquivSeq.symm ⟨k, F⟩ := by rw [heq_eq]
          _ = treeJoin k F := finiteOrderedTreeEquivSeq_symm_apply ⟨k, F⟩
      rw [heq]
      cases k with
      | zero => simpa only [treeJoin_zero] using hsingle
      | succ k' =>
        refine hjoin (k' + 1) (Nat.succ_pos k') F fun i ↦ ih (F i) ?_
        have hcount : treeNodeCount S = 1 + ∑ j : Fin (k' + 1), treeNodeCount (F j) := by
          conv_lhs => rw [heq, treeNodeCount_treeJoin]
        have hle : treeNodeCount (F i) ≤ ∑ j : Fin (k' + 1), treeNodeCount (F j) :=
          Finset.single_le_sum (f := fun j ↦ treeNodeCount (F j))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
  exact hstrong (treeNodeCount T) T le_rfl

/-- Canonical bijection between `FiniteOrderedTree` and the subtype of finite
`ProbabilityTheory.PlaneTree`s. -/
noncomputable def finiteOrderedTreeEquivFinPlaneTree :
    FiniteOrderedTree ≃ { t : PlaneTree // t.IsFinite } :=
  finitePlaneTreeEquiv.symm

/-- Definitional unfolding of `finiteOrderedTreeEquivFinPlaneTree`. -/
theorem finiteOrderedTreeEquivFinPlaneTree_def :
    finiteOrderedTreeEquivFinPlaneTree = finitePlaneTreeEquiv.symm := by
  rw [finiteOrderedTreeEquivFinPlaneTree]

/-- Forward evaluation of `finiteOrderedTreeEquivFinPlaneTree`. -/
@[simp]
theorem finiteOrderedTreeEquivFinPlaneTree_apply (T : FiniteOrderedTree) :
    finiteOrderedTreeEquivFinPlaneTree T = finitePlaneTreeEquiv.symm T := by
  rw [finiteOrderedTreeEquivFinPlaneTree]

/-- Inverse evaluation of `finiteOrderedTreeEquivFinPlaneTree`. -/
@[simp]
theorem finiteOrderedTreeEquivFinPlaneTree_symm_apply (t : { t : PlaneTree // t.IsFinite }) :
    finiteOrderedTreeEquivFinPlaneTree.symm t = finitePlaneTreeEquiv t := by
  rw [finiteOrderedTreeEquivFinPlaneTree]
  rfl

/-- Node count preservation under `finiteOrderedTreeEquivFinPlaneTree`. -/
theorem treeNodeCount_eq_ncard_finiteOrderedTreeEquivFinPlaneTree (T : FiniteOrderedTree) :
    treeNodeCount T =
      (ulamHarrisAliveSet (finiteOrderedTreeEquivFinPlaneTree T).1.toFun).ncard := by
  rw [treeNodeCount_apply, finiteOrderedTreeEquivFinPlaneTree_apply,
    ulamHarrisAliveSet_finitePlaneTreeEquiv_symm, Set.ncard_coe_finset]

end CombinatorialTrees

/-! ### Polish Ultrametric Space of Locally Finite Plane Trees -/

section PolishSpaceTrees

/-- The subset $\mathcal{G} \subseteq \mathbb{T}$ of finite rooted plane trees. -/
def finitePlaneTreeSet : Set PlaneTree :=
  { t : PlaneTree | t.IsFinite }

/-- Definitional unfolding of `finitePlaneTreeSet`. -/
theorem finitePlaneTreeSet_def :
    finitePlaneTreeSet = { t : PlaneTree | t.IsFinite } := by
  rw [finitePlaneTreeSet]

/-- Membership characterization for `finitePlaneTreeSet`. -/
theorem mem_finitePlaneTreeSet {t : PlaneTree} :
    t ∈ finitePlaneTreeSet ↔ t.IsFinite := Iff.rfl

/-- Simp-normal membership characterization for `finitePlaneTreeSet`. -/
@[simp]
theorem mem_finitePlaneTreeSet_iff {t : PlaneTree} :
    t ∈ finitePlaneTreeSet ↔ (ulamHarrisAliveSet t.toFun).Finite := Iff.rfl

/-- The subset $\mathcal{G}_\infty = \mathbb{T} \setminus \mathcal{G}$ of infinite locally finite
rooted plane trees. -/
def infinitePlaneTreeSet : Set PlaneTree :=
  { t : PlaneTree | t.IsInfinite }

/-- Definitional unfolding of `infinitePlaneTreeSet`. -/
theorem infinitePlaneTreeSet_def :
    infinitePlaneTreeSet = { t : PlaneTree | t.IsInfinite } := by
  rw [infinitePlaneTreeSet]

/-- Membership characterization for `infinitePlaneTreeSet`. -/
theorem mem_infinitePlaneTreeSet {t : PlaneTree} :
    t ∈ infinitePlaneTreeSet ↔ t.IsInfinite := Iff.rfl

/-- Simp-normal membership characterization for `infinitePlaneTreeSet`. -/
@[simp]
theorem mem_infinitePlaneTreeSet_iff {t : PlaneTree} :
    t ∈ infinitePlaneTreeSet ↔ (ulamHarrisAliveSet t.toFun).Infinite := Iff.rfl

/-- Complement relation $\mathcal{G}_\infty = \mathbb{T} \setminus \mathcal{G}$. -/
theorem infinitePlaneTreeSet_eq_compl : infinitePlaneTreeSet = finitePlaneTreeSetᶜ := by
  rw [infinitePlaneTreeSet_def, finitePlaneTreeSet_def]
  rfl

/-- Partition $\mathbb{T} = \mathcal{G} \cup \mathcal{G}_\infty$. -/
theorem finitePlaneTreeSet_union_infinitePlaneTreeSet :
    finitePlaneTreeSet ∪ infinitePlaneTreeSet = Set.univ := by
  rw [infinitePlaneTreeSet_eq_compl, Set.union_compl_self]

/-- Disjointness of finite and infinite plane trees $\mathcal{G} \cap \mathcal{G}_\infty =
\emptyset$. -/
theorem disjoint_finitePlaneTreeSet_infinitePlaneTreeSet :
    Disjoint finitePlaneTreeSet infinitePlaneTreeSet := by
  rw [infinitePlaneTreeSet_eq_compl]
  exact disjoint_compl_right

/-- Countability of the set of finite plane trees $\mathcal{G}$. -/
theorem countable_finitePlaneTreeSet : finitePlaneTreeSet.Countable :=
  countable_isFinite

/-- Borel measurability of $\mathcal{G} \subseteq \mathbb{T}$. -/
theorem measurableSet_finitePlaneTreeSet : MeasurableSet finitePlaneTreeSet :=
  measurableSet_isFinite

/-- Borel measurability of $\mathcal{G}_\infty \subseteq \mathbb{T}$. -/
theorem measurableSet_infinitePlaneTreeSet : MeasurableSet infinitePlaneTreeSet :=
  measurableSet_isInfinite

/-- For distinct plane trees $t \ne t'$, the set of common truncation depths is bounded above. -/
theorem bddAbove_trunc_eq_set {t t' : PlaneTree} (hne : t ≠ t') :
    BddAbove { h : ℕ | t.trunc h = t'.trunc h } :=
  ⟨t.commonDepth t', fun _ hh ↦ (PlaneTree.trunc_eq_iff_le_commonDepth hne).mp hh⟩

/-- For distinct plane trees $t \ne t'$, the supremum of common truncation depths equals
`ProbabilityTheory.PlaneTree.commonDepth t t'`. -/
theorem sSup_trunc_eq_set_eq_commonDepth {t t' : PlaneTree} (hne : t ≠ t') :
    sSup { h : ℕ | t.trunc h = t'.trunc h } = t.commonDepth t' := by
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨0, PlaneTree.trunc_zero_eq t t'⟩ fun _ hh ↦
      (PlaneTree.trunc_eq_iff_le_commonDepth hne).mp hh
  · exact le_csSup (bddAbove_trunc_eq_set hne) (PlaneTree.trunc_commonDepth t t')

/-- Supremum-truncation metric formula $\delta(t, t') = 2^{-\sup\{h \in \mathbb{N} :
r_h(t) = r_h(t')\}}$ for distinct plane trees $t \ne t'$. -/
theorem planeTree_dist_eq_two_pow_neg_sSup {t t' : PlaneTree} (hne : t ≠ t') :
    dist t t' = (2 : ℝ) ^ (-((sSup { h : ℕ | t.trunc h = t'.trunc h } : ℕ) : ℤ)) := by
  rw [PlaneTree.dist_eq_of_ne hne, sSup_trunc_eq_set_eq_commonDepth hne]

/-- The space `ProbabilityTheory.PlaneTree` is a Polish space. -/
theorem planeTree_polishSpace : PolishSpace PlaneTree := inferInstance

/-- The metric on `ProbabilityTheory.PlaneTree` is an ultrametric. -/
theorem planeTree_ultrametric : IsUltrametricDist PlaneTree := inferInstance

end PolishSpaceTrees

/-! ### Galton–Watson Processes and Extinction Probabilities -/

section GaltonWatsonProcesses

/-- Law of the generation-$n$ population size $Z_n$ of a Galton–Watson process with offspring
distribution $\mu$, starting from a single ancestor $Z_0 = 1$ (`gwDescendantMeasure μ n`). -/
noncomputable def gwPopulationLaw (μ : Measure ℕ) (n : ℕ) : Measure ℕ :=
  gwDescendantMeasure μ n

/-- Definitional unfolding of `gwPopulationLaw`. -/
theorem gwPopulationLaw_def (μ : Measure ℕ) (n : ℕ) :
    gwPopulationLaw μ n = gwDescendantMeasure μ n := by
  rw [gwPopulationLaw]

/-- `gwPopulationLaw μ n` is a probability measure whenever $\mu$ is. -/
instance instIsProbabilityMeasureGwPopulationLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) : IsProbabilityMeasure (gwPopulationLaw μ n) := by
  rw [gwPopulationLaw_def]
  infer_instance

/-- At generation $n = 0$, $Z_0 = 1$ almost surely ($\delta_1$). -/
@[simp]
theorem gwPopulationLaw_zero (μ : Measure ℕ) : gwPopulationLaw μ 0 = Measure.dirac 1 := by
  rw [gwPopulationLaw_def, gwDescendantMeasure_zero]

/-- At generation $n = 1$, $Z_1 = Y$ has law $\mu$. -/
theorem gwPopulationLaw_one (μ : Measure ℕ) [SFinite μ] : gwPopulationLaw μ 1 = μ := by
  rw [gwPopulationLaw_def, gwDescendantMeasure_one]

/-- Random-sum recursion $Z_{n+1} = \sum_{j=1}^{Z_n} Y_j$ at the level of population laws. -/
theorem gwPopulationLaw_succ (μ : Measure ℕ) (n : ℕ) :
    gwPopulationLaw μ (n + 1) = compoundRandomSumMeasure (gwPopulationLaw μ n) μ := by
  rw [gwPopulationLaw_def, gwPopulationLaw_def, gwDescendantMeasure_succ]

/-- Mean population at generation $n$: $\mathbf{E}[Z_n] = m^n$. -/
theorem offspringMean_gwPopulationLaw (μ : Measure ℕ) [HasFiniteOffspringMean μ] (n : ℕ) :
    offspringMean (gwPopulationLaw μ n) = (offspringMean μ) ^ n := by
  rw [gwPopulationLaw_def, offspringMean_gwDescendantMeasure]

/-- Probability generating function of `gwPopulationLaw μ n` on $[-1, 1]$. -/
theorem pgf_gwPopulationLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    TauCeti.Probability.pgf id (gwPopulationLaw μ n) s =
      (TauCeti.Probability.pgf id μ)^[n] s := by
  rw [gwPopulationLaw_def, pgf_gwDescendantMeasure μ n hs]

/-- Under `ProbabilityTheory.gwTreeMeasure μ`, the generation-$n$ alive Ulam–Harris
population size $Z_n$ has law `gwPopulationLaw μ n`
(in particular, $Z_0 = 1$ and $Z_1 = Y \sim \mu$). -/
theorem hasLaw_ulamHarrisGenSize_gwPopulationLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) :
    HasLaw (fun ω : List ℕ → ℕ ↦ ulamHarrisGenSize ω n) (gwPopulationLaw μ n)
      (gwTreeMeasure μ) where
  aemeasurable := (measurable_ulamHarrisGenSize n).aemeasurable
  map_eq := by rw [gwPopulationLaw_def, gwTreeMeasure_map_ulamHarrisGenSize μ n]

/-- Under `ProbabilityTheory.gwTreeMeasure μ`, the generation-$(n+1)$ alive Ulam–Harris
population size $Z_{n+1}$ has law `gwPopulationLaw μ (n + 1)`
(in particular, at $n = 0$, the root offspring count $Z_1 = \omega([])$ has law $\mu$). -/
theorem hasLaw_ulamHarrisGenSize_succ_gwPopulationLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) :
    HasLaw (fun ω : List ℕ → ℕ ↦ ulamHarrisGenSize ω (n + 1)) (gwPopulationLaw μ (n + 1))
      (gwTreeMeasure μ) :=
  hasLaw_ulamHarrisGenSize_gwPopulationLaw μ (n + 1)

/-- Fixed-point equation $q = \sum_{k \ge 0} p_k q^k$ for the offspring distribution $\mu$. -/
def gwFixedPointEq (μ : Measure ℕ) (q : ℝ) : Prop :=
  q = ∑' k : ℕ, μ.real {k} * q ^ k

/-- Definitional unfolding of `gwFixedPointEq`. -/
theorem gwFixedPointEq_def (μ : Measure ℕ) (q : ℝ) :
    gwFixedPointEq μ q ↔ q = ∑' k : ℕ, μ.real {k} * q ^ k := Iff.rfl

/-- Equivalence between `gwFixedPointEq μ q` and the PGF fixed-point equation
$G_\mu(q) = q$ for $|q| \le 1$. -/
@[simp]
theorem gwFixedPointEq_iff (μ : Measure ℕ) [IsFiniteMeasure μ] {q : ℝ} (hq : |q| ≤ 1) :
    gwFixedPointEq μ q ↔ TauCeti.Probability.pgf id μ q = q := by
  rw [gwFixedPointEq_def, TauCeti.Probability.pgf_eq_tsum μ hq, eq_comm]

/-- The extinction probability `ProbabilityTheory.gwExtinctionProb μ` is the least solution in
$[0, 1]$ of $q = \sum_{k \ge 0} p_k q^k$. -/
theorem gwExtinctionProb_isLeast_tsum (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsLeast { q ∈ Set.Icc (0 : ℝ) 1 | gwFixedPointEq μ q } (gwExtinctionProb μ) := by
  have hset : { q ∈ Set.Icc (0 : ℝ) 1 | gwFixedPointEq μ q } =
      { q ∈ Set.Icc (0 : ℝ) 1 | TauCeti.Probability.pgf id μ q = q } := by
    ext q
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hq ↦ ?_
    exact gwFixedPointEq_iff μ (abs_le.mpr ⟨by linarith [hq.1], hq.2⟩)
  rw [hset]
  exact isLeast_gwExtinctionProb μ

/-- Subcritical dichotomy: if $m < 1$, extinction occurs almost surely ($q = 1$). -/
theorem gwExtinctionProb_eq_one_of_subcritical (μ : Measure ℕ) [IsSubcriticalOffspring μ] :
    gwExtinctionProb μ = 1 :=
  gwExtinctionProb_eq_one_of_isSubcriticalOffspring μ

/-- Critical dichotomy: if $m = 1$ and $p_1 < 1$, extinction occurs almost surely ($q = 1$). -/
theorem gwExtinctionProb_eq_one_of_critical (μ : Measure ℕ) [IsCriticalOffspring μ]
    (h1 : μ.real {1} < 1) : gwExtinctionProb μ = 1 :=
  gwExtinctionProb_eq_one_of_isCriticalOffspring μ h1

/-- Sharpness witness for `gwExtinctionProb_eq_one_of_critical`: the degenerate unit law
$\delta_1$ has mean $1$ and $p_1 = 1$, giving $q = 0$. -/
theorem gwExtinctionProb_dirac_one_sharpness :
    gwExtinctionProb (Measure.dirac 1) = 0 :=
  gwExtinctionProb_dirac_one

/-- The Dirac unit mass $\delta_1$ on $\mathbb{N}$ is a critical offspring distribution
($m(\delta_1) = 1$). -/
theorem isCriticalOffspring_dirac_one : IsCriticalOffspring (Measure.dirac 1) :=
  ⟨inferInstance, by rw [offspringMean_dirac, Nat.cast_one]⟩

/-- Sharpness of the non-degeneracy hypothesis $\mu(\{1\}) < 1$ in
`gwExtinctionProb_eq_one_of_critical`: criticality alone does not force $q = 1$, witnessed by
$\delta_1$. -/
theorem not_forall_isCriticalOffspring_gwExtinctionProb_eq_one :
    ¬ ∀ μ : Measure ℕ, IsCriticalOffspring μ → gwExtinctionProb μ = 1 := by
  intro h
  have h0 : (0 : ℝ) = 1 := by
    rw [← gwExtinctionProb_dirac_one_sharpness]
    exact h (Measure.dirac 1) isCriticalOffspring_dirac_one
  exact zero_ne_one h0

/-- Supercritical dichotomy: if $m > 1$, extinction occurs with probability strictly less than
$1$ ($q < 1$). -/
theorem gwExtinctionProb_lt_one_of_supercritical (μ : Measure ℕ) [IsSupercriticalOffspring μ] :
    gwExtinctionProb μ < 1 :=
  gwExtinctionProb_lt_one_of_isSupercriticalOffspring μ

/-- Identification between `ProbabilityTheory.gwTreeWeight` and
`ProbabilityTheory.orderedTreeWeight` with node weights $b_k = \mu_{\mathbb{R}}(\{k\})$. -/
theorem gwTreeWeight_eq_orderedTreeWeight (μ : Measure ℕ) (V : Finset (List ℕ)) :
    gwTreeWeight μ V = orderedTreeWeight (fun k ↦ μ.real {k}) V := by
  rw [gwTreeWeight_apply, orderedTreeWeight_def]

/-- Exact singleton probability of a finite plane tree under `ProbabilityTheory.gwPlaneTreeMeasure`
equals its Galton–Watson tree weight. -/
theorem gwPlaneTreeMeasure_singleton_finite_eq_weight (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {t : PlaneTree} (ht : t.IsFinite) :
    (gwPlaneTreeMeasure μ).real {t} = gwTreeWeight μ (finitePlaneTreeEquiv ⟨t, ht⟩).1 :=
  gwPlaneTreeMeasure_real_singleton_of_isFinite μ ht

/-- Every infinite plane tree has zero point mass under `ProbabilityTheory.gwPlaneTreeMeasure`
whenever $\mu$ is not a Dirac mass. -/
theorem gwPlaneTreeMeasure_singleton_infinite_eq_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : ∀ j : ℕ, μ ≠ Measure.dirac j) {t : PlaneTree} (ht : t.IsInfinite) :
    gwPlaneTreeMeasure μ {t} = 0 :=
  gwPlaneTreeMeasure_singleton_eq_zero_of_ne_dirac μ hμ ht

/-- Probability of realizing a finite plane tree equals `ProbabilityTheory.gwExtinctionProb μ`. -/
theorem gwPlaneTreeMeasure_real_finitePlaneTreeSet (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (gwPlaneTreeMeasure μ).real finitePlaneTreeSet = gwExtinctionProb μ :=
  gwPlaneTreeMeasure_real_isFinite μ

/-- Probability of realizing an infinite plane tree equals `ProbabilityTheory.gwSurvivalProb μ`. -/
theorem gwPlaneTreeMeasure_real_infinitePlaneTreeSet (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (gwPlaneTreeMeasure μ).real infinitePlaneTreeSet = gwSurvivalProb μ :=
  gwPlaneTreeMeasure_real_isInfinite μ

end GaltonWatsonProcesses

end Papers.arxiv_2506_18370
