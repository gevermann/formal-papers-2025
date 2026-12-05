module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Mokhtari, "A Heuristic Alternating
   Direction Method of Multipliers Framework for Distributed and Centralized Tree-Constrained
   Optimization: Applications to Hop-Constrained Spanning Tree Multicommodity Flow Design",
   arXiv:2508.11078 (2026-03-08), https://arxiv.org/abs/2508.11078. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements, formulations, and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied. See
   Papers/arxiv_2508_11078/README.md.
-/

public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.Network.Branching
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
import TauCeti.Combinatorics.Graph.Simple

/-!
# Rooted Arborescences, Indicator Vectors, and MWRA Projection Equivalence

This module formalizes directed rooted arborescences, unique directed paths from the root,
arc-count invariants, binary indicator vectors in Euclidean space, the reduction of Minimum Weight
Rooted Arborescence (MWRA) linear optimization and Euclidean arborescence projection to
combinatorial minimization, and the bridge between arrow-set arborescences
(`TauCeti.IsRootedArborescence`) and finite-digraph rooted trees (`Digraph.IsRootedTree`).

## Main declarations

* `Papers.arxiv_2508_11078.isRootedArborescence_card_add_one`,
  `Papers.arxiv_2508_11078.isRootedArborescence_card_eq`,
  `Papers.arxiv_2508_11078.arrowWalk_eq_of_isRootedArborescence`,
  `Papers.arxiv_2508_11078.isPath_arrowWalk_of_isRootedArborescence`,
  `Papers.arxiv_2508_11078.existsUnique_arrowWalk_of_isRootedArborescence`:
  arc-count invariants (`|B| = |V| - 1`) and unique directed paths from the root in any
  `TauCeti.IsRootedArborescence r B`.
* `Papers.arxiv_2508_11078.arborescenceVec`, `Papers.arxiv_2508_11078.arborescenceVec_def`,
  `Papers.arxiv_2508_11078.arborescenceVec_apply`,
  `Papers.arxiv_2508_11078.arborescenceVec_apply_of_mem`,
  `Papers.arxiv_2508_11078.arborescenceVec_apply_of_notMem`,
  `Papers.arxiv_2508_11078.arborescenceVec_apply_eq_ite`,
  `Papers.arxiv_2508_11078.arborescenceVec_mem_Icc`,
  `Papers.arxiv_2508_11078.arborescenceVec_zero_or_one`,
  `Papers.arxiv_2508_11078.arborescenceIndicatorSet`,
  `Papers.arxiv_2508_11078.arborescenceIndicatorSet_def`,
  `Papers.arxiv_2508_11078.mem_arborescenceIndicatorSet_iff`,
  `Papers.arxiv_2508_11078.arborescenceVec_mem_arborescenceIndicatorSet`,
  `Papers.arxiv_2508_11078.arborescenceVec_injOn`,
  `Papers.arxiv_2508_11078.mem_Icc_of_mem_arborescenceIndicatorSet`,
  `Papers.arxiv_2508_11078.arborescenceIndicatorSet_finite`:
  indicator vectors of rooted arborescences in `EuclideanSpace ℝ E`, finiteness, and injectivity
  on subsets of `E`.
* `Papers.arxiv_2508_11078.sum_arborescenceVec_eq_card`,
  `Papers.arxiv_2508_11078.norm_sq_arborescenceVec_eq_card`,
  `Papers.arxiv_2508_11078.norm_sq_arborescenceVec_of_isRootedArborescence`,
  `Papers.arxiv_2508_11078.sum_arborescenceVec_of_isRootedArborescence`,
  `Papers.arxiv_2508_11078.norm_sq_eq_card_sub_one_of_mem_arborescenceIndicatorSet`,
  `Papers.arxiv_2508_11078.sum_eq_card_sub_one_of_mem_arborescenceIndicatorSet`:
  squared Euclidean norm and coordinate sum `|V| - 1` on rooted arborescence indicator vectors.
* `Papers.arxiv_2508_11078.arcWeightVec`, `Papers.arxiv_2508_11078.arcWeightVec_def`,
  `Papers.arxiv_2508_11078.arcWeightVec_apply`,
  `Papers.arxiv_2508_11078.inner_arborescenceVec_arcWeightVec_eq_sum`,
  `Papers.arxiv_2508_11078.isMinOn_inner_arborescenceIndicatorSet_iff`,
  `Papers.arxiv_2508_11078.isMinOn_inner_arcWeightVec_iff`,
  `Papers.arxiv_2508_11078.isMinOn_norm_sq_add_arborescenceIndicatorSet_iff`,
  `Papers.arxiv_2508_11078.isMinOn_norm_sq_sub_add_arborescenceIndicatorSet_iff`:
  equivalence between Euclidean linear/quadratic projection minimization over
  `arborescenceIndicatorSet E r` and combinatorial MWRA minimization.
* `Papers.arxiv_2508_11078.digraphArrowFamily`, `Papers.arxiv_2508_11078.digraphArcFinset`,
  `Papers.arxiv_2508_11078.mem_digraphArcFinset`,
  `Papers.arxiv_2508_11078.subset_digraphArcFinset`,
  `Papers.arxiv_2508_11078.card_digraphArcFinset`,
  `Papers.arxiv_2508_11078.subdigraphOfArrowSet`,
  `Papers.arxiv_2508_11078.subdigraphOfArrowSet_def`,
  `Papers.arxiv_2508_11078.subdigraphOfArrowSet_adj`,
  `Papers.arxiv_2508_11078.subdigraphOfArrowSet_le`,
  `Papers.arxiv_2508_11078.isRootedArborescence_digraph_iff_isRootedTree`,
  `Papers.arxiv_2508_11078.mem_arborescenceIndicatorSet_digraphArcFinset_iff`,
  `Papers.arxiv_2508_11078.exists_fin_three_arborescence_mwra_witness`:
  equivalence between `TauCeti.IsRootedArborescence r B` and
  `(subdigraphOfArrowSet D B).IsRootedTree ∧ (subdigraphOfArrowSet D B).IsSource r`, plus a
  nontrivial `Fin 3` witness.

## Source correspondence

Source file: `interacttfssample.tex` (`arXiv:2508.11078`):

* Section 1.1: binary indicator set `arborescenceIndicatorSet`,
  `[0, 1]^m` relaxation membership `arborescenceVec_mem_Icc`, and `{0, 1}` integrality
  `arborescenceVec_zero_or_one`.
* Section 2.1.2: unique directed paths
  `existsUnique_arrowWalk_of_isRootedArborescence`, arc-count invariant
  `isRootedArborescence_card_eq`, and MWRA minimization equivalences
  `isMinOn_inner_arborescenceIndicatorSet_iff`, `isMinOn_inner_arcWeightVec_iff`.
* Section 2.2: constant norm-squared
  identity `norm_sq_eq_card_sub_one_of_mem_arborescenceIndicatorSet` and quadratic-to-linear
  projection equivalences `isMinOn_norm_sq_add_arborescenceIndicatorSet_iff`,
  `isMinOn_norm_sq_sub_add_arborescenceIndicatorSet_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_11078

open scoped Graph InnerProductSpace

/-! ### Structural Invariants and Unique Directed Paths in Rooted Arborescences -/

section ArborescenceStructure

variable {V : Type*} {Q : V → V → Type*}

/-- In any rooted arborescence `B` on a finite vertex type `V`, the arc count plus one equals
`Fintype.card V`. -/
theorem isRootedArborescence_card_add_one [Fintype V] {r : V}
    {B : Finset (Σ u v, Q u v)} (hB : TauCeti.IsRootedArborescence r B) :
    B.card + 1 = Fintype.card V := by
  classical
  have hbr : TauCeti.IsBranching B :=
    ((TauCeti.isArborescence_iff B).mp ((TauCeti.isRootedArborescence_iff r B).mp hB).1).1
  rw [hbr.card_eq_card_headSet, hB.headSet_eq_erase,
    Finset.card_erase_add_one (Finset.mem_univ r), Finset.card_univ]

/-- In any rooted arborescence `B` on a finite vertex type `V`, the arc count equals
`Fintype.card V - 1`. -/
theorem isRootedArborescence_card_eq [Fintype V] {r : V}
    {B : Finset (Σ u v, Q u v)} (hB : TauCeti.IsRootedArborescence r B) :
    B.card = Fintype.card V - 1 := by
  have h := isRootedArborescence_card_add_one hB
  omega

/-- Any two directed walks from the root `r` to the same vertex `v` whose arrows lie in a rooted
arborescence `B` are equal. -/
theorem arrowWalk_eq_of_isRootedArborescence {r v : V}
    {B : Finset (Σ u v, Q u v)} (hB : TauCeti.IsRootedArborescence r B)
    {p q : TauCeti.ArrowWalk Q r v}
    (hp : ∀ a ∈ TauCeti.ArrowWalk.arrows p, a ∈ B)
    (hq : ∀ a ∈ TauCeti.ArrowWalk.arrows q, a ∈ B) : p = q := by
  obtain ⟨hArb, hRoot⟩ := (TauCeti.isRootedArborescence_iff r B).mp hB
  obtain ⟨hBr, -⟩ := (TauCeti.isArborescence_iff B).mp hArb
  obtain ⟨-, hDeg⟩ := (TauCeti.isBranching_iff B).mp hBr
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | @cons u _ q' e =>
      have heB : (⟨u, r, e⟩ : Σ x y, Q x y) ∈ B :=
        hq ⟨u, r, e⟩ (by simp [TauCeti.ArrowWalk.arrows_cons])
      exact (hRoot ⟨u, r, e⟩ heB rfl).elim
  | @cons u₁ w p' e₁ ih =>
    have he₁B : (⟨u₁, w, e₁⟩ : Σ x y, Q x y) ∈ B :=
      hp ⟨u₁, w, e₁⟩ (by simp [TauCeti.ArrowWalk.arrows_cons])
    have hp' : ∀ a ∈ TauCeti.ArrowWalk.arrows p', a ∈ B := fun a ha ↦
      hp a (by simp [TauCeti.ArrowWalk.arrows_cons, ha])
    cases q with
    | nil => exact (hRoot ⟨u₁, r, e₁⟩ he₁B rfl).elim
    | @cons u₂ _ q' e₂ =>
      have he₂B : (⟨u₂, w, e₂⟩ : Σ x y, Q x y) ∈ B :=
        hq ⟨u₂, w, e₂⟩ (by simp [TauCeti.ArrowWalk.arrows_cons])
      have hq' : ∀ a ∈ TauCeti.ArrowWalk.arrows q', a ∈ B := fun a ha ↦
        hq a (by simp [TauCeti.ArrowWalk.arrows_cons, ha])
      have heq : (⟨u₁, w, e₁⟩ : Σ x y, Q x y) = ⟨u₂, w, e₂⟩ :=
        hDeg w he₁B he₂B rfl rfl
      obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp heq
      obtain ⟨_, he'⟩ := Sigma.mk.inj_iff.mp (eq_of_heq he)
      obtain rfl := eq_of_heq he'
      rw [ih hp' hq']

/-- Every directed walk from the root `r` to `v` supported in a rooted arborescence `B` is a
simple directed path (`TauCeti.ArrowWalk.IsPath`). -/
theorem isPath_arrowWalk_of_isRootedArborescence {r v : V}
    {B : Finset (Σ u v, Q u v)} (hB : TauCeti.IsRootedArborescence r B)
    {p : TauCeti.ArrowWalk Q r v}
    (hp : ∀ a ∈ TauCeti.ArrowWalk.arrows p, a ∈ B) :
    TauCeti.ArrowWalk.IsPath p := by
  obtain ⟨p', hp', hsub⟩ := TauCeti.ArrowWalk.exists_isPath_arrows_subset p
  have hp'B : ∀ a ∈ TauCeti.ArrowWalk.arrows p', a ∈ B := fun a ha ↦ hp a (hsub ha)
  rw [arrowWalk_eq_of_isRootedArborescence hB hp hp'B]
  exact hp'

/-- In any rooted arborescence `B` rooted at `r`, every vertex `v` is reached from `r` by a
unique directed walk supported in `B`, and that walk is a simple directed path. -/
theorem existsUnique_arrowWalk_of_isRootedArborescence {r : V}
    {B : Finset (Σ u v, Q u v)} (hB : TauCeti.IsRootedArborescence r B) (v : V) :
    ∃! p : TauCeti.ArrowWalk Q r v,
      (∀ a ∈ TauCeti.ArrowWalk.arrows p, a ∈ B) ∧ TauCeti.ArrowWalk.IsPath p := by
  obtain ⟨p, hp⟩ := TauCeti.reachableWithout_def.mp (hB.reachable v)
  have hpB : ∀ a ∈ TauCeti.ArrowWalk.arrows p, a ∈ B := by
    intro a ha
    simpa using hp a ha
  exact ⟨p, ⟨hpB, isPath_arrowWalk_of_isRootedArborescence hB hpB⟩,
    fun q ⟨hqB, _⟩ ↦ arrowWalk_eq_of_isRootedArborescence hB hqB hpB⟩

end ArborescenceStructure

/-! ### Indicator Vectors and MWRA Linear Optimization Equivalence -/

section IndicatorAndMwra

variable {V : Type*} {Q : V → V → Type*}

/-- Binary indicator vector in `EuclideanSpace ℝ E` of an arrow subset `B` relative to an ambient
finite arc set `E`, taking value `1` on `a ∈ B` and `0` otherwise. -/
noncomputable def arborescenceVec (E B : Finset (Σ u v, Q u v)) : EuclideanSpace ℝ E :=
  WithLp.toLp 2 (fun a ↦ @ite ℝ (a.1 ∈ B) (Classical.propDecidable _) 1 0)

/-- Definitional unfolding of `arborescenceVec`. -/
theorem arborescenceVec_def (E B : Finset (Σ u v, Q u v)) :
    arborescenceVec E B =
      WithLp.toLp 2 (fun a ↦ @ite ℝ (a.1 ∈ B) (Classical.propDecidable _) 1 0) :=
  rfl

@[simp, grind =]
theorem arborescenceVec_apply (E B : Finset (Σ u v, Q u v)) (a : E) :
    arborescenceVec E B a = @ite ℝ (a.1 ∈ B) (Classical.propDecidable _) 1 0 :=
  rfl

/-- On an arc `a ∈ B`, `arborescenceVec E B a` equals `1`. -/
theorem arborescenceVec_apply_of_mem {E B : Finset (Σ u v, Q u v)} {a : E} (ha : a.1 ∈ B) :
    arborescenceVec E B a = 1 := by
  rw [arborescenceVec_apply, ite_eq_left ha]

/-- On an arc `a ∉ B`, `arborescenceVec E B a` equals `0`. -/
theorem arborescenceVec_apply_of_notMem {E B : Finset (Σ u v, Q u v)} {a : E} (ha : a.1 ∉ B) :
    arborescenceVec E B a = 0 := by
  rw [arborescenceVec_apply, ite_eq_right ha]

/-- Coordinate evaluation of `arborescenceVec E B` for any decidability instance on `a.1 ∈ B`. -/
theorem arborescenceVec_apply_eq_ite (E B : Finset (Σ u v, Q u v)) (a : E)
    [Decidable (a.1 ∈ B)] :
    arborescenceVec E B a = if a.1 ∈ B then (1 : ℝ) else 0 := by
  rw [arborescenceVec_apply]
  congr 1

/-- Every coordinate of `arborescenceVec E B` lies in `[0, 1]`. -/
theorem arborescenceVec_mem_Icc (E B : Finset (Σ u v, Q u v)) (a : E) :
    arborescenceVec E B a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [arborescenceVec_apply]
  split_ifs <;> simp

/-- Every coordinate of `arborescenceVec E B` is either `0` or `1`. -/
theorem arborescenceVec_zero_or_one (E B : Finset (Σ u v, Q u v)) (a : E) :
    arborescenceVec E B a = 0 ∨ arborescenceVec E B a = 1 := by
  rw [arborescenceVec_apply]
  split_ifs <;> simp

/-- The set of Euclidean indicator vectors of all arborescences in `E` rooted at `r`. -/
def arborescenceIndicatorSet (E : Finset (Σ u v, Q u v)) (r : V) :
    Set (EuclideanSpace ℝ E) :=
  { z | ∃ B ⊆ E, TauCeti.IsRootedArborescence r B ∧ z = arborescenceVec E B }

/-- Definitional unfolding of `arborescenceIndicatorSet`. -/
theorem arborescenceIndicatorSet_def (E : Finset (Σ u v, Q u v)) (r : V) :
    arborescenceIndicatorSet E r =
      { z | ∃ B ⊆ E, TauCeti.IsRootedArborescence r B ∧ z = arborescenceVec E B } :=
  rfl

@[simp, grind =]
theorem mem_arborescenceIndicatorSet_iff (E : Finset (Σ u v, Q u v)) (r : V)
    (z : EuclideanSpace ℝ E) :
    z ∈ arborescenceIndicatorSet E r ↔
      ∃ B ⊆ E, TauCeti.IsRootedArborescence r B ∧ z = arborescenceVec E B :=
  Iff.rfl

/-- The indicator vector of any arborescence `B ⊆ E` rooted at `r` belongs to
`arborescenceIndicatorSet E r`. -/
theorem arborescenceVec_mem_arborescenceIndicatorSet {E B : Finset (Σ u v, Q u v)} {r : V}
    (hBE : B ⊆ E) (hB : TauCeti.IsRootedArborescence r B) :
    arborescenceVec E B ∈ arborescenceIndicatorSet E r :=
  ⟨B, hBE, hB, rfl⟩

/-- The indicator map `arborescenceVec E` is injective on subsets of `E`. -/
theorem arborescenceVec_injOn (E : Finset (Σ u v, Q u v)) :
    Set.InjOn (arborescenceVec E) { B : Finset (Σ u v, Q u v) | B ⊆ E } := by
  intro B₁ hB₁ B₂ hB₂ heq
  ext a
  constructor
  · intro ha
    have hcoord := congrArg (fun z : EuclideanSpace ℝ E ↦ z ⟨a, hB₁ ha⟩) heq
    simp only [arborescenceVec_apply] at hcoord
    rw [ite_eq_left ha] at hcoord
    by_contra ha₂
    rw [ite_eq_right ha₂] at hcoord
    norm_num at hcoord
  · intro ha
    have hcoord := congrArg (fun z : EuclideanSpace ℝ E ↦ z ⟨a, hB₂ ha⟩) heq
    simp only [arborescenceVec_apply] at hcoord
    rw [ite_eq_left ha] at hcoord
    by_contra ha₁
    rw [ite_eq_right ha₁] at hcoord
    norm_num at hcoord

/-- Every indicator vector in `arborescenceIndicatorSet E r` has coordinates in `[0, 1]`. -/
theorem mem_Icc_of_mem_arborescenceIndicatorSet {E : Finset (Σ u v, Q u v)} {r : V}
    {z : EuclideanSpace ℝ E} (hz : z ∈ arborescenceIndicatorSet E r) (a : E) :
    z a ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨B, -, -, rfl⟩ := hz
  exact arborescenceVec_mem_Icc E B a

/-- `arborescenceIndicatorSet E r` is a finite subset of `EuclideanSpace ℝ E`. -/
theorem arborescenceIndicatorSet_finite (E : Finset (Σ u v, Q u v)) (r : V) :
    (arborescenceIndicatorSet E r).Finite := by
  classical
  have hsub : arborescenceIndicatorSet E r ⊆
      (E.powerset : Set (Finset (Σ u v, Q u v))).image (arborescenceVec E) := by
    rintro z ⟨B, hBE, -, rfl⟩
    exact ⟨B, Finset.mem_coe.mpr (Finset.mem_powerset.mpr hBE), rfl⟩
  exact (E.powerset.finite_toSet.image (arborescenceVec E)).subset hsub

/-- For any `B ⊆ E`, the sum of coordinates of `arborescenceVec E B` equals `B.card`. -/
theorem sum_arborescenceVec_eq_card {E B : Finset (Σ u v, Q u v)} (hBE : B ⊆ E) :
    ∑ a : E, arborescenceVec E B a = (B.card : ℝ) := by
  classical
  simp_rw [arborescenceVec_apply]
  rw [Finset.sum_coe_sort E (fun a ↦ @ite ℝ (a ∈ B) (Classical.propDecidable _) 1 0)]
  have hsum :
      ∑ a ∈ E, @ite ℝ (a ∈ B) (Classical.propDecidable _) 1 0 =
        ∑ a ∈ E, if a ∈ B then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
  rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hBE]

/-- For any `B ⊆ E`, the squared Euclidean norm of `arborescenceVec E B` equals `B.card`. -/
theorem norm_sq_arborescenceVec_eq_card {E B : Finset (Σ u v, Q u v)} (hBE : B ⊆ E) :
    ‖arborescenceVec E B‖ ^ 2 = (B.card : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsq : ∀ a : E, (arborescenceVec E B a) ^ 2 = arborescenceVec E B a := fun a ↦ by
    rcases arborescenceVec_zero_or_one E B a with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  simp_rw [hsq]
  exact sum_arborescenceVec_eq_card hBE

/-- The sum of coordinates of the indicator vector of a rooted arborescence `B ⊆ E` on a finite
vertex type `V` equals `(Fintype.card V : ℝ) - 1`. -/
theorem sum_arborescenceVec_of_isRootedArborescence [Fintype V]
    {E B : Finset (Σ u v, Q u v)} {r : V} (hBE : B ⊆ E)
    (hB : TauCeti.IsRootedArborescence r B) :
    ∑ a : E, arborescenceVec E B a = (Fintype.card V : ℝ) - 1 := by
  rw [sum_arborescenceVec_eq_card hBE]
  have hcard : (B.card : ℝ) + 1 = (Fintype.card V : ℝ) := by
    exact_mod_cast isRootedArborescence_card_add_one hB
  linarith

/-- The squared Euclidean norm of the indicator vector of a rooted arborescence `B ⊆ E` on a
finite vertex type `V` equals `(Fintype.card V : ℝ) - 1`. -/
theorem norm_sq_arborescenceVec_of_isRootedArborescence [Fintype V]
    {E B : Finset (Σ u v, Q u v)} {r : V} (hBE : B ⊆ E)
    (hB : TauCeti.IsRootedArborescence r B) :
    ‖arborescenceVec E B‖ ^ 2 = (Fintype.card V : ℝ) - 1 := by
  rw [norm_sq_arborescenceVec_eq_card hBE]
  have hcard : (B.card : ℝ) + 1 = (Fintype.card V : ℝ) := by
    exact_mod_cast isRootedArborescence_card_add_one hB
  linarith

/-- Every vector `z ∈ arborescenceIndicatorSet E r` has squared Euclidean norm
`(Fintype.card V : ℝ) - 1`. -/
theorem norm_sq_eq_card_sub_one_of_mem_arborescenceIndicatorSet [Fintype V]
    {E : Finset (Σ u v, Q u v)} {r : V} {z : EuclideanSpace ℝ E}
    (hz : z ∈ arborescenceIndicatorSet E r) :
    ‖z‖ ^ 2 = (Fintype.card V : ℝ) - 1 := by
  obtain ⟨B, hBE, hB, rfl⟩ := hz
  exact norm_sq_arborescenceVec_of_isRootedArborescence hBE hB

/-- Every vector `z ∈ arborescenceIndicatorSet E r` has coordinate sum
`(Fintype.card V : ℝ) - 1`. -/
theorem sum_eq_card_sub_one_of_mem_arborescenceIndicatorSet [Fintype V]
    {E : Finset (Σ u v, Q u v)} {r : V} {z : EuclideanSpace ℝ E}
    (hz : z ∈ arborescenceIndicatorSet E r) :
    ∑ a : E, z a = (Fintype.card V : ℝ) - 1 := by
  obtain ⟨B, hBE, hB, rfl⟩ := hz
  exact sum_arborescenceVec_of_isRootedArborescence hBE hB

/-- Euclidean arc-weight vector on `E` induced by an arc weight function
`w : (Σ u v, Q u v) → ℝ`. -/
noncomputable def arcWeightVec (E : Finset (Σ u v, Q u v)) (w : (Σ u v, Q u v) → ℝ) :
    EuclideanSpace ℝ E :=
  WithLp.toLp 2 (fun a ↦ w a.1)

/-- Definitional unfolding of `arcWeightVec`. -/
theorem arcWeightVec_def (E : Finset (Σ u v, Q u v)) (w : (Σ u v, Q u v) → ℝ) :
    arcWeightVec E w = WithLp.toLp 2 (fun a ↦ w a.1) :=
  rfl

@[simp, grind =]
theorem arcWeightVec_apply (E : Finset (Σ u v, Q u v)) (w : (Σ u v, Q u v) → ℝ) (a : E) :
    arcWeightVec E w a = w a.1 :=
  rfl

/-- For `B ⊆ E`, the inner product `⟪arborescenceVec E B, arcWeightVec E w⟫_ℝ` equals the
combinatorial arc-weight sum `∑ a ∈ B, w a`. -/
theorem inner_arborescenceVec_arcWeightVec_eq_sum {E B : Finset (Σ u v, Q u v)}
    (hBE : B ⊆ E) (w : (Σ u v, Q u v) → ℝ) :
    ⟪arborescenceVec E B, arcWeightVec E w⟫_ℝ = ∑ a ∈ B, w a := by
  classical
  rw [PiLp.inner_apply]
  simp_rw [RCLike.inner_apply, conj_trivial, arcWeightVec_apply, arborescenceVec_apply]
  have hterm : ∀ a : E,
      w a.1 * (@ite ℝ (a.1 ∈ B) (Classical.propDecidable _) 1 0) =
        @ite ℝ (a.1 ∈ B) (Classical.propDecidable _) (w a.1) 0 := fun a ↦ by
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_coe_sort E (fun a ↦ @ite ℝ (a ∈ B) (Classical.propDecidable _) (w a) 0)]
  have hsum :
      ∑ a ∈ E, @ite ℝ (a ∈ B) (Classical.propDecidable _) (w a) 0 =
        ∑ a ∈ E, if a ∈ B then w a else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
  rw [hsum, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hBE]

/-- Linear minimization of `z ↦ ⟪z, h⟫_ℝ` over `arborescenceIndicatorSet E r` at
`arborescenceVec E B` is equivalent to minimizing `⟪arborescenceVec E B', h⟫_ℝ` over all
arborescences `B' ⊆ E` rooted at `r`. -/
theorem isMinOn_inner_arborescenceIndicatorSet_iff
    {E B : Finset (Σ u v, Q u v)} {r : V} (h : EuclideanSpace ℝ E) :
    IsMinOn (fun z ↦ ⟪z, h⟫_ℝ) (arborescenceIndicatorSet E r) (arborescenceVec E B) ↔
      ∀ B' ⊆ E, TauCeti.IsRootedArborescence r B' →
        ⟪arborescenceVec E B, h⟫_ℝ ≤ ⟪arborescenceVec E B', h⟫_ℝ := by
  constructor
  · intro hmin B' hB'E hB'
    exact hmin ⟨B', hB'E, hB', rfl⟩
  · rintro hmin z ⟨B', hB'E, hB', rfl⟩
    exact hmin B' hB'E hB'

/-- Linear minimization of `z ↦ ⟪z, arcWeightVec E w⟫_ℝ` over `arborescenceIndicatorSet E r` at
`arborescenceVec E B` (for `B ⊆ E`) is equivalent to the Minimum Weight Rooted Arborescence
problem minimizing `∑ a ∈ B', w a` over all arborescences `B' ⊆ E` rooted at `r`. -/
theorem isMinOn_inner_arcWeightVec_iff
    {E B : Finset (Σ u v, Q u v)} {r : V} (hBE : B ⊆ E) (w : (Σ u v, Q u v) → ℝ) :
    IsMinOn (fun z ↦ ⟪z, arcWeightVec E w⟫_ℝ)
        (arborescenceIndicatorSet E r) (arborescenceVec E B) ↔
      ∀ B' ⊆ E, TauCeti.IsRootedArborescence r B' → ∑ a ∈ B, w a ≤ ∑ a ∈ B', w a := by
  rw [isMinOn_inner_arborescenceIndicatorSet_iff]
  refine forall₂_congr fun B' hB'E ↦ forall_congr' fun _ ↦ ?_
  rw [inner_arborescenceVec_arcWeightVec_eq_sum hBE w,
    inner_arborescenceVec_arcWeightVec_eq_sum hB'E w]

/-- On `arborescenceIndicatorSet E r` over a finite vertex type `V`, minimizing the squared
Euclidean distance `‖z + h‖ ^ 2` is equivalent to minimizing the linear inner product `⟪z, h⟫_ℝ`. -/
theorem isMinOn_norm_sq_add_arborescenceIndicatorSet_iff [Finite V]
    {E : Finset (Σ u v, Q u v)} {r : V} {z₀ : EuclideanSpace ℝ E}
    (hz₀ : z₀ ∈ arborescenceIndicatorSet E r) (h : EuclideanSpace ℝ E) :
    IsMinOn (fun z ↦ ‖z + h‖ ^ 2) (arborescenceIndicatorSet E r) z₀ ↔
      IsMinOn (fun z ↦ ⟪z, h⟫_ℝ) (arborescenceIndicatorSet E r) z₀ := by
  let _ : Fintype V := Fintype.ofFinite V
  have hnorm₀ := norm_sq_eq_card_sub_one_of_mem_arborescenceIndicatorSet hz₀
  refine ⟨fun hmin z hz ↦ ?_, fun hmin z hz ↦ ?_⟩
  · have hle : ‖z₀ + h‖ ^ 2 ≤ ‖z + h‖ ^ 2 := hmin hz
    have hnormz := norm_sq_eq_card_sub_one_of_mem_arborescenceIndicatorSet hz
    rw [norm_add_sq_real, norm_add_sq_real, hnorm₀, hnormz] at hle
    change ⟪z₀, h⟫_ℝ ≤ ⟪z, h⟫_ℝ
    linarith
  · have hle : ⟪z₀, h⟫_ℝ ≤ ⟪z, h⟫_ℝ := hmin hz
    have hnormz := norm_sq_eq_card_sub_one_of_mem_arborescenceIndicatorSet hz
    change ‖z₀ + h‖ ^ 2 ≤ ‖z + h‖ ^ 2
    rw [norm_add_sq_real, norm_add_sq_real, hnorm₀, hnormz]
    linarith

/-- On `arborescenceIndicatorSet E r` over a finite vertex type `V`, minimizing `‖z - w + μ‖ ^ 2`
at `arborescenceVec E B` (for `B ⊆ E` a rooted arborescence) is equivalent to minimizing
`⟪arborescenceVec E B', μ - w⟫_ℝ` over all arborescences `B' ⊆ E` rooted at `r`. -/
theorem isMinOn_norm_sq_sub_add_arborescenceIndicatorSet_iff [Finite V]
    {E B : Finset (Σ u v, Q u v)} {r : V} (hBE : B ⊆ E) (hB : TauCeti.IsRootedArborescence r B)
    (w μ : EuclideanSpace ℝ E) :
    IsMinOn (fun z ↦ ‖z - w + μ‖ ^ 2) (arborescenceIndicatorSet E r) (arborescenceVec E B) ↔
      ∀ B' ⊆ E, TauCeti.IsRootedArborescence r B' →
        ⟪arborescenceVec E B, μ - w⟫_ℝ ≤ ⟪arborescenceVec E B', μ - w⟫_ℝ := by
  have heq : (fun z : EuclideanSpace ℝ E ↦ ‖z - w + μ‖ ^ 2) = fun z ↦ ‖z + (μ - w)‖ ^ 2 := by
    ext z
    rw [sub_add_eq_add_sub, add_sub_assoc]
  rw [heq, isMinOn_norm_sq_add_arborescenceIndicatorSet_iff
      (arborescenceVec_mem_arborescenceIndicatorSet hBE hB),
    isMinOn_inner_arborescenceIndicatorSet_iff]

end IndicatorAndMwra

/-! ### Bridge to Finite Digraph Rooted Trees (`Digraph.IsRootedTree`) -/

section DigraphBridge

variable {V : Type*}

/-- The arrow family `u v ↦ PLift (D.Adj u v)` induced by a digraph `D : Digraph V`, matching
`Digraph.AdjHom`. -/
abbrev digraphArrowFamily (D : Digraph V) (u v : V) : Type := PLift (D.Adj u v)

/-- The finite set of all directed arcs of `D : Digraph V` on a finite vertex type `V` as elements
of `Σ u v, PLift (D.Adj u v)`. -/
noncomputable def digraphArcFinset [Fintype V] (D : Digraph V) :
    Finset (Σ u v, PLift (D.Adj u v)) :=
  (Set.finite_univ_iff.mpr
    (Finite.of_equiv {p : V × V // D.Adj p.1 p.2} (Digraph.sigmaAdjHomEquiv D).symm)).toFinset

@[simp]
theorem mem_digraphArcFinset [Fintype V] (D : Digraph V) (a : Σ u v, PLift (D.Adj u v)) :
    a ∈ digraphArcFinset D := by
  simp [digraphArcFinset]

/-- Every finite arrow subset `B : Finset (Σ u v, PLift (D.Adj u v))` is a subset of
`digraphArcFinset D`. -/
theorem subset_digraphArcFinset [Fintype V] (D : Digraph V)
    (B : Finset (Σ u v, PLift (D.Adj u v))) : B ⊆ digraphArcFinset D := fun a _ ↦
  mem_digraphArcFinset D a

/-- The cardinality of `digraphArcFinset D` equals `D.arcCount`. -/
theorem card_digraphArcFinset [Fintype V] (D : Digraph V) :
    (digraphArcFinset D).card = D.arcCount := by
  rw [Digraph.arcCount_eq_card_sigmaAdjHom, digraphArcFinset,
    ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, Set.ncard_univ]

/-- The spanning subdigraph of `D` formed by the arcs in `B : Finset (Σ u v, PLift (D.Adj u v))`.
-/
def subdigraphOfArrowSet (D : Digraph V) (B : Finset (Σ u v, PLift (D.Adj u v))) :
    Digraph V where
  Adj u v := ∃ e : PLift (D.Adj u v), ⟨u, v, e⟩ ∈ B

/-- Definitional unfolding of `subdigraphOfArrowSet`. -/
theorem subdigraphOfArrowSet_def (D : Digraph V) (B : Finset (Σ u v, PLift (D.Adj u v))) :
    subdigraphOfArrowSet D B = ⟨fun u v ↦ ∃ e : PLift (D.Adj u v), ⟨u, v, e⟩ ∈ B⟩ :=
  rfl

@[simp, grind =]
theorem subdigraphOfArrowSet_adj (D : Digraph V) (B : Finset (Σ u v, PLift (D.Adj u v)))
    (u v : V) :
    (subdigraphOfArrowSet D B).Adj u v ↔ ∃ e : PLift (D.Adj u v), ⟨u, v, e⟩ ∈ B :=
  Iff.rfl

/-- `subdigraphOfArrowSet D B` is a spanning subdigraph of `D`. -/
theorem subdigraphOfArrowSet_le (D : Digraph V) (B : Finset (Σ u v, PLift (D.Adj u v))) :
    subdigraphOfArrowSet D B ≤ D := fun _ _ ⟨e, _⟩ ↦ e.down

private def underlyingToSimpleGraphIso (D : Digraph V)
    (B : Finset (Σ u v, PLift (D.Adj u v))) :
    (TauCeti.underlyingMultigraph B).toSimpleGraph ≃g
      (subdigraphOfArrowSet D B).toSimpleGraphInclusive where
  toFun v := v.1
  invFun v := ⟨v, (TauCeti.underlyingMultigraph_vertexSet B).symm ▸ Set.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro u v
    simp only [Graph.toSimpleGraph_adj, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      Subtype.ext_iff, ne_eq]
    refine and_congr_right fun _ ↦ ?_
    simp only [Graph.Adj, TauCeti.underlyingMultigraph_isLink, subdigraphOfArrowSet_adj]
    constructor
    · rintro (⟨e, heB⟩ | ⟨e, heB⟩)
      · exact ⟨⟨u.1, v.1, e⟩, heB, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨v.1, u.1, e⟩, heB, .inr ⟨rfl, rfl⟩⟩
    · rintro ⟨⟨ua, va, ea⟩, haB, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · dsimp at h1 h2; subst h1 h2; exact .inl ⟨ea, haB⟩
      · dsimp at h1 h2; subst h1 h2; exact .inr ⟨ea, haB⟩

private theorem connected_underlyingMultigraph_iff (D : Digraph V)
    (B : Finset (Σ u v, PLift (D.Adj u v))) (r : V) :
    (TauCeti.underlyingMultigraph B).Connected ↔
      (subdigraphOfArrowSet D B).toSimpleGraphInclusive.Connected := by
  let eG := underlyingToSimpleGraphIso D B
  rw [Graph.connected_iff_forall_reachable, SimpleGraph.connected_iff]
  constructor
  · rintro ⟨-, hreach⟩
    refine ⟨fun u v ↦ ?_, ⟨r⟩⟩
    have hu : u ∈ V(TauCeti.underlyingMultigraph B) :=
      (TauCeti.underlyingMultigraph_vertexSet B).symm ▸ Set.mem_univ u
    have hv : v ∈ V(TauCeti.underlyingMultigraph B) :=
      (TauCeti.underlyingMultigraph_vertexSet B).symm ▸ Set.mem_univ v
    have hr := (Graph.toSimpleGraph_reachable_iff (G := TauCeti.underlyingMultigraph B)
      (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)).mpr (hreach hu hv)
    exact (eG.reachable_iff (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)).mpr hr
  · rintro ⟨hpre, -⟩
    refine ⟨⟨r, (TauCeti.underlyingMultigraph_vertexSet B).symm ▸ Set.mem_univ r⟩,
      fun u v hu hv ↦ ?_⟩
    have hr : (TauCeti.underlyingMultigraph B).toSimpleGraph.Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
      (eG.reachable_iff (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)).mp (hpre u v)
    exact (Graph.toSimpleGraph_reachable_iff (G := TauCeti.underlyingMultigraph B)).mp hr

/-- An arrow subset `B` of a digraph `D` is a rooted arborescence at `r` if and only if
`subdigraphOfArrowSet D B` is a `Digraph.IsRootedTree` with source `r`. -/
theorem isRootedArborescence_digraph_iff_isRootedTree (D : Digraph V)
    (B : Finset (Σ u v, PLift (D.Adj u v))) (r : V) :
    TauCeti.IsRootedArborescence r B ↔
      (subdigraphOfArrowSet D B).IsRootedTree ∧ (subdigraphOfArrowSet D B).IsSource r := by
  let M := TauCeti.underlyingMultigraph B
  let H := subdigraphOfArrowSet D B
  let eG := underlyingToSimpleGraphIso D B
  rw [TauCeti.isRootedArborescence_iff, TauCeti.isArborescence_iff, TauCeti.isBranching_iff,
    Digraph.isRootedTree_iff, Digraph.isOrientedTree_iff, SimpleGraph.isTree_iff]
  constructor
  · rintro ⟨⟨⟨hF, hdeg⟩, hconn⟩, hroot⟩
    have hH_src : H.IsSource r := fun u ⟨e, heB⟩ ↦ hroot ⟨u, r, e⟩ heB rfl
    have hH_sub : ∀ v : V, (H.inNeighborSet v).Subsingleton := by
      intro v u₁ hu₁ u₂ hu₂
      obtain ⟨e₁, he₁⟩ := hu₁
      obtain ⟨e₂, he₂⟩ := hu₂
      have heq : (⟨u₁, v, e₁⟩ : Σ x y, PLift (D.Adj x y)) = ⟨u₂, v, e₂⟩ :=
        hdeg v he₁ he₂ rfl rfl
      exact (Sigma.mk.inj_iff.mp heq).1
    have hH_ori : H.IsOriented := by
      rintro u v ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
      have huv : u ≠ v := fun h ↦ by
        subst h
        exact hF.loopless.not_isLoopAt ⟨u, u, e₁⟩ u
          ((TauCeti.underlyingMultigraph_isLink B ⟨u, u, e₁⟩ u u).mpr ⟨he₁, .inl ⟨rfl, rfl⟩⟩)
      have hne : (⟨u, v, e₁⟩ : Σ x y, PLift (D.Adj x y)) ≠ ⟨v, u, e₂⟩ :=
        fun h ↦ huv (Sigma.mk.inj_iff.mp h).1
      have hl₁ : M.IsLink ⟨u, v, e₁⟩ u v :=
        (TauCeti.underlyingMultigraph_isLink B ⟨u, v, e₁⟩ u v).mpr ⟨he₁, .inl ⟨rfl, rfl⟩⟩
      have hl₂ : M.IsLink ⟨v, u, e₂⟩ u v :=
        (TauCeti.underlyingMultigraph_isLink B ⟨v, u, e₂⟩ u v).mpr ⟨he₂, .inr ⟨rfl, rfl⟩⟩
      exact hne (hF.eq_of_isLink hl₂ hl₁)
    have hG_conn : H.toSimpleGraphInclusive.Connected :=
      (connected_underlyingMultigraph_iff D B r).mp hconn
    have hG_acyc : H.toSimpleGraphInclusive.IsAcyclic := by
      let _ : M.Simple := hF.simple
      have hof : (Graph.ofSimpleGraph M.toSimpleGraph).IsForest :=
        (Graph.ofSimpleGraphToSimpleGraphIso M).isForest_iff.mp hF
      exact eG.isAcyclic_iff.mp (Graph.isForest_ofSimpleGraph_iff.mp hof)
    exact ⟨⟨⟨hH_ori, hG_conn, hG_acyc⟩, hH_sub⟩, hH_src⟩
  · rintro ⟨⟨⟨hH_ori, hG_conn, hG_acyc⟩, hH_sub⟩, hH_src⟩
    have hroot : ∀ a ∈ B, a.2.1 ≠ r := fun a haB har ↦ by
      rcases a with ⟨u, v, e⟩
      dsimp at har
      subst har
      exact hH_src u ⟨e, haB⟩
    have hdeg : ∀ v : V, ∀ ⦃a b : Σ x y, PLift (D.Adj x y)⦄,
        a ∈ B → b ∈ B → a.2.1 = v → b.2.1 = v → a = b := by
      intro v a b haB hbB hav hbv
      rcases a with ⟨u₁, v₁, e₁⟩
      rcases b with ⟨u₂, v₂, e₂⟩
      dsimp at hav hbv
      subst hav; subst hbv
      have hu : u₁ = u₂ := hH_sub _ ⟨e₁, haB⟩ ⟨e₂, hbB⟩
      subst hu
      obtain rfl : e₁ = e₂ := Subsingleton.elim e₁ e₂
      rfl
    have hM_simple : M.Simple :=
      { not_isLoopAt := fun a v hloop ↦ by
          rcases a with ⟨ua, va, ea⟩
          obtain ⟨haB, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ :=
            (TauCeti.underlyingMultigraph_isLink B ⟨ua, va, ea⟩ v v).mp hloop <;>
          · dsimp at h1 h2; subst h1 h2
            exact hH_ori.isLoopless _ ⟨ea, haB⟩
        eq_of_isLink := fun a b x y ha hb ↦ by
          rcases a with ⟨ua, va, ea⟩
          rcases b with ⟨ub, vb, eb⟩
          obtain ⟨haB, ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩⟩ :=
            (TauCeti.underlyingMultigraph_isLink B ⟨ua, va, ea⟩ x y).mp ha <;>
            obtain ⟨hbB, ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩⟩ :=
              (TauCeti.underlyingMultigraph_isLink B ⟨ub, vb, eb⟩ x y).mp hb <;>
            dsimp at ha1 ha2 hb1 hb2 <;> subst ha1 ha2 hb1 hb2
          · obtain rfl : ea = eb := Subsingleton.elim ea eb; rfl
          · exact (hH_ori ⟨ea, haB⟩ ⟨eb, hbB⟩).elim
          · exact (hH_ori ⟨eb, hbB⟩ ⟨ea, haB⟩).elim
          · obtain rfl : ea = eb := Subsingleton.elim ea eb; rfl }
    have hF : M.IsForest := by
      have hM_acyc : M.toSimpleGraph.IsAcyclic := eG.isAcyclic_iff.mpr hG_acyc
      have hof : (Graph.ofSimpleGraph M.toSimpleGraph).IsForest :=
        Graph.isForest_ofSimpleGraph_iff.mpr hM_acyc
      exact (Graph.ofSimpleGraphToSimpleGraphIso M).isForest_iff.mpr hof
    have hconn : M.Connected := (connected_underlyingMultigraph_iff D B r).mpr hG_conn
    exact ⟨⟨⟨hF, hdeg⟩, hconn⟩, hroot⟩

/-- On a finite vertex type `V`, membership in `arborescenceIndicatorSet (digraphArcFinset D) r`
is equivalent to being the indicator vector of a `Digraph.IsRootedTree` subdigraph of `D` with
source `r`. -/
theorem mem_arborescenceIndicatorSet_digraphArcFinset_iff [Fintype V] (D : Digraph V) (r : V)
    (z : EuclideanSpace ℝ (digraphArcFinset D)) :
    z ∈ arborescenceIndicatorSet (digraphArcFinset D) r ↔
      ∃ B : Finset (Σ u v, PLift (D.Adj u v)),
        (subdigraphOfArrowSet D B).IsRootedTree ∧ (subdigraphOfArrowSet D B).IsSource r ∧
          z = arborescenceVec (digraphArcFinset D) B := by
  rw [mem_arborescenceIndicatorSet_iff]
  constructor
  · rintro ⟨B, -, hB, rfl⟩
    obtain ⟨htree, hsrc⟩ := (isRootedArborescence_digraph_iff_isRootedTree D B r).mp hB
    exact ⟨B, htree, hsrc, rfl⟩
  · rintro ⟨B, htree, hsrc, rfl⟩
    exact ⟨B, subset_digraphArcFinset D B,
      (isRootedArborescence_digraph_iff_isRootedTree D B r).mpr ⟨htree, hsrc⟩, rfl⟩

end DigraphBridge

/-! ### Nontrivial `Fin 3` Positive and Negative Witness -/

section Witness

private def witnessDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

private def witnessWeight : (Σ u v, PLift (witnessDigraph.Adj u v)) → ℝ
  | ⟨0, 1, _⟩ => 1
  | ⟨0, 2, _⟩ => 2
  | ⟨1, 2, _⟩ => 4
  | ⟨2, 1, _⟩ => 5
  | _ => 0

/-- Nontrivial `Fin 3` witness exhibiting a directed graph with antiparallel arcs, a rooted
arborescence `B₁` realizing the unique MWRA minimum weight `3`, a suboptimal rooted arborescence
`B₂`, and a non-arborescence 2-arc subset `B_bad`. -/
theorem exists_fin_three_arborescence_mwra_witness :
    ∃ (D : Digraph (Fin 3)) (w : (Σ u v, PLift (D.Adj u v)) → ℝ)
      (B₁ B₂ B_bad : Finset (Σ u v, PLift (D.Adj u v))),
      D.Adj 1 2 ∧ D.Adj 2 1 ∧
      B₁.card = 2 ∧ B₂.card = 2 ∧ B_bad.card = 2 ∧
      TauCeti.IsRootedArborescence (0 : Fin 3) B₁ ∧
      (subdigraphOfArrowSet D B₁).IsRootedTree ∧
      (subdigraphOfArrowSet D B₁).IsSource (0 : Fin 3) ∧
      TauCeti.IsRootedArborescence (0 : Fin 3) B₂ ∧
      ¬ TauCeti.IsRootedArborescence (0 : Fin 3) B_bad ∧
      IsMinOn (fun z ↦ ⟪z, arcWeightVec (digraphArcFinset D) w⟫_ℝ)
        (arborescenceIndicatorSet (digraphArcFinset D) (0 : Fin 3))
        (arborescenceVec (digraphArcFinset D) B₁) ∧
      ∑ a ∈ B₁, w a < ∑ a ∈ B₂, w a := by
  classical
  let a01 : Σ u v, PLift (witnessDigraph.Adj u v) := ⟨0, 1, ⟨Or.inl ⟨rfl, rfl⟩⟩⟩
  let a02 : Σ u v, PLift (witnessDigraph.Adj u v) := ⟨0, 2, ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
  let a12 : Σ u v, PLift (witnessDigraph.Adj u v) :=
    ⟨1, 2, ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
  let a21 : Σ u v, PLift (witnessDigraph.Adj u v) :=
    ⟨2, 1, ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩⟩
  let B₁ : Finset (Σ u v, PLift (witnessDigraph.Adj u v)) := {a01, a02}
  let B₂ : Finset (Σ u v, PLift (witnessDigraph.Adj u v)) := {a01, a12}
  let B_bad : Finset (Σ u v, PLift (witnessDigraph.Adj u v)) := {a01, a21}
  have h01_02 : a01 ≠ a02 := fun h ↦
    absurd (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).1 (by decide)
  have h01_12 : a01 ≠ a12 := fun h ↦ absurd (Sigma.mk.inj_iff.mp h).1 (by decide)
  have h01_21 : a01 ≠ a21 := fun h ↦ absurd (Sigma.mk.inj_iff.mp h).1 (by decide)
  have harb₁ : TauCeti.IsRootedArborescence (0 : Fin 3) B₁ := by
    rw [TauCeti.isRootedArborescence_iff_inDegree_and_reachable]
    refine ⟨by simp [TauCeti.ArrowSubgraph.inDegree_def, TauCeti.ArrowSubgraph.inArcs_def,
        B₁, a01, a02], fun v hv ↦ ?_, fun v ↦ ?_⟩
    · fin_cases v
      · exact (hv rfl).elim
      · simp [TauCeti.ArrowSubgraph.inDegree_def, TauCeti.ArrowSubgraph.inArcs_def,
          B₁, a01, a02, Finset.filter_insert, Finset.filter_singleton]
      · simp [TauCeti.ArrowSubgraph.inDegree_def, TauCeti.ArrowSubgraph.inArcs_def,
          B₁, a01, a02, Finset.filter_insert, Finset.filter_singleton]
    · fin_cases v
      · exact TauCeti.ReachableWithout.refl _ 0
      · exact (TauCeti.ReachableWithout.refl _ 0).tail a01.2.2 (by simp [B₁, a01])
      · exact (TauCeti.ReachableWithout.refl _ 0).tail a02.2.2 (by simp [B₁, a02])
  have harb₂ : TauCeti.IsRootedArborescence (0 : Fin 3) B₂ := by
    rw [TauCeti.isRootedArborescence_iff_inDegree_and_reachable]
    refine ⟨by simp [TauCeti.ArrowSubgraph.inDegree_def, TauCeti.ArrowSubgraph.inArcs_def,
        B₂, a01, a12], fun v hv ↦ ?_, fun v ↦ ?_⟩
    · fin_cases v
      · exact (hv rfl).elim
      · simp [TauCeti.ArrowSubgraph.inDegree_def, TauCeti.ArrowSubgraph.inArcs_def,
          B₂, a01, a12, Finset.filter_insert, Finset.filter_singleton]
      · simp [TauCeti.ArrowSubgraph.inDegree_def, TauCeti.ArrowSubgraph.inArcs_def,
          B₂, a01, a12, Finset.filter_insert, Finset.filter_singleton]
    · have h01 : TauCeti.DirectedReachable B₂ (0 : Fin 3) 1 :=
        (TauCeti.ReachableWithout.refl _ 0).tail a01.2.2 (by simp [B₂, a01])
      fin_cases v
      · exact TauCeti.ReachableWithout.refl _ 0
      · exact h01
      · exact h01.tail a12.2.2 (by simp [B₂, a12])
  have hbad : ¬ TauCeti.IsRootedArborescence (0 : Fin 3) B_bad := fun h ↦ by
    have hbr := ((TauCeti.isArborescence_iff B_bad).mp
      ((TauCeti.isRootedArborescence_iff (0 : Fin 3) B_bad).mp h).1).1
    exact h01_21 (((TauCeti.isBranching_iff B_bad).mp hbr).2 1
      (by simp [B_bad]) (by simp [B_bad]) rfl rfl)
  obtain ⟨htree₁, hsrc₁⟩ :=
    (isRootedArborescence_digraph_iff_isRootedTree witnessDigraph B₁ 0).mp harb₁
  have hmin :
      IsMinOn (fun z ↦ ⟪z, arcWeightVec (digraphArcFinset witnessDigraph) witnessWeight⟫_ℝ)
        (arborescenceIndicatorSet (digraphArcFinset witnessDigraph) (0 : Fin 3))
        (arborescenceVec (digraphArcFinset witnessDigraph) B₁) := by
    rw [isMinOn_inner_arcWeightVec_iff (subset_digraphArcFinset witnessDigraph B₁)]
    intro B' _ hB'
    have hsum₁ : ∑ a ∈ B₁, witnessWeight a = 3 := by
      rw [Finset.sum_pair h01_02]
      norm_num [witnessWeight, a01, a02]
    have h1 : (1 : Fin 3) ∈ TauCeti.headSet B' := hB'.mem_headSet_of_ne (by decide)
    have h2 : (2 : Fin 3) ∈ TauCeti.headSet B' := hB'.mem_headSet_of_ne (by decide)
    obtain ⟨b₁, hb₁B', hb₁v⟩ := TauCeti.mem_headSet.mp h1
    obtain ⟨b₂, hb₂B', hb₂v⟩ := TauCeti.mem_headSet.mp h2
    have hb₁₂ : b₁ ≠ b₂ := fun heq ↦ by
      have h12 : (1 : Fin 3) = 2 := hb₁v.symm.trans ((congrArg (fun c ↦ c.2.1) heq).trans hb₂v)
      exact absurd h12 (by decide)
    have hB'card : B'.card = 2 := isRootedArborescence_card_eq hB'
    have hB'eq : B' = {b₁, b₂} := by
      refine (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hb₁B', Finset.singleton_subset_iff.mpr hb₂B'⟩) ?_).symm
      rw [Finset.card_pair hb₁₂, hB'card]
    have hwb₁ : 1 ≤ witnessWeight b₁ := by
      rcases b₁ with ⟨u, v, ⟨hadj⟩⟩
      dsimp at hb₁v; subst hb₁v
      rcases hadj with ⟨rfl, _⟩ | ⟨_, h2'⟩ | ⟨_, h2'⟩ | ⟨rfl, _⟩
      · norm_num [witnessWeight]
      · exact absurd h2' (by decide)
      · exact absurd h2' (by decide)
      · norm_num [witnessWeight]
    have hwb₂ : 2 ≤ witnessWeight b₂ := by
      rcases b₂ with ⟨u, v, ⟨hadj⟩⟩
      dsimp at hb₂v; subst hb₂v
      rcases hadj with ⟨_, h2'⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h2'⟩
      · exact absurd h2' (by decide)
      · norm_num [witnessWeight]
      · norm_num [witnessWeight]
      · exact absurd h2' (by decide)
    rw [hsum₁, hB'eq, Finset.sum_pair hb₁₂]
    linarith
  refine ⟨witnessDigraph, witnessWeight, B₁, B₂, B_bad,
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
    Finset.card_pair h01_02, Finset.card_pair h01_12, Finset.card_pair h01_21,
    harb₁, htree₁, hsrc₁, harb₂, hbad, hmin, ?_⟩
  rw [Finset.sum_pair h01_02, Finset.sum_pair h01_12]
  norm_num [witnessWeight, a01, a02, a12]

end Witness

end Papers.arxiv_2508_11078
