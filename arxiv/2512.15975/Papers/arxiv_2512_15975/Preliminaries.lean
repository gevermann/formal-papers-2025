module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 11", arXiv:2512.15975, https://arxiv.org/abs/2512.15975v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DigitalTopology.Basic
public import PaperLib.Topology.Homeomorph.Conjugacy
public import PaperLib.Topology.MetricSpace.SeparatedSet
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card

/-!
# Preliminaries on Digital Topology, Digital Metric Spaces, and the Fixed Point Property

This module formalizes Section 2 (Preliminaries) and the $c_u$-adjacency critique in Subsection 3.1
of Laurence Boxer, *"Remarks on Fixed Point Assertions in Digital Topology, 11"*
(`arXiv:2512.15975v1`), under standard Lean axioms.

## Main declarations

- **Subsection 2.1**: `cuAdj_iff_coords`, `cuDigitalImage_adj_iff_coords`,
  `cuAdj_two_two_not_cuAdj_two_one`, `exists_nonadjacent_satisfying_dinesh_cu_clause`,
  `IsKappaPath`, `IsKappaPath.symm`, `IsKappaPath.toWalk`, `exists_isKappaPath_of_walk`,
  `exists_isKappaPath_iff_exists_walk_length`, `reachable_iff_exists_isKappaPath`,
  `IsKappaConnected`, `isKappaConnected_iff_preconnected`, `isKappaConnected_univ_iff_connected`,
  `kappaComponent`, `isKappaConnected_kappaComponent`, `subset_kappaComponent_of_isKappaConnected`,
  `maximal_isKappaConnected_kappaComponent`, `IsKappaContinuous`,
  `isKappaContinuous_iff_isDigitalContinuous`, `isKappaContinuous_iff_adjOrEq`,
  `IsImageContinuous`.
- **Subsection 2.2**: `DigitalMetricSpace`, `DigitalMetricSpace.toDigitalImage`,
  `DigitalMetricSpace.ofDigitalImage`, `intLpDist`, `one_le_intLpDist_of_ne`, `intToPiLp`,
  `dist_intToPiLp_eq_intLpDist`, `lpDigitalMetricSpace`, `manhattanDigitalMetricSpace`,
  `euclideanDigitalMetricSpace`, `not_intLpDist_triangle_half_dim_two`, `shortestPathMetricSpace`,
  `shortestPathDist_eq_sInf_isKappaPath`, `shortestPathDigitalMetricSpace`, `IsUniformlyDiscrete`,
  `isUniformlyDiscrete_iff_isUniformlySeparated_univ`, `isUniformlyDiscrete_of_finite`,
  `isUniformlyDiscrete_lpDigitalMetricSpace`, `isUniformlyDiscrete_shortestPathDigitalMetricSpace`,
  `nonnegIntRaySet`, `nonUniformlyDiscreteRay`, `nonUniformlyDiscreteRay_connected`,
  `not_isUniformlyDiscrete_nonUniformlyDiscreteRay`, `IsEventuallyConstant`,
  `IsUniformlyDiscrete.isEventuallyConstant_of_cauchySeq`, `IsUniformlyDiscrete.completeSpace`.
- **Subsection 2.3**: `HasDigitalFixedPointProperty`, `HasImageFixedPointProperty`,
  `hasDigitalFixedPointProperty_iff_nonempty_and_subsingleton`,
  `hasDigitalFixedPointProperty_iff_encard_eq_one`, `hasImageFixedPointProperty_iff_encard_eq_one`,
  `IsUniformlyDiscrete.hasFixedPointProperty_iff_encard_eq_one`.

## Source correspondence

- Subsection 2.1 and Subsection 3.1: `cuAdj_iff_coords`,
  `cuDigitalImage_adj_iff_coords`, `cuAdj_two_two_not_cuAdj_two_one`,
  `exists_nonadjacent_satisfying_dinesh_cu_clause`, `IsKappaPath`, `isKappaPath_def`,
  `isKappaPath_iff`, `IsKappaPath.zero_iff`, `IsKappaPath.eq_of_zero`, `IsKappaPath.symm`,
  `IsKappaPath.toWalk`, `IsKappaPath.length_toWalk`, `length_toWalk`, `exists_isKappaPath_of_walk`,
  `exists_isKappaPath_iff_exists_walk_length`, `reachable_iff_exists_isKappaPath`,
  `IsKappaConnected`, `isKappaConnected_def`, `isKappaConnected_iff`,
  `isKappaConnected_iff_preconnected`, `isKappaConnected_univ_iff_connected`, `kappaComponent`,
  `kappaComponent_def`, `mem_kappaComponent_iff`, `self_mem_kappaComponent`,
  `kappaComponent_eq_connectedComponent_supp`, `isKappaConnected_kappaComponent`,
  `subset_kappaComponent_of_isKappaConnected`, `maximal_isKappaConnected_kappaComponent`,
  `IsKappaContinuous`, `isKappaContinuous_def`, `isKappaContinuous_iff`,
  `isKappaContinuous_iff_isDigitalContinuous`, `isKappaContinuous_iff_adjOrEq`,
  `IsKappaContinuous.adjOrEq`, `IsKappaContinuous.adjOrEq_of_adjOrEq`, `isKappaContinuous_id`,
  `IsKappaContinuous.comp`, `isKappaContinuous_const`, `IsImageContinuous`, `isImageContinuous_def`,
  `isImageContinuous_iff`, `isImageContinuous_iff_adjOrEq`, `isImageContinuous_id`,
  `IsImageContinuous.comp`, `isImageContinuous_const`.
- Subsection 2.2:
  `DigitalMetricSpace`, `DigitalMetricSpace.Carrier`, `instCoeSortDigitalMetricSpace`,
  `instMetricSpaceDigitalMetricSpace`, `instNonemptyDigitalMetricSpace`,
  `DigitalMetricSpace.toDigitalImage`, `DigitalMetricSpace.toDigitalImage_def`,
  `DigitalMetricSpace.toDigitalImage_carrier`, `DigitalMetricSpace.toDigitalImage_adj`,
  `DigitalMetricSpace.ofDigitalImage`, `DigitalMetricSpace.ofDigitalImage_def`,
  `DigitalMetricSpace.ofDigitalImage_carrier`, `DigitalMetricSpace.ofDigitalImage_adj`,
  `DigitalMetricSpace.ofDigitalImage_toDigitalImage`, `intLpDist`, `intLpDist_def`,
  `intLpDist_nonneg`, `intLpDist_self`, `intLpDist_comm`, `one_le_intLpDist_of_ne`, `intToPiLp`,
  `intToPiLp_def`, `intToPiLp_apply`, `intToPiLp_injective`, `dist_intToPiLp_eq_intLpDist`,
  `lpDigitalMetricSpace`, `lpDigitalMetricSpace_def`, `lpDigitalMetricSpace_carrier`,
  `lpDigitalMetricSpace_adj`, `lpDigitalMetricSpace_dist_eq_piLp`, `lpDigitalMetricSpace_dist`,
  `manhattanDigitalMetricSpace`, `manhattanDigitalMetricSpace_def`,
  `manhattanDigitalMetricSpace_carrier`, `manhattanDigitalMetricSpace_adj`,
  `manhattanDigitalMetricSpace_dist`, `euclideanDigitalMetricSpace`,
  `euclideanDigitalMetricSpace_def`, `euclideanDigitalMetricSpace_carrier`,
  `euclideanDigitalMetricSpace_adj`, `euclideanDigitalMetricSpace_dist`,
  `intLpDist_half_dim_two_eval`, `not_intLpDist_triangle_half_dim_two`, `shortestPathMetricSpace`,
  `shortestPathMetricSpace_dist`, `shortestPathDist_eq_sInf_isKappaPath`,
  `isLeast_isKappaPath_dist`, `shortestPathDigitalMetricSpace`,
  `shortestPathDigitalMetricSpace_def`, `shortestPathDigitalMetricSpace_carrier`,
  `shortestPathDigitalMetricSpace_adj`, `shortestPathDigitalMetricSpace_dist`,
  `IsUniformlyDiscrete`, `isUniformlyDiscrete_def`, `isUniformlyDiscrete_iff`,
  `isUniformlyDiscrete_iff_exists_le_of_ne`, `isUniformlyDiscrete_iff_isUniformlySeparated_univ`,
  `isUniformlyDiscrete_of_finite`, `isUniformlyDiscrete_lpDigitalMetricSpace`,
  `isUniformlyDiscrete_shortestPathMetricSpace`,
  `isUniformlyDiscrete_shortestPathDigitalMetricSpace`, `nonnegIntRaySet`, `nonnegIntRaySet_def`,
  `mem_nonnegIntRaySet_iff`, `nonnegIntRayEmbed`, `nonnegIntRayEmbed_def`,
  `nonnegIntRayEmbed_apply`, `nonnegIntRayEmbed_injective`, `nonUniformlyDiscreteRay`,
  `nonUniformlyDiscreteRay_carrier`, `nonUniformlyDiscreteRay_adj`, `nonUniformlyDiscreteRay_dist`,
  `nonUniformlyDiscreteRay_connected`, `not_isUniformlyDiscrete_nonUniformlyDiscreteRay`,
  `IsEventuallyConstant`, `isEventuallyConstant_def`, `isEventuallyConstant_iff`,
  `isEventuallyConstant_iff_exists_ge`, `IsUniformlyDiscrete.isEventuallyConstant_of_cauchySeq`,
  `IsUniformlyDiscrete.completeSpace`, `IsUniformlyDiscrete.continuous_of_any`.
- Subsection 2.3: `HasDigitalFixedPointProperty`,
  `hasDigitalFixedPointProperty_def`, `hasDigitalFixedPointProperty_iff`,
  `HasImageFixedPointProperty`, `hasImageFixedPointProperty_def`, `hasImageFixedPointProperty_iff`,
  `hasImageFixedPointProperty_iff_adj`, `hasDigitalFixedPointProperty_iff_encard_eq_one`,
  `hasDigitalFixedPointProperty_iff_nonempty_and_subsingleton`,
  `hasImageFixedPointProperty_iff_encard_eq_one`,
  `IsUniformlyDiscrete.hasFixedPointProperty_iff_encard_eq_one`.

## Formalization Notes

- Subsection 2.2 (`arXiv:2512.15975v1`, lines 230–237): the $\ell_p$ formula
  $d(x, y) = (\sum_{i=1}^n |x_i - y_i|^p)^{1/p}$ is stated for $p > 0$, whereas for $0 < p < 1$
  and $n \ge 2$ it fails the triangle inequality even on $\{0, 1\}^2 \subseteq \mathbb{Z}^2$
  (`not_intLpDist_triangle_half_dim_two` at $p = 1/2$: $d((0,0),(1,1)) = 4 > 1 + 1$). The metric
  space construction `lpDigitalMetricSpace` therefore uses the sharp hypothesis $1 \le p$.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2512_15975

/-! ### 1. $c_u$-Adjacencies, $\kappa$-Paths, Connectedness, Components, and Continuity -/

/-- Three-clause coordinate characterization of the $c_u$-adjacency relation on $\mathbb{Z}^n$. -/
theorem cuAdj_iff_coords {n u : ℕ} {x y : Fin n → ℤ} : Combinatorics.Grid.cuAdj n u x y ↔
    x ≠ y ∧ (Finset.univ.filter fun i : Fin n ↦ |x i - y i| = 1).card ≤ u ∧
      ∀ j : Fin n, |x j - y j| ≠ 1 → x j = y j := Combinatorics.Grid.cuAdj_iff

/-- Induced $c_u$-adjacency on a digital image $X \subseteq \mathbb{Z}^n$ in coordinate form. -/
theorem cuDigitalImage_adj_iff_coords {n u : ℕ} (hn : 0 < n) (X : Set (Fin n → ℤ))
    (hX : X.Nonempty) (x y : (SimpleGraph.cuDigitalImage n u hn X hX).carrier) :
    (SimpleGraph.cuDigitalImage n u hn X hX).adj.Adj x y ↔
      x.1 ≠ y.1 ∧ (Finset.univ.filter fun i : Fin n ↦ |x.1 i - y.1 i| = 1).card ≤ u ∧
        ∀ j : Fin n, |x.1 j - y.1 j| ≠ 1 → x.1 j = y.1 j := by
  change (Combinatorics.Grid.cuAdjGraph n u).Adj x.1 y.1 ↔ _
  rw [Combinatorics.Grid.cuAdjGraph_adj, Combinatorics.Grid.cuAdj_iff]

/-- In $\mathbb{Z}^2$, $(0, 0)$ and $(1, 1)$ are $c_2$-adjacent but not $c_1$-adjacent. -/
theorem cuAdj_two_two_not_cuAdj_two_one :
    Combinatorics.Grid.cuAdj 2 2 ![0, 0] ![1, 1] ∧
      ¬ Combinatorics.Grid.cuAdj 2 1 ![0, 0] ![1, 1] := by
  rw [Combinatorics.Grid.cuAdj_iff, Combinatorics.Grid.cuAdj_iff]
  refine ⟨⟨by decide, (Finset.card_le_univ _).trans (by simp), fun j hj ↦ ?_⟩, fun ⟨_, hc, _⟩ ↦ ?_⟩
  · fin_cases j <;> simp at hj
  · have huniv : (Finset.univ.filter fun i : Fin 2 ↦
        |((![0, 0] : Fin 2 → ℤ) i) - ((![1, 1] : Fin 2 → ℤ) i)| = 1) = Finset.univ := by
      ext i; fin_cases i <;> simp
    rw [huniv, Finset.card_fin] at hc; omega

/-- Replacing $x_j = y_j$ on remaining coordinates by $|x_j - y_j| \neq 1$ admits the 1D points
$0$ and $2$, which are not $c_1$-adjacent. -/
theorem exists_nonadjacent_satisfying_dinesh_cu_clause :
    ∃ x y : Fin 1 → ℤ,
      x = (fun _ ↦ 0) ∧ y = (fun _ ↦ 2) ∧ x ≠ y ∧
        (Finset.univ.filter fun i : Fin 1 ↦ |x i - y i| = 1).card ≤ 1 ∧
        (∀ j : Fin 1,
          j ∉ Finset.univ.filter (fun i : Fin 1 ↦ |x i - y i| = 1) → |x j - y j| ≠ 1) ∧
        ¬ Combinatorics.Grid.cuAdj 1 1 x y := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 2, rfl, rfl, fun h ↦ ?_, (Finset.card_le_univ _).trans (by simp),
    fun _ _ ↦ by norm_num, ?_⟩
  · have h0 := congrFun h 0; omega
  · rw [Combinatorics.Grid.cuAdj_iff]; rintro ⟨_, _, hall⟩
    have h02 : (0 : ℤ) = 2 := hall 0 (by decide); omega

/-- A $\kappa$-path of length $m$ in $\kappa$ from $x$ to $y$: $P(0) = x$, $P(m) = y$, and
$P(i) \leftrightarrow_\kappa P(i + 1)$ for all $0 \le i < m$. -/
def IsKappaPath {X : Type*} (κ : SimpleGraph X) (x y : X) (m : ℕ) (P : Fin (m + 1) → X) : Prop :=
  P 0 = x ∧ P (Fin.last m) = y ∧ ∀ i : Fin m, κ.Adj (P i.castSucc) (P i.succ)

lemma isKappaPath_def {X : Type*} (κ : SimpleGraph X) (x y : X) (m : ℕ) (P : Fin (m + 1) → X) :
    IsKappaPath κ x y m P =
      (P 0 = x ∧ P (Fin.last m) = y ∧ ∀ i : Fin m, κ.Adj (P i.castSucc) (P i.succ)) := rfl

@[simp, grind =] lemma isKappaPath_iff {X : Type*} {κ : SimpleGraph X} {x y : X} {m : ℕ}
    {P : Fin (m + 1) → X} : IsKappaPath κ x y m P ↔
      P 0 = x ∧ P (Fin.last m) = y ∧ ∀ i : Fin m, κ.Adj (P i.castSucc) (P i.succ) := Iff.rfl

lemma IsKappaPath.zero_iff {X : Type*} {κ : SimpleGraph X} {x y : X} {P : Fin 1 → X} :
    IsKappaPath κ x y 0 P ↔ P 0 = x ∧ x = y := by
  rw [isKappaPath_iff]; simp only [Fin.last_zero, IsEmpty.forall_iff, and_true]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, h0.symm.trans h1⟩, fun ⟨h0, hxy⟩ ↦ ⟨h0, h0.trans hxy⟩⟩

lemma IsKappaPath.eq_of_zero {X : Type*} {κ : SimpleGraph X} {x y : X} {P : Fin 1 → X}
    (hp : IsKappaPath κ x y 0 P) : x = y := (IsKappaPath.zero_iff.mp hp).2

/-- Reversing index order via `Fin.rev` reverses a $\kappa$-path of length $m$. -/
lemma IsKappaPath.symm {X : Type*} {κ : SimpleGraph X} {x y : X} {m : ℕ} {P : Fin (m + 1) → X}
    (hp : IsKappaPath κ x y m P) : IsKappaPath κ y x m (P ∘ Fin.rev) := by
  rcases hp with ⟨h0, hlast, hadj⟩
  refine ⟨by simpa [Function.comp_apply, Fin.rev_zero] using hlast,
    by simpa [Function.comp_apply, Fin.rev_last] using h0, fun i ↦ ?_⟩
  have hc : i.castSucc.rev = i.rev.succ := by
    ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
  have hs : i.succ.rev = i.rev.castSucc := by
    ext; simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega
  dsimp only [Function.comp_apply]; rw [hc, hs]; exact (hadj i.rev).symm

/-- Construct a `SimpleGraph.Walk` from $x$ to $y$ out of any `IsKappaPath` witness. -/
def IsKappaPath.toWalk {X : Type*} {κ : SimpleGraph X} :
    ∀ {x y : X} {m : ℕ} {P : Fin (m + 1) → X}, IsKappaPath κ x y m P → κ.Walk x y
  | _, _, 0, _, hp => hp.eq_of_zero ▸ SimpleGraph.Walk.nil
  | x, y, m + 1, P, hp =>
      have hadj : κ.Adj x (P 1) := by
        have h0 := hp.2.2 0; rwa [Fin.castSucc_zero, hp.1, Fin.succ_zero_eq_one] at h0
      have htail : IsKappaPath κ (P 1) y m (fun i ↦ P i.succ) :=
        ⟨by simp, by simpa only [Fin.succ_last] using hp.2.1,
          fun i ↦ by simpa only [Fin.succ_castSucc] using hp.2.2 i.succ⟩
      SimpleGraph.Walk.cons hadj htail.toWalk

@[simp] theorem IsKappaPath.length_toWalk {X : Type*} {κ : SimpleGraph X} :
    ∀ {x y : X} {m : ℕ} {P : Fin (m + 1) → X} (hp : IsKappaPath κ x y m P), hp.toWalk.length = m
  | x, y, 0, _, hp => by have hxy : x = y := hp.eq_of_zero; subst hxy; simp [IsKappaPath.toWalk]
  | _, _, _ + 1, _, _ => congrArg (· + 1) (IsKappaPath.length_toWalk _)

export IsKappaPath (length_toWalk)

/-- Every graph walk `w : κ.Walk x y` induces a $\kappa$-path of length `w.length`. -/
theorem exists_isKappaPath_of_walk {X : Type*} {κ : SimpleGraph X} {x y : X} (w : κ.Walk x y) :
    ∃ P : Fin (w.length + 1) → X, IsKappaPath κ x y w.length P :=
  ⟨fun i ↦ w.getVert i.1, w.getVert_zero, w.getVert_length,
    fun i ↦ by simpa only [Fin.val_castSucc, Fin.val_succ] using w.adj_getVert_succ i.isLt⟩

/-- Existence of a $\kappa$-path of length $m$ is equivalent to existence of a length-$m$ walk. -/
theorem exists_isKappaPath_iff_exists_walk_length {X : Type*} {κ : SimpleGraph X} {x y : X}
    {m : ℕ} : (∃ P : Fin (m + 1) → X, IsKappaPath κ x y m P) ↔ ∃ w : κ.Walk x y, w.length = m :=
  ⟨fun ⟨_, hp⟩ ↦ ⟨hp.toWalk, hp.length_toWalk⟩, fun ⟨w, hw⟩ ↦ hw ▸ exists_isKappaPath_of_walk w⟩

/-- Two vertices are $\kappa$-reachable iff joined by a $\kappa$-path of some finite length. -/
theorem reachable_iff_exists_isKappaPath {X : Type*} {κ : SimpleGraph X} {x y : X} :
    κ.Reachable x y ↔ ∃ (m : ℕ) (P : Fin (m + 1) → X), IsKappaPath κ x y m P :=
  ⟨fun ⟨w⟩ ↦ ⟨w.length, exists_isKappaPath_of_walk w⟩, fun ⟨_, _, hp⟩ ↦ ⟨hp.toWalk⟩⟩

/-- A subset $S \subseteq X$ is $\kappa$-connected if every pair $x, y \in S$ is joined by a
$\kappa$-path in `κ.induce S`. -/
def IsKappaConnected {X : Type*} (κ : SimpleGraph X) (S : Set X) : Prop :=
  ∀ ⦃x : X⦄ (hx : x ∈ S) ⦃y : X⦄ (hy : y ∈ S), ∃ m P, IsKappaPath (κ.induce S) ⟨x, hx⟩ ⟨y, hy⟩ m P

lemma isKappaConnected_def {X : Type*} (κ : SimpleGraph X) (S : Set X) :
    IsKappaConnected κ S = (∀ ⦃x : X⦄ (hx : x ∈ S) ⦃y : X⦄ (hy : y ∈ S),
      ∃ m P, IsKappaPath (κ.induce S) ⟨x, hx⟩ ⟨y, hy⟩ m P) := rfl

@[grind =] lemma isKappaConnected_iff {X : Type*} {κ : SimpleGraph X} {S : Set X} :
    IsKappaConnected κ S ↔ ∀ ⦃x : X⦄ (hx : x ∈ S) ⦃y : X⦄ (hy : y ∈ S),
      ∃ m P, IsKappaPath (κ.induce S) ⟨x, hx⟩ ⟨y, hy⟩ m P := Iff.rfl

/-- A subset $S \subseteq X$ is $\kappa$-connected iff `κ.induce S` is preconnected. -/
theorem isKappaConnected_iff_preconnected {X : Type*} {κ : SimpleGraph X} {S : Set X} :
    IsKappaConnected κ S ↔ (κ.induce S).Preconnected :=
  ⟨fun h ⟨_, hx⟩ ⟨_, hy⟩ ↦ reachable_iff_exists_isKappaPath.mpr (h hx hy),
    fun hpre x hx y hy ↦ reachable_iff_exists_isKappaPath.mp (hpre ⟨x, hx⟩ ⟨y, hy⟩)⟩

/-- For nonempty $X$, `Set.univ` is $\kappa$-connected iff $\kappa$ is connected. -/
theorem isKappaConnected_univ_iff_connected {X : Type*} [Nonempty X] {κ : SimpleGraph X} :
    IsKappaConnected κ Set.univ ↔ κ.Connected := by
  rw [isKappaConnected_iff_preconnected, SimpleGraph.connected_iff]
  have hiso : κ.induce (Set.univ : Set X) ≃g κ :=
    { toEquiv := Equiv.Set.univ X, map_rel_iff' := Iff.rfl }
  exact ⟨fun h ↦ ⟨hiso.preconnected_iff.mp h, inferInstance⟩,
    fun ⟨h, _⟩ ↦ hiso.preconnected_iff.mpr h⟩

/-- The $\kappa$-component of $x \in X$: the set of vertices $\kappa$-reachable from $x$. -/
def kappaComponent {X : Type*} (κ : SimpleGraph X) (x : X) : Set X := {y : X | κ.Reachable x y}

/-- Definitional unfolding and membership for `kappaComponent`. -/
lemma kappaComponent_def {X : Type*} (κ : SimpleGraph X) (x : X) :
    kappaComponent κ x = {y : X | κ.Reachable x y} := rfl

@[simp, grind =] lemma mem_kappaComponent_iff {X : Type*} {κ : SimpleGraph X} {x y : X} :
    y ∈ kappaComponent κ x ↔ κ.Reachable x y := Iff.rfl

lemma self_mem_kappaComponent {X : Type*} (κ : SimpleGraph X) (x : X) :
    x ∈ kappaComponent κ x := SimpleGraph.Reachable.refl x

/-- `kappaComponent κ x` coincides with `(κ.connectedComponentMk x).supp`. -/
theorem kappaComponent_eq_connectedComponent_supp {X : Type*} (κ : SimpleGraph X) (x : X) :
    kappaComponent κ x = (κ.connectedComponentMk x).supp := by
  ext y; rw [mem_kappaComponent_iff, SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm]

/-- For every $x \in X$, `kappaComponent κ x` is $\kappa$-connected. -/
theorem isKappaConnected_kappaComponent {X : Type*} (κ : SimpleGraph X) (x : X) :
    IsKappaConnected κ (kappaComponent κ x) := by
  rw [kappaComponent_eq_connectedComponent_supp, isKappaConnected_iff_preconnected]
  exact (κ.connectedComponentMk x).connected_toSimpleGraph.preconnected

/-- Maximality: every $\kappa$-connected subset $S \subseteq X$ containing $x$ lies in
`kappaComponent κ x`. -/
theorem subset_kappaComponent_of_isKappaConnected {X : Type*} {κ : SimpleGraph X} {S : Set X}
    {x : X} (hx : x ∈ S) (hS : IsKappaConnected κ S) : S ⊆ kappaComponent κ x := fun y hy ↦
  mem_kappaComponent_iff.mpr <|
    ((isKappaConnected_iff_preconnected.mp hS) ⟨x, hx⟩ ⟨y, hy⟩).map
      (SimpleGraph.Embedding.induce S).toHom

/-- `kappaComponent κ x` is the maximal $\kappa$-connected subset of $X$ containing $x$. -/
theorem maximal_isKappaConnected_kappaComponent {X : Type*} (κ : SimpleGraph X) (x : X) :
    Maximal (fun S : Set X ↦ x ∈ S ∧ IsKappaConnected κ S) (kappaComponent κ x) :=
  ⟨⟨self_mem_kappaComponent κ x, isKappaConnected_kappaComponent κ x⟩,
    fun _ ⟨hxS, hS⟩ _ ↦ subset_kappaComponent_of_isKappaConnected hxS hS⟩

/-- A map $f : X \to Y$ is $(\kappa, \lambda)$-continuous if the image of every $\kappa$-connected
subset is $\lambda$-connected. -/
def IsKappaContinuous {X Y : Type*} (κ : SimpleGraph X) (lam : SimpleGraph Y) (f : X → Y) : Prop :=
  ∀ X' : Set X, IsKappaConnected κ X' → IsKappaConnected lam (f '' X')

lemma isKappaContinuous_def {X Y : Type*} (κ : SimpleGraph X) (lam : SimpleGraph Y) (f : X → Y) :
    IsKappaContinuous κ lam f =
      (∀ X' : Set X, IsKappaConnected κ X' → IsKappaConnected lam (f '' X')) := rfl

@[grind =] lemma isKappaContinuous_iff {X Y : Type*} {κ : SimpleGraph X} {lam : SimpleGraph Y}
    {f : X → Y} : IsKappaContinuous κ lam f ↔
      ∀ X' : Set X, IsKappaConnected κ X' → IsKappaConnected lam (f '' X') := Iff.rfl

/-- `IsKappaContinuous` coincides with `SimpleGraph.IsDigitalContinuous`. -/
theorem isKappaContinuous_iff_isDigitalContinuous {X Y : Type*} {κ : SimpleGraph X}
    {lam : SimpleGraph Y} {f : X → Y} :
    IsKappaContinuous κ lam f ↔ κ.IsDigitalContinuous lam f := by
  rw [isKappaContinuous_iff, SimpleGraph.isDigitalContinuous_def]
  exact forall_congr' fun _ ↦ by rw [isKappaConnected_iff_preconnected,
    isKappaConnected_iff_preconnected]

/-- Rosenfeld–Boxer characterization: $f : X \to Y$ is $(\kappa, \lambda)$-continuous iff
$\kappa$-adjacent vertices map to $\lambda$-adjacent or equal vertices. -/
theorem isKappaContinuous_iff_adjOrEq {X Y : Type*} {κ : SimpleGraph X} {lam : SimpleGraph Y}
    {f : X → Y} :
    IsKappaContinuous κ lam f ↔ ∀ ⦃x y : X⦄, κ.Adj x y → lam.AdjOrEq (f x) (f y) := by
  rw [isKappaContinuous_iff_isDigitalContinuous, SimpleGraph.isDigitalContinuous_iff_adjOrEq]

theorem IsKappaContinuous.adjOrEq {X Y : Type*} {κ : SimpleGraph X} {lam : SimpleGraph Y}
    {f : X → Y} (hf : IsKappaContinuous κ lam f) {x y : X} (hxy : κ.Adj x y) :
    lam.AdjOrEq (f x) (f y) := isKappaContinuous_iff_adjOrEq.mp hf hxy

theorem IsKappaContinuous.adjOrEq_of_adjOrEq {X Y : Type*} {κ : SimpleGraph X}
    {lam : SimpleGraph Y} {f : X → Y} (hf : IsKappaContinuous κ lam f) {x y : X}
    (hxy : κ.AdjOrEq x y) : lam.AdjOrEq (f x) (f y) := by
  rcases SimpleGraph.adjOrEq_iff.mp hxy with hadj | rfl
  · exact hf.adjOrEq hadj
  · exact SimpleGraph.adjOrEq_refl lam (f x)

theorem isKappaContinuous_id {X : Type*} (κ : SimpleGraph X) : IsKappaContinuous κ κ id :=
  isKappaContinuous_iff_isDigitalContinuous.mpr (SimpleGraph.isDigitalContinuous_id κ)

theorem IsKappaContinuous.comp {X Y Z : Type*} {κ : SimpleGraph X} {lam : SimpleGraph Y}
    {μ : SimpleGraph Z} {g : Y → Z} {f : X → Y} (hg : IsKappaContinuous lam μ g)
    (hf : IsKappaContinuous κ lam f) : IsKappaContinuous κ μ (g ∘ f) :=
  isKappaContinuous_iff_isDigitalContinuous.mpr <|
    (isKappaContinuous_iff_isDigitalContinuous.mp hg).comp
      (isKappaContinuous_iff_isDigitalContinuous.mp hf)

theorem isKappaContinuous_const {X Y : Type*} (κ : SimpleGraph X) (lam : SimpleGraph Y) (y : Y) :
    IsKappaContinuous κ lam (fun _ ↦ y) :=
  isKappaContinuous_iff_isDigitalContinuous.mpr (SimpleGraph.isDigitalContinuous_const κ lam y)

/-- Digital continuity specialized to bundled `SimpleGraph.DigitalImage`s. -/
def IsImageContinuous {m n : ℕ} (X : SimpleGraph.DigitalImage m) (Y : SimpleGraph.DigitalImage n)
    (f : X.carrier → Y.carrier) : Prop := IsKappaContinuous X.adj Y.adj f

lemma isImageContinuous_def {m n : ℕ} (X : SimpleGraph.DigitalImage m)
    (Y : SimpleGraph.DigitalImage n) (f : X.carrier → Y.carrier) :
    IsImageContinuous X Y f = IsKappaContinuous X.adj Y.adj f := rfl

@[simp, grind =] lemma isImageContinuous_iff {m n : ℕ} {X : SimpleGraph.DigitalImage m}
    {Y : SimpleGraph.DigitalImage n} {f : X.carrier → Y.carrier} :
    IsImageContinuous X Y f ↔ IsKappaContinuous X.adj Y.adj f := Iff.rfl

theorem isImageContinuous_iff_adjOrEq {m n : ℕ} {X : SimpleGraph.DigitalImage m}
    {Y : SimpleGraph.DigitalImage n} {f : X.carrier → Y.carrier} :
    IsImageContinuous X Y f ↔ ∀ ⦃x y : X.carrier⦄, X.adj.Adj x y → Y.adj.AdjOrEq (f x) (f y) :=
  isKappaContinuous_iff_adjOrEq

theorem isImageContinuous_id {n : ℕ} (X : SimpleGraph.DigitalImage n) :
    IsImageContinuous X X id := isKappaContinuous_id X.adj

theorem IsImageContinuous.comp {l m n : ℕ} {X : SimpleGraph.DigitalImage l}
    {Y : SimpleGraph.DigitalImage m} {Z : SimpleGraph.DigitalImage n}
    {g : Y.carrier → Z.carrier} {f : X.carrier → Y.carrier}
    (hg : IsImageContinuous Y Z g) (hf : IsImageContinuous X Y f) :
    IsImageContinuous X Z (g ∘ f) := IsKappaContinuous.comp hg hf

theorem isImageContinuous_const {m n : ℕ} (X : SimpleGraph.DigitalImage m)
    (Y : SimpleGraph.DigitalImage n) (y : Y.carrier) :
    IsImageContinuous X Y (fun _ ↦ y) := isKappaContinuous_const X.adj Y.adj y

/-! ### 2. Digital Metric Spaces, $\ell_p$ and Shortest-Path Metrics, and Completeness -/

/-- A digital metric space $(X, d, \kappa)$ in $\mathbb{Z}^n$ ($n > 0$). -/
structure DigitalMetricSpace (n : ℕ) where
  /-- Positivity of the ambient lattice dimension $n$. -/
  dimPos : 0 < n
  /-- Underlying nonempty subset of $\mathbb{Z}^n$. -/
  carrier : Set (Fin n → ℤ)
  /-- Nonemptiness witness for `carrier`. -/
  nonempty : carrier.Nonempty
  /-- Adjacency simple graph $\kappa$ on `carrier`. -/
  adj : SimpleGraph carrier
  /-- Metric space structure $d$ on `carrier`. -/
  toMetricSpace : MetricSpace carrier

/-- Underlying point type of a `DigitalMetricSpace`, isolating `MetricSpace` synthesis. -/
def DigitalMetricSpace.Carrier {n : ℕ} (X : DigitalMetricSpace n) : Type := X.carrier

instance instCoeSortDigitalMetricSpace {n : ℕ} : CoeSort (DigitalMetricSpace n) Type where
  coe X := X.Carrier

instance instMetricSpaceDigitalMetricSpace {n : ℕ} (X : DigitalMetricSpace n) : MetricSpace X :=
  X.toMetricSpace

instance instNonemptyDigitalMetricSpace {n : ℕ} (X : DigitalMetricSpace n) : Nonempty X :=
  X.nonempty.to_subtype

/-- Forget the metric structure of a `DigitalMetricSpace`. -/
def DigitalMetricSpace.toDigitalImage {n : ℕ} (X : DigitalMetricSpace n) :
    SimpleGraph.DigitalImage n := ⟨X.dimPos, X.carrier, X.nonempty, X.adj⟩

lemma DigitalMetricSpace.toDigitalImage_def {n : ℕ} (X : DigitalMetricSpace n) :
    X.toDigitalImage = ⟨X.dimPos, X.carrier, X.nonempty, X.adj⟩ := rfl

@[simp, grind =] lemma DigitalMetricSpace.toDigitalImage_carrier {n : ℕ}
    (X : DigitalMetricSpace n) : X.toDigitalImage.carrier = X.carrier := rfl

@[simp, grind =] lemma DigitalMetricSpace.toDigitalImage_adj {n : ℕ} (X : DigitalMetricSpace n) :
    X.toDigitalImage.adj = X.adj := rfl

/-- Equip a `SimpleGraph.DigitalImage` with a metric on its carrier. -/
def DigitalMetricSpace.ofDigitalImage {n : ℕ} (D : SimpleGraph.DigitalImage n)
    (m : MetricSpace D.carrier) : DigitalMetricSpace n :=
  ⟨D.dimPos, D.carrier, D.nonempty, D.adj, m⟩

lemma DigitalMetricSpace.ofDigitalImage_def {n : ℕ} (D : SimpleGraph.DigitalImage n)
    (m : MetricSpace D.carrier) :
    DigitalMetricSpace.ofDigitalImage D m = ⟨D.dimPos, D.carrier, D.nonempty, D.adj, m⟩ := rfl

@[simp, grind =] lemma DigitalMetricSpace.ofDigitalImage_carrier {n : ℕ}
    (D : SimpleGraph.DigitalImage n) (m : MetricSpace D.carrier) :
    (DigitalMetricSpace.ofDigitalImage D m).carrier = D.carrier := rfl

@[simp, grind =] lemma DigitalMetricSpace.ofDigitalImage_adj {n : ℕ}
    (D : SimpleGraph.DigitalImage n) (m : MetricSpace D.carrier) :
    (DigitalMetricSpace.ofDigitalImage D m).adj = D.adj := rfl

@[simp] lemma DigitalMetricSpace.ofDigitalImage_toDigitalImage {n : ℕ}
    (D : SimpleGraph.DigitalImage n) (m : MetricSpace D.carrier) :
    (DigitalMetricSpace.ofDigitalImage D m).toDigitalImage = D := rfl

/-- The real $\ell_p$ distance formula on $\mathbb{Z}^n$:
$(\sum_{i=0}^{n-1} |x_i - y_i|^p)^{1/p}$. -/
noncomputable def intLpDist (p : ℝ) {n : ℕ} (x y : Fin n → ℤ) : ℝ :=
  (∑ i : Fin n, |(x i - y i : ℝ)| ^ p) ^ (1 / p)

lemma intLpDist_def (p : ℝ) {n : ℕ} (x y : Fin n → ℤ) :
    intLpDist p x y = (∑ i : Fin n, |(x i - y i : ℝ)| ^ p) ^ (1 / p) := rfl

lemma intLpDist_nonneg (p : ℝ) {n : ℕ} (x y : Fin n → ℤ) : 0 ≤ intLpDist p x y :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

@[simp] lemma intLpDist_self {p : ℝ} (hp : 0 < p) {n : ℕ} (x : Fin n → ℤ) :
    intLpDist p x x = 0 := by
  rw [intLpDist_def]; simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

lemma intLpDist_comm (p : ℝ) {n : ℕ} (x y : Fin n → ℤ) : intLpDist p x y = intLpDist p y x := by
  rw [intLpDist_def, intLpDist_def]
  exact congrArg (· ^ (1 / p)) (Finset.sum_congr rfl fun i _ ↦ by rw [abs_sub_comm])

/-- Distinct integer lattice points $x \neq y$ satisfy `1 ≤ intLpDist p x y` for every $p > 0$. -/
theorem one_le_intLpDist_of_ne {p : ℝ} (hp : 0 < p) {n : ℕ} {x y : Fin n → ℤ} (hne : x ≠ y) :
    1 ≤ intLpDist p x y := by
  have hex : ∃ i : Fin n, x i ≠ y i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hreal : (1 : ℝ) ≤ |(x i₀ - y i₀ : ℝ)| := by
    simpa [Int.cast_abs] using
      (Int.cast_le.mpr (Int.one_le_abs (sub_ne_zero.mpr hi₀)) : ((1 : ℤ) : ℝ) ≤ _)
  have hpow : (1 : ℝ) ≤ |(x i₀ - y i₀ : ℝ)| ^ p :=
    (Real.one_rpow p).symm.le.trans (Real.rpow_le_rpow zero_le_one hreal hp.le)
  have hsum : (1 : ℝ) ≤ ∑ i : Fin n, |(x i - y i : ℝ)| ^ p :=
    hpow.trans <| Finset.single_le_sum (f := fun i : Fin n ↦ |(x i - y i : ℝ)| ^ p)
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i₀)
  rw [intLpDist_def]
  exact (Real.one_rpow (1 / p)).symm.le.trans
    (Real.rpow_le_rpow zero_le_one hsum (one_div_nonneg.mpr hp.le))

/-- Canonical embedding of $\mathbb{Z}^n$ into `PiLp p (fun _ : Fin n ↦ ℝ)`. -/
def intToPiLp (p : ℝ≥0∞) {n : ℕ} (x : Fin n → ℤ) : PiLp p (fun _ : Fin n ↦ ℝ) :=
  WithLp.toLp p (fun i ↦ (x i : ℝ))

lemma intToPiLp_def (p : ℝ≥0∞) {n : ℕ} (x : Fin n → ℤ) :
    intToPiLp p x = WithLp.toLp p (fun i ↦ (x i : ℝ)) := rfl

@[simp, grind =] lemma intToPiLp_apply (p : ℝ≥0∞) {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    intToPiLp p x i = (x i : ℝ) := rfl

theorem intToPiLp_injective (p : ℝ≥0∞) (n : ℕ) :
    Function.Injective (intToPiLp p (n := n)) := fun _ _ hxy ↦
  funext fun i ↦ Int.cast_injective (congrArg (fun v ↦ v i) hxy)

/-- For $1 \le p < \infty$, `PiLp` distance between embedded integer points equals `intLpDist`. -/
theorem dist_intToPiLp_eq_intLpDist (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {n : ℕ}
    (x y : Fin n → ℤ) : dist (intToPiLp p x) (intToPiLp p y) = intLpDist p.toReal x y := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  rw [PiLp.dist_eq_sum (ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp), intLpDist_def]
  simp only [intToPiLp_apply, Real.dist_eq]

/-- Construct the $\ell_p$ `DigitalMetricSpace` ($1 \le p \le \infty$) on a digital image $D$. -/
noncomputable def lpDigitalMetricSpace {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (D : SimpleGraph.DigitalImage n) : DigitalMetricSpace n :=
  DigitalMetricSpace.ofDigitalImage D <|
    MetricSpace.induced (fun x : D.carrier ↦ intToPiLp p x.1)
      (fun _ _ h ↦ Subtype.ext (intToPiLp_injective p n h)) inferInstance

lemma lpDigitalMetricSpace_def {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (D : SimpleGraph.DigitalImage n) :
    lpDigitalMetricSpace p D = DigitalMetricSpace.ofDigitalImage D
      (MetricSpace.induced (fun x : D.carrier ↦ intToPiLp p x.1)
        (fun _ _ h ↦ Subtype.ext (intToPiLp_injective p n h)) inferInstance) := rfl

@[simp, grind =] lemma lpDigitalMetricSpace_carrier {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (D : SimpleGraph.DigitalImage n) : (lpDigitalMetricSpace p D).carrier = D.carrier := rfl

@[simp, grind =] lemma lpDigitalMetricSpace_adj {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (D : SimpleGraph.DigitalImage n) : (lpDigitalMetricSpace p D).adj = D.adj := rfl

lemma lpDigitalMetricSpace_dist_eq_piLp {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (D : SimpleGraph.DigitalImage n) (x y : lpDigitalMetricSpace p D) :
    dist x y = dist (intToPiLp p x.1) (intToPiLp p y.1) := rfl

@[simp] theorem lpDigitalMetricSpace_dist {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (D : SimpleGraph.DigitalImage n) (x y : lpDigitalMetricSpace p D) :
    dist x y = intLpDist p.toReal x.1 y.1 :=
  (lpDigitalMetricSpace_dist_eq_piLp p D x y).trans (dist_intToPiLp_eq_intLpDist p hp x.1 y.1)

/-- Manhattan ($p = 1$) `DigitalMetricSpace` on a digital image $D$. -/
noncomputable def manhattanDigitalMetricSpace {n : ℕ} (D : SimpleGraph.DigitalImage n) :
    DigitalMetricSpace n := lpDigitalMetricSpace 1 D

lemma manhattanDigitalMetricSpace_def {n : ℕ} (D : SimpleGraph.DigitalImage n) :
    manhattanDigitalMetricSpace D = lpDigitalMetricSpace 1 D := rfl

@[simp, grind =] lemma manhattanDigitalMetricSpace_carrier {n : ℕ}
    (D : SimpleGraph.DigitalImage n) : (manhattanDigitalMetricSpace D).carrier = D.carrier := rfl

@[simp, grind =] lemma manhattanDigitalMetricSpace_adj {n : ℕ} (D : SimpleGraph.DigitalImage n) :
    (manhattanDigitalMetricSpace D).adj = D.adj := rfl

@[simp] theorem manhattanDigitalMetricSpace_dist {n : ℕ} (D : SimpleGraph.DigitalImage n)
    (x y : manhattanDigitalMetricSpace D) : dist x y = ∑ i : Fin n, |(x.1 i - y.1 i : ℝ)| := by
  have hd : dist x y = intLpDist (1 : ℝ≥0∞).toReal x.1 y.1 :=
    lpDigitalMetricSpace_dist 1 ENNReal.one_ne_top D x y
  rw [hd, intLpDist_def, ENNReal.toReal_one, div_one, Real.rpow_one]
  exact Finset.sum_congr rfl fun _ _ ↦ Real.rpow_one _

/-- Euclidean ($p = 2$) `DigitalMetricSpace` on a digital image $D$. -/
noncomputable def euclideanDigitalMetricSpace {n : ℕ} (D : SimpleGraph.DigitalImage n) :
    DigitalMetricSpace n :=
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  lpDigitalMetricSpace 2 D

lemma euclideanDigitalMetricSpace_def {n : ℕ} (D : SimpleGraph.DigitalImage n) :
    euclideanDigitalMetricSpace D = @lpDigitalMetricSpace n 2 ⟨by norm_num⟩ D := rfl

@[simp, grind =] lemma euclideanDigitalMetricSpace_carrier {n : ℕ}
    (D : SimpleGraph.DigitalImage n) : (euclideanDigitalMetricSpace D).carrier = D.carrier := rfl

@[simp, grind =] lemma euclideanDigitalMetricSpace_adj {n : ℕ} (D : SimpleGraph.DigitalImage n) :
    (euclideanDigitalMetricSpace D).adj = D.adj := rfl

@[simp] theorem euclideanDigitalMetricSpace_dist {n : ℕ} (D : SimpleGraph.DigitalImage n)
    (x y : euclideanDigitalMetricSpace D) : dist x y = intLpDist 2 x.1 y.1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hd : dist x y = intLpDist (2 : ℝ≥0∞).toReal x.1 y.1 :=
    lpDigitalMetricSpace_dist 2 ENNReal.ofNat_ne_top D x y
  rw [hd]; norm_num

/-- Explicit evaluation of `intLpDist (1 / 2)` on corners of $\{0, 1\}^2 \subseteq \mathbb{Z}^2$. -/
theorem intLpDist_half_dim_two_eval :
    intLpDist (1 / 2) (![0, 0] : Fin 2 → ℤ) ![1, 1] = 4 ∧
      intLpDist (1 / 2) (![0, 0] : Fin 2 → ℤ) ![1, 0] = 1 ∧
      intLpDist (1 / 2) (![1, 0] : Fin 2 → ℤ) ![1, 1] = 1 := by
  have hpow2 : ∀ a : ℝ, 0 ≤ a → a ^ ((1 : ℝ) / (1 / 2)) = a ^ (2 : ℕ) := fun a _ ↦ by
    have : (1 : ℝ) / (1 / 2) = (2 : ℕ) := by norm_num
    rw [this, Real.rpow_natCast]
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [intLpDist_def, Fin.sum_univ_two, hpow2 _ (by positivity)]; norm_num

/-- Sharpness of $1 \le p$ for $\ell_p$ metrics on $\mathbb{Z}^n$ ($n \ge 2$): for $p = 1/2 > 0$,
`intLpDist (1 / 2)` violates the triangle inequality on $\{0, 1\}^2 \subseteq \mathbb{Z}^2$. -/
theorem not_intLpDist_triangle_half_dim_two :
    (0 : ℝ) < 1 / 2 ∧
      intLpDist (1 / 2) (![0, 0] : Fin 2 → ℤ) ![1, 1] >
        intLpDist (1 / 2) (![0, 0] : Fin 2 → ℤ) ![1, 0] +
          intLpDist (1 / 2) (![1, 0] : Fin 2 → ℤ) ![1, 1] := by
  obtain ⟨hd, h1, h2⟩ := intLpDist_half_dim_two_eval
  exact ⟨by norm_num, by rw [hd, h1, h2]; norm_num⟩

/-- Shortest-path `MetricSpace` on a connected graph $\kappa$, with distance
`dist x y = (κ.dist x y : ℝ)`. -/
@[instance_reducible]
noncomputable def shortestPathMetricSpace {X : Type*} {κ : SimpleGraph X} (hconn : κ.Connected) :
    MetricSpace X :=
  let d : X → X → ℝ := fun x y ↦ (κ.dist x y : ℝ)
  have hd_self : ∀ x : X, d x x = 0 := fun x ↦ by simp [d]
  have hd_comm : ∀ x y : X, d x y = d y x := fun x y ↦ by simp [d, SimpleGraph.dist_comm]
  have hd_tri : ∀ x y z : X, d x z ≤ d x y + d y z := fun x y z ↦ by
    dsimp only [d]; rw [← Nat.cast_add]; exact Nat.cast_le.mpr (hconn.dist_triangle (u := x))
  { dist := d, dist_self := hd_self, dist_comm := hd_comm, dist_triangle := hd_tri
    edist_dist := fun _ _ ↦ (ENNReal.ofReal_eq_coe_nnreal (Nat.cast_nonneg _)).symm
    toUniformSpace := UniformSpace.ofDist d hd_self hd_comm hd_tri
    toBornology := Bornology.ofDist d hd_comm hd_tri
    eq_of_dist_eq_zero := fun h0 ↦ hconn.dist_eq_zero_iff.mp (Nat.cast_eq_zero.mp h0) }

@[simp] lemma shortestPathMetricSpace_dist {X : Type*} {κ : SimpleGraph X} (hconn : κ.Connected)
    (x y : X) : @dist X (shortestPathMetricSpace hconn).toDist x y = (κ.dist x y : ℝ) := rfl

/-- Graph distance `κ.dist x y` equals the infimum of lengths of $\kappa$-paths from $x$ to $y$. -/
theorem shortestPathDist_eq_sInf_isKappaPath {X : Type*} (κ : SimpleGraph X) (x y : X) :
    κ.dist x y = sInf {m : ℕ | ∃ P : Fin (m + 1) → X, IsKappaPath κ x y m P} := by
  rw [SimpleGraph.dist_eq_sInf]; congr 1; ext m
  simp only [Set.mem_range, Set.mem_ofPred_eq, exists_isKappaPath_iff_exists_walk_length]

/-- In a connected graph $\kappa$, `κ.dist x y` is the least length of a $\kappa$-path from $x$ to
$y$. -/
theorem isLeast_isKappaPath_dist {X : Type*} {κ : SimpleGraph X} (hconn : κ.Connected) (x y : X) :
    IsLeast {m : ℕ | ∃ P : Fin (m + 1) → X, IsKappaPath κ x y m P} (κ.dist x y) := by
  refine ⟨?_, fun m ⟨_, hp⟩ ↦ by simpa only [hp.length_toWalk] using SimpleGraph.dist_le hp.toWalk⟩
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x y
  exact exists_isKappaPath_iff_exists_walk_length.mpr ⟨w, hw⟩

/-- Shortest-path `DigitalMetricSpace` on a connected `SimpleGraph.DigitalImage`. -/
noncomputable def shortestPathDigitalMetricSpace {n : ℕ} (D : SimpleGraph.DigitalImage n)
    (hconn : D.adj.Connected) : DigitalMetricSpace n :=
  DigitalMetricSpace.ofDigitalImage D (shortestPathMetricSpace hconn)

lemma shortestPathDigitalMetricSpace_def {n : ℕ} (D : SimpleGraph.DigitalImage n)
    (hconn : D.adj.Connected) : shortestPathDigitalMetricSpace D hconn =
      DigitalMetricSpace.ofDigitalImage D (shortestPathMetricSpace hconn) := rfl

@[simp, grind =] lemma shortestPathDigitalMetricSpace_carrier {n : ℕ}
    (D : SimpleGraph.DigitalImage n) (hconn : D.adj.Connected) :
    (shortestPathDigitalMetricSpace D hconn).carrier = D.carrier := rfl

@[simp, grind =] lemma shortestPathDigitalMetricSpace_adj {n : ℕ} (D : SimpleGraph.DigitalImage n)
    (hconn : D.adj.Connected) : (shortestPathDigitalMetricSpace D hconn).adj = D.adj := rfl

@[simp] theorem shortestPathDigitalMetricSpace_dist {n : ℕ} (D : SimpleGraph.DigitalImage n)
    (hconn : D.adj.Connected) (x y : shortestPathDigitalMetricSpace D hconn) :
    dist x y = (D.adj.dist x y : ℝ) := rfl

/-- A (pseudo)metric space $(X, d)$ is uniformly discrete if $\exists \varepsilon > 0$ such that
$d(x, y) < \varepsilon \Rightarrow x = y$. -/
def IsUniformlyDiscrete (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ ε > 0, ∀ x y : X, dist x y < ε → x = y

lemma isUniformlyDiscrete_def (X : Type*) [PseudoMetricSpace X] :
    IsUniformlyDiscrete X = (∃ ε > 0, ∀ x y : X, dist x y < ε → x = y) := rfl

@[simp, grind =] lemma isUniformlyDiscrete_iff {X : Type*} [PseudoMetricSpace X] :
    IsUniformlyDiscrete X ↔ ∃ ε > 0, ∀ x y : X, dist x y < ε → x = y := Iff.rfl

/-- Separation-threshold formulation: distinct points have distance at least $\varepsilon > 0$. -/
theorem isUniformlyDiscrete_iff_exists_le_of_ne {X : Type*} [PseudoMetricSpace X] :
    IsUniformlyDiscrete X ↔ ∃ ε > 0, ∀ x y : X, x ≠ y → ε ≤ dist x y := by
  rw [isUniformlyDiscrete_iff]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ forall₂_congr fun x y ↦ ?_
  exact ⟨fun h hne ↦ le_of_not_gt (mt h hne),
    fun h hlt ↦ by_contra fun hne ↦ not_le_of_gt hlt (h hne)⟩

/-- `IsUniformlyDiscrete X` is equivalent to `Metric.IsUniformlySeparated (Set.univ : Set X)`. -/
theorem isUniformlyDiscrete_iff_isUniformlySeparated_univ {X : Type*} [PseudoMetricSpace X] :
    IsUniformlyDiscrete X ↔ Metric.IsUniformlySeparated (Set.univ : Set X) := by
  rw [isUniformlyDiscrete_iff_exists_le_of_ne, Metric.isUniformlySeparated_iff]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  rw [Metric.isSeparatedBy_iff]; simp only [Set.mem_univ, forall_const]

/-- Every finite metric space is uniformly discrete. -/
theorem isUniformlyDiscrete_of_finite (X : Type*) [MetricSpace X] [Finite X] :
    IsUniformlyDiscrete X := by
  let _ := Fintype.ofFinite X
  classical
  let S : Finset (X × X) := Finset.univ.filter fun p : X × X ↦ p.1 ≠ p.2
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine isUniformlyDiscrete_iff_exists_le_of_ne.mpr ⟨1, one_pos, fun x y hne ↦ ?_⟩
    have hmem : (x, y) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hS] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
  · let img : Finset ℝ := S.image fun p : X × X ↦ dist p.1 p.2
    obtain ⟨⟨a, b⟩, hab, hab_eq⟩ := Finset.mem_image.mp (Finset.min'_mem img (hS.image _))
    have hpos : 0 < img.min' (hS.image _) := by
      rw [← hab_eq]; exact dist_pos.mpr (Finset.mem_filter.mp hab).2
    refine isUniformlyDiscrete_iff_exists_le_of_ne.mpr ⟨_, hpos, fun x y hne ↦ ?_⟩
    exact Finset.min'_le img _
      (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)

/-- Every $\ell_p$ digital metric space ($1 \le p < \infty$) is uniformly discrete. -/
theorem isUniformlyDiscrete_lpDigitalMetricSpace {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (D : SimpleGraph.DigitalImage n) :
    IsUniformlyDiscrete (lpDigitalMetricSpace p D) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  refine isUniformlyDiscrete_iff_exists_le_of_ne.mpr ⟨1, one_pos, fun x y hne ↦ ?_⟩
  rw [lpDigitalMetricSpace_dist p hp D x y]
  exact one_le_intLpDist_of_ne hpos (Subtype.coe_ne_coe.mpr hne)

/-- The shortest-path metric space of any connected graph is uniformly discrete. -/
theorem isUniformlyDiscrete_shortestPathMetricSpace {X : Type*} {κ : SimpleGraph X}
    (hconn : κ.Connected) :
    @IsUniformlyDiscrete X (shortestPathMetricSpace hconn).toPseudoMetricSpace := by
  let _ : MetricSpace X := shortestPathMetricSpace hconn
  refine isUniformlyDiscrete_iff_exists_le_of_ne.mpr ⟨1, one_pos, fun x y hne ↦ ?_⟩
  change (1 : ℝ) ≤ (κ.dist x y : ℝ)
  exact_mod_cast (hconn.pos_dist_of_ne hne : 1 ≤ κ.dist x y)

/-- The shortest-path `DigitalMetricSpace` of any connected digital image is uniformly discrete. -/
theorem isUniformlyDiscrete_shortestPathDigitalMetricSpace {n : ℕ} (D : SimpleGraph.DigitalImage n)
    (hconn : D.adj.Connected) : IsUniformlyDiscrete (shortestPathDigitalMetricSpace D hconn) :=
  isUniformlyDiscrete_shortestPathMetricSpace hconn

/-- The nonnegative integer ray $\{x \in \mathbb{Z}^1 \mid 0 \le x_0\}$. -/
def nonnegIntRaySet : Set (Fin 1 → ℤ) := {x | 0 ≤ x 0}

lemma nonnegIntRaySet_def : nonnegIntRaySet = {x : Fin 1 → ℤ | 0 ≤ x 0} := rfl

@[simp, grind =] lemma mem_nonnegIntRaySet_iff {x : Fin 1 → ℤ} :
    x ∈ nonnegIntRaySet ↔ 0 ≤ x 0 := Iff.rfl

/-- Embedding of `nonnegIntRaySet` into $\mathbb{R}$ sending $k \ge 0$ to $(1/10)^k$. -/
noncomputable def nonnegIntRayEmbed (x : nonnegIntRaySet) : ℝ := (1 / 10 : ℝ) ^ (x.1 0).toNat

lemma nonnegIntRayEmbed_def (x : nonnegIntRaySet) :
    nonnegIntRayEmbed x = (1 / 10 : ℝ) ^ (x.1 0).toNat := rfl

@[simp, grind =] lemma nonnegIntRayEmbed_apply (x : nonnegIntRaySet) :
    nonnegIntRayEmbed x = (1 / 10 : ℝ) ^ (x.1 0).toNat := rfl

theorem nonnegIntRayEmbed_injective : Function.Injective nonnegIntRayEmbed := by
  intro x y hxy
  have hnat : (x.1 0).toNat = (y.1 0).toNat :=
    (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)).injective hxy
  apply Subtype.ext; funext i; rw [Fin.eq_zero i]
  have hx0 : 0 ≤ x.1 0 := x.2; have hy0 : 0 ≤ y.1 0 := y.2; omega

/-- Concrete non-uniformly-discrete `DigitalMetricSpace` on $\mathbb{N} \subseteq \mathbb{Z}^1$
with $c_1$-adjacency and metric $d(x, y) = |10^{-x} - 10^{-y}|$. -/
noncomputable def nonUniformlyDiscreteRay : DigitalMetricSpace 1 :=
  DigitalMetricSpace.ofDigitalImage
    (SimpleGraph.cuDigitalImage 1 1 Nat.one_pos nonnegIntRaySet
      ⟨fun _ ↦ 0, mem_nonnegIntRaySet_iff.mpr le_rfl⟩)
    (MetricSpace.induced nonnegIntRayEmbed nonnegIntRayEmbed_injective inferInstance)

@[simp, grind =] lemma nonUniformlyDiscreteRay_carrier :
    nonUniformlyDiscreteRay.carrier = nonnegIntRaySet := rfl

@[simp, grind =] lemma nonUniformlyDiscreteRay_adj :
    nonUniformlyDiscreteRay.adj = (Combinatorics.Grid.cuAdjGraph 1 1).induce nonnegIntRaySet := rfl

@[simp] theorem nonUniformlyDiscreteRay_dist (x y : nonUniformlyDiscreteRay) :
    dist x y = |(1 / 10 : ℝ) ^ (x.1 0).toNat - (1 / 10 : ℝ) ^ (y.1 0).toNat| := rfl

private lemma reachable_zero_nat_nonUniformlyDiscreteRay :
    ∀ k : ℕ, nonUniformlyDiscreteRay.adj.Reachable
      ⟨fun _ ↦ 0, mem_nonnegIntRaySet_iff.mpr le_rfl⟩
      ⟨fun _ ↦ (k : ℤ), mem_nonnegIntRaySet_iff.mpr (Int.natCast_nonneg k)⟩
  | 0 => SimpleGraph.Reachable.refl _
  | k + 1 => by
      refine (reachable_zero_nat_nonUniformlyDiscreteRay k).trans (SimpleGraph.Adj.reachable ?_)
      change (Combinatorics.Grid.cuAdjGraph 1 1).Adj (fun _ ↦ (k : ℤ)) (fun _ ↦ ((k + 1 : ℕ) : ℤ))
      rw [Combinatorics.Grid.cuAdjGraph_adj, Combinatorics.Grid.cuAdj_iff]
      refine ⟨fun h ↦ by have := congrFun h 0; omega,
        (Finset.card_le_univ _).trans (by simp), fun _ hj ↦ False.elim (hj (by simp))⟩

/-- `nonUniformlyDiscreteRay` is $c_1$-connected. -/
theorem nonUniformlyDiscreteRay_connected : nonUniformlyDiscreteRay.adj.Connected := by
  refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.mpr
    ⟨⟨fun _ ↦ 0, mem_nonnegIntRaySet_iff.mpr le_rfl⟩, fun y ↦ ?_⟩
  have hy : y = ⟨fun _ ↦ ((y.1 0).toNat : ℤ),
      mem_nonnegIntRaySet_iff.mpr (Int.natCast_nonneg _)⟩ := by
    apply Subtype.ext; funext i; rw [Fin.eq_zero i]
    have hy0 : 0 ≤ y.1 0 := mem_nonnegIntRaySet_iff.mp y.2; dsimp only; omega
  rw [hy]; exact reachable_zero_nat_nonUniformlyDiscreteRay (y.1 0).toNat

/-- `nonUniformlyDiscreteRay` is not uniformly discrete. -/
theorem not_isUniformlyDiscrete_nonUniformlyDiscreteRay :
    ¬ IsUniformlyDiscrete nonUniformlyDiscreteRay := by
  rw [isUniformlyDiscrete_iff]; rintro ⟨ε, hε, hsep⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 10 : ℝ) < 1)
  let xk : nonUniformlyDiscreteRay :=
    ⟨fun _ ↦ (k : ℤ), mem_nonnegIntRaySet_iff.mpr (Int.natCast_nonneg k)⟩
  let yk : nonUniformlyDiscreteRay :=
    ⟨fun _ ↦ ((k + 1 : ℕ) : ℤ), mem_nonnegIntRaySet_iff.mpr (Int.natCast_nonneg (k + 1))⟩
  have hdist : dist xk yk < ε := by
    rw [nonUniformlyDiscreteRay_dist]
    have hx : (xk.1 0).toNat = k := Int.toNat_natCast k
    have hy : (yk.1 0).toNat = k + 1 := Int.toNat_natCast (k + 1)
    rw [hx, hy]
    have hpos : 0 < (1 / 10 : ℝ) ^ k := by positivity
    have hsub : |(1 / 10 : ℝ) ^ k - (1 / 10 : ℝ) ^ (k + 1)| < (1 / 10 : ℝ) ^ k := by
      rw [pow_succ, abs_of_nonneg (by linarith)]; linarith
    exact hsub.trans hk
  have h0 : (k : ℤ) = ((k + 1 : ℕ) : ℤ) := congrFun (congrArg Subtype.val (hsep xk yk hdist)) 0
  omega

/-- A sequence $u : \mathbb{N} \to X$ is eventually constant if $\exists m > 0,\, \forall n > m,\,
u(n) = u(m)$. -/
def IsEventuallyConstant {X : Type*} (u : ℕ → X) : Prop := ∃ m > 0, ∀ n > m, u n = u m

lemma isEventuallyConstant_def {X : Type*} (u : ℕ → X) :
    IsEventuallyConstant u = (∃ m > 0, ∀ n > m, u n = u m) := rfl

@[simp, grind =] lemma isEventuallyConstant_iff {X : Type*} {u : ℕ → X} :
    IsEventuallyConstant u ↔ ∃ m > 0, ∀ n > m, u n = u m := Iff.rfl

/-- Equivalence between `IsEventuallyConstant` and $\exists N \in \mathbb{N},\, \forall n \ge N,\,
u(n) = u(N)$. -/
theorem isEventuallyConstant_iff_exists_ge {X : Type*} {u : ℕ → X} :
    IsEventuallyConstant u ↔ ∃ N : ℕ, ∀ n ≥ N, u n = u N := by
  rw [isEventuallyConstant_iff]
  refine ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, fun n hn ↦ ?_⟩, fun ⟨N, hN⟩ ↦ ⟨N + 1, Nat.succ_pos N, fun n hn ↦ ?_⟩⟩
  · rcases eq_or_lt_of_le hn with rfl | hlt
    · rfl
    · exact hm n hlt
  · exact (hN n (by omega)).trans (hN (N + 1) (by omega)).symm

/-- Every Cauchy sequence in a uniformly discrete metric space is eventually constant. -/
theorem IsUniformlyDiscrete.isEventuallyConstant_of_cauchySeq {X : Type*} [MetricSpace X]
    (hd : IsUniformlyDiscrete X) {u : ℕ → X} (hu : CauchySeq u) : IsEventuallyConstant u := by
  obtain ⟨ε, hε, hsep⟩ := isUniformlyDiscrete_iff.mp hd
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
  exact isEventuallyConstant_iff_exists_ge.mpr ⟨N, fun n hn ↦ hsep (u n) (u N) (hN n hn N le_rfl)⟩

/-- Every uniformly discrete metric space is complete. -/
theorem IsUniformlyDiscrete.completeSpace {X : Type*} [MetricSpace X]
    (hd : IsUniformlyDiscrete X) : CompleteSpace X := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := isEventuallyConstant_iff_exists_ge.mp (hd.isEventuallyConstant_of_cauchySeq hu)
  exact ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ hN n hn⟩

/-- Every map out of a uniformly discrete metric space is metrically continuous. -/
theorem IsUniformlyDiscrete.continuous_of_any {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
    (hd : IsUniformlyDiscrete X) (f : X → Y) : Continuous f := by
  obtain ⟨ε, hε, hsep⟩ := isUniformlyDiscrete_iff.mp hd
  have _ : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
    have hball : Metric.ball x ε = {x} := by
      ext y; simp only [Metric.mem_ball, Set.mem_singleton_iff]
      exact ⟨fun hy ↦ hsep y x hy, fun hy ↦ by rw [hy, dist_self]; exact hε⟩
    rw [← hball]; exact Metric.isOpen_ball
  exact continuous_of_discreteTopology

/-! ### 3. Fixed Point Property in Digital Topology -/

/-- A simple graph $(X, \kappa)$ has the digital fixed point property (FPP) if every
$\kappa$-continuous self-map $f : X \to X$ admits a fixed point. -/
def HasDigitalFixedPointProperty {X : Type*} (κ : SimpleGraph X) : Prop :=
  ∀ f : X → X, IsKappaContinuous κ κ f → ∃ x : X, Function.IsFixedPt f x

lemma hasDigitalFixedPointProperty_def {X : Type*} (κ : SimpleGraph X) :
    HasDigitalFixedPointProperty κ =
      (∀ f : X → X, IsKappaContinuous κ κ f → ∃ x : X, Function.IsFixedPt f x) := rfl

@[simp, grind =] lemma hasDigitalFixedPointProperty_iff {X : Type*} {κ : SimpleGraph X} :
    HasDigitalFixedPointProperty κ ↔
      ∀ f : X → X, IsKappaContinuous κ κ f → ∃ x : X, Function.IsFixedPt f x := Iff.rfl

/-- Digital fixed point property specialized to a `SimpleGraph.DigitalImage`. -/
def HasImageFixedPointProperty {n : ℕ} (D : SimpleGraph.DigitalImage n) : Prop :=
  HasDigitalFixedPointProperty D.adj

lemma hasImageFixedPointProperty_def {n : ℕ} (D : SimpleGraph.DigitalImage n) :
    HasImageFixedPointProperty D = HasDigitalFixedPointProperty D.adj := rfl

@[simp, grind =] lemma hasImageFixedPointProperty_iff {n : ℕ} {D : SimpleGraph.DigitalImage n} :
    HasImageFixedPointProperty D ↔
      ∀ f : D.carrier → D.carrier, IsImageContinuous D D f →
        ∃ x : D.carrier, Function.IsFixedPt f x := Iff.rfl

lemma hasImageFixedPointProperty_iff_adj {n : ℕ} {D : SimpleGraph.DigitalImage n} :
    HasImageFixedPointProperty D ↔ HasDigitalFixedPointProperty D.adj := Iff.rfl

/-- $(X, \kappa)$ has the digital fixed point property iff $X$ is nonempty and subsingleton. -/
theorem hasDigitalFixedPointProperty_iff_nonempty_and_subsingleton {X : Type*}
    (κ : SimpleGraph X) : HasDigitalFixedPointProperty κ ↔ Nonempty X ∧ Subsingleton X := by
  classical
  constructor
  · intro hFPP
    obtain ⟨x₀, _⟩ := hFPP id (isKappaContinuous_id κ)
    refine ⟨⟨x₀⟩, ?_⟩
    by_contra hnotSub; rw [not_subsingleton_iff_nontrivial] at hnotSub
    by_cases hadjEx : ∃ u v : X, κ.Adj u v
    · obtain ⟨u, v, huv⟩ := hadjEx
      let f : X → X := fun x ↦ if x = u then v else u
      have hf_cont : IsKappaContinuous κ κ f := by
        refine isKappaContinuous_iff_adjOrEq.mpr fun x y _ ↦ ?_; dsimp only [f]; split_ifs
        · exact SimpleGraph.adjOrEq_refl κ v
        · exact SimpleGraph.adjOrEq_iff.mpr (Or.inl huv.symm)
        · exact SimpleGraph.adjOrEq_iff.mpr (Or.inl huv)
        · exact SimpleGraph.adjOrEq_refl κ u
      obtain ⟨x, hx⟩ := hFPP f hf_cont; change (if x = u then v else u) = x at hx
      split_ifs at hx with hxu
      · exact (κ.ne_of_adj huv) (hxu.symm.trans hx.symm)
      · exact hxu hx.symm
    · push Not at hadjEx
      obtain ⟨a, b, hab⟩ := exists_pair_ne X
      let f : X → X := fun x ↦ if x = a then b else a
      obtain ⟨x, hx⟩ := hFPP f
        (isKappaContinuous_iff_adjOrEq.mpr fun x y hxy ↦ False.elim (hadjEx x y hxy))
      change (if x = a then b else a) = x at hx; split_ifs at hx with hxa
      · exact hab (hxa.symm.trans hx.symm)
      · exact hxa hx.symm
  · rintro ⟨⟨x₀⟩, hsub⟩ f _; exact ⟨x₀, Subsingleton.elim (f x₀) x₀⟩

/-- $(X, \kappa)$ has the digital fixed point property iff $\#X = 1$. -/
theorem hasDigitalFixedPointProperty_iff_encard_eq_one {X : Type*} (κ : SimpleGraph X) :
    HasDigitalFixedPointProperty κ ↔ (Set.univ : Set X).encard = 1 := by
  rw [hasDigitalFixedPointProperty_iff_nonempty_and_subsingleton, Set.encard_eq_one]
  refine ⟨fun ⟨⟨x₀⟩, hsub⟩ ↦ ⟨x₀, Set.eq_singleton_iff_unique_mem.mpr
    ⟨Set.mem_univ x₀, fun y _ ↦ hsub.elim y x₀⟩⟩, fun ⟨x₀, huniv⟩ ↦ ⟨⟨x₀⟩, ⟨fun a b ↦ ?_⟩⟩⟩
  have ha : a = x₀ := Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ a)
  have hb : b = x₀ := Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ b)
  exact ha.trans hb.symm

/-- A digital image $(X, \kappa)$ has the fixed point property iff $\#X = 1$. -/
theorem hasImageFixedPointProperty_iff_encard_eq_one {n : ℕ} (D : SimpleGraph.DigitalImage n) :
    HasImageFixedPointProperty D ↔ D.carrier.encard = 1 := by
  rw [hasImageFixedPointProperty_iff_adj,
    hasDigitalFixedPointProperty_iff_nonempty_and_subsingleton, Set.encard_eq_one]
  refine ⟨fun ⟨_, hsub⟩ ↦ ?_, fun ⟨x₀, hcar⟩ ↦ ⟨inferInstance, ⟨fun a b ↦ Subtype.ext ?_⟩⟩⟩
  · obtain ⟨x₀, hx₀⟩ := D.nonempty
    exact ⟨x₀, Set.eq_singleton_iff_unique_mem.mpr
      ⟨hx₀, fun y hy ↦ congrArg Subtype.val (hsub.elim (⟨y, hy⟩ : D.carrier) ⟨x₀, hx₀⟩)⟩⟩
  · have ha : a.1 = x₀ := Set.mem_singleton_iff.mp (hcar ▸ a.2)
    have hb : b.1 = x₀ := Set.mem_singleton_iff.mp (hcar ▸ b.2)
    exact ha.trans hb.symm

/-- A uniformly discrete metric space has `TopologicalSpace.HasFixedPointProperty` iff its
underlying set is a singleton. -/
theorem IsUniformlyDiscrete.hasFixedPointProperty_iff_encard_eq_one {X : Type*} [MetricSpace X]
    (hd : IsUniformlyDiscrete X) :
    TopologicalSpace.HasFixedPointProperty X ↔ (Set.univ : Set X).encard = 1 := by
  rw [TopologicalSpace.hasFixedPointProperty_iff,
    ← hasDigitalFixedPointProperty_iff_encard_eq_one (⊤ : SimpleGraph X),
    hasDigitalFixedPointProperty_iff]
  classical
  refine ⟨fun htop f _ ↦ htop ⟨f, hd.continuous_of_any f⟩, fun hdig f ↦ hdig f ?_⟩
  refine isKappaContinuous_iff_adjOrEq.mpr fun x y _ ↦ ?_
  by_cases hxy : f x = f y
  · exact SimpleGraph.adjOrEq_iff.mpr (Or.inr hxy)
  · exact SimpleGraph.adjOrEq_iff.mpr (Or.inl hxy)

end Papers.arxiv_2512_15975
