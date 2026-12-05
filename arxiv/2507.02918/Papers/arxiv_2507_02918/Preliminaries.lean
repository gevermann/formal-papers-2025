module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Laplace Mermoud, "Attraction of the
   core and the cohesion flow", arXiv:2507.02918, https://arxiv.org/abs/2507.02918v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Bargaining
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.Algebra.Monoid


/-!
# Cooperative TU Games, Preimputation Geometry, and Balanced Collections

This module formalizes the cooperative game-theoretic and Euclidean geometric foundations for
`arXiv:2507.02918v1` ("Attraction of the core and the cohesion flow" by Dylan Laplace Mermoud):

- **Coalitions, preimputation subspace, and orthogonal coalition directions**: the finite set of
  nonempty coalitions `Coalition N`, the $(n - 1)$-dimensional preimputation subspace
  `Preimputation N = {x ∈ ℝ^N | ∑ i, x i = 0}`, the orthogonal projections `coalitionDirection N S`
  of coalition indicator vectors onto `Preimputation N`, their inner-product representation of
  coalitional payoffs, and their norm-constrained payoff maximization property.
- **Excess, core, $\varepsilon$-cores, aggrieved coalitions, and regions**: `excess`, `coreSet`,
  `epsCoreSet`, `aggrievedCoalitions`, `regionSetoid`, compactness and convexity of `coreSet` and
  `epsCoreSet`, the WLOG grand-coalition normalization `normalizeGame`, finiteness of regions, and
  equivalence with `GameTheory.InCore`.
- **Balanced collections and the Bondareva–Shapley theorem**: `IsBalancedCollection`,
  `IsUnbalancedCollection`, `IsBalancedGame`, the projected zero-sum characterization of nonempty
  balanced collections, Grabisch–Sudhölter's lemma on unbalanced aggrieved collections outside the
  core, and the Bondareva–Shapley characterization of core nonemptiness via Fourier–Motzkin duality.

## Main declarations

- `Coalition`, `grandCoalition`, `Preimputation`, `coalitionPayoff`,
  `finrank_preimputationSubspace`, `indicatorVec`, `coalitionDirection`,
  `starProjection_indicatorVec_eq_coalitionDirection`,
  `inner_coalitionDirection_eq_coalitionPayoff`, `coalitionPayoff_eq_iff_of_norm_eq`.
- `excess`, `coreSet`, `epsCoreSet`, `convex_coreSet`, `isCompact_coreSet`, `convex_epsCoreSet`,
  `isCompact_epsCoreSet`, `mem_coreSet_iff_inCore`, `normalizeGame`, `aggrievedCoalitions`,
  `aggrievedCoalitions_eq_empty_iff_mem_coreSet`, `regionSetoid`, `finite_regionQuotient`.
- `IsBalancedCollection`, `IsUnbalancedCollection`, `IsBalancedGame`,
  `isBalancedCollection_iff_exists_pos_weights_sum_eq_zero`,
  `aggrievedCoalitions_nonempty_unbalanced_of_notMem_coreSet`,
  `isBalancedGame_iff_coreSet_nonempty`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.02918v1`):
- Section 2.1: TU games, WLOG normalization $v(N) = 0$, preimputation
  subspace $X$, Remark 1 ($\dim X = n - 1$), orthogonal projections $\eta^S$, excess $e_S(x)$,
  core $C(v)$, aggrieved coalitions $\phi(x)$, regions, and finiteness of regions.
- Appendix A: balanced/unbalanced collections,
  `\label{prop: balanced-zero}` (repaired for nonempty collections), and
  `\label{prop: feasible-unbalanced}` (Grabisch–Sudhölter Lemma 8.1).
- Appendix C: $\varepsilon$-cores $C_\varepsilon(v)$ and their
  compactness and convexity (Driessen p. 22).

## Formalization Notes

- In Appendix A, the equivalence between balancedness of a
  collection $\mathcal{B} \subseteq \mathcal{N}$ and existence of positive numbers
  $\{\theta_S \mid S \in \mathcal{B}\}$ with $\sum_{S \in \mathcal{B}} \theta_S \eta^S = 0$ fails
  for $\mathcal{B} = \emptyset$, where the empty sum vanishes vacuously while $\emptyset$ is not
  balanced. Formalized with `ℬ.Nonempty` in
  `isBalancedCollection_iff_exists_pos_weights_sum_eq_zero` (with the $\mathcal{B} = \emptyset$
  counterexample in `ErrataCounterexamples.lean`).
-/

@[expose] public section

open Filter Finset Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2507_02918

section CoalitionsAndSubspace

/-- The type of nonempty finite coalitions `S ⊆ N` on a player type `N`. -/
abbrev Coalition (N : Type*) : Type _ :=
  {S : Finset N // S.Nonempty}

/-- The grand coalition consisting of all players in a nonempty finite player set `N`. -/
def grandCoalition (N : Type*) [Fintype N] [Nonempty N] : Coalition N :=
  ⟨Finset.univ, Finset.univ_nonempty⟩

/-- Definitional equality for `grandCoalition`. -/
lemma grandCoalition_def (N : Type*) [Fintype N] [Nonempty N] :
    grandCoalition N = ⟨Finset.univ, Finset.univ_nonempty⟩ := rfl

@[simp, grind =]
lemma coe_grandCoalition (N : Type*) [Fintype N] [Nonempty N] :
    ((grandCoalition N : Coalition N) : Finset N) = Finset.univ := rfl

/-- The linear subspace `X = {x ∈ ℝ^N | ∑ i, x i = 0}` of preimputations (or side payments) in
`EuclideanSpace ℝ N`, equipped with the induced Euclidean inner product. -/
def preimputationSubspace (N : Type*) [Fintype N] :
    Submodule ℝ (EuclideanSpace ℝ N) where
  carrier := {x : EuclideanSpace ℝ N | ∑ i : N, x i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy, add_zero]
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hx ⊢
    rw [hx, mul_zero]

/-- The Hilbert space `X` of preimputations for a finite player set `N`. -/
abbrev Preimputation (N : Type*) [Fintype N] : Type _ :=
  preimputationSubspace N

/-- Definitional equality for `preimputationSubspace`. -/
lemma preimputationSubspace_def (N : Type*) [Fintype N] :
    (preimputationSubspace N : Set (EuclideanSpace ℝ N)) =
      {x : EuclideanSpace ℝ N | ∑ i : N, x i = 0} := rfl

section PreimputationAPI

variable {N : Type*} [Fintype N]

@[simp, grind =]
lemma mem_preimputationSubspace_iff {x : EuclideanSpace ℝ N} :
    x ∈ preimputationSubspace N ↔ ∑ i : N, x i = 0 := Iff.rfl

@[simp, grind =]
lemma sum_coe_preimputation (x : Preimputation N) :
    ∑ i : N, (x : EuclideanSpace ℝ N) i = 0 := x.2

/-- Total payment `x(S) = ∑ i ∈ S, x_i` allocated to a coalition `S` by a preimputation `x`. -/
def coalitionPayoff (x : Preimputation N) (S : Finset N) : ℝ :=
  ∑ i ∈ S, (x : EuclideanSpace ℝ N) i

/-- Definitional equality for `coalitionPayoff`. -/
lemma coalitionPayoff_def (x : Preimputation N) (S : Finset N) :
    coalitionPayoff x S = ∑ i ∈ S, (x : EuclideanSpace ℝ N) i := rfl

@[simp, grind =]
lemma coalitionPayoff_empty (x : Preimputation N) : coalitionPayoff x ∅ = 0 := by
  simp [coalitionPayoff_def]

@[simp, grind =]
lemma coalitionPayoff_univ (x : Preimputation N) : coalitionPayoff x Finset.univ = 0 := by
  simp [coalitionPayoff_def]

@[simp]
lemma coalitionPayoff_add (x y : Preimputation N) (S : Finset N) :
    coalitionPayoff (x + y) S = coalitionPayoff x S + coalitionPayoff y S := by
  simp [coalitionPayoff_def, Finset.sum_add_distrib]

@[simp]
lemma coalitionPayoff_smul (c : ℝ) (x : Preimputation N) (S : Finset N) :
    coalitionPayoff (c • x) S = c * coalitionPayoff x S := by
  simp [coalitionPayoff_def, Finset.mul_sum]

@[simp]
lemma coalitionPayoff_neg (x : Preimputation N) (S : Finset N) :
    coalitionPayoff (-x) S = -coalitionPayoff x S := by
  simp [coalitionPayoff_def]

@[simp]
lemma coalitionPayoff_sub (x y : Preimputation N) (S : Finset N) :
    coalitionPayoff (x - y) S = coalitionPayoff x S - coalitionPayoff y S := by
  simp [coalitionPayoff_def, Finset.sum_sub_distrib]

/-- For a nonempty finite player set `N`, the preimputation subspace `X` has real dimension
`|N| - 1`. -/
theorem finrank_preimputationSubspace [Nonempty N] :
    Module.finrank ℝ (Preimputation N) = Fintype.card N - 1 := by
  classical
  let sumLM : EuclideanSpace ℝ N →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i : N, x i
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [Finset.mul_sum] }
  have hker : LinearMap.ker sumLM = preimputationSubspace N := by
    ext x; rfl
  have hsurj : Function.Surjective sumLM := by
    obtain ⟨i₀⟩ := ‹Nonempty N›
    intro r
    refine ⟨r • EuclideanSpace.single i₀ (1 : ℝ), ?_⟩
    simp [sumLM]
  have hrange : LinearMap.range sumLM = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker sumLM
  rw [hrange, finrank_top, Module.finrank_self, hker, finrank_euclideanSpace] at hrk
  change Module.finrank ℝ ↥(preimputationSubspace N) = Fintype.card N - 1
  exact Nat.eq_sub_of_add_eq' hrk

end PreimputationAPI

/-- Indicator vector `1^S ∈ ℝ^N` of a finite coalition `S ⊆ N`. -/
noncomputable def indicatorVec (N : Type*) (S : Finset N) : EuclideanSpace ℝ N :=
  WithLp.toLp 2 ((S : Set N).indicator fun _ ↦ (1 : ℝ))

/-- Definitional equality for `indicatorVec`. -/
lemma indicatorVec_def (N : Type*) (S : Finset N) :
    indicatorVec N S = WithLp.toLp 2 ((S : Set N).indicator fun _ ↦ (1 : ℝ)) := rfl

@[simp, grind =]
lemma indicatorVec_apply (N : Type*) (S : Finset N) (i : N) :
    indicatorVec N S i = (S : Set N).indicator (fun _ ↦ (1 : ℝ)) i := rfl

/-- The all-ones vector `1^N ∈ ℝ^N`. -/
def allOnesVec (N : Type*) : EuclideanSpace ℝ N :=
  WithLp.toLp 2 (fun _ : N ↦ (1 : ℝ))

/-- Definitional equality for `allOnesVec`. -/
lemma allOnesVec_def (N : Type*) :
    allOnesVec N = WithLp.toLp 2 (fun _ : N ↦ (1 : ℝ)) := rfl

@[simp, grind =]
lemma allOnesVec_apply (N : Type*) (i : N) :
    allOnesVec N i = 1 := rfl

/-- The indicator vector of the full player set `Finset.univ` equals `allOnesVec N`. -/
lemma indicatorVec_univ (N : Type*) [Fintype N] :
    indicatorVec N Finset.univ = allOnesVec N := by
  ext i; simp

/-- The coalition direction vector `η^S = 1^S - (|S| / |N|) 1^N ∈ X`, the orthogonal projection of
the indicator vector `1^S` onto the preimputation subspace `X`. -/
noncomputable def coalitionDirection (N : Type*) [Fintype N] [Nonempty N] (S : Finset N) :
    Preimputation N :=
  ⟨WithLp.toLp 2 (fun i ↦
      (S : Set N).indicator (fun _ ↦ (1 : ℝ)) i - (S.card : ℝ) / (Fintype.card N : ℝ)),
    by
      have hn : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [mem_preimputationSubspace_iff, Finset.sum_sub_distrib,
        Finset.sum_indicator_subset _ (Finset.subset_univ S), Finset.sum_const,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one,
        mul_div_cancel₀ _ hn, sub_self]⟩

/-- Definitional equality for `coalitionDirection`. -/
lemma coalitionDirection_def (N : Type*) [Fintype N] [Nonempty N] (S : Finset N) :
    (coalitionDirection N S : EuclideanSpace ℝ N) =
      WithLp.toLp 2 (fun i ↦
        (S : Set N).indicator (fun _ ↦ (1 : ℝ)) i - (S.card : ℝ) / (Fintype.card N : ℝ)) := rfl

@[simp, grind =]
lemma coalitionDirection_apply (N : Type*) [Fintype N] [Nonempty N] (S : Finset N) (i : N) :
    (coalitionDirection N S : EuclideanSpace ℝ N) i =
      (S : Set N).indicator (fun _ ↦ (1 : ℝ)) i - (S.card : ℝ) / (Fintype.card N : ℝ) := rfl

@[simp]
lemma coalitionDirection_univ (N : Type*) [Fintype N] [Nonempty N] :
    coalitionDirection N Finset.univ = 0 := by
  ext i
  have hn : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hn]

@[simp]
lemma coalitionDirection_empty (N : Type*) [Fintype N] [Nonempty N] :
    coalitionDirection N ∅ = 0 := by
  ext i
  simp

section CoalitionDirectionProperties

variable {N : Type*} [Fintype N]

/-- `coalitionDirection N S` is the orthogonal projection of `indicatorVec N S` onto
`preimputationSubspace N`. -/
theorem starProjection_indicatorVec_eq_coalitionDirection [Nonempty N] (S : Finset N) :
    Submodule.starProjection (preimputationSubspace N) (indicatorVec N S) =
      coalitionDirection N S := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (coalitionDirection N S).2 fun y hy ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, PiLp.sub_apply, indicatorVec_apply,
    coalitionDirection_apply, sub_sub_cancel]
  have hsum : ∑ i : N, y i = 0 := hy
  rw [← Finset.sum_mul, hsum, zero_mul]

/-- For every preimputation `x ∈ X` and coalition `S`, `x(S) = ⟪x, η^S⟫`. -/
@[grind =]
theorem inner_coalitionDirection_eq_coalitionPayoff [Nonempty N]
    (x : Preimputation N) (S : Finset N) :
    ⟪x, coalitionDirection N S⟫_ℝ = coalitionPayoff x S := by
  change ⟪(x : EuclideanSpace ℝ N), (coalitionDirection N S : EuclideanSpace ℝ N)⟫_ℝ =
    coalitionPayoff x S
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, coalitionDirection_apply, sub_mul,
    Finset.sum_sub_distrib]
  have h1 : ∑ i : N, (S : Set N).indicator (fun _ ↦ (1 : ℝ)) i *
      (x : EuclideanSpace ℝ N) i = coalitionPayoff x S := by
    have hind : ∀ i : N, (S : Set N).indicator (fun _ ↦ (1 : ℝ)) i *
        (x : EuclideanSpace ℝ N) i =
        (S : Set N).indicator (fun j ↦ (x : EuclideanSpace ℝ N) j) i := fun i ↦ by
      by_cases hi : i ∈ S <;> simp [hi]
    simp_rw [hind]
    rw [Finset.sum_indicator_subset _ (Finset.subset_univ S), coalitionPayoff_def]
  have h2 : ∑ i : N, ((S.card : ℝ) / (Fintype.card N : ℝ)) *
      (x : EuclideanSpace ℝ N) i = 0 := by
    rw [← Finset.mul_sum, sum_coe_preimputation, mul_zero]
  rw [h1, h2, sub_zero]

/-- Squared Euclidean norm of `η^S`: `‖η^S‖^2 = |S| (1 - |S| / |N|)`. -/
theorem norm_sq_coalitionDirection [Nonempty N] (S : Finset N) :
    ‖coalitionDirection N S‖ ^ 2 =
      (S.card : ℝ) * (1 - (S.card : ℝ) / (Fintype.card N : ℝ)) := by
  rw [← real_inner_self_eq_norm_sq, inner_coalitionDirection_eq_coalitionPayoff,
    coalitionPayoff_def]
  have hconst : ∀ i ∈ S, (coalitionDirection N S : EuclideanSpace ℝ N) i =
      1 - (S.card : ℝ) / (Fintype.card N : ℝ) := fun i hi ↦ by
    simp [coalitionDirection_apply, hi]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- Among preimputations of the same norm as `η^S`, `η^S` maximizes the payment `y(S)`. -/
theorem coalitionPayoff_le_of_norm_eq [Nonempty N] (S : Finset N)
    {y : Preimputation N} (hy : ‖y‖ = ‖coalitionDirection N S‖) :
    coalitionPayoff y S ≤ coalitionPayoff (coalitionDirection N S) S := by
  calc
    coalitionPayoff y S = ⟪y, coalitionDirection N S⟫_ℝ :=
      (inner_coalitionDirection_eq_coalitionPayoff y S).symm
    _ ≤ ‖y‖ * ‖coalitionDirection N S‖ := real_inner_le_norm y (coalitionDirection N S)
    _ = ‖coalitionDirection N S‖ ^ 2 := by rw [hy, sq]
    _ = ⟪coalitionDirection N S, coalitionDirection N S⟫_ℝ :=
      (real_inner_self_eq_norm_sq (coalitionDirection N S)).symm
    _ = coalitionPayoff (coalitionDirection N S) S :=
      inner_coalitionDirection_eq_coalitionPayoff (coalitionDirection N S) S

/-- Among preimputations of the same norm as `η^S`, `η^S` is the unique maximizer of `y(S)`. -/
theorem coalitionPayoff_eq_iff_of_norm_eq [Nonempty N] (S : Finset N)
    {y : Preimputation N} (hy : ‖y‖ = ‖coalitionDirection N S‖) :
    coalitionPayoff y S = coalitionPayoff (coalitionDirection N S) S ↔
      y = coalitionDirection N S := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [← inner_coalitionDirection_eq_coalitionPayoff y S,
    ← inner_coalitionDirection_eq_coalitionPayoff (coalitionDirection N S) S,
    real_inner_self_eq_norm_sq] at h
  have hnorm : ‖y - coalitionDirection N S‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hy, h]
    ring
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hnorm
  exact hnorm

end CoalitionDirectionProperties

end CoalitionsAndSubspace

section ToFinsetGame

variable {N : Type*}

/-- Extending a coalition function `v : Coalition N → ℝ` to `Finset N → ℝ` by `0` on `∅`. -/
noncomputable def toFinsetGame (v : Coalition N → ℝ) (S : Finset N) : ℝ :=
  by classical exact if h : S.Nonempty then v ⟨S, h⟩ else 0

/-- Definitional equality for `toFinsetGame`. -/
lemma toFinsetGame_def (v : Coalition N → ℝ) (S : Finset N) :
    toFinsetGame v S = by classical exact if h : S.Nonempty then v ⟨S, h⟩ else 0 := rfl

@[simp]
lemma toFinsetGame_empty (v : Coalition N → ℝ) : toFinsetGame v ∅ = 0 := by
  classical
  simp [toFinsetGame_def]

@[simp]
lemma toFinsetGame_coe (v : Coalition N → ℝ) (S : Coalition N) :
    toFinsetGame v S.1 = v S := by
  classical
  simp [toFinsetGame_def, S.2]

end ToFinsetGame

section ExcessCoreAndRegions

variable {N : Type*} [Fintype N]

/-- Excess `e_S(x) = v(S) - x(S)` of a coalition `S ∈ N` at a preimputation `x ∈ X`. -/
def excess (v : Coalition N → ℝ) (x : Preimputation N) (S : Coalition N) : ℝ :=
  v S - coalitionPayoff x S.1

/-- Definitional equality for `excess`. -/
lemma excess_def (v : Coalition N → ℝ) (x : Preimputation N) (S : Coalition N) :
    excess v x S = v S - coalitionPayoff x S.1 := rfl

@[simp, grind =]
lemma excess_apply (v : Coalition N → ℝ) (x : Preimputation N) (S : Coalition N) :
    excess v x S = v S - ∑ i ∈ S.1, (x : EuclideanSpace ℝ N) i := rfl

lemma continuous_excess (v : Coalition N → ℝ) (S : Coalition N) :
    Continuous fun x : Preimputation N ↦ excess v x S := by
  unfold excess coalitionPayoff
  refine continuous_const.sub (continuous_finsetSum (M := ℝ) S.1 fun i _ ↦ ?_)
  exact (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

/-- The core `C(v) = {x ∈ X | ∀ S ∈ N, e_S(x) ≤ 0}` of a TU game `(N, v)`. -/
def coreSet (v : Coalition N → ℝ) : Set (Preimputation N) :=
  {x : Preimputation N | ∀ S : Coalition N, excess v x S ≤ 0}

/-- Definitional equality for `coreSet`. -/
lemma coreSet_def (v : Coalition N → ℝ) :
    coreSet v = {x : Preimputation N | ∀ S : Coalition N, excess v x S ≤ 0} := rfl

@[simp, grind =]
lemma mem_coreSet_iff {v : Coalition N → ℝ} {x : Preimputation N} :
    x ∈ coreSet v ↔ ∀ S : Coalition N, excess v x S ≤ 0 := Iff.rfl

/-- The `ε`-core `C_ε(v) = {x ∈ X | ∀ S ∈ N \ {N}, x(S) ≥ v(S) - ε}`. -/
def epsCoreSet (v : Coalition N → ℝ) (ε : ℝ) : Set (Preimputation N) :=
  {x : Preimputation N | ∀ S : Coalition N, S.1 ≠ Finset.univ →
    v S - ε ≤ coalitionPayoff x S.1}

/-- Definitional equality for `epsCoreSet`. -/
lemma epsCoreSet_def (v : Coalition N → ℝ) (ε : ℝ) :
    epsCoreSet v ε = {x : Preimputation N | ∀ S : Coalition N, S.1 ≠ Finset.univ →
      v S - ε ≤ coalitionPayoff x S.1} := rfl

@[simp, grind =]
lemma mem_epsCoreSet_iff {v : Coalition N → ℝ} {ε : ℝ} {x : Preimputation N} :
    x ∈ epsCoreSet v ε ↔
      ∀ S : Coalition N, S.1 ≠ Finset.univ → v S - ε ≤ coalitionPayoff x S.1 := Iff.rfl

lemma coreSet_subset_epsCoreSet_zero (v : Coalition N → ℝ) :
    coreSet v ⊆ epsCoreSet v 0 := by
  intro x hx S _
  have hS := hx S
  rw [excess_def] at hS
  linarith

/-- The core `C(v)` is convex. -/
theorem convex_coreSet (v : Coalition N → ℝ) : Convex ℝ (coreSet v) := by
  intro x hx y hy a b ha hb hab S
  rw [mem_coreSet_iff] at hx hy
  have hxS := hx S
  have hyS := hy S
  simp only [excess_def, coalitionPayoff_add, coalitionPayoff_smul] at hxS hyS ⊢
  nlinarith [mul_le_mul_of_nonneg_left hxS ha, mul_le_mul_of_nonneg_left hyS hb,
    show a * v S + b * v S = v S by linear_combination v S * hab]

/-- The core `C(v)` is closed in `Preimputation N`. -/
theorem isClosed_coreSet (v : Coalition N → ℝ) : IsClosed (coreSet v) := by
  have hset : coreSet v = ⋂ S : Coalition N, {x : Preimputation N | excess v x S ≤ 0} := by
    ext x; simp
  rw [hset]
  exact isClosed_iInter fun S ↦ isClosed_le (continuous_excess v S) continuous_const

/-- The `ε`-core `C_ε(v)` is convex for every `ε ∈ ℝ`. -/
theorem convex_epsCoreSet (v : Coalition N → ℝ) (ε : ℝ) : Convex ℝ (epsCoreSet v ε) := by
  intro x hx y hy a b ha hb hab S hS
  have hxS := hx S hS
  have hyS := hy S hS
  simp only [coalitionPayoff_add, coalitionPayoff_smul]
  nlinarith [mul_le_mul_of_nonneg_left hxS ha, mul_le_mul_of_nonneg_left hyS hb,
    show a * (v S - ε) + b * (v S - ε) = v S - ε by linear_combination (v S - ε) * hab]

/-- The `ε`-core `C_ε(v)` is closed in `Preimputation N` for every `ε ∈ ℝ`. -/
theorem isClosed_epsCoreSet (v : Coalition N → ℝ) (ε : ℝ) : IsClosed (epsCoreSet v ε) := by
  have hset : epsCoreSet v ε =
      ⋂ (S : Coalition N) (_ : S.1 ≠ Finset.univ),
        {x : Preimputation N | v S - ε ≤ coalitionPayoff x S.1} := by
    ext x; simp
  rw [hset]
  exact isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (by unfold coalitionPayoff; fun_prop)

/-- The `ε`-core `C_ε(v)` is bounded in `Preimputation N` for every `ε ∈ ℝ`. -/
theorem isBounded_epsCoreSet [Nonempty N] (v : Coalition N → ℝ) (ε : ℝ) :
    Bornology.IsBounded (epsCoreSet v ε) := by
  classical
  by_cases hnt : Nontrivial N
  · have hsing_ne : ∀ i : N, ({i} : Finset N) ≠ Finset.univ := fun i heq ↦ by
      obtain ⟨j, hj⟩ := exists_ne i
      exact hj (Finset.mem_singleton.mp (heq ▸ Finset.mem_univ j))
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun i : N ↦ v ⟨{i}, Finset.singleton_nonempty i⟩ - ε)
    have hm_le : ∀ x ∈ epsCoreSet v ε, ∀ i : N, m ≤ (x : EuclideanSpace ℝ N) i := by
      intro x hx i
      have h1 : m ≤ v ⟨{i}, Finset.singleton_nonempty i⟩ - ε :=
        Finset.inf'_le (fun j : N ↦ v ⟨{j}, Finset.singleton_nonempty j⟩ - ε) (Finset.mem_univ i)
      have h2 : v ⟨{i}, Finset.singleton_nonempty i⟩ - ε ≤ (x : EuclideanSpace ℝ N) i := by
        simpa [coalitionPayoff_def] using hx ⟨{i}, Finset.singleton_nonempty i⟩ (hsing_ne i)
      exact h1.trans h2
    have h_le_top : ∀ x ∈ epsCoreSet v ε, ∀ i : N,
        (x : EuclideanSpace ℝ N) i ≤ -((Fintype.card N : ℝ) - 1) * m := by
      intro x hx i
      have hsum : ∑ j ∈ Finset.univ.erase i, (x : EuclideanSpace ℝ N) j =
          -(x : EuclideanSpace ℝ N) i := by
        have hadd := Finset.add_sum_erase Finset.univ (fun j : N ↦ (x : EuclideanSpace ℝ N) j)
          (Finset.mem_univ i)
        rw [sum_coe_preimputation] at hadd
        linarith
      have hlow : ((Fintype.card N : ℝ) - 1) * m ≤
          ∑ j ∈ Finset.univ.erase i, (x : EuclideanSpace ℝ N) j := by
        calc
          ((Fintype.card N : ℝ) - 1) * m
              = ((Finset.univ.erase i).card : ℝ) * m := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                  Nat.cast_sub Fintype.card_pos, Nat.cast_one]
          _ = ∑ _j ∈ Finset.univ.erase i, m := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.univ.erase i, (x : EuclideanSpace ℝ N) j :=
              Finset.sum_le_sum fun j _ ↦ hm_le x hx j
      linarith
    let B : ℝ := max |m| |((Fintype.card N : ℝ) - 1) * m|
    refine (Metric.isBounded_iff_subset_closedBall (0 : Preimputation N)).mpr
      ⟨Real.sqrt (Fintype.card N) * B, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(x : EuclideanSpace ℝ N)‖ ≤ Real.sqrt (Fintype.card N) * B
    have hcoord : ∀ i : N, ‖(x : EuclideanSpace ℝ N) i‖ ≤ B := fun i ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have h1 := hm_le x hx i
      have h2 := h_le_top x hx i
      have hB1 : |m| ≤ B := le_max_left _ _
      have hB2 : |((Fintype.card N : ℝ) - 1) * m| ≤ B := le_max_right _ _
      constructor
      · linarith [neg_abs_le m]
      · linarith [le_abs_self (-(((Fintype.card N : ℝ) - 1) * m)),
          abs_neg (((Fintype.card N : ℝ) - 1) * m)]
    have hB : 0 ≤ B := le_max_of_le_left (abs_nonneg m)
    calc
      ‖(x : EuclideanSpace ℝ N)‖
          = Real.sqrt (∑ i : N, ‖(x : EuclideanSpace ℝ N) i‖ ^ 2) :=
            EuclideanSpace.norm_eq (x : EuclideanSpace ℝ N)
      _ ≤ Real.sqrt (∑ _i : N, B ^ 2) := by
          gcongr with i
          exact hcoord i
      _ = Real.sqrt ((Fintype.card N : ℝ) * B ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = Real.sqrt (Fintype.card N) * B := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine (Metric.isBounded_iff_subset_closedBall (0 : Preimputation N)).mpr ⟨0, fun x _ ↦ ?_⟩
    have hx0 : x = 0 := by
      ext i
      have hsum := sum_coe_preimputation x
      rw [Finset.sum_eq_single i (fun j _ hj ↦ absurd (Subsingleton.elim j i) hj)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hsum
      simpa using hsum
    simp [hx0]

/-- The `ε`-core `C_ε(v)` is compact for every `ε ∈ ℝ`. -/
theorem isCompact_epsCoreSet [Nonempty N] (v : Coalition N → ℝ) (ε : ℝ) :
    IsCompact (epsCoreSet v ε) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_epsCoreSet v ε) (isBounded_epsCoreSet v ε)

/-- The core `C(v)` is compact. -/
theorem isCompact_coreSet [Nonempty N] (v : Coalition N → ℝ) :
    IsCompact (coreSet v) :=
  (isCompact_epsCoreSet v 0).of_isClosed_subset (isClosed_coreSet v)
    (coreSet_subset_epsCoreSet_zero v)

/-- Bridge between `coreSet v` and `GameTheory.InCore` when `v(N) = 0`. -/
theorem mem_coreSet_iff_inCore [Nonempty N] {v : Coalition N → ℝ}
    (hvN : v (grandCoalition N) = 0) {x : Preimputation N} :
    x ∈ coreSet v ↔ GameTheory.InCore (toFinsetGame v) (x : EuclideanSpace ℝ N) := by
  rw [mem_coreSet_iff, GameTheory.inCore_iff]
  have hgrand : toFinsetGame v Finset.univ = 0 :=
    (toFinsetGame_coe v (grandCoalition N)).trans hvN
  rw [hgrand]
  refine ⟨fun h ↦ ⟨sum_coe_preimputation x, fun C ↦ ?_⟩, fun ⟨_, h⟩ S ↦ ?_⟩
  · by_cases hC : C.Nonempty
    · have hS := h ⟨C, hC⟩
      rw [excess_def, coalitionPayoff_def] at hS
      rw [toFinsetGame_coe v ⟨C, hC⟩]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hC]
      simp
  · have hC := h S.1
    rw [toFinsetGame_coe v S] at hC
    rw [excess_def, coalitionPayoff_def]
    linarith

/-- WLOG normalization `v'(S) = v(S) - (|S| / |N|) v(N)` reducing any TU game to `v'(N) = 0`. -/
noncomputable def normalizeGame (v : Coalition N → ℝ) [Nonempty N] (S : Coalition N) : ℝ :=
  v S - (S.1.card : ℝ) / (Fintype.card N : ℝ) * v (grandCoalition N)

/-- Definitional equality for `normalizeGame`. -/
lemma normalizeGame_def (v : Coalition N → ℝ) [Nonempty N] (S : Coalition N) :
    normalizeGame v S = v S - (S.1.card : ℝ) / (Fintype.card N : ℝ) * v (grandCoalition N) := rfl

@[simp]
lemma normalizeGame_grandCoalition (v : Coalition N → ℝ) [Nonempty N] :
    normalizeGame v (grandCoalition N) = 0 := by
  have hn : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [normalizeGame_def, hn]

/-- Translation correspondence between `GameTheory.InCore (toFinsetGame v)` and
`coreSet (normalizeGame v)`. -/
theorem mem_coreSet_normalizeGame_iff [Nonempty N] (v : Coalition N → ℝ) (x : Preimputation N) :
    x ∈ coreSet (normalizeGame v) ↔
      GameTheory.InCore (toFinsetGame v)
        ((x : EuclideanSpace ℝ N) +
          (v (grandCoalition N) / (Fintype.card N : ℝ)) • allOnesVec N) := by
  have hn : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mem_coreSet_iff, GameTheory.inCore_iff]
  have hsum_allOnes : ∑ i : N, ((x : EuclideanSpace ℝ N) +
      (v (grandCoalition N) / (Fintype.card N : ℝ)) • allOnesVec N) i =
      toFinsetGame v Finset.univ := by
    simp only [PiLp.add_apply, PiLp.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one,
      Finset.sum_add_distrib, sum_coe_preimputation, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, zero_add]
    rw [mul_div_cancel₀ _ hn]
    exact (toFinsetGame_coe v (grandCoalition N)).symm
  refine ⟨fun h ↦ ⟨hsum_allOnes, fun C ↦ ?_⟩, fun ⟨_, h⟩ S ↦ ?_⟩
  · by_cases hC : C.Nonempty
    · have hS := h ⟨C, hC⟩
      rw [excess_def, normalizeGame_def, coalitionPayoff_def] at hS
      rw [toFinsetGame_coe v ⟨C, hC⟩]
      simp only [Pi.add_apply, Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hmul : (C.card : ℝ) / (Fintype.card N : ℝ) * v (grandCoalition N) =
          (C.card : ℝ) * (v (grandCoalition N) / (Fintype.card N : ℝ)) := by ring
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hC]
      simp
  · have hC := h S.1
    rw [toFinsetGame_coe v S] at hC
    simp only [Pi.add_apply, Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hC
    rw [excess_def, normalizeGame_def, coalitionPayoff_def]
    have hmul : (S.1.card : ℝ) / (Fintype.card N : ℝ) * v (grandCoalition N) =
        (S.1.card : ℝ) * (v (grandCoalition N) / (Fintype.card N : ℝ)) := by ring
    linarith

/-- The set `φ(x) = {S ∈ N | e_S(x) > 0}` of aggrieved coalitions at a preimputation `x`. -/
noncomputable def aggrievedCoalitions (v : Coalition N → ℝ) (x : Preimputation N) :
    Finset (Coalition N) :=
  by classical exact Finset.univ.filter fun S ↦ 0 < excess v x S

/-- Definitional equality for `aggrievedCoalitions`. -/
lemma aggrievedCoalitions_def (v : Coalition N → ℝ) (x : Preimputation N) :
    aggrievedCoalitions v x =
      by classical exact Finset.univ.filter fun S ↦ 0 < excess v x S := rfl

@[simp, grind =]
lemma mem_aggrievedCoalitions_iff {v : Coalition N → ℝ} {x : Preimputation N}
    {S : Coalition N} :
    S ∈ aggrievedCoalitions v x ↔ 0 < excess v x S := by
  classical
  simp [aggrievedCoalitions_def]

/-- The core `C(v)` is precisely the set of preimputations with no aggrieved coalitions. -/
theorem aggrievedCoalitions_eq_empty_iff_mem_coreSet {v : Coalition N → ℝ} {x : Preimputation N} :
    aggrievedCoalitions v x = ∅ ↔ x ∈ coreSet v := by
  simp [Finset.eq_empty_iff_forall_notMem]

/-- Equivalence relation `x ~_φ y` on `X` given by `φ(x) = φ(y)`, whose equivalence classes are
the regions of `X`. -/
def regionSetoid (v : Coalition N → ℝ) : Setoid (Preimputation N) where
  r x y := aggrievedCoalitions v x = aggrievedCoalitions v y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- There are only finitely many regions of `X` induced by `φ`. -/
theorem finite_regionQuotient (v : Coalition N → ℝ) :
    Finite (Quotient (regionSetoid v)) := by
  let f : Quotient (regionSetoid v) → Finset (Coalition N) :=
    Quotient.lift (aggrievedCoalitions v) fun _ _ h ↦ h
  have hf : Function.Injective f := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.ind with
    | _ x =>
      induction q₂ using Quotient.ind with
      | _ y => exact Quotient.sound hq
  exact Finite.of_injective f hf

/-- A collection `ℱ` of nonempty coalitions is feasible for `(N, v)` if `ℱ = φ(x)` for some
preimputation `x ∈ X` (Grabisch–Sudhölter). -/
def IsFeasibleCollection (v : Coalition N → ℝ) (ℱ : Finset (Coalition N)) : Prop :=
  ∃ x : Preimputation N, aggrievedCoalitions v x = ℱ

/-- Definitional equality for `IsFeasibleCollection`. -/
lemma isFeasibleCollection_def (v : Coalition N → ℝ) (ℱ : Finset (Coalition N)) :
    IsFeasibleCollection v ℱ = ∃ x : Preimputation N, aggrievedCoalitions v x = ℱ := rfl

@[simp, grind =]
lemma isFeasibleCollection_iff {v : Coalition N → ℝ} {ℱ : Finset (Coalition N)} :
    IsFeasibleCollection v ℱ ↔ ∃ x : Preimputation N, aggrievedCoalitions v x = ℱ := Iff.rfl

/-- There are only finitely many feasible collections of coalitions. -/
theorem finite_setOf_isFeasibleCollection (v : Coalition N → ℝ) :
    ({ℱ : Finset (Coalition N) | IsFeasibleCollection v ℱ}).Finite :=
  Set.toFinite _

end ExcessCoreAndRegions

section BalancedCollections

variable {N : Type*}

/-- A collection `ℬ ⊆ N` of nonempty coalitions is balanced if there exist positive weights
`(λ_S)_{S ∈ ℬ}` such that `∑ S ∈ ℬ, λ_S 1^S = 1^N`. -/
noncomputable def IsBalancedCollection (ℬ : Finset (Coalition N)) : Prop :=
  ∃ lam : Coalition N → ℝ, (∀ S ∈ ℬ, 0 < lam S) ∧
    ∑ S ∈ ℬ, lam S • indicatorVec N S.1 = allOnesVec N

/-- Definitional equality for `IsBalancedCollection`. -/
lemma isBalancedCollection_def (ℬ : Finset (Coalition N)) :
    IsBalancedCollection ℬ =
      (∃ lam : Coalition N → ℝ, (∀ S ∈ ℬ, 0 < lam S) ∧
        ∑ S ∈ ℬ, lam S • indicatorVec N S.1 = allOnesVec N) := rfl

/-- A collection `𝒞 ⊆ N` is unbalanced if it contains no balanced subcollection. -/
noncomputable def IsUnbalancedCollection (𝒞 : Finset (Coalition N)) : Prop :=
  ∀ ℬ ⊆ 𝒞, ¬ IsBalancedCollection ℬ

/-- Definitional equality for `IsUnbalancedCollection`. -/
lemma isUnbalancedCollection_def (𝒞 : Finset (Coalition N)) :
    IsUnbalancedCollection 𝒞 = (∀ ℬ ⊆ 𝒞, ¬ IsBalancedCollection ℬ) := rfl

section NonemptyBalancedCollections

variable [Nonempty N]

/-- Every balanced collection of coalitions is nonempty. -/
theorem IsBalancedCollection.nonempty {ℬ : Finset (Coalition N)} (hℬ : IsBalancedCollection ℬ) :
    ℬ.Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  obtain ⟨lam, -, hsum⟩ := hℬ
  rw [hempty, Finset.sum_empty] at hsum
  obtain ⟨i₀⟩ := ‹Nonempty N›
  have h0 := congrArg (fun u : EuclideanSpace ℝ N ↦ u i₀) hsum
  simp at h0

variable [Fintype N]

/-- A nonempty collection `ℬ ⊆ N` is balanced if and only if there exist positive numbers
`(θ_S)_{S ∈ ℬ}` such that `∑ S ∈ ℬ, θ_S η^S = 0`. -/
theorem isBalancedCollection_iff_exists_pos_weights_sum_eq_zero
    {ℬ : Finset (Coalition N)} (hℬ : ℬ.Nonempty) :
    IsBalancedCollection ℬ ↔
      ∃ theta : Coalition N → ℝ, (∀ S ∈ ℬ, 0 < theta S) ∧
        ∑ S ∈ ℬ, theta S • coalitionDirection N S.1 = 0 := by
  constructor
  · rintro ⟨lam, hpos, hsum⟩
    refine ⟨lam, hpos, ?_⟩
    have hproj : Submodule.starProjection (preimputationSubspace N)
        (∑ S ∈ ℬ, lam S • indicatorVec N S.1) =
        Submodule.starProjection (preimputationSubspace N) (allOnesVec N) :=
      congrArg (Submodule.starProjection (preimputationSubspace N)) hsum
    rw [map_sum] at hproj
    simp only [map_smul, starProjection_indicatorVec_eq_coalitionDirection] at hproj
    have hall : (Submodule.starProjection (preimputationSubspace N) (allOnesVec N) :
        EuclideanSpace ℝ N) = 0 := by
      rw [← indicatorVec_univ N, starProjection_indicatorVec_eq_coalitionDirection,
        coalitionDirection_univ, ZeroMemClass.coe_zero]
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    simp_rw [Submodule.coe_smul]
    exact hproj.trans hall
  · rintro ⟨theta, hpos, hsum⟩
    let α : ℝ := ∑ S ∈ ℬ, theta S * ((S.1.card : ℝ) / (Fintype.card N : ℝ))
    obtain ⟨S₀, hS₀⟩ := hℬ
    have hS₀_card : (0 : ℝ) < S₀.1.card := Nat.cast_pos.mpr S₀.2.card_pos
    have hN_card : (0 : ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
    have hterm_pos : 0 < theta S₀ * ((S₀.1.card : ℝ) / (Fintype.card N : ℝ)) :=
      mul_pos (hpos S₀ hS₀) (div_pos hS₀_card hN_card)
    have hterm_nonneg : ∀ S ∈ ℬ, 0 ≤ theta S * ((S.1.card : ℝ) / (Fintype.card N : ℝ)) :=
      fun S hS ↦ mul_nonneg (hpos S hS).le (div_nonneg (Nat.cast_nonneg _) hN_card.le)
    have hα_pos : 0 < α :=
      lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nonneg hS₀)
    refine ⟨fun S ↦ theta S / α, fun S hS ↦ div_pos (hpos S hS) hα_pos, ?_⟩
    ext i
    have hi := congrArg (EuclideanSpace.proj i)
      (congrArg (preimputationSubspace N).subtype hsum)
    simp only [map_sum, map_smul, map_zero, Submodule.coe_subtype, smul_eq_mul] at hi
    change ∑ S ∈ ℬ, theta S * (coalitionDirection N S.1 : EuclideanSpace ℝ N) i = 0 at hi
    simp only [coalitionDirection_apply] at hi
    have h1 : (∑ S ∈ ℬ, theta S * ((S.1 : Set N).indicator (fun _ ↦ (1 : ℝ)) i)) - α = 0 := by
      have hsub : (∑ S ∈ ℬ, theta S *
          (((S.1 : Set N).indicator (fun _ ↦ (1 : ℝ)) i) -
            (S.1.card : ℝ) / (Fintype.card N : ℝ))) =
          (∑ S ∈ ℬ, theta S * ((S.1 : Set N).indicator (fun _ ↦ (1 : ℝ)) i)) - α := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, α]
      linarith
    have h2 : ∑ S ∈ ℬ, theta S * ((S.1 : Set N).indicator (fun _ ↦ (1 : ℝ)) i) = α :=
      sub_eq_zero.mp h1
    change ((∑ S ∈ ℬ, (theta S / α) • indicatorVec N S.1 : EuclideanSpace ℝ N) i) =
      allOnesVec N i
    have hsum_i : (∑ S ∈ ℬ, (theta S / α) • indicatorVec N S.1 : EuclideanSpace ℝ N) i =
        ∑ S ∈ ℬ, (theta S / α) * indicatorVec N S.1 i := by
      simp [smul_eq_mul]
    rw [hsum_i]
    simp only [indicatorVec_apply, allOnesVec_apply]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, h2, div_self hα_pos.ne']

/-- A cooperative TU game `(N, v)` is balanced if for every balanced collection `ℬ ⊆ N` with
positive balancing weights `(λ_S)_{S ∈ ℬ}`, `∑ S ∈ ℬ, λ_S v(S) ≤ v(N)`. -/
noncomputable def IsBalancedGame (v : Coalition N → ℝ) : Prop :=
  ∀ (ℬ : Finset (Coalition N)) (lam : Coalition N → ℝ),
    (∀ S ∈ ℬ, 0 < lam S) →
    (∑ S ∈ ℬ, lam S • indicatorVec N S.1 = allOnesVec N) →
    ∑ S ∈ ℬ, lam S * v S ≤ v (grandCoalition N)

/-- Definitional equality for `IsBalancedGame`. -/
lemma isBalancedGame_def (v : Coalition N → ℝ) :
    IsBalancedGame v =
      (∀ (ℬ : Finset (Coalition N)) (lam : Coalition N → ℝ),
        (∀ S ∈ ℬ, 0 < lam S) →
        (∑ S ∈ ℬ, lam S • indicatorVec N S.1 = allOnesVec N) →
        ∑ S ∈ ℬ, lam S * v S ≤ v (grandCoalition N)) := rfl

/-- Normalization preserves balancedness: `normalizeGame v` is balanced if and only if `v` is
balanced. -/
theorem isBalancedGame_normalizeGame_iff (v : Coalition N → ℝ) :
    IsBalancedGame (normalizeGame v) ↔ IsBalancedGame v := by
  have hweight : ∀ (ℬ : Finset (Coalition N)) (lam : Coalition N → ℝ),
      (∑ S ∈ ℬ, lam S • indicatorVec N S.1 = allOnesVec N) →
      ∑ S ∈ ℬ, lam S * ((S.1.card : ℝ) / (Fintype.card N : ℝ)) = 1 := by
    intro ℬ lam hsum
    have htot : ∑ i : N, (∑ S ∈ ℬ, lam S • indicatorVec N S.1 : EuclideanSpace ℝ N) i =
        ∑ i : N, allOnesVec N i := by
      rw [hsum]
    have hlhs : ∑ i : N, (∑ S ∈ ℬ, lam S • indicatorVec N S.1 : EuclideanSpace ℝ N) i =
        ∑ S ∈ ℬ, lam S * (S.1.card : ℝ) := by
      have hcoord : ∀ i : N, (∑ S ∈ ℬ, lam S • indicatorVec N S.1 : EuclideanSpace ℝ N) i =
          ∑ S ∈ ℬ, lam S * (S.1 : Set N).indicator (fun _ ↦ (1 : ℝ)) i := fun i ↦ by
        simp [smul_eq_mul]
      simp_rw [hcoord]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_indicator_subset _ (Finset.subset_univ S.1),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hrhs : ∑ i : N, allOnesVec N i = (Fintype.card N : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : ∑ S ∈ ℬ, lam S * (S.1.card : ℝ) = (Fintype.card N : ℝ) := by
      linarith
    have hn : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc
      ∑ S ∈ ℬ, lam S * ((S.1.card : ℝ) / (Fintype.card N : ℝ))
          = (∑ S ∈ ℬ, lam S * (S.1.card : ℝ)) / (Fintype.card N : ℝ) := by
              simp_rw [mul_div_assoc', ← Finset.sum_div]
      _ = (Fintype.card N : ℝ) / (Fintype.card N : ℝ) := by rw [hcard_eq]
      _ = 1 := div_self hn
  constructor <;> intro hv ℬ lam hpos hsum
  · have hbal := hv ℬ lam hpos hsum
    rw [normalizeGame_grandCoalition] at hbal
    have hsub : ∑ S ∈ ℬ, lam S * normalizeGame v S =
        ∑ S ∈ ℬ, lam S * v S - v (grandCoalition N) := by
      simp_rw [normalizeGame_def, mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
      have hw : ∑ S ∈ ℬ, lam S * ((S.1.card : ℝ) / (Fintype.card N : ℝ)) * v (grandCoalition N) =
          v (grandCoalition N) := by
        rw [← Finset.sum_mul, hweight ℬ lam hsum, one_mul]
      linarith
    linarith
  · rw [normalizeGame_grandCoalition]
    have hbal := hv ℬ lam hpos hsum
    have hsub : ∑ S ∈ ℬ, lam S * normalizeGame v S =
        ∑ S ∈ ℬ, lam S * v S - v (grandCoalition N) := by
      simp_rw [normalizeGame_def, mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
      have hw : ∑ S ∈ ℬ, lam S * ((S.1.card : ℝ) / (Fintype.card N : ℝ)) * v (grandCoalition N) =
          v (grandCoalition N) := by
        rw [← Finset.sum_mul, hweight ℬ lam hsum, one_mul]
      linarith
    linarith

/-- For a balanced game `(N, v)` normalized by `v(N) = 0`, if `x ∈ X \ C(v)`, then `φ(x)` is a
nonempty unbalanced collection (Grabisch–Sudhölter). -/
theorem aggrievedCoalitions_nonempty_unbalanced_of_notMem_coreSet {v : Coalition N → ℝ}
    (hv : IsBalancedGame v) (hvN : v (grandCoalition N) = 0)
    {x : Preimputation N} (hx : x ∉ coreSet v) :
    (aggrievedCoalitions v x).Nonempty ∧ IsUnbalancedCollection (aggrievedCoalitions v x) := by
  classical
  refine ⟨?_, fun ℬ hℬ ⟨lam, hpos, hsum⟩ ↦ ?_⟩
  · by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, aggrievedCoalitions_eq_empty_iff_mem_coreSet] at hempty
    exact hx hempty
  · have hℬ_ne : ℬ.Nonempty := IsBalancedCollection.nonempty ⟨lam, hpos, hsum⟩
    have hlt : ∑ S ∈ ℬ, lam S * coalitionPayoff x S.1 < ∑ S ∈ ℬ, lam S * v S := by
      refine Finset.sum_lt_sum (fun S hS ↦ ?_) ?_
      · have hmem : 0 < excess v x S := mem_aggrievedCoalitions_iff.mp (hℬ hS)
        rw [excess_def] at hmem
        exact mul_le_mul_of_nonneg_left (by linarith) (hpos S hS).le
      · obtain ⟨S₀, hS₀⟩ := hℬ_ne
        have hmem : 0 < excess v x S₀ := mem_aggrievedCoalitions_iff.mp (hℬ hS₀)
        rw [excess_def] at hmem
        exact ⟨S₀, hS₀, mul_lt_mul_of_pos_left (by linarith) (hpos S₀ hS₀)⟩
    have hpay : ∑ S ∈ ℬ, lam S * coalitionPayoff x S.1 = 0 := by
      calc
        ∑ S ∈ ℬ, lam S * coalitionPayoff x S.1
            = ∑ S ∈ ℬ, lam S * ∑ i : N, (x : EuclideanSpace ℝ N) i *
                ((S.1 : Set N).indicator (fun _ ↦ (1 : ℝ)) i) := by
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              have hind : ∀ i : N, (x : EuclideanSpace ℝ N) i *
                  ((S.1 : Set N).indicator (fun _ ↦ (1 : ℝ)) i) =
                  (S.1 : Set N).indicator (fun j ↦ (x : EuclideanSpace ℝ N) j) i := fun i ↦ by
                by_cases hi : i ∈ S.1 <;> simp [hi]
              simp_rw [hind, Finset.sum_indicator_subset _ (Finset.subset_univ S.1),
                coalitionPayoff_def]
        _ = ∑ i : N, (x : EuclideanSpace ℝ N) i *
              (∑ S ∈ ℬ, lam S * ((S.1 : Set N).indicator (fun _ ↦ (1 : ℝ)) i)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
            ring
        _ = ∑ i : N, (x : EuclideanSpace ℝ N) i * 1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hi := congrArg (EuclideanSpace.proj i) hsum
            simp only [map_sum, map_smul, smul_eq_mul] at hi
            change ∑ S ∈ ℬ, lam S * indicatorVec N S.1 i = allOnesVec N i at hi
            simp only [indicatorVec_apply, allOnesVec_apply] at hi
            rw [hi]
        _ = 0 := by simp
    have hbal := hv ℬ lam hpos hsum
    rw [hvN] at hbal
    rw [hpay] at hlt
    linarith

/-- **Bondareva–Shapley Theorem**: for a TU game `(N, v)` normalized by `v(N) = 0`, `(N, v)` is
balanced if and only if its core `C(v)` is nonempty. -/
theorem isBalancedGame_iff_coreSet_nonempty {v : Coalition N → ℝ}
    (hvN : v (grandCoalition N) = 0) :
    IsBalancedGame v ↔ (coreSet v).Nonempty := by
  classical
  constructor
  · intro hv
    by_contra hempty
    let M : Matrix ((Unit ⊕ Unit) ⊕ Coalition N) N ℝ := Matrix.of fun r i ↦
      match r with
      | .inl (.inl ()) => 1
      | .inl (.inr ()) => -1
      | .inr S => if i ∈ S.1 then -1 else 0
    let b : (Unit ⊕ Unit) ⊕ Coalition N → ℝ :=
      Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)) (fun S ↦ -v S)
    have hM_feas : (∃ x : N → ℝ, Matrix.mulVec M x ≤ b) ↔ (coreSet v).Nonempty := by
      constructor
      · rintro ⟨x, hx⟩
        have hxsum : ∑ i : N, x i = 0 := by
          have h1 : Matrix.mulVec M x (.inl (.inl ())) ≤ b (.inl (.inl ())) :=
            hx (.inl (.inl ()))
          have h2 : Matrix.mulVec M x (.inl (.inr ())) ≤ b (.inl (.inr ())) :=
            hx (.inl (.inr ()))
          simp only [M, b, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, neg_mul,
            Finset.sum_neg_distrib, Sum.elim_inl, Sum.elim_inr] at h1 h2
          linarith
        refine ⟨⟨WithLp.toLp 2 x, hxsum⟩, fun S ↦ ?_⟩
        have hS := hx (.inr S)
        simp only [M, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr] at hS
        rw [excess_def, coalitionPayoff_def]
        have hsumS : ∑ i : N, (if i ∈ S.1 then (-1 : ℝ) else 0) * x i = -∑ i ∈ S.1, x i := by
          rw [← Finset.sum_neg_distrib]
          trans ∑ i : N, if i ∈ S.1 then -x i else 0
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> ring
          · rw [Finset.sum_ite_mem, Finset.univ_inter]
        linarith
      · rintro ⟨x, hx⟩
        refine ⟨fun i ↦ (x : EuclideanSpace ℝ N) i, fun r ↦ ?_⟩
        rcases r with (⟨⟩ | ⟨⟩) | S
        · simp [M, b, Matrix.mulVec, dotProduct]
        · simp [M, b, Matrix.mulVec, dotProduct]
        · have hS := hx S
          rw [excess_def, coalitionPayoff_def] at hS
          simp only [M, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr]
          have hsumS : ∑ i : N, (if i ∈ S.1 then (-1 : ℝ) else 0) *
              (x : EuclideanSpace ℝ N) i = -∑ i ∈ S.1, (x : EuclideanSpace ℝ N) i := by
            rw [← Finset.sum_neg_distrib]
            trans ∑ i : N, if i ∈ S.1 then -(x : EuclideanSpace ℝ N) i else 0
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> ring
            · rw [Finset.sum_ite_mem, Finset.univ_inter]
          linarith
    rw [← hM_feas, M.exists_mulVec_le_iff_not_exists_dual b, not_not] at hempty
    obtain ⟨w, hw0, hMw, hwb⟩ := hempty
    let u₁ : ℝ := w (.inl (.inl ()))
    let u₂ : ℝ := w (.inl (.inr ()))
    let y : Coalition N → ℝ := fun S ↦ w (.inr S)
    have hy0 : ∀ S : Coalition N, 0 ≤ y S := fun S ↦ hw0 (.inr S)
    have hcoord : ∀ i : N, ∑ S : Coalition N, y S * (if i ∈ S.1 then (1 : ℝ) else 0) = u₁ - u₂ := by
      intro i
      have hi := congrFun hMw i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Pi.zero_apply] at hi
      have hsumS : ∑ S : Coalition N, y S * (if i ∈ S.1 then (-1 : ℝ) else 0) =
          -∑ S : Coalition N, y S * (if i ∈ S.1 then (1 : ℝ) else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        split_ifs <;> ring
      have hu1 : 1 * w (.inl (.inl ())) = u₁ := one_mul _
      have hu2 : -1 * w (.inl (.inr ())) = -u₂ := by ring
      have hy_eq : ∑ S : Coalition N, (if i ∈ S.1 then (-1 : ℝ) else 0) * w (.inr S) =
          ∑ S : Coalition N, y S * (if i ∈ S.1 then (-1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun S _ ↦ mul_comm _ _
      linarith
    have hobj : 0 < ∑ S : Coalition N, y S * v S := by
      simp only [dotProduct, b, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
        Sum.elim_inr, mul_zero, add_zero, zero_add, mul_neg, Finset.sum_neg_distrib] at hwb
      linarith
    obtain ⟨i₀⟩ := ‹Nonempty N›
    have hα_nonneg : 0 ≤ u₁ - u₂ := by
      rw [← hcoord i₀]
      exact Finset.sum_nonneg fun S _ ↦ mul_nonneg (hy0 S) (by split_ifs <;> norm_num)
    rcases eq_or_lt_of_le hα_nonneg with hα0 | hαpos
    · have hy_zero : ∀ S : Coalition N, y S = 0 := fun S ↦ by
        obtain ⟨i, hi⟩ := S.2
        have hsum0 : ∑ T : Coalition N, y T * (if i ∈ T.1 then (1 : ℝ) else 0) = 0 := by
          rw [hcoord i, ← hα0]
        have hnonneg : ∀ T ∈ (Finset.univ : Finset (Coalition N)),
            0 ≤ y T * (if i ∈ T.1 then (1 : ℝ) else 0) :=
          fun T _ ↦ mul_nonneg (hy0 T) (by split_ifs <;> norm_num)
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 S (Finset.mem_univ S)
        simpa [hi] using hterm
      simp [hy_zero] at hobj
    · let α : ℝ := u₁ - u₂
      let ℬ : Finset (Coalition N) := Finset.univ.filter fun S ↦ 0 < y S
      have hlam_pos : ∀ S ∈ ℬ, 0 < y S / α := fun S hS ↦
        div_pos (Finset.mem_filter.mp hS).2 hαpos
      have hlam_sum : ∑ S ∈ ℬ, (y S / α) • indicatorVec N S.1 = allOnesVec N := by
        ext i
        have hsum_i : (∑ S ∈ ℬ, (y S / α) • indicatorVec N S.1 : EuclideanSpace ℝ N) i =
            ∑ S ∈ ℬ, (y S / α) * indicatorVec N S.1 i := by
          simp [smul_eq_mul]
        rw [hsum_i]
        simp only [indicatorVec_apply, allOnesVec_apply]
        have hind_ite : ∀ S : Coalition N,
            (S.1 : Set N).indicator (fun _ ↦ (1 : ℝ)) i = if i ∈ S.1 then (1 : ℝ) else 0 :=
          fun S ↦ by by_cases hi : i ∈ S.1 <;> simp [hi]
        simp_rw [hind_ite]
        have hfilt : ∑ S ∈ ℬ, y S / α * (if i ∈ S.1 then (1 : ℝ) else 0) =
            (∑ S : Coalition N, y S * (if i ∈ S.1 then (1 : ℝ) else 0)) / α := by
          rw [Finset.sum_div, Finset.sum_filter]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          by_cases hyS : 0 < y S
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyS h, div_mul_eq_mul_div]
          · have hyS0 : y S = 0 := le_antisymm (not_lt.mp hyS) (hy0 S)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyS, hyS0, zero_mul, zero_div]
        rw [hfilt, hcoord i, div_self hαpos.ne']
      have hbal := hv ℬ (fun S ↦ y S / α) hlam_pos hlam_sum
      rw [hvN] at hbal
      have hsum_v : ∑ S ∈ ℬ, (y S / α) * v S = (∑ S : Coalition N, y S * v S) / α := by
        rw [Finset.sum_div, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases hyS : 0 < y S
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyS h, div_mul_eq_mul_div]
        · have hyS0 : y S = 0 := le_antisymm (not_lt.mp hyS) (hy0 S)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyS, hyS0, zero_mul, zero_div]
      rw [hsum_v] at hbal
      exact absurd (div_pos hobj hαpos) (not_lt.mpr hbal)
  · rintro ⟨x, hx⟩ ℬ lam hpos hsum
    rw [hvN]
    calc
      ∑ S ∈ ℬ, lam S * v S
          ≤ ∑ S ∈ ℬ, lam S * coalitionPayoff x S.1 := by
            refine Finset.sum_le_sum fun S hS ↦ ?_
            have hmem := hx S
            rw [excess_def] at hmem
            exact mul_le_mul_of_nonneg_left (by linarith) (hpos S hS).le
      _ = ∑ i : N, (x : EuclideanSpace ℝ N) i *
            (∑ S ∈ ℬ, lam S * ((S.1 : Set N).indicator (fun _ ↦ (1 : ℝ)) i)) := by
          have hrew : ∀ S : Coalition N, lam S * coalitionPayoff x S.1 =
              lam S * ∑ i : N, (x : EuclideanSpace ℝ N) i *
                ((S.1 : Set N).indicator (fun _ ↦ (1 : ℝ)) i) := by
            intro S
            have hind : ∀ i : N, (x : EuclideanSpace ℝ N) i *
                ((S.1 : Set N).indicator (fun _ ↦ (1 : ℝ)) i) =
                (S.1 : Set N).indicator (fun j ↦ (x : EuclideanSpace ℝ N) j) i := fun i ↦ by
              by_cases hi : i ∈ S.1 <;> simp [hi]
            simp_rw [hind, Finset.sum_indicator_subset _ (Finset.subset_univ S.1),
              coalitionPayoff_def]
          simp_rw [hrew, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
          ring
      _ = ∑ i : N, (x : EuclideanSpace ℝ N) i * 1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi := congrArg (EuclideanSpace.proj i) hsum
          simp only [map_sum, map_smul, smul_eq_mul] at hi
          change ∑ S ∈ ℬ, lam S * indicatorVec N S.1 i = allOnesVec N i at hi
          simp only [indicatorVec_apply, allOnesVec_apply] at hi
          rw [hi]
      _ = 0 := by simp

end NonemptyBalancedCollections

end BalancedCollections

end Papers.arxiv_2507_02918
