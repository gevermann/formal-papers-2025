module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Monod, "Eigenfunctionals for
   positive operators", arXiv:2512.10646, https://arxiv.org/abs/2512.10646v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2512_10646.Defs

import TauCeti.Analysis.Convex.Cone.PositiveDual

/-!
# Schaefer's Locally Convex Non-Singularity Criterion

This module proves Schaefer's non-singularity criterion (`[Schaefer, V.4.1]`, cited in
`eigenform_final.tex`, Section 1, line 231) for real locally convex
ordered topological vector spaces whose order is closed (or equivalently, whose positive cone is
closed). All results use standard Lean axioms.

## Main declarations

All declarations live in `Papers.arxiv_2512_10646.Order`:

* `isNonsingular_of_locallyConvexSpace`: any real locally convex ordered topological vector space
  with `OrderClosedTopology` is non-singular (`Order.IsNonsingular ℝ V`).
* `isNonsingular_of_isClosed_nonnegCone`: variant assuming closedness of the positive cone
  `{x : V | 0 ≤ x}`, deriving `OrderClosedTopology V` (and hence Hausdorffness).

## References

* H. H. Schaefer, *Topological Vector Spaces*, Chapter V, Section 4.1 (`[Schaefer, V.4.1]`).
* N. Monod, *Eigenfunctionals for positive operators*, `arXiv:2512.10646v5`, Section 1, line 231.
-/

public section

namespace Papers.arxiv_2512_10646

namespace Order

/-- **Schaefer's non-singularity criterion**: every locally convex real ordered topological vector
space with an order-closed topology is non-singular, i.e., positive linear functionals separate
strictly positive elements from zero. -/
theorem isNonsingular_of_locallyConvexSpace {V : Type*}
    [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] [Module ℝ V] [PosSMulMono ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [LocallyConvexSpace ℝ V] [OrderClosedTopology V] : IsNonsingular ℝ V where
  exists_positiveLinearMap_ne_zero v hv :=
    Classical.byContradiction fun h ↦ hv.ne' <|
      TauCeti.eq_iff_forall_monotone_dual_eq.mpr fun f hf ↦ by
        let φ : V →ₚ[ℝ] ℝ :=
          { toLinearMap := (f : V →ₗ[ℝ] ℝ)
            monotone' := hf }
        have h0 : φ v = 0 := Classical.byContradiction fun hne ↦ h ⟨φ, hne⟩
        exact h0.trans (map_zero f).symm

/-- **Schaefer's non-singularity criterion (closed positive cone form)**: a real locally convex
ordered topological vector space whose positive cone `{x : V | 0 ≤ x}` is closed has an
order-closed topology (and is automatically Hausdorff), hence is non-singular. -/
theorem isNonsingular_of_isClosed_nonnegCone {V : Type*}
    [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] [Module ℝ V] [PosSMulMono ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [LocallyConvexSpace ℝ V] (hclosed : IsClosed {x : V | 0 ≤ x}) : IsNonsingular ℝ V := by
  have : OrderClosedTopology V := by
    refine ⟨?_⟩
    have h_eq : {p : V × V | p.1 ≤ p.2} = (fun p : V × V ↦ p.2 - p.1) ⁻¹' {x : V | 0 ≤ x} :=
      Set.ext fun _ ↦ sub_nonneg.symm
    rw [h_eq]
    exact hclosed.preimage (continuous_snd.sub continuous_fst)
  exact isNonsingular_of_locallyConvexSpace

end Order

end Papers.arxiv_2512_10646
