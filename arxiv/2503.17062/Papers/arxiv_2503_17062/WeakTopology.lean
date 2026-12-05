module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Spěvák, "Topologically independent
   sets in topological groups and vector spaces", arXiv:2503.17062,
   https://arxiv.org/abs/2503.17062. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17062.ComplexPower
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.UniformSpace.Equicontinuity

import PaperLib.Analysis.NormedSpace.WeakTopology
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Topology.Algebra.Group.Defs
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Topological Linear Independence, Minimality, and Weak Topologies

This module formalizes Section 3 of Jan Spěvák's preprint *"Topologically independent sets in
topological groups and vector spaces"* (`arXiv:2503.17062v1`) under standard Lean axioms.

Given a linearly independent subset $A$ of a real vector space $E$ and $a \in A$, we construct the
canonical coordinate projection $\pi_a^A \colon \langle A \rangle_{\mathbb{R}} \to
\langle a \rangle_{\mathbb{R}}$ with kernel $\langle A \setminus \{a\} \rangle_{\mathbb{R}}$,
characterize minimality by continuity of every $\pi_a^A$ and topological linear independence by
equicontinuity of the ambient-valued projections, deduce that every topologically linearly
independent subset of a Hausdorff real topological vector space is minimal, establish the model
example in Tychonoff direct sums $\mathbb{R}^{(A)}$, prove the five-way equivalence for weak
topologies, and formalize Eva Pernecká's two counterexamples in $(\ell^\infty, \|\cdot\|_\infty)$
and $(\ell^\infty, w^*)$ showing that no reverse arrow holds in general.

## Main declarations

* `Papers.arxiv_2503_17062.coordProj`, `Papers.arxiv_2503_17062.coordProjVal`: canonical
  coordinate projection $\pi_a^A$ onto $\langle a \rangle_{\mathbb{R}}$ and its ambient-valued
  counterpart, with `ker_coordProj` and `coordProj_unique`.
* `Papers.arxiv_2503_17062.minimalSet_iff_forall_continuous_coordProj`: a linearly independent
  subset of a Hausdorff real topological vector space is minimal if and only if all coordinate
  projections are continuous.
* `Papers.arxiv_2503_17062.topologicallyLinearlyIndependent_iff_equicontinuous`: a linearly
  independent subset is topologically linearly independent if and only if its ambient-valued
  coordinate projections form an equicontinuous family.
* `Papers.arxiv_2503_17062.TopologicallyLinearlyIndependent.minimalSet`,
  `Papers.arxiv_2503_17062.implication_diagram_topologicallyLinearlyIndependent`: every
  topologically linearly independent set is minimal, assembling all four implications among
  topological linear independence, additive topological independence, minimality, and linear
  independence.
* `Papers.arxiv_2503_17062.tychonoffDirectSumSingleLikeEquiv`,
  `Papers.arxiv_2503_17062.topologicallyLinearlyIndependent_tychonoffDirectSum_of_single_like`:
  topological linear independence and canonical $\mathbb{R}^{(A)}$ span isomorphism for
  singleton-supported families.
* `Papers.arxiv_2503_17062.kaltonContinuousAddEquivInt`,
  `Papers.arxiv_2503_17062.weak_topologicallyLinearlyIndependent_tfae`,
  `Papers.arxiv_2503_17062.weakBilin_topologicallyLinearlyIndependent_tfae`: five-way
  characterization of topological linear independence in weak topologies.
* `Papers.arxiv_2503_17062.ellInftyNonMinimalSeq`,
  `Papers.arxiv_2503_17062.topologicallyAddIndependent_range_ellInftyNonMinimalSeq`,
  `Papers.arxiv_2503_17062.not_minimalSet_range_ellInftyNonMinimalSeq`,
  `Papers.arxiv_2503_17062.not_topologicallyLinearlyIndependent_range_ellInftyNonMinimalSeq`:
  additively topologically independent subset of $\ell^\infty$ that is neither minimal nor
  topologically linearly independent.
* `Papers.arxiv_2503_17062.weakDualEllOneCoord`,
  `Papers.arxiv_2503_17062.weakDualEllOneMinimalSeq`,
  `Papers.arxiv_2503_17062.minimalSet_range_weakDualEllOneMinimalSeq`,
  `Papers.arxiv_2503_17062.not_topologicallyAddIndependent_range_weakDualEllOneMinimalSeq`:
  minimal subset of $(\ell^\infty, w^*)$ (`WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)`) that is not
  additively topologically independent.

## Source correspondence

* Section 3 (`\label{sec:top:lin:indep}`, `main.tex` lines 341–476 of `arXiv:2503.17062v1`):
  - Definition 3.1: `MinimalSet` (defined in `Defs` and characterized in
    `minimalSet_iff_forall_continuous_coordProj`).
  - Inline `\xymatrix` implication diagram (`main.tex` lines 363–366) and Lemma 3.3:
    `implication_diagram_topologicallyLinearlyIndependent`
    (combining `TopologicallyLinearlyIndependent.topologicallyAddIndependent`,
    `TopologicallyLinearlyIndependent.minimalSet`,
    `TopologicallyAddIndependent.linearIndependent`, and `MinimalSet.linearIndependent`).
  - Coordinate projection $\pi_a^A$ (`main.tex` line 393) and Proposition 3.4: `coordProj`,
    `coordProjVal`, `coordProj_self`, `coordProj_of_ne`,
    `ker_coordProj`, `coordProj_unique`, `minimalSet_iff_forall_continuous_coordProj`.
  - Proposition 3.5:
    `topologicallyLinearlyIndependent_iff_equicontinuous`.
  - Corollary 3.6:
    `TopologicallyLinearlyIndependent.minimalSet`.
  - Example 3.7:
    `topologicallyLinearlyIndependent_tychonoffDirectSum_range_single`,
    `tychonoffDirectSumSingleLikeEquiv`,
    `topologicallyLinearlyIndependent_tychonoffDirectSum_of_single_like`.
  - Theorem 3.8:
    `isWeak_topDualPairing_of_isWeak`, `isWeak_topDualPairing_submodule`,
    `kaltonContinuousAddEquivInt`, `weak_topologicallyLinearlyIndependent_tfae`,
    `weakBilin_topologicallyLinearlyIndependent_tfae`.
  - Example 3.9: `ellInftyNonMinimalSeq`,
    `topologicallyAddIndependent_range_ellInftyNonMinimalSeq`,
    `not_minimalSet_range_ellInftyNonMinimalSeq`,
    `not_topologicallyLinearlyIndependent_range_ellInftyNonMinimalSeq`.
  - Example 3.10: `weakDualEllOneCoord`,
    `weakDualEllOneMinimalSeq`, `minimalSet_range_weakDualEllOneMinimalSeq`,
    `not_topologicallyAddIndependent_range_weakDualEllOneMinimalSeq`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology UniformSpace PaperLib
open scoped BigOperators ENNReal Pointwise Uniformity

namespace Papers.arxiv_2503_17062

/-! ### 1. Coordinate Projections `coordProj` and `coordProjVal` -/

section CoordinateProjections

private theorem span_range_val_eq (E : Type*) [AddCommGroup E] [Module ℝ E] (A : Set E) :
    Submodule.span ℝ (Set.range (Subtype.val : A → E)) = Submodule.span ℝ A := by
  rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]

private noncomputable def spanToRange (E : Type*) [AddCommGroup E] [Module ℝ E] (A : Set E) :
    Submodule.span ℝ A ≃ₗ[ℝ] Submodule.span ℝ (Set.range (Subtype.val : A → E)) :=
  LinearEquiv.ofEq _ _ (span_range_val_eq E A).symm

/-- Given a linearly independent subset `A` of a real vector space `E` and `a : A`, `coordProj`
is the canonical linear projection from `Submodule.span ℝ A` onto `Submodule.span ℝ {(a : E)}`
sending a linear combination to its `a`-component. -/
noncomputable def coordProj {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E}
    (hlin : LinearIndependent ℝ (Subtype.val : A → E)) (a : A) :
    Submodule.span ℝ A →ₗ[ℝ] Submodule.span ℝ ({(a : E)} : Set E) where
  toFun x :=
    (hlin.repr (spanToRange E A x) a) •
      ⟨(a : E), Submodule.subset_span (Set.mem_singleton _)⟩
  map_add' x y := by
    simp only [map_add, Finsupp.add_apply, add_smul]
  map_smul' r x := by
    simp only [map_smul, Finsupp.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul]

/-- Every value of `coordProj hlin a` lies in `Submodule.span ℝ {(a : E)}` when coerced to `E`. -/
theorem coordProj_mem_span {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E}
    (hlin : LinearIndependent ℝ (Subtype.val : A → E)) (a : A) (x : Submodule.span ℝ A) :
    ((coordProj hlin a x : Submodule.span ℝ ({(a : E)} : Set E)) : E) ∈
      Submodule.span ℝ ({(a : E)} : Set E) :=
  (coordProj hlin a x).2

private theorem repr_span_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E}
    (hlin : LinearIndependent ℝ (Subtype.val : A → E)) (b : A) :
    hlin.repr (spanToRange E A ⟨(b : E), Submodule.subset_span b.2⟩) = Finsupp.single b 1 := by
  refine hlin.repr_eq ?_
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

/-- The coordinate projection `coordProj hlin a` fixes the generator `a`. -/
@[simp]
theorem coordProj_self {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E}
    (hlin : LinearIndependent ℝ (Subtype.val : A → E)) (a : A) :
    coordProj hlin a ⟨(a : E), Submodule.subset_span a.2⟩ =
      ⟨(a : E), Submodule.subset_span (Set.mem_singleton _)⟩ := by
  change (hlin.repr (spanToRange E A ⟨(a : E), Submodule.subset_span a.2⟩) a) •
      (⟨(a : E), Submodule.subset_span (Set.mem_singleton _)⟩ :
        Submodule.span ℝ ({(a : E)} : Set E)) = _
  rw [repr_span_mem, Finsupp.single_eq_same, one_smul]

/-- The coordinate projection `coordProj hlin a` vanishes on every generator `b ≠ a` in `A`. -/
@[simp]
theorem coordProj_of_ne {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E}
    (hlin : LinearIndependent ℝ (Subtype.val : A → E)) {a b : A} (hba : b ≠ a) :
    coordProj hlin a ⟨(b : E), Submodule.subset_span b.2⟩ = 0 := by
  change (hlin.repr (spanToRange E A ⟨(b : E), Submodule.subset_span b.2⟩) a) •
      (⟨(a : E), Submodule.subset_span (Set.mem_singleton _)⟩ :
        Submodule.span ℝ ({(a : E)} : Set E)) =
    (0 : Submodule.span ℝ ({(a : E)} : Set E))
  rw [repr_span_mem, Finsupp.single_eq_of_ne hba.symm, zero_smul]

/-- The kernel of `coordProj hlin a` inside `Submodule.span ℝ A` is the pullback of
`Submodule.span ℝ (A \ {(a : E)})`. -/
theorem ker_coordProj {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E}
    (hlin : LinearIndependent ℝ (Subtype.val : A → E)) (a : A) :
    LinearMap.ker (coordProj hlin a) =
      (Submodule.span ℝ (A \ {(a : E)})).comap (Submodule.span ℝ A).subtype := by
  classical
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
  constructor
  · intro hx
    have hcoeff : hlin.repr (spanToRange E A x) a = 0 := by
      have hval : ((coordProj hlin a x : Submodule.span ℝ ({(a : E)} : Set E)) : E) = 0 :=
        congrArg Subtype.val hx
      change (hlin.repr (spanToRange E A x) a) • (a : E) = 0 at hval
      exact (smul_eq_zero.mp hval).resolve_right (hlin.ne_zero a)
    let c := hlin.repr (spanToRange E A x)
    have hx_eq : (x : E) = ∑ b ∈ c.support, c b • (b : E) := by
      have hcomb : Finsupp.linearCombination ℝ (Subtype.val : A → E) c = (x : E) :=
        hlin.linearCombination_repr (spanToRange E A x)
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hcomb
      exact hcomb.symm
    rw [hx_eq]
    refine Submodule.sum_mem _ fun b hb ↦ Submodule.smul_mem _ (c b) (Submodule.subset_span ?_)
    refine ⟨b.2, fun hba ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hba
    have hba' : b = a := Subtype.ext hba
    exact (Finsupp.mem_support_iff.mp hb) (hba' ▸ hcoeff)
  · intro hx
    rw [Submodule.mem_span_iff_exists_finset_subset] at hx
    obtain ⟨f, G, hGA, _, hsum⟩ := hx
    let G' : Finset A := G.preimage Subtype.val Subtype.coe_injective.injOn
    let c : A →₀ ℝ := ∑ b ∈ G', Finsupp.single b (f (b : E))
    have hcomb : Finsupp.linearCombination ℝ (Subtype.val : A → E) c = (x : E) := by
      rw [← hsum]
      simp only [c, map_sum, Finsupp.linearCombination_single]
      refine Finset.sum_bij (fun b _ ↦ (b : E)) (fun b hb ↦ Finset.mem_preimage.mp hb)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
      exact ⟨⟨y, (hGA hy).1⟩, Finset.mem_preimage.mpr hy, rfl⟩
    have hrepr : hlin.repr (spanToRange E A x) = c := hlin.repr_eq hcomb
    change (hlin.repr (spanToRange E A x) a) •
        (⟨(a : E), Submodule.subset_span (Set.mem_singleton _)⟩ :
          Submodule.span ℝ ({(a : E)} : Set E)) =
      (0 : Submodule.span ℝ ({(a : E)} : Set E))
    rw [hrepr]
    have hca : c a = 0 := by
      change (Finsupp.lapply a : (A →₀ ℝ) →ₗ[ℝ] ℝ) c = 0
      simp only [c, map_sum, Finsupp.lapply_apply]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hba : b ≠ a := fun h ↦ by
        have haG : (a : E) ∈ G := h ▸ Finset.mem_preimage.mp hb
        exact (hGA haG).2 (Set.mem_singleton _)
      exact Finsupp.single_eq_of_ne hba.symm
    rw [hca, zero_smul]

/-- Uniqueness of the coordinate projection `coordProj hlin a`: any linear map from
`Submodule.span ℝ A` to `Submodule.span ℝ {(a : E)}` fixing `a` and vanishing on `A \ {a}`
coincides with `coordProj hlin a`. -/
theorem coordProj_unique {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E}
    (hlin : LinearIndependent ℝ (Subtype.val : A → E)) (a : A)
    (P : Submodule.span ℝ A →ₗ[ℝ] Submodule.span ℝ ({(a : E)} : Set E))
    (hPa : P ⟨(a : E), Submodule.subset_span a.2⟩ =
      ⟨(a : E), Submodule.subset_span (Set.mem_singleton _)⟩)
    (hPne : ∀ b : A, b ≠ a → P ⟨(b : E), Submodule.subset_span b.2⟩ = 0) :
    P = coordProj hlin a := by
  apply LinearMap.ext
  intro x
  let c := hlin.repr (spanToRange E A x)
  have hx_eq : x = ∑ b ∈ c.support, c b • ⟨(b : E), Submodule.subset_span b.2⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    have hcomb : Finsupp.linearCombination ℝ (Subtype.val : A → E) c = (x : E) :=
      hlin.linearCombination_repr (spanToRange E A x)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hcomb
    exact hcomb.symm
  rw [hx_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  by_cases hba : b = a
  · subst hba
    rw [hPa, coordProj_self]
  · rw [hPne b hba, coordProj_of_ne hlin hba]

/-- Ambient-valued coordinate projection `Submodule.span ℝ A →ₗ[ℝ] E` obtained by composing
`coordProj hlin a` with the subtype inclusion of `Submodule.span ℝ {(a : E)}`. -/
noncomputable def coordProjVal {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E}
    (hlin : LinearIndependent ℝ (Subtype.val : A → E)) (a : A) :
    Submodule.span ℝ A →ₗ[ℝ] E :=
  (Submodule.span ℝ ({(a : E)} : Set E)).subtype.comp (coordProj hlin a)

/-- Unapplied function unfolding lemma for `coordProjVal`. -/
theorem coordProjVal_def {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E}
    (hlin : LinearIndependent ℝ (Subtype.val : A → E)) (a : A) :
    (coordProjVal hlin a : Submodule.span ℝ A → E) =
      fun x ↦ ((coordProj hlin a x : Submodule.span ℝ ({(a : E)} : Set E)) : E) := by
  rfl

/-- Evaluation of `coordProjVal` at `x` equals the ambient value of `coordProj hlin a x`. -/
@[simp]
theorem coordProjVal_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E}
    (hlin : LinearIndependent ℝ (Subtype.val : A → E)) (a : A) (x : Submodule.span ℝ A) :
    coordProjVal hlin a x =
      ((coordProj hlin a x : Submodule.span ℝ ({(a : E)} : Set E)) : E) := by
  rfl

end CoordinateProjections

/-! ### 2. Minimality, Equicontinuity, and the Implication Diagram -/

section MinimalityAndEquicontinuity

/-- A linearly independent subset `A` of a Hausdorff real topological vector space `E` is minimal
if and only if each coordinate projection `coordProj hlin a` is continuous. -/
theorem minimalSet_iff_forall_continuous_coordProj {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {A : Set E} (hlin : LinearIndependent ℝ (Subtype.val : A → E)) :
    MinimalSet E A ↔ ∀ a : A, Continuous (coordProj hlin a) := by
  let φ : A → (Submodule.span ℝ A →ₗ[ℝ] ℝ) := fun a ↦
    (Finsupp.lapply a).comp (hlin.repr.comp (spanToRange E A).toLinearMap)
  have hφ_ker : ∀ a : A, LinearMap.ker (φ a) = LinearMap.ker (coordProj hlin a) := by
    intro a
    ext x
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Finsupp.lapply_apply]
    constructor
    · intro hx
      change (hlin.repr (spanToRange E A x) a) •
          (⟨(a : E), Submodule.subset_span (Set.mem_singleton _)⟩ :
            Submodule.span ℝ ({(a : E)} : Set E)) =
        (0 : Submodule.span ℝ ({(a : E)} : Set E))
      rw [hx, zero_smul]
    · intro hx
      have hval : ((coordProj hlin a x : Submodule.span ℝ ({(a : E)} : Set E)) : E) = 0 :=
        congrArg Subtype.val hx
      change (hlin.repr (spanToRange E A x) a) • (a : E) = 0 at hval
      exact (smul_eq_zero.mp hval).resolve_right (hlin.ne_zero a)
  have hφ_self : ∀ a : A, φ a ⟨(a : E), Submodule.subset_span a.2⟩ = 1 := by
    intro a
    change hlin.repr (spanToRange E A ⟨(a : E), Submodule.subset_span a.2⟩) a = 1
    rw [repr_span_mem, Finsupp.single_eq_same]
  constructor
  · intro hmin a
    have hclosed_ker : IsClosed (LinearMap.ker (φ a) : Set (Submodule.span ℝ A)) := by
      refine isClosed_iff_clusterPt.mpr fun x hx ↦ ?_
      have hx_cl : x ∈ (LinearMap.ker (φ a)).topologicalClosure := by
        change x ∈ closure (LinearMap.ker (φ a) : Set (Submodule.span ℝ A))
        exact mem_closure_iff_clusterPt.mpr hx
      by_contra hx_ker
      have hφx : φ a x ≠ 0 := LinearMap.mem_ker.not.mp hx_ker
      let aV : Submodule.span ℝ A := ⟨(a : E), Submodule.subset_span a.2⟩
      have hdiff_ker : aV - (φ a x)⁻¹ • x ∈ LinearMap.ker (φ a) := by
        rw [LinearMap.mem_ker, map_sub, map_smul, hφ_self a, smul_eq_mul,
          inv_mul_cancel₀ hφx, sub_self]
      have haV_cl : aV ∈ (LinearMap.ker (φ a)).topologicalClosure := by
        have heq : aV = (aV - (φ a x)⁻¹ • x) + (φ a x)⁻¹ • x := (sub_add_cancel aV _).symm
        rw [heq]
        exact Submodule.add_mem _ (Submodule.le_topologicalClosure _ hdiff_ker)
          (Submodule.smul_mem _ _ hx_cl)
      have himg : (Subtype.val : Submodule.span ℝ A → E) ''
          (LinearMap.ker (φ a) : Set (Submodule.span ℝ A)) ⊆
          (Submodule.span ℝ (A \ {(a : E)}) : Set E) := by
        rintro _ ⟨y, hy, rfl⟩
        rw [hφ_ker a, ker_coordProj hlin a, SetLike.mem_coe, Submodule.mem_comap,
          Submodule.coe_subtype] at hy
        exact hy
      have ha_mem_cl : (a : E) ∈ closure (Submodule.span ℝ (A \ {(a : E)}) : Set E) :=
        closure_mono himg (image_closure_subset_closure_image continuous_subtype_val
          ⟨aV, haV_cl, rfl⟩)
      exact hmin a.1 a.2 ha_mem_cl
    have hcont_φ : Continuous (φ a) :=
      (LinearMap.continuous_iff_isClosed_ker (φ a)).mpr hclosed_ker
    have hcoord_eq :
        (coordProj hlin a : Submodule.span ℝ A → Submodule.span ℝ ({(a : E)} : Set E)) =
          fun x ↦ (φ a x) • ⟨(a : E), Submodule.subset_span (Set.mem_singleton _)⟩ := rfl
    rw [hcoord_eq]
    exact hcont_φ.smul continuous_const
  · intro hcont a₀ ha₀ hcl
    let a : A := ⟨a₀, ha₀⟩
    let lineToSpan : ℝ →ₗ[ℝ] Submodule.span ℝ ({(a : E)} : Set E) :=
      LinearMap.toSpanSingleton ℝ (Submodule.span ℝ ({(a : E)} : Set E))
        ⟨(a : E), Submodule.subset_span (Set.mem_singleton _)⟩
    have hbij : Function.Bijective lineToSpan := by
      refine ⟨fun r₁ r₂ h ↦ ?_, fun y ↦ ?_⟩
      · have hval : r₁ • (a : E) = r₂ • (a : E) := congrArg Subtype.val h
        have hsub : (r₁ - r₂) • (a : E) = 0 := by rw [sub_smul, hval, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hlin.ne_zero a))
      · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp y.2
        exact ⟨r, Subtype.ext hr⟩
    let eLine : ℝ ≃L[ℝ] Submodule.span ℝ ({(a : E)} : Set E) :=
      (LinearEquiv.ofBijective lineToSpan hbij).toContinuousLinearEquiv
    have hφ_eq : (φ a : Submodule.span ℝ A → ℝ) = eLine.symm ∘ coordProj hlin a := by
      ext x
      apply eLine.injective
      rw [Function.comp_apply, eLine.apply_symm_apply]
      rfl
    have hcont_φ : Continuous (φ a) := by
      rw [hφ_eq]
      exact eLine.symm.continuous.comp (hcont a)
    have hclosed_ker : IsClosed (LinearMap.ker (φ a) : Set (Submodule.span ℝ A)) :=
      (LinearMap.continuous_iff_isClosed_ker (φ a)).mp hcont_φ
    let aV : Submodule.span ℝ A := ⟨a₀, Submodule.subset_span ha₀⟩
    have haV_cl : aV ∈ (LinearMap.ker (φ a) : Set (Submodule.span ℝ A)) := by
      rw [← hclosed_ker.closure_eq, mem_closure_iff]
      intro U hUopen haVU
      rw [isOpen_induced_iff] at hUopen
      obtain ⟨V, hVopen, hVU⟩ := hUopen
      have ha₀V : a₀ ∈ V := by
        rw [← hVU, Set.mem_preimage] at haVU
        exact haVU
      obtain ⟨z, hzV, hzSpan⟩ := mem_closure_iff.mp hcl V hVopen ha₀V
      have hzSub : z ∈ Submodule.span ℝ A :=
        Submodule.span_mono Set.sdiff_subset hzSpan
      let zV : Submodule.span ℝ A := ⟨z, hzSub⟩
      refine ⟨zV, ?_, ?_⟩
      · rw [← hVU, Set.mem_preimage]
        exact hzV
      · rw [hφ_ker a, ker_coordProj hlin a, SetLike.mem_coe, Submodule.mem_comap,
          Submodule.coe_subtype]
        exact hzSpan
    have hφaV : φ a aV = 0 := LinearMap.mem_ker.mp haV_cl
    have h1 : (1 : ℝ) = 0 := (hφ_self a).symm.trans hφaV
    exact one_ne_zero h1

/-- A linearly independent subset `A` of a real topological vector space `E` is topologically
linearly independent if and only if the family of ambient-valued coordinate projections
`{coordProjVal hlin a | a ∈ A}` is equicontinuous with respect to the right uniformity on `E`. -/
theorem topologicallyLinearlyIndependent_iff_equicontinuous {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] {A : Set E}
    (hlin : LinearIndependent ℝ (Subtype.val : A → E)) :
    TopologicallyLinearlyIndependent E A ↔
      let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
      Equicontinuous (fun a : A ↦ (coordProjVal hlin a : Submodule.span ℝ A → E)) := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  dsimp only
  constructor
  · intro hA x₀ U hU
    rw [uniformity_eq_comap_nhds_zero' E, Filter.mem_comap] at hU
    obtain ⟨W, hW, hWU⟩ := hU
    obtain ⟨V, hV, hVw⟩ := hA.witness hW
    let Vsub : Set (Submodule.span ℝ A) := (Subtype.val : Submodule.span ℝ A → E) ⁻¹' V
    have hVsub_nhds : Vsub ∈ 𝓝 (0 : Submodule.span ℝ A) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (by simpa [Vsub] using hV)
    have hsub_cont : ContinuousAt (fun x : Submodule.span ℝ A ↦ x - x₀) x₀ :=
      (continuous_id.sub continuous_const).continuousAt
    have hpre : (fun x : Submodule.span ℝ A ↦ x - x₀) ⁻¹' Vsub ∈ 𝓝 x₀ :=
      hsub_cont.preimage_mem_nhds (by simpa using hVsub_nhds)
    refine Filter.mem_of_superset hpre fun x hx a ↦ hWU ?_
    change coordProjVal hlin a x + -coordProjVal hlin a x₀ ∈ W
    rw [← sub_eq_add_neg, ← map_sub]
    let y : Submodule.span ℝ A := x - x₀
    have hyV : (y : E) ∈ V := hx
    let c := hlin.repr (spanToRange E A y)
    have hy_sum : (y : E) = ∑ b : c.support, c b • (b.1 : E) := by
      have hcomb : Finsupp.linearCombination ℝ (Subtype.val : A → E) c = (y : E) :=
        hlin.linearCombination_repr (spanToRange E A y)
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hcomb
      rw [← hcomb, Finset.univ_eq_attach,
        Finset.sum_attach c.support (fun b : A ↦ c b • (b : E))]
    have hsumV : (∑ b : c.support, c b • (b.1 : E)) ∈ V := hy_sum ▸ hyV
    by_cases ha : a ∈ c.support
    · exact hVw c.support (fun b ↦ c b) hsumV ⟨a, ha⟩
    · have hca : c a = 0 := Finsupp.notMem_support_iff.mp ha
      have h0 : coordProjVal hlin a y = 0 := by
        change c a • (a : E) = 0
        rw [hca, zero_smul]
      rw [h0]
      exact mem_of_mem_nhds hW
  · intro heq
    refine ⟨fun h0 ↦ hlin.ne_zero ⟨0, h0⟩ rfl, fun W hW ↦ ?_⟩
    have hUent : (fun p : E × E ↦ p.2 + -p.1) ⁻¹' W ∈ 𝓤 E := by
      rw [uniformity_eq_comap_nhds_zero' E]
      exact Filter.preimage_mem_comap hW
    have heq0 := heq (0 : Submodule.span ℝ A) ((fun p : E × E ↦ p.2 + -p.1) ⁻¹' W) hUent
    rw [Filter.Eventually, nhds_subtype_eq_comap, ZeroMemClass.coe_zero,
      Filter.mem_comap] at heq0
    obtain ⟨U, hU, hUV⟩ := heq0
    refine ⟨U, hU, fun B r hr b ↦ ?_⟩
    let y : Submodule.span ℝ A := ∑ i : B, r i • ⟨(i.1 : E), Submodule.subset_span i.1.2⟩
    have hyU : (y : E) ∈ U := by
      have hy_coe : (y : E) = ∑ i : B, r i • (i.1 : E) := by
        dsimp only [y]
        rw [Submodule.coe_sum]
        rfl
      rw [hy_coe]
      exact hr
    have hyW : coordProjVal hlin b.1 y + -coordProjVal hlin b.1 0 ∈ W := hUV hyU b.1
    rw [map_zero, neg_zero, add_zero] at hyW
    have hproj_y : coordProjVal hlin b.1 y = r b • (b.1 : E) := by
      dsimp only [y]
      rw [map_sum, Finset.sum_eq_single b]
      · rw [map_smul, coordProjVal_apply, coordProj_self]
      · intro i _ hib
        rw [map_smul, coordProjVal_apply, coordProj_of_ne hlin (Subtype.coe_ne_coe.mpr hib),
          ZeroMemClass.coe_zero, smul_zero]
      · intro hb_not
        exact absurd (Finset.mem_univ b) hb_not
    rwa [hproj_y] at hyW

/-- Every topologically linearly independent subset of a Hausdorff real topological vector space
is minimal. -/
theorem TopologicallyLinearlyIndependent.minimalSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {A : Set E} (hA : TopologicallyLinearlyIndependent E A) : MinimalSet E A := by
  have hlin : LinearIndependent ℝ (Subtype.val : A → E) :=
    hA.topologicallyAddIndependent.linearIndependent
  rw [minimalSet_iff_forall_continuous_coordProj hlin]
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have heq : Equicontinuous (fun a : A ↦ (coordProjVal hlin a : Submodule.span ℝ A → E)) :=
    (topologicallyLinearlyIndependent_iff_equicontinuous hlin).mp hA
  intro a
  exact IsEmbedding.subtypeVal.continuous_iff.mpr (heq.continuous a)

/-- Summary of the four implications among topological linear independence, additive topological
independence, minimality, and `ℝ`-linear independence in a Hausdorff real topological vector
space. -/
theorem implication_diagram_topologicallyLinearlyIndependent {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (A : Set E) :
    (TopologicallyLinearlyIndependent E A → TopologicallyAddIndependent E A) ∧
    (TopologicallyLinearlyIndependent E A → MinimalSet E A) ∧
    (TopologicallyAddIndependent E A → LinearIndependent ℝ (Subtype.val : A → E)) ∧
    (MinimalSet E A → LinearIndependent ℝ (Subtype.val : A → E)) :=
  ⟨TopologicallyLinearlyIndependent.topologicallyAddIndependent,
   TopologicallyLinearlyIndependent.minimalSet,
   TopologicallyAddIndependent.linearIndependent,
   MinimalSet.linearIndependent⟩

end MinimalityAndEquicontinuity

/-! ### 3. Singleton-Supported Families in `TychonoffDirectSum` -/

section TychonoffDirectSumExample

/-- The standard unit basis `{single a 1 | a : A}` in `TychonoffDirectSum A (fun _ ↦ ℝ)` is
topologically linearly independent. -/
theorem topologicallyLinearlyIndependent_tychonoffDirectSum_range_single (A : Type*) :
    TopologicallyLinearlyIndependent (TychonoffDirectSum A (fun _ ↦ ℝ))
      (Set.range (fun a : A ↦ TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a (1 : ℝ))) := by
  classical
  refine ⟨?_, fun W hW ↦ ?_⟩
  · rintro ⟨a, ha⟩
    have hval := congrArg (fun u : TychonoffDirectSum A (fun _ ↦ ℝ) ↦ u a) ha
    simp only [TychonoffDirectSum.single_apply_same, TychonoffDirectSum.zero_apply] at hval
    exact one_ne_zero hval
  · rw [TychonoffDirectSum.nhds_zero_iff] at hW
    obtain ⟨F, V, hV, hFV⟩ := hW
    let U : Set (TychonoffDirectSum A (fun _ ↦ ℝ)) := {u | ∀ a ∈ F, u a ∈ V a}
    have hU : U ∈ 𝓝 (0 : TychonoffDirectSum A (fun _ ↦ ℝ)) :=
      (TychonoffDirectSum.nhds_zero_iff U).mpr ⟨F, V, hV, Subset.rfl⟩
    refine ⟨U, hU, fun G r hr y₀ ↦ hFV fun b hb ↦ ?_⟩
    obtain ⟨a₀, ha₀⟩ := y₀.1.2
    by_cases hba₀ : b = a₀
    · have hterm_b : (r y₀ • (y₀.1 : TychonoffDirectSum A (fun _ ↦ ℝ))) b = r y₀ := by
        rw [TychonoffDirectSum.smul_apply, ← ha₀, hba₀,
          TychonoffDirectSum.single_apply_same, smul_eq_mul, mul_one]
      have hsum_b : (∑ y : G, r y • (y.1 : TychonoffDirectSum A (fun _ ↦ ℝ))) b = r y₀ := by
        rw [TychonoffDirectSum.sum_apply, Finset.sum_eq_single y₀]
        · exact hterm_b
        · intro y _ hyy₀
          obtain ⟨ay, hay⟩ := y.1.2
          have haya₀ : ay ≠ a₀ :=
            fun h ↦ hyy₀ (Subtype.ext (Subtype.ext (hay.symm.trans (h ▸ ha₀))))
          rw [TychonoffDirectSum.smul_apply, ← hay, hba₀,
            TychonoffDirectSum.single_apply_ne haya₀.symm, smul_eq_mul, mul_zero]
        · intro hy₀_not
          exact absurd (Finset.mem_univ y₀) hy₀_not
      rw [hterm_b, ← hsum_b]
      exact hr b hb
    · have hterm_b : (r y₀ • (y₀.1 : TychonoffDirectSum A (fun _ ↦ ℝ))) b = 0 := by
        rw [TychonoffDirectSum.smul_apply, ← ha₀,
          TychonoffDirectSum.single_apply_ne hba₀, smul_eq_mul, mul_zero]
      rw [hterm_b]
      exact mem_of_mem_nhds (hV b hb)

/-- Given `x : A → TychonoffDirectSum A (fun _ ↦ ℝ)` with `x a a ≠ 0` and `x a b = 0` for `b ≠ a`,
`Submodule.span ℝ (Set.range x)` is canonically topologically isomorphic to
`TychonoffDirectSum A (fun _ ↦ ℝ)` via the map sending `x a` to `TychonoffDirectSum.single a 1`. -/
noncomputable def tychonoffDirectSumSingleLikeEquiv {A : Type*}
    (x : A → TychonoffDirectSum A (fun _ ↦ ℝ)) (hx_diag : ∀ a : A, x a a ≠ 0)
    (hx_off : ∀ a b : A, b ≠ a → x a b = 0) :
    Submodule.span ℝ (Set.range x) ≃L[ℝ] TychonoffDirectSum A (fun _ ↦ ℝ) := by
  classical
  have hx_eq_single :
      ∀ a : A, x a = TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a (x a a) := by
    intro a
    ext b
    by_cases hba : b = a
    · subst hba
      simp
    · rw [hx_off a b hba, TychonoffDirectSum.single_apply_ne hba]
  let scaleLM : TychonoffDirectSum A (fun _ ↦ ℝ) →ₗ[ℝ] TychonoffDirectSum A (fun _ ↦ ℝ) :=
    TychonoffDirectSum.liftLinearMap (R := ℝ) fun a ↦
      (TychonoffDirectSum.singleLinearMap (R := ℝ) (A := fun _ : A ↦ ℝ) a).comp
        (LinearMap.mulLeft ℝ (x a a)⁻¹)
  have hscale_single : ∀ (a : A) (r : ℝ),
      scaleLM (TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a r) =
        TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a ((x a a)⁻¹ * r) := by
    intro a r
    dsimp only [scaleLM]
    rw [TychonoffDirectSum.coe_liftLinearMap, TychonoffDirectSum.liftAddHom_single]
    rfl
  have hscale_apply : ∀ (u : TychonoffDirectSum A (fun _ ↦ ℝ)) (a : A),
      scaleLM u a = (x a a)⁻¹ * u a := by
    intro u a
    conv_lhs => rw [TychonoffDirectSum.eq_sum_support u, map_sum]
    rw [TychonoffDirectSum.sum_apply]
    by_cases ha : a ∈ u.support
    · rw [Finset.sum_eq_single a]
      · rw [hscale_single, TychonoffDirectSum.single_apply_same]
      · intro b _ hba
        rw [hscale_single, TychonoffDirectSum.single_apply_ne hba.symm]
      · intro ha_not
        exact absurd ha ha_not
    · have hua : u a = 0 :=
        not_not.mp fun hne ↦ ha ((TychonoffDirectSum.mem_support_iff u a).mpr hne)
      rw [hua, mul_zero]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
      rw [hscale_single, TychonoffDirectSum.single_apply_ne hba.symm]
  let toLM : Submodule.span ℝ (Set.range x) →ₗ[ℝ] TychonoffDirectSum A (fun _ ↦ ℝ) :=
    scaleLM.comp (Submodule.span ℝ (Set.range x)).subtype
  let invLM : TychonoffDirectSum A (fun _ ↦ ℝ) →ₗ[ℝ] Submodule.span ℝ (Set.range x) :=
    TychonoffDirectSum.liftLinearMap (R := ℝ) fun a ↦
      LinearMap.toSpanSingleton ℝ (Submodule.span ℝ (Set.range x))
        ⟨x a, Submodule.subset_span ⟨a, rfl⟩⟩
  have hinv_single : ∀ (a : A) (r : ℝ),
      invLM (TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a r) =
        r • ⟨x a, Submodule.subset_span ⟨a, rfl⟩⟩ := by
    intro a r
    dsimp only [invLM]
    rw [TychonoffDirectSum.coe_liftLinearMap, TychonoffDirectSum.liftAddHom_single]
    rfl
  have hinv_coe_apply : ∀ (u : TychonoffDirectSum A (fun _ ↦ ℝ)) (a : A),
      ((invLM u : Submodule.span ℝ (Set.range x)) : TychonoffDirectSum A (fun _ ↦ ℝ)) a =
        u a * x a a := by
    intro u a
    conv_lhs => rw [TychonoffDirectSum.eq_sum_support u, map_sum]
    rw [Submodule.coe_sum, TychonoffDirectSum.sum_apply]
    by_cases ha : a ∈ u.support
    · rw [Finset.sum_eq_single a]
      · rw [hinv_single]
        rfl
      · intro b _ hba
        rw [hinv_single]
        change u b * x b a = 0
        rw [hx_off b a hba.symm, mul_zero]
      · intro ha_not
        exact absurd ha ha_not
    · have hua : u a = 0 :=
        not_not.mp fun hne ↦ ha ((TychonoffDirectSum.mem_support_iff u a).mpr hne)
      rw [hua, zero_mul]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
      rw [hinv_single]
      change u b * x b a = 0
      rw [hx_off b a hba.symm, mul_zero]
  have hto_xa : ∀ a : A,
      toLM ⟨x a, Submodule.subset_span ⟨a, rfl⟩⟩ =
        TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a 1 := by
    intro a
    change scaleLM (x a) = _
    rw [hx_eq_single a, hscale_single, inv_mul_cancel₀ (hx_diag a)]
  have hleft : ∀ y : Submodule.span ℝ (Set.range x), invLM (toLM y) = y := by
    rintro ⟨y, hy⟩
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      change invLM (toLM ⟨x a, Submodule.subset_span ⟨a, rfl⟩⟩) = _
      rw [hto_xa a, hinv_single, one_smul]
    | zero =>
      change invLM (toLM 0) = 0
      simp
    | add u v hu hv ihu ihv =>
      change invLM (toLM (⟨u, hu⟩ + ⟨v, hv⟩)) = ⟨u, hu⟩ + ⟨v, hv⟩
      rw [map_add, map_add, ihu, ihv]
    | smul r u hu ihu =>
      change invLM (toLM (r • ⟨u, hu⟩)) = r • ⟨u, hu⟩
      rw [map_smul, map_smul, ihu]
  have hright : ∀ u : TychonoffDirectSum A (fun _ ↦ ℝ), toLM (invLM u) = u := by
    intro u
    ext a
    change scaleLM ((invLM u : Submodule.span ℝ (Set.range x)) :
      TychonoffDirectSum A (fun _ ↦ ℝ)) a = u a
    rw [hscale_apply, hinv_coe_apply, mul_comm (u a), ← mul_assoc,
      inv_mul_cancel₀ (hx_diag a), one_mul]
  have hcont_to : Continuous toLM := by
    have hcont_scale : Continuous scaleLM :=
      TychonoffDirectSum.continuous_iff.mpr fun a ↦ by
        simp_rw [hscale_apply]
        exact continuous_const.mul (TychonoffDirectSum.continuous_apply a)
    exact hcont_scale.comp continuous_subtype_val
  have hcont_inv : Continuous invLM := by
    refine IsEmbedding.subtypeVal.continuous_iff.mpr ?_
    refine TychonoffDirectSum.continuous_iff.mpr fun a ↦ ?_
    simp only [Function.comp_apply, hinv_coe_apply]
    exact (TychonoffDirectSum.continuous_apply a).mul continuous_const
  exact
    { toLinearEquiv :=
        { toLinearMap := toLM
          invFun := invLM
          left_inv := hleft
          right_inv := hright }
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }

/-- Unapplied function unfolding lemma for `tychonoffDirectSumSingleLikeEquiv`. -/
theorem tychonoffDirectSumSingleLikeEquiv_def {A : Type*}
    (x : A → TychonoffDirectSum A (fun _ ↦ ℝ)) (hx_diag : ∀ a : A, x a a ≠ 0)
    (hx_off : ∀ a b : A, b ≠ a → x a b = 0) :
    (tychonoffDirectSumSingleLikeEquiv x hx_diag hx_off :
      Submodule.span ℝ (Set.range x) → TychonoffDirectSum A (fun _ ↦ ℝ)) =
      fun y ↦ TychonoffDirectSum.liftLinearMap (R := ℝ) (fun a ↦
        (TychonoffDirectSum.singleLinearMap (R := ℝ) (A := fun _ : A ↦ ℝ) a).comp
          (LinearMap.mulLeft ℝ (x a a)⁻¹)) y.1 := by
  rfl

/-- `tychonoffDirectSumSingleLikeEquiv` sends each generator `x a` to `single a 1`. -/
@[simp]
theorem tychonoffDirectSumSingleLikeEquiv_apply_mem {A : Type*}
    (x : A → TychonoffDirectSum A (fun _ ↦ ℝ)) (hx_diag : ∀ a : A, x a a ≠ 0)
    (hx_off : ∀ a b : A, b ≠ a → x a b = 0) (a : A) :
    tychonoffDirectSumSingleLikeEquiv x hx_diag hx_off
      ⟨x a, Submodule.subset_span ⟨a, rfl⟩⟩ =
        TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a (1 : ℝ) := by
  ext b
  rw [tychonoffDirectSumSingleLikeEquiv_def]
  change (TychonoffDirectSum.liftLinearMap (R := ℝ) (fun c ↦
    (TychonoffDirectSum.singleLinearMap (R := ℝ) (A := fun _ : A ↦ ℝ) c).comp
      (LinearMap.mulLeft ℝ (x c c)⁻¹)) (x a)) b = _
  have hxa : x a = TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a (x a a) := by
    ext c
    by_cases hca : c = a
    · subst hca; simp
    · rw [hx_off a c hca, TychonoffDirectSum.single_apply_ne hca]
  rw [hxa, TychonoffDirectSum.coe_liftLinearMap, TychonoffDirectSum.liftAddHom_single]
  change (TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a ((x a a)⁻¹ * x a a)) b = _
  rw [inv_mul_cancel₀ (hx_diag a)]

/-- Any family `x : A → TychonoffDirectSum A (fun _ ↦ ℝ)` with `x a a ≠ 0` and `x a b = 0` for
`b ≠ a` has topologically linearly independent range, and its real linear span is canonically
topologically isomorphic to `TychonoffDirectSum A (fun _ ↦ ℝ)`. -/
theorem topologicallyLinearlyIndependent_tychonoffDirectSum_of_single_like {A : Type*}
    (x : A → TychonoffDirectSum A (fun _ ↦ ℝ)) (hx_diag : ∀ a : A, x a a ≠ 0)
    (hx_off : ∀ a b : A, b ≠ a → x a b = 0) :
    TopologicallyLinearlyIndependent (TychonoffDirectSum A (fun _ ↦ ℝ)) (Set.range x) ∧
      ∃ e : Submodule.span ℝ (Set.range x) ≃L[ℝ] TychonoffDirectSum A (fun _ ↦ ℝ),
        ∀ a : A, e ⟨x a, Submodule.subset_span ⟨a, rfl⟩⟩ =
          TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a (1 : ℝ) := by
  let e := tychonoffDirectSumSingleLikeEquiv x hx_diag hx_off
  let S := Submodule.span ℝ (Set.range x)
  let Xsub : Set S := S.subtype ⁻¹' Set.range x
  have himg_sub : S.subtype '' Xsub = Set.range x := by
    ext z
    simp only [Xsub, Submodule.coe_subtype, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨⟨z, Submodule.subset_span hz⟩, hz, rfl⟩⟩
  have himg_e : e.toLinearMap '' Xsub =
      Set.range (fun a : A ↦ TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a (1 : ℝ)) := by
    ext u
    simp only [Xsub, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
      Set.mem_image, Set.mem_preimage, Set.mem_range]
    constructor
    · rintro ⟨w, ⟨a, ha⟩, rfl⟩
      have hw : w = ⟨x a, Submodule.subset_span ⟨a, rfl⟩⟩ := Subtype.ext ha.symm
      rw [hw]
      exact ⟨a, (tychonoffDirectSumSingleLikeEquiv_apply_mem x hx_diag hx_off a).symm⟩
    · rintro ⟨a, rfl⟩
      refine ⟨⟨x a, Submodule.subset_span ⟨a, rfl⟩⟩, ⟨a, rfl⟩, ?_⟩
      exact tychonoffDirectSumSingleLikeEquiv_apply_mem x hx_diag hx_off a
  have hind_sub : TopologicallyLinearlyIndependent S Xsub :=
    TopologicallyLinearlyIndependent.of_isEmbedding e.toLinearMap e.toHomeomorph.isEmbedding
      (himg_e ▸ topologicallyLinearlyIndependent_tychonoffDirectSum_range_single A)
  have hind : TopologicallyLinearlyIndependent (TychonoffDirectSum A (fun _ ↦ ℝ)) (Set.range x) :=
    himg_sub ▸ TopologicallyLinearlyIndependent.comp_isEmbedding S.subtype
      IsEmbedding.subtypeVal hind_sub
  exact ⟨hind, e, tychonoffDirectSumSingleLikeEquiv_apply_mem x hx_diag hx_off⟩

end TychonoffDirectSumExample

/-! ### 4. Equivalence in Weak Topologies -/

section WeakTopologyTheorem

/-- Any weak topology on a real vector space `V` induced by a bilinear pairing
`B : V →ₗ[ℝ] F →ₗ[ℝ] ℝ` coincides with the weak topology induced by `StrongDual ℝ V`. -/
theorem isWeak_topDualPairing_of_isWeak {V F : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup F] [Module ℝ F]
    (B : V →ₗ[ℝ] F →ₗ[ℝ] ℝ) [hB : B.IsWeak] :
    LinearMap.IsWeak (topDualPairing ℝ V).flip where
  eq_induced := by
    apply le_antisymm
    · rw [induced_to_pi]
      exact le_iInf fun f ↦ continuous_iff_le_induced.mp f.continuous
    · conv_rhs => rw [hB.eq_induced, induced_to_pi]
      rw [induced_to_pi]
      refine le_iInf fun y ↦
        le_trans (iInf_le _ (LinearMap.IsWeak.eval B y)) (le_of_eq ?_)
      congr 1

/-- Every submodule `S` of a real vector space `V` equipped with its weak topology inherits its
own weak topology `LinearMap.IsWeak (topDualPairing ℝ S).flip`. -/
theorem isWeak_topDualPairing_submodule {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [hV : LinearMap.IsWeak (topDualPairing ℝ V).flip]
    (S : Submodule ℝ V) :
    LinearMap.IsWeak (topDualPairing ℝ S).flip where
  eq_induced := by
    apply le_antisymm
    · rw [induced_to_pi]
      exact le_iInf fun g ↦ continuous_iff_le_induced.mp g.continuous
    · change _ ≤ TopologicalSpace.induced (Subtype.val : S → V)
        (inferInstance : TopologicalSpace V)
      conv_rhs => rw [hV.eq_induced, induced_compose, induced_to_pi]
      rw [induced_to_pi]
      refine le_iInf fun (f : StrongDual ℝ V) ↦
        le_trans (iInf_le _ (f.comp S.subtypeL)) (le_of_eq ?_)
      congr 1

private noncomputable def cyclicClosureContinuousAddEquivInt {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    {v : V} (hv : v ≠ 0) :
    AddSubgroup.closure ({v} : Set V) ≃ₜ+ ℤ := by
  let S := AddSubgroup.closure ({v} : Set V)
  let toS : ℤ →+ S :=
    { toFun := fun z ↦ ⟨z • v, S.zsmul_mem
        (AddSubgroup.subset_closure (Set.mem_singleton _)) z⟩
      map_zero' := Subtype.ext (zero_zsmul v)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (add_zsmul v z₁ z₂) }
  have hbij : Function.Bijective toS := by
    refine ⟨fun z₁ z₂ h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hval : z₁ • v = z₂ • v := congrArg Subtype.val h
      have hsub : ((z₁ - z₂ : ℤ) : ℝ) • v = 0 := by
        rw [Int.cast_sub, sub_smul, Int.cast_smul_eq_zsmul ℝ, Int.cast_smul_eq_zsmul ℝ,
          hval, sub_self]
      have hz : ((z₁ - z₂ : ℤ) : ℝ) = 0 := (smul_eq_zero.mp hsub).resolve_right hv
      exact sub_eq_zero.mp (Int.cast_eq_zero.mp hz)
    · obtain ⟨z, hz⟩ := AddSubgroup.mem_closure_singleton.mp hy
      exact ⟨z, Subtype.ext hz⟩
  let eZ : ℤ ≃+ S := AddEquiv.ofBijective toS hbij
  have hdisc : DiscreteTopology S := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have hcompl : ({v}ᶜ : Set V) ∈ 𝓝 (0 : V) :=
      isOpen_compl_singleton.mem_nhds (Ne.symm hv)
    let W : Set V := interior (balancedCore ℝ ({v}ᶜ))
    have h0W : (0 : V) ∈ W :=
      mem_of_mem_nhds (interior_mem_nhds.mpr (balancedCore_mem_nhds_zero hcompl))
    have hWopen : IsOpen W := isOpen_interior
    have hWbal : Balanced ℝ W := (balancedCore.balanced ({v}ᶜ)).interior h0W
    have hWsub : W ⊆ ({v}ᶜ : Set V) :=
      interior_subset.trans (balancedCore_subset ({v}ᶜ))
    have hpre : (Subtype.val : S → V) ⁻¹' W = ({0} : Set S) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun hyW ↦ ?_, fun hy0 ↦ hy0 ▸ h0W⟩
      obtain ⟨z, rfl⟩ := eZ.surjective y
      by_contra hz0
      have hz_ne : z ≠ 0 := fun h ↦ hz0 (by rw [h, map_zero])
      have hz_real_ne : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz_ne
      have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
        exact_mod_cast h1
      have hnorm_le : ‖((z : ℝ))⁻¹‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_inv]
        exact inv_le_one_of_one_le₀ hz_abs
      have hv_mem_W : v ∈ W := by
        have hzv : ((eZ z : S) : V) = (z : ℝ) • v := (Int.cast_smul_eq_zsmul ℝ z v).symm
        have heq : v = ((z : ℝ))⁻¹ • ((eZ z : S) : V) := by
          rw [hzv, smul_smul, inv_mul_cancel₀ hz_real_ne, one_smul]
        rw [heq]
        exact hWbal.smul_mem hnorm_le hyW
      exact hWsub hv_mem_W rfl
    rw [← hpre]
    exact hWopen.preimage continuous_subtype_val
  exact
    { toAddEquiv := eZ.symm
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

private theorem cyclicClosureContinuousAddEquivInt_apply_self {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    {v : V} (hv : v ≠ 0) :
    cyclicClosureContinuousAddEquivInt hv
      ⟨v, AddSubgroup.subset_closure (Set.mem_singleton _)⟩ = 1 := by
  apply (cyclicClosureContinuousAddEquivInt hv).symm.injective
  rw [(cyclicClosureContinuousAddEquivInt hv).symm_apply_apply]
  apply Subtype.ext
  change v = (1 : ℤ) • v
  exact (one_zsmul v).symm

/-- Canonical topological group isomorphism
`AddSubgroup.closure A ≃ₜ+ TychonoffDirectSum A (fun _ ↦ ℤ)` induced by `IsAddKaltonDirectSum V A`
when `(0 : V) ∉ A` in a Hausdorff real topological vector space `V`. -/
noncomputable def kaltonContinuousAddEquivInt {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    (A : Set V) (h0 : (0 : V) ∉ A) (hK : IsAddKaltonDirectSum V A) :
    AddSubgroup.closure A ≃ₜ+ TychonoffDirectSum A (fun _ ↦ ℤ) :=
  let ha_ne : ∀ a : A, (a : V) ≠ 0 := fun a h ↦ h0 (h ▸ a.2)
  let compEquiv : ∀ a : A, AddSubgroup.closure ({(a : V)} : Set V) ≃ₜ+ ℤ :=
    fun a ↦ cyclicClosureContinuousAddEquivInt (ha_ne a)
  let toMap : TychonoffDirectSum A (fun a : A ↦ AddSubgroup.closure ({(a : V)} : Set V)) →ₜ+
      TychonoffDirectSum A (fun _ ↦ ℤ) :=
    TychonoffDirectSum.map fun a ↦
      { toFun := compEquiv a
        map_zero' := map_zero (compEquiv a)
        map_add' := map_add (compEquiv a)
        continuous_toFun := (compEquiv a).continuous_toFun }
  let invMap : TychonoffDirectSum A (fun _ ↦ ℤ) →ₜ+
      TychonoffDirectSum A (fun a : A ↦ AddSubgroup.closure ({(a : V)} : Set V)) :=
    TychonoffDirectSum.map fun a ↦
      { toFun := (compEquiv a).symm
        map_zero' := map_zero (compEquiv a).symm
        map_add' := map_add (compEquiv a).symm
        continuous_toFun := (compEquiv a).continuous_invFun }
  let midEquiv : TychonoffDirectSum A (fun a : A ↦ AddSubgroup.closure ({(a : V)} : Set V)) ≃ₜ+
      TychonoffDirectSum A (fun _ ↦ ℤ) :=
    { toFun := toMap
      invFun := invMap
      left_inv := fun x ↦ TychonoffDirectSum.ext fun a ↦ by
        rw [TychonoffDirectSum.map_apply, TychonoffDirectSum.map_apply]
        exact (compEquiv a).symm_apply_apply (x a)
      right_inv := fun y ↦ TychonoffDirectSum.ext fun a ↦ by
        rw [TychonoffDirectSum.map_apply, TychonoffDirectSum.map_apply]
        exact (compEquiv a).apply_symm_apply (y a)
      map_add' := toMap.map_add'
      continuous_toFun := toMap.continuous_toFun
      continuous_invFun := invMap.continuous_toFun }
  (kaltonContinuousAddEquiv A hK).symm.trans midEquiv

/-- `kaltonContinuousAddEquivInt` sends each generator `a ∈ A` to `single a 1`. -/
@[simp]
theorem kaltonContinuousAddEquivInt_apply_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    (A : Set V) (h0 : (0 : V) ∉ A) (hK : IsAddKaltonDirectSum V A) (a : A) :
    kaltonContinuousAddEquivInt A h0 hK ⟨(a : V), AddSubgroup.subset_closure a.2⟩ =
      TychonoffDirectSum.single (A := fun _ : A ↦ ℤ) a 1 := by
  classical
  have ha_ne : (a : V) ≠ 0 := fun h ↦ h0 (h ▸ a.2)
  let gen : AddSubgroup.closure ({(a : V)} : Set V) :=
    ⟨(a : V), AddSubgroup.subset_closure (Set.mem_singleton _)⟩
  have hkalton : kaltonContinuousAddEquiv A hK
      (TychonoffDirectSum.single (A := fun b : A ↦ AddSubgroup.closure ({(b : V)} : Set V))
        a gen) =
      ⟨(a : V), AddSubgroup.subset_closure a.2⟩ := by
    apply Subtype.ext
    rw [kaltonContinuousAddEquiv_apply, TychonoffDirectSum.kaltonHom_single]
  rw [← hkalton]
  change TychonoffDirectSum.map _ ((kaltonContinuousAddEquiv A hK).symm
    (kaltonContinuousAddEquiv A hK (TychonoffDirectSum.single a gen))) = _
  rw [(kaltonContinuousAddEquiv A hK).symm_apply_apply]
  ext b
  rw [TychonoffDirectSum.map_apply]
  by_cases hba : b = a
  · subst hba
    rw [TychonoffDirectSum.single_apply_same, TychonoffDirectSum.single_apply_same]
    exact cyclicClosureContinuousAddEquivInt_apply_self ha_ne
  · rw [TychonoffDirectSum.single_apply_ne hba, TychonoffDirectSum.single_apply_ne hba, map_zero]

/-- Let `A` be a subset of nonzero elements of a Hausdorff real topological vector space `V`
equipped with its weak topology. The following five conditions are equivalent:
1. `A` is topologically linearly independent.
2. `A` is additively topologically independent.
3. `A` is additively absolutely Cauchy summable and minimal.
4. `IsAddKaltonDirectSum V A` holds, so `AddSubgroup.closure A` is canonically topologically
   isomorphic to `TychonoffDirectSum A (fun _ ↦ ℤ)` sending `a` to `single a 1`.
5. `Submodule.span ℝ A` is canonically topologically isomorphic to
   `TychonoffDirectSum A (fun _ ↦ ℝ)` sending `a` to `single a 1`. -/
theorem weak_topologicallyLinearlyIndependent_tfae {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [T2Space V] [LinearMap.IsWeak (topDualPairing ℝ V).flip]
    {A : Set V} (h0 : (0 : V) ∉ A) :
    List.TFAE
      [ TopologicallyLinearlyIndependent V A
      , TopologicallyAddIndependent V A
      , AbsolutelyCauchyAddSummable V A ∧ MinimalSet V A
      , IsAddKaltonDirectSum V A ∧
          ∃ e : AddSubgroup.closure A ≃ₜ+ TychonoffDirectSum A (fun _ ↦ ℤ),
            ∀ a : A, e ⟨(a : V), AddSubgroup.subset_closure a.2⟩ =
              TychonoffDirectSum.single (A := fun _ : A ↦ ℤ) a 1
      , ∃ e : Submodule.span ℝ A ≃L[ℝ] TychonoffDirectSum A (fun _ ↦ ℝ),
          ∀ a : A, e ⟨(a : V), Submodule.subset_span a.2⟩ =
            TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a 1 ] := by
  have _ : IsTopologicalAddGroup V :=
    LinearMap.IsWeak.isTopologicalAddGroup (topDualPairing ℝ V).flip
  have _ : ContinuousSMul ℝ V := LinearMap.IsWeak.continuousSMul (topDualPairing ℝ V).flip
  tfae_have 1 → 2 := TopologicallyLinearlyIndependent.topologicallyAddIndependent
  tfae_have 2 → 4 := by
    intro hind
    have _ : LinearMap.IsWeak (topDualPairing ℝ (Submodule.span ℝ A)).flip :=
      isWeak_topDualPairing_submodule (Submodule.span ℝ A)
    have hK : IsAddKaltonDirectSum V A :=
      (isAddKaltonDirectSum_iff_isWeak_span hind).mpr inferInstance
    exact ⟨hK, kaltonContinuousAddEquivInt A h0 hK,
      kaltonContinuousAddEquivInt_apply_mem A h0 hK⟩
  tfae_have 4 → 3 := by
    rintro ⟨hK, _⟩
    have h :=
      topologicallyAddIndependent_and_absolutelyCauchyAddSummable_of_isAddKaltonDirectSum h0 hK
    exact ⟨h.2, minimalSet_of_topologicallyAddIndependent_of_absolutelyCauchyAddSummable h.1 h.2⟩
  tfae_have 3 → 5 := by
    rintro ⟨hacs, hmin⟩
    let e₀ :=
      spanContinuousLinearEquiv_of_absolutelyCauchyAddSummable_of_minimalSet A hacs hmin
    refine ⟨e₀.symm, fun a ↦ ?_⟩
    apply e₀.injective
    rw [e₀.apply_symm_apply]
    apply Subtype.ext
    symm
    dsimp only [e₀]
    rw [spanContinuousLinearEquiv_of_absolutelyCauchyAddSummable_of_minimalSet_single A hacs hmin
      a 1, one_smul]
  tfae_have 5 → 1 := by
    rintro ⟨e, he⟩
    let S := Submodule.span ℝ A
    let Asub : Set S := S.subtype ⁻¹' A
    have himg_sub : S.subtype '' Asub = A := by
      ext z
      simp only [Asub, Submodule.coe_subtype, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨⟨z, Submodule.subset_span hz⟩, hz, rfl⟩⟩
    have himg_e : e.toLinearMap '' Asub =
        Set.range (fun a : A ↦ TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a (1 : ℝ)) := by
      ext u
      simp only [Asub, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
        Set.mem_image, Set.mem_preimage, Set.mem_range]
      constructor
      · rintro ⟨w, hw, rfl⟩
        let a : A := ⟨w.1, hw⟩
        have hw_eq : w = ⟨(a : V), Submodule.subset_span a.2⟩ := Subtype.ext rfl
        rw [hw_eq]
        exact ⟨a, (he a).symm⟩
      · rintro ⟨a, rfl⟩
        exact ⟨⟨(a : V), Submodule.subset_span a.2⟩, a.2, he a⟩
    have hind_sub : TopologicallyLinearlyIndependent S Asub :=
      TopologicallyLinearlyIndependent.of_isEmbedding e.toLinearMap e.toHomeomorph.isEmbedding
        (himg_e ▸ topologicallyLinearlyIndependent_tychonoffDirectSum_range_single A)
    exact himg_sub ▸ TopologicallyLinearlyIndependent.comp_isEmbedding S.subtype
      IsEmbedding.subtypeVal hind_sub
  tfae_finish

/-- Specialization of the weak-topology equivalence to a space `WeakBilin B` induced by a bilinear
form `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`. -/
theorem weakBilin_topologicallyLinearlyIndependent_tfae {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) [T2Space (WeakBilin B)]
    {A : Set (WeakBilin B)} (h0 : (0 : WeakBilin B) ∉ A) :
    List.TFAE
      [ TopologicallyLinearlyIndependent (WeakBilin B) A
      , TopologicallyAddIndependent (WeakBilin B) A
      , AbsolutelyCauchyAddSummable (WeakBilin B) A ∧ MinimalSet (WeakBilin B) A
      , IsAddKaltonDirectSum (WeakBilin B) A ∧
          ∃ e : AddSubgroup.closure A ≃ₜ+ TychonoffDirectSum A (fun _ ↦ ℤ),
            ∀ a : A, e ⟨(a : WeakBilin B), AddSubgroup.subset_closure a.2⟩ =
              TychonoffDirectSum.single (A := fun _ : A ↦ ℤ) a 1
      , ∃ e : Submodule.span ℝ A ≃L[ℝ] TychonoffDirectSum A (fun _ ↦ ℝ),
          ∀ a : A, e ⟨(a : WeakBilin B), Submodule.subset_span a.2⟩ =
            TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a 1 ] := by
  let toE : WeakBilin B →ₗ[ℝ] E :=
    { toFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let B' : WeakBilin B →ₗ[ℝ] F →ₗ[ℝ] ℝ := B.comp toE
  have _ : B'.IsWeak := ⟨rfl⟩
  have _ : LinearMap.IsWeak (topDualPairing ℝ (WeakBilin B)).flip :=
    isWeak_topDualPairing_of_isWeak B'
  exact weak_topologicallyLinearlyIndependent_tfae h0

end WeakTopologyTheorem

/-! ### 5. Counterexamples to Reverse Implications -/

section Counterexamples

/-- Sequence in `ℓ^∞` (`lp (fun _ : ℕ ↦ ℝ) ⊤`) defined by `a 0 = e 0` and
`a (n + 1) = e 0 + e (n + 1)`, whose range is additively topologically independent without being
minimal or topologically linearly independent. -/
noncomputable def ellInftyNonMinimalSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) ⊤
  | 0 => lp.single ⊤ 0 1
  | n + 1 => lp.single ⊤ 0 1 + lp.single ⊤ (n + 1) 1

/-- Unapplied function unfolding lemma for `ellInftyNonMinimalSeq`. -/
theorem ellInftyNonMinimalSeq_def :
    ellInftyNonMinimalSeq = fun n ↦
      match n with
      | 0 => lp.single ⊤ 0 1
      | m + 1 => lp.single ⊤ 0 1 + lp.single ⊤ (m + 1) 1 := by
  ext n k
  cases n <;> rfl

/-- Initial term of `ellInftyNonMinimalSeq`. -/
@[simp]
theorem ellInftyNonMinimalSeq_zero :
    ellInftyNonMinimalSeq 0 = lp.single ⊤ 0 1 := by
  rfl

/-- Successor term of `ellInftyNonMinimalSeq`. -/
@[simp]
theorem ellInftyNonMinimalSeq_succ (n : ℕ) :
    ellInftyNonMinimalSeq (n + 1) = lp.single ⊤ 0 1 + lp.single ⊤ (n + 1) 1 := by
  rfl

/-- Coordinate `0` of every term of `ellInftyNonMinimalSeq` equals `1`. -/
@[simp]
theorem ellInftyNonMinimalSeq_apply_zero (n : ℕ) :
    ellInftyNonMinimalSeq n 0 = 1 := by
  cases n with
  | zero => simp
  | succ m => simp [lp.single_apply]

/-- Coordinate `k + 1` of `ellInftyNonMinimalSeq n` equals `1` if `n = k + 1` and `0` otherwise. -/
@[simp]
theorem ellInftyNonMinimalSeq_apply_succ (n k : ℕ) :
    ellInftyNonMinimalSeq n (k + 1) = if n = k + 1 then 1 else 0 := by
  cases n with
  | zero => simp [lp.single_apply]
  | succ m =>
    by_cases h : m = k <;> simp [lp.single_apply, h]

/-- The sequence `ellInftyNonMinimalSeq` is injective. -/
theorem ellInftyNonMinimalSeq_injective : Function.Injective ellInftyNonMinimalSeq := by
  intro m n hmn
  cases m with
  | zero =>
    cases n with
    | zero => rfl
    | succ n' =>
      have hval := congrArg (fun u : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ u (n' + 1)) hmn
      simp at hval
  | succ m' =>
    cases n with
    | zero =>
      have hval := congrArg (fun u : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ u (m' + 1)) hmn
      simp at hval
    | succ n' =>
      have hval := congrArg (fun u : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ u (m' + 1)) hmn
      simp only [ellInftyNonMinimalSeq_apply_succ, ↓reduceIte] at hval
      split_ifs at hval with heq
      · exact heq.symm
      · exact absurd hval one_ne_zero

/-- `Set.range ellInftyNonMinimalSeq` is additively topologically independent in
`lp (fun _ : ℕ ↦ ℝ) ⊤`. -/
theorem topologicallyAddIndependent_range_ellInftyNonMinimalSeq :
    TopologicallyAddIndependent (lp (fun _ : ℕ ↦ ℝ) ⊤) (Set.range ellInftyNonMinimalSeq) := by
  refine ⟨?_, fun W hW ↦ ?_⟩
  · rintro ⟨n, hn⟩
    have hval := congrArg (fun u : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ u 0) hn
    simp at hval
  · refine ⟨Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1,
      Metric.ball_mem_nhds 0 zero_lt_one, fun B z hz b ↦ ?_⟩
    let s : lp (fun _ : ℕ ↦ ℝ) ⊤ := ∑ i : B, z i • (i.1 : lp (fun _ : ℕ ↦ ℝ) ⊤)
    have hs_norm : ‖s‖ < 1 := mem_ball_zero_iff.mp hz
    have hs_coord : ∀ k : ℕ, |s k| < 1 := fun k ↦ by
      have hle : ‖s k‖ ≤ ‖s‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero s k
      rw [Real.norm_eq_abs] at hle
      exact lt_of_le_of_lt hle hs_norm
    let idx : B → ℕ := fun i ↦ Classical.choose i.1.2
    have hidx_eq : ∀ i : B, ellInftyNonMinimalSeq (idx i) = i.1 :=
      fun i ↦ Classical.choose_spec i.1.2
    have hidx_inj : Function.Injective idx := fun i₁ i₂ h ↦
      Subtype.ext (Subtype.ext
        ((hidx_eq i₁).symm.trans ((congrArg ellInftyNonMinimalSeq h).trans (hidx_eq i₂))))
    have hz_pos : ∀ i : B, 1 ≤ idx i → z i = 0 := by
      intro i hi
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      have hsm : s (m + 1) = (z i : ℝ) := by
        dsimp only [s]
        rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single i]
        · rw [← Int.cast_smul_eq_zsmul ℝ (z i), lp.coeFn_smul, Pi.smul_apply, ← hidx_eq i, hm,
            ellInftyNonMinimalSeq_apply_succ, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
            smul_eq_mul, mul_one]
        · intro j _ hji
          have hidx_ne : idx j ≠ m + 1 := fun h ↦ hji (hidx_inj (h.trans hm.symm))
          rw [← Int.cast_smul_eq_zsmul ℝ (z j), lp.coeFn_smul, Pi.smul_apply, ← hidx_eq j,
            ellInftyNonMinimalSeq_apply_succ, ite_eq_right_iff.mpr fun h ↦ (hidx_ne h).elim,
            smul_eq_mul, mul_zero]
        · intro hi_not
          exact absurd (Finset.mem_univ i) hi_not
      have habs : |(z i : ℝ)| < 1 := hsm ▸ hs_coord (m + 1)
      have hzl : |z i| < 1 := by exact_mod_cast habs
      obtain ⟨h1, h2⟩ := abs_lt.mp hzl
      omega
    have hz_all : ∀ i : B, z i = 0 := by
      intro i
      by_cases hi0 : idx i = 0
      · have hs0 : s 0 = (z i : ℝ) := by
          dsimp only [s]
          rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single i]
          · rw [← Int.cast_smul_eq_zsmul ℝ (z i), lp.coeFn_smul, Pi.smul_apply, ← hidx_eq i,
              ellInftyNonMinimalSeq_apply_zero, smul_eq_mul, mul_one]
          · intro j _ hji
            have hidx_j_ne : idx j ≠ 0 := fun h ↦ hji (hidx_inj (h.trans hi0.symm))
            rw [hz_pos j (Nat.one_le_iff_ne_zero.mpr hidx_j_ne), zero_zsmul,
              lp.coeFn_zero, Pi.zero_apply]
          · intro hi_not
            exact absurd (Finset.mem_univ i) hi_not
        have habs : |(z i : ℝ)| < 1 := hs0 ▸ hs_coord 0
        have hzl : |z i| < 1 := by exact_mod_cast habs
        obtain ⟨h1, h2⟩ := abs_lt.mp hzl
        omega
      · exact hz_pos i (Nat.one_le_iff_ne_zero.mpr hi0)
    rw [hz_all b, zero_zsmul]
    exact mem_of_mem_nhds hW

/-- `Set.range ellInftyNonMinimalSeq` is not minimal in `lp (fun _ : ℕ ↦ ℝ) ⊤`. -/
theorem not_minimalSet_range_ellInftyNonMinimalSeq :
    ¬ MinimalSet (lp (fun _ : ℕ ↦ ℝ) ⊤) (Set.range ellInftyNonMinimalSeq) := by
  intro hmin
  refine hmin (ellInftyNonMinimalSeq 0) ⟨0, rfl⟩ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, Nat.cast_zero] at hk
    linarith [div_pos one_pos hε]
  have hk_inv : 1 / (k : ℝ) < ε := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hk_pos)]
    linarith [(div_lt_iff₀ hε).mp hk]
  let y : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
    ∑ j ∈ Finset.Icc 1 k, (1 / (k : ℝ)) • ellInftyNonMinimalSeq j
  refine ⟨y, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hj_ne : j ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hj).1
    exact ⟨⟨j, rfl⟩, fun h ↦ hj_ne (ellInftyNonMinimalSeq_injective h)⟩
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (lp.norm_le_of_forall_le (by positivity) fun i ↦ ?_) hk_inv
    cases i with
    | zero =>
      have h0 : (ellInftyNonMinimalSeq 0 - y) 0 = 0 := by
        rw [lp.coeFn_sub, Pi.sub_apply, ellInftyNonMinimalSeq_apply_zero]
        dsimp only [y]
        rw [lp.coeFn_sum, Finset.sum_apply]
        simp only [lp.coeFn_smul, Pi.smul_apply, ellInftyNonMinimalSeq_apply_zero, smul_eq_mul,
          mul_one, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
        rw [mul_one_div_cancel hk_ne, sub_self]
      rw [h0, norm_zero]
      positivity
    | succ m =>
      rw [lp.coeFn_sub, Pi.sub_apply, ellInftyNonMinimalSeq_apply_succ,
        ite_eq_right_iff.mpr fun h ↦ ((Nat.succ_ne_zero m).symm h).elim]
      dsimp only [y]
      rw [lp.coeFn_sum, Finset.sum_apply]
      by_cases hm : m + 1 ∈ Finset.Icc 1 k
      · rw [Finset.sum_eq_single (m + 1)]
        · rw [lp.coeFn_smul, Pi.smul_apply, ellInftyNonMinimalSeq_apply_succ,
            ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, smul_eq_mul, mul_one, zero_sub,
            norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        · intro j _ hjm
          rw [lp.coeFn_smul, Pi.smul_apply, ellInftyNonMinimalSeq_apply_succ,
            ite_eq_right_iff.mpr fun h ↦ (hjm h).elim, smul_eq_mul, mul_zero]
        · intro hm_not
          exact absurd hm hm_not
      · have hsum0 :
            (∑ j ∈ Finset.Icc 1 k,
              ((1 / (k : ℝ)) • ellInftyNonMinimalSeq j) (m + 1)) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjm : j ≠ m + 1 := fun h ↦ hm (h ▸ hj)
          rw [lp.coeFn_smul, Pi.smul_apply, ellInftyNonMinimalSeq_apply_succ,
            ite_eq_right_iff.mpr fun h ↦ (hjm h).elim, smul_eq_mul, mul_zero]
        rw [hsum0, sub_zero, norm_zero]
        positivity

/-- `Set.range ellInftyNonMinimalSeq` is not topologically linearly independent in
`lp (fun _ : ℕ ↦ ℝ) ⊤`. -/
theorem not_topologicallyLinearlyIndependent_range_ellInftyNonMinimalSeq :
    ¬ TopologicallyLinearlyIndependent (lp (fun _ : ℕ ↦ ℝ) ⊤)
      (Set.range ellInftyNonMinimalSeq) :=
  fun h ↦ not_minimalSet_range_ellInftyNonMinimalSeq h.minimalSet

private theorem weakDual_zero_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (x : E) : (0 : WeakDual ℝ E) x = 0 := by
  rw [← WeakDual.toStrongDual_apply, map_zero]; simp

private theorem weakDual_add_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (φ ψ : WeakDual ℝ E) (x : E) : (φ + ψ) x = φ x + ψ x := by
  rw [← WeakDual.toStrongDual_apply, map_add]; simp

private theorem weakDual_sub_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (φ ψ : WeakDual ℝ E) (x : E) :
    (φ - ψ) x = φ x - ψ x := by
  rw [← WeakDual.toStrongDual_apply, map_sub]; simp

private theorem weakDual_smul_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (r : ℝ) (φ : WeakDual ℝ E) (x : E) : (r • φ) x = r * φ x := by
  rw [← WeakDual.toStrongDual_apply, map_smul]; simp

/-- Unit coordinate functional in `WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)` corresponding to the
`n`-th standard basis vector of `ℓ^∞`. -/
noncomputable def weakDualEllOneCoord (n : ℕ) : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  StrongDual.toWeakDual (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n)

/-- Unapplied function unfolding lemma for `weakDualEllOneCoord`. -/
theorem weakDualEllOneCoord_def :
    weakDualEllOneCoord = fun n ↦
      have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
      StrongDual.toWeakDual (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n) := by rfl

/-- `weakDualEllOneCoord n` evaluates an `ℓ^1` sequence `x` at index `n`. -/
@[simp]
theorem weakDualEllOneCoord_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    weakDualEllOneCoord n x = x n := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  change StrongDual.toWeakDual (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n) x = x n
  simp

/-- Sequence `b n = e_0 + e_{n+1}` in `WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)` whose range is minimal
without being additively topologically independent. -/
noncomputable def weakDualEllOneMinimalSeq (n : ℕ) : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  weakDualEllOneCoord 0 + weakDualEllOneCoord (n + 1)

/-- Unapplied function unfolding lemma for `weakDualEllOneMinimalSeq`. -/
theorem weakDualEllOneMinimalSeq_def :
    weakDualEllOneMinimalSeq = fun n ↦ weakDualEllOneCoord 0 + weakDualEllOneCoord (n + 1) := by
  rfl

/-- Evaluation of `weakDualEllOneMinimalSeq n` on `x : lp (fun _ : ℕ ↦ ℝ) 1`. -/
@[simp]
theorem weakDualEllOneMinimalSeq_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    weakDualEllOneMinimalSeq n x = x 0 + x (n + 1) := by
  change (weakDualEllOneCoord 0 + weakDualEllOneCoord (n + 1)) x = x 0 + x (n + 1)
  rw [weakDual_add_apply, weakDualEllOneCoord_apply, weakDualEllOneCoord_apply]

/-- Evaluation of `weakDualEllOneMinimalSeq n` at the `0`-th unit vector of `ℓ^1`. -/
theorem weakDualEllOneMinimalSeq_apply_single_zero (n : ℕ) :
    weakDualEllOneMinimalSeq n (lp.single 1 0 (1 : ℝ)) = 1 := by
  simp [lp.single_apply]

/-- Evaluation of `weakDualEllOneMinimalSeq n` at the `(k + 1)`-st unit vector of `ℓ^1`. -/
theorem weakDualEllOneMinimalSeq_apply_single_succ (n k : ℕ) :
    weakDualEllOneMinimalSeq n (lp.single 1 (k + 1) (1 : ℝ)) = if n = k then 1 else 0 := by
  by_cases h : n = k <;> simp [lp.single_apply, h]

/-- The sequence `weakDualEllOneMinimalSeq` is injective. -/
theorem weakDualEllOneMinimalSeq_injective : Function.Injective weakDualEllOneMinimalSeq := by
  intro m n hmn
  have hval := congrArg
    (fun φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ↦ φ (lp.single 1 (m + 1) (1 : ℝ))) hmn
  simp only [weakDualEllOneMinimalSeq_apply_single_succ, ↓reduceIte] at hval
  split_ifs at hval with heq
  · exact heq.symm
  · exact absurd hval one_ne_zero

/-- `Set.range weakDualEllOneMinimalSeq` is minimal in `WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)`. -/
theorem minimalSet_range_weakDualEllOneMinimalSeq :
    MinimalSet (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) (Set.range weakDualEllOneMinimalSeq) := by
  rintro _ ⟨n, rfl⟩ hcl
  let ev : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) → ℝ :=
    fun φ ↦ φ (lp.single (E := fun _ : ℕ ↦ ℝ) 1 (n + 1) (1 : ℝ))
  have hev_cont : Continuous ev :=
    WeakDual.eval_continuous (lp.single (E := fun _ : ℕ ↦ ℝ) 1 (n + 1) (1 : ℝ))
  have hsub_zero : (Submodule.span ℝ
      (Set.range weakDualEllOneMinimalSeq \ {weakDualEllOneMinimalSeq n}) :
      Set (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))) ⊆ ev ⁻¹' {(0 : ℝ)} := by
    intro φ hφ
    rw [SetLike.mem_coe] at hφ
    induction hφ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨⟨m, rfl⟩, hne⟩ := hψ
      have hmn : m ≠ n := fun h ↦ hne (by simp [h])
      change weakDualEllOneMinimalSeq m (lp.single 1 (n + 1) (1 : ℝ)) = 0
      rw [weakDualEllOneMinimalSeq_apply_single_succ,
        ite_eq_right_iff.mpr fun h ↦ (hmn h).elim]
    | zero =>
      simp [ev, weakDual_zero_apply]
    | add ψ₁ ψ₂ _ _ ih₁ ih₂ =>
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at ih₁ ih₂ ⊢
      dsimp only [ev] at ih₁ ih₂ ⊢
      rw [weakDual_add_apply, ih₁, ih₂, add_zero]
    | smul r ψ _ ih =>
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at ih ⊢
      dsimp only [ev] at ih ⊢
      rw [weakDual_smul_apply, ih, mul_zero]
  have hcl_zero : closure (Submodule.span ℝ
      (Set.range weakDualEllOneMinimalSeq \ {weakDualEllOneMinimalSeq n}) :
      Set (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))) ⊆ ev ⁻¹' {(0 : ℝ)} :=
    (isClosed_singleton.preimage hev_cont).closure_subset_iff.mpr hsub_zero
  have hevn : ev (weakDualEllOneMinimalSeq n) = 0 := hcl_zero hcl
  dsimp only [ev] at hevn
  rw [weakDualEllOneMinimalSeq_apply_single_succ,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hevn
  exact one_ne_zero hevn

/-- `Set.range weakDualEllOneMinimalSeq` is not additively topologically independent in
`WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)`. -/
theorem not_topologicallyAddIndependent_range_weakDualEllOneMinimalSeq :
    ¬ TopologicallyAddIndependent (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
      (Set.range weakDualEllOneMinimalSeq) := by
  classical
  intro hind
  let W : Set (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :=
    {φ | |φ (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ))| < 1}
  have hW : W ∈ 𝓝 (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := by
    have hcont : Continuous (fun φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ↦
        φ (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ))) :=
      WeakDual.eval_continuous (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ))
    have hopen : IsOpen W := by
      have heq : W = (fun φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ↦
          φ (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ))) ⁻¹' Set.Ioo (-1) 1 := by
        ext φ
        simp [W, abs_lt]
      rw [heq]
      exact isOpen_Ioo.preimage hcont
    exact hopen.mem_nhds (by simp [W, weakDual_zero_apply])
  obtain ⟨U, hU, hUw⟩ := hind.witness hW
  have hnhds : 𝓝 (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) =
      Filter.comap
        (fun (φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) (y : lp (fun _ : ℕ ↦ ℝ) 1) ↦ φ y)
        (𝓝 0) := by
    let emb : IsInducing
        (fun (φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) (y : lp (fun _ : ℕ ↦ ℝ) 1) ↦ φ y) :=
      ⟨rfl⟩
    have h1 := emb.nhds_eq_comap (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
    have h0fn : (fun y : lp (fun _ : ℕ ↦ ℝ) 1 ↦
        (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) y) = 0 :=
      funext weakDual_zero_apply
    rwa [h0fn] at h1
  rw [hnhds, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨S, hSfin, t, ht, htV⟩ := hV
  have hex_δ : ∀ y ∈ S, ∃ δ : ℝ, 0 < δ ∧ Metric.ball (0 : ℝ) δ ⊆ t y :=
    fun y _ ↦ Metric.mem_nhds_iff.mp (ht y)
  choose δ hδpos hδsub using hex_δ
  let Sfin : Finset (lp (fun _ : ℕ ↦ ℝ) 1) := hSfin.toFinset
  let δ₀ : ℝ := if h : Sfin.Nonempty then
      Sfin.attach.inf' h.attach (fun y ↦ δ y.1 (hSfin.mem_toFinset.mp y.2))
    else 1
  have hδ₀pos : 0 < δ₀ := by
    dsimp only [δ₀]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h.attach).mpr fun y _ ↦ hδpos y.1 (hSfin.mem_toFinset.mp y.2)
    · exact zero_lt_one
  have hex_N : ∀ y : lp (fun _ : ℕ ↦ ℝ) 1,
      ∃ Ny : ℕ, ∀ k ≥ Ny, |y k| < δ₀ / 2 := by
    intro y
    have hsum : Summable (fun k : ℕ ↦ |y k|) := by
      have hmem := (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mp (lp.memℓp y)
      simpa [Real.norm_eq_abs] using hmem
    have htend : Tendsto (fun k : ℕ ↦ |y k|) atTop (𝓝 0) := hsum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨Ny, hNy⟩ := htend (δ₀ / 2) (half_pos hδ₀pos)
    exact ⟨Ny, fun k hk ↦ by simpa [Real.dist_eq] using hNy k hk⟩
  choose Ny hNy using hex_N
  let N : ℕ := Sfin.sup Ny
  let A := Set.range weakDualEllOneMinimalSeq
  let b₁ : A := ⟨weakDualEllOneMinimalSeq N, ⟨N, rfl⟩⟩
  let b₂ : A := ⟨weakDualEllOneMinimalSeq (N + 1), ⟨N + 1, rfl⟩⟩
  have hb₁₂ : b₁ ≠ b₂ := fun h ↦
    Nat.ne_of_lt (Nat.lt_succ_self N)
      (weakDualEllOneMinimalSeq_injective (congrArg Subtype.val h))
  let B : Finset A := {b₁, b₂}
  let z : B → ℤ := fun b ↦ if b.1 = b₁ then 1 else -1
  have hsum_eq : (∑ b : B, z b • (b.1 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))) =
      weakDualEllOneMinimalSeq N - weakDualEllOneMinimalSeq (N + 1) := by
    rw [Finset.sum_coe_sort B (fun a : A ↦
      (if a = b₁ then (1 : ℤ) else -1) • (a : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)))]
    dsimp only [B]
    rw [Finset.sum_pair hb₁₂]
    simp [b₁, b₂, hb₁₂.symm, sub_eq_add_neg]
  have hsum_U : (∑ b : B, z b • (b.1 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))) ∈ U := by
    refine hVU (htV fun y hyS ↦ hδsub y hyS ?_)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, hsum_eq]
    dsimp only
    rw [weakDual_sub_apply]
    have hdiff_eq : weakDualEllOneMinimalSeq N y - weakDualEllOneMinimalSeq (N + 1) y =
        y (N + 1) - y (N + 2) := by
      simp only [weakDualEllOneMinimalSeq_apply]
      ring
    rw [hdiff_eq]
    have hySfin : y ∈ Sfin := hSfin.mem_toFinset.mpr hyS
    have hN_le : Ny y ≤ N := Finset.le_sup hySfin
    have h1 : |y (N + 1)| < δ₀ / 2 := hNy y (N + 1) (le_trans hN_le (Nat.le_succ _))
    have h2 : |y (N + 2)| < δ₀ / 2 :=
      hNy y (N + 2) (le_trans hN_le (Nat.le_add_right _ _))
    have hδ₀_le : δ₀ ≤ δ y hyS := by
      dsimp only [δ₀]
      split_ifs with hne
      · exact Finset.inf'_le (fun w : ↥Sfin ↦ δ w.1 (hSfin.mem_toFinset.mp w.2))
          (Finset.mem_attach Sfin ⟨y, hySfin⟩)
      · exact absurd ⟨y, hySfin⟩ hne
    calc
      |y (N + 1) - y (N + 2)| ≤ |y (N + 1)| + |y (N + 2)| := abs_sub _ _
      _ < δ₀ / 2 + δ₀ / 2 := add_lt_add h1 h2
      _ = δ₀ := add_halves δ₀
      _ ≤ δ y hyS := hδ₀_le
  have hw := hUw B z hsum_U ⟨b₁, Finset.mem_insert_self _ _⟩
  have hzb₁ : z ⟨b₁, Finset.mem_insert_self _ _⟩ • (b₁.1 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) =
      weakDualEllOneMinimalSeq N := by
    simp [z, b₁]
  rw [hzb₁] at hw
  change |weakDualEllOneMinimalSeq N (lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ))| < 1 at hw
  rw [weakDualEllOneMinimalSeq_apply_single_zero] at hw
  norm_num at hw

end Counterexamples

end Papers.arxiv_2503_17062
