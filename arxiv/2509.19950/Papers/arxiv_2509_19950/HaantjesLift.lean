module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Kubů, Piergiulio Tempesta,
   "Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation", arXiv:2509.19950,
   https://arxiv.org/abs/2509.19950, DOI: https://doi.org/10.1098/rspa.2025.1103. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.Haantjes.Algebra
public import PaperLib.Geometry.Manifold.Haantjes.Coordinates
public import PaperLib.Geometry.Manifold.Haantjes.Diagonal
public import PaperLib.Geometry.Manifold.Haantjes.Torsion
public import Papers.arxiv_2509_19950.StackelLift
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.VectorField.Pullback
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Symplectic.Manifold.Opens

/-!
# Symplectic-Haantjes Algebras and Momentum-Dependent Stäckel Lifts

This module formalizes Section 4.1 of Kubů and Tempesta (`arXiv:2509.19950`), constructing open-
domain diagonal operator fields and Abelian symplectic-Haantjes algebras on `Opens (PhaseSpace m)`,
proving Theorem 2 (`\label{maintheorem}`) connecting momentum-dependent Stäckel lifts to
symplectic-Haantjes manifolds and Haantjes chains, and establishing both the fiber-projectability
criterion for configuration-only lifts and an explicit non-projectability witness (`Remark`,
Section 4.1) under standard Lean axioms.

## Main declarations

* `openSpaceChart`, `basisProjOpOn`, `diagBasisOpOn`, `diagBasisHaantjesAlgebraOn`:
  coordinate charts and diagonal Haantjes algebras on open subsets of normed model spaces.
* `pairProjOpOn`, `diagOpOn`, `haantjesAlgebraOn`, `isSymplecticHaantjes_stdOmegaOn`,
  `isSymplecticHaantjes_paperOmegaOn`, `isDarbouxHaantjesCoordinates_stdOmegaOn`:
  rank-`m` Abelian symplectic-Haantjes algebra on `U : TopologicalSpace.Opens (PhaseSpace m)`.
* `liftHaantjesMatrix`, `liftEigenvalue`, `pderivP_stackelLiftHamiltonians_eq_cofactor`,
  `liftHaantjesOp`, `stackelLift_isSymplecticHaantjes`, `stackelLift_generatesHaantjesChain`:
  Theorem 2 (`\label{maintheorem}`) and the cofactor ratio formula for momentum-dependent lifts.
* `IsFiberProjectable`, `isFiberProjectable_liftHaantjesOp_of_indepP`, `baseLiftHaantjesOp`,
  `exists_nonProjectable_stackelLift_haantjesOp`: Remark on fiber projectability and non-projectable
  momentum-dependent witness.

## Source correspondence

* Kubů and Tempesta, *Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation*
  (`arXiv:2509.19950v4`): Section `\ref{sec:4}`, Subsection 4.1 (`Theorem~\ref{maintheorem}`,
  `\ref{eq:HaaK}`, `\ref{eq:mu}`, `\ref{eq:LSoV}`, and Remark on fiber non-projectability).
-/

public section

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff InnerProductSpace Gradient Matrix

namespace Papers.arxiv_2509_19950

/-! ### 1. Open-domain diagonal operator fields and Haantjes algebras -/

section OpenDiagonal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Canonical chart on an open subset `U ⊆ E` given by the inclusion `U → E`. -/
def openSpaceChart (U : TopologicalSpace.Opens E) (hne : Nonempty U) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) U E ∞ :=
  let e := U.openPartialHomeomorphSubtypeCoe hne
  { e.toPartialEquiv with
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := by
      change ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e : U → E) e.source
      rw [U.openPartialHomeomorphSubtypeCoe_coe hne]
      exact contMDiff_subtype_val.contMDiffOn
    contMDiffOn_invFun := fun y hy ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1
      (contMDiffWithinAt_id.congr (fun _ hz ↦ e.right_inv hz) (e.right_inv hy)) }

omit [FiniteDimensional ℝ E] in
/-- Unfolding lemma for `openSpaceChart`. -/
theorem openSpaceChart_def (U : TopologicalSpace.Opens E) (hne : Nonempty U) :
    (openSpaceChart U hne : U → E) = Subtype.val :=
  U.openPartialHomeomorphSubtypeCoe_coe hne

omit [FiniteDimensional ℝ E] in
/-- Source of `openSpaceChart U hne` is all of `U`. -/
@[simp]
theorem openSpaceChart_source (U : TopologicalSpace.Opens E) (hne : Nonempty U) :
    (openSpaceChart U hne).source = univ :=
  U.openPartialHomeomorphSubtypeCoe_source hne

omit [FiniteDimensional ℝ E] in
/-- Target of `openSpaceChart U hne` is `(U : Set E)`. -/
@[simp]
theorem openSpaceChart_target (U : TopologicalSpace.Opens E) (hne : Nonempty U) :
    (openSpaceChart U hne).target = (U : Set E) :=
  U.openPartialHomeomorphSubtypeCoe_target hne

omit [FiniteDimensional ℝ E] in
/-- Evaluating `mvfderiv` of `openSpaceChart U hne` identifies `TangentSpace 𝓘(ℝ, E) x` with `E`.
-/
theorem mvfderiv_openSpaceChart_apply (U : TopologicalSpace.Opens E) (hne : Nonempty U)
    (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (openSpaceChart U hne) x v =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x v) := by
  rw [mvfderiv_apply_eq_mfderiv_apply, openSpaceChart_def, TauCeti.Manifold.mfderiv_subtype_val]
  rfl

private def basisProjCLM {ι : Type*} (b : Module.Basis ι ℝ E) (i : ι) : E →L[ℝ] E :=
  (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (b i)

private theorem basisProjCLM_apply {ι : Type*} (b : Module.Basis ι ℝ E) (i : ι) (v : E) :
    basisProjCLM b i v = b.coord i v • b i := rfl

private def basisProjEnd {ι : Type*} (U : TopologicalSpace.Opens E) (b : Module.Basis ι ℝ E)
    (i : ι) (x : U) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  let e : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1)
  e.symm.toContinuousLinearMap.comp ((basisProjCLM b i).comp e.toContinuousLinearMap)

private theorem basisProjEnd_apply {ι : Type*} (U : TopologicalSpace.Opens E)
    (b : Module.Basis ι ℝ E) (i : ι) (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x
          (basisProjEnd U b i x v)) =
      b.coord i
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x v)) • b i := by
  change ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1)) (basisProjEnd U b i x v) =
    basisProjCLM b i (((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1)) v)
  dsimp only [basisProjEnd]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply]
  exact ContinuousLinearEquiv.apply_symm_apply _ _

/-- Rank-one projection operator field along basis vector `b i` on an open subset `U ⊆ E`. -/
def basisProjOpOn {ι : Type*} (U : TopologicalSpace.Opens E) (b : Module.Basis ι ℝ E)
    (i : ι) : Haantjes.OperatorField 𝓘(ℝ, E) U where
  toSection :=
    { toFun := fun x ↦ basisProjEnd U b i x
      contMDiff_toFun := by
        intro x
        rw [contMDiffAt_section_iff]
        refine (contMDiffAt_const (c := basisProjCLM b i)).congr_of_eventuallyEq ?_
        filter_upwards [
          (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x),
          TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
            (I := 𝓘(ℝ, E)) x] with y hyU hsymm
        ext v
        simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
          ContinuousLinearMap.coe_comp, Function.comp_apply]
        have hsymm' (z : E) :
            NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1
              (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) y
                ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x).symmL ℝ y z)) = z := by
          have hs := hsymm z
          rw [TangentBundle.symmL_model_space] at hs
          rw [hs]
          exact NormedSpace.fromTangentSpace_apply y.1 _
        have hEnd : basisProjEnd U b i y
            ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x).symmL ℝ y v) =
            (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x).symmL ℝ y
              (basisProjCLM b i v) := by
          apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) y).injective
          apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).injective
          rw [basisProjEnd_apply, hsymm' v, hsymm' (basisProjCLM b i v), basisProjCLM_apply]
        rw [hEnd]
        exact (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x).continuousLinearMapAt_symmL
          hyU (basisProjCLM b i v) }

private def openTs (U : TopologicalSpace.Opens E) (x : U) (v : E) : TangentSpace 𝓘(ℝ, E) x :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).symm
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).symm v)

omit [FiniteDimensional ℝ E] in
private theorem from_openTs (U : TopologicalSpace.Opens E) (x : U) (v : E) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x (openTs U x v)) = v := by
  dsimp only [openTs]
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
private theorem openTs_add (U : TopologicalSpace.Opens E) (x : U) (v w : E) :
    openTs U x (v + w) = openTs U x v + openTs U x w := by
  apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).injective
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).injective
  simp only [map_add, from_openTs]

omit [FiniteDimensional ℝ E] in
private theorem openTs_smul (U : TopologicalSpace.Opens E) (x : U) (c : ℝ) (v : E) :
    openTs U x (c • v) = c • openTs U x v := by
  simp [openTs]

/-- Action of `basisProjOpOn` under `tangentSpaceOpenEquiv`. -/
theorem basisProjOpOn_apply {ι : Type*} (U : TopologicalSpace.Opens E) (b : Module.Basis ι ℝ E)
    (i : ι) (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x (basisProjOpOn U b i x v) =
      b.coord i (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x v) •
        (b i : TangentSpace 𝓘(ℝ, E) x.1) := by
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).injective
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x (basisProjEnd U b i x v)) = _
  rw [basisProjEnd_apply]
  exact congrArg (· • b i) rfl

private theorem basisProjOpOn_apply_ts {ι : Type*} [DecidableEq ι]
    (U : TopologicalSpace.Opens E) (b : Module.Basis ι ℝ E) (i j : ι) (x : U) :
    basisProjOpOn U b i x (openTs U x (b j)) = if j = i then openTs U x (b j) else 0 := by
  apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).injective
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).injective
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x (basisProjEnd U b i x _)) = _
  rw [basisProjEnd_apply, from_openTs]
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with h
  · rw [h, one_smul, from_openTs]
  · simp [map_zero]

omit [FiniteDimensional ℝ E] in
private theorem operatorField_open_ext_basis {ι : Type*} (U : TopologicalSpace.Opens E)
    (b : Module.Basis ι ℝ E) {K₁ K₂ : Haantjes.OperatorField 𝓘(ℝ, E) U}
    (h : ∀ (x : U) (i : ι), K₁ x (openTs U x (b i)) = K₂ x (openTs U x (b i))) :
    K₁ = K₂ := by
  ext x v
  let e : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1)
  have hv : v = ∑ i ∈ (b.repr (e v)).support, (b.repr (e v) i) • openTs U x (b i) := by
    apply e.injective
    have hs : e v = ∑ i ∈ (b.repr (e v)).support, (b.repr (e v) i) • b i := by
      simpa [Finsupp.linearCombination_apply,
        Finsupp.sum] using (b.linearCombination_repr (e v)).symm
    conv_lhs => rw [hs]
    conv_rhs => rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    exact congrArg (b.repr (e v) i • ·) (from_openTs U x (b i)).symm
  rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, h x i]

omit [FiniteDimensional ℝ E] in
private theorem operatorField_open_sum_apply {ι : Type*} (U : TopologicalSpace.Opens E)
    (s : Finset ι) (K : ι → Haantjes.OperatorField 𝓘(ℝ, E) U) (x : U) :
    (∑ i ∈ s, K i : Haantjes.OperatorField 𝓘(ℝ, E) U) x = ∑ i ∈ s, K i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Haantjes.OperatorField.zero_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Haantjes.OperatorField.add_apply, ih, Finset.sum_insert ha]

/-- Diagonal operator field on an open subset `U ⊆ E` scaling each basis direction `b i` by
`lam i`. -/
def diagBasisOpOn {ι : Type*} [Fintype ι] (U : TopologicalSpace.Opens E) (b : Module.Basis ι ℝ E)
    (lam : ι → C^∞⟮𝓘(ℝ, E), U; ℝ⟯) : Haantjes.OperatorField 𝓘(ℝ, E) U :=
  ∑ i, lam i • basisProjOpOn U b i

/-- Unfolding lemma for `diagBasisOpOn`. -/
theorem diagBasisOpOn_def {ι : Type*} [Fintype ι] (U : TopologicalSpace.Opens E)
    (b : Module.Basis ι ℝ E) (lam : ι → C^∞⟮𝓘(ℝ, E), U; ℝ⟯) :
    diagBasisOpOn U b lam = ∑ i, lam i • basisProjOpOn U b i := by rfl

private theorem diagBasisOpOn_apply_ts {ι : Type*} [Fintype ι] (U : TopologicalSpace.Opens E)
    (b : Module.Basis ι ℝ E) (lam : ι → C^∞⟮𝓘(ℝ, E), U; ℝ⟯) (x : U) (i : ι) :
    diagBasisOpOn U b lam x (openTs U x (b i)) = lam i x • openTs U x (b i) := by
  classical
  rw [diagBasisOpOn_def, operatorField_open_sum_apply, sum_apply]
  simp only [Haantjes.OperatorField.smul_contMDiffMap_apply, smul_apply,
    basisProjOpOn_apply_ts]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij; simp [hij.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Pointwise basis action of `diagBasisOpOn` under `tangentSpaceOpenEquiv`. -/
theorem diagBasisOpOn_apply_basis {ι : Type*} [Fintype ι] (U : TopologicalSpace.Opens E)
    (b : Module.Basis ι ℝ E) (lam : ι → C^∞⟮𝓘(ℝ, E), U; ℝ⟯) (x : U) (i : ι) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x
        (diagBasisOpOn U b lam x
          ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).symm
            (b i : TangentSpace 𝓘(ℝ, E) x.1))) =
      lam i x • (b i : TangentSpace 𝓘(ℝ, E) x.1) := by
  have hts : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).symm
      (b i : TangentSpace 𝓘(ℝ, E) x.1) = openTs U x (b i) := rfl
  rw [hts, diagBasisOpOn_apply_ts, map_smul]
  congr 1
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).injective
  rw [from_openTs]
  exact (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x.1
    (b i : TangentSpace 𝓘(ℝ, E) x.1)).symm

private theorem diagBasisOpOn_one {ι : Type*} [Fintype ι] (U : TopologicalSpace.Opens E)
    (b : Module.Basis ι ℝ E) :
    diagBasisOpOn U b (fun _ ↦ (1 : C^∞⟮𝓘(ℝ, E), U; ℝ⟯)) = 1 := by
  refine operatorField_open_ext_basis U b fun x i ↦ ?_
  rw [diagBasisOpOn_apply_ts, Haantjes.OperatorField.one_apply, ContinuousLinearMap.id_apply]
  simp

private theorem diagBasisOpOn_add {ι : Type*} [Fintype ι] (U : TopologicalSpace.Opens E)
    (b : Module.Basis ι ℝ E) (lam₁ lam₂ : ι → C^∞⟮𝓘(ℝ, E), U; ℝ⟯) :
    diagBasisOpOn U b lam₁ + diagBasisOpOn U b lam₂ = diagBasisOpOn U b (lam₁ + lam₂) := by
  refine operatorField_open_ext_basis U b fun x i ↦ ?_
  rw [Haantjes.OperatorField.add_apply, add_apply, diagBasisOpOn_apply_ts,
    diagBasisOpOn_apply_ts, diagBasisOpOn_apply_ts, Pi.add_apply, ContMDiffMap.coe_add,
    Pi.add_apply, add_smul]

private theorem diagBasisOpOn_mul {ι : Type*} [Fintype ι] (U : TopologicalSpace.Opens E)
    (b : Module.Basis ι ℝ E) (lam₁ lam₂ : ι → C^∞⟮𝓘(ℝ, E), U; ℝ⟯) :
    diagBasisOpOn U b lam₁ * diagBasisOpOn U b lam₂ = diagBasisOpOn U b (lam₁ * lam₂) := by
  refine operatorField_open_ext_basis U b fun x i ↦ ?_
  rw [Haantjes.OperatorField.mul_apply, ContinuousLinearMap.comp_apply, diagBasisOpOn_apply_ts,
    map_smul, diagBasisOpOn_apply_ts, diagBasisOpOn_apply_ts, Pi.mul_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply, smul_smul, mul_comm]

private theorem diagBasisOpOn_commute {ι : Type*} [Fintype ι] (U : TopologicalSpace.Opens E)
    (b : Module.Basis ι ℝ E) (lam₁ lam₂ : ι → C^∞⟮𝓘(ℝ, E), U; ℝ⟯) :
    Commute (diagBasisOpOn U b lam₁) (diagBasisOpOn U b lam₂) := by
  rw [Commute, SemiconjBy, diagBasisOpOn_mul, diagBasisOpOn_mul, mul_comm]

/-- Every diagonal operator field `diagBasisOpOn U b lam` on an open subset `U ⊆ E` is a
Haantjes operator. -/
theorem isHaantjesOperator_diagBasisOpOn {ι : Type*} [Fintype ι] (U : TopologicalSpace.Opens E)
    (b : Module.Basis ι ℝ E) (lam : ι → C^∞⟮𝓘(ℝ, E), U; ℝ⟯) :
    Haantjes.IsHaantjesOperator (diagBasisOpOn U b lam) := by
  rw [← Haantjes.isHaantjesOperatorOn_univ_iff]
  by_cases hne : Nonempty U
  · let openVec (i : ι) : Haantjes.VectorField 𝓘(ℝ, E) U :=
      { toFun := fun x ↦ openTs U x (b i)
        contMDiff_toFun := by
          intro x
          rw [contMDiffAt_section_iff]
          refine (contMDiffAt_const (c := b i)).congr_of_eventuallyEq ?_
          filter_upwards [
            (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x).open_baseSet.mem_nhds
              (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x),
            TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
              (I := 𝓘(ℝ, E)) x] with y hyU hsymm
          have hs := hsymm (b i)
          rw [TangentBundle.symmL_model_space] at hs
          have hOpen : openTs U y (b i) =
              (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x).symmL ℝ y (b i) := by
            apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) y).injective
            rw [hs]
            exact ContinuousLinearEquiv.apply_symm_apply _ _
          have hlin : (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x
                ⟨y, (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x).symmL ℝ y
                  (b i)⟩).2 =
              (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x).continuousLinearMapAt ℝ y
                ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x).symmL ℝ y
                  (b i)) := by
            rw [Trivialization.continuousLinearMapAt_apply,
              Trivialization.coe_linearMapAt_of_mem _ hyU]
          rw [hOpen, hlin]
          exact (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U →
            Type _) x).continuousLinearMapAt_symmL (R := ℝ) hyU (b i) }
    have hnat : Haantjes.IsNaturalFrameOn b univ openVec :=
      (Haantjes.isNaturalFrameOn_iff b univ openVec).mpr
        ⟨isOpen_univ, openSpaceChart U hne, subset_rfl, fun i x _ ↦ by
      erw [_root_.VectorField.mpullback_apply]
      let e : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E :=
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).trans
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1)
      have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (openSpaceChart U hne) x =
          (e : TangentSpace 𝓘(ℝ, E) x →L[ℝ] E) := by
        ext v
        rw [← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_openSpaceChart_apply]
        rfl
      have hinv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (openSpaceChart U hne) x).inverse =
          (e.symm : E →L[ℝ] TangentSpace 𝓘(ℝ, E) x) := by
        rw [hmf]
        exact ContinuousLinearMap.inverse_eq
          (by ext w; exact e.apply_symm_apply w) (by ext w; exact e.symm_apply_apply w)
      exact (congrArg (fun f : E →L[ℝ] TangentSpace 𝓘(ℝ, E) x ↦ f (b i)) hinv).symm⟩
    exact Haantjes.isHaantjesOperatorOn_of_diagonal_integrableFrame (X := openVec)
      ((Haantjes.isIntegrableFrameOn_iff b univ openVec).mpr
        ⟨openVec, hnat, Haantjes.AreEquivalentFramesOn.refl univ _⟩)
      (fun i ↦ (lam i).contMDiff.contMDiffOn)
      fun i x _ ↦ diagBasisOpOn_apply_ts U b lam x i
  · rw [Haantjes.isHaantjesOperatorOn_iff]
    intro _ _ x
    exact absurd ⟨x⟩ hne

/-- The Abelian Haantjes algebra of all operator fields on an open subset `U ⊆ E` that are
diagonal in the basis `b`. -/
def diagBasisHaantjesAlgebraOn {ι : Type*} [Fintype ι] (U : TopologicalSpace.Opens E)
    (b : Module.Basis ι ℝ E) : Haantjes.HaantjesAlgebra 𝓘(ℝ, E) U where
  toSubalgebra :=
    { carrier := { K | ∃ lam : ι → C^∞⟮𝓘(ℝ, E), U; ℝ⟯, K = diagBasisOpOn U b lam }
      mul_mem' := by rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩; exact ⟨_, diagBasisOpOn_mul U b l₁ l₂⟩
      one_mem' := ⟨fun _ ↦ 1, (diagBasisOpOn_one U b).symm⟩
      add_mem' := by rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩; exact ⟨_, diagBasisOpOn_add U b l₁ l₂⟩
      zero_mem' := ⟨0, operatorField_open_ext_basis U b fun x i ↦ by
        rw [Haantjes.OperatorField.zero_apply, zero_apply,
          diagBasisOpOn_apply_ts]
        simp⟩
      algebraMap_mem' := fun f ↦ ⟨fun _ ↦ f, operatorField_open_ext_basis U b fun x i ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Haantjes.OperatorField.smul_contMDiffMap_apply,
          smul_apply, Haantjes.OperatorField.one_apply,
          ContinuousLinearMap.id_apply, diagBasisOpOn_apply_ts]⟩ }
  isHaantjesOperator_mem' := by
    rintro K ⟨lam, rfl⟩
    exact isHaantjesOperator_diagBasisOpOn U b lam

/-- Membership characterization for `diagBasisHaantjesAlgebraOn`. -/
@[simp]
theorem mem_diagBasisHaantjesAlgebraOn {ι : Type*} [Fintype ι] (U : TopologicalSpace.Opens E)
    (b : Module.Basis ι ℝ E) (K : Haantjes.OperatorField 𝓘(ℝ, E) U) :
    K ∈ diagBasisHaantjesAlgebraOn U b ↔
      ∃ lam : ι → C^∞⟮𝓘(ℝ, E), U; ℝ⟯, K = diagBasisOpOn U b lam := by rfl

/-- `diagBasisHaantjesAlgebraOn U b` is Abelian. -/
theorem isAbelian_diagBasisHaantjesAlgebraOn {ι : Type*} [Fintype ι]
    (U : TopologicalSpace.Opens E) (b : Module.Basis ι ℝ E) :
    (diagBasisHaantjesAlgebraOn U b).IsAbelian := by
  rw [Haantjes.HaantjesAlgebra.isAbelian_iff]
  rintro _ ⟨l₁, rfl⟩ _ ⟨l₂, rfl⟩
  exact diagBasisOpOn_commute U b l₁ l₂

/-- The rank-one basis projections generate `diagBasisHaantjesAlgebraOn U b` as a free
`C^∞(U)`-module basis. -/
theorem isGeneratedByBasis_basisProjOpOn {ι : Type*} [Fintype ι]
    (U : TopologicalSpace.Opens E) (b : Module.Basis ι ℝ E) :
    (diagBasisHaantjesAlgebraOn U b).IsGeneratedByBasis (basisProjOpOn U b) := by
  classical
  rw [Haantjes.HaantjesAlgebra.isGeneratedByBasis_iff]
  refine ⟨?_, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rw [linearIndependent_iff']
    intro s c hc i hi
    ext x
    have h0 := congrArg (fun K : Haantjes.OperatorField 𝓘(ℝ, E) U ↦ K x (openTs U x (b i))) hc
    rw [operatorField_open_sum_apply, sum_apply,
      Haantjes.OperatorField.zero_apply, zero_apply] at h0
    simp only [Haantjes.OperatorField.smul_contMDiffMap_apply, smul_apply,
      basisProjOpOn_apply_ts] at h0
    rw [Finset.sum_eq_single i] at h0
    · simp only [↓reduceIte] at h0
      have h0' := congrArg (fun w ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x w)) h0
      rw [map_smul, map_smul, map_zero, map_zero, from_openTs] at h0'
      exact (smul_eq_zero.mp h0').resolve_right (b.ne_zero i)
    · intro j _ hji; simp [hji.symm]
    · intro hni; exact absurd hi hni
  · rintro K hK
    rcases hK with ⟨i, rfl⟩
    rw [SetLike.mem_coe, Haantjes.HaantjesAlgebra.mem_toSubmodule, mem_diagBasisHaantjesAlgebraOn]
    exact ⟨fun j ↦ if j = i then 1 else 0, operatorField_open_ext_basis U b fun x j ↦ by
      rw [basisProjOpOn_apply_ts, diagBasisOpOn_apply_ts]
      split_ifs with h <;> simp [h]⟩
  · rintro K hK
    rw [Haantjes.HaantjesAlgebra.mem_toSubmodule, mem_diagBasisHaantjesAlgebraOn] at hK
    rcases hK with ⟨lam, rfl⟩
    rw [diagBasisOpOn_def]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (lam i) (Submodule.subset_span (Set.mem_range_self i))

end OpenDiagonal

section PhaseSpaceOpenDiagonal

/-- Canonical rank-2 projection operator field onto `span {∂/∂q^α, ∂/∂p_α}` on an open subset
`U ⊆ PhaseSpace m`. -/
def pairProjOpOn {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m)) (α : Fin m) :
    Haantjes.OperatorField 𝓘(ℝ, PhaseSpace m) U :=
  basisProjOpOn U (Haantjes.phaseSpaceStdBasis m) (Sum.inl α) +
    basisProjOpOn U (Haantjes.phaseSpaceStdBasis m) (Sum.inr α)

/-- Unfolding lemma for `pairProjOpOn`. -/
theorem pairProjOpOn_def {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m)) (α : Fin m) :
    pairProjOpOn U α =
      basisProjOpOn U (Haantjes.phaseSpaceStdBasis m) (Sum.inl α) +
        basisProjOpOn U (Haantjes.phaseSpaceStdBasis m) (Sum.inr α) := by rfl

private theorem pairProjOpOn_apply_ts_inl {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m))
    (α j : Fin m) (x : U) :
    pairProjOpOn U α x (openTs U x (Haantjes.phaseSpaceStdBasis m (Sum.inl j))) =
      if j = α then openTs U x (Haantjes.phaseSpaceStdBasis m (Sum.inl j)) else 0 := by
  rw [pairProjOpOn_def, Haantjes.OperatorField.add_apply, add_apply,
    basisProjOpOn_apply_ts, basisProjOpOn_apply_ts]
  simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero]

private theorem pairProjOpOn_apply_ts_inr {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m))
    (α j : Fin m) (x : U) :
    pairProjOpOn U α x (openTs U x (Haantjes.phaseSpaceStdBasis m (Sum.inr j))) =
      if j = α then openTs U x (Haantjes.phaseSpaceStdBasis m (Sum.inr j)) else 0 := by
  rw [pairProjOpOn_def, Haantjes.OperatorField.add_apply, add_apply,
    basisProjOpOn_apply_ts, basisProjOpOn_apply_ts]
  simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_add]

/-- Operator field on `U ⊆ PhaseSpace m` diagonal in Darboux coordinates with equal eigenvalues
`lam α` on each canonical conjugate pair `(q^α, p_α)`. -/
def diagOpOn {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m))
    (lam : Fin m → C^∞⟮𝓘(ℝ, PhaseSpace m), U; ℝ⟯) :
    Haantjes.OperatorField 𝓘(ℝ, PhaseSpace m) U :=
  ∑ α, lam α • pairProjOpOn U α

/-- Unfolding lemma for `diagOpOn`. -/
theorem diagOpOn_def {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m))
    (lam : Fin m → C^∞⟮𝓘(ℝ, PhaseSpace m), U; ℝ⟯) :
    diagOpOn U lam = ∑ α, lam α • pairProjOpOn U α := by rfl

/-- Identification of `diagOpOn U lam` with `diagBasisOpOn` in the standard Darboux basis with
repeated eigenvalues `Sum.elim lam lam`. -/
theorem diagOpOn_eq_diagBasisOpOn {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m))
    (lam : Fin m → C^∞⟮𝓘(ℝ, PhaseSpace m), U; ℝ⟯) :
    diagOpOn U lam = diagBasisOpOn U (Haantjes.phaseSpaceStdBasis m) (Sum.elim lam lam) := by
  refine operatorField_open_ext_basis U (Haantjes.phaseSpaceStdBasis m) fun x j ↦ ?_
  rw [diagOpOn_def, operatorField_open_sum_apply, sum_apply,
    diagBasisOpOn_apply_ts]
  simp only [Haantjes.OperatorField.smul_contMDiffMap_apply, smul_apply]
  rcases j with j | j
  · simp only [Sum.elim_inl, pairProjOpOn_apply_ts_inl]
    rw [Finset.sum_eq_single j]
    · simp
    · intro α _ hαj; simp [hαj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · simp only [Sum.elim_inr, pairProjOpOn_apply_ts_inr]
    rw [Finset.sum_eq_single j]
    · simp
    · intro α _ hαj; simp [hαj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Every `diagOpOn U lam` is a Haantjes operator on `U`. -/
theorem isHaantjesOperator_diagOpOn {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m))
    (lam : Fin m → C^∞⟮𝓘(ℝ, PhaseSpace m), U; ℝ⟯) :
    Haantjes.IsHaantjesOperator (diagOpOn U lam) := by
  rw [diagOpOn_eq_diagBasisOpOn]
  exact isHaantjesOperator_diagBasisOpOn U (Haantjes.phaseSpaceStdBasis m) (Sum.elim lam lam)

/-- The canonical rank-`m` Abelian Haantjes algebra on an open subset `U ⊆ PhaseSpace m` of
operators diagonal in the Darboux basis with equal eigenvalues on each conjugate `(q^α, p_α)`
pair. -/
def haantjesAlgebraOn {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m)) :
    Haantjes.HaantjesAlgebra 𝓘(ℝ, PhaseSpace m) U where
  toSubalgebra :=
    { carrier := { K | ∃ lam : Fin m → C^∞⟮𝓘(ℝ, PhaseSpace m), U; ℝ⟯, K = diagOpOn U lam }
      mul_mem' := by
        rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
        refine ⟨l₁ * l₂, ?_⟩
        rw [diagOpOn_eq_diagBasisOpOn, diagOpOn_eq_diagBasisOpOn, diagOpOn_eq_diagBasisOpOn,
          diagBasisOpOn_mul]
        congr 1; ext j; rcases j with j | j <;> rfl
      one_mem' := ⟨fun _ ↦ 1, by
        rw [diagOpOn_eq_diagBasisOpOn, ← diagBasisOpOn_one U (Haantjes.phaseSpaceStdBasis m)]
        congr 1; ext j; rcases j with j | j <;> rfl⟩
      add_mem' := by
        rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
        refine ⟨l₁ + l₂, ?_⟩
        rw [diagOpOn_eq_diagBasisOpOn, diagOpOn_eq_diagBasisOpOn, diagOpOn_eq_diagBasisOpOn,
          diagBasisOpOn_add]
        congr 1; ext j; rcases j with j | j <;> rfl
      zero_mem' := ⟨0, operatorField_open_ext_basis U (Haantjes.phaseSpaceStdBasis m) fun x j ↦ by
        rw [Haantjes.OperatorField.zero_apply, zero_apply,
          diagOpOn_eq_diagBasisOpOn, diagBasisOpOn_apply_ts]
        rcases j with j | j <;> simp⟩
      algebraMap_mem' := fun f ↦ ⟨fun _ ↦ f,
        operatorField_open_ext_basis U (Haantjes.phaseSpaceStdBasis m) fun x j ↦ by
          rw [Algebra.algebraMap_eq_smul_one, Haantjes.OperatorField.smul_contMDiffMap_apply,
            smul_apply, Haantjes.OperatorField.one_apply,
            ContinuousLinearMap.id_apply, diagOpOn_eq_diagBasisOpOn, diagBasisOpOn_apply_ts]
          rcases j with j | j <;> rfl⟩ }
  isHaantjesOperator_mem' := by rintro _ ⟨lam, rfl⟩; exact isHaantjesOperator_diagOpOn U lam

/-- Membership characterization for `haantjesAlgebraOn`. -/
@[simp]
theorem mem_haantjesAlgebraOn {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m))
    (K : Haantjes.OperatorField 𝓘(ℝ, PhaseSpace m) U) :
    K ∈ haantjesAlgebraOn U ↔
      ∃ lam : Fin m → C^∞⟮𝓘(ℝ, PhaseSpace m), U; ℝ⟯, K = diagOpOn U lam := by rfl

/-- `haantjesAlgebraOn U` is Abelian. -/
theorem isAbelian_haantjesAlgebraOn {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m)) :
    (haantjesAlgebraOn U).IsAbelian := by
  rw [Haantjes.HaantjesAlgebra.isAbelian_iff]
  rintro _ ⟨l₁, rfl⟩ _ ⟨l₂, rfl⟩
  rw [diagOpOn_eq_diagBasisOpOn, diagOpOn_eq_diagBasisOpOn]
  exact diagBasisOpOn_commute U (Haantjes.phaseSpaceStdBasis m) _ _

/-- The conjugate-pair projections `pairProjOpOn U α` form a `C^∞(U)`-basis of
`haantjesAlgebraOn U`. -/
theorem isGeneratedByBasis_pairProjOpOn {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m)) :
    (haantjesAlgebraOn U).IsGeneratedByBasis (pairProjOpOn U) := by
  rw [Haantjes.HaantjesAlgebra.isGeneratedByBasis_iff]
  refine ⟨?_, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rw [linearIndependent_iff']
    intro s c hc α hα
    ext x
    have h0 := congrArg (fun K : Haantjes.OperatorField 𝓘(ℝ, PhaseSpace m) U ↦
      K x (openTs U x (Haantjes.phaseSpaceStdBasis m (Sum.inl α)))) hc
    rw [operatorField_open_sum_apply, sum_apply,
      Haantjes.OperatorField.zero_apply, zero_apply] at h0
    simp only [Haantjes.OperatorField.smul_contMDiffMap_apply, smul_apply,
      pairProjOpOn_apply_ts_inl] at h0
    rw [Finset.sum_eq_single α] at h0
    · simp only [↓reduceIte] at h0
      have h0' := congrArg (fun w ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x w)) h0
      rw [map_smul, map_smul, map_zero, map_zero, from_openTs] at h0'
      exact (smul_eq_zero.mp h0').resolve_right
        ((Haantjes.phaseSpaceStdBasis m).ne_zero (Sum.inl α))
    · intro β _ hβα; simp [hβα.symm]
    · intro hnα; exact absurd hα hnα
  · rintro K hK
    rcases hK with ⟨α, rfl⟩
    rw [SetLike.mem_coe, Haantjes.HaantjesAlgebra.mem_toSubmodule, mem_haantjesAlgebraOn]
    exact ⟨fun j ↦ if j = α then 1 else 0, by
      rw [diagOpOn_def, Finset.sum_eq_single α]
      · simp
      · intro β _ hβα; simp [hβα]
      · intro h; exact absurd (Finset.mem_univ α) h⟩
  · rintro K hK
    rw [Haantjes.HaantjesAlgebra.mem_toSubmodule, mem_haantjesAlgebraOn] at hK
    rcases hK with ⟨lam, rfl⟩
    rw [diagOpOn_def]
    exact Submodule.sum_mem _ fun α _ ↦
      Submodule.smul_mem _ (lam α) (Submodule.subset_span (Set.mem_range_self α))

private theorem stdOmegaOn_eval₂ {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m)) (x : U)
    (u v : TangentSpace 𝓘(ℝ, PhaseSpace m) x) :
    (stdOmegaOn U).eval₂ x u v =
      TauCeti.stdSymplecticForm
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x u))
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x v)) := by
  rw [stdOmegaOn_def, TauCeti.SmoothForm.eval₂_mpullback, stdOmega_def,
    TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply,
    ← mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.Manifold.mvfderiv_subtype_val_apply, TauCeti.Manifold.mvfderiv_subtype_val_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]

private theorem from_diagOpOn_apply {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m))
    (lam : Fin m → C^∞⟮𝓘(ℝ, PhaseSpace m), U; ℝ⟯) (x : U)
    (v : TangentSpace 𝓘(ℝ, PhaseSpace m) x) :
    let v' := NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x v)
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x
          (diagOpOn U lam x v)) =
      (WithLp.toLp 2 fun r : Fin m ↦ lam r x * v'.1 r,
       WithLp.toLp 2 fun r : Fin m ↦ lam r x * v'.2 r) := by
  intro v'
  have hv_eq : v = ∑ r : Fin m, (v'.1 r • openTs U x (qBasisVec r) +
      v'.2 r • openTs U x (pBasisVec r)) := by
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x).injective
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).injective
    rw [map_sum, map_sum]
    simp_rw [map_add, map_smul, from_openTs]
    exact phaseSpace_eq_sum_basis v'
  have hqb : ∀ r : Fin m, qBasisVec r = Haantjes.phaseSpaceStdBasis m (Sum.inl r) := fun r ↦ by
    rw [qBasisVec_def, Haantjes.phaseSpaceStdBasis_inl]
  have hpb : ∀ r : Fin m, pBasisVec r = Haantjes.phaseSpaceStdBasis m (Sum.inr r) := fun r ↦ by
    rw [pBasisVec_def, Haantjes.phaseSpaceStdBasis_inr]
  rw [hv_eq, map_sum]
  simp only [map_add, map_smul, diagOpOn_eq_diagBasisOpOn, hqb, hpb, diagBasisOpOn_apply_ts,
    Sum.elim_inl, Sum.elim_inr]
  rw [map_sum, map_sum]
  simp_rw [map_add, map_smul, from_openTs]
  ext k <;>
  · simp only [← hqb, ← hpb, Prod.fst_sum, Prod.snd_sum, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, qBasisVec_fst, qBasisVec_snd, pBasisVec_fst, pBasisVec_snd,
      smul_zero, add_zero, zero_add, WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro r _ hr; simp [hr]
    · intro hk; exact absurd (Finset.mem_univ k) hk

/-- `(U, stdOmegaOn U, haantjesAlgebraOn U)` is a symplectic-Haantjes (`ωℋ`) manifold. -/
theorem isSymplecticHaantjes_stdOmegaOn {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m)) :
    Haantjes.IsSymplecticHaantjes (stdOmegaOn U) (haantjesAlgebraOn U) where
  isSymplectic := isSymplectic_stdOmegaOn U
  isAbelian := isAbelian_haantjesAlgebraOn U
  compatible := by
    rintro _ ⟨lam, rfl⟩
    rw [Haantjes.isSymplecticCompatible_iff]
    intro x u v
    rw [stdOmegaOn_eval₂, stdOmegaOn_eval₂, TauCeti.stdSymplecticForm_apply,
      TauCeti.stdSymplecticForm_apply, from_diagOpOn_apply, from_diagOpOn_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring

/-- `(U, paperOmegaOn U, haantjesAlgebraOn U)` is a symplectic-Haantjes (`ωℋ`) manifold. -/
theorem isSymplecticHaantjes_paperOmegaOn {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m)) :
    Haantjes.IsSymplecticHaantjes (paperOmegaOn U) (haantjesAlgebraOn U) where
  isSymplectic := isSymplectic_paperOmegaOn U
  isAbelian := isAbelian_haantjesAlgebraOn U
  compatible := by
    intro K hK
    have hcomp := (isSymplecticHaantjes_stdOmegaOn U).compatible K hK
    rw [Haantjes.isSymplecticCompatible_iff] at hcomp ⊢
    intro x u v
    rw [paperOmegaOn_def, TauCeti.SmoothBundleForm.eval₂_neg,
      TauCeti.SmoothBundleForm.eval₂_neg, hcomp x u v]

/-- Canonical open chart `openSpaceChart U hne` forms diagonal coordinates for
`haantjesAlgebraOn U` in the Darboux basis `phaseSpaceStdBasis m`. -/
theorem isDiagonalCoordinates_haantjesAlgebraOn {m : ℕ}
    (U : TopologicalSpace.Opens (PhaseSpace m)) (hne : Nonempty U) :
    Haantjes.IsDiagonalCoordinates (haantjesAlgebraOn U) (openSpaceChart U hne)
      (Haantjes.phaseSpaceStdBasis m) := by
  rw [Haantjes.isDiagonalCoordinates_def]
  simp_rw [Haantjes.isBlockDiagonalInChart_def]
  intro K hK x _ a v hv
  rw [mem_haantjesAlgebraOn] at hK
  rcases hK with ⟨lam, rfl⟩
  rw [mvfderiv_openSpaceChart_apply, Submodule.mem_span_singleton] at hv
  rcases hv with ⟨c, hvc⟩
  have hv' : v = openTs U x (c • Haantjes.phaseSpaceStdBasis m a) := by
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x).injective
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).injective
    rw [from_openTs, hvc]
  rw [mvfderiv_openSpaceChart_apply, hv', openTs_smul, map_smul, map_smul, map_smul,
    diagOpOn_eq_diagBasisOpOn]
  change c • NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x
        (diagBasisOpOn U _ (Sum.elim lam lam) x (openTs U x (Haantjes.phaseSpaceStdBasis m a)))) ∈
    _
  rw [diagBasisOpOn_apply_ts, map_smul, map_smul, from_openTs, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- Canonical open chart `openSpaceChart U hne` forms Darboux–Haantjes coordinates for
`(stdOmegaOn U, haantjesAlgebraOn U)` adapted to `phaseSpaceBlock m`. -/
theorem isDarbouxHaantjesCoordinates_stdOmegaOn {m : ℕ}
    (U : TopologicalSpace.Opens (PhaseSpace m)) (hne : Nonempty U) :
    Haantjes.IsDarbouxHaantjesCoordinates (stdOmegaOn U) (haantjesAlgebraOn U)
      (openSpaceChart U hne) (TauCeti.stdSymplecticForm) (Haantjes.phaseSpaceBlock m) := by
  have hph := Haantjes.isDarbouxHaantjesCoordinates_phaseSpace m
  rw [Haantjes.isDarbouxHaantjesCoordinates_iff, Haantjes.isHaantjesCoordinates_def] at hph
  rw [Haantjes.isDarbouxHaantjesCoordinates_iff, Haantjes.isHaantjesCoordinates_def]
  simp_rw [Haantjes.isBlockDiagonalInChart_def]
  refine ⟨⟨hph.1.1, ?_⟩, ?_⟩
  · intro K hK x _ a v hv
    rw [mem_haantjesAlgebraOn] at hK
    rcases hK with ⟨lam, rfl⟩
    rw [mvfderiv_openSpaceChart_apply, Haantjes.phaseSpaceBlock_def, Submodule.mem_span_pair] at hv
    rcases hv with ⟨c₁, c₂, hvc⟩
    have hv' : v = openTs U x (c₁ • Haantjes.phaseSpaceStdBasis m (Sum.inl a) +
        c₂ • Haantjes.phaseSpaceStdBasis m (Sum.inr a)) := by
      apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x).injective
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).injective
      rw [from_openTs, hvc]
    rw [mvfderiv_openSpaceChart_apply, Haantjes.phaseSpaceBlock_def, hv', openTs_add, openTs_smul,
      openTs_smul, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_smul,
      map_smul, diagOpOn_eq_diagBasisOpOn]
    change c₁ • NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x
            (diagBasisOpOn U _ (Sum.elim lam lam) x
              (openTs U x (Haantjes.phaseSpaceStdBasis m (Sum.inl a))))) +
        c₂ • NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x
            (diagBasisOpOn U _ (Sum.elim lam lam) x
              (openTs U x (Haantjes.phaseSpaceStdBasis m (Sum.inr a))))) ∈ _
    rw [diagBasisOpOn_apply_ts, diagBasisOpOn_apply_ts, map_smul, map_smul, map_smul, map_smul,
      from_openTs, from_openTs, Sum.elim_inl, Sum.elim_inr, smul_smul, smul_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · intro x _ v w
    rw [stdOmegaOn_eval₂, mvfderiv_openSpaceChart_apply, mvfderiv_openSpaceChart_apply]

private theorem mvfderiv_restrict_eq_fderiv {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {U : TopologicalSpace.Opens E'} (f : C^∞⟮𝓘(ℝ, E'), U; ℝ⟯)
    (fAmb : E' → ℝ) (x : U) (hf_eq : ∀ y : U, f y = fAmb y.1)
    (hf_diff : DifferentiableAt ℝ fAmb x.1) (v : TangentSpace 𝓘(ℝ, E') x) :
    mvfderiv 𝓘(ℝ, E') f x v = fderiv ℝ fAmb x.1 (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E')) x v)) := by
  have heq : (f : U → ℝ) = fAmb ∘ Subtype.val := funext hf_eq
  rw [mvfderiv_apply_eq_mfderiv_apply, heq,
    mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.2 hf_diff)
      ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, ← mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.mvfderiv_eq_fderiv_apply]
  rfl

/-- Compatibility of `diagOpOn U lam` transpose on `dF` with proportional partial derivatives on
`PhaseSpace m`. -/
theorem transposeOneForm_diagOpOn_ofFunction {m : ℕ}
    (U : TopologicalSpace.Opens (PhaseSpace m))
    (lam : Fin m → C^∞⟮𝓘(ℝ, PhaseSpace m), U; ℝ⟯)
    (H F : C^∞⟮𝓘(ℝ, PhaseSpace m), U; ℝ⟯) (Hamb Famb : PhaseSpace m → ℝ)
    (hHeq : ∀ x : U, H x = Hamb x.1) (hFeq : ∀ x : U, F x = Famb x.1)
    (hHdiff : ∀ x : U, DifferentiableAt ℝ Hamb x.1)
    (hFdiff : ∀ x : U, DifferentiableAt ℝ Famb x.1)
    (hq : ∀ (x : U) (r : Fin m), pderivQ r Hamb x.1 = lam r x * pderivQ r Famb x.1)
    (hp : ∀ (x : U) (r : Fin m), pderivP r Hamb x.1 = lam r x * pderivP r Famb x.1) :
    (diagOpOn U lam).transposeOneForm
        (TauCeti.mextDerivₗ 𝓘(ℝ, PhaseSpace m) 0 (TauCeti.SmoothForm.ofFunction F)) =
      TauCeti.mextDerivₗ 𝓘(ℝ, PhaseSpace m) 0 (TauCeti.SmoothForm.ofFunction H) := by
  ext x v
  have hv_eq : v = fun _ : Fin 1 ↦ v 0 := funext fun i ↦ congrArg v (Fin.eq_zero i)
  rw [hv_eq, Haantjes.OperatorField.transposeOneForm_apply]
  have h1 : (fun _ : Fin 1 ↦ diagOpOn U lam x (v 0)) = ![diagOpOn U lam x (v 0)] := by
    ext i; fin_cases i; rfl
  have h2 : (fun _ : Fin 1 ↦ v 0) = ![v 0] := by ext i; fin_cases i; rfl
  rw [h1, h2, TauCeti.mextDerivₗ_zero_apply, TauCeti.mextDerivₗ_zero_apply]
  simp only [TauCeti.SmoothForm.ofFunction_apply_zero]
  rw [mvfderiv_restrict_eq_fderiv F Famb x hFeq (hFdiff x),
    mvfderiv_restrict_eq_fderiv H Hamb x hHeq (hHdiff x), from_diagOpOn_apply]
  set v' := NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x (v 0))
  conv_lhs => rw [phaseSpace_eq_sum_basis (WithLp.toLp 2 _, WithLp.toLp 2 _)]
  conv_rhs => rw [phaseSpace_eq_sum_basis v']
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [map_add, map_smul, smul_eq_mul, ← pderivQ_def, ← pderivP_def, hq x r, hp x r]
  ring

end PhaseSpaceOpenDiagonal

end Papers.arxiv_2509_19950
