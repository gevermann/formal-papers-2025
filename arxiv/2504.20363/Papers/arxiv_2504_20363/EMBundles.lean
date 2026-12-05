module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Langmead, "Discrete differential
   geometry in homotopy type theory", arXiv:2504.20363, https://arxiv.org/abs/2504.20363.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.ClassifyingSpace.HomotopyQuotient
public import PaperLib.AlgebraicTopology.EilenbergMacLane.DoldKanModel
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Homotopy.Contractible
public import Papers.arxiv_2504_20363.OctahedronSphere
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Basic
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Degree
public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Basic
public import TauCeti.Topology.Homotopy.HurewiczFibration.Basic
public import TauCeti.Topology.Homotopy.MappingPath.Fiber

import PaperLib.AlgebraicTopology.ClassifyingSpace.BalancedProduct
import PaperLib.Topology.CWComplex.Paracompact
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.UnitInterval
import Papers.arxiv_2504_20363.Torsors
import TauCeti.AlgebraicTopology.ClassifyingSpace.CWComplex
import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane
import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
import TauCeti.AlgebraicTopology.EilenbergMacLane.LoopSpace
import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
import TauCeti.Topology.Homotopy.HurewiczFibration.LocallyTrivial
import TauCeti.Topology.Homotopy.HurewiczFibration.Numerable
import TauCeti.Topology.Homotopy.MappingPath.PathFibration
import TauCeti.Topology.Homotopy.Path

/-!
# Unrestricted Eilenberg--Mac Lane Bundles and Scoccola's Factoring Criterion

This module formalizes the unrestricted topological `K(G, n)`-bundle theory of Section 2.2
(`discrete_gauge_theory_torsors.tex`, lines 31–65) of Greg Langmead, *Discrete differential
geometry in homotopy type theory* (`arXiv:2504.20363`), proving Theorem 2.7 (`thm:sco`, Scoccola
2020, Proposition 2.39) for arbitrary topological base spaces `M` under standard Lean axioms.

## Main declarations

* **Unrestricted classifying space `EM(G, n)` and associated action**: `EMClassifyingSpace`,
  `emClassifyingBasepoint`, `emClassifyingProj`, `emFiberIncl`, `emClassifyingSection`,
  `emAssociatedAction`, exact homotopy-group identifications (`emClassifyingPiOneMulEquiv`,
  `emClassifyingPiSuccMulEquiv`, `subsingleton_homotopyGroup_emClassifyingSpace`), and Hurewicz
  fibration property `isHurewiczFibration_emClassifyingProj`.
* **Universal `K(G, n)`-fibration and pullback invariance**: `EMPathSpace`, `emPathProj`,
  `EMUniversalTotalSpace`, `emUniversalProj`, `isHurewiczFibration_emUniversalProj`,
  `EMPullback`, `emPullbackProj`, `emPullback_fiberHomotopyEquiv_of_homotopy`, and
  `emPullback_emUniversalProj_comp_fiberIncl_homeomorph`.
* **Theorem 2.7 (unrestricted)**: `emBundle_factors_principal_iff_nullhomotopic` and
  `emBundle_factors_principal_fibration_of_nullhomotopic`.
* **Non-trivial 2D and non-orientable witnesses**: `octahedronNontrivialPrincipalBundleWitness`,
  `nonOrientableEMBundle_not_nullhomotopic`, and `emBundle_factors_principal_nonvacuity`.
-/

public section

noncomputable section

open scoped ContinuousMap Topology Topology.Homotopy unitInterval
open AlgebraicTopology.EilenbergMacLane

namespace Papers.arxiv_2504_20363

universe u v w

/-! ### Unrestricted Classifying Space `EM(G, n)` and Associated Action -/

section EMClassifyingSpace

/-- Classifying space `EM(G, n) := K(G, n + 1)_{h Aut(G)}` of `K(G, n)`-bundles for an abelian
group `G` and `n : ℕ` (with `n ≥ 1` for `K(G, n)`-bundles), constructed as the Borel homotopy
quotient of the functorial Dold--Kan model `doldKanSpace G (n + 1)` under the continuous pointed
`MulAut G`-action. -/
def EMClassifyingSpace (G : Type u) [CommGroup G] (n : ℕ) : Type u :=
  TauCeti.homotopyQuotient (MulAut G) (doldKanSpace G (n + 1))

instance instTopologicalSpaceEMClassifyingSpace (G : Type u) [CommGroup G] (n : ℕ) :
    TopologicalSpace (EMClassifyingSpace G n) :=
  inferInstanceAs
    (TopologicalSpace (TauCeti.homotopyQuotient (MulAut G) (doldKanSpace G (n + 1))))

instance instNonemptyEMClassifyingSpace (G : Type u) [CommGroup G] (n : ℕ) :
    Nonempty (EMClassifyingSpace G n) :=
  inferInstanceAs (Nonempty (TauCeti.homotopyQuotient (MulAut G) (doldKanSpace G (n + 1))))

instance instPathConnectedSpaceEMClassifyingSpace (G : Type u) [CommGroup G] (n : ℕ) :
    PathConnectedSpace (EMClassifyingSpace G n) :=
  inferInstanceAs
    (PathConnectedSpace (TauCeti.homotopyQuotient (MulAut G) (doldKanSpace G (n + 1))))

/-- Distinguished basepoint `[e₀, *]` of `EMClassifyingSpace G n`. -/
def emClassifyingBasepoint (G : Type u) [CommGroup G] (n : ℕ) :
    EMClassifyingSpace G n :=
  TauCeti.homotopyQuotientFiberIncl (MulAut G) (doldKanSpace G (n + 1))
    (doldKanBasepoint G (n + 1))

/-- Canonical Borel projection `EM(G, n) → K(Aut(G), 1)`. -/
def emClassifyingProj (G : Type u) [CommGroup G] (n : ℕ) :
    C(EMClassifyingSpace G n, TauCeti.classifyingSpace (MulAut G)) :=
  TauCeti.homotopyQuotientProj (MulAut G) (doldKanSpace G (n + 1))

/-- Canonical inclusion `K(G, n + 1) → EM(G, n)` of the basepoint fiber. -/
def emFiberIncl (G : Type u) [CommGroup G] (n : ℕ) :
    C(doldKanSpace G (n + 1), EMClassifyingSpace G n) :=
  TauCeti.homotopyQuotientFiberIncl (MulAut G) (doldKanSpace G (n + 1))

/-- Canonical basepoint section `K(Aut(G), 1) → EM(G, n)` induced by the `MulAut G`-fixed
basepoint of `doldKanSpace G (n + 1)`. -/
def emClassifyingSection (G : Type u) [CommGroup G] (n : ℕ) :
    C(TauCeti.classifyingSpace (MulAut G), EMClassifyingSpace G n) :=
  TauCeti.homotopyQuotientSection (doldKanBasepoint_mem_fixedPoints G (n + 1))

/-- `emFiberIncl G n` sends `doldKanBasepoint G (n + 1)` to `emClassifyingBasepoint G n`. -/
@[simp, grind =]
theorem emFiberIncl_basepoint (G : Type u) [CommGroup G] (n : ℕ) :
    emFiberIncl G n (doldKanBasepoint G (n + 1)) = emClassifyingBasepoint G n := by rfl

/-- `emClassifyingProj G n` sends the fiber inclusion to the basepoint of `K(Aut(G), 1)`. -/
@[simp, grind =]
theorem emClassifyingProj_fiberIncl (G : Type u) [CommGroup G] (n : ℕ)
    (x : doldKanSpace G (n + 1)) :
    emClassifyingProj G n (emFiberIncl G n x) = TauCeti.classifyingSpaceBasepoint (MulAut G) :=
  TauCeti.homotopyQuotientProj_fiberIncl (MulAut G) (doldKanSpace G (n + 1)) x

/-- Composition of `emClassifyingProj G n` with `emFiberIncl G n` is constant. -/
@[simp]
theorem emClassifyingProj_comp_fiberIncl (G : Type u) [CommGroup G] (n : ℕ) :
    (emClassifyingProj G n).comp (emFiberIncl G n) =
      ContinuousMap.const (doldKanSpace G (n + 1))
        (TauCeti.classifyingSpaceBasepoint (MulAut G)) :=
  TauCeti.homotopyQuotientProj_comp_fiberIncl (MulAut G) (doldKanSpace G (n + 1))

/-- `emFiberIncl G n` is injective. -/
theorem emFiberIncl_injective (G : Type u) [CommGroup G] (n : ℕ) :
    Function.Injective (emFiberIncl G n) :=
  TauCeti.homotopyQuotientFiberIncl_injective (MulAut G) (doldKanSpace G (n + 1))

/-- `emClassifyingSection G n` is a right inverse to `emClassifyingProj G n` pointwise. -/
@[simp, grind =]
theorem emClassifyingProj_section (G : Type u) [CommGroup G] (n : ℕ)
    (b : TauCeti.classifyingSpace (MulAut G)) :
    emClassifyingProj G n (emClassifyingSection G n b) = b :=
  TauCeti.homotopyQuotientProj_section (doldKanBasepoint_mem_fixedPoints G (n + 1)) b

/-- `emClassifyingSection G n` is a right inverse to `emClassifyingProj G n`. -/
@[simp, grind =]
theorem emClassifyingProj_comp_section (G : Type u) [CommGroup G] (n : ℕ) :
    (emClassifyingProj G n).comp (emClassifyingSection G n) =
      ContinuousMap.id (TauCeti.classifyingSpace (MulAut G)) :=
  TauCeti.homotopyQuotientProj_comp_section (doldKanBasepoint_mem_fixedPoints G (n + 1))

/-- `emClassifyingSection G n` maps the basepoint of `K(Aut(G), 1)` to
`emClassifyingBasepoint G n`. -/
@[simp, grind =]
theorem emClassifyingSection_basepoint (G : Type u) [CommGroup G] (n : ℕ) :
    emClassifyingSection G n (TauCeti.classifyingSpaceBasepoint (MulAut G)) =
      emClassifyingBasepoint G n :=
  TauCeti.homotopyQuotientSection_basepoint (doldKanBasepoint_mem_fixedPoints G (n + 1))

private def emClassifyingFiberHomeomorph (G : Type u) [CommGroup G] (n : ℕ) :
    doldKanSpace G (n + 1) ≃ₜ
      { z : EMClassifyingSpace G n //
        emClassifyingProj G n z = TauCeti.classifyingSpaceBasepoint (MulAut G) } :=
  TauCeti.homotopyQuotientFiberHomeomorph (MulAut G) (doldKanSpace G (n + 1))

private lemma emClassifyingFiberHomeomorph_coe (G : Type u) [CommGroup G] (n : ℕ)
    (x : doldKanSpace G (n + 1)) :
    (emClassifyingFiberHomeomorph G n x : EMClassifyingSpace G n) = emFiberIncl G n x :=
  TauCeti.homotopyQuotientFiberHomeomorph_apply_coe (MulAut G) (doldKanSpace G (n + 1)) x

/-- Associated action `f_• : M → K(Aut(G), 1)` of an arbitrary `K(G, n)`-bundle
`f : C(M, EMClassifyingSpace G n)`. -/
def emAssociatedAction {G : Type u} [CommGroup G] {n : ℕ}
    {M : Type w} [TopologicalSpace M] (f : C(M, EMClassifyingSpace G n)) :
    C(M, TauCeti.classifyingSpace (MulAut G)) :=
  (emClassifyingProj G n).comp f

/-- Definitional formula for `emAssociatedAction`. -/
theorem emAssociatedAction_def {G : Type u} [CommGroup G] {n : ℕ}
    {M : Type w} [TopologicalSpace M] (f : C(M, EMClassifyingSpace G n)) :
    emAssociatedAction f = (emClassifyingProj G n).comp f := by rfl

/-- Pointwise evaluation of `emAssociatedAction`. -/
@[simp, grind =]
theorem emAssociatedAction_apply {G : Type u} [CommGroup G] {n : ℕ}
    {M : Type w} [TopologicalSpace M] (f : C(M, EMClassifyingSpace G n)) (m : M) :
    emAssociatedAction f m = emClassifyingProj G n (f m) := by rfl

/-- `EMClassifyingSpace G n` is path-connected. -/
theorem pathConnectedSpace_emClassifyingSpace (G : Type u) [CommGroup G] (n : ℕ) :
    PathConnectedSpace (EMClassifyingSpace G n) :=
  inferInstance

/-- The fundamental group of `EMClassifyingSpace G n` is canonically isomorphic to `MulAut G`. -/
def emClassifyingFundamentalGroupMulEquiv (G : Type u) [CommGroup G] (n : ℕ) [NeZero n] :
    FundamentalGroup (EMClassifyingSpace G n) (emClassifyingBasepoint G n) ≃* MulAut G :=
  let projHom :
      FundamentalGroup (EMClassifyingSpace G n) (emClassifyingBasepoint G n) →*
        FundamentalGroup (TauCeti.classifyingSpace (MulAut G))
          (TauCeti.classifyingSpaceBasepoint (MulAut G)) :=
    FundamentalGroup.mapOfEq (emClassifyingProj G n) (emClassifyingProj_fiberIncl G n _)
  have h1ne : (1 : ℕ) ≠ n + 1 := by have := NeZero.pos n; omega
  have hsubπ1 : Subsingleton (π_ 1 (doldKanSpace G (n + 1)) (doldKanBasepoint G (n + 1))) :=
    subsingleton_homotopyGroup_doldKanSpace G (n + 1) one_ne_zero h1ne
  have _ :
      Subsingleton (FundamentalGroup (doldKanSpace G (n + 1)) (doldKanBasepoint G (n + 1))) :=
    HomotopyGroup.pi1EquivFundamentalGroup.symm.subsingleton_congr.2 hsubπ1
  have hinj : Function.Injective projHom := by
    refine (injective_iff_map_eq_one projHom).mpr fun γ hγ ↦ ?_
    obtain ⟨δ, hδ⟩ :=
      (TauCeti.mem_range_fundamentalGroupMap_homotopyQuotientFiberIncl_iff
        (G := MulAut G) (X := doldKanSpace G (n + 1))
        (x₀ := doldKanBasepoint G (n + 1))).mpr hγ
    rw [← hδ, Subsingleton.elim δ 1, map_one]; rfl
  have hsurj : Function.Surjective projHom :=
    TauCeti.surjective_fundamentalGroupMap_homotopyQuotientProj
      (G := MulAut G) (X := doldKanSpace G (n + 1)) (doldKanBasepoint G (n + 1))
  (MulEquiv.ofBijective projHom ⟨hinj, hsurj⟩).trans
    (TauCeti.classifyingSpaceFundamentalGroupMulEquiv (MulAut G))

/-- `π₁(EMClassifyingSpace G n) ≃* MulAut G`. -/
def emClassifyingPiOneMulEquiv (G : Type u) [CommGroup G] (n : ℕ) [NeZero n] :
    π_ 1 (EMClassifyingSpace G n) (emClassifyingBasepoint G n) ≃* MulAut G :=
  HomotopyGroup.pi1MulEquivFundamentalGroup.trans (emClassifyingFundamentalGroupMulEquiv G n)

/-- `π_{n + 1}(EMClassifyingSpace G n) ≃* G`. -/
def emClassifyingPiSuccMulEquiv (G : Type u) [CommGroup G] (n : ℕ) [NeZero n] :
    π_ (n + 1) (EMClassifyingSpace G n) (emClassifyingBasepoint G n) ≃* G :=
  have hn : n - 1 + 2 = n + 1 := by have := NeZero.pos n; omega
  let eFin : Fin (n - 1 + 2) ≃ Fin (n + 1) := finCongr hn
  let eFib :
      π_ (n - 1 + 2) (doldKanSpace G (n + 1)) (doldKanBasepoint G (n + 1)) ≃*
        π_ (n - 1 + 2) (EMClassifyingSpace G n) (emClassifyingBasepoint G n) :=
    TauCeti.homotopyQuotientFiberInclHomotopyGroupMulEquiv
      (G := MulAut G) (X := doldKanSpace G (n + 1)) (n - 1) (doldKanBasepoint G (n + 1))
  let e1 : π_ (n + 1) (EMClassifyingSpace G n) (emClassifyingBasepoint G n) ≃*
      π_ (n - 1 + 2) (EMClassifyingSpace G n) (emClassifyingBasepoint G n) :=
    HomotopyGroup.congrMulEquiv eFin.symm
  let e2 : π_ (n - 1 + 2) (doldKanSpace G (n + 1)) (doldKanBasepoint G (n + 1)) ≃*
      π_ (n + 1) (doldKanSpace G (n + 1)) (doldKanBasepoint G (n + 1)) :=
    HomotopyGroup.congrMulEquiv eFin
  ((e1.trans eFib.symm).trans e2).trans (doldKanPiMulEquiv G (n + 1))

/-- Every homotopy group `π_k(EMClassifyingSpace G n)` with `k ≠ 0, 1, n + 1` is trivial. -/
theorem subsingleton_homotopyGroup_emClassifyingSpace (G : Type u) [CommGroup G]
    (n : ℕ) {k : ℕ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkn : k ≠ n + 1) :
    Subsingleton (π_ k (EMClassifyingSpace G n) (emClassifyingBasepoint G n)) := by
  have _ : NeZero k := ⟨hk0⟩
  have hk2 : k - 2 + 2 = k := by omega
  let eFin : Fin (k - 2 + 2) ≃ Fin k := finCongr hk2
  let eFib :
      π_ (k - 2 + 2) (doldKanSpace G (n + 1)) (doldKanBasepoint G (n + 1)) ≃*
        π_ (k - 2 + 2) (EMClassifyingSpace G n) (emClassifyingBasepoint G n) :=
    TauCeti.homotopyQuotientFiberInclHomotopyGroupMulEquiv
      (G := MulAut G) (X := doldKanSpace G (n + 1)) (k - 2) (doldKanBasepoint G (n + 1))
  let eEM : π_ k (EMClassifyingSpace G n) (emClassifyingBasepoint G n) ≃*
      π_ k (doldKanSpace G (n + 1)) (doldKanBasepoint G (n + 1)) :=
    ((HomotopyGroup.congrMulEquiv eFin.symm).trans eFib.symm).trans
      (HomotopyGroup.congrMulEquiv eFin)
  exact eEM.toEquiv.subsingleton_congr.2
    (subsingleton_homotopyGroup_doldKanSpace G (n + 1) hk0 hkn)

/-- The classifying projection `emClassifyingProj G n : EM(G, n) → K(Aut(G), 1)` is a Hurewicz
fibration with homotopy lifting property against arbitrary topological spaces. -/
theorem isHurewiczFibration_emClassifyingProj (G : Type u) [CommGroup G] (n : ℕ) :
    TauCeti.IsHurewiczFibration.{w} (emClassifyingProj G n) := by
  have _ : NormalSpace (TauCeti.classifyingSpace (MulAut G)) := Topology.CWComplex.normalSpace_univ
  have _ : ParacompactSpace (TauCeti.classifyingSpace (MulAut G)) :=
    Topology.CWComplex.paracompactSpace_univ
  exact TauCeti.isHurewiczFibration_of_exists_trivialization
    (TauCeti.exists_homotopyQuotientTrivialization (MulAut G) (doldKanSpace G (n + 1)))

end EMClassifyingSpace

/-! ### Universal `K(G, n)`-Bundle and Principal Path-Space Fibration -/

section UniversalBundle

/-- Contractible path space `P_* K(G, n + 1)` based at `doldKanBasepoint G (n + 1)`. -/
@[expose] def EMPathSpace (G : Type u) [CommGroup G] (n : ℕ) : Type u :=
  TauCeti.MappingPathFiber (ContinuousMap.id (doldKanSpace G (n + 1)))
    (doldKanBasepoint G (n + 1))

instance instTopologicalSpaceEMPathSpace (G : Type u) [CommGroup G] (n : ℕ) :
    TopologicalSpace (EMPathSpace G n) :=
  inferInstanceAs
    (TopologicalSpace (TauCeti.MappingPathFiber (ContinuousMap.id (doldKanSpace G (n + 1)))
      (doldKanBasepoint G (n + 1))))

instance instContractibleSpaceEMPathSpace (G : Type u) [CommGroup G] (n : ℕ) :
    ContractibleSpace (EMPathSpace G n) :=
  inferInstanceAs
    (ContractibleSpace (TauCeti.MappingPathFiber (ContinuousMap.id (doldKanSpace G (n + 1)))
      (doldKanBasepoint G (n + 1))))

/-- Constant path basepoint in `EMPathSpace G n`. -/
def emPathSpaceBasepoint (G : Type u) [CommGroup G] (n : ℕ) : EMPathSpace G n :=
  ⟨(doldKanBasepoint G (n + 1), ContinuousMap.const I (doldKanBasepoint G (n + 1))), rfl, rfl⟩

/-- Path-fibration projection `P_* K(G, n + 1) → K(G, n + 1)` evaluating paths at `0`. -/
def emPathProj (G : Type u) [CommGroup G] (n : ℕ) :
    C(EMPathSpace G n, doldKanSpace G (n + 1)) :=
  TauCeti.MappingPathFiber.proj (ContinuousMap.id (doldKanSpace G (n + 1)))
    (doldKanBasepoint G (n + 1))

/-- Evaluation of `emPathProj G n` at `emPathSpaceBasepoint G n`. -/
@[simp, grind =]
theorem emPathProj_basepoint (G : Type u) [CommGroup G] (n : ℕ) :
    emPathProj G n (emPathSpaceBasepoint G n) = doldKanBasepoint G (n + 1) :=
  TauCeti.MappingPathFiber.proj_apply _ _ _

/-- `emPathProj G n : P_* K(G, n + 1) → K(G, n + 1)` is a Hurewicz fibration. -/
theorem isHurewiczFibration_emPathProj (G : Type u) [CommGroup G] (n : ℕ) :
    TauCeti.IsHurewiczFibration.{w} (emPathProj G n) :=
  TauCeti.MappingPathFiber.isHurewiczFibration_proj
    (ContinuousMap.id (doldKanSpace G (n + 1))) (doldKanBasepoint G (n + 1))

/-- The basepoint fiber of `emPathProj G n` is an Eilenberg--Mac Lane space `K(G, n)`. -/
theorem isEilenbergMacLaneSpace_emPathProj_fiber (G : Type u) [CommGroup G] (n : ℕ) [NeZero n] :
    TauCeti.IsEilenbergMacLaneSpace G n
      {e : EMPathSpace G n // emPathProj G n e = doldKanBasepoint G (n + 1)}
      ⟨emPathSpaceBasepoint G n, emPathProj_basepoint G n⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hEM := isEilenbergMacLaneSpace_doldKanSpace G (m + 2)
  let φ := TauCeti.MappingPathFiber.projFiberHomeomorphPath
    (ContinuousMap.id (doldKanSpace G (m + 2))) (doldKanBasepoint G (m + 2))
    (doldKanBasepoint G (m + 2))
  exact hEM.loopSpace.of_homotopyEquiv φ.symm.toHomotopyEquiv
    ⟨emPathSpaceBasepoint G (m + 1), emPathProj_basepoint G (m + 1)⟩

instance instMulActionMulAutEMPathSpace (G : Type u) [CommGroup G] (n : ℕ) :
    MulAction (MulAut G) (EMPathSpace G n) where
  smul α p :=
    ⟨(α • p.val.1, (doldKanMap α.toMonoidHom (n + 1)).comp p.val.2),
      by simp [doldKanSmul_def, p.property.1],
      by simp [doldKanMap_basepoint, p.property.2]⟩
  one_smul p := by
    apply Subtype.ext; ext1
    · change (1 : MulAut G) • p.val.1 = p.val.1; exact one_smul _ _
    · ext t; change doldKanMap (1 : MulAut G).toMonoidHom (n + 1) (p.val.2 t) = p.val.2 t
      rw [← doldKanSmul_def, one_smul]
  mul_smul α β p := by
    apply Subtype.ext; ext1
    · change (α * β) • p.val.1 = α • (β • p.val.1); exact mul_smul α β _
    · ext t
      change doldKanMap (α * β).toMonoidHom (n + 1) (p.val.2 t) =
        doldKanMap α.toMonoidHom (n + 1) (doldKanMap β.toMonoidHom (n + 1) (p.val.2 t))
      simp only [← doldKanSmul_def, mul_smul]

instance instContinuousConstSMulMulAutEMPathSpace (G : Type u) [CommGroup G] (n : ℕ) :
    ContinuousConstSMul (MulAut G) (EMPathSpace G n) where
  continuous_const_smul α :=
    Continuous.subtype_mk
      (((continuous_const_smul α).comp (continuous_fst.comp continuous_subtype_val)).prodMk
        ((ContinuousMap.continuous_postcomp (doldKanMap α.toMonoidHom (n + 1))).comp
          (continuous_snd.comp continuous_subtype_val))) _

/-- The `MulAut G`-action on `EMPathSpace G n` fixes `emPathSpaceBasepoint G n`. -/
@[simp]
theorem smul_emPathSpaceBasepoint (G : Type u) [CommGroup G] (n : ℕ) (α : MulAut G) :
    α • emPathSpaceBasepoint G n = emPathSpaceBasepoint G n := by
  apply Subtype.ext; ext1
  · exact smul_doldKanBasepoint G (n + 1) α
  · ext t
    change doldKanMap α.toMonoidHom (n + 1) (doldKanBasepoint G (n + 1)) =
      doldKanBasepoint G (n + 1)
    exact doldKanMap_basepoint α.toMonoidHom (n + 1)

/-- `emPathSpaceBasepoint G n` is fixed by the entire `MulAut G`-action. -/
theorem emPathSpaceBasepoint_mem_fixedPoints (G : Type u) [CommGroup G] (n : ℕ) :
    emPathSpaceBasepoint G n ∈ MulAction.fixedPoints (MulAut G) (EMPathSpace G n) :=
  fun α ↦ smul_emPathSpaceBasepoint G n α

/-- `emPathProj G n` is `MulAut G`-equivariant. -/
@[simp]
theorem emPathProj_smul (G : Type u) [CommGroup G] (n : ℕ)
    (α : MulAut G) (p : EMPathSpace G n) :
    emPathProj G n (α • p) = α • emPathProj G n p := by
  have h1 :
      TauCeti.MappingPathFiber.proj (ContinuousMap.id (doldKanSpace G (n + 1)))
        (doldKanBasepoint G (n + 1)) (α • p) = (α • p).val.1 :=
    TauCeti.MappingPathFiber.proj_apply _ _ _
  have h2 :
      TauCeti.MappingPathFiber.proj (ContinuousMap.id (doldKanSpace G (n + 1)))
        (doldKanBasepoint G (n + 1)) p = p.val.1 :=
    TauCeti.MappingPathFiber.proj_apply _ _ _
  exact h1.trans (congrArg (α • ·) h2).symm

/-- Total space `E_univ := (P_* K(G, n + 1))_{h Aut(G)}` of the universal `K(G, n)`-bundle
over `EM(G, n)`. -/
@[expose] def EMUniversalTotalSpace (G : Type u) [CommGroup G] (n : ℕ) : Type u :=
  TauCeti.homotopyQuotient (MulAut G) (EMPathSpace G n)

instance instTopologicalSpaceEMUniversalTotalSpace (G : Type u) [CommGroup G] (n : ℕ) :
    TopologicalSpace (EMUniversalTotalSpace G n) :=
  inferInstanceAs (TopologicalSpace (TauCeti.homotopyQuotient (MulAut G) (EMPathSpace G n)))

/-- Basepoint `[e₀, const]` in `EMUniversalTotalSpace G n`. -/
def emUniversalBasepoint (G : Type u) [CommGroup G] (n : ℕ) :
    EMUniversalTotalSpace G n :=
  TauCeti.homotopyQuotientFiberIncl (MulAut G) (EMPathSpace G n) (emPathSpaceBasepoint G n)

/-- Universal `K(G, n)`-bundle projection `EMUniversalTotalSpace G n → EMClassifyingSpace G n`. -/
def emUniversalProj (G : Type u) [CommGroup G] (n : ℕ) :
    C(EMUniversalTotalSpace G n, EMClassifyingSpace G n) :=
  TauCeti.homotopyQuotientMap (MonoidHom.id (MulAut G)) (emPathProj G n)
    (fun α p ↦ emPathProj_smul G n α p)

/-- `emUniversalProj G n` sends `emUniversalBasepoint G n` to `emClassifyingBasepoint G n`. -/
@[simp, grind =]
theorem emUniversalProj_basepoint (G : Type u) [CommGroup G] (n : ℕ) :
    emUniversalProj G n (emUniversalBasepoint G n) = emClassifyingBasepoint G n :=
  (TauCeti.homotopyQuotientMap_fiberIncl (MonoidHom.id (MulAut G)) (emPathProj G n)
    (fun α p ↦ emPathProj_smul G n α p) (emPathSpaceBasepoint G n)).trans
    (congrArg (TauCeti.homotopyQuotientFiberIncl (MulAut G) (doldKanSpace G (n + 1)))
      (emPathProj_basepoint G n))

/-- `emUniversalProj G n` intertwines the Borel projection of `EMUniversalTotalSpace G n` with
`emClassifyingProj G n`. -/
@[simp]
theorem emClassifyingProj_comp_emUniversalProj (G : Type u) [CommGroup G] (n : ℕ) :
    (emClassifyingProj G n).comp (emUniversalProj G n) =
      TauCeti.homotopyQuotientProj (MulAut G) (EMPathSpace G n) := by
  change (TauCeti.homotopyQuotientProj (MulAut G) (doldKanSpace G (n + 1))).comp
      (TauCeti.homotopyQuotientMap (MonoidHom.id (MulAut G)) (emPathProj G n) _) = _
  rw [TauCeti.homotopyQuotientProj_comp_map, MonoidHom.classifyingSpaceMap_id,
    ContinuousMap.id_comp]

private def emUniversalFiberIncl (G : Type u) [CommGroup G] (n : ℕ) :
    C(EMPathSpace G n, EMUniversalTotalSpace G n) :=
  TauCeti.homotopyQuotientFiberIncl (MulAut G) (EMPathSpace G n)

private lemma emUniversalProj_fiberIncl (G : Type u) [CommGroup G] (n : ℕ)
    (p : EMPathSpace G n) :
    emUniversalProj G n (emUniversalFiberIncl G n p) = emFiberIncl G n (emPathProj G n p) :=
  TauCeti.homotopyQuotientMap_fiberIncl (MonoidHom.id (MulAut G)) (emPathProj G n)
    (fun α q ↦ emPathProj_smul G n α q) p

private def emUniversalFiberHomeomorph (G : Type u) [CommGroup G] (n : ℕ) :
    EMPathSpace G n ≃ₜ
      { z : EMUniversalTotalSpace G n //
        TauCeti.homotopyQuotientProj (MulAut G) (EMPathSpace G n) z =
          TauCeti.classifyingSpaceBasepoint (MulAut G) } :=
  TauCeti.homotopyQuotientFiberHomeomorph (MulAut G) (EMPathSpace G n)

private lemma emUniversalFiberHomeomorph_coe (G : Type u) [CommGroup G] (n : ℕ)
    (p : EMPathSpace G n) :
    (emUniversalFiberHomeomorph G n p : EMUniversalTotalSpace G n) = emUniversalFiberIncl G n p :=
  TauCeti.homotopyQuotientFiberHomeomorph_apply_coe (MulAut G) (EMPathSpace G n) p

private lemma emUniversalProj_restrictPreimage_isHurewiczFibration
    (G : Type u) [CommGroup G] (n : ℕ)
    (e₀ : TauCeti.universalGSpace (MulAut G)) :
    let hq := TauCeti.isQuotientCoveringMap_classifyingSpaceProj (MulAut G)
    let U := (hq.isLocalHomeomorph.localInverseAt e₀).source
    let V : Set (EMClassifyingSpace G n) := (emClassifyingProj G n) ⁻¹' U
    TauCeti.IsHurewiczFibration.{w} (V.restrictPreimage (emUniversalProj G n)) := by
  intro hq U V
  let s := hq.isLocalHomeomorph.localInverseAt e₀
  have hU_open : IsOpen U := s.open_source
  let secU : C(U, TauCeti.universalGSpace (MulAut G)) :=
    ⟨fun u ↦ s u.1, s.continuousOn.comp_continuous continuous_subtype_val Subtype.prop⟩
  have hsecU : ∀ u : U, TauCeti.classifyingSpaceProj (MulAut G) (secU u) = u.1 :=
    fun u ↦ hq.isLocalHomeomorph.apply_localInverseAt_of_mem u.2
  let qT : C(EMUniversalTotalSpace G n, TauCeti.classifyingSpace (MulAut G)) :=
    TauCeti.homotopyQuotientProj (MulAut G) (EMPathSpace G n)
  let φB := hq.balancedProductSectionHomeomorph (doldKanSpace G (n + 1)) hU_open secU hsecU
  let φT := hq.balancedProductSectionHomeomorph (EMPathSpace G n) hU_open secU hsecU
  have hV_eq :
      TauCeti.BalancedProduct.proj (doldKanSpace G (n + 1)) (fun g _ ↦ hq.map_smul g) ⁻¹' U =
        V := by
    ext z; simp only [V, Set.mem_preimage, emClassifyingProj]
    rw [← TauCeti.homotopyQuotientProj_def]
    rfl
  have hpre_eq :
      (emUniversalProj G n) ⁻¹' V =
        TauCeti.BalancedProduct.proj (EMPathSpace G n) (fun g _ ↦ hq.map_smul g) ⁻¹' U := by
    ext z; simp only [V, Set.mem_preimage]
    have hcomp := congrArg
      (fun k : C(EMUniversalTotalSpace G n, TauCeti.classifyingSpace (MulAut G)) ↦ k z)
      (emClassifyingProj_comp_emUniversalProj G n)
    dsimp only [ContinuousMap.comp_apply] at hcomp
    rw [hcomp, ← TauCeti.homotopyQuotientProj_def]; rfl
  let eSub := Homeomorph.setCongr hpre_eq
  let eDom := eSub.trans φT.symm
  let eCod := φB.trans (Homeomorph.setCongr hV_eq)
  have hprod_fib :
      TauCeti.IsHurewiczFibration.{w} (Prod.map (id : ↥U → ↥U) (emPathProj G n)) :=
    (Homeomorph.refl ↥U).isHurewiczFibration.prodMap (isHurewiczFibration_emPathProj G n)
  have hconj :
      TauCeti.IsHurewiczFibration.{w}
        (fun z : ↥((emUniversalProj G n) ⁻¹' V) ↦
          eCod (Prod.map (id : ↥U → ↥U) (emPathProj G n) (eDom z))) :=
    (eCod.isHurewiczFibration.comp hprod_fib).comp_homeomorph eDom
  have hfun_eq :
      (V.restrictPreimage (emUniversalProj G n) : ↥((emUniversalProj G n) ⁻¹' V) → ↥V) =
        fun z ↦ eCod (Prod.map (id : ↥U → ↥U) (emPathProj G n) (eDom z)) := by
    funext z; apply Subtype.ext
    rcases hup : φT.symm (eSub z) with ⟨u, p⟩
    have hz_mk : z.1 = TauCeti.homotopyQuotientMk (MulAut G) (secU u) p := by
      have h1 : (φT (u, p)).1 = z.1 := by
        have h2 := congrArg Subtype.val (φT.apply_symm_apply (eSub z))
        rw [hup] at h2
        exact h2
      exact h1.symm.trans
        (hq.balancedProductSectionHomeomorph_apply_coe (EMPathSpace G n) hU_open secU hsecU u p)
    have hprod_eq :
        Prod.map (id : ↥U → ↥U) (emPathProj G n) (eDom z) = (u, emPathProj G n p) := by
      change Prod.map id (emPathProj G n) (φT.symm (eSub z)) = _
      rw [hup]; rfl
    rw [hprod_eq]
    change emUniversalProj G n z.1 = (φB (u, emPathProj G n p)).1
    rw [hz_mk]
    change TauCeti.homotopyQuotientMap (MonoidHom.id (MulAut G)) (emPathProj G n) _
        (TauCeti.homotopyQuotientMk (MulAut G) (secU u) p) = _
    rw [TauCeti.homotopyQuotientMap_mk, MonoidHom.universalGSpaceMap_id, ContinuousMap.id_apply]
    exact (hq.balancedProductSectionHomeomorph_apply_coe (doldKanSpace G (n + 1)) hU_open secU
      hsecU u (emPathProj G n p)).symm
  rwa [hfun_eq]

/-- The universal bundle projection `emUniversalProj G n : E_univ → EM(G, n)` is a Hurewicz
fibration with homotopy lifting property against arbitrary topological spaces. -/
theorem isHurewiczFibration_emUniversalProj (G : Type u) [CommGroup G] (n : ℕ) :
    TauCeti.IsHurewiczFibration.{w} (emUniversalProj G n) := by
  let B := TauCeti.classifyingSpace (MulAut G)
  have _ : NormalSpace B := Topology.CWComplex.normalSpace_univ
  have _ : ParacompactSpace B := Topology.CWComplex.paracompactSpace_univ
  let hq := TauCeti.isQuotientCoveringMap_classifyingSpaceProj (MulAut G)
  let U : TauCeti.universalGSpace (MulAut G) → Set B :=
    fun e₀ ↦ (hq.isLocalHomeomorph.localInverseAt e₀).source
  have hU_open : ∀ e₀, IsOpen (U e₀) :=
    fun e₀ ↦ (hq.isLocalHomeomorph.localInverseAt e₀).open_source
  have hU_cov : (Set.univ : Set B) ⊆ ⋃ e₀, U e₀ := fun b _ ↦ by
    obtain ⟨e₀, rfl⟩ := hq.surjective b
    exact Set.mem_iUnion.mpr ⟨e₀, hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source⟩
  obtain ⟨ρB, hρB⟩ :=
    PartitionOfUnity.exists_isSubordinate (X := B) isClosed_univ U hU_open hU_cov
  let pB := emClassifyingProj G n
  let ρ : PartitionOfUnity (TauCeti.universalGSpace (MulAut G)) (EMClassifyingSpace G n)
      Set.univ :=
    { toFun := fun e₀ ↦ (ρB e₀).comp pB
      locallyFinite' := fun x ↦ by
        obtain ⟨N, hN, hfin⟩ := ρB.locallyFinite (pB x)
        refine ⟨pB ⁻¹' N, pB.continuous.continuousAt.preimage_mem_nhds hN, ?_⟩
        exact hfin.subset fun e₀ ⟨y, hy⟩ ↦ ⟨pB y, hy.1, hy.2⟩
      nonneg' := fun e₀ x ↦ ρB.nonneg e₀ (pB x)
      sum_eq_one' := fun x _ ↦ ρB.sum_eq_one (Set.mem_univ (pB x))
      sum_le_one' := fun x ↦ ρB.sum_le_one (pB x) }
  exact TauCeti.isHurewiczFibration_of_partitionOfUnity (emUniversalProj G n).continuous ρ
    (fun e₀ x hx ↦ hρB e₀ (subset_closure hx))
    (emUniversalProj_restrictPreimage_isHurewiczFibration G n)

/-- Pullback of a bundle `p : C(E, B)` along a continuous map `f : C(M, B)`. -/
@[expose] def EMPullback {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    (p : C(E, B)) (f : C(M, B)) : Type (max w u) :=
  { w : M × E // f w.1 = p w.2 }

instance instTopologicalSpaceEMPullback {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    (p : C(E, B)) (f : C(M, B)) : TopologicalSpace (EMPullback p f) :=
  inferInstanceAs (TopologicalSpace { w : M × E // f w.1 = p w.2 })

/-- Constructor for `EMPullback p f`. -/
@[expose] def EMPullback.mk {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    {p : C(E, B)} {f : C(M, B)} (m : M) (e : E) (h : f m = p e) : EMPullback p f :=
  ⟨(m, e), h⟩

/-- Base coordinate `M` of an element of `EMPullback p f`. -/
@[expose] def EMPullback.fst {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    {p : C(E, B)} {f : C(M, B)} (w : EMPullback p f) : M := w.1.1

/-- Fiber coordinate `E` of an element of `EMPullback p f`. -/
@[expose] def EMPullback.snd {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    {p : C(E, B)} {f : C(M, B)} (w : EMPullback p f) : E := w.1.2

/-- Pullback compatibility equality `f w.fst = p w.snd`. -/
theorem EMPullback.prop {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    {p : C(E, B)} {f : C(M, B)} (w : EMPullback p f) : f w.fst = p w.snd := w.2

/-- Extensionality for `EMPullback p f`. -/
@[ext]
theorem EMPullback.ext {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    {p : C(E, B)} {f : C(M, B)} {w₁ w₂ : EMPullback p f}
    (h₁ : w₁.fst = w₂.fst) (h₂ : w₁.snd = w₂.snd) : w₁ = w₂ :=
  Subtype.ext (Prod.ext h₁ h₂)

@[simp]
theorem EMPullback.fst_mk {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    {p : C(E, B)} {f : C(M, B)} (m : M) (e : E) (h : f m = p e) :
    (EMPullback.mk m e h).fst = m := by rfl

@[simp]
theorem EMPullback.snd_mk {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    {p : C(E, B)} {f : C(M, B)} (m : M) (e : E) (h : f m = p e) :
    (EMPullback.mk m e h).snd = e := by rfl

private lemma EMPullback.continuous_fst {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    {p : C(E, B)} {f : C(M, B)} : Continuous (EMPullback.fst (p := p) (f := f)) :=
  _root_.continuous_fst.comp continuous_subtype_val

private lemma EMPullback.continuous_snd {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    {p : C(E, B)} {f : C(M, B)} : Continuous (EMPullback.snd (p := p) (f := f)) :=
  _root_.continuous_snd.comp continuous_subtype_val

private lemma EMPullback.continuous_mk {E : Type u} {B : Type v} {M : Type w}
    {Z : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    [TopologicalSpace Z] {p : C(E, B)} {f : C(M, B)}
    {m : Z → M} {e : Z → E} (hm : Continuous m) (he : Continuous e)
    (h : ∀ z, f (m z) = p (e z)) :
    Continuous (fun z ↦ EMPullback.mk (p := p) (f := f) (m z) (e z) (h z)) :=
  Continuous.subtype_mk (hm.prodMk he) h

/-- Canonical projection `EMPullback p f → M`. -/
def emPullbackProj {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    (p : C(E, B)) (f : C(M, B)) : C(EMPullback p f, M) :=
  ⟨EMPullback.fst, EMPullback.continuous_fst⟩

/-- Evaluation of `emPullbackProj`. -/
@[simp, grind =]
theorem emPullbackProj_apply {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    (p : C(E, B)) (f : C(M, B)) (w : EMPullback p f) :
    emPullbackProj p f w = w.fst := by rfl

private structure PullbackSliceTransport {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    (p : C(E, B)) {f₀ f₁ : C(M, B)} (H : f₀.Homotopy f₁) (a : I) where
  lift : C(I × EMPullback p H.toContinuousMap, EMPullback p H.toContinuousMap)
  lift_zero : ∀ z, lift (0, z) = z
  lift_proj : ∀ s z, (lift (s, z)).fst = (Set.Icc.convexComb z.fst.1 a s, z.fst.2)

private lemma exists_pullbackSliceTransport {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    (p : C(E, B)) {f₀ f₁ : C(M, B)} (H : f₀.Homotopy f₁)
    (hp : TauCeti.IsHurewiczFibration.{max w u} p) (a : I) :
    Nonempty (PullbackSliceTransport p H a) := by
  let P := EMPullback p H.toContinuousMap
  let q := emPullbackProj p H.toContinuousMap
  have hq : TauCeti.IsHurewiczFibration.{max w u} q := hp.pullback H.toContinuousMap
  let K : C(I × P, I × M) :=
    ⟨fun sz ↦ (Set.Icc.convexComb sz.2.fst.1 a sz.1, sz.2.fst.2),
      (Set.Icc.continuous_convexComb_prod.comp
        ((_root_.continuous_fst.comp (EMPullback.continuous_fst.comp _root_.continuous_snd)).prodMk
          (continuous_const.prodMk _root_.continuous_fst))).prodMk
        (_root_.continuous_snd.comp (EMPullback.continuous_fst.comp _root_.continuous_snd))⟩
  have hK0 : ∀ z : P, K (0, z) = q z := fun z ↦ by
    change (Set.Icc.convexComb z.fst.1 a 0, z.fst.2) = z.fst
    rw [Set.Icc.convexComb_zero]
  obtain ⟨T, hTK, hT0⟩ := hq.hasHomotopyLiftingProperty P (ContinuousMap.id P) K hK0
  exact ⟨⟨T, hT0, fun s z ↦ congrFun hTK (s, z)⟩⟩

private def pullbackIncl {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    (p : C(E, B)) {f₀ f₁ : C(M, B)} (H : f₀.Homotopy f₁)
    (a : I) {fa : C(M, B)} (hfa : H.curry a = fa) :
    C(EMPullback p fa, EMPullback p H.toContinuousMap) :=
  ⟨fun w ↦ EMPullback.mk (a, w.fst) w.snd (by
    change H (a, w.fst) = p w.snd
    rw [← H.curry_apply, hfa]; exact w.prop),
    EMPullback.continuous_mk (continuous_const.prodMk EMPullback.continuous_fst)
      EMPullback.continuous_snd _⟩

private def pullbackRetract {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    (p : C(E, B)) {f₀ f₁ : C(M, B)} {H : f₀.Homotopy f₁}
    {a : I} (Ta : PullbackSliceTransport p H a) {fa : C(M, B)} (hfa : H.curry a = fa) :
    C(EMPullback p H.toContinuousMap, EMPullback p fa) :=
  ⟨fun z ↦ EMPullback.mk z.fst.2 (Ta.lift (1, z)).snd (by
    have hq := Ta.lift_proj 1 z
    rw [Set.Icc.convexComb_one] at hq
    have hz := (Ta.lift (1, z)).prop
    change H.toContinuousMap (Ta.lift (1, z)).fst = p (Ta.lift (1, z)).snd at hz
    rw [hq] at hz
    simpa [← hfa] using hz),
    EMPullback.continuous_mk (_root_.continuous_snd.comp EMPullback.continuous_fst)
      (EMPullback.continuous_snd.comp
        (Ta.lift.continuous.comp (continuous_const.prodMk continuous_id))) _⟩

private lemma pullback_roundtrip_homotopicWith {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    (p : C(E, B)) {f₀ f₁ fa fb : C(M, B)} {H : f₀.Homotopy f₁}
    {a b : I} (hfa : H.curry a = fa) (hfb : H.curry b = fb)
    (Ta : PullbackSliceTransport p H a) (Tb : PullbackSliceTransport p H b) :
    let φ := (pullbackRetract p Tb hfb).comp (pullbackIncl p H a hfa)
    let ψ := (pullbackRetract p Ta hfa).comp (pullbackIncl p H b hfb)
    (ψ.comp φ).HomotopicWith (ContinuousMap.id (EMPullback p fa))
      (fun g ↦ (emPullbackProj p fa).comp g = emPullbackProj p fa) := by
  intro φ ψ
  let Ra := pullbackRetract p Ta hfa
  let ia := pullbackIncl p H a hfa
  let ib := pullbackIncl p H b hfb
  let K₁ :
      ContinuousMap.HomotopyWith (Ra.comp ia) (ContinuousMap.id (EMPullback p fa))
        (fun g ↦ (emPullbackProj p fa).comp g = emPullbackProj p fa) :=
    { toFun := fun ⟨s, w⟩ ↦ EMPullback.mk w.fst (Ta.lift (σ s, ia w)).snd (by
        have hq := Ta.lift_proj (σ s) (ia w)
        change (Ta.lift (σ s, ia w)).fst = (Set.Icc.convexComb a a (σ s), w.fst) at hq
        rw [Set.Icc.convexComb_eq] at hq
        have hz := (Ta.lift (σ s, ia w)).prop
        change H.toContinuousMap (Ta.lift (σ s, ia w)).fst = p (Ta.lift (σ s, ia w)).snd at hz
        rw [hq] at hz; simpa [← hfa] using hz)
      continuous_toFun := EMPullback.continuous_mk
        (EMPullback.continuous_fst.comp _root_.continuous_snd)
        (EMPullback.continuous_snd.comp (Ta.lift.continuous.comp
          ((unitInterval.continuous_symm.comp _root_.continuous_fst).prodMk
            (ia.continuous.comp _root_.continuous_snd)))) _
      map_zero_left := fun w ↦ by
        ext
        · rfl
        · simp [Ra, ia, pullbackRetract, unitInterval.symm_zero]
      map_one_left := fun w ↦ by
        ext
        · rfl
        · change (Ta.lift (σ 1, ia w)).snd = w.snd
          rw [unitInterval.symm_one, Ta.lift_zero]; rfl
      prop' := fun _ ↦ by ext w; rfl }
  let K₂ :
      ContinuousMap.HomotopyWith (Ra.comp ia) (ψ.comp φ)
        (fun g ↦ (emPullbackProj p fa).comp g = emPullbackProj p fa) :=
    { toFun := fun ⟨s, w⟩ ↦ Ra (Tb.lift (s, ia w))
      continuous_toFun :=
        Ra.continuous.comp (Tb.lift.continuous.comp
          (_root_.continuous_fst.prodMk (ia.continuous.comp _root_.continuous_snd)))
      map_zero_left := fun w ↦ by
        change Ra (Tb.lift (0, ia w)) = Ra (ia w); rw [Tb.lift_zero]
      map_one_left := fun w ↦ by
        have hq := Tb.lift_proj 1 (ia w)
        rw [Set.Icc.convexComb_one] at hq
        have heq : Tb.lift (1, ia w) = ib (φ w) := EMPullback.ext hq rfl
        change Ra (Tb.lift (1, ia w)) = Ra (ib (φ w)); rw [heq]
      prop' := fun s ↦ by
        ext w
        dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        rw [emPullbackProj_apply, emPullbackProj_apply]
        exact congrArg Prod.snd (Tb.lift_proj s (ia w)) }
  exact ⟨K₂.symm.trans K₁⟩

/-- Pullbacks of a Hurewicz fibration along homotopic maps are fiber-homotopy-equivalent over `M`.
-/
theorem emPullback_fiberHomotopyEquiv_of_homotopy {E : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace M]
    {p : C(E, B)} (hp : TauCeti.IsHurewiczFibration.{max w u} p)
    {f₀ f₁ : C(M, B)} (h : f₀.Homotopic f₁) :
    Nonempty (TauCeti.FiberHomotopyEquiv (emPullbackProj p f₀) (emPullbackProj p f₁)) := by
  obtain ⟨H⟩ := h
  obtain ⟨T₀⟩ := exists_pullbackSliceTransport p H hp 0
  obtain ⟨T₁⟩ := exists_pullbackSliceTransport p H hp 1
  exact ⟨{
    toFun := (pullbackRetract p T₁ H.curry_one).comp (pullbackIncl p H 0 H.curry_zero)
    invFun := (pullbackRetract p T₀ H.curry_zero).comp (pullbackIncl p H 1 H.curry_one)
    comp_toFun := by ext w; rfl
    comp_invFun := by ext w; rfl
    left_inv := pullback_roundtrip_homotopicWith p H.curry_zero H.curry_one T₀ T₁
    right_inv := pullback_roundtrip_homotopicWith p H.curry_one H.curry_zero T₁ T₀ }⟩

private def emPullbackMid
    {G : Type u} [CommGroup G] {n : ℕ}
    {M : Type w} [TopologicalSpace M] (g : C(M, doldKanSpace G (n + 1))) :
    EMPullback (emUniversalProj G n) ((emFiberIncl G n).comp g) ≃ₜ
      EMPullback (emPathProj G n) g :=
  have hqT :
      ∀ w : EMPullback (emUniversalProj G n) ((emFiberIncl G n).comp g),
        TauCeti.homotopyQuotientProj (MulAut G) (EMPathSpace G n) w.snd =
          TauCeti.classifyingSpaceBasepoint (MulAut G) := fun w ↦ by
    have hcomp := congrArg
      (fun k : C(EMUniversalTotalSpace G n, TauCeti.classifyingSpace (MulAut G)) ↦ k w.snd)
      (emClassifyingProj_comp_emUniversalProj G n)
    dsimp only [ContinuousMap.comp_apply] at hcomp
    refine hcomp.symm.trans ?_
    rw [← w.prop]
    exact emClassifyingProj_fiberIncl G n (g w.fst)
  { toFun := fun w ↦
      EMPullback.mk w.fst ((emUniversalFiberHomeomorph G n).symm ⟨w.snd, hqT w⟩) (by
        apply emFiberIncl_injective G n
        have hw : emFiberIncl G n (g w.fst) = emUniversalProj G n w.snd := w.prop
        let e := (emUniversalFiberHomeomorph G n).symm ⟨w.snd, hqT w⟩
        have hz : (emUniversalFiberHomeomorph G n e : EMUniversalTotalSpace G n) = w.snd :=
          congrArg Subtype.val ((emUniversalFiberHomeomorph G n).apply_symm_apply ⟨w.snd, hqT w⟩)
        have h1 :
            emUniversalProj G n w.snd = emUniversalProj G n (emUniversalFiberIncl G n e) := by
          rw [← hz]
          exact congrArg (emUniversalProj G n) (emUniversalFiberHomeomorph_coe G n e)
        exact hw.trans (h1.trans (emUniversalProj_fiberIncl G n e)))
    invFun := fun v ↦ EMPullback.mk v.fst (emUniversalFiberIncl G n v.snd) (by
      dsimp only [ContinuousMap.comp_apply]
      rw [v.prop, emUniversalProj_fiberIncl])
    left_inv := fun w ↦ EMPullback.ext rfl <| by
      exact (emUniversalFiberHomeomorph_coe G n _).symm.trans
        (congrArg Subtype.val ((emUniversalFiberHomeomorph G n).apply_symm_apply ⟨w.snd, hqT w⟩))
    right_inv := fun v ↦ EMPullback.ext rfl <| by
      exact TauCeti.homotopyQuotientFiberHomeomorph_symm_fiberIncl
        (MulAut G) (EMPathSpace G n) v.snd
    continuous_toFun := EMPullback.continuous_mk EMPullback.continuous_fst
      ((emUniversalFiberHomeomorph G n).symm.continuous.comp
        (Continuous.subtype_mk EMPullback.continuous_snd hqT)) _
    continuous_invFun := EMPullback.continuous_mk EMPullback.continuous_fst
      ((emUniversalFiberIncl G n).continuous.comp EMPullback.continuous_snd) _ }

/-- Canonical homeomorphism over `M` between the pullback of the universal `K(G, n)`-bundle
along `(emFiberIncl G n).comp g` and the principal path-space fibration
`MappingPathFiber g (doldKanBasepoint G (n + 1))`. -/
def emPullback_emUniversalProj_comp_fiberIncl_homeomorph
    {G : Type u} [CommGroup G] {n : ℕ}
    {M : Type w} [TopologicalSpace M] (g : C(M, doldKanSpace G (n + 1))) :
    EMPullback (emUniversalProj G n) ((emFiberIncl G n).comp g) ≃ₜ
      TauCeti.MappingPathFiber g (doldKanBasepoint G (n + 1)) :=
  (emPullbackMid g).trans
    (TauCeti.MappingPathFiber.pullbackHomeomorph g (doldKanBasepoint G (n + 1))).symm

/-- `emPullback_emUniversalProj_comp_fiberIncl_homeomorph` commutes with the projections to `M`.
-/
theorem emPullback_emUniversalProj_comp_fiberIncl_homeomorph_proj
    {G : Type u} [CommGroup G] {n : ℕ}
    {M : Type w} [TopologicalSpace M] (g : C(M, doldKanSpace G (n + 1)))
    (w : EMPullback (emUniversalProj G n) ((emFiberIncl G n).comp g)) :
    TauCeti.MappingPathFiber.proj g (doldKanBasepoint G (n + 1))
        (emPullback_emUniversalProj_comp_fiberIncl_homeomorph g w) =
      emPullbackProj (emUniversalProj G n) ((emFiberIncl G n).comp g) w := by
  let p := emPullback_emUniversalProj_comp_fiberIncl_homeomorph g w
  have h1 : TauCeti.MappingPathFiber.proj g (doldKanBasepoint G (n + 1)) p = p.val.1 :=
    TauCeti.MappingPathFiber.proj_apply _ _ p
  have h2 :
      (TauCeti.MappingPathFiber.pullbackHomeomorph g (doldKanBasepoint G (n + 1)) p).val.1 =
        p.val.1 :=
    TauCeti.MappingPathFiber.pullbackHomeomorph_val_fst _ _ p
  have h3 :
      TauCeti.MappingPathFiber.pullbackHomeomorph g (doldKanBasepoint G (n + 1)) p =
        emPullbackMid g w :=
    (TauCeti.MappingPathFiber.pullbackHomeomorph g (doldKanBasepoint G (n + 1))).apply_symm_apply
      (emPullbackMid g w)
  exact h1.trans (h2.symm.trans (congrArg (fun q ↦ q.val.1) h3))

/-- Fiber homotopy equivalence over `M` between the pullback of the universal `K(G, n)`-bundle
along `(emFiberIncl G n).comp g` and the principal path-space fibration
`MappingPathFiber.proj g (doldKanBasepoint G (n + 1))`. -/
def emPullback_emUniversalProj_comp_fiberIncl_fiberHomotopyEquiv
    {G : Type u} [CommGroup G] {n : ℕ}
    {M : Type w} [TopologicalSpace M] (g : C(M, doldKanSpace G (n + 1))) :
    TauCeti.FiberHomotopyEquiv
      (emPullbackProj (emUniversalProj G n) ((emFiberIncl G n).comp g))
      (TauCeti.MappingPathFiber.proj g (doldKanBasepoint G (n + 1))) :=
  TauCeti.FiberHomotopyEquiv.ofHomeomorph
    (emPullback_emUniversalProj_comp_fiberIncl_homeomorph g)
    (ContinuousMap.ext
      (emPullback_emUniversalProj_comp_fiberIncl_homeomorph_proj g))

end UniversalBundle

/-! ### Theorem 2.7 (Scoccola Prop. 2.39) for Arbitrary Topological Spaces -/

section Theorem27

/-- **Theorem 2.7 (`thm:sco`, Scoccola Prop. 2.39)**: For any abelian group `G`, `n : ℕ`, and
arbitrary topological space `M`, a `K(G, n)`-bundle `f : C(M, EMClassifyingSpace G n)` factors up
to homotopy through a map `g : C(M, doldKanSpace G (n + 1))` if and only if its associated action
`emAssociatedAction f : C(M, K(Aut(G), 1))` is nullhomotopic. -/
theorem emBundle_factors_principal_iff_nullhomotopic
    {G : Type u} [CommGroup G] {n : ℕ}
    {M : Type w} [TopologicalSpace M] (f : C(M, EMClassifyingSpace G n)) :
    (emAssociatedAction f).Nullhomotopic ↔
      ∃ g : C(M, doldKanSpace G (n + 1)), f.Homotopic ((emFiberIncl G n).comp g) := by
  constructor
  · rintro ⟨c, hc⟩
    let b₀ := TauCeti.classifyingSpaceBasepoint (MulAut G)
    have hconst : (ContinuousMap.const M c).Homotopic (ContinuousMap.const M b₀) :=
      ⟨(PathConnectedSpace.somePath c b₀).toHomotopyConst⟩
    obtain ⟨H⟩ := hc.trans hconst
    have hlift := (isHurewiczFibration_emClassifyingProj.{u, w} G n).hasHomotopyLiftingProperty M
    obtain ⟨Gtilde, hGH, hG₀⟩ := hlift f H.toContinuousMap (fun m ↦ H.apply_zero m)
    let f₁ : C(M, EMClassifyingSpace G n) :=
      ⟨fun m ↦ Gtilde (1, m), Gtilde.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hf₁_proj : ∀ m : M, emClassifyingProj G n (f₁ m) = b₀ := fun m ↦ by
      have h1 := congrFun hGH (1, m)
      simpa [f₁, b₀] using h1
    let φ := emClassifyingFiberHomeomorph G n
    let g : C(M, doldKanSpace G (n + 1)) :=
      ⟨fun m ↦ φ.symm ⟨f₁ m, hf₁_proj m⟩,
        φ.symm.continuous.comp (Continuous.subtype_mk f₁.continuous hf₁_proj)⟩
    have hcomp_eq : (emFiberIncl G n).comp g = f₁ := by
      ext m
      rw [ContinuousMap.comp_apply, ← emClassifyingFiberHomeomorph_coe]
      exact congrArg Subtype.val (φ.apply_symm_apply ⟨f₁ m, hf₁_proj m⟩)
    refine ⟨g, ⟨{
      toContinuousMap := Gtilde
      map_zero_left := hG₀
      map_one_left := fun m ↦ by rw [hcomp_eq]; rfl }⟩⟩
  · rintro ⟨g, hg⟩
    have hcomp :
        (emAssociatedAction f).Homotopic
          ((emClassifyingProj G n).comp ((emFiberIncl G n).comp g)) :=
      (ContinuousMap.Homotopic.refl (emClassifyingProj G n)).comp hg
    have hconst :
        (emClassifyingProj G n).comp ((emFiberIncl G n).comp g) =
          ContinuousMap.const M (TauCeti.classifyingSpaceBasepoint (MulAut G)) := by
      ext m
      exact emClassifyingProj_fiberIncl G n (g m)
    rw [hconst] at hcomp
    exact ⟨TauCeti.classifyingSpaceBasepoint (MulAut G), hcomp⟩

/-- **Principal fibration pullback characterization (Theorem 2.7)**: whenever `emAssociatedAction f`
is nullhomotopic, `f` factors up to homotopy through `g : C(M, K(G, n + 1))` and the pulled-back
`K(G, n)`-bundle is fiber-homotopy-equivalent over `M` to the principal path-space fibration
`MappingPathFiber.proj g (doldKanBasepoint G (n + 1))`. -/
theorem emBundle_factors_principal_fibration_of_nullhomotopic
    {G : Type u} [CommGroup G] {n : ℕ}
    {M : Type w} [TopologicalSpace M] {f : C(M, EMClassifyingSpace G n)}
    (hf : (emAssociatedAction f).Nullhomotopic) :
    ∃ g : C(M, doldKanSpace G (n + 1)),
      f.Homotopic ((emFiberIncl G n).comp g) ∧
        Nonempty (TauCeti.FiberHomotopyEquiv
          (emPullbackProj (emUniversalProj G n) f)
          (TauCeti.MappingPathFiber.proj g (doldKanBasepoint G (n + 1)))) := by
  obtain ⟨g, hg⟩ := (emBundle_factors_principal_iff_nullhomotopic f).mp hf
  obtain ⟨Φ⟩ := emPullback_fiberHomotopyEquiv_of_homotopy
    (isHurewiczFibration_emUniversalProj.{u, max w u} G n) hg
  exact ⟨g, hg, ⟨Φ.trans (emPullback_emUniversalProj_comp_fiberIncl_fiberHomotopyEquiv g)⟩⟩

end Theorem27

/-! ### 2-Dimensional Octahedral Sphere and Non-Orientable Circle Witnesses -/

section Witnesses

private def nontrivialIntPi2Loop :
    Ω^ (Fin 2) (doldKanSpace (Multiplicative ℤ) 2)
      (doldKanBasepoint (Multiplicative ℤ) 2) :=
  Quotient.out
    (AlgebraicTopology.EilenbergMacLane.doldKanSpace_int_two_witness.2.2.choose_spec.choose)

private lemma nontrivialIntPi2Loop_mk_ne_one :
    (⟦nontrivialIntPi2Loop⟧ :
        π_ 2 (doldKanSpace (Multiplicative ℤ) 2)
          (doldKanBasepoint (Multiplicative ℤ) 2)) ≠
      (1 : π_ 2 (doldKanSpace (Multiplicative ℤ) 2)
        (doldKanBasepoint (Multiplicative ℤ) 2)) := by
  have heq : (⟦nontrivialIntPi2Loop⟧ :
      π_ 2 (doldKanSpace (Multiplicative ℤ) 2)
        (doldKanBasepoint (Multiplicative ℤ) 2)) =
      AlgebraicTopology.EilenbergMacLane.doldKanSpace_int_two_witness.2.2.choose_spec.choose :=
    Quotient.out_eq _
  intro h1
  rw [heq] at h1
  have hne :=
    AlgebraicTopology.EilenbergMacLane.doldKanSpace_int_two_witness.2.2.choose_spec.choose_spec
  rw [h1, HomotopyGroup.map_one] at hne
  exact hne rfl

/-- Non-nullhomotopic classifying map `gOct : Realization2 octahedronComplex → K(ℤ, 2)`
constructed from `doldKanSpace_int_two_witness` and `octahedronRealizationHomeomorphSphere`. -/
def gOct : C(Realization2 octahedronComplex, doldKanSpace (Multiplicative ℤ) 2) :=
  (GenLoop.toSphere nontrivialIntPi2Loop).comp
    (octahedronRealizationHomeomorphSphere :
      C(Realization2 octahedronComplex, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

/-- Non-trivial principal `S¹`-bundle `fOct : Realization2 octahedronComplex → EM(ℤ, 1)` over the
2-dimensional triangulated octahedral sphere. -/
def fOct : C(Realization2 octahedronComplex, EMClassifyingSpace (Multiplicative ℤ) 1) :=
  (emFiberIncl (Multiplicative ℤ) 1).comp gOct

/-- **2-dimensional octahedral sphere witness**: `gOct` and `fOct` are non-nullhomotopic maps over
the 2-dimensional triangulated sphere `Realization2 octahedronComplex`, yet
`emAssociatedAction fOct` is nullhomotopic (a genuinely nontrivial principal `S¹`-bundle over `S²`).
-/
theorem octahedronNontrivialPrincipalBundleWitness :
    ¬ gOct.Nullhomotopic ∧ ¬ fOct.Nullhomotopic ∧ (emAssociatedAction fOct).Nullhomotopic := by
  let eSymm :
      C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Realization2 octahedronComplex) :=
    octahedronRealizationHomeomorphSphere.symm
  have hg_null : ¬ gOct.Nullhomotopic := by
    intro hg
    have hs : (GenLoop.toSphere nontrivialIntPi2Loop).Nullhomotopic := by
      have hcomp := hg.comp_left eSymm
      have heq : gOct.comp eSymm = GenLoop.toSphere nontrivialIntPi2Loop := by
        ext s; simp [gOct, eSymm]
      rwa [heq] at hcomp
    exact nontrivialIntPi2Loop_mk_ne_one
      ((HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere nontrivialIntPi2Loop).2 hs)
  have hf_null : ¬ fOct.Nullhomotopic := by
    intro hf
    have hs :
        ((emFiberIncl (Multiplicative ℤ) 1).comp
          (GenLoop.toSphere nontrivialIntPi2Loop)).Nullhomotopic := by
      have hcomp := hf.comp_left eSymm
      have heq :
          fOct.comp eSymm =
            (emFiberIncl (Multiplicative ℤ) 1).comp (GenLoop.toSphere nontrivialIntPi2Loop) := by
        ext s; simp [fOct, gOct, eSymm]
      rwa [heq] at hcomp
    let p' :
        Ω^ (Fin 2) (EMClassifyingSpace (Multiplicative ℤ) 1)
          (emClassifyingBasepoint (Multiplicative ℤ) 1) :=
      GenLoop.map (emFiberIncl (Multiplicative ℤ) 1) rfl nontrivialIntPi2Loop
    have hp'_eq :
        GenLoop.toSphere p' =
          (emFiberIncl (Multiplicative ℤ) 1).comp (GenLoop.toSphere nontrivialIntPi2Loop) :=
      GenLoop.toSphere_map (emFiberIncl (Multiplicative ℤ) 1) rfl nontrivialIntPi2Loop
    have hmk1 :
        (⟦p'⟧ :
            π_ 2 (EMClassifyingSpace (Multiplicative ℤ) 1)
              (emClassifyingBasepoint (Multiplicative ℤ) 1)) =
          (1 : π_ 2 (EMClassifyingSpace (Multiplicative ℤ) 1)
            (emClassifyingBasepoint (Multiplicative ℤ) 1)) :=
      (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p').2 (hp'_eq ▸ hs)
    have hinj :
        Function.Injective
          (HomotopyGroup.map (N := Fin 2) (emFiberIncl (Multiplicative ℤ) 1)
            (rfl : emFiberIncl (Multiplicative ℤ) 1 (doldKanBasepoint (Multiplicative ℤ) 2) =
              emClassifyingBasepoint (Multiplicative ℤ) 1)) :=
      TauCeti.injective_homotopyGroupMap_homotopyQuotientFiberIncl_succ
        (G := MulAut (Multiplicative ℤ)) (X := doldKanSpace (Multiplicative ℤ) 2) 1
        (doldKanBasepoint (Multiplicative ℤ) 2)
    have hmap_one :
        HomotopyGroup.map (N := Fin 2) (emFiberIncl (Multiplicative ℤ) 1) rfl
            (⟦nontrivialIntPi2Loop⟧ :
              π_ 2 (doldKanSpace (Multiplicative ℤ) 2)
                (doldKanBasepoint (Multiplicative ℤ) 2)) =
          HomotopyGroup.map (N := Fin 2) (emFiberIncl (Multiplicative ℤ) 1) rfl
            (1 : π_ 2 (doldKanSpace (Multiplicative ℤ) 2)
              (doldKanBasepoint (Multiplicative ℤ) 2)) := by
      have h1 :
          HomotopyGroup.map (N := Fin 2) (emFiberIncl (Multiplicative ℤ) 1) rfl
              (1 : π_ 2 (doldKanSpace (Multiplicative ℤ) 2)
                (doldKanBasepoint (Multiplicative ℤ) 2)) =
            (1 : π_ 2 (EMClassifyingSpace (Multiplicative ℤ) 1)
              (emClassifyingBasepoint (Multiplicative ℤ) 1)) :=
        HomotopyGroup.map_one _ _
      rw [h1, ← hmk1]
      exact (HomotopyGroup.map_mk _ _ _).symm
    exact nontrivialIntPi2Loop_mk_ne_one (hinj hmap_one)
  have hassoc : (emAssociatedAction fOct).Nullhomotopic :=
    (emBundle_factors_principal_iff_nullhomotopic fOct).2
      ⟨gOct, ContinuousMap.Homotopic.refl fOct⟩
  exact ⟨hg_null, hf_null, hassoc⟩

private def invAutLoop :
    Path (TauCeti.classifyingSpaceBasepoint (MulAut (Multiplicative ℤ)))
      (TauCeti.classifyingSpaceBasepoint (MulAut (Multiplicative ℤ))) :=
  Quotient.out (FundamentalGroup.toPath
    ((TauCeti.classifyingSpaceFundamentalGroupMulEquiv (MulAut (Multiplicative ℤ))).symm
      mulIntInvAut))

/-- Non-orientable `K(ℤ, 1)`-bundle over `Circle` induced by the reflection monodromy
`mulIntInvAut : MulAut (Multiplicative ℤ)`. -/
def nonOrientableCircleBundle : C(Circle, EMClassifyingSpace (Multiplicative ℤ) 1) :=
  (emClassifyingSection (Multiplicative ℤ) 1).comp invAutLoop.toCircle

/-- **Non-orientable witness over `Circle`**: `emAssociatedAction nonOrientableCircleBundle` is
not nullhomotopic, and therefore `nonOrientableCircleBundle` does not factor up to homotopy through
`K(ℤ, 2)`. -/
theorem nonOrientableEMBundle_not_nullhomotopic :
    ¬ (emAssociatedAction nonOrientableCircleBundle).Nullhomotopic ∧
      ¬ ∃ g : C(Circle, doldKanSpace (Multiplicative ℤ) 2),
        nonOrientableCircleBundle.Homotopic ((emFiberIncl (Multiplicative ℤ) 1).comp g) := by
  have hact_eq : emAssociatedAction nonOrientableCircleBundle = invAutLoop.toCircle := by
    ext z
    change emClassifyingProj (Multiplicative ℤ) 1
        (emClassifyingSection (Multiplicative ℤ) 1 (invAutLoop.toCircle z)) =
      invAutLoop.toCircle z
    exact emClassifyingProj_section (Multiplicative ℤ) 1 (invAutLoop.toCircle z)
  have hnot : ¬ (emAssociatedAction nonOrientableCircleBundle).Nullhomotopic := by
    rw [hact_eq]
    intro hnull
    have hpath :
        (Circle.expLoop.map invAutLoop.toCircle.continuous).Homotopic
          (Path.refl (invAutLoop.toCircle 1)) :=
      Path.Homotopic.map_nullhomotopic_of_nullhomotopic hnull Circle.expLoop
    have hfg1 :
        FundamentalGroup.mapOfEq invAutLoop.toCircle invAutLoop.toCircle_one
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)) = 1 :=
      (FundamentalGroup.mapOfEq_fromPath_eq_one_iff
        invAutLoop.toCircle invAutLoop.toCircle_one Circle.expLoop).2 hpath
    rw [Circle.mapOfEq_toCircle_expLoop] at hfg1
    have hinv_eq :
        TauCeti.classifyingSpaceFundamentalGroupMulEquiv (MulAut (Multiplicative ℤ))
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk invAutLoop)) = 1 := by
      rw [hfg1, map_one]
    change TauCeti.classifyingSpaceFundamentalGroupMulEquiv (MulAut (Multiplicative ℤ))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Quotient.out _))) = 1 at hinv_eq
    rw [FundamentalGroup.fromPath_mk_out, MulEquiv.apply_symm_apply] at hinv_eq
    have hbad : (mulIntInvAut (Multiplicative.ofAdd (1 : ℤ))) = Multiplicative.ofAdd (1 : ℤ) :=
      congrArg (fun φ : MulAut (Multiplicative ℤ) ↦ φ (Multiplicative.ofAdd (1 : ℤ))) hinv_eq
    have hbad' : (-1 : ℤ) = 1 := by
      simpa [mulIntInvAut_apply] using congrArg Multiplicative.toAdd hbad
    omega
  refine ⟨hnot, ?_⟩
  rwa [← emBundle_factors_principal_iff_nullhomotopic nonOrientableCircleBundle]

/-- **Unconditional joint non-vacuity witness** for Theorem 2.7: simultaneously exhibits
nontrivial `[CommGroup (Multiplicative ℤ)]` (`n = 1`), nontrivial 2D and 1D base spaces
(`Realization2 octahedronComplex` and `Circle`), and both truth values of the equivalence (the
nontrivial principal `S¹`-bundle `fOct` over the 2D octahedron, and the non-orientable
`K(ℤ, 1)`-bundle `nonOrientableCircleBundle` over `Circle`). -/
theorem emBundle_factors_principal_nonvacuity :
    Nontrivial (Realization2 octahedronComplex) ∧
      Nontrivial Circle ∧
      Nontrivial (EMClassifyingSpace (Multiplicative ℤ) 1) ∧
      Nontrivial (EMUniversalTotalSpace (Multiplicative ℤ) 1) ∧
      ((emAssociatedAction fOct).Nullhomotopic ∧
        ∃ g : C(Realization2 octahedronComplex, doldKanSpace (Multiplicative ℤ) 2),
          fOct.Homotopic ((emFiberIncl (Multiplicative ℤ) 1).comp g) ∧
        Nonempty (TauCeti.FiberHomotopyEquiv
          (emPullbackProj (emUniversalProj (Multiplicative ℤ) 1) fOct)
          (TauCeti.MappingPathFiber.proj g (doldKanBasepoint (Multiplicative ℤ) 2)))) ∧
      (¬ (emAssociatedAction nonOrientableCircleBundle).Nullhomotopic ∧
        ¬ ∃ g : C(Circle, doldKanSpace (Multiplicative ℤ) 2),
          nonOrientableCircleBundle.Homotopic ((emFiberIncl (Multiplicative ℤ) 1).comp g)) := by
  have hntSphere : Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨TauCeti.sphereNorthPole 2, ⟨-TauCeti.sphereNorthPole 2, by simp⟩, fun h ↦ by
      have hval := congrArg (fun s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (s : EuclideanSpace ℝ (Fin 3)) (Fin.last 2)) h
      have hnp : (TauCeti.sphereNorthPole 2 : EuclideanSpace ℝ (Fin 3)) (Fin.last 2) = 1 :=
        TauCeti.eq_sphereNorthPole_iff.1 rfl
      simp only [PiLp.neg_apply, hnp] at hval
      norm_num at hval⟩⟩
  have hntOct : Nontrivial (Realization2 octahedronComplex) :=
    octahedronRealizationHomeomorphSphere.symm.injective.nontrivial
  have hntCirc : Nontrivial Circle := ⟨⟨1, -1, fun h ↦ by
    have h1 : (1 : ℂ) = -1 := congrArg Subtype.val h
    norm_num at h1⟩⟩
  have hntK2 : Nontrivial (doldKanSpace (Multiplicative ℤ) 2) :=
    AlgebraicTopology.EilenbergMacLane.doldKanSpace_int_two_witness.1
  have hntEM : Nontrivial (EMClassifyingSpace (Multiplicative ℤ) 1) :=
    (emFiberIncl_injective (Multiplicative ℤ) 1).nontrivial
  have hntUniv : Nontrivial (EMUniversalTotalSpace (Multiplicative ℤ) 1) := by
    obtain ⟨x, y, hxy⟩ := hntK2
    let γx := PathConnectedSpace.somePath x (doldKanBasepoint (Multiplicative ℤ) 2)
    let γy := PathConnectedSpace.somePath y (doldKanBasepoint (Multiplicative ℤ) 2)
    let px : EMPathSpace (Multiplicative ℤ) 1 := ⟨(x, γx.toContinuousMap), γx.source, γx.target⟩
    let py : EMPathSpace (Multiplicative ℤ) 1 := ⟨(y, γy.toContinuousMap), γy.source, γy.target⟩
    refine ⟨⟨emUniversalFiberIncl (Multiplicative ℤ) 1 px,
      emUniversalFiberIncl (Multiplicative ℤ) 1 py, fun h ↦ hxy ?_⟩⟩
    have hproj := congrArg (emUniversalProj (Multiplicative ℤ) 1) h
    have hx : emPathProj (Multiplicative ℤ) 1 px = x :=
      TauCeti.MappingPathFiber.proj_apply _ _ _
    have hy : emPathProj (Multiplicative ℤ) 1 py = y :=
      TauCeti.MappingPathFiber.proj_apply _ _ _
    rw [emUniversalProj_fiberIncl, emUniversalProj_fiberIncl, hx, hy] at hproj
    exact emFiberIncl_injective (Multiplicative ℤ) 1 hproj
  obtain ⟨_, _, hassoc⟩ := octahedronNontrivialPrincipalBundleWitness
  obtain ⟨g, hg, hfib⟩ := emBundle_factors_principal_fibration_of_nullhomotopic hassoc
  exact ⟨hntOct, hntCirc, hntEM, hntUniv, ⟨hassoc, g, hg, hfib⟩,
    nonOrientableEMBundle_not_nullhomotopic⟩

end Witnesses

end Papers.arxiv_2504_20363

end
