module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni da Silva Nunes, Jaime Ripoll, "A
   lower bound of the energy functional of a class of vector fields and a characterization of
   the sphere", arXiv:2504.18975 (v1), https://arxiv.org/abs/2504.18975. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.CodimOneGauss
public import PaperLib.Geometry.Riemannian.VectorFieldEnergy
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita

/-!
# Cohomogeneity-1 Orbit Geometry and Gradient Representation

This module formalizes the cohomogeneity-1 orbit geometry and gradient representation results
from Section 2 of Nunes and Ripoll (`arXiv:2504.18975v1`):

1. **Orbit tangent space, isotropy representation, and orbit orthogonality**:
   Defines `orbitTangentSubmodule` ($T_p G(p)$), `IsOrthogonalToOrbits`, and the isotropy
   conditions `IsIsotropyTrivialOnNormal` and `IsIsotropyTangentiallyFixedPointFree`, proves that
   principal-orbit normal invariance implies trivial isotropy action on the normal line, and
   establishes Proposition `\ref{corolario}` (`isOrthogonalToOrbits_of_isInvariantVectorField`).
2. **Separating principal-orbit distance and gradient representation**:
   Defines `IsCohomogeneityOnePrincipalSet`, `IsSeparatingPrincipalDistance`,
   `IsPrincipalUnitNormal`, and `principalUnitNormal` ($N = \mathrm{grad}\, d$), and proves the
   repaired Lemma `\ref{operator}` (`exists_mgradient_eq_of_isInvariant_orthogonal`), showing that
   every smooth $G$-invariant vector field orthogonal to the orbits and vanishing outside $M^*$ is
   a global smooth gradient when $d : M \to [a, b]$ separates principal orbits.

See `Papers.«arxiv-2504.18975».NormalFrameIdentities` for the normal-frame Laplace–Beltrami,
Hessian, and rough-Laplacian identities of Section 3.

## Main declarations

* `Papers.«arxiv-2504.18975».orbitTangentSubmodule`,
  `Papers.«arxiv-2504.18975».IsOrthogonalToOrbits`,
  `Papers.«arxiv-2504.18975».isOrthogonalToOrbits_of_isInvariantVectorField`
* `Papers.«arxiv-2504.18975».IsCohomogeneityOnePrincipalSet`,
  `Papers.«arxiv-2504.18975».IsSeparatingPrincipalDistance`,
  `Papers.«arxiv-2504.18975».IsPrincipalUnitNormal`,
  `Papers.«arxiv-2504.18975».principalUnitNormal`,
  `Papers.«arxiv-2504.18975».exists_mgradient_eq_of_isInvariant_orthogonal`,
  `Papers.«arxiv-2504.18975».exists_mgradient_eq_of_isInvariant_isotropy`

## Source correspondence

* `main.tex` (`arXiv:2504.18975v1`):
  * Section 2, Lemma `\ref{operator}` (lines 208–256):
    `IsCohomogeneityOnePrincipalSet`, `IsSeparatingPrincipalDistance`, `principalUnitNormal`,
    `exists_mgradient_eq_of_isInvariant_orthogonal`.
  * Section 2, Proposition `\ref{corolario}` (lines 258–308):
    `orbitTangentSubmodule`, `IsOrthogonalToOrbits`,
    `isOrthogonalToOrbits_of_isInvariantVectorField`.
-/

public section

open Bundle FiberBundle Function Manifold MeasureTheory Metric Module Set
  Riemannian TauCeti TauCeti.Manifold Topology VectorField
open scoped ContDiff InnerProductSpace Interval Manifold NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2504_18975

/-! ### 1. Orbit tangent space, isotropy representation, and orbit orthogonality -/

section OrbitGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Parallel identification of tangent fibers `TangentSpace I q ≃ₗ[ℝ] TangentSpace I p` along a
propositional point equality `q = p`. -/
@[expose]
def tangentSpaceCast {q p : M} (h : q = p) : TangentSpace I q →ₗ[ℝ] TangentSpace I p where
  toFun v := h ▸ v
  map_add' _ _ := by subst h; rfl
  map_smul' _ _ := by subst h; rfl

omit [IsManifold I ∞ M] in
/-- Evaluation of `tangentSpaceCast` as propositional transport along `q = p`. -/
@[simp]
theorem tangentSpaceCast_apply {q p : M} (h : q = p) (v : TangentSpace I q) :
    tangentSpaceCast I h v = h ▸ v := rfl

omit [IsManifold I ∞ M] in
/-- Compatibility of `tangentSpaceCast` with heterogeneous equality of tangent vectors. -/
theorem tangentSpaceCast_eq_of_heq {q p : M} (h : q = p) {v : TangentSpace I q}
    {w : TangentSpace I p} (hvw : v ≍ w) : tangentSpaceCast I h v = w := by
  subst h
  exact eq_of_heq hvw

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The tangent space $T_p G(p)$ to the orbit $G(p)$ at $p \in M$, defined as the range of the
differential at $1 \in G$ of the orbit map $g \mapsto \varphi_g(p)$. -/
@[expose]
def orbitTangentSubmodule
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    (φ : G →* TauCeti.Isom I M) (p : M) : Submodule ℝ (TangentSpace I p) :=
  have h1 : φ 1 p = p := by rw [map_one, RiemannianIsometry.one_apply]
  LinearMap.range ((tangentSpaceCast I h1).comp (mfderiv IG I (fun g : G ↦ φ g p) 1).toLinearMap)

/-- A vector field `V` on `M` is orthogonal to the `G`-orbits if $V(p) \in (T_p G(p))^\perp$ at
every point $p \in M$. -/
@[expose]
def IsOrthogonalToOrbits
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    (φ : G →* TauCeti.Isom I M) (V : Π p : M, TangentSpace I p) : Prop :=
  ∀ p : M, V p ∈ (orbitTangentSubmodule I IG φ p)ᗮ

omit [IsManifold I ∞ M] in
/-- Definitional unfolding of `IsOrthogonalToOrbits`. -/
@[simp]
theorem isOrthogonalToOrbits_def
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    (φ : G →* TauCeti.Isom I M) (V : Π p : M, TangentSpace I p) :
    IsOrthogonalToOrbits I IG φ V ↔ ∀ p : M, V p ∈ (orbitTangentSubmodule I IG φ p)ᗮ :=
  Iff.rfl

/-- At every point `p ∈ S`, the isotropy subgroup $G_p = \{g \in G \mid \varphi_g(p) = p\}$ acts
trivially on the normal space $(T_p G(p))^\perp$. -/
@[expose]
def IsIsotropyTrivialOnNormal
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    (φ : G →* TauCeti.Isom I M) (S : Set M) : Prop :=
  ∀ p ∈ S, ∀ (g : G) (hg : φ g p = p) (w : TangentSpace I p),
    w ∈ (orbitTangentSubmodule I IG φ p)ᗮ →
      tangentSpaceCast I hg (mfderiv I I (φ g) p w) = w

omit [IsManifold I ∞ M] in
/-- Definitional unfolding of `IsIsotropyTrivialOnNormal`. -/
@[simp]
theorem isIsotropyTrivialOnNormal_def
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    (φ : G →* TauCeti.Isom I M) (S : Set M) :
    IsIsotropyTrivialOnNormal I IG φ S ↔
      ∀ p ∈ S, ∀ (g : G) (hg : φ g p = p) (w : TangentSpace I p),
        w ∈ (orbitTangentSubmodule I IG φ p)ᗮ →
          tangentSpaceCast I hg (mfderiv I I (φ g) p w) = w :=
  Iff.rfl

/-- At every point `p ∈ S`, the isotropy subgroup $G_p$ fixes no nonzero vector in $T_p G(p)$. -/
@[expose]
def IsIsotropyTangentiallyFixedPointFree
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    (φ : G →* TauCeti.Isom I M) (S : Set M) : Prop :=
  ∀ p ∈ S, ∀ (v : TangentSpace I p),
    v ∈ orbitTangentSubmodule I IG φ p →
      (∀ (g : G) (hg : φ g p = p), tangentSpaceCast I hg (mfderiv I I (φ g) p v) = v) → v = 0

omit [IsManifold I ∞ M] in
/-- Definitional unfolding of `IsIsotropyTangentiallyFixedPointFree`. -/
@[simp]
theorem isIsotropyTangentiallyFixedPointFree_def
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    (φ : G →* TauCeti.Isom I M) (S : Set M) :
    IsIsotropyTangentiallyFixedPointFree I IG φ S ↔
      ∀ p ∈ S, ∀ (v : TangentSpace I p),
        v ∈ orbitTangentSubmodule I IG φ p →
          (∀ (g : G) (hg : φ g p = p), tangentSpaceCast I hg (mfderiv I I (φ g) p v) = v) → v = 0 :=
  Iff.rfl

/-- The isotropy subgroup $G_p$ fixes no nonzero vector in $T_p M$. -/
@[expose]
def IsIsotropyFixedPointFreeAt {G : Type*} [Group G] (φ : G →* TauCeti.Isom I M) (p : M) : Prop :=
  ∀ v : TangentSpace I p,
    (∀ (g : G) (hg : φ g p = p), tangentSpaceCast I hg (mfderiv I I (φ g) p v) = v) → v = 0

omit [IsManifold I ∞ M] in
/-- Definitional unfolding of `IsIsotropyFixedPointFreeAt`. -/
@[simp]
theorem isIsotropyFixedPointFreeAt_def {G : Type*} [Group G] (φ : G →* TauCeti.Isom I M) (p : M) :
    IsIsotropyFixedPointFreeAt I φ p ↔
      ∀ v : TangentSpace I p,
        (∀ (g : G) (hg : φ g p = p), tangentSpaceCast I hg (mfderiv I I (φ g) p v) = v) → v = 0 :=
  Iff.rfl

omit [IsManifold I ∞ M] in
/-- Any `G`-invariant vector field vanishes at a point whose isotropy subgroup fixes no nonzero
tangent vector. -/
theorem eq_zero_of_isInvariantVectorField_of_isotropyFixedPointFreeAt
    {G : Type*} [Group G] (φ : G →* TauCeti.Isom I M)
    {V : Π p : M, TangentSpace I p} (hV : IsInvariantVectorField I φ V)
    {p : M} (hfix : IsIsotropyFixedPointFreeAt I φ p) :
    V p = 0 := by
  refine hfix (V p) fun g hg ↦ ?_
  rw [hV g p]
  generalize hq : φ g p = q at hg ⊢
  subst hg
  rfl

/-- On a 1-codimensional orbit at `p`, if a unit normal vector `N p ∈ (T_p G(p))ᗮ` is
`G`-invariant, then the isotropy subgroup $G_p$ acts trivially on $(T_p G(p))^\perp$. -/
theorem isotropyTrivialOnNormalAt_of_finrank_orthogonal_eq_one
    [FiniteDimensional ℝ E]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    (φ : G →* TauCeti.Isom I M) {p : M}
    (hdim : Module.finrank ℝ (orbitTangentSubmodule I IG φ p)ᗮ = 1)
    {N : Π x : M, TangentSpace I x}
    (hN_mem : N p ∈ (orbitTangentSubmodule I IG φ p)ᗮ) (hN_norm : ‖N p‖ = 1)
    (hN_inv : ∀ g : G, mfderiv I I (φ g) p (N p) = N (φ g p))
    (g : G) (hg : φ g p = p) (w : TangentSpace I p)
    (hw : w ∈ (orbitTangentSubmodule I IG φ p)ᗮ) :
    tangentSpaceCast I hg (mfderiv I I (φ g) p w) = w := by
  let _ : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  have hw_eq := eq_inner_smul_of_finrank_orthogonal_eq_one hdim hN_mem hN_norm hw
  have hcast : tangentSpaceCast I hg (mfderiv I I (φ g) p (N p)) = N p := by
    rw [hN_inv g]; generalize hq : φ g p = q at hg ⊢; subst hg; rfl
  conv_lhs => rw [hw_eq]
  rw [map_smul, map_smul, hcast, ← hw_eq]

/-- Pointwise orbit-orthogonality criterion: if $G_p$ acts trivially on $(T_p G(p))^\perp$ and
fixes no nonzero vector in $T_p G(p)$, then every $G_p$-fixed vector at $p$ lies in
$(T_p G(p))^\perp$. -/
theorem mem_orthogonal_of_isotropy_fixed
    [FiniteDimensional ℝ E]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    (φ : G →* TauCeti.Isom I M) {p : M}
    (htriv : ∀ (g : G) (hg : φ g p = p) (w : TangentSpace I p),
      w ∈ (orbitTangentSubmodule I IG φ p)ᗮ →
        tangentSpaceCast I hg (mfderiv I I (φ g) p w) = w)
    (hfree : ∀ v : TangentSpace I p, v ∈ orbitTangentSubmodule I IG φ p →
      (∀ (g : G) (hg : φ g p = p), tangentSpaceCast I hg (mfderiv I I (φ g) p v) = v) → v = 0)
    {w : TangentSpace I p}
    (hw_fix : ∀ (g : G) (hg : φ g p = p), tangentSpaceCast I hg (mfderiv I I (φ g) p w) = w) :
    w ∈ (orbitTangentSubmodule I IG φ p)ᗮ := by
  let _ : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I p)
  let K := orbitTangentSubmodule I IG φ p
  let w_N : TangentSpace I p := Kᗮ.starProjection w
  let w_T : TangentSpace I p := w - w_N
  have hwN_mem : w_N ∈ Kᗮ := Submodule.starProjection_apply_mem Kᗮ w
  have hwT_mem : w_T ∈ K := by
    rw [← Submodule.orthogonal_orthogonal K, Submodule.mem_orthogonal]
    intro u hu
    rw [inner_sub_right, ← Submodule.inner_starProjection_left_eq_right Kᗮ,
      Kᗮ.starProjection_eq_self_iff.mpr hu, sub_self]
  have hwT_zero : w_T = 0 := by
    refine hfree w_T hwT_mem fun g hg ↦ ?_
    have hsplit : w = w_T + w_N := (sub_add_cancel w w_N).symm
    have hsum : tangentSpaceCast I hg (mfderiv I I (φ g) p w_T) +
        tangentSpaceCast I hg (mfderiv I I (φ g) p w_N) = w_T + w_N := by
      rw [← map_add, ← map_add, ← hsplit, hw_fix g hg]
    rw [htriv g hg w_N hwN_mem] at hsum
    exact add_right_cancel hsum
  rwa [show w = w_N from sub_eq_zero.mp hwT_zero]

/-- Pointwise subset version of Proposition `\ref{corolario}` (`arXiv:2504.18975v1`, Section 2). -/
theorem isOrthogonalToOrbits_on_of_isInvariantVectorField
    [FiniteDimensional ℝ E]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    (φ : G →* TauCeti.Isom I M) {S : Set M}
    (htriv : IsIsotropyTrivialOnNormal I IG φ S)
    (hfree : IsIsotropyTangentiallyFixedPointFree I IG φ S)
    {V : Π p : M, TangentSpace I p} (hV : IsInvariantVectorField I φ V) :
    ∀ p ∈ S, V p ∈ (orbitTangentSubmodule I IG φ p)ᗮ := by
  intro p hp
  refine mem_orthogonal_of_isotropy_fixed I IG φ (htriv p hp) (hfree p hp) fun g hg ↦ ?_
  rw [hV g p]
  generalize hq : φ g p = q at hg ⊢
  subst hg
  rfl

/-- **Proposition `\ref{corolario}` (`arXiv:2504.18975v1`, Section 2)**: if $V$ is a
$G$-invariant vector field and at every point $p \in M$ the isotropy subgroup $G_p$ acts trivially
on $(T_p G(p))^\perp$ and fixes no nonzero vector in $T_p G(p)$, then $V$ is orthogonal to the
$G$-orbits everywhere on $M$. -/
theorem isOrthogonalToOrbits_of_isInvariantVectorField
    [FiniteDimensional ℝ E]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    (φ : G →* TauCeti.Isom I M)
    (htriv : IsIsotropyTrivialOnNormal I IG φ Set.univ)
    (hfree : IsIsotropyTangentiallyFixedPointFree I IG φ Set.univ)
    {V : Π p : M, TangentSpace I p} (hV : IsInvariantVectorField I φ V) :
    IsOrthogonalToOrbits I IG φ V := fun p ↦
  isOrthogonalToOrbits_on_of_isInvariantVectorField I IG φ htriv hfree hV p (Set.mem_univ p)

end OrbitGeometry

/-! ### 2. Separating principal-orbit distance and gradient representation -/

section PrincipalDataAndOperator

/-- A subset $M^* \subseteq M$ is an open dense principal stratum of codimension-$1$ orbits for
the isometric action `φ : G →* TauCeti.Isom I M`. -/
@[expose]
def IsCohomogeneityOnePrincipalSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    (φ : G →* TauCeti.Isom I M) (M_star : Set M) : Prop :=
  IsOpen M_star ∧ Dense M_star ∧
    (∀ (g : G) (p : M), p ∈ M_star → φ g p ∈ M_star) ∧
    (∀ p ∈ M_star, Module.finrank ℝ (orbitTangentSubmodule I IG φ p)ᗮ = 1)

/-- Definitional unfolding of `IsCohomogeneityOnePrincipalSet`. -/
@[simp]
theorem isCohomogeneityOnePrincipalSet_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    (φ : G →* TauCeti.Isom I M) (M_star : Set M) :
    IsCohomogeneityOnePrincipalSet I IG φ M_star ↔
      IsOpen M_star ∧ Dense M_star ∧
        (∀ (g : G) (p : M), p ∈ M_star → φ g p ∈ M_star) ∧
        (∀ p ∈ M_star, Module.finrank ℝ (orbitTangentSubmodule I IG φ p)ᗮ = 1) :=
  Iff.rfl

/-- A function $d : M \to \mathbb{R}$ is a separating signed distance onto $[a, b]$ ($a < b$) for
the principal stratum $M^*$ if $d$ is continuous, locally Lipschitz, $G$-invariant, smooth with
unit gradient orthogonal to the orbits on $M^* = d^{-1}((a, b))$, and its level sets in $M^*$ are
single $G$-orbits. -/
@[expose]
def IsSeparatingPrincipalDistance
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    (φ : G →* TauCeti.Isom I M) (M_star : Set M) (d : M → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ Continuous d ∧
    (∀ p : M, ∃ C : ℝ≥0, ∀ᶠ q in 𝓝 p,
      |d q - d p| ≤ C * ‖extChartAt I p q - extChartAt I p p‖) ∧
    ContMDiffOn I 𝓘(ℝ) ∞ d M_star ∧
    (∀ (g : G) (p : M), d (φ g p) = d p) ∧
    (∀ ⦃p q : M⦄, p ∈ M_star → q ∈ M_star → d p = d q → ∃ g : G, φ g p = q) ∧
    (∀ p ∈ M_star, ‖mgradient I d p‖ = 1) ∧
    (∀ p ∈ M_star, mgradient I d p ∈ (orbitTangentSubmodule I IG φ p)ᗮ) ∧
    Set.range d = Set.Icc a b ∧
    M_star = d ⁻¹' Set.Ioo a b

/-- Definitional unfolding of `IsSeparatingPrincipalDistance`. -/
@[simp]
theorem isSeparatingPrincipalDistance_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    (φ : G →* TauCeti.Isom I M) (M_star : Set M) (d : M → ℝ) (a b : ℝ) :
    IsSeparatingPrincipalDistance I IG φ M_star d a b ↔
      a < b ∧ Continuous d ∧
        (∀ p : M, ∃ C : ℝ≥0, ∀ᶠ q in 𝓝 p,
          |d q - d p| ≤ C * ‖extChartAt I p q - extChartAt I p p‖) ∧
        ContMDiffOn I 𝓘(ℝ) ∞ d M_star ∧
        (∀ (g : G) (p : M), d (φ g p) = d p) ∧
        (∀ ⦃p q : M⦄, p ∈ M_star → q ∈ M_star → d p = d q → ∃ g : G, φ g p = q) ∧
        (∀ p ∈ M_star, ‖mgradient I d p‖ = 1) ∧
        (∀ p ∈ M_star, mgradient I d p ∈ (orbitTangentSubmodule I IG φ p)ᗮ) ∧
        Set.range d = Set.Icc a b ∧
        M_star = d ⁻¹' Set.Ioo a b :=
  Iff.rfl

/-- A vector field `N` is a smooth unit normal field orthogonal to the principal orbits on
`M_star`. -/
@[expose]
def IsPrincipalUnitNormal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    (φ : G →* TauCeti.Isom I M) (M_star : Set M) (N : Π p : M, TangentSpace I p) : Prop :=
  ContMDiffOn I I.tangent ∞ (T% N) M_star ∧
    (∀ p ∈ M_star, ‖N p‖ = 1) ∧
    (∀ p ∈ M_star, N p ∈ (orbitTangentSubmodule I IG φ p)ᗮ)

/-- Definitional unfolding of `IsPrincipalUnitNormal`. -/
@[simp]
theorem isPrincipalUnitNormal_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    (φ : G →* TauCeti.Isom I M) (M_star : Set M) (N : Π p : M, TangentSpace I p) :
    IsPrincipalUnitNormal I IG φ M_star N ↔
      ContMDiffOn I I.tangent ∞ (T% N) M_star ∧
        (∀ p ∈ M_star, ‖N p‖ = 1) ∧
        (∀ p ∈ M_star, N p ∈ (orbitTangentSubmodule I IG φ p)ᗮ) :=
  Iff.rfl

section PrincipalUnitNormalDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The canonical unit normal vector field $N = \mathrm{grad}\, d$ associated to a signed distance
function `d : M → ℝ`. -/
@[expose]
def principalUnitNormal (d : M → ℝ) (p : M) : TangentSpace I p :=
  mgradient I d p

/-- Definitional unfolding of `principalUnitNormal`. -/
theorem principalUnitNormal_def (d : M → ℝ) (p : M) :
    principalUnitNormal I d p = mgradient I d p :=
  rfl

end PrincipalUnitNormalDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {φ : G →* TauCeti.Isom I M}

theorem contMDiffOn_principalUnitNormal
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b) :
    ContMDiffOn I I.tangent ∞ (T% (principalUnitNormal I d)) M_star := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    convert (inferInstance : IsManifold I ∞ M); simp
  intro p hp
  have hd : ContMDiffAt I 𝓘(ℝ) ((∞ : ℕ∞ω) + 1) d p := by
    simpa using hdist.2.2.2.1.contMDiffAt (hprin.1.mem_nhds hp)
  have hmg : ContMDiffWithinAt I I.tangent ∞ (T% (mgradient I d)) M_star p :=
    (contMDiffAt_mgradient (I := I) (n := ∞) hd).contMDiffWithinAt
  simpa only [principalUnitNormal_def] using hmg

theorem isPrincipalUnitNormal_principalUnitNormal
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b) :
    IsPrincipalUnitNormal I IG φ M_star (principalUnitNormal I d) := by
  refine ⟨contMDiffOn_principalUnitNormal hprin hdist, ?_, ?_⟩
  · simpa only [principalUnitNormal_def] using hdist.2.2.2.2.2.2.1
  · simpa only [principalUnitNormal_def] using hdist.2.2.2.2.2.2.2.1

theorem isInvariant_principalUnitNormal_on
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b)
    (g : G) {p : M} (hp : p ∈ M_star) :
    mfderiv I I (φ g) p (principalUnitNormal I d p) = principalUnitNormal I d (φ g p) := by
  have hgp : φ g p ∈ M_star := hprin.2.2.1 g p hp
  have hd_md : MDifferentiableAt I 𝓘(ℝ) d (φ g p) :=
    (hdist.2.2.2.1.contMDiffAt (hprin.1.mem_nhds hgp)).mdifferentiableAt (by simp)
  have hcomp : d ∘ φ g = d := funext (hdist.2.2.2.2.1 g)
  have hnat := (φ g).isLocalRiemannianIsometry.mfderiv_mgradient_comp hd_md
  rw [hcomp] at hnat
  simpa only [principalUnitNormal_def] using hnat

/-- Any separating principal distance automatically forces the isotropy subgroup $G_p$ at every
principal point $p \in M^*$ to act trivially on $(T_p G(p))^\perp$. -/
theorem isIsotropyTrivialOnNormal_of_principalDistance
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b) :
    IsIsotropyTrivialOnNormal I IG φ M_star := fun p hp g hg w hw ↦
  isotropyTrivialOnNormalAt_of_finrank_orthogonal_eq_one I IG φ (hprin.2.2.2 p hp)
    (by simpa only [principalUnitNormal_def] using hdist.2.2.2.2.2.2.2.1 p hp)
    (by simpa only [principalUnitNormal_def] using hdist.2.2.2.2.2.2.1 p hp)
    (fun g' ↦ isInvariant_principalUnitNormal_on hprin hdist g' hp) g hg w hw

theorem eq_inner_smul_principalUnitNormal
    {M_star : Set M} {N : Π p : M, TangentSpace I p}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hN : IsPrincipalUnitNormal I IG φ M_star N)
    {p : M} (hp : p ∈ M_star) {v : TangentSpace I p}
    (hv : v ∈ (orbitTangentSubmodule I IG φ p)ᗮ) :
    v = inner ℝ v (N p) • N p := by
  let _ : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  exact eq_inner_smul_of_finrank_orthogonal_eq_one
    (hprin.2.2.2 p hp) (hN.2.2 p hp) (hN.2.1 p hp) hv

private lemma continuousOn_factor_levelSet [CompactSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b)
    {V : Π p : M, TangentSpace I p} (hV_smooth : CMDiff ∞ (T% V))
    (hV_inv : IsInvariantVectorField I φ V)
    (hV_zero : ∀ p, p ∉ M_star → V p = 0) :
    ∃ Φ : ℝ → ℝ,
      ContinuousOn Φ (Set.Icc a b) ∧
      Φ a = 0 ∧
      Φ b = 0 ∧
      ∀ p : M, Φ (d p) =
        by classical exact if p ∈ M_star then inner ℝ (V p) (principalUnitNormal I d p) else 0 := by
  classical
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let F : M → ℝ := fun p ↦
    if p ∈ M_star then inner ℝ (V p) (principalUnitNormal I d p) else 0
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ M_star
    · have hev : F =ᶠ[𝓝 p] fun x ↦ inner ℝ (V x) (principalUnitNormal I d x) := by
        filter_upwards [hprin.1.mem_nhds hp] with x hx
        simp [F, hx]
      have hN_at : ContinuousAt (T% (principalUnitNormal I d)) p :=
        ((contMDiffOn_principalUnitNormal hprin hdist).contMDiffAt
          (hprin.1.mem_nhds hp)).continuousAt
      exact (ContinuousAt.inner_bundle
        (E := fun x : M ↦ TangentSpace I x) (b := _root_.id)
        (hV_smooth.continuous.continuousAt) hN_at).congr_of_eventuallyEq hev
    · have hFp : F p = 0 := by simp [F, hp]
      have hVp : V p = 0 := hV_zero p hp
      rw [ContinuousAt, hFp, Metric.tendsto_nhds]
      intro ε hε
      have hVnorm : ContinuousAt (fun x ↦ ‖V x‖) p :=
        (hV_smooth.continuous.norm_bundle).continuousAt
      rw [ContinuousAt, hVp, norm_zero, Metric.tendsto_nhds] at hVnorm
      filter_upwards [hVnorm ε hε] with x hx
      rw [Real.dist_eq] at hx
      rw [Real.dist_eq]
      simp only [sub_zero] at hx ⊢
      have hle : |F x| ≤ ‖V x‖ := by
        dsimp only [F]
        split_ifs with hx'
        · calc |inner ℝ (V x) (principalUnitNormal I d x)|
              ≤ ‖V x‖ * ‖principalUnitNormal I d x‖ := abs_real_inner_le_norm _ _
            _ = ‖V x‖ := by rw [principalUnitNormal_def, hdist.2.2.2.2.2.2.1 x hx', mul_one]
        · simp
      exact hle.trans_lt (abs_of_nonneg (norm_nonneg (V x)) ▸ hx)
  have hF_level : ∀ p q : M, d p = d q → F p = F q := by
    intro p q hpq
    have hp_iff : p ∈ M_star ↔ q ∈ M_star := by
      simp [hdist.2.2.2.2.2.2.2.2.2, hpq]
    by_cases hp : p ∈ M_star
    · have hq : q ∈ M_star := hp_iff.mp hp
      obtain ⟨g, rfl⟩ := hdist.2.2.2.2.2.1 hp hq hpq
      simp only [F, hp, hq, ↓reduceIte, ← hV_inv g p,
        ← isInvariant_principalUnitNormal_on hprin hdist g hp,
        (φ g).isLocalRiemannianIsometry.inner_mfderiv]
    · have hq : q ∉ M_star := mt hp_iff.mpr hp
      simp [F, hp, hq]
  let Φ : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.range d then F (Classical.choose ht) else 0
  have hΦ_comp : ∀ p : M, Φ (d p) = F p := by
    intro p
    have hp : d p ∈ Set.range d := ⟨p, rfl⟩
    simp only [Φ, hp, ↓reduceDIte]
    exact hF_level _ p (Classical.choose_spec hp)
  have hΦ_end {t : ℝ} (ht : t ∈ Set.range d) (hnot : t ∉ Set.Ioo a b) :
      Φ t = 0 := by
    simp only [Φ, ht, ↓reduceDIte, F]
    have hmem : Classical.choose ht ∉ M_star := by
      simpa [hdist.2.2.2.2.2.2.2.2.2, Classical.choose_spec ht] using hnot
    simp [hmem]
  have hΦ_a : Φ a = 0 :=
    hΦ_end (hdist.2.2.2.2.2.2.2.2.1 ▸ left_mem_Icc.mpr hdist.1.le) fun h ↦ lt_irrefl _ h.1
  have hΦ_b : Φ b = 0 :=
    hΦ_end (hdist.2.2.2.2.2.2.2.2.1 ▸ right_mem_Icc.mpr hdist.1.le) fun h ↦ lt_irrefl _ h.2
  refine ⟨Φ, ?_, hΦ_a, hΦ_b, hΦ_comp⟩
  rw [continuousOn_iff_isClosed]
  intro C hC
  have heq : Φ ⁻¹' C ∩ Set.Icc a b = d '' (F ⁻¹' C) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨htC, htI⟩
      obtain ⟨p, rfl⟩ := hdist.2.2.2.2.2.2.2.2.1 ▸ htI
      exact ⟨p, by rwa [← hΦ_comp p], rfl⟩
    · rintro ⟨p, hpC, rfl⟩
      exact ⟨by rwa [hΦ_comp p], hdist.2.2.2.2.2.2.2.2.1 ▸ ⟨p, rfl⟩⟩
  refine ⟨d '' (F ⁻¹' C),
    ((hC.preimage hF_cont).isCompact.image hdist.2.1).isClosed, ?_⟩
  rw [heq]
  refine (Set.inter_eq_left.mpr ?_).symm
  rintro t ⟨p, -, rfl⟩
  exact hdist.2.2.2.2.2.2.2.2.1 ▸ ⟨p, rfl⟩

private lemma contMDiff_of_mgradient_eq
    [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {h : M → ℝ} (hh_diff : ∀ x : M, MDifferentiableAt I 𝓘(ℝ) h x)
    {V : Π x : M, TangentSpace I x} (hV_smooth : CMDiff ∞ (T% V))
    (hgrad : mgradient I h = V) :
    CMDiff ∞ h := by
  intro x₀
  let ψ := extChartAt I x₀
  let U := ψ.target
  have hU : IsOpen U := isOpen_extChartAt_target x₀
  have hψ_symm : ContMDiffOn 𝓘(ℝ, E) I ∞ ψ.symm U := contMDiffOn_extChartAt_symm (n := ∞) x₀
  have hdiff_at : ∀ z ∈ U, DifferentiableAt ℝ (h ∘ ψ.symm) z := fun z hz ↦
    (hasMFDerivAt_iff_hasFDerivAt.mp ((hh_diff (ψ.symm z)).hasMFDerivAt.comp z
      ((hψ_symm.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt
        (by simp)).hasMFDerivAt)).differentiableAt
  have hdiff_on : DifferentiableOn ℝ (h ∘ ψ.symm) U := fun z hz ↦
    (hdiff_at z hz).differentiableWithinAt
  have hcd_nat : ∀ k : ℕ, ContDiffOn ℝ k (h ∘ ψ.symm) U := by
    intro k
    induction k with
    | zero => exact contDiffOn_zero.mpr hdiff_on.continuousOn
    | succ k _ =>
      change ContDiffOn ℝ (((k : ℕ∞) : WithTop ℕ∞) + 1) (h ∘ ψ.symm) U
      rw [contDiffOn_succ_iff_fderiv_apply (𝕜 := ℝ) (n := (k : ℕ∞)) hU.uniqueDiffOn]
      refine ⟨hdiff_on, by simp, fun w ↦ ?_⟩
      have hV_comp : ContMDiffOn 𝓘(ℝ, E) I.tangent ∞
          (fun z ↦ (⟨ψ.symm z, V (ψ.symm z)⟩ : TangentBundle I M)) U :=
        hV_smooth.comp_contMDiffOn hψ_symm
      have hw_sec : ContMDiffOn 𝓘(ℝ, E) I.tangent ∞
          (fun z ↦ (⟨ψ.symm z, mfderiv 𝓘(ℝ, E) I ψ.symm z w⟩ : TangentBundle I M)) U := by
        have htm := hψ_symm.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
        have hc : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
            (fun y : E ↦ (⟨y, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w⟩ :
              TangentBundle 𝓘(ℝ, E) E)) :=
          contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
        refine (htm.comp hc.contMDiffOn fun z hz ↦ hz).congr fun z hz ↦ ?_
        have hmdz : MDifferentiableAt 𝓘(ℝ, E) I ψ.symm z :=
          (hψ_symm.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
        exact (tangentMapWithin_eq_tangentMap (hU.uniqueMDiffWithinAt hz) hmdz).symm
      have hinner_k : ContDiffOn ℝ k
          (fun z ↦ inner ℝ (V (ψ.symm z)) (mfderiv 𝓘(ℝ, E) I ψ.symm z w)) U :=
        (contMDiffOn_iff_contDiffOn.mp (ContMDiffOn.inner_bundle
          (E := fun y : M ↦ TangentSpace I y) (b := ψ.symm) hV_comp hw_sec)).of_le
          (by exact_mod_cast le_top)
      refine hinner_k.congr fun z hz ↦ ?_
      have hv_eq : (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w = w := rfl
      have hcomp := mfderiv_comp_apply z
        (hh_diff (ψ.symm z))
        ((hψ_symm.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)
      have hfd : fderiv ℝ (h ∘ ψ.symm) z w =
          mvfderiv 𝓘(ℝ, E) (h ∘ ψ.symm) z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w) := by
        rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
        rfl
      rw [fderivWithin_of_isOpen hU hz, hfd, mvfderiv, ContinuousLinearMap.comp_apply, hcomp,
        hv_eq]
      change mvfderiv I h (ψ.symm z) (mfderiv 𝓘(ℝ, E) I ψ.symm z w) =
        inner ℝ (V (ψ.symm z)) (mfderiv 𝓘(ℝ, E) I ψ.symm z w)
      rw [← inner_mgradient, hgrad]
  have hcomp_cd : ContMDiffAt I 𝓘(ℝ) ∞ ((h ∘ ψ.symm) ∘ ψ) x₀ :=
    ((contMDiffOn_iff_contDiffOn.mpr (contDiffOn_infty.mpr hcd_nat)).contMDiffAt
      (hU.mem_nhds (mem_extChartAt_target x₀))).comp x₀
      (contMDiffAt_extChartAt (I := I) (x := x₀) (n := ∞))
  refine hcomp_cd.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x₀] with x hx
  exact congrArg h (ψ.left_inv hx).symm

private lemma hasDerivWithinAt_intervalIntegral_zero_of_continuousOn
    {Φ : ℝ → ℝ} {a b t₀ : ℝ} (hab : a < b)
    (hΦ_cont : ContinuousOn Φ (Set.Icc a b))
    (ht₀_cc : t₀ ∈ Set.Icc a b) (hΦ_t : Φ t₀ = 0) :
    HasDerivWithinAt (fun t ↦ ∫ s in a..t, Φ s) 0 (Set.Icc a b) t₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont_w := hΦ_cont t₀ ht₀_cc
  rw [ContinuousWithinAt, hΦ_t, Metric.tendsto_nhdsWithin_nhds] at hcont_w
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont_w (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun t ht htdist ↦ ?_⟩
  have hsub : Set.uIcc t₀ t ⊆ Set.Icc a b :=
    ordConnected_Icc.uIcc_subset ht₀_cc ht.1
  have hint1 : IntervalIntegrable Φ volume a t₀ :=
    (hΦ_cont.mono
      (Set.uIcc_subset_Icc (left_mem_Icc.mpr hab.le) ht₀_cc)).intervalIntegrable
  have hint2 : IntervalIntegrable Φ volume t₀ t :=
    (hΦ_cont.mono hsub).intervalIntegrable
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hdiff_eq : (∫ s in a..t, Φ s) - (∫ s in a..t₀, Φ s) = ∫ s in t₀..t, Φ s := by
    linarith
  have hbound : ∀ s ∈ Set.uIcc t₀ t, ‖Φ s‖ ≤ ε / 2 := by
    intro s hs
    by_cases hsp : s = t₀
    · subst hsp; simp [hΦ_t, (half_pos hε).le]
    · have hs_dist : dist s t₀ < δ := by
        rw [Real.dist_eq] at htdist ⊢
        rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
          exact (sub_le_sub_right h2 _).trans_lt ((le_abs_self _).trans_lt htdist)
        · rw [abs_of_nonpos (sub_nonpos.mpr h2), neg_sub]
          linarith [abs_sub_comm t t₀, le_abs_self (t₀ - t)]
      simpa [Real.dist_eq] using (hδ (hsub hs) hs_dist).le
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const
    fun s hs ↦ hbound s (Set.Ioc_subset_Icc_self hs)
  rw [slope_def_field, dist_zero_right, Real.norm_eq_abs, abs_div, hdiff_eq,
    ← Real.norm_eq_abs]
  have hpos_abs : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr ht.2)
  calc ‖∫ s in t₀..t, Φ s‖ / |t - t₀|
      ≤ (ε / 2 * |t - t₀|) / |t - t₀| :=
        div_le_div_of_nonneg_right hint_norm hpos_abs.le
    _ = ε / 2 := mul_div_cancel_right₀ _ hpos_abs.ne'
    _ < ε := half_lt_self hε

omit [FiniteDimensional ℝ E] [RiemannianBundle fun x : M ↦ TangentSpace I x] in
private lemma hasMFDerivAt_comp_zero_of_hasDerivWithinAt
    [I.Boundaryless]
    {φ_int : ℝ → ℝ} {d : M → ℝ} {a b : ℝ} {p : M}
    (hd_cont : Continuous d)
    (hd_lip : ∃ C : ℝ≥0, ∀ᶠ q in 𝓝 p, |d q - d p| ≤ C * ‖extChartAt I p q - extChartAt I p p‖)
    (hd_range : ∀ q : M, d q ∈ Set.Icc a b)
    (hderiv_within : HasDerivWithinAt φ_int 0 (Set.Icc a b) (d p)) :
    HasMFDerivAt I 𝓘(ℝ) (φ_int ∘ d) p 0 := by
  obtain ⟨C, hC⟩ := hd_lip
  let ψ := extChartAt I p
  let h : M → ℝ := φ_int ∘ d
  have hchart : HasFDerivAt (h ∘ ψ.symm) (0 : E →L[ℝ] ℝ) (ψ p) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    let c' : ℝ := c / ((C : ℝ) + 1)
    have hc' : 0 < c' := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivWithinAt_iff_tendsto_slope.mp hderiv_within) c' hc'
    have hsymm_cont : ContinuousAt ψ.symm (ψ p) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))).continuousAt
    have hsymm_p : ψ.symm (ψ p) = p := ψ.left_inv (mem_extChartAt_source p)
    have hnhds1 : ∀ᶠ z in 𝓝 (ψ p),
        dist (d (ψ.symm z)) (d p) < δ := by
      have h1 := Metric.tendsto_nhds.mp
        (hd_cont.continuousAt.comp hsymm_cont) δ hδ_pos
      simpa only [Function.comp_apply, hsymm_p] using h1
    have hnhds2 : ∀ᶠ z in 𝓝 (ψ p),
        |d (ψ.symm z) - d p| ≤ C * ‖ψ (ψ.symm z) - ψ p‖ := by
      have hsymm_tendsto : Filter.Tendsto ψ.symm (𝓝 (ψ p)) (𝓝 p) := by
        have h0 := hsymm_cont.tendsto
        rwa [hsymm_p] at h0
      exact hsymm_tendsto.eventually hC
    have hnhds3 : ∀ᶠ z in 𝓝 (ψ p), z ∈ ψ.target :=
      (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)
    have hshift : ∀ᶠ w in 𝓝 (0 : E), ψ p + w ∈ ψ.target ∧
        dist (d (ψ.symm (ψ p + w))) (d p) < δ ∧
        |d (ψ.symm (ψ p + w)) - d p| ≤
          C * ‖ψ (ψ.symm (ψ p + w)) - ψ p‖ := by
      have h0 : ContinuousAt (fun w : E ↦ ψ p + w) 0 :=
        continuousAt_const.add continuousAt_id
      have hadd : Filter.Tendsto (fun w : E ↦ ψ p + w) (𝓝 0) (𝓝 (ψ p)) := by
        have h1 := h0.tendsto
        rwa [add_zero] at h1
      exact hadd.eventually (hnhds3.and (hnhds1.and hnhds2))
    filter_upwards [hshift] with w ⟨hw_tgt, hw_dist, hw_lip⟩
    rw [ψ.right_inv hw_tgt, add_sub_cancel_left] at hw_lip
    have ht_mem : d (ψ.symm (ψ p + w)) ∈ Set.Icc a b := hd_range _
    have hstep1 : |φ_int (d (ψ.symm (ψ p + w))) - φ_int (d p)| ≤
        c' * |d (ψ.symm (ψ p + w)) - d p| := by
      by_cases heq_t : d (ψ.symm (ψ p + w)) = d p
      · simp [heq_t]
      · have hsl := (hδ ⟨ht_mem, heq_t⟩ hw_dist).le
        rw [slope_def_field, dist_zero_right, Real.norm_eq_abs, abs_div] at hsl
        exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr heq_t))).mp hsl
    simp only [Function.comp_apply, h, hsymm_p, zero_apply, sub_zero,
      Real.norm_eq_abs]
    have hpos_C1 : (0 : ℝ) < (C : ℝ) + 1 := by positivity
    calc |φ_int (d (ψ.symm (ψ p + w))) - φ_int (d p)|
        ≤ c' * |d (ψ.symm (ψ p + w)) - d p| := hstep1
      _ ≤ c' * ((C : ℝ) * ‖w‖) := mul_le_mul_of_nonneg_left hw_lip hc'.le
      _ = (c * ((C : ℝ) / ((C : ℝ) + 1))) * ‖w‖ := by dsimp [c']; ring
      _ ≤ (c * 1) * ‖w‖ := by gcongr; exact (div_le_one hpos_C1).mpr (by linarith)
      _ = c * ‖w‖ := by ring
  have hcomp_mf : HasMFDerivAt I 𝓘(ℝ) ((h ∘ ψ.symm) ∘ ψ) p
      ((0 : TangentSpace 𝓘(ℝ, E) (ψ p) →L[ℝ] TangentSpace 𝓘(ℝ) ((h ∘ ψ.symm) (ψ p))).comp
        (mfderiv I 𝓘(ℝ, E) ψ p)) :=
    HasMFDerivAt.comp p hchart.hasMFDerivAt
      ((contMDiffAt_extChartAt (I := I) (x := p) (n := ∞)).mdifferentiableAt
        (by simp)).hasMFDerivAt
  rw [ContinuousLinearMap.zero_comp] at hcomp_mf
  refine hcomp_mf.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) p] with x hx
  exact congrArg h (ψ.left_inv hx).symm

/-- **Lemma `\ref{operator}` (repaired, `arXiv:2504.18975v1`, Section 2, lines 208–256)**:
given a separating signed distance $d : M \to [a, b]$ onto an interval quotient ($M^* =
d^{-1}((a, b))$), every smooth $G$-invariant vector field $V$ orthogonal to the orbits on $M$ and
vanishing on $M \setminus M^*$ is the gradient of a smooth $G$-invariant function
$h \in C^\infty(M)$. (See `README.md#formalization-notes` for counterexamples when
$M/G \cong \mathbb{S}^1$ or
$V|_{M \setminus M^*} \ne 0$.) -/
theorem exists_mgradient_eq_of_isInvariant_orthogonal
    [CompactSpace M] [I.Boundaryless]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b)
    {V : Π p : M, TangentSpace I p} (hV_smooth : CMDiff ∞ (T% V))
    (hV_inv : IsInvariantVectorField I φ V)
    (hV_orth : IsOrthogonalToOrbits I IG φ V)
    (hV_zero : ∀ p, p ∉ M_star → V p = 0) :
    ∃ h : M → ℝ, CMDiff ∞ h ∧ (∀ g p, h (φ g p) = h p) ∧ mgradient I h = V := by
  classical
  obtain ⟨Φ, hΦ_cont, hΦ_a, hΦ_b, hΦ_comp⟩ :=
    continuousOn_factor_levelSet hprin hdist hV_smooth hV_inv hV_zero
  let φ_int : ℝ → ℝ := fun t ↦ ∫ s in a..t, Φ s
  let h : M → ℝ := φ_int ∘ d
  have hh_inv : ∀ g p, h (φ g p) = h p := fun g p ↦ by
    simp only [h, Function.comp_apply, hdist.2.2.2.2.1]
  have hh_grad : ∀ p : M, MDifferentiableAt I 𝓘(ℝ) h p ∧ mgradient I h p = V p := by
    intro p
    by_cases hp : p ∈ M_star
    · have ht_oo : d p ∈ Set.Ioo a b := by simpa [hdist.2.2.2.2.2.2.2.2.2] using hp
      have hΦ_at : ContinuousAt Φ (d p) :=
        hΦ_cont.continuousAt (Icc_mem_nhds ht_oo.1 ht_oo.2)
      have hΦ_int : IntervalIntegrable Φ volume a (d p) :=
        (hΦ_cont.mono (Set.uIcc_subset_Icc (left_mem_Icc.mpr hdist.1.le)
          ⟨ht_oo.1.le, ht_oo.2.le⟩)).intervalIntegrable
      have hderiv : HasDerivAt φ_int (Φ (d p)) (d p) :=
        intervalIntegral.integral_hasDerivAt_right hΦ_int
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            (hΦ_cont.mono Set.Ioo_subset_Icc_self) (d p) ht_oo)
          hΦ_at
      have hd_md : MDifferentiableAt I 𝓘(ℝ) d p :=
        (hdist.2.2.2.1.contMDiffAt (hprin.1.mem_nhds hp)).mdifferentiableAt (by simp)
      refine ⟨hderiv.differentiableAt.comp_mdifferentiableAt hd_md, ?_⟩
      rw [mgradient_comp_hasDerivAt hderiv hd_md, hΦ_comp p]
      simp only [hp, ↓reduceIte]
      exact (eq_inner_smul_principalUnitNormal hprin
        (isPrincipalUnitNormal_principalUnitNormal hprin hdist) hp (hV_orth p)).symm
    · have ht_cc : d p ∈ Set.Icc a b := hdist.2.2.2.2.2.2.2.2.1 ▸ ⟨p, rfl⟩
      have ht_not_oo : d p ∉ Set.Ioo a b := by simpa [hdist.2.2.2.2.2.2.2.2.2] using hp
      have hΦ_t : Φ (d p) = 0 := by
        rcases eq_or_lt_of_le ht_cc.1 with h1 | h1
        · rw [← h1, hΦ_a]
        · rw [le_antisymm ht_cc.2 (not_lt.mp fun hlt ↦ ht_not_oo ⟨h1, hlt⟩), hΦ_b]
      have hderiv_within : HasDerivWithinAt φ_int 0 (Set.Icc a b) (d p) :=
        hasDerivWithinAt_intervalIntegral_zero_of_continuousOn hdist.1 hΦ_cont ht_cc hΦ_t
      have hhas : HasMFDerivAt I 𝓘(ℝ) h p 0 :=
        hasMFDerivAt_comp_zero_of_hasDerivWithinAt hdist.2.1 (hdist.2.2.1 p)
          (fun q ↦ hdist.2.2.2.2.2.2.2.2.1 ▸ ⟨q, rfl⟩) hderiv_within
      refine ⟨HasMFDerivAt.mdifferentiableAt hhas, ?_⟩
      rw [mgradient_def, mvfderiv, HasMFDerivAt.mfderiv hhas, ContinuousLinearMap.comp_zero,
        map_zero, hV_zero p hp]
  have hgrad_eq : mgradient I h = V := funext fun p ↦ (hh_grad p).2
  exact ⟨h, contMDiff_of_mgradient_eq (fun p ↦ (hh_grad p).1) hV_smooth hgrad_eq, hh_inv, hgrad_eq⟩

/-- Combined Proposition `\ref{corolario}` and Lemma `\ref{operator}`: under a separating principal
distance $d : M \to [a, b]$ and the repaired isotropy hypotheses (tangential fixed-point-freeness
on $M^*$ and full isotropy fixed-point-freeness on $M \setminus M^*$), every smooth $G$-invariant
vector field is the gradient of a smooth $G$-invariant function on $M$. -/
theorem exists_mgradient_eq_of_isInvariant_isotropy
    [CompactSpace M] [I.Boundaryless]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {M_star : Set M} {d : M → ℝ} {a b : ℝ}
    (hprin : IsCohomogeneityOnePrincipalSet I IG φ M_star)
    (hdist : IsSeparatingPrincipalDistance I IG φ M_star d a b)
    (hfree : IsIsotropyTangentiallyFixedPointFree I IG φ M_star)
    (hsing : ∀ p, p ∉ M_star → IsIsotropyFixedPointFreeAt I φ p)
    {V : Π p : M, TangentSpace I p} (hV_smooth : CMDiff ∞ (T% V))
    (hV_inv : IsInvariantVectorField I φ V) :
    ∃ h : M → ℝ, CMDiff ∞ h ∧ (∀ g p, h (φ g p) = h p) ∧ mgradient I h = V := by
  have htriv := isIsotropyTrivialOnNormal_of_principalDistance hprin hdist
  have hV_zero : ∀ p, p ∉ M_star → V p = 0 := fun p hp ↦
    eq_zero_of_isInvariantVectorField_of_isotropyFixedPointFreeAt I φ hV_inv (hsing p hp)
  have hV_orth : IsOrthogonalToOrbits I IG φ V := by
    intro p
    by_cases hp : p ∈ M_star
    · exact isOrthogonalToOrbits_on_of_isInvariantVectorField I IG φ htriv hfree hV_inv p hp
    · rw [hV_zero p hp]
      exact Submodule.zero_mem _
  exact exists_mgradient_eq_of_isInvariant_orthogonal hprin hdist hV_smooth hV_inv hV_orth hV_zero

end PrincipalDataAndOperator

end Papers.arxiv_2504_18975
end
