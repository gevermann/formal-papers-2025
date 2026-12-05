module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Geometry-preserving
   Numerical Scheme for Riemannian Stochastic Differential Equations", arXiv:2504.12631v1,
   https://arxiv.org/abs/2504.12631v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Embedded Manifolds in Euclidean Space

This module formalizes the differential geometry of embedded submanifolds in Euclidean space
defined as regular zero loci `zeroLocus h = {x | h x = 0}` for smooth constraint maps
`h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ`, together with the normal/tangent space
decomposition, orthogonal projections, second fundamental form, and the standing regularity and
derivative bounds used in the exponential Euler--Maruyama analysis.

## Main declarations

* `zeroLocus`, `isClosed_zeroLocus`: zero locus of `h` and closedness under continuity.
* `contDiff_component`, `inner_fderiv_gradient_eq_fderiv_fderiv`: component regularity and Hessian
  identity for `gradient`.
* `iteratedFDeriv_two_eq_fderiv_fderiv`, `iteratedFDeriv_three_eq_fderiv_fderiv_fderiv`,
  `fderiv_fderiv_fderiv_apply_eq_iteratedFDeriv`: bridge identities between `iteratedFDeriv` and
  iterated `fderiv`.
* `gramMatrix`, `dotProduct_mulVec_gramMatrix_eq_norm_sq`: Gram matrix of the constraint gradients.
* `fullRankLocus`, `mem_fullRankLocus_iff_det_ne_zero`, `isOpen_fullRankLocus`,
  `contDiffOn_gramMatrix_inv`: open locus where the constraint gradients are linearly independent
  and smoothness of the inverse Gram matrix.
* `IsRegularZeroLocus`: standing `C³` and zero-locus full-rank regularity predicate.
* `normalSpace`, `tangentSpace`, `normalProj`, `tangentProj`, `normalProj_eq_gram_matrix`,
  `contDiffOn_normalProj`, `contDiffOn_tangentProj`: normal/tangent splitting and smooth
  orthogonal projections.
* `secondFundamentalForm`, `secondFundamentalForm_mem_normalSpace`, `secondFundamentalForm_symm`,
  `inner_secondFundamentalForm_gradient`, `secondFundamentalForm_eq_normalProj_alongCurve`,
  `secondFundamentalForm_eq_normalProj_fderiv_alongCurve`, `contDiffOn_secondFundamentalForm`,
  `contDiffAt_geodesicRHS`: extrinsic second fundamental form and smoothness of the geodesic ODE
  vector field.
* `HasGradLowerBound`, `HasNormalCoercivity`, `HasGradLowerBound.hasNormalCoercivity_of_one`,
  `IsRegularZeroLocus.of_hasNormalCoercivity`, `HasHigherDerivBounds`: uniform gradient lower
  bound, normal coercivity, and higher-order derivative bounds.

## Source correspondence

* Section 2 (Preliminaries: Manifolds in Euclidean Space and Second Fundamental Form) and Section 4
  (Assumptions 3 and 4) of Wang and Solo (arXiv:2504.12631v1).

## Formalization Notes

* None in this module; the distinction between componentwise gradient lower bounds
  (`HasGradLowerBound`) and singular-value coercivity (`HasNormalCoercivity`) is recorded via
  `HasGradLowerBound.hasNormalCoercivity_of_one`.
-/

public section

noncomputable section

open Filter Matrix Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2504_12631

/-! ### 1. Zero locus and ambient gradients -/

section ZeroLocusAndGrad

variable {n m : ℕ}

/-- The **zero locus** `zeroLocus h = {x | h x = 0}` of a constraint map
`h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ`. -/
def zeroLocus (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + m))) :=
  {x | h x = 0}

/-- Definitional unfolding of `zeroLocus`. -/
theorem zeroLocus_def (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ) :
    zeroLocus h = {x | h x = 0} := by
  rfl

@[simp, grind =]
theorem mem_zeroLocus {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + m))} :
    x ∈ zeroLocus h ↔ h x = 0 := by
  rfl

theorem mem_zeroLocus_iff_forall {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + m))} :
    x ∈ zeroLocus h ↔ ∀ l : Fin m, h x l = 0 := by
  simp only [mem_zeroLocus, funext_iff, Pi.zero_apply]

/-- The zero locus of a continuous constraint map `h` is closed. -/
theorem isClosed_zeroLocus {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    (hh : Continuous h) : IsClosed (zeroLocus h) :=
  isClosed_singleton.preimage hh

/-- Each component `x ↦ h x l` of a `C^k` map `h` is `C^k`. -/
theorem contDiff_component {k : ℕ∞ω} {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    (hh : ContDiff ℝ k h) (l : Fin m) :
    ContDiff ℝ k (fun x ↦ h x l) :=
  contDiff_pi.1 hh l

/-- The inner product of the Fréchet derivative of `gradient f` at `x` along `u` with `v`
equals the second Fréchet derivative `D²f(x)(u, v)`. -/
theorem inner_fderiv_gradient_eq_fderiv_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x u v : E) :
    inner ℝ (fderiv ℝ (gradient f) x u) v = fderiv ℝ (fun y ↦ fderiv ℝ f y) x u v := by
  let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  have hcomp :
      fderiv ℝ (gradient f) x = L.toContinuousLinearMap.comp
        (fderiv ℝ (fun y ↦ fderiv ℝ f y) x) := by
    change fderiv ℝ (L ∘ (fun y ↦ fderiv ℝ f y)) x = _
    exact L.comp_fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply]
  exact InnerProductSpace.toDual_symm_apply

/-- Bridge between the 2nd `iteratedFDeriv` on `![u, v]` and iterated `fderiv`. -/
theorem iteratedFDeriv_two_eq_fderiv_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x u v : E) :
    iteratedFDeriv ℝ 2 f x ![u, v] = fderiv ℝ (fun y ↦ fderiv ℝ f y) x u v := by
  simp [iteratedFDeriv_two_apply]

/-- Bridge between the 3rd `iteratedFDeriv` on `![u, v, w]` and iterated `fderiv`. -/
theorem iteratedFDeriv_three_eq_fderiv_fderiv_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x u v w : E) :
    iteratedFDeriv ℝ 3 f x ![u, v, w] =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z) y) x u v w := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
  rfl

/-- At a `C³` point `x`, differentiating `y ↦ D²f(y)(v, w)` in the direction `u` yields the 3rd
iterated Fréchet derivative `D³f(x)(u, v, w)`. -/
theorem fderiv_fderiv_fderiv_apply_eq_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ f z) y v w) x u =
      iteratedFDeriv ℝ 3 f x ![u, v, w] := by
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have hv : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ f) y v) x :=
    hD2.clm_apply (differentiableAt_const v)
  rw [iteratedFDeriv_three_eq_fderiv_fderiv_fderiv,
    fderiv_clm_apply hv (differentiableAt_const w),
    fderiv_clm_apply hD2 (differentiableAt_const v)]
  simp

/-- The **Gram matrix** `G(x)_{ij} = ⟪∇ h^i(x), ∇ h^j(x)⟫` of the constraint gradients. -/
def gramMatrix (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (gradient (fun y ↦ h y i) x) (gradient (fun y ↦ h y j) x)

/-- Definitional unfolding of `gramMatrix`. -/
theorem gramMatrix_def (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    gramMatrix h x =
      Matrix.of fun i j ↦ inner ℝ (gradient (fun y ↦ h y i) x) (gradient (fun y ↦ h y j) x) := by
  rfl

@[simp, grind =]
theorem gramMatrix_apply (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) (i j : Fin m) :
    gramMatrix h x i j = inner ℝ (gradient (fun y ↦ h y i) x) (gradient (fun y ↦ h y j) x) := by
  rfl

/-- `gramMatrix h x` is `Matrix.gram ℝ` applied to the family of gradient components. -/
theorem gramMatrix_eq_gram (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    gramMatrix h x = Matrix.gram ℝ (fun l ↦ gradient (fun y ↦ h y l) x) := by
  rfl

/-- `gramMatrix h x` equals its transpose. -/
theorem gramMatrix_transpose (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    (gramMatrix h x)ᵀ = gramMatrix h x := by
  ext i j
  simp only [Matrix.transpose_apply, gramMatrix_apply]
  exact real_inner_comm _ _

/-- `gramMatrix h x` is symmetric. -/
theorem gramMatrix_isSymm (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    (gramMatrix h x).IsSymm :=
  gramMatrix_transpose h x

/-- `gramMatrix h x` is positive semidefinite. -/
theorem gramMatrix_posSemidef (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    (gramMatrix h x).PosSemidef := by
  rw [gramMatrix_eq_gram]
  exact Matrix.posSemidef_gram ℝ _

/-- Quadratic form identity `c ⬝ᵥ (G(x) *ᵥ c) = ‖∑ i, c i • ∇ h^i(x)‖²`. -/
theorem dotProduct_mulVec_gramMatrix_eq_norm_sq
    (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) (c : Fin m → ℝ) :
    c ⬝ᵥ (gramMatrix h x *ᵥ c) = ‖∑ i, c i • gradient (fun y ↦ h y i) x‖ ^ 2 := by
  have hstar : star c = c := funext fun _ ↦ rfl
  rw [gramMatrix_eq_gram, ← hstar, Matrix.star_dotProduct_gram_mulVec, hstar,
    real_inner_self_eq_norm_sq]

end ZeroLocusAndGrad

/-! ### 2. Regularity and the open full-rank locus -/

section RegularityAndFullRank

variable {n m : ℕ}

/-- The **full-rank locus** of `h`, consisting of points `x` where `{∇ h^l(x) | l : Fin m}` is
linearly independent. -/
def fullRankLocus (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + m))) :=
  {x | LinearIndependent ℝ (fun l ↦ gradient (fun y ↦ h y l) x)}

/-- Definitional unfolding of `fullRankLocus`. -/
theorem fullRankLocus_def (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ) :
    fullRankLocus h = {x | LinearIndependent ℝ (fun l ↦ gradient (fun y ↦ h y l) x)} := by
  rfl

@[simp, grind =]
theorem mem_fullRankLocus_iff {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + m))} :
    x ∈ fullRankLocus h ↔ LinearIndependent ℝ (fun l ↦ gradient (fun y ↦ h y l) x) := by
  rfl

/-- A point lies in `fullRankLocus h` if and only if the Gram determinant `det (gramMatrix h x)` is
nonzero. -/
theorem mem_fullRankLocus_iff_det_ne_zero {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + m))} :
    x ∈ fullRankLocus h ↔ (gramMatrix h x).det ≠ 0 := by
  rw [mem_fullRankLocus_iff, gramMatrix_eq_gram, Matrix.det_gram_ne_zero_iff_linearIndependent]

/-- At any point in `fullRankLocus h`, `gramMatrix h x` is positive definite. -/
theorem gramMatrix_posDef_of_mem_fullRankLocus
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ fullRankLocus h) : (gramMatrix h x).PosDef := by
  rw [gramMatrix_eq_gram]
  exact Matrix.posDef_gram_of_linearIndependent hx

/-- Each entry of `gramMatrix h` is `C^r` whenever `h` is `C^{r+1}`. -/
theorem contDiff_gramMatrix_of_le {r k : ℕ∞ω}
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hh : ContDiff ℝ k h) (hrk : r + 1 ≤ k)
    (i j : Fin m) :
    ContDiff ℝ r (fun x ↦ gramMatrix h x i j) := by
  simp_rw [gramMatrix_apply]
  exact ((contDiff_component hh i).gradient_right hrk).inner ℝ
    ((contDiff_component hh j).gradient_right hrk)

/-- Each entry of `gramMatrix h` is `C²` whenever `h` is `C³`. -/
theorem contDiff_gramMatrix {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    (hh : ContDiff ℝ 3 h) (i j : Fin m) :
    ContDiff ℝ 2 (fun x ↦ gramMatrix h x i j) :=
  contDiff_gramMatrix_of_le hh (by norm_num) i j

private theorem contDiff_matrix_det_of_entries {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι] {r : ℕ∞ω} {M : E → Matrix ι ι ℝ}
    (hM : ∀ i j, ContDiff ℝ r (fun x ↦ M x i j)) :
    ContDiff ℝ r (fun x ↦ (M x).det) := by
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ hM _ _)

/-- The full-rank locus of a `C^k` constraint map (`1 ≤ k`) is open. -/
theorem isOpen_fullRankLocus {k : ℕ∞ω} {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    (hh : ContDiff ℝ k h) (hk : 1 ≤ k := by norm_num) :
    IsOpen (fullRankLocus h) := by
  have hcont : Continuous (fun x ↦ (gramMatrix h x).det) :=
    (contDiff_matrix_det_of_entries
      (contDiff_gramMatrix_of_le (r := 0) hh (by simpa using hk))).continuous
  have heq : fullRankLocus h = (fun x ↦ (gramMatrix h x).det) ⁻¹' ({0}ᶜ) := by
    ext x
    exact mem_fullRankLocus_iff_det_ne_zero
  rw [heq]
  exact isClosed_singleton.isOpen_compl.preimage hcont

/-- On `fullRankLocus h`, every entry of `(gramMatrix h x)⁻¹` is `C²` when `h` is `C³`. -/
theorem contDiffOn_gramMatrix_inv {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    (hh : ContDiff ℝ 3 h) (i j : Fin m) :
    ContDiffOn ℝ 2 (fun x ↦ (gramMatrix h x)⁻¹ i j) (fullRankLocus h) := by
  have hdet : ContDiff ℝ 2 (fun x ↦ (gramMatrix h x).det) :=
    contDiff_matrix_det_of_entries (contDiff_gramMatrix hh)
  have hadj : ContDiff ℝ 2 (fun x ↦ (gramMatrix h x).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]
    refine contDiff_matrix_det_of_entries fun a b ↦ ?_
    by_cases ha : a = j
    · subst ha
      simpa [Matrix.updateRow_self] using contDiff_const
    · simpa [Matrix.updateRow_ne ha] using contDiff_gramMatrix hh a b
  have hexpr :
      (fun x ↦ (gramMatrix h x)⁻¹ i j) =
        fun x ↦ ((gramMatrix h x).det)⁻¹ * (gramMatrix h x).adjugate i j := by
    ext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hexpr]
  exact (hdet.contDiffOn.inv fun x hx ↦ mem_fullRankLocus_iff_det_ne_zero.1 hx).mul
    hadj.contDiffOn

/-- Standing regularity condition for an embedded manifold `zeroLocus h`: `h` is `C³` globally
and its constraint gradients `{∇ h^l(x) | l : Fin m}` are linearly independent on `zeroLocus h`.
Linear independence is imposed only on `zeroLocus h`, not everywhere on the ambient space. -/
structure IsRegularZeroLocus (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ) : Prop where
  /-- Global `C³` regularity of the constraint map `h`. -/
  contDiff : ContDiff ℝ 3 h
  /-- Linear independence of the constraint gradients at every point of `zeroLocus h`. -/
  linearIndependent : ∀ x ∈ zeroLocus h, LinearIndependent ℝ (fun l ↦ gradient (fun y ↦ h y l) x)

theorem isRegularZeroLocus_iff (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ) :
    IsRegularZeroLocus h ↔
      ContDiff ℝ 3 h ∧
        ∀ x ∈ zeroLocus h, LinearIndependent ℝ (fun l ↦ gradient (fun y ↦ h y l) x) :=
  ⟨fun hr ↦ ⟨hr.contDiff, hr.linearIndependent⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

theorem IsRegularZeroLocus.zeroLocus_subset_fullRankLocus
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hr : IsRegularZeroLocus h) :
    zeroLocus h ⊆ fullRankLocus h :=
  fun x hx ↦ hr.linearIndependent x hx

theorem IsRegularZeroLocus.isClosed_zeroLocus
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hr : IsRegularZeroLocus h) :
    IsClosed (zeroLocus h) :=
  Papers.arxiv_2504_12631.isClosed_zeroLocus hr.contDiff.continuous

theorem IsRegularZeroLocus.isOpen_fullRankLocus
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hr : IsRegularZeroLocus h) :
    IsOpen (fullRankLocus h) :=
  Papers.arxiv_2504_12631.isOpen_fullRankLocus hr.contDiff (by norm_num)

end RegularityAndFullRank

/-! ### 3. Normal space, tangent space, and orthogonal projections -/

section NormalAndTangent

variable {n m : ℕ}

/-- The **normal space** `N_x M` at `x`, spanned by `{∇ h^l(x) | l : Fin m}`. -/
def normalSpace (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + m))) :=
  Submodule.span ℝ (Set.range fun l ↦ gradient (fun y ↦ h y l) x)

/-- Definitional unfolding of `normalSpace`. -/
theorem normalSpace_def (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    normalSpace h x = Submodule.span ℝ (Set.range fun l ↦ gradient (fun y ↦ h y l) x) := by
  rfl

theorem gradient_mem_normalSpace (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (l : Fin m) (x : EuclideanSpace ℝ (Fin (n + m))) :
    gradient (fun y ↦ h y l) x ∈ normalSpace h x :=
  Submodule.subset_span ⟨l, rfl⟩

/-- The **tangent space** `T_x M` at `x`, defined as the orthogonal complement `(normalSpace h x)ᗮ`.
-/
def tangentSpace (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + m))) :=
  (normalSpace h x)ᗮ

/-- Definitional unfolding of `tangentSpace`. -/
theorem tangentSpace_def (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    tangentSpace h x = (normalSpace h x)ᗮ := by
  rfl

@[simp, grind =]
theorem mem_tangentSpace_iff {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x v : EuclideanSpace ℝ (Fin (n + m))} :
    v ∈ tangentSpace h x ↔ ∀ l : Fin m, inner ℝ (gradient (fun y ↦ h y l) x) v = 0 := by
  rw [tangentSpace_def, normalSpace_def, Submodule.mem_orthogonal]
  constructor
  · intro hv l
    exact hv _ (Submodule.subset_span ⟨l, rfl⟩)
  · intro hl u hu
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact hl l
    | zero => exact inner_zero_left v
    | add x₁ x₂ _ _ hx₁ hx₂ => rw [inner_add_left, hx₁, hx₂, add_zero]
    | smul a x₁ _ hx₁ => rw [inner_smul_left, starRingEnd_apply, star_trivial, hx₁, mul_zero]

/-- The orthogonal complement of `tangentSpace h x` equals `normalSpace h x`. -/
theorem tangentSpace_orthogonal_eq_normalSpace
    (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    (tangentSpace h x)ᗮ = normalSpace h x := by
  rw [tangentSpace_def, Submodule.orthogonal_orthogonal]

/-- Orthogonal projection `w ↦ w^⊥` onto `normalSpace h x`. -/
def normalProj (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    EuclideanSpace ℝ (Fin (n + m)) →L[ℝ] EuclideanSpace ℝ (Fin (n + m)) :=
  (normalSpace h x).starProjection

/-- Definitional unfolding of `normalProj`. -/
theorem normalProj_def (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    normalProj h x = (normalSpace h x).starProjection := by
  rfl

/-- Orthogonal projection `w ↦ w^⊤` onto `tangentSpace h x`. -/
def tangentProj (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    EuclideanSpace ℝ (Fin (n + m)) →L[ℝ] EuclideanSpace ℝ (Fin (n + m)) :=
  (tangentSpace h x).starProjection

/-- Definitional unfolding of `tangentProj`. -/
theorem tangentProj_def (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    tangentProj h x = (tangentSpace h x).starProjection := by
  rfl

theorem normalProj_mem (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x w : EuclideanSpace ℝ (Fin (n + m))) :
    normalProj h x w ∈ normalSpace h x :=
  Submodule.starProjection_apply_mem _ _

theorem tangentProj_mem (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x w : EuclideanSpace ℝ (Fin (n + m))) :
    tangentProj h x w ∈ tangentSpace h x :=
  Submodule.starProjection_apply_mem _ _

/-- Orthogonal decomposition `w^⊤ + w^⊥ = w`. -/
theorem tangentProj_add_normalProj (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x w : EuclideanSpace ℝ (Fin (n + m))) :
    tangentProj h x w + normalProj h x w = w := by
  simp only [tangentProj_def, normalProj_def, tangentSpace_def]
  rw [add_comm ((normalSpace h x)ᗮ.starProjection w)]
  exact (normalSpace h x).starProjection_add_starProjection_orthogonal w

/-- Orthogonal decomposition `w^⊥ + w^⊤ = w`. -/
theorem normalProj_add_tangentProj (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x w : EuclideanSpace ℝ (Fin (n + m))) :
    normalProj h x w + tangentProj h x w = w := by
  rw [add_comm (normalProj h x w)]
  exact tangentProj_add_normalProj h x w

theorem tangentProj_eq_sub_normalProj (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x w : EuclideanSpace ℝ (Fin (n + m))) :
    tangentProj h x w = w - normalProj h x w :=
  eq_sub_of_add_eq (tangentProj_add_normalProj h x w)

theorem normalProj_eq_sub_tangentProj (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x w : EuclideanSpace ℝ (Fin (n + m))) :
    normalProj h x w = w - tangentProj h x w :=
  eq_sub_of_add_eq (normalProj_add_tangentProj h x w)

theorem normalProj_of_mem {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x w : EuclideanSpace ℝ (Fin (n + m))} (hw : w ∈ normalSpace h x) :
    normalProj h x w = w :=
  Submodule.starProjection_eq_self_iff.mpr hw

theorem tangentProj_of_mem {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x w : EuclideanSpace ℝ (Fin (n + m))} (hw : w ∈ tangentSpace h x) :
    tangentProj h x w = w :=
  Submodule.starProjection_eq_self_iff.mpr hw

theorem normalProj_eq_zero_of_mem_tangentSpace
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x w : EuclideanSpace ℝ (Fin (n + m))} (hw : w ∈ tangentSpace h x) :
    normalProj h x w = 0 := by
  rw [normalProj_def, Submodule.starProjection_apply_eq_zero_iff]
  exact hw

theorem tangentProj_eq_zero_of_mem_normalSpace
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x w : EuclideanSpace ℝ (Fin (n + m))} (hw : w ∈ normalSpace h x) :
    tangentProj h x w = 0 := by
  rw [tangentProj_def, Submodule.starProjection_apply_eq_zero_iff,
    tangentSpace_orthogonal_eq_normalSpace]
  exact hw

theorem inner_tangentProj_normalProj (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x u v : EuclideanSpace ℝ (Fin (n + m))) :
    inner ℝ (tangentProj h x u) (normalProj h x v) = 0 :=
  Submodule.inner_left_of_mem_orthogonal (normalProj_mem h x v) (tangentProj_mem h x u)

theorem inner_normalProj_tangentProj (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x u v : EuclideanSpace ℝ (Fin (n + m))) :
    inner ℝ (normalProj h x u) (tangentProj h x v) = 0 := by
  rw [real_inner_comm]
  exact inner_tangentProj_normalProj h x v u

theorem inner_normalProj_eq_of_mem_normalSpace
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x w z : EuclideanSpace ℝ (Fin (n + m))} (hz : z ∈ normalSpace h x) :
    inner ℝ (normalProj h x w) z = inner ℝ w z := by
  rw [normalProj_def, Submodule.inner_starProjection_left_eq_right (normalSpace h x),
    Submodule.starProjection_eq_self_iff.mpr hz]

theorem inner_normalProj_gradient (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (l : Fin m) (x w : EuclideanSpace ℝ (Fin (n + m))) :
    inner ℝ (normalProj h x w) (gradient (fun y ↦ h y l) x) =
      inner ℝ w (gradient (fun y ↦ h y l) x) :=
  inner_normalProj_eq_of_mem_normalSpace (gradient_mem_normalSpace h l x)

theorem norm_tangentProj_le (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x w : EuclideanSpace ℝ (Fin (n + m))) :
    ‖tangentProj h x w‖ ≤ ‖w‖ :=
  (tangentSpace h x).norm_starProjection_apply_le w

theorem norm_normalProj_le (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x w : EuclideanSpace ℝ (Fin (n + m))) :
    ‖normalProj h x w‖ ≤ ‖w‖ :=
  (normalSpace h x).norm_starProjection_apply_le w

theorem norm_sq_tangentProj_add_norm_sq_normalProj
    (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x w : EuclideanSpace ℝ (Fin (n + m))) :
    ‖tangentProj h x w‖ ^ 2 + ‖normalProj h x w‖ ^ 2 = ‖w‖ ^ 2 := by
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (tangentProj h x w) (normalProj h x w) (inner_tangentProj_normalProj h x w w)
  rw [tangentProj_add_normalProj] at hpyth
  simpa only [sq] using hpyth.symm

private lemma inner_sum_gramMatrix_inv_mul_gradient
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ fullRankLocus h) (a : Fin m → ℝ) (k : Fin m) :
    inner ℝ (∑ i, ∑ j, ((gramMatrix h x)⁻¹ i j * a j) • gradient (fun y ↦ h y i) x)
        (gradient (fun y ↦ h y k) x) =
      a k := by
  have hdet : IsUnit (gramMatrix h x).det := (mem_fullRankLocus_iff_det_ne_zero.1 hx).isUnit
  have hmul : gramMatrix h x * (gramMatrix h x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (gramMatrix h x) hdet
  simp_rw [sum_inner, real_inner_smul_left]
  rw [Finset.sum_comm]
  calc
    ∑ j, ∑ i, ((gramMatrix h x)⁻¹ i j * a j) *
        inner ℝ (gradient (fun y ↦ h y i) x) (gradient (fun y ↦ h y k) x)
      = ∑ j, a j * ∑ i, gramMatrix h x k i * (gramMatrix h x)⁻¹ i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_comm, ← gramMatrix_apply]
        ring
    _ = ∑ j, a j * (gramMatrix h x * (gramMatrix h x)⁻¹) k j := by
        simp_rw [Matrix.mul_apply]
    _ = ∑ j, a j * (1 : Matrix (Fin m) (Fin m) ℝ) k j := by
        rw [hmul]
    _ = a k := by
        simp [Matrix.one_apply]

/-- Explicit matrix formula `w^⊥ = N_x (N_xᵀ N_x)⁻¹ N_xᵀ w` on `fullRankLocus h`. -/
theorem normalProj_eq_gram_matrix {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + m))} (hx : x ∈ fullRankLocus h)
    (w : EuclideanSpace ℝ (Fin (n + m))) :
    normalProj h x w =
      ∑ i, ∑ j, ((gramMatrix h x)⁻¹ i j * inner ℝ (gradient (fun y ↦ h y j) x) w) •
        gradient (fun y ↦ h y i) x := by
  rw [normalProj_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    exact Submodule.smul_mem _ _ (gradient_mem_normalSpace h i x)
  · intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      rw [inner_sub_left, inner_sum_gramMatrix_inv_mul_gradient hx,
        real_inner_comm w (gradient (fun y ↦ h y k) x), sub_self]
    | zero => exact inner_zero_right _
    | add u₁ u₂ _ _ hu₁ hu₂ => rw [inner_add_right, hu₁, hu₂, add_zero]
    | smul c u₁ _ hu₁ => rw [inner_smul_right, hu₁, mul_zero]

/-- On `fullRankLocus h`, the orthogonal projection `x ↦ normalProj h x` is `C²` as a map into
bounded linear operators when `h` is `C³`. -/
theorem contDiffOn_normalProj {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    (hh : ContDiff ℝ 3 h) :
    ContDiffOn ℝ 2 (normalProj h) (fullRankLocus h) := by
  let P : EuclideanSpace ℝ (Fin (n + m)) →
      EuclideanSpace ℝ (Fin (n + m)) →L[ℝ] EuclideanSpace ℝ (Fin (n + m)) :=
    fun x ↦ ∑ i : Fin m, ∑ j : Fin m,
      (gramMatrix h x)⁻¹ i j •
        ((fderiv ℝ (fun y ↦ h y j) x).smulRight (gradient (fun y ↦ h y i) x))
  have hP : ContDiffOn ℝ 2 P (fullRankLocus h) := by
    refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
    refine (contDiffOn_gramMatrix_inv hh i j).smul ?_
    exact (((contDiff_component hh j).fderiv_right (by norm_num)).contDiffOn).smulRight
      ((contDiff_component hh i).gradient_right (m := 2) (by norm_num)).contDiffOn
  refine hP.congr fun x hx ↦ ?_
  ext w
  simp [P, normalProj_eq_gram_matrix hx w, smul_smul]

/-- On `fullRankLocus h`, the orthogonal projection `x ↦ tangentProj h x` is `C²` as a map into
bounded linear operators when `h` is `C³`. -/
theorem contDiffOn_tangentProj {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    (hh : ContDiff ℝ 3 h) :
    ContDiffOn ℝ 2 (tangentProj h) (fullRankLocus h) := by
  have hP : ContDiffOn ℝ 2
      (fun x ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + m))) - normalProj h x)
      (fullRankLocus h) :=
    contDiffOn_const.sub (contDiffOn_normalProj hh)
  refine hP.congr fun x _ ↦ ?_
  ext w
  simp [tangentProj_eq_sub_normalProj]

/-- In codimension `m = 1`, `normalProj h x w` is the scalar projection onto
`gradient (fun y ↦ h y 0) x`. -/
theorem normalProj_of_one {n : ℕ} {h : EuclideanSpace ℝ (Fin (n + 1)) → Fin 1 → ℝ}
    (x w : EuclideanSpace ℝ (Fin (n + 1))) :
    normalProj h x w =
      (inner ℝ (gradient (fun y ↦ h y 0) x) w / ‖gradient (fun y ↦ h y 0) x‖ ^ 2) •
        gradient (fun y ↦ h y 0) x := by
  by_cases hg0 : gradient (fun y ↦ h y 0) x = 0
  · have hnorm : normalSpace h x = ⊥ := by
      rw [normalSpace_def, eq_bot_iff, Submodule.span_le]
      rintro y ⟨l, rfl⟩
      fin_cases l
      simp [hg0]
    simp [normalProj_def, hnorm, hg0]
  · have hx : x ∈ fullRankLocus h := by
      rw [mem_fullRankLocus_iff, Fintype.linearIndependent_iff]
      intro c hc l
      fin_cases l
      rw [Fin.sum_univ_one] at hc
      exact (smul_eq_zero.1 hc).resolve_right hg0
    rw [normalProj_eq_gram_matrix hx, Fin.sum_univ_one, Fin.sum_univ_one, Matrix.inv_def,
      Matrix.smul_apply, Matrix.det_fin_one, Matrix.adjugate_fin_one, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Ring.inverse_eq_inv', gramMatrix_apply,
      real_inner_self_eq_norm_sq, div_eq_inv_mul]

end NormalAndTangent

/-! ### 4. Second fundamental form and geodesic vector field regularity -/

section SecondFundamentalForm

variable {n m : ℕ}

/-- The **second fundamental form** `Π_x(u, v)` of `zeroLocus h` at `x`, bundled as a continuous
bilinear map `E →L[ℝ] E →L[ℝ] E` via the normal-space coordinate formula
`Π_x(u, v) = - ∑ i, ∑ j, ((G(x)⁻¹)_{ij} D²h^j(x)(u, v)) ∇ h^i(x)`. -/
def secondFundamentalForm (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    EuclideanSpace ℝ (Fin (n + m)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + m)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + m)) :=
  - ∑ i : Fin m, ∑ j : Fin m, (gramMatrix h x)⁻¹ i j •
    (((ContinuousLinearMap.smulRightL ℝ
        (EuclideanSpace ℝ (Fin (n + m)))
        (EuclideanSpace ℝ (Fin (n + m)))).flip (gradient (fun y ↦ h y i) x)).comp
      (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z j) y) x))

/-- Definitional unfolding of `secondFundamentalForm`. -/
theorem secondFundamentalForm_def (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    secondFundamentalForm h x =
      - ∑ i : Fin m, ∑ j : Fin m, (gramMatrix h x)⁻¹ i j •
        (((ContinuousLinearMap.smulRightL ℝ
            (EuclideanSpace ℝ (Fin (n + m)))
            (EuclideanSpace ℝ (Fin (n + m)))).flip (gradient (fun y ↦ h y i) x)).comp
          (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z j) y) x)) := by
  rfl

@[simp, grind =]
theorem secondFundamentalForm_apply (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x u v : EuclideanSpace ℝ (Fin (n + m))) :
    secondFundamentalForm h x u v =
      - ∑ i : Fin m, ∑ j : Fin m,
        ((gramMatrix h x)⁻¹ i j *
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z j) y) x u v) •
        gradient (fun y ↦ h y i) x := by
  simp [secondFundamentalForm_def, smul_smul]

/-- The second fundamental form always takes values in `normalSpace h x`. -/
theorem secondFundamentalForm_mem_normalSpace (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (x u v : EuclideanSpace ℝ (Fin (n + m))) :
    secondFundamentalForm h x u v ∈ normalSpace h x := by
  rw [secondFundamentalForm_apply]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_)
  exact Submodule.smul_mem _ _ (gradient_mem_normalSpace h i x)

/-- The second fundamental form is orthogonal to every vector in `tangentSpace h x`. -/
theorem inner_secondFundamentalForm_tangent {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x u v w : EuclideanSpace ℝ (Fin (n + m))} (hw : w ∈ tangentSpace h x) :
    inner ℝ (secondFundamentalForm h x u v) w = 0 :=
  Submodule.inner_right_of_mem_orthogonal (secondFundamentalForm_mem_normalSpace h x u v) hw

/-- Symmetry `Π_x(u, v) = Π_x(v, u)` when `h` is `C²` at `x`. -/
theorem secondFundamentalForm_symm {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + m))} (hh : ContDiffAt ℝ 2 h x)
    (u v : EuclideanSpace ℝ (Fin (n + m))) :
    secondFundamentalForm h x u v = secondFundamentalForm h x v u := by
  simp only [secondFundamentalForm_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [((contDiffAt_pi.1 hh j).isSymmSndFDerivAt (by simp)).eq u v]

/-- Pairing `Π_x(u, v)` with `∇ h^l(x)` on `fullRankLocus h` recovers `- D²h^l(x)(u, v)`. -/
theorem inner_secondFundamentalForm_gradient
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + m))} (hx : x ∈ fullRankLocus h) (l : Fin m)
    (u v : EuclideanSpace ℝ (Fin (n + m))) :
    inner ℝ (secondFundamentalForm h x u v) (gradient (fun y ↦ h y l) x) =
      - fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z l) y) x u v := by
  rw [secondFundamentalForm_apply, inner_neg_left,
    inner_sum_gramMatrix_inv_mul_gradient hx _ l]

/-- In codimension `m = 1`, `secondFundamentalForm h x u v` simplifies to
`- (D²h⁰(x)(u, v) / ‖∇ h⁰(x)‖²) • ∇ h⁰(x)`. -/
theorem secondFundamentalForm_of_one {n : ℕ}
    {h : EuclideanSpace ℝ (Fin (n + 1)) → Fin 1 → ℝ}
    (x u v : EuclideanSpace ℝ (Fin (n + 1))) :
    secondFundamentalForm h x u v =
      - (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z 0) y) x u v /
          ‖gradient (fun y ↦ h y 0) x‖ ^ 2) • gradient (fun y ↦ h y 0) x := by
  rw [secondFundamentalForm_apply, Fin.sum_univ_one, Fin.sum_univ_one, Matrix.inv_def,
    Matrix.smul_apply, Matrix.det_fin_one, Matrix.adjugate_fin_one, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Ring.inverse_eq_inv', gramMatrix_apply,
    real_inner_self_eq_norm_sq, div_eq_inv_mul, mul_comm, neg_smul]

/-- Uniqueness characterization of `Π_x(u, v)` in `normalSpace h x` on `fullRankLocus h`. -/
theorem eq_secondFundamentalForm_of_mem_normalSpace
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {x u v z : EuclideanSpace ℝ (Fin (n + m))} (hx : x ∈ fullRankLocus h)
    (hz : z ∈ normalSpace h x)
    (hinner : ∀ l : Fin m,
      inner ℝ z (gradient (fun y ↦ h y l) x) =
        - fderiv ℝ (fun y ↦ fderiv ℝ (fun z' ↦ h z' l) y) x u v) :
    z = secondFundamentalForm h x u v := by
  have hdiff_norm : z - secondFundamentalForm h x u v ∈ normalSpace h x :=
    Submodule.sub_mem _ hz (secondFundamentalForm_mem_normalSpace h x u v)
  have hdiff_tan : z - secondFundamentalForm h x u v ∈ tangentSpace h x := by
    rw [mem_tangentSpace_iff]
    intro l
    rw [real_inner_comm, inner_sub_left, hinner l,
      inner_secondFundamentalForm_gradient hx l u v, sub_self]
  have hzero : inner ℝ (z - secondFundamentalForm h x u v)
      (z - secondFundamentalForm h x u v) = 0 :=
    Submodule.inner_right_of_mem_orthogonal hdiff_norm hdiff_tan
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Along a differentiable curve `γ` passing through `x = γ t ∈ fullRankLocus h` with velocity `u`
and a differentiable vector field `V` staying in `tangentSpace h (γ s)` near `t`, the normal
projection of `V'(t)` equals `Π_x(u, V(t))`. -/
theorem secondFundamentalForm_eq_normalProj_alongCurveAt
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {γ V : ℝ → EuclideanSpace ℝ (Fin (n + m))} {t : ℝ}
    {x u dv : EuclideanSpace ℝ (Fin (n + m))}
    (hh : ContDiffAt ℝ 2 h x) (hx : x ∈ fullRankLocus h)
    (hγt : γ t = x) (hγ : HasDerivAt γ u t) (hV : HasDerivAt V dv t)
    (hVtan : ∀ᶠ s in 𝓝 t, V s ∈ tangentSpace h (γ s)) :
    normalProj h x dv = secondFundamentalForm h x u (V t) := by
  refine eq_secondFundamentalForm_of_mem_normalSpace hx (normalProj_mem h x dv) fun l ↦ ?_
  have hg : HasFDerivAt (fun y ↦ gradient (fun y ↦ h y l) y)
      (fderiv ℝ (fun y ↦ gradient (fun y ↦ h y l) y) x) x :=
    (((contDiffAt_pi.1 hh l).gradient_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).hasFDerivAt
  have hgγ : HasDerivAt (fun s ↦ gradient (fun y ↦ h y l) (γ s))
      (fderiv ℝ (fun y ↦ gradient (fun y ↦ h y l) y) x u) t := by
    have hg' : HasFDerivAt (fun y ↦ gradient (fun y ↦ h y l) y)
        (fderiv ℝ (fun y ↦ gradient (fun y ↦ h y l) y) x) (γ t) := by
      rw [hγt]
      exact hg
    exact hg'.comp_hasDerivAt t hγ
  have hinner_deriv := hgγ.inner ℝ hV
  rw [hγt] at hinner_deriv
  have hev_zero : (fun s ↦ inner ℝ (gradient (fun y ↦ h y l) (γ s)) (V s)) =ᶠ[𝓝 t] 0 :=
    hVtan.mono fun s hs ↦ (mem_tangentSpace_iff.1 hs) l
  have hzero_deriv :=
    hinner_deriv.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev_zero)
  rw [inner_fderiv_gradient_eq_fderiv_fderiv] at hzero_deriv
  linarith [real_inner_comm (gradient (fun y ↦ h y l) x) dv, inner_normalProj_gradient h l x dv]

/-- Specialization of `secondFundamentalForm_eq_normalProj_alongCurveAt` at `t = 0`. -/
theorem secondFundamentalForm_eq_normalProj_alongCurve
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {γ V : ℝ → EuclideanSpace ℝ (Fin (n + m))}
    {x u dv : EuclideanSpace ℝ (Fin (n + m))}
    (hh : ContDiffAt ℝ 2 h x) (hx : x ∈ fullRankLocus h)
    (hγ0 : γ 0 = x) (hγ : HasDerivAt γ u 0) (hV : HasDerivAt V dv 0)
    (hVtan : ∀ᶠ t in 𝓝 0, V t ∈ tangentSpace h (γ t)) :
    normalProj h x dv = secondFundamentalForm h x u (V 0) :=
  secondFundamentalForm_eq_normalProj_alongCurveAt hh hx hγ0 hγ hV hVtan

/-- Differentiating a tangent vector field `V` along a curve `γ` in `zeroLocus h` passing through
`x = γ 0` with velocity `u`: the normal projection of `Df(V)(x)(u)` equals `Π_x(u, V(x))`. -/
theorem secondFundamentalForm_eq_normalProj_fderiv_alongCurve
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    {V : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))}
    {x u : EuclideanSpace ℝ (Fin (n + m))}
    (hh : ContDiffAt ℝ 2 h x) (hx : x ∈ fullRankLocus h)
    (hV : DifferentiableAt ℝ V x)
    (hVtan : ∀ y ∈ zeroLocus h, V y ∈ tangentSpace h y)
    (hγ0 : γ 0 = x) (hγ : HasDerivAt γ u 0)
    (hγM : ∀ᶠ t in 𝓝 0, γ t ∈ zeroLocus h) :
    normalProj h x (fderiv ℝ V x u) = secondFundamentalForm h x u (V x) := by
  have hVγ : HasDerivAt (V ∘ γ) (fderiv ℝ V x u) 0 := by
    have hVx : HasFDerivAt V (fderiv ℝ V x) (γ 0) := hγ0 ▸ hV.hasFDerivAt
    exact hVx.comp_hasDerivAt 0 hγ
  have htan : ∀ᶠ t in 𝓝 0, (V ∘ γ) t ∈ tangentSpace h (γ t) :=
    hγM.mono fun t ht ↦ hVtan (γ t) ht
  simpa [Function.comp_apply, hγ0] using
    secondFundamentalForm_eq_normalProj_alongCurve hh hx hγ0 hγ hVγ htan

/-- On `fullRankLocus h`, the bilinear second fundamental form `x ↦ secondFundamentalForm h x` is
`C¹` when `h` is `C³`. -/
theorem contDiffOn_secondFundamentalForm_bilin
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hh : ContDiff ℝ 3 h) :
    ContDiffOn ℝ 1 (secondFundamentalForm h) (fullRankLocus h) := by
  refine ContDiffOn.neg ?_
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
  refine ((contDiffOn_gramMatrix_inv hh i j).of_le (by norm_num)).smul ?_
  have hflip :
      ContDiffOn ℝ 1
        (fun x ↦ (ContinuousLinearMap.smulRightL ℝ
          (EuclideanSpace ℝ (Fin (n + m)))
          (EuclideanSpace ℝ (Fin (n + m)))).flip (gradient (fun y ↦ h y i) x))
        (fullRankLocus h) :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (n + m)))
      (EuclideanSpace ℝ (Fin (n + m)))).flip.contDiff.comp_contDiffOn
      ((contDiff_component hh i).gradient_right (m := 1) (by norm_num)).contDiffOn
  have hD2 :
      ContDiffOn ℝ 1
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z j) y) x)
        (fullRankLocus h) :=
    (((contDiff_component hh j).fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).contDiffOn
  exact hflip.clm_comp hD2

/-- Under `IsRegularZeroLocus h` (or `ContDiff ℝ 3 h`), the quadratic second fundamental form
`(x, v) ↦ Π_x(v, v)` is `C¹` on `(fullRankLocus h) ×ˢ Set.univ`. -/
theorem contDiffOn_secondFundamentalForm
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hh : ContDiff ℝ 3 h) :
    ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) ↦
        secondFundamentalForm h p.1 p.2 p.2)
      (fullRankLocus h ×ˢ Set.univ) := by
  have h1 :
      ContDiffOn ℝ 1
        (fun p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) ↦
          secondFundamentalForm h p.1)
        (fullRankLocus h ×ˢ Set.univ) :=
    (contDiffOn_secondFundamentalForm_bilin hh).comp contDiffOn_fst fun _ hp ↦ hp.1
  exact (h1.clm_apply contDiffOn_snd).clm_apply contDiffOn_snd

/-- Under `IsRegularZeroLocus h`, `(x, v) ↦ Π_x(v, v)` is `C¹` on `(fullRankLocus h) ×ˢ Set.univ`.
-/
theorem IsRegularZeroLocus.contDiffOn_secondFundamentalForm
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hr : IsRegularZeroLocus h) :
    ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) ↦
        secondFundamentalForm h p.1 p.2 p.2)
      (fullRankLocus h ×ˢ Set.univ) :=
  Papers.arxiv_2504_12631.contDiffOn_secondFundamentalForm hr.contDiff

/-- The geodesic first-order ODE vector field `(x, v) ↦ (v, Π_x(v, v))` is `C¹` at any point
`(x, v)` with `x ∈ fullRankLocus h` when `h` is `C³`. -/
theorem contDiffAt_geodesicRHS {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    (hh : ContDiff ℝ 3 h) {x v : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ fullRankLocus h) :
    ContDiffAt ℝ 1
      (fun p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) ↦
        (p.2, secondFundamentalForm h p.1 p.2 p.2))
      (x, v) := by
  have hopen :
      IsOpen ((fullRankLocus h) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin (n + m))))) :=
    (isOpen_fullRankLocus hh (by norm_num)).prod isOpen_univ
  exact (contDiffOn_snd.prodMk (contDiffOn_secondFundamentalForm hh)).contDiffAt
    (hopen.mem_nhds ⟨hx, Set.mem_univ v⟩)

/-- Under `IsRegularZeroLocus h`, the geodesic ODE vector field `(x, v) ↦ (v, Π_x(v, v))` is `C¹`
at `(x, v)` whenever `x ∈ fullRankLocus h`. -/
theorem IsRegularZeroLocus.contDiffAt_geodesicRHS
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hr : IsRegularZeroLocus h)
    {x v : EuclideanSpace ℝ (Fin (n + m))} (hx : x ∈ fullRankLocus h) :
    ContDiffAt ℝ 1
      (fun p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) ↦
        (p.2, secondFundamentalForm h p.1 p.2 p.2))
      (x, v) :=
  Papers.arxiv_2504_12631.contDiffAt_geodesicRHS hr.contDiff hx

end SecondFundamentalForm

/-! ### 5. Uniform gradient lower bound, normal coercivity, and higher-derivative bounds -/

section Assumptions

variable {n m : ℕ}

/-- Componentwise uniform lower bound on the constraint gradients along `zeroLocus h`:
`0 < L₁` and `L₁ ≤ ‖∇ h^l(x)‖` for all `x ∈ zeroLocus h` and `l : Fin m`. -/
def HasGradLowerBound (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ) (L₁ : ℝ) : Prop :=
  0 < L₁ ∧ ∀ x ∈ zeroLocus h, ∀ l : Fin m, L₁ ≤ ‖gradient (fun y ↦ h y l) x‖

theorem hasGradLowerBound_iff (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ) (L₁ : ℝ) :
    HasGradLowerBound h L₁ ↔
      0 < L₁ ∧ ∀ x ∈ zeroLocus h, ∀ l : Fin m, L₁ ≤ ‖gradient (fun y ↦ h y l) x‖ := by
  rfl

/-- Singular-value (normal) coercivity of the constraint Jacobian along `zeroLocus h`:
`0 < L₁` and `L₁ * ‖c‖ ≤ ‖∑ l, c l • ∇ h^l(x)‖` for all `x ∈ zeroLocus h` and
`c : EuclideanSpace ℝ (Fin m)`. -/
def HasNormalCoercivity (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ) (L₁ : ℝ) : Prop :=
  0 < L₁ ∧ ∀ x ∈ zeroLocus h, ∀ c : EuclideanSpace ℝ (Fin m),
    L₁ * ‖c‖ ≤ ‖∑ l : Fin m, c l • gradient (fun y ↦ h y l) x‖

theorem hasNormalCoercivity_iff (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ) (L₁ : ℝ) :
    HasNormalCoercivity h L₁ ↔
      0 < L₁ ∧ ∀ x ∈ zeroLocus h, ∀ c : EuclideanSpace ℝ (Fin m),
        L₁ * ‖c‖ ≤ ‖∑ l : Fin m, c l • gradient (fun y ↦ h y l) x‖ := by
  rfl

/-- Characterization of `HasNormalCoercivity` in terms of coordinate vectors `c : Fin m → ℝ`. -/
theorem hasNormalCoercivity_iff_finFun (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (L₁ : ℝ) :
    HasNormalCoercivity h L₁ ↔
      0 < L₁ ∧ ∀ x ∈ zeroLocus h, ∀ c : Fin m → ℝ,
        L₁ * Real.sqrt (∑ l : Fin m, c l ^ 2) ≤
          ‖∑ l : Fin m, c l • gradient (fun y ↦ h y l) x‖ := by
  constructor
  · rintro ⟨hL₁, hc⟩
    refine ⟨hL₁, fun x hx c ↦ ?_⟩
    let c' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 c
    have hnorm : ‖c'‖ = Real.sqrt (∑ l : Fin m, c l ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [c', Real.norm_eq_abs, sq_abs]
    rw [← hnorm]
    exact hc x hx c'
  · rintro ⟨hL₁, hc⟩
    refine ⟨hL₁, fun x hx c ↦ ?_⟩
    have hnorm : ‖c‖ = Real.sqrt (∑ l : Fin m, c l ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    exact hc x hx c

/-- In codimension `m = 1`, componentwise gradient lower bound implies normal coercivity with the
same constant `L₁`. -/
theorem HasGradLowerBound.hasNormalCoercivity_of_one {n : ℕ}
    {h : EuclideanSpace ℝ (Fin (n + 1)) → Fin 1 → ℝ} {L₁ : ℝ}
    (hg : HasGradLowerBound h L₁) :
    HasNormalCoercivity h L₁ := by
  refine ⟨hg.1, fun x hx c ↦ ?_⟩
  have hnorm : ‖c‖ = |c 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  rw [Fin.sum_univ_one, norm_smul, Real.norm_eq_abs, hnorm, mul_comm L₁ |c 0|]
  exact mul_le_mul_of_nonneg_left (hg.2 x hx 0) (abs_nonneg (c 0))

/-- Global `C³` regularity together with `HasNormalCoercivity` implies `IsRegularZeroLocus`. -/
theorem IsRegularZeroLocus.of_hasNormalCoercivity
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {L₁ : ℝ}
    (hh : ContDiff ℝ 3 h) (hc : HasNormalCoercivity h L₁) :
    IsRegularZeroLocus h := by
  refine ⟨hh, fun x hx ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hsum l
  let c' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 c
  have hcoerc := hc.2 x hx c'
  have hsum' : ∑ i : Fin m, c' i • gradient (fun y ↦ h y i) x = 0 := hsum
  rw [hsum', norm_zero] at hcoerc
  have hzero_norm : ‖c'‖ = 0 := by nlinarith [hc.1, norm_nonneg c']
  have hc' : c' = 0 := norm_eq_zero.1 hzero_norm
  exact congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v l) hc'

/-- Under `HasNormalCoercivity h L₁`, every normal vector `z ∈ normalSpace h x` at
`x ∈ zeroLocus h` satisfies `L₁² ‖z‖² ≤ ∑ l, ⟪z, ∇ h^l(x)⟫²`. -/
theorem HasNormalCoercivity.norm_sq_le_sum_inner_sq
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {L₁ : ℝ}
    (hc : HasNormalCoercivity h L₁) {x z : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ zeroLocus h) (hz : z ∈ normalSpace h x) :
    L₁ ^ 2 * ‖z‖ ^ 2 ≤ ∑ l : Fin m, inner ℝ z (gradient (fun y ↦ h y l) x) ^ 2 := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
    let c' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 c
    have hcoerc : L₁ * ‖c'‖ ≤ ‖∑ l : Fin m, c l • gradient (fun y ↦ h y l) x‖ := hc.2 x hx c'
    have hc'sq : ‖c'‖ ^ 2 = ∑ l : Fin m, c l ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    have hLcsq :
        L₁ ^ 2 * ∑ l : Fin m, c l ^ 2 ≤ ‖∑ l : Fin m, c l • gradient (fun y ↦ h y l) x‖ ^ 2 := by
      rw [← hc'sq, ← mul_pow]
      exact (sq_le_sq₀ (mul_nonneg hc.1.le (norm_nonneg c')) (norm_nonneg _)).2 hcoerc
    have hnorm_inner :
        ‖∑ l : Fin m, c l • gradient (fun y ↦ h y l) x‖ ^ 2 =
          ∑ l : Fin m, c l * inner ℝ (∑ i : Fin m, c i • gradient (fun y ↦ h y i) x)
            (gradient (fun y ↦ h y l) x) := by
      rw [← real_inner_self_eq_norm_sq, inner_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [real_inner_smul_right]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) c
      (fun l ↦ inner ℝ (∑ i : Fin m, c i • gradient (fun y ↦ h y i) x) (gradient (fun y ↦ h y l) x))
    rw [← hnorm_inner] at hcs
    have hpos : 0 < ‖∑ l : Fin m, c l • gradient (fun y ↦ h y l) x‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 hz0)
    have hmul :
        L₁ ^ 2 * (‖∑ l : Fin m, c l • gradient (fun y ↦ h y l) x‖ ^ 2) ^ 2 ≤
          ‖∑ l : Fin m, c l • gradient (fun y ↦ h y l) x‖ ^ 2 *
            ∑ l : Fin m, inner ℝ (∑ i : Fin m, c i • gradient (fun y ↦ h y i) x)
              (gradient (fun y ↦ h y l) x) ^ 2 := by
      calc
        L₁ ^ 2 * (‖∑ l : Fin m, c l • gradient (fun y ↦ h y l) x‖ ^ 2) ^ 2
          ≤ L₁ ^ 2 * ((∑ l : Fin m, c l ^ 2) *
              ∑ l : Fin m, inner ℝ (∑ i : Fin m, c i • gradient (fun y ↦ h y i) x)
                (gradient (fun y ↦ h y l) x) ^ 2) := by
            gcongr
        _ = (L₁ ^ 2 * ∑ l : Fin m, c l ^ 2) *
              ∑ l : Fin m, inner ℝ (∑ i : Fin m, c i • gradient (fun y ↦ h y i) x)
                (gradient (fun y ↦ h y l) x) ^ 2 := by
            ring
        _ ≤ ‖∑ l : Fin m, c l • gradient (fun y ↦ h y l) x‖ ^ 2 *
              ∑ l : Fin m, inner ℝ (∑ i : Fin m, c i • gradient (fun y ↦ h y i) x)
                (gradient (fun y ↦ h y l) x) ^ 2 := by
            gcongr
    have hmul' :
        ‖∑ l : Fin m, c l • gradient (fun y ↦ h y l) x‖ ^ 2 *
            (L₁ ^ 2 * ‖∑ l : Fin m, c l • gradient (fun y ↦ h y l) x‖ ^ 2) ≤
          ‖∑ l : Fin m, c l • gradient (fun y ↦ h y l) x‖ ^ 2 *
            ∑ l : Fin m, inner ℝ (∑ i : Fin m, c i • gradient (fun y ↦ h y i) x)
              (gradient (fun y ↦ h y l) x) ^ 2 := by
      linarith [hmul]
    exact le_of_mul_le_mul_left hmul' hpos

/-- Under `HasNormalCoercivity h L₁`, every normal vector `z ∈ normalSpace h x` at
`x ∈ zeroLocus h` satisfies `‖z‖ ≤ √(∑ l, ⟪z, ∇ h^l(x)⟫²) / L₁`. -/
theorem HasNormalCoercivity.norm_le_sqrt_sum_inner_sq
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {L₁ : ℝ}
    (hc : HasNormalCoercivity h L₁) {x z : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ zeroLocus h) (hz : z ∈ normalSpace h x) :
    ‖z‖ ≤ Real.sqrt (∑ l : Fin m, inner ℝ z (gradient (fun y ↦ h y l) x) ^ 2) / L₁ := by
  rw [le_div_iff₀ hc.1, mul_comm]
  have hsq : (L₁ * ‖z‖) ^ 2 ≤ ∑ l : Fin m, inner ℝ z (gradient (fun y ↦ h y l) x) ^ 2 := by
    rw [mul_pow]
    exact hc.norm_sq_le_sum_inner_sq hx hz
  simpa [Real.sqrt_sq (mul_nonneg hc.1.le (norm_nonneg z))] using Real.sqrt_le_sqrt hsq

/-- Second- and third-order uniform derivative bounds on `zeroLocus h`:
`0 < L₂`, `0 < L₃`, `|D²h^l(x)(w, w')| ≤ L₂ ‖w‖ ‖w'‖`, and `|D³h^l(x)(w, w, w)| ≤ L₃ ‖w‖³`. -/
def HasHigherDerivBounds (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (L₂ L₃ : ℝ) : Prop :=
  0 < L₂ ∧ 0 < L₃ ∧
    (∀ x ∈ zeroLocus h, ∀ l : Fin m, ∀ w w' : EuclideanSpace ℝ (Fin (n + m)),
      |fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z l) y) x w w'| ≤ L₂ * ‖w‖ * ‖w'‖) ∧
    (∀ x ∈ zeroLocus h, ∀ l : Fin m, ∀ w : EuclideanSpace ℝ (Fin (n + m)),
      |iteratedFDeriv ℝ 3 (fun z ↦ h z l) x ![w, w, w]| ≤ L₃ * ‖w‖ ^ 3)

theorem hasHigherDerivBounds_iff (h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ)
    (L₂ L₃ : ℝ) :
    HasHigherDerivBounds h L₂ L₃ ↔
      0 < L₂ ∧ 0 < L₃ ∧
        (∀ x ∈ zeroLocus h, ∀ l : Fin m, ∀ w w' : EuclideanSpace ℝ (Fin (n + m)),
          |fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z l) y) x w w'| ≤ L₂ * ‖w‖ * ‖w'‖) ∧
        (∀ x ∈ zeroLocus h, ∀ l : Fin m, ∀ w : EuclideanSpace ℝ (Fin (n + m)),
          |iteratedFDeriv ℝ 3 (fun z ↦ h z l) x ![w, w, w]| ≤ L₃ * ‖w‖ ^ 3) := by
  rfl

end Assumptions

end Papers.arxiv_2504_12631
