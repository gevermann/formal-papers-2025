module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiotis Rousseas, Haejoon Lee, Dimos V.
   Dimarogonas, Dimitra Panagou, "Feasibility Analysis and Constraint Selection in
   Optimization-Based Controllers", arXiv:2505.05502v2, https://arxiv.org/abs/2505.05502v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05502.Defs
public import Papers.arxiv_2505_05502.FeasibilityLP
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Optimization.IntegerProgramming.Basic
import TauCeti.Geometry.Convex.Cone.Face.Generation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Simplicial Cone Structure and Singular-Value Boundary Distance Bounds (`arXiv:2505.05502`)

Formalizes Section 3.1b of Panagiotis Rousseas, Haejoon Lee, Dimos V. Dimarogonas, and Dimitra
Panagou, *Feasibility Analysis and Constraint Selection in Optimization-Based Controllers*,
`arXiv:2505.05502` (`main.tex`, lines 439–566).

## Main declarations

- `Papers.«arxiv-2505.05502».polarConeNPointedCone`,
  `Papers.«arxiv-2505.05502».coe_polarConeNPointedCone`: the polar cone $\mathcal{N}_C$
  (`polarConeN` from `Papers.«arxiv-2505.05502».FeasibilityLP`) realized as the finitely generated
  cone spanned by the negated rows of $N_A$, shown to have nonempty interior when $N_A$ has full
  column rank, and to be salient with a finite generating set of extreme-ray generators under
  Slater's condition.
- `Papers.«arxiv-2505.05502».simplicialConeOfCols`,
  `Papers.«arxiv-2505.05502».IsMinimalSimplicialRep`,
  `Papers.«arxiv-2505.05502».isMinimalSimplicialRep_of_interior_cell`: nonsingular simplicial cones
  $C_I = \{G_I \lambda \mid \lambda \ge 0\}$, their interior and topological boundary, and the
  repaired minimal simplicial representation theorem on an interior distance-realizing cell.
- `Papers.«arxiv-2505.05502».euclidOp`, `Papers.«arxiv-2505.05502».minSingularValue`,
  `Papers.«arxiv-2505.05502».maxColNorm`, `Papers.«arxiv-2505.05502».nuMin`,
  `Papers.«arxiv-2505.05502».dist_polarCone_bounds_of_minimalSimplicialRep`,
  `Papers.«arxiv-2505.05502».unique_feasible_simplicialLP`: singular-value lower bound and
  column-norm upper bound on $\mathrm{dist}(B_A, \partial \mathcal{N}_C)$ via the smallest
  nonnegative simplicial coefficient, together with uniqueness of the reduced simplicial LP point.

## Source correspondence

- `\label{prop:min-simplicial}` (part 1): `polarConeNPointedCone`, `coe_polarConeNPointedCone`,
  `fg_polarConeN`, `nonempty_interior_polarConeN`, `salient_polarConeN_of_exists_strict_null`,
  `exists_finset_extremeRayGens_polarConeN`.
- `\label{prop:min-simplicial}` (parts 2–3, repaired): `simplicialConeOfCols`,
  `interior_simplicialConeOfCols`, `frontier_simplicialConeOfCols`, `IsMinimalSimplicialRep`,
  `isMinimalSimplicialRep_of_interior_cell`.
- `\label{thm:dist-coeff-simplicial}`, `\label{eq:polar_cone_B:simplicial}`:
  `euclidOp`, `minSingularValue`, `minSingularValue_mul_norm_le`, `maxColNorm`, `nuMin`,
  `dist_polarCone_bounds_of_minimalSimplicialRep`, `unique_feasible_simplicialLP`,
  `isLeast_simplicialLP`.

## Formalization notes

- Proposition 4 (`\label{prop:min-simplicial}`) omits full column rank of $N_A$ and strict
  feasibility of $\mathcal{N}$, which are required for full-dimensionality and salience of
  $\mathcal{N}_C$, and its proof assumes every triangulation cell $C_{I^\ell}$ satisfies
  $\partial C_{I^\ell} \subseteq \partial \mathcal{N}_C \cup \{0\}$ and contains $B_A$ in its
  interior while attaining $\mathrm{dist}(B_A, \partial \mathcal{N}_C)$;
  `isMinimalSimplicialRep_of_interior_cell` states the repaired sufficient hypotheses explicitly.
- In the proof of Theorem 2 (`\label{thm:dist-coeff-simplicial}`), the paper defines
  $\widehat{\nu} = \nu^\star - \nu_{\min}\mathbf{1}_k$ instead of zeroing only coordinate $j^\star$;
  `dist_polarCone_bounds_of_minimalSimplicialRep` proves the stated upper bound using
  `Function.update lam_I jStar 0`.
-/

public section

namespace Papers.arxiv_2505_05502

open scoped Matrix RealInnerProductSpace

/-! ### 1. Polar cone structure, full-dimensionality, salience, and extreme rays -/

section PolarCone

variable {c k : ℕ}

/-- The polar cone $\mathcal{N}_C$ realized as the `PointedCone` generated by the negated rows
$-(N_A)_i$ of $N_A$. -/
def polarConeNPointedCone (N_A : Matrix (Fin c) (Fin k) ℝ) : PointedCone ℝ (Fin k → ℝ) :=
  PointedCone.hull ℝ (Set.range fun i : Fin c ↦ -(N_A i))

/-- Definitional unfolding of `polarConeNPointedCone`. -/
theorem polarConeNPointedCone_def (N_A : Matrix (Fin c) (Fin k) ℝ) :
    polarConeNPointedCone N_A = PointedCone.hull ℝ (Set.range fun i : Fin c ↦ -(N_A i)) := by
  rfl

/-- By the homogeneous Farkas lemma, the pointed cone generated by the negated rows of $N_A$ has
underlying set equal to `polarConeN N_A`. -/
@[simp, norm_cast]
theorem coe_polarConeNPointedCone (N_A : Matrix (Fin c) (Fin k) ℝ) :
    (polarConeNPointedCone N_A : Set (Fin k → ℝ)) = polarConeN N_A := by
  ext nu
  rw [SetLike.mem_coe, mem_polarConeN_iff]
  change nu ∈ PointedCone.hull ℝ (Set.range fun i : Fin c ↦ -(N_A i)) ↔
    ∀ mu ∈ lpNullSet N_A, nu ⬝ᵥ mu ≤ 0
  constructor
  · intro hnu mu hmu
    rw [mem_lpNullSet_iff] at hmu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hnu
    · rintro y ⟨i, rfl⟩
      have hi : 0 ≤ N_A i ⬝ᵥ mu := by simpa [Matrix.mulVec] using hmu i
      simpa [neg_dotProduct] using neg_nonpos.mpr hi
    · simp
    · intro x y _ _ hx hy
      rw [add_dotProduct]
      exact add_nonpos hx hy
    · intro t x _ hx
      change ((t : ℝ) • x) ⬝ᵥ mu ≤ 0
      rw [smul_dotProduct, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos t.2 hx
  · intro hnu
    have hneg : ∀ mu : Fin k → ℝ, (-N_A) *ᵥ mu ≤ 0 → nu ⬝ᵥ mu ≤ 0 := by
      intro mu hmu
      apply hnu mu
      rw [mem_lpNullSet_iff]
      intro i
      have hi : -((N_A *ᵥ mu) i) ≤ 0 := by
        simpa [Matrix.neg_mulVec] using hmu i
      exact neg_nonpos.mp hi
    obtain ⟨u, hu, hu_eq⟩ := (Matrix.farkas_homogeneous (-N_A) nu).mpr hneg
    have hsum : ∑ i : Fin c, u i • (-(N_A i)) = nu := by
      rw [← hu_eq]
      ext j
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [← hsum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    exact (PointedCone.hull ℝ (Set.range fun i : Fin c ↦ -(N_A i))).smul_mem (hu i)
      (PointedCone.subset_hull ⟨i, rfl⟩)

/-- Membership in `polarConeNPointedCone N_A` coincides with `polarConeN N_A`. -/
@[simp, grind =]
theorem mem_polarConeNPointedCone_iff {N_A : Matrix (Fin c) (Fin k) ℝ} {nu : Fin k → ℝ} :
    nu ∈ polarConeNPointedCone N_A ↔ nu ∈ polarConeN N_A := by
  rw [← SetLike.mem_coe, coe_polarConeNPointedCone]

/-- The zero vector belongs to `polarConeN N_A`. -/
theorem zero_mem_polarConeN (N_A : Matrix (Fin c) (Fin k) ℝ) :
    (0 : Fin k → ℝ) ∈ polarConeN N_A := by
  rw [← mem_polarConeNPointedCone_iff]
  exact (polarConeNPointedCone N_A).zero_mem

/-- `polarConeNPointedCone N_A` is finitely generated. -/
theorem fg_polarConeN (N_A : Matrix (Fin c) (Fin k) ℝ) : (polarConeNPointedCone N_A).FG := by
  classical
  refine ⟨Finset.univ.image fun i : Fin c ↦ -(N_A i), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rfl

/-- If $N_A$ has injective `mulVec` (full column rank), then `N_Aᵀ * N_A` is surjective. -/
private lemma surjective_transpose_mul_self {N_A : Matrix (Fin c) (Fin k) ℝ}
    (hN : Function.Injective N_A.mulVec) :
    Function.Surjective (N_Aᵀ * N_A).mulVecLin := by
  refine LinearMap.surjective_of_injective ?_
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hdot : (N_A *ᵥ x) ⬝ᵥ (N_A *ᵥ x) = 0 := by
    have hx' : (N_Aᵀ * N_A) *ᵥ x = 0 := hx
    have h0 : x ⬝ᵥ ((N_Aᵀ * N_A) *ᵥ x) = 0 := by rw [hx', dotProduct_zero]
    rwa [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h0
  have hzero : N_A *ᵥ x = 0 := by
    ext i
    have hsq : ∑ j : Fin c, (N_A *ᵥ x) j ^ 2 = 0 := by
      simpa [dotProduct, sq] using hdot
    have hi : (N_A *ᵥ x) i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ((N_A *ᵥ x) j)).mp hsq i
        (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  exact hN (hzero.trans (Matrix.mulVec_zero N_A).symm)

/-- When $N_A$ has full column rank (`Function.Injective N_A.mulVec`), $\mathcal{N}_C$ is
full-dimensional and therefore has nonempty topological interior. -/
theorem nonempty_interior_polarConeN {N_A : Matrix (Fin c) (Fin k) ℝ}
    (hN : Function.Injective N_A.mulVec) : (interior (polarConeN N_A)).Nonempty := by
  have hconv : Convex ℝ (polarConeN N_A) := by
    rw [← coe_polarConeNPointedCone]
    exact (polarConeNPointedCone N_A).convex
  rw [hconv.interior_nonempty_iff_affineSpan_eq_top]
  have hspan_top : Submodule.span ℝ (polarConeN N_A) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨x, hx⟩ := surjective_transpose_mul_self hN v
    have hx' : (N_Aᵀ * N_A) *ᵥ x = v := hx
    let w : Fin c → ℝ := N_A *ᵥ x
    have hv_sum : ∑ i : Fin c, (-w i) • (-(N_A i)) = v := by
      have hw : N_Aᵀ *ᵥ w = v := by
        simpa [w, Matrix.mulVec_mulVec] using hx'
      rw [← hw]
      ext j
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [← hv_sum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (-w i) (Submodule.subset_span ?_)
    rw [← mem_polarConeNPointedCone_iff, polarConeNPointedCone_def]
    exact PointedCone.subset_hull ⟨i, rfl⟩
  have hdir_top : (affineSpan ℝ (polarConeN N_A)).direction = ⊤ := by
    rw [direction_affineSpan, eq_top_iff]
    rw [← hspan_top, Submodule.span_le]
    intro x hx
    simpa using vsub_mem_vectorSpan ℝ hx (zero_mem_polarConeN N_A)
  rw [eq_top_iff]
  intro v _
  have h0 : (0 : Fin k → ℝ) ∈ affineSpan ℝ (polarConeN N_A) :=
    subset_affineSpan ℝ _ (zero_mem_polarConeN N_A)
  have hv_dir : v ∈ (affineSpan ℝ (polarConeN N_A)).direction := by
    rw [hdir_top]
    trivial
  simpa using AffineSubspace.vadd_mem_of_mem_direction hv_dir h0

/-- Under Slater's condition ($\exists \mu,\, N_A \mu > 0$), `polarConeNPointedCone N_A` is
salient (pointed). -/
theorem salient_polarConeN_of_exists_strict_null {N_A : Matrix (Fin c) (Fin k) ℝ}
    (hslater : ∃ mu : Fin k → ℝ, ∀ i, 0 < (N_A *ᵥ mu) i) :
    (polarConeNPointedCone N_A : ConvexCone ℝ (Fin k → ℝ)).Salient := by
  obtain ⟨mu, hmu⟩ := hslater
  intro x hx hxne hnx
  have hx' : x ∈ polarConeN N_A := mem_polarConeNPointedCone_iff.mp hx
  have hnx' : -x ∈ polarConeN N_A := mem_polarConeNPointedCone_iff.mp hnx
  have hmu_null : mu ∈ lpNullSet N_A := by
    rw [mem_lpNullSet_iff]
    exact fun i ↦ (hmu i).le
  have hdot0 : x ⬝ᵥ mu = 0 := by
    have hle : x ⬝ᵥ mu ≤ 0 := mem_polarConeN_iff.mp hx' mu hmu_null
    have hge : 0 ≤ x ⬝ᵥ mu := by
      have hneg : (-x) ⬝ᵥ mu ≤ 0 := mem_polarConeN_iff.mp hnx' mu hmu_null
      simpa [neg_dotProduct] using hneg
    exact le_antisymm hle hge
  let M : ℝ := 1 + ∑ i : Fin c, |(N_A *ᵥ x) i| / (N_A *ᵥ mu) i
  have hM_ge_one : 1 ≤ M := by
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ ?_)
    exact div_nonneg (abs_nonneg _) (hmu i).le
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  let t : ℝ := M⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hM_pos
  have hstep_null : mu + t • x ∈ lpNullSet N_A := by
    rw [mem_lpNullSet_iff]
    intro i
    have hterm_le : |(N_A *ᵥ x) i| / (N_A *ᵥ mu) i ≤ M := by
      have hsum_le : |(N_A *ᵥ x) i| / (N_A *ᵥ mu) i ≤
          ∑ j : Fin c, |(N_A *ᵥ x) j| / (N_A *ᵥ mu) j :=
        Finset.single_le_sum (fun j _ ↦ div_nonneg (abs_nonneg _) (hmu j).le) (Finset.mem_univ i)
      linarith
    have hmul_le : |(N_A *ᵥ x) i| ≤ M * (N_A *ᵥ mu) i :=
      (div_le_iff₀ (hmu i)).mp hterm_le
    have ht_mul_le : t * |(N_A *ᵥ x) i| ≤ (N_A *ᵥ mu) i := by
      calc
        t * |(N_A *ᵥ x) i| ≤ t * (M * (N_A *ᵥ mu) i) := mul_le_mul_of_nonneg_left hmul_le ht_pos.le
        _ = (N_A *ᵥ mu) i := by simp [t, inv_mul_cancel_left₀ hM_pos.ne']
    have hneg_abs : -((N_A *ᵥ x) i) ≤ |(N_A *ᵥ x) i| := neg_le_abs _
    have ht_neg_le : -(t * (N_A *ᵥ x) i) ≤ (N_A *ᵥ mu) i := by
      calc
        -(t * (N_A *ᵥ x) i) = t * -((N_A *ᵥ x) i) := by ring
        _ ≤ t * |(N_A *ᵥ x) i| := mul_le_mul_of_nonneg_left hneg_abs ht_pos.le
        _ ≤ (N_A *ᵥ mu) i := ht_mul_le
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hx_step : x ⬝ᵥ (mu + t • x) ≤ 0 := mem_polarConeN_iff.mp hx' (mu + t • x) hstep_null
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hdot0, zero_add] at hx_step
  have hxx_nonpos : x ⬝ᵥ x ≤ 0 := (mul_nonpos_iff.mp hx_step).elim
    (fun h ↦ h.2) (fun h ↦ absurd ht_pos (not_lt.mpr h.1))
  have hxx_zero : x ⬝ᵥ x = 0 :=
    le_antisymm hxx_nonpos (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (x j))
  apply hxne
  ext j
  have hj : x j * x j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (x i)).mp hxx_zero j
      (Finset.mem_univ j)
  exact mul_self_eq_zero.mp hj

/-- Under Slater's condition, `polarConeNPointedCone N_A` is generated by a finite set of nonzero
vectors each spanning an extreme ray (one-dimensional face) of the cone. -/
theorem exists_finset_extremeRayGens_polarConeN {N_A : Matrix (Fin c) (Fin k) ℝ}
    (hslater : ∃ mu : Fin k → ℝ, ∀ i, 0 < (N_A *ᵥ mu) i) :
    ∃ s : Finset (Fin k → ℝ),
      PointedCone.hull ℝ (s : Set (Fin k → ℝ)) = polarConeNPointedCone N_A ∧
        ∀ g ∈ s, g ≠ 0 ∧ (ℝ ∙₊ g).IsFaceOf (polarConeNPointedCone N_A) :=
  PointedCone.FG.exists_finset_hull_eq_isFaceOf (fg_polarConeN N_A)
    (salient_polarConeN_of_exists_strict_null hslater)

end PolarCone

/-! ### 2. Simplicial cones and repaired minimal simplicial representation -/

section SimplicialCones

variable {c k : ℕ}

/-- The simplicial cone $\{G_I \lambda \mid \lambda \in \mathbb{R}^k_{\ge 0}\}$ generated by the
columns of a square matrix $G_I \in \mathbb{R}^{k \times k}$. -/
def simplicialConeOfCols (G_I : Matrix (Fin k) (Fin k) ℝ) : Set (Fin k → ℝ) :=
  {x | ∃ lam : Fin k → ℝ, (∀ j, 0 ≤ lam j) ∧ G_I *ᵥ lam = x}

/-- Definitional unfolding of `simplicialConeOfCols`. -/
theorem simplicialConeOfCols_def (G_I : Matrix (Fin k) (Fin k) ℝ) :
    simplicialConeOfCols G_I = {x | ∃ lam : Fin k → ℝ, (∀ j, 0 ≤ lam j) ∧ G_I *ᵥ lam = x} := by
  rfl

/-- Membership in `simplicialConeOfCols G_I`. -/
@[simp, grind =]
theorem mem_simplicialConeOfCols_iff {G_I : Matrix (Fin k) (Fin k) ℝ} {x : Fin k → ℝ} :
    x ∈ simplicialConeOfCols G_I ↔ ∃ lam : Fin k → ℝ, (∀ j, 0 ≤ lam j) ∧ G_I *ᵥ lam = x := by
  rfl

private noncomputable def mulVecHomeomorph (G_I : Matrix (Fin k) (Fin k) ℝ)
    (hdet : IsUnit G_I.det) : (Fin k → ℝ) ≃ₜ (Fin k → ℝ) :=
  let e : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    { toLinearMap := G_I.mulVecLin
      invFun := G_I⁻¹.mulVecLin
      left_inv := fun v ↦ by
        simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet]
      right_inv := fun v ↦ by
        simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet] }
  e.toContinuousLinearEquiv.toHomeomorph

private lemma coe_mulVecHomeomorph (G_I : Matrix (Fin k) (Fin k) ℝ) (hdet : IsUnit G_I.det)
    (v : Fin k → ℝ) : mulVecHomeomorph G_I hdet v = G_I *ᵥ v :=
  rfl

private lemma simplicialConeOfCols_eq_image (G_I : Matrix (Fin k) (Fin k) ℝ)
    (hdet : IsUnit G_I.det) :
    simplicialConeOfCols G_I =
      mulVecHomeomorph G_I hdet '' (Set.pi Set.univ fun _ : Fin k ↦ Set.Ici (0 : ℝ)) := by
  ext x
  simp only [mem_simplicialConeOfCols_iff, Set.mem_image, Set.mem_pi, Set.mem_univ,
    Set.mem_Ici, forall_true_left, coe_mulVecHomeomorph]

/-- When $G_I$ is nonsingular, the topological interior of `simplicialConeOfCols G_I` consists of
strictly positive conic combinations of its columns. -/
theorem interior_simplicialConeOfCols {G_I : Matrix (Fin k) (Fin k) ℝ} (hdet : IsUnit G_I.det) :
    interior (simplicialConeOfCols G_I) =
      {x | ∃ lam : Fin k → ℝ, (∀ j, 0 < lam j) ∧ G_I *ᵥ lam = x} := by
  rw [simplicialConeOfCols_eq_image G_I hdet,
    ← (mulVecHomeomorph G_I hdet).image_interior,
    interior_pi_set Set.finite_univ]
  ext x
  simp [coe_mulVecHomeomorph]

/-- When $G_I$ is nonsingular, the topological boundary (`frontier`) of `simplicialConeOfCols G_I`
consists of nonnegative combinations $G_I \lambda$ with at least one vanishing coordinate
$\lambda_j = 0$. -/
theorem frontier_simplicialConeOfCols {G_I : Matrix (Fin k) (Fin k) ℝ} (hdet : IsUnit G_I.det) :
    frontier (simplicialConeOfCols G_I) =
      {x | ∃ lam : Fin k → ℝ, (∀ j, 0 ≤ lam j) ∧ (∃ j, lam j = 0) ∧ G_I *ᵥ lam = x} := by
  let P : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Ici (0 : ℝ)
  have hP_closed : IsClosed P := isClosed_set_pi fun _ _ ↦ isClosed_Ici
  have hP_int : interior P = Set.pi Set.univ fun _ : Fin k ↦ Set.Ioi (0 : ℝ) := by
    rw [interior_pi_set Set.finite_univ]
    simp
  have hP_front : frontier P = {lam : Fin k → ℝ | (∀ j, 0 ≤ lam j) ∧ ∃ j, lam j = 0} := by
    rw [frontier, hP_closed.closure_eq, hP_int]
    ext lam
    dsimp only [P]
    simp only [Set.mem_sdiff, Set.mem_pi, Set.mem_univ, Set.mem_Ici, Set.mem_Ioi,
      forall_true_left, Set.mem_ofPred_eq, not_forall, not_lt]
    constructor
    · rintro ⟨hle, j, hj⟩
      exact ⟨hle, j, le_antisymm hj (hle j)⟩
    · rintro ⟨hle, j, hj⟩
      exact ⟨hle, j, hj.le⟩
  rw [simplicialConeOfCols_eq_image G_I hdet,
    ← (mulVecHomeomorph G_I hdet).image_frontier, hP_front]
  ext x
  simp [coe_mulVecHomeomorph, and_assoc]

/-- A pair `(G_I, lam_I)` is a **minimal simplicial representation** of `B_A` relative to
`polarConeN N_A` if `G_I` is nonsingular, `lam_I` has strictly positive coordinates with
`G_I *ᵥ lam_I = B_A`, and the Euclidean boundary distance from `B_A` to `frontier (polarConeN N_A)`
equals the Euclidean boundary distance from `B_A` to `frontier (simplicialConeOfCols G_I)`. -/
def IsMinimalSimplicialRep (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ)
    (G_I : Matrix (Fin k) (Fin k) ℝ) (lam_I : Fin k → ℝ) : Prop :=
  IsUnit G_I.det ∧ (∀ j, 0 < lam_I j) ∧ G_I *ᵥ lam_I = B_A ∧
    Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (polarConeN N_A)) =
      Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (simplicialConeOfCols G_I))

/-- Definitional unfolding of `IsMinimalSimplicialRep`. -/
theorem isMinimalSimplicialRep_def (N_A : Matrix (Fin c) (Fin k) ℝ) (B_A : Fin k → ℝ)
    (G_I : Matrix (Fin k) (Fin k) ℝ) (lam_I : Fin k → ℝ) :
    IsMinimalSimplicialRep N_A B_A G_I lam_I =
      (IsUnit G_I.det ∧ (∀ j, 0 < lam_I j) ∧ G_I *ᵥ lam_I = B_A ∧
        Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (polarConeN N_A)) =
          Metric.infDist (WithLp.toLp 2 B_A)
            (WithLp.toLp 2 '' frontier (simplicialConeOfCols G_I))) := by
  rfl

/-- Characterization of `IsMinimalSimplicialRep`. -/
@[simp, grind =]
theorem isMinimalSimplicialRep_iff {N_A : Matrix (Fin c) (Fin k) ℝ} {B_A : Fin k → ℝ}
    {G_I : Matrix (Fin k) (Fin k) ℝ} {lam_I : Fin k → ℝ} :
    IsMinimalSimplicialRep N_A B_A G_I lam_I ↔
      IsUnit G_I.det ∧ (∀ j, 0 < lam_I j) ∧ G_I *ᵥ lam_I = B_A ∧
        Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (polarConeN N_A)) =
          Metric.infDist (WithLp.toLp 2 B_A)
            (WithLp.toLp 2 '' frontier (simplicialConeOfCols G_I)) := by
  rfl

/-- Minimal simplicial representation on an interior distance-realizing cell
(`\label{prop:min-simplicial}`): whenever `G_I` is nonsingular,
`simplicialConeOfCols G_I ⊆ polarConeN N_A`, `B_A` lies in the interior of
`simplicialConeOfCols G_I`, and the Euclidean distance from `B_A` to `frontier (polarConeN N_A)`
matches the distance to `frontier (simplicialConeOfCols G_I)`, `B_A` lies in the interior of
`polarConeN N_A` and admits a unique minimal simplicial representation `lam_I > 0`. -/
theorem isMinimalSimplicialRep_of_interior_cell
    {N_A : Matrix (Fin c) (Fin k) ℝ} {B_A : Fin k → ℝ} {G_I : Matrix (Fin k) (Fin k) ℝ}
    (hdet : IsUnit G_I.det) (hsub : simplicialConeOfCols G_I ⊆ polarConeN N_A)
    (hB : B_A ∈ interior (simplicialConeOfCols G_I))
    (hdist : Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (polarConeN N_A)) =
      Metric.infDist (WithLp.toLp 2 B_A)
        (WithLp.toLp 2 '' frontier (simplicialConeOfCols G_I))) :
    B_A ∈ interior (polarConeN N_A) ∧
      ∃! lam_I : Fin k → ℝ, IsMinimalSimplicialRep N_A B_A G_I lam_I := by
  refine ⟨interior_mono hsub hB, ?_⟩
  rw [interior_simplicialConeOfCols hdet] at hB
  rcases hB with ⟨lam_I, hpos, hBA⟩
  refine ⟨lam_I, ⟨hdet, hpos, hBA, hdist⟩, fun nu hnu ↦ ?_⟩
  have hmul : G_I *ᵥ nu = G_I *ᵥ lam_I := hnu.2.2.1.trans hBA.symm
  exact (mulVecHomeomorph G_I hdet).injective hmul

end SimplicialCones

/-! ### 3. Singular-value and column-norm bounds (`\label{thm:dist-coeff-simplicial}`) -/

section DistanceBounds

/-- The linear operator on `EuclideanSpace ℝ (Fin k)` corresponding to left multiplication by
$G_I \in \mathbb{R}^{k \times k}$. -/
def euclidOp {k : ℕ} (G_I : Matrix (Fin k) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap ∘ₗ
    G_I.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toLinearMap

/-- Definitional unfolding of `euclidOp`. -/
theorem euclidOp_def {k : ℕ} (G_I : Matrix (Fin k) (Fin k) ℝ) :
    euclidOp G_I =
      (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap ∘ₗ
        G_I.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toLinearMap := by
  rfl

/-- Evaluation of `euclidOp G_I`. -/
@[simp]
theorem euclidOp_apply {k : ℕ} (G_I : Matrix (Fin k) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    euclidOp G_I x = WithLp.toLp 2 (G_I *ᵥ WithLp.ofLp x) := by
  rfl

/-- The smallest singular value $\sigma_{\min}(G_I)$ of a $k \times k$ real matrix ($k > 0$),
indexed at `k - 1` of the descending singular value sequence of `euclidOp G_I`. -/
noncomputable def minSingularValue {k : ℕ} (hk : 0 < k) (G_I : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  let _ := hk
  (euclidOp G_I).singularValues (k - 1)

/-- Definitional unfolding of `minSingularValue`. -/
theorem minSingularValue_def {k : ℕ} (hk : 0 < k) (G_I : Matrix (Fin k) (Fin k) ℝ) :
    minSingularValue hk G_I = (euclidOp G_I).singularValues (k - 1) := by
  rfl

/-- `minSingularValue` is always nonnegative. -/
theorem minSingularValue_nonneg {k : ℕ} (hk : 0 < k) (G_I : Matrix (Fin k) (Fin k) ℝ) :
    0 ≤ minSingularValue hk G_I :=
  (euclidOp G_I).singularValues_nonneg (k - 1)

/-- Singular-value lower bound $\|G_I w\|_2 \ge \sigma_{\min}(G_I) \|w\|_2$ for all
$w \in \mathbb{R}^k$. -/
theorem minSingularValue_mul_norm_le {k : ℕ} (hk : 0 < k) (G_I : Matrix (Fin k) (Fin k) ℝ)
    (w : Fin k → ℝ) :
    minSingularValue hk G_I * ‖WithLp.toLp 2 w‖ ≤ ‖WithLp.toLp 2 (G_I *ᵥ w)‖ := by
  let T : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) := euclidOp G_I
  let v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 w
  have hv_norm_sq : (minSingularValue hk G_I * ‖v‖) ^ 2 ≤ ‖T v‖ ^ 2 := by
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
    have hS : (LinearMap.adjoint T ∘ₗ T).IsSymmetric := T.isSymmetric_adjoint_comp_self
    set b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) := hS.eigenvectorBasis hn
    have hT_sq : ‖T v‖ ^ 2 = ∑ i : Fin k, T.singularValues i ^ 2 * (b.repr v i) ^ 2 := by
      have hinner : ‖T v‖ ^ 2 = ⟪v, (LinearMap.adjoint T ∘ₗ T) v⟫ := by
        rw [← real_inner_self_eq_norm_sq, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      rw [hinner, ← b.repr.inner_map_map, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heig := hS.eigenvectorBasis_apply_self_apply hn v i
      have hsv : T.singularValues i ^ 2 = hS.eigenvalues hn i := T.sq_singularValues_fin hn i
      change b.repr ((LinearMap.adjoint T ∘ₗ T) v) i * b.repr v i =
        T.singularValues i ^ 2 * (b.repr v i) ^ 2
      dsimp only [b]
      rw [heig, ← hsv]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      ring
    have hv_sq : ‖v‖ ^ 2 = ∑ i : Fin k, (b.repr v i) ^ 2 := by
      rw [← b.repr.norm_map v, EuclideanSpace.real_norm_sq_eq]
    rw [mul_pow, minSingularValue_def, hv_sq, Finset.mul_sum, hT_sq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle_sv : T.singularValues (k - 1) ≤ T.singularValues i :=
      T.singularValues_antitone (Nat.le_pred_of_lt i.isLt)
    have hle_sq : T.singularValues (k - 1) ^ 2 ≤ T.singularValues i ^ 2 :=
      pow_le_pow_left₀ (T.singularValues_nonneg (k - 1)) hle_sv 2
    exact mul_le_mul_of_nonneg_right hle_sq (sq_nonneg (b.repr v i))
  have hT_eq : T v = WithLp.toLp 2 (G_I *ᵥ w) := by simp [T, v]
  rw [← hT_eq]
  exact le_of_sq_le_sq hv_norm_sq (norm_nonneg (T v))

/-- The maximum Euclidean norm $M_I = \max_j \|(G_I)_{\cdot, j}\|_2$ over the columns of
$G_I \in \mathbb{R}^{k \times k}$ ($k > 0$). -/
noncomputable def maxColNorm {k : ℕ} (hk : 0 < k) (G_I : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun j ↦ ‖WithLp.toLp 2 (fun i ↦ G_I i j)‖

/-- Definitional unfolding of `maxColNorm`. -/
theorem maxColNorm_def {k : ℕ} (hk : 0 < k) (G_I : Matrix (Fin k) (Fin k) ℝ) :
    maxColNorm hk G_I =
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun j ↦ ‖WithLp.toLp 2 (fun i ↦ G_I i j)‖ := by
  rfl

/-- Every column Euclidean norm is bounded above by `maxColNorm`. -/
theorem colNorm_le_maxColNorm {k : ℕ} (hk : 0 < k) (G_I : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) :
    ‖WithLp.toLp 2 (fun i ↦ G_I i j)‖ ≤ maxColNorm hk G_I :=
  Finset.le_sup' (fun j ↦ ‖WithLp.toLp 2 (fun i ↦ G_I i j)‖) (Finset.mem_univ j)

/-- The minimum entry $\nu_{\min}(\lambda) = \min_{j} \lambda_j$ of a vector
$\lambda \in \mathbb{R}^k$ ($k > 0$). -/
def nuMin {k : ℕ} (hk : 0 < k) (lam : Fin k → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ lam

/-- Definitional unfolding of `nuMin`. -/
theorem nuMin_def {k : ℕ} (hk : 0 < k) (lam : Fin k → ℝ) :
    nuMin hk lam = Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ lam := by
  rfl

/-- `nuMin` bounds every coordinate from below. -/
theorem nuMin_le {k : ℕ} (hk : 0 < k) (lam : Fin k → ℝ) (j : Fin k) : nuMin hk lam ≤ lam j :=
  Finset.inf'_le lam (Finset.mem_univ j)

/-- `nuMin` is attained at some coordinate $j^\star \in \mathrm{Fin}\; k$. -/
theorem exists_nuMin_eq {k : ℕ} (hk : 0 < k) (lam : Fin k → ℝ) :
    ∃ j : Fin k, lam j = nuMin hk lam := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ lam
  exact ⟨j, hj.symm⟩

/-- `nuMin` is strictly positive whenever all entries of `lam` are strictly positive. -/
theorem nuMin_pos {k : ℕ} (hk : 0 < k) {lam : Fin k → ℝ} (hlam : ∀ j, 0 < lam j) :
    0 < nuMin hk lam := by
  obtain ⟨j, hj⟩ := exists_nuMin_eq hk lam
  exact hj ▸ hlam j

/-- Boundary-distance bounds (`\label{thm:dist-coeff-simplicial}`): for $k > 0$ and any minimal
simplicial representation `(G_I, lam_I)` of `B_A`, the Euclidean distance from `B_A` to
`frontier (polarConeN N_A)` satisfies
$$\sigma_{\min}(G_I)\,\nu_{\min}(\lambda_I) \le \mathrm{dist}(B_A, \partial\mathcal{N}_C)
\le M_I\,\nu_{\min}(\lambda_I).$$ -/
theorem dist_polarCone_bounds_of_minimalSimplicialRep
    {c k : ℕ} {N_A : Matrix (Fin c) (Fin k) ℝ} {B_A : Fin k → ℝ}
    {G_I : Matrix (Fin k) (Fin k) ℝ} {lam_I : Fin k → ℝ}
    (hk : 0 < k) (hrep : IsMinimalSimplicialRep N_A B_A G_I lam_I) :
    minSingularValue hk G_I * nuMin hk lam_I ≤
      Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (polarConeN N_A)) ∧
    Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (polarConeN N_A)) ≤
      maxColNorm hk G_I * nuMin hk lam_I := by
  rcases hrep with ⟨hdet, hpos, hBA, hdist⟩
  rw [hdist]
  have hfront : frontier (simplicialConeOfCols G_I) =
      {x | ∃ lam : Fin k → ℝ, (∀ j, 0 ≤ lam j) ∧ (∃ j, lam j = 0) ∧ G_I *ᵥ lam = x} :=
    frontier_simplicialConeOfCols hdet
  have hne : (WithLp.toLp 2 '' frontier (simplicialConeOfCols G_I)).Nonempty := by
    refine ⟨WithLp.toLp 2 (G_I *ᵥ (0 : Fin k → ℝ)), G_I *ᵥ (0 : Fin k → ℝ), ?_, rfl⟩
    rw [hfront]
    exact ⟨0, fun _ ↦ le_rfl, ⟨⟨0, hk⟩, rfl⟩, rfl⟩
  constructor
  · rw [Metric.le_infDist hne]
    rintro y ⟨z, hz, rfl⟩
    rw [hfront] at hz
    rcases hz with ⟨nu, _, ⟨j₀, hj₀⟩, rfl⟩
    have hdiff : WithLp.toLp 2 B_A - WithLp.toLp 2 (G_I *ᵥ nu) =
        WithLp.toLp 2 (G_I *ᵥ (lam_I - nu)) := by
      rw [← WithLp.toLp_sub, ← hBA, Matrix.mulVec_sub]
    have hnu_min : nuMin hk lam_I ≤ ‖WithLp.toLp 2 (lam_I - nu)‖ := by
      have hsq : nuMin hk lam_I ^ 2 ≤ ‖WithLp.toLp 2 (lam_I - nu)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hcomp : nuMin hk lam_I ^ 2 ≤ ((WithLp.toLp 2 (lam_I - nu)) j₀) ^ 2 := by
          have hj_eq : (WithLp.toLp 2 (lam_I - nu)) j₀ = lam_I j₀ := by
            simp [hj₀]
          rw [hj_eq]
          exact pow_le_pow_left₀ (nuMin_pos hk hpos).le (nuMin_le hk lam_I j₀) 2
        exact hcomp.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    calc
      minSingularValue hk G_I * nuMin hk lam_I
          ≤ minSingularValue hk G_I * ‖WithLp.toLp 2 (lam_I - nu)‖ :=
        mul_le_mul_of_nonneg_left hnu_min (minSingularValue_nonneg hk G_I)
      _ ≤ ‖WithLp.toLp 2 (G_I *ᵥ (lam_I - nu))‖ :=
        minSingularValue_mul_norm_le hk G_I (lam_I - nu)
      _ = dist (WithLp.toLp 2 B_A) (WithLp.toLp 2 (G_I *ᵥ nu)) := by
        rw [dist_eq_norm, hdiff]
  · obtain ⟨jStar, hjStar⟩ := exists_nuMin_eq hk lam_I
    let lamHat : Fin k → ℝ := Function.update lam_I jStar 0
    have hlamHat_front : G_I *ᵥ lamHat ∈ frontier (simplicialConeOfCols G_I) := by
      rw [hfront]
      refine ⟨lamHat, fun j ↦ ?_, ⟨jStar, by simp [lamHat]⟩, rfl⟩
      by_cases hj : j = jStar
      · subst hj; simp [lamHat]
      · simp [lamHat, hj, (hpos j).le]
    have hdiff_single : lam_I - lamHat = Pi.single jStar (nuMin hk lam_I) := by
      ext j
      by_cases hj : j = jStar
      · subst hj; simp [lamHat, hjStar]
      · simp [lamHat, hj]
    have hmul_single : G_I *ᵥ (lam_I - lamHat) =
        nuMin hk lam_I • (fun i ↦ G_I i jStar) := by
      rw [hdiff_single]
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
    have hdist_le : Metric.infDist (WithLp.toLp 2 B_A)
          (WithLp.toLp 2 '' frontier (simplicialConeOfCols G_I)) ≤
        dist (WithLp.toLp 2 B_A) (WithLp.toLp 2 (G_I *ᵥ lamHat)) :=
      Metric.infDist_le_dist_of_mem ⟨G_I *ᵥ lamHat, hlamHat_front, rfl⟩
    have hnorm_eq : dist (WithLp.toLp 2 B_A) (WithLp.toLp 2 (G_I *ᵥ lamHat)) =
        nuMin hk lam_I * ‖WithLp.toLp 2 (fun i ↦ G_I i jStar)‖ := by
      rw [dist_eq_norm, ← WithLp.toLp_sub, ← hBA, ← Matrix.mulVec_sub, hmul_single,
        WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (nuMin_pos hk hpos)]
    calc
      Metric.infDist (WithLp.toLp 2 B_A) (WithLp.toLp 2 '' frontier (simplicialConeOfCols G_I))
          ≤ nuMin hk lam_I * ‖WithLp.toLp 2 (fun i ↦ G_I i jStar)‖ := hnorm_eq ▸ hdist_le
      _ ≤ nuMin hk lam_I * maxColNorm hk G_I :=
        mul_le_mul_of_nonneg_left (colNorm_le_maxColNorm hk G_I jStar) (nuMin_pos hk hpos).le
      _ = maxColNorm hk G_I * nuMin hk lam_I := mul_comm _ _

/-- Uniqueness of the feasible point of the reduced simplicial LP
(`\label{eq:polar_cone_B:simplicial}`): when $G_I$ is nonsingular and $G_I \lambda_I = B_A$ with
$\lambda_I \ge 0$, $\lambda_I$ is the unique feasible point of
$\{G_I \nu = B_A,\; \nu \ge 0\}$. -/
theorem unique_feasible_simplicialLP {k : ℕ} {G_I : Matrix (Fin k) (Fin k) ℝ}
    {B_A lam_I : Fin k → ℝ} (hdet : IsUnit G_I.det) (hBA : G_I *ᵥ lam_I = B_A)
    (hnonneg : ∀ j, 0 ≤ lam_I j) :
    ∀ nu : Fin k → ℝ, (G_I *ᵥ nu = B_A ∧ ∀ j, 0 ≤ nu j) ↔ nu = lam_I := by
  intro nu
  constructor
  · rintro ⟨hnu_eq, -⟩
    exact (mulVecHomeomorph G_I hdet).injective (hnu_eq.trans hBA.symm)
  · rintro rfl
    exact ⟨hBA, hnonneg⟩

/-- Optimality on the reduced simplicial LP (`\label{eq:polar_cone_B:simplicial}`): as the unique
feasible point of the reduced simplicial LP, $\lambda_I$ minimizes
$\mathbf{1}_k^\top \nu = \sum_j \nu_j$ over $\{G_I \nu = B_A,\; \nu \ge 0\}$. -/
theorem isLeast_simplicialLP {k : ℕ} {G_I : Matrix (Fin k) (Fin k) ℝ} {B_A lam_I : Fin k → ℝ}
    (hdet : IsUnit G_I.det) (hBA : G_I *ᵥ lam_I = B_A) (hnonneg : ∀ j, 0 ≤ lam_I j) :
    IsLeast (lp3Obj '' {nu : Fin k → ℝ | G_I *ᵥ nu = B_A ∧ ∀ j, 0 ≤ nu j}) (lp3Obj lam_I) := by
  refine ⟨⟨lam_I, ⟨hBA, hnonneg⟩, rfl⟩, ?_⟩
  rintro _ ⟨nu, hnu, rfl⟩
  rw [(unique_feasible_simplicialLP hdet hBA hnonneg nu).mp hnu]

end DistanceBounds

end Papers.arxiv_2505_05502
