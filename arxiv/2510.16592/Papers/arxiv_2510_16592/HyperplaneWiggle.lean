module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Sauermann, Zixuan Xu, "Improved lower
   bound for hypercube edge slicing", arXiv:2510.16592, https://arxiv.org/abs/2510.16592.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Polytope.CubeCover.AffineHyperplane
public import PaperLib.Combinatorics.SignCube

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypercube Edge Slicing on $\{\pm 1\}^n$ and the Hyperplane Wiggling Lemma

This module formalizes the $\{\pm 1\}^n$ hypercube edge-slicing geometry, its affine equivalence
with `BooleanCube` (`PaperLib.Combinatorics.CubeCover.AffineHyperplane`), and the hyperplane
perturbation ("wiggling") lemma from Sections 1 and 4 of Sauermann and Xu ("Improved lower bound
for hypercube edge slicing", `arXiv:2510.16592`) under standard Lean axioms.

## Main declarations

* `signCubeVertices`, `signEuclidVertex`, `signFlipCoord`, `IsSignCubeEdge`, `SignSlicesAllEdges`:
  Euclidean $\{\pm 1\}^\iota$ hypercube vertices, coordinate flips, edges, and edge-slicing
  families.
* `slicesEdge_innerEqHyperplane_iff_opposite_signs`: characterization of edge slicing by strictly
  nonzero opposite signs of $\langle a, v \rangle - b$ and $\langle a, v' \rangle - b$.
* `boolToSignAffineEquiv`, `signSlicesAllEdges_iff_booleanCube`: canonical affine equivalence
  $v \mapsto 2v - \mathbf{1}$ transporting $\{0, 1\}^\iota$ edge-slicing families to
  $\{\pm 1\}^\iota$.
* `exists_nonzero_coeff_of_signSlicesAllEdges`,
  `exists_nonzero_coeff_bangSign_of_signSlicesAllEdges`: hyperplane perturbation ("wiggling")
  producing nonzero coefficients with pairwise distinct absolute values while preserving edge
  slicing.
* `exists_signSlicesAllEdges_card_eq`, `two_le_card_of_signSlicesAllEdges`: $n$ coordinate
  mid-hyperplane witness and $2$-face lower bound for $2 \le n$.

## Source correspondence

* Edge-slicing definition (`main.tex`): `signCubeVertices`, `IsSignCubeEdge`,
  `SignSlicesAllEdges`, `slicesEdge_innerEqHyperplane_iff_opposite_signs`.
* Hyperplane wiggling (`main.tex`): `exists_nonzero_coeff_of_signSlicesAllEdges`,
  `exists_nonzero_coeff_bangSign_of_signSlicesAllEdges`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_16592

open PaperLib
open scoped RealInnerProductSpace

/-! ### Sign-Cube Vertices and Embeddings in Euclidean Space -/

section SignCubeVertices

variable {ι : Type*}

/-- The set `{-1, 1}^ι` of sign-hypercube vertices inside `EuclideanSpace ℝ ι`. -/
def signCubeVertices (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  {v | ∀ i, v i = 1 ∨ v i = -1}

/-- Definitional unfolding of `signCubeVertices`. -/
lemma signCubeVertices_def (ι : Type*) :
    signCubeVertices ι = {v | ∀ i, v i = 1 ∨ v i = -1} :=
  rfl

/-- Membership characterization for `signCubeVertices`. -/
@[simp, grind =]
lemma mem_signCubeVertices_iff {v : EuclideanSpace ℝ ι} :
    v ∈ signCubeVertices ι ↔ ∀ i, v i = 1 ∨ v i = -1 :=
  Iff.rfl

/-- Membership in `signCubeVertices ι` is equivalent to `SignCube.IsSignVec v.ofLp`. -/
lemma mem_signCubeVertices_iff_isSignVec {v : EuclideanSpace ℝ ι} :
    v ∈ signCubeVertices ι ↔ SignCube.IsSignVec v.ofLp :=
  Iff.rfl

/-- Canonical embedding of sign configurations `x : ι → Bool` into `EuclideanSpace ℝ ι` sending
`true ↦ 1` and `false ↦ -1`. -/
def signEuclidVertex (x : ι → Bool) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (SignCube.vertex x)

/-- Definitional unfolding of `signEuclidVertex`. -/
lemma signEuclidVertex_def (x : ι → Bool) :
    signEuclidVertex x = WithLp.toLp 2 (SignCube.vertex x) :=
  rfl

/-- Coordinatewise evaluation of `signEuclidVertex`. -/
@[simp, grind =]
lemma signEuclidVertex_apply (x : ι → Bool) (i : ι) :
    signEuclidVertex x i = if x i then 1 else -1 :=
  rfl

/-- The all-`true` configuration maps to the all-ones vector under `signEuclidVertex`. -/
@[simp]
lemma signEuclidVertex_true :
    signEuclidVertex (fun _ : ι ↦ true) = WithLp.toLp 2 1 := by
  ext i; simp

/-- The all-`false` configuration maps to the all-minus-ones vector under `signEuclidVertex`. -/
@[simp]
lemma signEuclidVertex_false :
    signEuclidVertex (fun _ : ι ↦ false) = -WithLp.toLp 2 1 := by
  ext i; simp

/-- `signEuclidVertex` is injective. -/
lemma signEuclidVertex_injective : Function.Injective (signEuclidVertex (ι := ι)) :=
  fun _ _ hxy ↦ SignCube.vertex_injective
    (funext fun i ↦ congr_arg (fun v : EuclideanSpace ℝ ι ↦ v i) hxy)

/-- Every `signEuclidVertex x` belongs to `signCubeVertices ι`. -/
lemma signEuclidVertex_mem_signCubeVertices (x : ι → Bool) :
    signEuclidVertex x ∈ signCubeVertices ι :=
  fun i ↦ SignCube.vertex_eq_one_or_neg_one x i

/-- A vector belongs to `signCubeVertices ι` iff it is `signEuclidVertex x` for some `x`. -/
lemma mem_signCubeVertices_iff_exists_signEuclidVertex {v : EuclideanSpace ℝ ι} :
    v ∈ signCubeVertices ι ↔ ∃ x : ι → Bool, signEuclidVertex x = v := by
  rw [mem_signCubeVertices_iff, ← SignCube.isSignVec_iff, SignCube.isSignVec_iff_exists_vertex]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by ext i; exact congr_fun hx i⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, funext fun i ↦ congr_arg (fun w : EuclideanSpace ℝ ι ↦ w i) hx⟩⟩

/-- Every coordinate of `signEuclidVertex x` has absolute value `1`. -/
lemma abs_signEuclidVertex (x : ι → Bool) (i : ι) : |signEuclidVertex x i| = 1 :=
  SignCube.abs_vertex x i

/-- The underlying coordinate function of `signEuclidVertex x` coincides with
`Matrix.bangSignVec x`. -/
lemma signEuclidVertex_ofLp_eq_bangSignVec (x : ι → Bool) :
    (signEuclidVertex x).ofLp = Matrix.bangSignVec x :=
  SignCube.vertex_eq_bangSignVec x

/-- Inner product of `a : EuclideanSpace ℝ ι` with `signEuclidVertex x` equals
`a.ofLp ⬝ᵥ SignCube.vertex x`. -/
lemma inner_signEuclidVertex [Fintype ι] (a : EuclideanSpace ℝ ι) (x : ι → Bool) :
    ⟪a, signEuclidVertex x⟫ = a.ofLp ⬝ᵥ SignCube.vertex x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact dotProduct_comm _ _

end SignCubeVertices

/-! ### Coordinate Flips and Sign-Cube Edges -/

section SignCubeEdges

variable {ι : Type*}

/-- Coordinate flip of `v : EuclideanSpace ℝ ι` at index `i`, replacing `v i` by `-v i`. -/
noncomputable def signFlipCoord (v : EuclideanSpace ℝ ι) (i : ι) : EuclideanSpace ℝ ι := by
  classical exact WithLp.toLp 2 (Function.update v.ofLp i (-v i))

/-- Definitional unfolding of `signFlipCoord`. -/
lemma signFlipCoord_def (v : EuclideanSpace ℝ ι) (i : ι) :
    signFlipCoord v i = by classical exact WithLp.toLp 2 (Function.update v.ofLp i (-v i)) :=
  rfl

/-- Evaluating `signFlipCoord v i` at the flipped coordinate `i` gives `-v i`. -/
@[simp]
lemma signFlipCoord_apply_self (v : EuclideanSpace ℝ ι) (i : ι) :
    signFlipCoord v i i = -v i := by
  classical
  change Function.update v.ofLp i (-v i) i = -v i
  simp

/-- Away from `i`, `signFlipCoord v i` agrees with `v`. -/
lemma signFlipCoord_apply_of_ne (v : EuclideanSpace ℝ ι) {i j : ι} (h : j ≠ i) :
    signFlipCoord v i j = v j := by
  classical
  exact Function.update_of_ne h (-v i) v.ofLp

/-- Applying `signFlipCoord · i` twice recovers `v`. -/
@[simp]
lemma signFlipCoord_signFlipCoord (v : EuclideanSpace ℝ ι) (i : ι) :
    signFlipCoord (signFlipCoord v i) i = v := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · rw [signFlipCoord_apply_of_ne _ hj, signFlipCoord_apply_of_ne _ hj]

/-- Flipping any coordinate preserves membership in `signCubeVertices ι`. -/
lemma signFlipCoord_mem_signCubeVertices {v : EuclideanSpace ℝ ι} (hv : v ∈ signCubeVertices ι)
    (i : ι) : signFlipCoord v i ∈ signCubeVertices ι := by
  intro j
  by_cases hj : j = i
  · subst hj
    rw [signFlipCoord_apply_self]
    rcases hv j with h1 | hm1
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rw [signFlipCoord_apply_of_ne _ hj]
    exact hv j

/-- Flipping coordinate `i` of a sign-hypercube vertex produces a distinct vector. -/
lemma signFlipCoord_ne_self {v : EuclideanSpace ℝ ι} (hv : v ∈ signCubeVertices ι) (i : ι) :
    signFlipCoord v i ≠ v := by
  intro heq
  have hi : signFlipCoord v i i = v i := congr_arg (fun w : EuclideanSpace ℝ ι ↦ w i) heq
  rw [signFlipCoord_apply_self] at hi
  rcases hv i with h1 | hm1 <;> linarith

/-- Coordinate flip on `signEuclidVertex x` corresponds to negating `x i` via `Function.update`. -/
lemma signFlipCoord_signEuclidVertex [DecidableEq ι] (x : ι → Bool) (i : ι) :
    signFlipCoord (signEuclidVertex x) i = signEuclidVertex (Function.update x i (!x i)) := by
  ext j
  by_cases hj : j = i
  · subst hj
    rw [signFlipCoord_apply_self, signEuclidVertex_apply, signEuclidVertex_apply,
      Function.update_self]
    cases x j <;> simp
  · rw [signFlipCoord_apply_of_ne _ hj, signEuclidVertex_apply, signEuclidVertex_apply,
      Function.update_of_ne hj]

/-- Flipping coordinate `i` of a sign-hypercube vertex `v` changes `⟪a, v⟫` by `2 * |a i|`. -/
theorem abs_inner_sub_signFlipCoord [Fintype ι] (a : EuclideanSpace ℝ ι)
    {v : EuclideanSpace ℝ ι} (hv : v ∈ signCubeVertices ι) (i : ι) :
    |⟪a, v⟫ - ⟪a, signFlipCoord v i⟫| = 2 * |a i| := by
  classical
  have hdiff : ⟪a, v⟫ - ⟪a, signFlipCoord v i⟫ = 2 * a i * v i := by
    rw [← inner_sub_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
    · change (v j - signFlipCoord v i j) * a j = 0
      rw [signFlipCoord_apply_of_ne v hj, sub_self, zero_mul]
    · change (v i - signFlipCoord v i i) * a i = 2 * a i * v i
      rw [signFlipCoord_apply_self]
      ring
  have hpm : |v i| = 1 := by
    rcases hv i with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  rw [hdiff, mul_assoc, abs_mul, abs_mul, hpm, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Two vectors `v, v' : EuclideanSpace ℝ ι` form a **sign-cube edge** if both belong to
`signCubeVertices ι` and they differ in a unique coordinate `i : ι`. -/
def IsSignCubeEdge (v v' : EuclideanSpace ℝ ι) : Prop :=
  v ∈ signCubeVertices ι ∧ v' ∈ signCubeVertices ι ∧ ∃! i : ι, v i ≠ v' i

/-- Definitional unfolding of `IsSignCubeEdge`. -/
lemma isSignCubeEdge_def (v v' : EuclideanSpace ℝ ι) :
    IsSignCubeEdge v v' =
      (v ∈ signCubeVertices ι ∧ v' ∈ signCubeVertices ι ∧ ∃! i : ι, v i ≠ v' i) :=
  rfl

/-- Characterization of `IsSignCubeEdge`. -/
@[simp, grind =]
lemma isSignCubeEdge_iff {v v' : EuclideanSpace ℝ ι} :
    IsSignCubeEdge v v' ↔
      v ∈ signCubeVertices ι ∧ v' ∈ signCubeVertices ι ∧ ∃! i : ι, v i ≠ v' i :=
  Iff.rfl

/-- Endpoints of a sign-cube edge are distinct. -/
lemma IsSignCubeEdge.ne {v v' : EuclideanSpace ℝ ι} (h : IsSignCubeEdge v v') : v ≠ v' := by
  obtain ⟨_, _, i, hi, _⟩ := h
  rintro rfl
  exact hi rfl

/-- Symmetry of `IsSignCubeEdge`. -/
lemma IsSignCubeEdge.symm {v v' : EuclideanSpace ℝ ι} (h : IsSignCubeEdge v v') :
    IsSignCubeEdge v' v := by
  rcases h with ⟨hv, hv', i, hi, huniq⟩
  exact ⟨hv', hv, i, hi.symm, fun j hj ↦ huniq j hj.symm⟩

/-- Every vertex `v ∈ signCubeVertices ι` and its flipped partner `signFlipCoord v i` form a
sign-cube edge. -/
lemma isSignCubeEdge_signFlipCoord {v : EuclideanSpace ℝ ι} (hv : v ∈ signCubeVertices ι)
    (i : ι) : IsSignCubeEdge v (signFlipCoord v i) := by
  refine ⟨hv, signFlipCoord_mem_signCubeVertices hv i, i, ?_, fun j hj ↦ ?_⟩
  · dsimp only
    rw [signFlipCoord_apply_self]
    rcases hv i with h1 | hm1 <;> linarith
  · by_contra hji
    exact hj (signFlipCoord_apply_of_ne v hji).symm

/-- `(v, v')` is a sign-cube edge iff `v ∈ signCubeVertices ι` and `v' = signFlipCoord v i` for
some coordinate `i : ι`. -/
lemma isSignCubeEdge_iff_exists_signFlipCoord {v v' : EuclideanSpace ℝ ι} :
    IsSignCubeEdge v v' ↔ v ∈ signCubeVertices ι ∧ ∃ i : ι, v' = signFlipCoord v i := by
  refine ⟨fun ⟨hv, hv', i, hi, huniq⟩ ↦ ⟨hv, i, ?_⟩,
    fun ⟨hv, i, hEq⟩ ↦ hEq ▸ isSignCubeEdge_signFlipCoord hv i⟩
  ext j
  by_cases hji : j = i
  · subst hji
    rw [signFlipCoord_apply_self]
    rcases hv j with h1 | hm1 <;> rcases hv' j with h1' | hm1'
    · exact absurd (h1.trans h1'.symm) hi
    · linarith
    · linarith
    · exact absurd (hm1.trans hm1'.symm) hi
  · rw [signFlipCoord_apply_of_ne v hji]
    by_contra hne
    exact hji (huniq j (Ne.symm hne))

/-- Every Boolean sign vector `signEuclidVertex x` and its single-coordinate flip
`signEuclidVertex (Function.update x i (!x i))` form a sign-cube edge. -/
lemma isSignCubeEdge_signEuclidVertex_update [DecidableEq ι] (x : ι → Bool) (i : ι) :
    IsSignCubeEdge (signEuclidVertex x) (signEuclidVertex (Function.update x i (!x i))) := by
  rw [← signFlipCoord_signEuclidVertex]
  exact isSignCubeEdge_signFlipCoord (signEuclidVertex_mem_signCubeVertices x) i

end SignCubeEdges

/-! ### Edge-Slicing Hyperplane Families and Affine Equivalence -/

section EdgeSlicing

/-- A finite family `ℋ` of affine subspaces **slices all edges** of `[-1, 1]^ι` if every
`H ∈ ℋ` is an affine hyperplane and every sign-cube edge is sliced by at least one `H ∈ ℋ`. -/
def SignSlicesAllEdges {ι : Type*} [Fintype ι]
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) : Prop :=
  (∀ H ∈ ℋ, H.IsHyperplane) ∧
    ∀ v v' : EuclideanSpace ℝ ι, IsSignCubeEdge v v' →
      ∃ H ∈ ℋ, BooleanCube.SlicesEdge H v v'

/-- Definitional unfolding of `SignSlicesAllEdges`. -/
lemma signSlicesAllEdges_def {ι : Type*} [Fintype ι]
    (ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))) :
    SignSlicesAllEdges ℋ = ((∀ H ∈ ℋ, H.IsHyperplane) ∧
      ∀ v v' : EuclideanSpace ℝ ι, IsSignCubeEdge v v' →
        ∃ H ∈ ℋ, BooleanCube.SlicesEdge H v v') :=
  rfl

/-- Characterization of `SignSlicesAllEdges`. -/
@[simp, grind =]
lemma signSlicesAllEdges_iff {ι : Type*} [Fintype ι]
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} :
    SignSlicesAllEdges ℋ ↔ (∀ H ∈ ℋ, H.IsHyperplane) ∧
      ∀ v v' : EuclideanSpace ℝ ι, IsSignCubeEdge v v' →
        ∃ H ∈ ℋ, BooleanCube.SlicesEdge H v v' :=
  Iff.rfl

/-- For distinct points `v ≠ v'`, `AffineSubspace.innerEqHyperplane a b` slices `(v, v')` iff
`⟪a, v⟫ - b` and `⟪a, v'⟫ - b` are both nonzero and have strictly opposite signs. -/
theorem slicesEdge_innerEqHyperplane_iff_opposite_signs {ι : Type*} [Fintype ι]
    {a : EuclideanSpace ℝ ι} {b : ℝ} {v v' : EuclideanSpace ℝ ι} (hv : v ≠ v') :
    BooleanCube.SlicesEdge (AffineSubspace.innerEqHyperplane a b) v v' ↔
      (⟪a, v⟫ - b ≠ 0 ∧ ⟪a, v'⟫ - b ≠ 0 ∧
        ((0 < ⟪a, v⟫ - b ∧ ⟪a, v'⟫ - b < 0) ∨ (⟪a, v⟫ - b < 0 ∧ 0 < ⟪a, v'⟫ - b))) := by
  rw [BooleanCube.slicesEdge_innerEqHyperplane_iff hv, mul_neg_iff]
  refine ⟨fun h ↦ ?_, fun ⟨_, _, h⟩ ↦ h⟩
  rcases h with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · exact ⟨hp.ne', hn.ne, Or.inl ⟨hp, hn⟩⟩
  · exact ⟨hn.ne, hp.ne', Or.inr ⟨hn, hp⟩⟩

/-- Canonical affine equivalence on `EuclideanSpace ℝ ι` sending `v` to
`(2 : ℝ) • v - WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))`, mapping `{0, 1}^ι` to `{-1, 1}^ι`. -/
noncomputable def boolToSignAffineEquiv (ι : Type*) :
    EuclideanSpace ℝ ι ≃ᵃ[ℝ] EuclideanSpace ℝ ι where
  toFun v := (2 : ℝ) • v - WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))
  invFun w := (2 : ℝ)⁻¹ • (w + WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)))
  left_inv v := by
    ext i
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    change (2 : ℝ)⁻¹ * (2 * v i - 1 + 1) = v i
    ring
  right_inv w := by
    ext i
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    change 2 * ((2 : ℝ)⁻¹ * (w i + 1)) - 1 = w i
    ring
  linear :=
    { toFun := fun v ↦ (2 : ℝ) • v
      invFun := fun w ↦ (2 : ℝ)⁻¹ • w
      left_inv := fun v ↦ by simp
      right_inv := fun w ↦ by simp
      map_add' := fun u v ↦ smul_add (2 : ℝ) u v
      map_smul' := fun c v ↦ by simp [smul_comm c (2 : ℝ)] }
  map_vadd' p v := by
    ext i
    simp only [vadd_eq_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    change 2 * (v i + p i) - 1 = 2 * v i + (2 * p i - 1)
    ring

/-- Evaluation of `boolToSignAffineEquiv`. -/
@[simp, grind =]
lemma boolToSignAffineEquiv_apply (ι : Type*) (v : EuclideanSpace ℝ ι) :
    boolToSignAffineEquiv ι v = (2 : ℝ) • v - WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)) :=
  rfl

/-- Evaluation of `(boolToSignAffineEquiv ι).symm`. -/
@[simp]
lemma boolToSignAffineEquiv_symm_apply (ι : Type*) (w : EuclideanSpace ℝ ι) :
    (boolToSignAffineEquiv ι).symm w =
      (2 : ℝ)⁻¹ • (w + WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))) :=
  rfl

/-- Coordinatewise evaluation of `boolToSignAffineEquiv`. -/
lemma boolToSignAffineEquiv_apply_coord (ι : Type*) (v : EuclideanSpace ℝ ι) (i : ι) :
    boolToSignAffineEquiv ι v i = 2 * v i - 1 :=
  rfl

/-- Coordinatewise evaluation of `(boolToSignAffineEquiv ι).symm`. -/
lemma boolToSignAffineEquiv_symm_apply_coord (ι : Type*) (w : EuclideanSpace ℝ ι) (i : ι) :
    (boolToSignAffineEquiv ι).symm w i = (w i + 1) / 2 := by
  simp only [boolToSignAffineEquiv_symm_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  change (2 : ℝ)⁻¹ * (w i + 1) = (w i + 1) / 2
  ring

/-- `boolToSignAffineEquiv` maps `BooleanCube.euclidVertex x` to `signEuclidVertex x`. -/
lemma boolToSignAffineEquiv_euclidVertex {ι : Type*} (x : ι → Bool) :
    boolToSignAffineEquiv ι (BooleanCube.euclidVertex x) = signEuclidVertex x := by
  ext i
  rw [boolToSignAffineEquiv_apply_coord, signEuclidVertex_apply, BooleanCube.euclidVertex_apply]
  cases x i <;> norm_num

/-- `(boolToSignAffineEquiv ι).symm` maps `signEuclidVertex x` to `BooleanCube.euclidVertex x`. -/
lemma boolToSignAffineEquiv_symm_signEuclidVertex {ι : Type*} (x : ι → Bool) :
    (boolToSignAffineEquiv ι).symm (signEuclidVertex x) = BooleanCube.euclidVertex x :=
  (boolToSignAffineEquiv ι).symm_apply_eq.mpr (boolToSignAffineEquiv_euclidVertex x).symm

/-- `boolToSignAffineEquiv` intertwines `BooleanCube.flipCoord` and `signFlipCoord`. -/
lemma boolToSignAffineEquiv_flipCoord {ι : Type*} (v : EuclideanSpace ℝ ι) (i : ι) :
    boolToSignAffineEquiv ι (BooleanCube.flipCoord v i) =
      signFlipCoord (boolToSignAffineEquiv ι v) i := by
  ext j
  by_cases hj : j = i
  · subst hj
    rw [boolToSignAffineEquiv_apply_coord, BooleanCube.flipCoord_apply_self,
      signFlipCoord_apply_self, boolToSignAffineEquiv_apply_coord]
    ring
  · rw [boolToSignAffineEquiv_apply_coord, BooleanCube.flipCoord_apply_of_ne _ hj,
      signFlipCoord_apply_of_ne _ hj, boolToSignAffineEquiv_apply_coord]

/-- `boolToSignAffineEquiv` preserves hypercube vertex sets `{0, 1}^ι ↔ {-1, 1}^ι`. -/
lemma mem_signCubeVertices_iff_boolToSign {ι : Type*} {v : EuclideanSpace ℝ ι} :
    boolToSignAffineEquiv ι v ∈ signCubeVertices ι ↔ v ∈ BooleanCube.hypercubeVertices ι := by
  refine ⟨fun hv i ↦ ?_, fun hv i ↦ ?_⟩
  · have hi := hv i
    rw [boolToSignAffineEquiv_apply_coord] at hi
    rcases hi with h1 | hm1
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rw [boolToSignAffineEquiv_apply_coord]
    rcases hv i with h0 | h1
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

/-- Membership in `signCubeVertices ι` via `(boolToSignAffineEquiv ι).symm`. -/
lemma mem_signCubeVertices_iff_symm_boolToSign {ι : Type*} {w : EuclideanSpace ℝ ι} :
    w ∈ signCubeVertices ι ↔
      (boolToSignAffineEquiv ι).symm w ∈ BooleanCube.hypercubeVertices ι := by
  simpa using (mem_signCubeVertices_iff_boolToSign (v := (boolToSignAffineEquiv ι).symm w))

/-- `boolToSignAffineEquiv` preserves hypercube edges between `{0, 1}^ι` and `{-1, 1}^ι`. -/
lemma isSignCubeEdge_iff_boolToSign {ι : Type*} {v v' : EuclideanSpace ℝ ι} :
    IsSignCubeEdge (boolToSignAffineEquiv ι v) (boolToSignAffineEquiv ι v') ↔
      BooleanCube.IsHypercubeEdge v v' := by
  rw [isSignCubeEdge_iff_exists_signFlipCoord, BooleanCube.isHypercubeEdge_iff_exists_flipCoord,
    mem_signCubeVertices_iff_boolToSign]
  refine and_congr_right fun _ ↦ exists_congr fun i ↦ ?_
  rw [← boolToSignAffineEquiv_flipCoord]
  exact (boolToSignAffineEquiv ι).injective.eq_iff

/-- Edge characterization in `{-1, 1}^ι` via `(boolToSignAffineEquiv ι).symm`. -/
lemma isSignCubeEdge_iff_symm_boolToSign {ι : Type*} {w w' : EuclideanSpace ℝ ι} :
    IsSignCubeEdge w w' ↔
      BooleanCube.IsHypercubeEdge
        ((boolToSignAffineEquiv ι).symm w) ((boolToSignAffineEquiv ι).symm w') := by
  simpa using (isSignCubeEdge_iff_boolToSign
    (v := (boolToSignAffineEquiv ι).symm w) (v' := (boolToSignAffineEquiv ι).symm w'))

/-- Induced equivalence on affine subspaces from an affine equivalence `P₁ ≃ᵃ[k] P₂`. -/
def affineSubspaceMapEquiv {k P₁ P₂ V₁ V₂ : Type*} [Ring k] [AddCommGroup V₁] [Module k V₁]
    [AddTorsor V₁ P₁] [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ P₂]
    (e : P₁ ≃ᵃ[k] P₂) : AffineSubspace k P₁ ≃ AffineSubspace k P₂ where
  toFun H := H.map (e : P₁ →ᵃ[k] P₂)
  invFun H := H.map (e.symm : P₂ →ᵃ[k] P₁)
  left_inv H := by
    dsimp only
    rw [AffineSubspace.map_map]
    ext p
    simp
  right_inv H := by
    dsimp only
    rw [AffineSubspace.map_map]
    ext p
    simp

/-- Evaluation of `affineSubspaceMapEquiv`. -/
@[simp]
lemma affineSubspaceMapEquiv_apply {k P₁ P₂ V₁ V₂ : Type*} [Ring k] [AddCommGroup V₁] [Module k V₁]
    [AddTorsor V₁ P₁] [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ P₂]
    (e : P₁ ≃ᵃ[k] P₂) (H : AffineSubspace k P₁) :
    affineSubspaceMapEquiv e H = H.map (e : P₁ →ᵃ[k] P₂) :=
  rfl

/-- An affine equivalence maps affine hyperplanes to affine hyperplanes. -/
lemma isHyperplane_map_affineEquiv {k P₁ P₂ V₁ V₂ : Type*} [DivisionRing k]
    [AddCommGroup V₁] [Module k V₁] [AddTorsor V₁ P₁]
    [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ P₂]
    (e : P₁ ≃ᵃ[k] P₂) (H : AffineSubspace k P₁) :
    (H.map e.toAffineMap).IsHyperplane ↔ H.IsHyperplane := by
  rw [AffineSubspace.isHyperplane_iff, AffineSubspace.isHyperplane_iff, AffineSubspace.coe_map,
    Set.image_nonempty, AffineSubspace.map_direction, AffineEquiv.coe_linear]
  have hcoat : IsCoatom (H.direction.map (e.linear : V₁ →ₗ[k] V₂)) ↔ IsCoatom H.direction :=
    (Submodule.orderIsoMapComap e.linear).isCoatom_iff H.direction
  exact and_congr Iff.rfl hcoat

/-- An affine automorphism of `EuclideanSpace ℝ ι` preserves `BooleanCube.SlicesEdge`. -/
lemma slicesEdge_map_affineEquiv {ι : Type*} [Fintype ι]
    (e : EuclideanSpace ℝ ι ≃ᵃ[ℝ] EuclideanSpace ℝ ι)
    (H : AffineSubspace ℝ (EuclideanSpace ℝ ι)) (v v' : EuclideanSpace ℝ ι) :
    BooleanCube.SlicesEdge (H.map e.toAffineMap) (e v) (e v') ↔
      BooleanCube.SlicesEdge H v v' := by
  rw [BooleanCube.slicesEdge_iff, BooleanCube.slicesEdge_iff]
  refine ⟨fun ⟨y, ⟨hy_seg, hy_H⟩, hy_uniq⟩ ↦ ?_, fun ⟨x, ⟨hx_seg, hx_H⟩, hx_uniq⟩ ↦ ?_⟩
  · rw [← AffineEquiv.coe_coe, ← image_openSegment] at hy_seg
    obtain ⟨x, hx_seg, rfl⟩ := hy_seg
    rw [AffineSubspace.mem_map_iff_mem_of_injective e.injective] at hy_H
    refine ⟨x, ⟨hx_seg, hy_H⟩, fun z ⟨hz_seg, hz_H⟩ ↦ e.injective (hy_uniq (e z) ⟨?_, ?_⟩)⟩
    · rw [← AffineEquiv.coe_coe, ← image_openSegment]
      exact Set.mem_image_of_mem _ hz_seg
    · exact (AffineSubspace.mem_map_iff_mem_of_injective e.injective).mpr hz_H
  · refine ⟨e x, ⟨?_, (AffineSubspace.mem_map_iff_mem_of_injective e.injective).mpr hx_H⟩,
      fun y ⟨hy_seg, hy_H⟩ ↦ ?_⟩
    · rw [← AffineEquiv.coe_coe, ← image_openSegment]
      exact Set.mem_image_of_mem _ hx_seg
    · rw [← AffineEquiv.coe_coe, ← image_openSegment] at hy_seg
      obtain ⟨z, hz_seg, rfl⟩ := hy_seg
      rw [AffineSubspace.mem_map_iff_mem_of_injective e.injective] at hy_H
      exact congrArg e (hx_uniq z ⟨hz_seg, hy_H⟩)

/-- Exact affine equivalence between edge-slicing families of `[-1, 1]^ι` and edge-slicing
families of `[0, 1]^ι` under `(boolToSignAffineEquiv ι).symm`. -/
theorem signSlicesAllEdges_iff_booleanCube {ι : Type*} [Fintype ι]
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} :
    SignSlicesAllEdges ℋ ↔
      BooleanCube.SlicesAllEdges
        (ℋ.map (affineSubspaceMapEquiv (boolToSignAffineEquiv ι).symm).toEmbedding) := by
  let emb := (affineSubspaceMapEquiv (boolToSignAffineEquiv ι).symm).toEmbedding
  change SignSlicesAllEdges ℋ ↔ BooleanCube.SlicesAllEdges (ℋ.map emb)
  rw [signSlicesAllEdges_iff, BooleanCube.slicesAllEdges_iff]
  refine and_congr ⟨fun hH H' hH' ↦ ?_, fun hH H hH_mem ↦ ?_⟩ ⟨fun hE v v' hedge ↦ ?_,
    fun hE w w' hedge ↦ ?_⟩
  · obtain ⟨H, hH_mem, hEq⟩ := Finset.mem_map.mp hH'
    rw [← hEq]
    exact (isHyperplane_map_affineEquiv (boolToSignAffineEquiv ι).symm H).mpr (hH H hH_mem)
  · exact (isHyperplane_map_affineEquiv (boolToSignAffineEquiv ι).symm H).mp
      (hH (emb H) (Finset.mem_map_of_mem emb hH_mem))
  · obtain ⟨H, hH_mem, hs⟩ := hE _ _ (isSignCubeEdge_iff_boolToSign.mpr hedge)
    refine ⟨emb H, Finset.mem_map_of_mem emb hH_mem, ?_⟩
    simpa [emb, affineSubspaceMapEquiv] using
      (slicesEdge_map_affineEquiv (boolToSignAffineEquiv ι).symm H
        (boolToSignAffineEquiv ι v) (boolToSignAffineEquiv ι v')).mpr hs
  · obtain ⟨H', hH'_mem, hs⟩ := hE _ _ (isSignCubeEdge_iff_symm_boolToSign.mp hedge)
    obtain ⟨H, hH_mem, hEq⟩ := Finset.mem_map.mp hH'_mem
    rw [← hEq] at hs
    exact ⟨H, hH_mem, (slicesEdge_map_affineEquiv (boolToSignAffineEquiv ι).symm H w w').mp hs⟩

/-- Forward transport of a `[0, 1]^ι` edge-slicing family to `[-1, 1]^ι` under
`boolToSignAffineEquiv`. -/
theorem signSlicesAllEdges_map_boolToSign_iff {ι : Type*} [Fintype ι]
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} :
    SignSlicesAllEdges
        (ℋ.map (affineSubspaceMapEquiv (boolToSignAffineEquiv ι)).toEmbedding) ↔
      BooleanCube.SlicesAllEdges ℋ := by
  rw [signSlicesAllEdges_iff_booleanCube, Finset.map_map]
  have hcomp :
      ((affineSubspaceMapEquiv (boolToSignAffineEquiv ι)).toEmbedding.trans
        (affineSubspaceMapEquiv (boolToSignAffineEquiv ι).symm).toEmbedding) =
        Function.Embedding.refl _ := by
    ext H
    simp [affineSubspaceMapEquiv]
  rw [hcomp, Finset.map_refl]

/-- `Finset.image` variant of `signSlicesAllEdges_iff_booleanCube` when `DecidableEq` is
available. -/
theorem signSlicesAllEdges_iff_booleanCube_image {ι : Type*} [Fintype ι]
    [DecidableEq (AffineSubspace ℝ (EuclideanSpace ℝ ι))]
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))} :
    SignSlicesAllEdges ℋ ↔
      BooleanCube.SlicesAllEdges
        (ℋ.image (AffineSubspace.map (boolToSignAffineEquiv ι).symm.toAffineMap)) := by
  have himg : ℋ.image (AffineSubspace.map (boolToSignAffineEquiv ι).symm.toAffineMap) =
      ℋ.map (affineSubspaceMapEquiv (boolToSignAffineEquiv ι).symm).toEmbedding := by
    ext H
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding,
      affineSubspaceMapEquiv_apply]
  rw [himg, signSlicesAllEdges_iff_booleanCube]

end EdgeSlicing

/-! ### Hyperplane Wiggling Lemma -/

section HyperplaneWiggle

/-- Given target centers `c q` and positive radii `δ q` for `q : Fin p`, there exists `f`
within distance `δ q` of `c q` whose values are all nonzero and have pairwise distinct absolute
values. -/
private lemma exists_distinct_abs_nonzero_near :
    ∀ {p : ℕ} (c δ : Fin p → ℝ), (∀ q, 0 < δ q) →
      ∃ f : Fin p → ℝ,
        (∀ q, |f q - c q| < δ q) ∧ (∀ q, f q ≠ 0) ∧ (∀ q₁ q₂, q₁ ≠ q₂ → |f q₁| ≠ |f q₂|)
  | 0, _, _, _ => ⟨Fin.elim0, fun q ↦ q.elim0, fun q ↦ q.elim0, fun q ↦ q.elim0⟩
  | p + 1, c, δ, hδ => by
    obtain ⟨f₀, hf₀_dist, hf₀_nz, hf₀_abs⟩ :=
      exists_distinct_abs_nonzero_near (fun q : Fin p ↦ c q.castSucc)
        (fun q : Fin p ↦ δ q.castSucc) (fun q ↦ hδ q.castSucc)
    classical
    let S : Finset ℝ :=
      insert 0
        (Finset.univ.image (fun q : Fin p ↦ |f₀ q|) ∪
          Finset.univ.image (fun q : Fin p ↦ -|f₀ q|))
    have hlt : c (Fin.last p) - δ (Fin.last p) < c (Fin.last p) + δ (Fin.last p) := by
      linarith [hδ (Fin.last p)]
    obtain ⟨y, hy_mem, hy_notMem⟩ := (Set.Ioo_infinite hlt).exists_notMem_finset S
    have hy_dist : |y - c (Fin.last p)| < δ (Fin.last p) := by
      rw [abs_sub_lt_iff]
      exact ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩
    have hy_nz : y ≠ 0 := fun h0 ↦ hy_notMem (h0 ▸ Finset.mem_insert_self 0 _)
    have hy_abs : ∀ q : Fin p, |y| ≠ |f₀ q| := by
      intro q heq
      rcases (abs_eq (abs_nonneg (f₀ q))).mp heq with hy_pos | hy_neg
      · exact hy_notMem (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ q))) |> fun h ↦ by rwa [hy_pos])
      · exact hy_notMem (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ q))) |> fun h ↦ by rwa [hy_neg])
    refine ⟨Fin.snoc f₀ y, ?_, ?_, ?_⟩
    · intro q
      refine Fin.lastCases ?_ (fun q' ↦ ?_) q
      · simpa using hy_dist
      · simpa using hf₀_dist q'
    · intro q
      refine Fin.lastCases ?_ (fun q' ↦ ?_) q
      · simpa using hy_nz
      · simpa using hf₀_nz q'
    · intro q₁ q₂ hq
      refine Fin.lastCases (fun hq' ↦ ?_) (fun r₁ hq' ↦ ?_) q₁ hq
      · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun r₂ _ ↦ ?_) q₂ hq'
        simpa using hy_abs r₂
      · refine Fin.lastCases (fun _ ↦ ?_) (fun r₂ h ↦ ?_) q₂ hq'
        · simpa using (hy_abs r₁).symm
        · have hr : r₁ ≠ r₂ := fun heq ↦ h (congrArg Fin.castSucc heq)
          simpa using hf₀_abs r₁ r₂ hr

/-- **Hyperplane perturbation ("wiggling") lemma**: given any finite collection `ℋ` of affine
hyperplanes slicing all edges of the sign hypercube `{-1, 1}^n`, there exist a matrix
`A : Matrix (Fin ℋ.card) (Fin n) ℝ` and thresholds `b : Fin ℋ.card → ℝ` such that every entry
`A i j` is nonzero, all entries `A i j` have pairwise distinct absolute values, and every
sign-cube edge is sliced by at least one perturbed hyperplane `(A i, b i)`. -/
theorem exists_nonzero_coeff_of_signSlicesAllEdges {n : ℕ}
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))} (hℋ : SignSlicesAllEdges ℋ) :
    ∃ (A : Matrix (Fin ℋ.card) (Fin n) ℝ) (b : Fin ℋ.card → ℝ),
      (∀ i j, A i j ≠ 0) ∧
      (∀ i₁ j₁ i₂ j₂, (i₁, j₁) ≠ (i₂, j₂) → |A i₁ j₁| ≠ |A i₂ j₂|) ∧
      ∀ v v' : EuclideanSpace ℝ (Fin n), IsSignCubeEdge v v' →
        ∃ i : Fin ℋ.card,
          (∑ j : Fin n, A i j * v j - b i) * (∑ j : Fin n, A i j * v' j - b i) < 0 := by
  classical
  cases n with
  | zero =>
    refine ⟨fun _ j ↦ j.elim0, fun _ ↦ 0, fun _ j ↦ j.elim0, fun _ j₁ _ _ _ ↦ j₁.elim0,
      fun _ _ hedge ↦ ?_⟩
    obtain ⟨j, _, _⟩ := hedge.2.2
    exact j.elim0
  | succ m =>
    let k : ℕ := ℋ.card
    let eH : ↥ℋ ≃ Fin k := ℋ.equivFin
    have hex : ∀ i : Fin k, ∃ (a : EuclideanSpace ℝ (Fin (m + 1))) (b : ℝ),
        a ≠ 0 ∧ (eH.symm i).1 = AffineSubspace.innerEqHyperplane a b := fun i ↦
      (AffineSubspace.isHyperplane_iff_exists_innerEqHyperplane (eH.symm i).1).mp
        (hℋ.1 (eH.symm i).1 (eH.symm i).2)
    choose a₀ b₀ _ hH_eq using hex
    let T : Fin k → Finset (Fin (m + 1) → Bool) :=
      fun i ↦ Finset.univ.filter fun x ↦ ⟪a₀ i, signEuclidVertex x⟫ ≠ b₀ i
    let m₂ : Fin k → ℝ := fun i ↦
      if hT : (T i).Nonempty then
        (T i).inf' hT (fun x ↦ |⟪a₀ i, signEuclidVertex x⟫ - b₀ i|)
      else 1
    have hm₂_pos : ∀ i : Fin k, 0 < m₂ i := by
      intro i
      dsimp only [m₂]
      split_ifs with hT
      · exact (Finset.lt_inf'_iff _).mpr fun x hx ↦
          abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hx).2)
      · norm_num
    let ε : Fin k → ℝ := fun i ↦ m₂ i / (2 * ((m + 1 : ℕ) : ℝ))
    have hε_pos : ∀ i : Fin k, 0 < ε i := fun i ↦ div_pos (hm₂_pos i) (by positivity)
    let pEquiv : Fin k × Fin (m + 1) ≃ Fin (k * (m + 1)) := finProdFinEquiv
    let c : Fin (k * (m + 1)) → ℝ := fun p ↦ a₀ (pEquiv.symm p).1 (pEquiv.symm p).2
    let δ : Fin (k * (m + 1)) → ℝ := fun p ↦ ε (pEquiv.symm p).1
    have hδ_pos : ∀ p, 0 < δ p := fun p ↦ hε_pos _
    obtain ⟨f, hf_dist, hf_nz, hf_abs⟩ := exists_distinct_abs_nonzero_near c δ hδ_pos
    let A : Matrix (Fin k) (Fin (m + 1)) ℝ := fun i j ↦ f (pEquiv (i, j))
    have hA_dist : ∀ i j, |A i j - a₀ i j| < ε i := fun i j ↦ by
      simpa [A, c, δ] using hf_dist (pEquiv (i, j))
    have hsame_sign : ∀ (i : Fin k) (x : Fin (m + 1) → Bool), x ∈ T i →
        (0 < ⟪a₀ i, signEuclidVertex x⟫ - b₀ i →
          0 < (∑ j : Fin (m + 1), A i j * signEuclidVertex x j) - b₀ i) ∧
        (⟪a₀ i, signEuclidVertex x⟫ - b₀ i < 0 →
          (∑ j : Fin (m + 1), A i j * signEuclidVertex x j) - b₀ i < 0) := by
      intro i x hxT
      have hinner_eq : ⟪a₀ i, signEuclidVertex x⟫ =
          ∑ j : Fin (m + 1), a₀ i j * signEuclidVertex x j := by
        rw [inner_signEuclidVertex, dotProduct]
        rfl
      have hdiff_bound :
          |(∑ j : Fin (m + 1), A i j * signEuclidVertex x j) - ⟪a₀ i, signEuclidVertex x⟫| <
            |⟪a₀ i, signEuclidVertex x⟫ - b₀ i| := by
        have hsub :
            (∑ j : Fin (m + 1), A i j * signEuclidVertex x j) - ⟪a₀ i, signEuclidVertex x⟫ =
              ∑ j : Fin (m + 1), (A i j - a₀ i j) * signEuclidVertex x j := by
          rw [hinner_eq, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        have hsum_le :
            |∑ j : Fin (m + 1), (A i j - a₀ i j) * signEuclidVertex x j| ≤
              ∑ j : Fin (m + 1), |A i j - a₀ i j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul, abs_signEuclidVertex, mul_one]
        have hsum_lt : ∑ j : Fin (m + 1), |A i j - a₀ i j| <
            ((m + 1 : ℕ) : ℝ) * ε i := by
          have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
          exact (Finset.sum_lt_sum_of_nonempty hne (fun j _ ↦ hA_dist i j)).trans_eq
            (by simp [nsmul_eq_mul])
        have hε_lt : ((m + 1 : ℕ) : ℝ) * ε i < m₂ i := by
          have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have heq : ((m + 1 : ℕ) : ℝ) * ε i = m₂ i / 2 := by
            dsimp only [ε]
            field_simp [hm1_pos.ne']
          rw [heq]
          linarith [hm₂_pos i]
        have hm₂_le : m₂ i ≤ |⟪a₀ i, signEuclidVertex x⟫ - b₀ i| := by
          dsimp only [m₂]
          split_ifs with hT
          · exact Finset.inf'_le _ hxT
          · exact absurd ⟨x, hxT⟩ hT
        rw [hsub]
        linarith
      rw [abs_lt] at hdiff_bound
      exact ⟨fun hp ↦ by rw [abs_of_pos hp] at hdiff_bound; linarith,
        fun hn ↦ by rw [abs_of_neg hn] at hdiff_bound; linarith⟩
    refine ⟨A, b₀, fun i j ↦ hf_nz (pEquiv (i, j)), fun i₁ j₁ i₂ j₂ hne ↦ ?_,
      fun v v' hedge ↦ ?_⟩
    · exact hf_abs (pEquiv (i₁, j₁)) (pEquiv (i₂, j₂)) (pEquiv.injective.ne hne)
    · obtain ⟨H, hH_mem, hslice⟩ := hℋ.2 v v' hedge
      let i : Fin k := eH ⟨H, hH_mem⟩
      have hH_eq' : H = AffineSubspace.innerEqHyperplane (a₀ i) (b₀ i) := by
        simpa [i] using hH_eq i
      rw [hH_eq', BooleanCube.slicesEdge_innerEqHyperplane_iff hedge.ne] at hslice
      obtain ⟨x, rfl⟩ := mem_signCubeVertices_iff_exists_signEuclidVertex.mp hedge.1
      obtain ⟨y, rfl⟩ := mem_signCubeVertices_iff_exists_signEuclidVertex.mp hedge.2.1
      have hxT : x ∈ T i := Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        fun heq ↦ by rw [heq, sub_self, zero_mul] at hslice; exact lt_irrefl 0 hslice⟩
      have hyT : y ∈ T i := Finset.mem_filter.mpr ⟨Finset.mem_univ y,
        fun heq ↦ by rw [heq, sub_self, mul_zero] at hslice; exact lt_irrefl 0 hslice⟩
      refine ⟨i, ?_⟩
      rcases mul_neg_iff.mp hslice with ⟨hx_pos, hy_neg⟩ | ⟨hx_neg, hy_pos⟩
      · exact mul_neg_of_pos_of_neg
          ((hsame_sign i x hxT).1 hx_pos) ((hsame_sign i y hyT).2 hy_neg)
      · exact mul_neg_of_neg_of_pos
          ((hsame_sign i x hxT).2 hx_neg) ((hsame_sign i y hyT).1 hy_pos)

/-- Corollary of `exists_nonzero_coeff_of_signSlicesAllEdges` phrased directly in terms of
`Matrix.bangSignVec x` and single-coordinate flips `Function.update x h (!x h)`. -/
theorem exists_nonzero_coeff_bangSign_of_signSlicesAllEdges {n : ℕ}
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))} (hℋ : SignSlicesAllEdges ℋ) :
    ∃ (A : Matrix (Fin ℋ.card) (Fin n) ℝ) (b : Fin ℋ.card → ℝ),
      (∀ i j, A i j ≠ 0) ∧
      (∀ i₁ j₁ i₂ j₂, (i₁, j₁) ≠ (i₂, j₂) → |A i₁ j₁| ≠ |A i₂ j₂|) ∧
      ∀ (x : Fin n → Bool) (h : Fin n), ∃ i : Fin ℋ.card,
        (∑ j : Fin n, A i j * Matrix.bangSignVec x j - b i) *
          (∑ j : Fin n, A i j * Matrix.bangSignVec (Function.update x h (!x h)) j - b i) < 0 := by
  obtain ⟨A, b, hnz, habs, hslice⟩ := exists_nonzero_coeff_of_signSlicesAllEdges hℋ
  refine ⟨A, b, hnz, habs, fun x h ↦ ?_⟩
  obtain ⟨i, hi⟩ := hslice (signEuclidVertex x)
    (signEuclidVertex (Function.update x h (!x h)))
    (isSignCubeEdge_signEuclidVertex_update x h)
  refine ⟨i, ?_⟩
  simpa [signEuclidVertex_apply, Matrix.bangSignVec_apply] using hi

end HyperplaneWiggle

/-! ### Coordinate Mid-Hyperplane Witness and Two-Dimensional Obstruction -/

section Witnesses

/-- Over any finite coordinate type `ι`, the `|ι|` coordinate mid-hyperplanes `{x_i = 0}`
slice all edges of `{-1, 1}^ι` and have exact cardinality `Fintype.card ι`. -/
theorem exists_signSlicesAllEdges_card_eq_fintype {ι : Type*} [Fintype ι] :
    ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι)),
      SignSlicesAllEdges ℋ ∧ ℋ.card = Fintype.card ι := by
  classical
  let mid : ι → AffineSubspace ℝ (EuclideanSpace ℝ ι) :=
    fun i ↦ AffineSubspace.innerEqHyperplane (EuclideanSpace.single i 1) 0
  have hsingle_ne : ∀ i : ι, (EuclideanSpace.single i (1 : ℝ)) ≠ 0 := fun i h0 ↦ by
    have h1 : (EuclideanSpace.single i (1 : ℝ)) i = 0 := by simp [h0]
    simp at h1
  have hinner_single : ∀ (i : ι) (v : EuclideanSpace ℝ ι),
      ⟪EuclideanSpace.single i (1 : ℝ), v⟫ = v i := fun i v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
    · have h0 : (EuclideanSpace.single i (1 : ℝ)) j = 0 := by simp [hj]
      change v j * (EuclideanSpace.single i (1 : ℝ)) j = 0
      rw [h0, mul_zero]
    · have h1 : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by simp
      change v i * (EuclideanSpace.single i (1 : ℝ)) i = v i
      rw [h1, mul_one]
  have hinj : Function.Injective mid := fun i j hij ↦ by
    by_contra hne
    let p : EuclideanSpace ℝ ι :=
      WithLp.toLp 2 (fun k ↦ if k = i then (0 : ℝ) else 1)
    have hp_i : p ∈ mid i := by
      rw [← SetLike.mem_coe, AffineSubspace.innerEqHyperplane_def, Set.mem_ofPred_eq,
        hinner_single]
      simp [p]
    have hp_j : p ∈ mid j := hij ▸ hp_i
    rw [← SetLike.mem_coe, AffineSubspace.innerEqHyperplane_def, Set.mem_ofPred_eq,
      hinner_single] at hp_j
    have hp_one : p j = 1 := by simp [p, Ne.symm hne]
    linarith
  refine ⟨Finset.univ.image mid, ⟨fun H hH ↦ ?_, fun v v' hedge ↦ ?_⟩, ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    exact AffineSubspace.isHyperplane_innerEqHyperplane (hsingle_ne i) 0
  · have hne := hedge.ne
    obtain ⟨hv, i, rfl⟩ := isSignCubeEdge_iff_exists_signFlipCoord.mp hedge
    refine ⟨mid i, Finset.mem_image_of_mem mid (Finset.mem_univ i), ?_⟩
    rw [BooleanCube.slicesEdge_innerEqHyperplane_iff hne, hinner_single, hinner_single,
      signFlipCoord_apply_self]
    rcases hv i with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- For every `n : ℕ`, the `n` coordinate mid-hyperplanes `{x_i = 0}` slice all edges of
`{-1, 1}^n` and have exact cardinality `n`. -/
theorem exists_signSlicesAllEdges_card_eq (n : ℕ) :
    ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))),
      SignSlicesAllEdges ℋ ∧ ℋ.card = n := by
  simpa using exists_signSlicesAllEdges_card_eq_fintype (ι := Fin n)

/-- Whenever `2 ≤ Fintype.card ι`, every family `ℋ` slicing all sign-cube edges of `{-1, 1}^ι`
has cardinality at least `2`. -/
theorem two_le_card_of_signSlicesAllEdges_fintype {ι : Type*} [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ ι))}
    (h : SignSlicesAllEdges ℋ) : 2 ≤ ℋ.card := by
  have hbool := BooleanCube.two_le_card_of_slicesAllEdges hι
    (signSlicesAllEdges_iff_booleanCube.mp h)
  simpa only [Finset.card_map] using hbool

/-- Whenever `2 ≤ n`, every family `ℋ` slicing all sign-cube edges of `{-1, 1}^n` has
cardinality at least `2`. -/
theorem two_le_card_of_signSlicesAllEdges {n : ℕ} (hn : 2 ≤ n)
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))}
    (h : SignSlicesAllEdges ℋ) : 2 ≤ ℋ.card :=
  two_le_card_of_signSlicesAllEdges_fintype (by simpa using hn) h

end Witnesses

end Papers.arxiv_2510_16592
