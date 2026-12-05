module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Sun, Zhenghe Zhang, "Equivalent
   Conditions for Domination of $\mathrm{M}(2,\mathbb{C})$-sequences", arXiv:2501.15940,
   https://arxiv.org/abs/2501.15940, DOI: https://doi.org/10.3934/dcds.2025128. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Basic
public import PaperLib.Topology.ComplexProjectiveSpace.Projectivization
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Metric

/-!
# Complex Projective Line $\mathbb{CP}^1$, Chordal Metric, and $\mathrm{M}(2, \mathbb{C})$ Action

This module sets up the Section 2 geometric apparatus on $\mathbb{CP}^1$ matching
`main.tex` (`\label{eq:DistonCP1}`–`\label{eq:Unitary_pre_d}`,
`arXiv:2501.15940`) on top of `TauCeti.ComplexProjectiveSpace 1` and its Hermitian/chordal geometry
from `PaperLib.Topology.ComplexProjectiveSpace`:

1. **Affine coordinates and the factor-2 chordal metric (`CP1`, `cp1Affine`, `cp1Infty`,
   `cp1Dist`)**: identifies $z \in \mathbb{C}$ with `affineParam 0 (fun _ ↦ z)`, $\infty$ with
   `affineParam 1 (fun _ ↦ 0)`, and equips $\mathbb{CP}^1$ with the paper's metric
   `cp1Dist p q = 2 * chordalDist p q` taking values in $[0, 2]$, matching
   `\eqref{eq:DistonCP1}` and `2 * ‖det(u, v)‖ / (‖u‖ * ‖v‖)` (`\eqref{eq:Dist_to_Det}`).
2. **Projective orthogonal complement (`cp1Perp`) and orthonormal frames**: defines the involutive
   self-isometry $p \mapsto p^\perp$ (`\eqref{eq:orth_prev_dist}`) and orthonormal basis expansions
   linking expansion coefficients to `cp1Dist`.
3. **Invariant subspaces and projective action of $2 \times 2$ complex matrices (`LineInvariant`,
   `matAct`)**: characterizes subspace invariance `B · L_p ⊆ L_q` for all $2 \times 2$ matrices
   (singular or invertible), derives the projective distortion identity
   (`\eqref{eq:matrix_change_d}`), and establishes unitary isometry invariance
   (`\eqref{eq:Unitary_pre_d}`).

## Main declarations

* `Papers.«arxiv-2501.15940».Mat2ℂ`, `Papers.«arxiv-2501.15940».CP1`,
  `Papers.«arxiv-2501.15940».cp1Affine`, `Papers.«arxiv-2501.15940».cp1Zero`,
  `Papers.«arxiv-2501.15940».cp1Infty`: canonical ambient types and affine parametrization of
  $\mathbb{CP}^1 = \mathbb{C} \cup \{\infty\}$.
* `Papers.«arxiv-2501.15940».cp1Dist`, `cp1Dist_affine_affine`, `cp1Dist_affine_infty`,
  `cp1Dist_ofNeZero`, `cp1Dist_mk`, `cp1Dist_eq_two_iff`: factor-2 chordal metric on
  $\mathbb{CP}^1$, affine formulas, and 2×2 determinant identities.
* `Papers.«arxiv-2501.15940».cp1Perp`, `cp1Perp_cp1Perp`, `cp1Dist_cp1Perp`,
  `isOrthogonal_cp1Perp`, `unit_decomp_of_unit_mem_lineSubmodule`: projective orthogonal
  involution and unit-sphere orthogonal frame expansion.
* `Papers.«arxiv-2501.15940».LineInvariant`, `Papers.«arxiv-2501.15940».NotInKernel`,
  `Papers.«arxiv-2501.15940».matAct`, `cp1Dist_matAct`, `cp1Dist_unitary_matAct`: matrix
  invariance, projective distortion formula, and unitary invariance.

## Source correspondence

Citing `main.tex` (`arXiv:2501.15940`, Section 2):
* `\eqref{eq:DistonCP1}`: `cp1Dist`, `cp1Dist_affine_affine`, `cp1Dist_affine_infty`.
* `\eqref{eq:Dist_to_Det}` & `\eqref{eq:Dist_to_Det2}`: `colMat`, `cp1Dist_ofNeZero`,
  `cp1Dist_mk`.
* `\eqref{eq:orth_prev_dist}`: `cp1Perp`, `cp1Dist_cp1Perp`, `cp1Perp_cp1Perp`.
* `\eqref{eq:DistofComplexLine}`: `cp1Dist` on `CP1` via
  `TauCeti.ComplexProjectiveSpace.lineSubmodule`.
* `\eqref{eq:matrix_change_d}` & `\eqref{eq:Unitary_pre_d}`: `matAct`, `cp1Dist_matAct`,
  `cp1Dist_unitary_matAct`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Metric Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2501_15940

open TauCeti.ComplexProjectiveSpace

/-- Canonical type of $2 \times 2$ complex matrices equipped with the $\ell^2$ operator norm. -/
abbrev Mat2ℂ : Type := Matrix (Fin 2) (Fin 2) ℂ

/-- Canonical complex projective line $\mathbb{CP}^1$. -/
abbrev CP1 : Type := TauCeti.ComplexProjectiveSpace 1

/-- Standard complex affine chart embedding $z \in \mathbb{C} \mapsto [1 : z] \in \mathbb{CP}^1$. -/
def cp1Affine (z : ℂ) : CP1 :=
  affineParam 0 (fun _ : Fin 1 ↦ z)

/-- Unfolding identity for `cp1Affine`. -/
theorem cp1Affine_def (z : ℂ) :
    cp1Affine z = affineParam 0 (fun _ : Fin 1 ↦ z) := by
  rfl

/-- Origin $[1 : 0] \in \mathbb{CP}^1$. -/
def cp1Zero : CP1 :=
  affineParam 0 (fun _ : Fin 1 ↦ (0 : ℂ))

/-- Unfolding identity for `cp1Zero`. -/
theorem cp1Zero_def : cp1Zero = affineParam 0 (fun _ : Fin 1 ↦ (0 : ℂ)) := by
  rfl

/-- Point at infinity $[0 : 1] \in \mathbb{CP}^1$. -/
def cp1Infty : CP1 :=
  affineParam 1 (fun _ : Fin 1 ↦ (0 : ℂ))

/-- Unfolding identity for `cp1Infty`. -/
theorem cp1Infty_def : cp1Infty = affineParam 1 (fun _ : Fin 1 ↦ (0 : ℂ)) := by
  rfl

/-- `cp1Zero` coincides with `cp1Affine 0` and `basePoint 1`. -/
@[simp, grind =]
theorem cp1Zero_eq_cp1Affine : cp1Zero = cp1Affine 0 := by
  rfl

/-- `cp1Zero` coincides with `basePoint 1`. -/
theorem cp1Zero_eq_basePoint : cp1Zero = basePoint 1 := by
  have hp : basePoint 1 ∈ affineOpen (0 : Fin 2) := by
    rw [basePoint_def, mk_mem_affineOpen_iff]
    simp
  have hr : (fun j : Fin 1 ↦ ratio (0 : Fin 2) (Fin.succAbove 0 j) (basePoint 1)) =
      fun _ ↦ (0 : ℂ) := by
    ext j
    fin_cases j
    simp [basePoint_def]
  rw [cp1Zero_def, ← hr, affineParam_ratio 0 hp]

/-- `cp1Affine` is continuous on $\mathbb{C}$. -/
@[continuity, fun_prop]
theorem continuous_cp1Affine : Continuous cp1Affine := by
  refine (continuous_affineParam 0).comp ?_
  exact continuous_pi fun _ ↦ continuous_id

/-- `cp1Affine z` equals `ofNeZero (WithLp.toLp 2 ![1, z])`. -/
theorem cp1Affine_eq_ofNeZero (z : ℂ) :
    cp1Affine z =
      ofNeZero (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun _ : Fin 1 ↦ z)))
        (by
          intro h
          simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h) := by
  obtain ⟨w, hw⟩ := mk_surjective 1 (cp1Affine z)
  have hmem : mk 1 w ∈ affineOpen (0 : Fin 2) := by
    rw [hw, cp1Affine_def, affineParam_mem_affineOpen_iff]; simp
  have hw0 : (w : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 := (mk_mem_affineOpen_iff 0 w).1 hmem
  have hw1 : (w : EuclideanSpace ℂ (Fin 2)) 1 / (w : EuclideanSpace ℂ (Fin 2)) 0 = z := by
    have h := ratio_mk (n := 1) 0 1 w
    rw [hw, cp1Affine_def, ratio_affineParam] at h
    simpa using h.symm
  have hsc : (w : EuclideanSpace ℂ (Fin 2)) =
      (w : EuclideanSpace ℂ (Fin 2)) 0 •
        WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun _ : Fin 1 ↦ z)) := by
    ext i
    fin_cases i
    · simp
    · simp [(div_eq_iff hw0).1 hw1, mul_comm]
  rw [← hw, ← ofNeZero_coe_sphere w, ofNeZero_eq_ofNeZero_iff]
  exact ⟨(w : EuclideanSpace ℂ (Fin 2)) 0, hw0, hsc.symm⟩

/-- `cp1Infty` equals `ofNeZero (EuclideanSpace.single 1 1)`. -/
theorem cp1Infty_eq_ofNeZero :
    cp1Infty = ofNeZero (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) (by simp) := by
  obtain ⟨w, hw⟩ := mk_surjective 1 cp1Infty
  have hmem : mk 1 w ∈ affineOpen (1 : Fin 2) := by
    rw [hw, cp1Infty_def, affineParam_mem_affineOpen_iff]; simp
  have hw1 : (w : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0 := (mk_mem_affineOpen_iff 1 w).1 hmem
  have hw0 : (w : EuclideanSpace ℂ (Fin 2)) 0 = 0 := by
    have h := ratio_mk (n := 1) 1 0 w
    rw [hw, cp1Infty_def, ratio_affineParam] at h
    simp at h
    exact (div_eq_zero_iff.1 h.symm).resolve_right hw1
  have hsc : (w : EuclideanSpace ℂ (Fin 2)) =
      (w : EuclideanSpace ℂ (Fin 2)) 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
    ext i
    fin_cases i <;> simp [hw0]
  rw [← hw, ← ofNeZero_coe_sphere w, ofNeZero_eq_ofNeZero_iff]
  exact ⟨(w : EuclideanSpace ℂ (Fin 2)) 1, hw1, hsc.symm⟩

/-- Every point of $\mathbb{CP}^1$ is either `cp1Affine z` for some $z \in \mathbb{C}$ or
`cp1Infty`. -/
theorem eq_cp1Affine_or_eq_cp1Infty (p : CP1) :
    (∃ z : ℂ, p = cp1Affine z) ∨ p = cp1Infty := by
  by_cases hp : p ∈ affineOpen (0 : Fin 2)
  · refine Or.inl ⟨ratio 0 1 p, ?_⟩
    conv_lhs => rw [← affineParam_ratio 0 hp]
    rw [cp1Affine_def]
    congr 1
    ext j
    fin_cases j
    rfl
  · refine Or.inr ?_
    obtain ⟨w, rfl⟩ := mk_surjective 1 p
    have hw0 : (w : EuclideanSpace ℂ (Fin 2)) 0 = 0 := by
      simpa [mk_mem_affineOpen_iff] using hp
    have hw1 : (w : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0 := by
      intro h1
      have hzero : (w : EuclideanSpace ℂ (Fin 2)) = 0 := by
        ext i; fin_cases i <;> simp [hw0, h1]
      exact ne_zero_of_mem_unit_sphere w hzero
    have hsc : (w : EuclideanSpace ℂ (Fin 2)) =
        (w : EuclideanSpace ℂ (Fin 2)) 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
      ext i; fin_cases i <;> simp [hw0]
    rw [cp1Infty_eq_ofNeZero, ← ofNeZero_coe_sphere w, ofNeZero_eq_ofNeZero_iff]
    exact ⟨(w : EuclideanSpace ℂ (Fin 2)) 1, hw1, hsc.symm⟩

/-! ### 1. Factor-2 chordal metric on $\mathbb{CP}^1$ and determinant identities -/

section Distance

/-- The spherical/chordal metric on $\mathbb{CP}^1$ used in Sun–Zhang, equal to twice
`TauCeti.ComplexProjectiveSpace.chordalDist`. -/
def cp1Dist (p q : CP1) : ℝ :=
  2 * chordalDist p q

/-- Unfolding identity for `cp1Dist`. -/
theorem cp1Dist_def (p q : CP1) : cp1Dist p q = 2 * chordalDist p q := by
  rfl

/-- Distance from any point of $\mathbb{CP}^1$ to itself is `0`. -/
@[simp, grind =]
theorem cp1Dist_self (p : CP1) : cp1Dist p p = 0 := by
  simp [cp1Dist_def]

/-- `cp1Dist` is symmetric. -/
theorem cp1Dist_comm (p q : CP1) : cp1Dist p q = cp1Dist q p := by
  simp only [cp1Dist_def, chordalDist_comm]

/-- `cp1Dist` is nonnegative. -/
theorem cp1Dist_nonneg (p q : CP1) : 0 ≤ cp1Dist p q := by
  exact mul_nonneg (by norm_num) (chordalDist_nonneg p q)

/-- `cp1Dist` is bounded above by `2`. -/
theorem cp1Dist_le_two (p q : CP1) : cp1Dist p q ≤ 2 := by
  linarith [chordalDist_le_one p q, cp1Dist_def p q]

/-- `cp1Dist p q = 0` if and only if `p = q`. -/
@[simp, grind =]
theorem cp1Dist_eq_zero_iff {p q : CP1} : cp1Dist p q = 0 ↔ p = q := by
  rw [cp1Dist_def, mul_eq_zero]
  simp

/-- `0 < cp1Dist p q` if and only if `p ≠ q`. -/
theorem cp1Dist_pos_iff {p q : CP1} : 0 < cp1Dist p q ↔ p ≠ q := by
  rw [cp1Dist_def, mul_pos_iff_of_pos_left two_pos, chordalDist_pos_iff]

/-- Maximal `cp1Dist` characterizes projective orthogonality: `cp1Dist p q = 2 ↔ IsOrthogonal p q`.
-/
@[simp, grind =]
theorem cp1Dist_eq_two_iff {p q : CP1} : cp1Dist p q = 2 ↔ IsOrthogonal p q := by
  rw [cp1Dist_def, ← chordalDist_eq_one_iff]
  constructor <;> intro h <;> linarith

/-- Triangle inequality for `cp1Dist`. -/
theorem cp1Dist_triangle (p q r : CP1) : cp1Dist p r ≤ cp1Dist p q + cp1Dist q r := by
  simp only [cp1Dist_def]
  linarith [chordalDist_triangle p q r]

/-- Reverse triangle inequality for `cp1Dist`. -/
theorem abs_cp1Dist_sub_le (p q r : CP1) :
    |cp1Dist p r - cp1Dist q r| ≤ cp1Dist p q := by
  refine abs_le.2 ⟨?_, ?_⟩
  · have h := cp1Dist_triangle q p r
    rw [cp1Dist_comm q p] at h
    linarith
  · linarith [cp1Dist_triangle p q r]

/-- Joint continuity of `cp1Dist` on $\mathbb{CP}^1 \times \mathbb{CP}^1$. -/
@[continuity, fun_prop]
theorem continuous_cp1Dist : Continuous (fun pq : CP1 × CP1 ↦ cp1Dist pq.1 pq.2) := by
  exact continuous_const.mul (continuous_chordalDist (n := 1))

/-- Unitary matrices in `U(2)` act isometrically on `CP1` with respect to `cp1Dist`. -/
@[simp, grind =]
theorem cp1Dist_smul (U : unitaryGroup (Fin 2) ℂ) (p q : CP1) :
    cp1Dist (U • p) (U • q) = cp1Dist p q := by
  simp only [cp1Dist_def, chordalDist_smul]

/-- The $2 \times 2$ complex matrix whose columns are two vectors $u, v \in \mathbb{C}^2$. -/
def colMat (u v : EuclideanSpace ℂ (Fin 2)) : Mat2ℂ :=
  Matrix.of fun i j ↦ if j = 0 then u i else v i

/-- Unfolding identity for `colMat`. -/
theorem colMat_def (u v : EuclideanSpace ℂ (Fin 2)) :
    colMat u v = Matrix.of fun i j ↦ if j = 0 then u i else v i := by
  rfl

/-- Entries of `colMat u v`. -/
@[simp, grind =]
theorem colMat_apply (u v : EuclideanSpace ℂ (Fin 2)) (i j : Fin 2) :
    colMat u v i j = if j = 0 then u i else v i := by
  rfl

/-- Determinant of `colMat u v` is `u 0 * v 1 - v 0 * u 1`. -/
theorem det_colMat (u v : EuclideanSpace ℂ (Fin 2)) :
    (colMat u v).det = u 0 * v 1 - v 0 * u 1 := by
  rw [Matrix.det_fin_two]
  simp [colMat_apply]

/-- Left multiplication by a $2 \times 2$ matrix acts on column vectors of `colMat`. -/
theorem mul_colMat (A : Mat2ℂ) (u v : EuclideanSpace ℂ (Fin 2)) :
    A * colMat u v = colMat (A.toEuclideanLin u) (A.toEuclideanLin v) := by
  ext i j
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, toEuclideanLin, mulVec, dotProduct]

private lemma norm_det_colMat_sq (u v : EuclideanSpace ℂ (Fin 2)) :
    ‖(colMat u v).det‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖inner ℂ u v‖ ^ 2 := by
  have hu : ‖u‖ ^ 2 = Complex.normSq (u 0) + Complex.normSq (u 1) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Complex.normSq_eq_norm_sq]
  have hv : ‖v‖ ^ 2 = Complex.normSq (v 0) + Complex.normSq (v 1) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Complex.normSq_eq_norm_sq]
  have huv : ‖inner ℂ u v‖ ^ 2 =
      Complex.normSq (starRingEnd ℂ (u 0) * v 0 + starRingEnd ℂ (u 1) * v 1) := by
    rw [← Complex.normSq_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have hdet : ‖(colMat u v).det‖ ^ 2 = Complex.normSq (u 0 * v 1 - v 0 * u 1) := by
    rw [← Complex.normSq_eq_norm_sq, det_colMat]
  rw [hdet, hu, hv, huv]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Determinant formula for `cp1Dist` on nonzero representatives (`\eqref{eq:Dist_to_Det}`):
$d([u], [v]) = \frac{2 \lvert\det(u, v)\rvert}{\|u\| \cdot \|v\|}$. -/
theorem cp1Dist_ofNeZero {u v : EuclideanSpace ℂ (Fin 2)} (hu : u ≠ 0) (hv : v ≠ 0) :
    cp1Dist (ofNeZero u hu) (ofNeZero v hv) = 2 * ‖(colMat u v).det‖ / (‖u‖ * ‖v‖) := by
  let u₀ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    ⟨NormedSpace.normalize u, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hu)⟩
  let v₀ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    ⟨NormedSpace.normalize v, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hv)⟩
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 : innerNorm (ofNeZero u hu) (ofNeZero v hv) ^ 2 =
      ‖inner ℂ u v‖ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
    rw [ofNeZero_def, ofNeZero_def, innerNorm_mk]
    have hsm : inner ℂ (u₀ : EuclideanSpace ℂ (Fin 2)) (v₀ : EuclideanSpace ℂ (Fin 2)) =
        ((‖u‖⁻¹ * ‖v‖⁻¹ : ℝ) : ℂ) * inner ℂ u v := by
      simp [u₀, v₀, NormedSpace.normalize, inner_smul_left, inner_smul_right,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]
      ring
    rw [hsm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow]
    field_simp [hu_pos.ne', hv_pos.ne']
  have hsq : chordalDist (ofNeZero u hu) (ofNeZero v hv) ^ 2 =
      (‖(colMat u v).det‖ / (‖u‖ * ‖v‖)) ^ 2 := by
    rw [chordalDist_sq, h1, div_pow, mul_pow, norm_det_colMat_sq]
    field_simp [hu_pos.ne', hv_pos.ne']
  have hch : chordalDist (ofNeZero u hu) (ofNeZero v hv) = ‖(colMat u v).det‖ / (‖u‖ * ‖v‖) := by
    nlinarith [chordalDist_nonneg (ofNeZero u hu) (ofNeZero v hv),
      div_nonneg (norm_nonneg (colMat u v).det) (mul_nonneg hu_pos.le hv_pos.le)]
  rw [cp1Dist_def, hch, mul_div_assoc']

/-- Determinant formula on unit vectors (`\eqref{eq:Dist_to_Det2}`):
$d(\pi(u), \pi(v)) = 2 \lvert\det(u, v)\rvert$. -/
@[simp, grind =]
theorem cp1Dist_mk (u v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    cp1Dist (mk 1 u) (mk 1 v) = 2 * ‖(colMat u v).det‖ := by
  have hu : (u : EuclideanSpace ℂ (Fin 2)) ≠ 0 := ne_zero_of_mem_unit_sphere u
  have hv : (v : EuclideanSpace ℂ (Fin 2)) ≠ 0 := ne_zero_of_mem_unit_sphere v
  rw [← ofNeZero_coe_sphere u, ← ofNeZero_coe_sphere v, cp1Dist_ofNeZero hu hv,
    norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, mul_one, div_one]

/-- Explicit affine chordal formula matching `\eqref{eq:DistonCP1}` on finite points:
$d(z, w) = \frac{2\lvert z - w\rvert}{\sqrt{(1 + \lvert z\rvert^2)(1 + \lvert w\rvert^2)}}$. -/
theorem cp1Dist_affine_affine (z w : ℂ) :
    cp1Dist (cp1Affine z) (cp1Affine w) =
      2 * ‖z - w‖ / Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  let vz : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun _ : Fin 1 ↦ z))
  let vw : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun _ : Fin 1 ↦ w))
  have hvz : vz ≠ 0 := by
    intro h; simpa [vz] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
  have hvw : vw ≠ 0 := by
    intro h; simpa [vw] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
  have hz_eq : cp1Affine z = ofNeZero vz hvz := cp1Affine_eq_ofNeZero z
  have hw_eq : cp1Affine w = ofNeZero vw hvw := cp1Affine_eq_ofNeZero w
  have hnz : ‖vz‖ = Real.sqrt (1 + ‖z‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [vz]
  have hnw : ‖vw‖ = Real.sqrt (1 + ‖w‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [vw]
  have hdet : (colMat vz vw).det = w - z := by
    rw [det_colMat]
    simp [vz, vw]
  rw [hz_eq, hw_eq, cp1Dist_ofNeZero hvz hvw, hdet, norm_sub_rev w z, hnz, hnw,
    ← Real.sqrt_mul (by positivity)]

/-- Explicit affine chordal formula against infinity (`\eqref{eq:DistonCP1}`):
$d(z, \infty) = \frac{2}{\sqrt{1 + \lvert z\rvert^2}}$. -/
theorem cp1Dist_affine_infty (z : ℂ) :
    cp1Dist (cp1Affine z) cp1Infty = 2 / Real.sqrt (1 + ‖z‖ ^ 2) := by
  let vz : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun _ : Fin 1 ↦ z))
  have hvz : vz ≠ 0 := by
    intro h; simpa [vz] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
  have hnz : ‖vz‖ = Real.sqrt (1 + ‖z‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [vz]
  have hdet : (colMat vz (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))).det = 1 := by
    rw [det_colMat]
    simp [vz]
  rw [cp1Affine_eq_ofNeZero z, cp1Infty_eq_ofNeZero, cp1Dist_ofNeZero hvz (by simp), hdet,
    norm_one, mul_one, hnz, show ‖EuclideanSpace.single (1 : Fin 2) (1 : ℂ)‖ = 1 by simp, mul_one]

end Distance

/-! ### 2. Projective orthogonal complement and unit-vector expansions -/

section OrthogonalComplement

/-- Standard Hermitian orthogonal rotation
$v = (v_0, v_1) \mapsto (-\overline{v_1}, \overline{v_0})$ on $\mathbb{C}^2$. -/
def vecPerp (v : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (fun i ↦ if i = 0 then -conj (v 1) else conj (v 0))

/-- Unfolding identity for `vecPerp`. -/
theorem vecPerp_def (v : EuclideanSpace ℂ (Fin 2)) :
    vecPerp v = WithLp.toLp 2 (fun i ↦ if i = 0 then -conj (v 1) else conj (v 0)) := by
  rfl

/-- Coordinates of `vecPerp`. -/
@[simp, grind =]
theorem vecPerp_zero (v : EuclideanSpace ℂ (Fin 2)) : vecPerp v 0 = -conj (v 1) := by
  rfl

/-- Coordinates of `vecPerp`. -/
@[simp, grind =]
theorem vecPerp_one (v : EuclideanSpace ℂ (Fin 2)) : vecPerp v 1 = conj (v 0) := by
  rfl

/-- `vecPerp` preserves Euclidean norm. -/
@[simp, grind =]
theorem norm_vecPerp (v : EuclideanSpace ℂ (Fin 2)) : ‖vecPerp v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [add_comm]

/-- `vecPerp v` is orthogonal to `v`. -/
@[simp]
theorem inner_vecPerp_self (v : EuclideanSpace ℂ (Fin 2)) : inner ℂ v (vecPerp v) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply', vecPerp_zero, vecPerp_one]
  ring

/-- `vecPerp` is conjugate-linear under scalar multiplication. -/
@[simp, grind =]
theorem vecPerp_smul (c : ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    vecPerp (c • v) = conj c • vecPerp v := by
  ext i
  fin_cases i <;> simp [map_mul]

/-- Double `vecPerp` gives `-v`. -/
@[simp, grind =]
theorem vecPerp_vecPerp (v : EuclideanSpace ℂ (Fin 2)) : vecPerp (vecPerp v) = -v := by
  ext i
  fin_cases i <;> simp

/-- `det(v, vecPerp v) = ‖v‖²` in norm; explicitly `det(v, vecPerp v) = 1` for unit `v`. -/
theorem det_colMat_vecPerp (v : EuclideanSpace ℂ (Fin 2)) :
    (colMat v (vecPerp v)).det = (‖v‖ ^ 2 : ℝ) := by
  rw [det_colMat, vecPerp_zero, vecPerp_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Complex.ofReal_add]
  have h0 : v 0 * conj (v 0) = (‖v 0‖ ^ 2 : ℝ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 : v 1 * conj (v 1) = (‖v 1‖ ^ 2 : ℝ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  linear_combination h0 + h1

/-- Orthogonal complement map `z ↦ z^⊥` on $\mathbb{CP}^1$. -/
def cp1Perp : CP1 → CP1 :=
  TauCeti.ComplexProjectiveSpace.lift 1
    (fun v ↦ mk 1 ⟨vecPerp v.1, mem_sphere_zero_iff_norm.2 <| by
      rw [norm_vecPerp, norm_eq_of_mem_sphere v]⟩)
    (fun c v ↦ by
      have hc : ‖conj (c : ℂ)‖ = 1 := by
        rw [Complex.norm_conj, norm_eq_of_mem_sphere c]
      let c' : sphere (0 : ℂ) 1 := ⟨conj (c : ℂ), mem_sphere_zero_iff_norm.2 hc⟩
      have hvec : (⟨vecPerp (c • v).1, mem_sphere_zero_iff_norm.2 <| by
          rw [norm_vecPerp, norm_eq_of_mem_sphere (c • v)]⟩ :
          sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) =
          c' • ⟨vecPerp v.1, mem_sphere_zero_iff_norm.2 <| by
            rw [norm_vecPerp, norm_eq_of_mem_sphere v]⟩ := by
        ext i
        simp [TauCeti.Sphere.coe_sphere_smul, vecPerp_smul, c']
      rw [hvec, mk_smul])

/-- Unfolding identity for `cp1Perp`. -/
theorem cp1Perp_def (p : CP1) :
    cp1Perp p =
      TauCeti.ComplexProjectiveSpace.lift 1
        (fun v ↦ mk 1 ⟨vecPerp v.1, mem_sphere_zero_iff_norm.2 <| by
          rw [norm_vecPerp, norm_eq_of_mem_sphere v]⟩)
        (fun c v ↦ by
          have hc : ‖conj (c : ℂ)‖ = 1 := by
            rw [Complex.norm_conj, norm_eq_of_mem_sphere c]
          let c' : sphere (0 : ℂ) 1 := ⟨conj (c : ℂ), mem_sphere_zero_iff_norm.2 hc⟩
          have hvec : (⟨vecPerp (c • v).1, mem_sphere_zero_iff_norm.2 <| by
              rw [norm_vecPerp, norm_eq_of_mem_sphere (c • v)]⟩ :
              sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) =
              c' • ⟨vecPerp v.1, mem_sphere_zero_iff_norm.2 <| by
                rw [norm_vecPerp, norm_eq_of_mem_sphere v]⟩ := by
            ext i
            simp [TauCeti.Sphere.coe_sphere_smul, vecPerp_smul, c']
          rw [hvec, mk_smul]) p := by
  rfl

/-- Evaluation of `cp1Perp` on unit-sphere representatives. -/
@[simp, grind =]
theorem cp1Perp_mk (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    cp1Perp (mk 1 v) = mk 1 ⟨vecPerp v.1, mem_sphere_zero_iff_norm.2 <| by
      rw [norm_vecPerp, norm_eq_of_mem_sphere v]⟩ := by
  rw [cp1Perp_def, TauCeti.ComplexProjectiveSpace.lift_mk]

/-- Evaluation of `cp1Perp` on nonzero vectors via `ofNeZero`. -/
@[simp, grind =]
theorem cp1Perp_ofNeZero {v : EuclideanSpace ℂ (Fin 2)} (hv : v ≠ 0) :
    cp1Perp (ofNeZero v hv) =
      ofNeZero (vecPerp v) (fun h ↦ hv (norm_eq_zero.1 <| by
        simpa [norm_vecPerp] using congrArg norm h)) := by
  rw [ofNeZero_def, cp1Perp_mk, ofNeZero_def]
  congr 1
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [NormedSpace.normalize, Complex.real_smul]

/-- `cp1Perp p` is projectively orthogonal to `p`. -/
@[simp]
theorem isOrthogonal_cp1Perp (p : CP1) : IsOrthogonal p (cp1Perp p) := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v => simp [isOrthogonal_mk_iff]

/-- Distance from any point $p \in \mathbb{CP}^1$ to $p^\perp$ equals `2`. -/
@[simp, grind =]
theorem cp1Dist_cp1Perp_self (p : CP1) : cp1Dist p (cp1Perp p) = 2 := by
  rw [cp1Dist_eq_two_iff]
  exact isOrthogonal_cp1Perp p

/-- `cp1Perp` is an involution on $\mathbb{CP}^1$. -/
@[simp, grind =]
theorem cp1Perp_cp1Perp (p : CP1) : cp1Perp (cp1Perp p) = p := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [cp1Perp_mk, cp1Perp_mk]
    let negOne : sphere (0 : ℂ) 1 := ⟨(-1 : ℂ), by simp⟩
    have hv : (⟨vecPerp (vecPerp v.1), mem_sphere_zero_iff_norm.2 <| by
        simp [norm_eq_of_mem_sphere v]⟩ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) =
        negOne • v := by
      ext i
      simp [TauCeti.Sphere.coe_sphere_smul, negOne]
    rw [hv, mk_smul]

private lemma unit_decomp_vec {ep w : EuclideanSpace ℂ (Fin 2)} (hep_norm : ‖ep‖ = 1) :
    w = inner ℂ ep w • ep + inner ℂ (vecPerp ep) w • vecPerp ep := by
  have hnorm_ep : conj (ep 0) * ep 0 + conj (ep 1) * ep 1 = 1 := by
    have h := EuclideanSpace.norm_sq_eq ep
    rw [hep_norm, one_pow, Fin.sum_univ_two] at h
    have h0 : conj (ep 0) * ep 0 = ((‖ep 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : conj (ep 1) * ep 1 = ((‖ep 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hr : ‖ep 0‖ ^ 2 + ‖ep 1‖ ^ 2 = 1 := by linarith
    calc conj (ep 0) * ep 0 + conj (ep 1) * ep 1
        = ((‖ep 0‖ ^ 2 : ℝ) : ℂ) + ((‖ep 1‖ ^ 2 : ℝ) : ℂ) := by rw [h0, h1]
      _ = ((‖ep 0‖ ^ 2 + ‖ep 1‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_add]
      _ = 1 := by rw [hr, Complex.ofReal_one]
  ext j
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply', vecPerp_zero, vecPerp_one,
      map_neg, Complex.conj_conj]
    calc w 0 = w 0 * (conj (ep 0) * ep 0 + conj (ep 1) * ep 1) := by rw [hnorm_ep, mul_one]
      _ = _ := by ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply', vecPerp_zero, vecPerp_one,
      map_neg, Complex.conj_conj]
    calc w 1 = w 1 * (conj (ep 0) * ep 0 + conj (ep 1) * ep 1) := by rw [hnorm_ep, mul_one]
      _ = _ := by ring

/-- Every point orthogonal to `p` in $\mathbb{CP}^1$ equals `cp1Perp p`. -/
theorem eq_cp1Perp_of_isOrthogonal {p q : CP1} (h : IsOrthogonal p q) : q = cp1Perp p := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q using TauCeti.ComplexProjectiveSpace.inductionOn with | h w => ?_
  rw [isOrthogonal_mk_iff] at h
  rw [cp1Perp_mk, mk_eq_mk_iff]
  have hc_vec : w.1 = inner ℂ (vecPerp v.1) w.1 • vecPerp v.1 := by
    have hdec := unit_decomp_vec (w := w.1) (norm_eq_of_mem_sphere v)
    have h0 : inner ℂ (v : EuclideanSpace ℂ (Fin 2)) w.1 = 0 := h
    rw [h0, zero_smul, zero_add] at hdec
    exact hdec
  have hc_norm : ‖inner ℂ (vecPerp v.1) w.1‖ = 1 := by
    have := congrArg norm hc_vec
    rw [norm_eq_of_mem_sphere w, norm_smul, norm_vecPerp, norm_eq_of_mem_sphere v, mul_one] at this
    exact this.symm
  refine ⟨⟨inner ℂ (vecPerp v.1) w.1, mem_sphere_zero_iff_norm.2 hc_norm⟩,
    Subtype.ext ?_⟩
  exact hc_vec.symm

/-- The orthogonal complement involution $p \mapsto p^\perp$ preserves `cp1Dist`
(`\eqref{eq:orth_prev_dist}`). -/
@[simp, grind =]
theorem cp1Dist_cp1Perp (p q : CP1) : cp1Dist (cp1Perp p) (cp1Perp q) = cp1Dist p q := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q using TauCeti.ComplexProjectiveSpace.inductionOn with | h w => ?_
  rw [cp1Perp_mk, cp1Perp_mk, cp1Dist_mk, cp1Dist_mk]
  have hdet : (colMat (vecPerp v.1) (vecPerp w.1)).det = conj (colMat v.1 w.1).det := by
    simp only [det_colMat, vecPerp_zero, vecPerp_one, map_sub, map_mul]
    ring
  rw [hdet, Complex.norm_conj]

/-- Distance to the orthogonal complement recovers the Hermitian overlap modulus:
`cp1Dist p (cp1Perp q) = 2 * innerNorm p q`. -/
theorem cp1Dist_cp1Perp_right (p q : CP1) :
    cp1Dist p (cp1Perp q) = 2 * innerNorm p q := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q using TauCeti.ComplexProjectiveSpace.inductionOn with | h w => ?_
  rw [cp1Perp_mk, cp1Dist_mk, innerNorm_mk]
  have hdet : (colMat v.1 (vecPerp w.1)).det = inner ℂ w.1 v.1 := by
    rw [det_colMat, vecPerp_zero, vecPerp_one, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply']
    ring
  rw [hdet, norm_inner_symm]

/-- `cp1Perp` is injective. -/
theorem cp1Perp_injective : Function.Injective cp1Perp := fun p q h ↦ by
  simpa only [cp1Perp_cp1Perp] using congrArg cp1Perp h

/-- `cp1Perp` is continuous on $\mathbb{CP}^1$. -/
@[continuity, fun_prop]
theorem continuous_cp1Perp : Continuous cp1Perp := by
  rw [(isOpenQuotientMap_mk 1).isQuotientMap.continuous_iff]
  have heq : (cp1Perp ∘ mk 1) = fun v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
      mk 1 ⟨vecPerp v.1, mem_sphere_zero_iff_norm.2 <| by
        rw [norm_vecPerp, norm_eq_of_mem_sphere v]⟩ := by
    ext v; exact cp1Perp_mk v
  rw [heq]
  refine (continuous_mk 1).comp (Continuous.subtype_mk ?_ _)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact Complex.continuous_conj.comp
        ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val) |>.neg
    · exact Complex.continuous_conj.comp
        ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val))

private lemma unit_decomp_norm_sq {ep w : EuclideanSpace ℂ (Fin 2)}
    (hep_norm : ‖ep‖ = 1) (hw_norm : ‖w‖ = 1) :
    ‖inner ℂ ep w‖ ^ 2 + ‖inner ℂ (vecPerp ep) w‖ ^ 2 = 1 := by
  have hrepr : w = inner ℂ ep w • ep + inner ℂ (vecPerp ep) w • vecPerp ep :=
    unit_decomp_vec hep_norm
  have horth : inner ℂ (inner ℂ ep w • ep) (inner ℂ (vecPerp ep) w • vecPerp ep) = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_vecPerp_self, mul_zero, mul_zero]
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← hrepr, norm_smul, norm_smul, hep_norm, norm_vecPerp, hep_norm, mul_one, mul_one,
    hw_norm] at hsq
  calc ‖inner ℂ ep w‖ ^ 2 + ‖inner ℂ (vecPerp ep) w‖ ^ 2
      = ‖inner ℂ ep w‖ * ‖inner ℂ ep w‖ +
          ‖inner ℂ (vecPerp ep) w‖ * ‖inner ℂ (vecPerp ep) w‖ := by ring
    _ = 1 * 1 := hsq.symm
    _ = 1 := one_mul 1

/-- Given any projective point $p \in \mathbb{CP}^1$, any unit representative $e_p \in L_p$, and any
unit vector $w \in \mathbb{C}^2$, one can decompose $w = c_1 e_p + c_2 e_p^\perp$ with
$\lvert c_1\rvert^2 + \lvert c_2\rvert^2 = 1$, $2\lvert c_2\rvert = d(\pi(w), p)$, and
$2\lvert c_1\rvert = d(\pi(w), p^\perp)$. -/
theorem unit_decomp_of_unit_mem_lineSubmodule {p : CP1}
    {ep : EuclideanSpace ℂ (Fin 2)} (hep_norm : ‖ep‖ = 1) (hep_mem : ep ∈ lineSubmodule p)
    {w : EuclideanSpace ℂ (Fin 2)} (hw_norm : ‖w‖ = 1) :
    ∃ (epPerp : EuclideanSpace ℂ (Fin 2)) (c₁ c₂ : ℂ),
      ‖epPerp‖ = 1 ∧ epPerp ∈ lineSubmodule (cp1Perp p) ∧ inner ℂ ep epPerp = 0 ∧
      w = c₁ • ep + c₂ • epPerp ∧ ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 = 1 ∧
      2 * ‖c₂‖ = cp1Dist (mk 1 ⟨w, mem_sphere_zero_iff_norm.2 hw_norm⟩) p ∧
      2 * ‖c₁‖ = cp1Dist (mk 1 ⟨w, mem_sphere_zero_iff_norm.2 hw_norm⟩) (cp1Perp p) := by
  let epSphere : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    ⟨ep, mem_sphere_zero_iff_norm.2 hep_norm⟩
  have hp_eq : mk 1 epSphere = p := (unit_mem_lineSubmodule_iff epSphere p).1 hep_mem
  let wSphere : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    ⟨w, mem_sphere_zero_iff_norm.2 hw_norm⟩
  refine ⟨vecPerp ep, inner ℂ ep w, inner ℂ (vecPerp ep) w, by simp [hep_norm], ?_,
    inner_vecPerp_self ep, unit_decomp_vec hep_norm, unit_decomp_norm_sq hep_norm hw_norm, ?_, ?_⟩
  · rw [← hp_eq, cp1Perp_mk, lineSubmodule_mk]
    exact Submodule.mem_span_singleton_self _
  · have hpy := unit_decomp_norm_sq hep_norm hw_norm
    have hsq : (2 * ‖inner ℂ (vecPerp ep) w‖) ^ 2 = cp1Dist (mk 1 wSphere) p ^ 2 := by
      rw [cp1Dist_def, mul_pow, mul_pow, chordalDist_sq, ← hp_eq, innerNorm_mk]
      simp only [epSphere, wSphere]
      rw [norm_inner_symm w ep]
      nlinarith
    nlinarith [norm_nonneg (inner ℂ (vecPerp ep) w), cp1Dist_nonneg (mk 1 wSphere) p]
  · rw [cp1Dist_cp1Perp_right, ← hp_eq, innerNorm_mk]
    simp [epSphere, norm_inner_symm]

/-- Existence of a unit representative vector in `lineSubmodule p` for any `p : CP1`. -/
theorem exists_unitVec_mem_lineSubmodule (p : CP1) :
    ∃ e : EuclideanSpace ℂ (Fin 2), ‖e‖ = 1 ∧ e ∈ lineSubmodule p := by
  obtain ⟨v, hv⟩ := mk_surjective 1 p
  refine ⟨v.1, norm_eq_of_mem_sphere v, ?_⟩
  rw [← hv, lineSubmodule_mk]
  exact Submodule.mem_span_singleton_self _

end OrthogonalComplement

/-! ### 3. Subspace invariance, projective action, distortion, and unitary invariance -/

section InvarianceAndAction

/-- A $2 \times 2$ matrix `A` sends projective line `p` into projective line `q` (`A[E_p] ⊆ E_q`),
applicable identically to both invertible and singular matrices. -/
def LineInvariant (A : Mat2ℂ) (p q : CP1) : Prop :=
  (lineSubmodule p).map A.toEuclideanLin ≤ lineSubmodule q

/-- Unfolding identity for `LineInvariant`. -/
theorem lineInvariant_def (A : Mat2ℂ) (p q : CP1) :
    LineInvariant A p q ↔ (lineSubmodule p).map A.toEuclideanLin ≤ lineSubmodule q := by
  rfl

/-- `LineInvariant A p q` holds iff `A.toEuclideanLin v ∈ lineSubmodule q` for every unit vector
`v ∈ lineSubmodule p`. -/
theorem lineInvariant_iff_forall_unit {A : Mat2ℂ} {p q : CP1} :
    LineInvariant A p q ↔
      ∀ v : EuclideanSpace ℂ (Fin 2), ‖v‖ = 1 → v ∈ lineSubmodule p →
        A.toEuclideanLin v ∈ lineSubmodule q := by
  refine ⟨fun h v _ hv ↦ h (Submodule.mem_map_of_mem hv), fun h x hx ↦ ?_⟩
  rw [Submodule.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩
  by_cases hy0 : y = 0
  · subst hy0; simp
  · have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy0
    have hu : ‖(‖y‖⁻¹ : ℂ) • y‖ = 1 := by
      simp [norm_smul, inv_mul_cancel₀ hny]
    have hmem : (‖y‖⁻¹ : ℂ) • y ∈ lineSubmodule p := (lineSubmodule p).smul_mem _ hy
    have hres := h _ hu hmem
    have hsc : y = (‖y‖ : ℂ) • ((‖y‖⁻¹ : ℂ) • y) := by
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hny), one_smul]
    rw [hsc, map_smul]
    exact (lineSubmodule q).smul_mem _ hres

/-- A single nonzero vector in `lineSubmodule p` suffices to test `LineInvariant`. -/
theorem lineInvariant_of_unit_mem {A : Mat2ℂ} {p q : CP1}
    {v : EuclideanSpace ℂ (Fin 2)} (hv_ne : v ≠ 0) (hv_mem : v ∈ lineSubmodule p)
    (hAv : A.toEuclideanLin v ∈ lineSubmodule q) : LineInvariant A p q := by
  have hp : lineSubmodule p = ℂ ∙ v := by
    rw [← (ne_zero_mem_lineSubmodule_iff hv_ne p).1 hv_mem, lineSubmodule_ofNeZero hv_ne]
  rw [lineInvariant_def, hp, Submodule.map_span, Set.image_singleton,
    Submodule.span_singleton_le_iff_mem]
  exact hAv

/-- Subspace invariance composes along matrix multiplication. -/
theorem LineInvariant.comp {A B : Mat2ℂ} {p q r : CP1}
    (hpq : LineInvariant A p q) (hqr : LineInvariant B q r) :
    LineInvariant (B * A) p r := by
  rw [lineInvariant_def] at hpq hqr ⊢
  have hlin : (B * A).toEuclideanLin = B.toEuclideanLin.comp A.toEuclideanLin := by
    ext x i
    simp [toEuclideanLin, Matrix.mulVec_mulVec]
  rw [hlin, Submodule.map_comp]
  exact (Submodule.map_mono hpq).trans hqr

/-- Identity matrix fixes every projective line. -/
@[simp]
theorem lineInvariant_one (p : CP1) : LineInvariant (1 : Mat2ℂ) p p := by
  rw [lineInvariant_def]
  have h1 : (1 : Mat2ℂ).toEuclideanLin = LinearMap.id := by
    ext x i; simp [toEuclideanLin]
  rw [h1, Submodule.map_id]

/-- Projection characterization of `LineInvariant`: `A` maps `L_p` into `L_q` if and only if
`(I - P_q) ∘ A ∘ P_p = 0`. -/
theorem lineInvariant_iff_comp_lineProjection_eq_zero {A : Mat2ℂ} {p q : CP1} :
    LineInvariant A p q ↔
      (1 - (lineProjection q).toLinearMap) ∘ₗ
        A.toEuclideanLin ∘ₗ (lineProjection p).toLinearMap = 0 := by
  constructor
  · intro h
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply, one_apply_eq_self,
      ContinuousLinearMap.coe_coe, LinearMap.zero_apply]
    have hPx : lineProjection p x ∈ lineSubmodule p := by
      rw [← range_lineProjection p]
      exact ⟨x, rfl⟩
    have hAPx : A.toEuclideanLin (lineProjection p x) ∈ lineSubmodule q :=
      h (Submodule.mem_map_of_mem hPx)
    have hfix : lineProjection q (A.toEuclideanLin (lineProjection p x)) =
        A.toEuclideanLin (lineProjection p x) := by
      rw [lineProjection_def]
      exact Submodule.starProjection_eq_self_iff.2 hAPx
    rw [hfix, sub_self]
  · intro h
    rw [lineInvariant_iff_forall_unit]
    intro v _ hv
    have hfixv : lineProjection p v = v := by
      rw [lineProjection_def]
      exact Submodule.starProjection_eq_self_iff.2 hv
    have h0 := congrArg (fun L : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) ↦ L v) h
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply, one_apply_eq_self,
      ContinuousLinearMap.coe_coe, hfixv, LinearMap.zero_apply, sub_eq_zero] at h0
    rw [h0, ← range_lineProjection q]
    exact ⟨A.toEuclideanLin v, rfl⟩

/-- Condition `A · p` is well-defined on $\mathbb{CP}^1$: `lineSubmodule p` is not contained in
`ker A`. -/
def NotInKernel (A : Mat2ℂ) (p : CP1) : Prop :=
  ¬ lineSubmodule p ≤ LinearMap.ker A.toEuclideanLin

/-- Unfolding identity for `NotInKernel`. -/
theorem notInKernel_def (A : Mat2ℂ) (p : CP1) :
    NotInKernel A p ↔ ¬ lineSubmodule p ≤ LinearMap.ker A.toEuclideanLin := by
  rfl

/-- Characterization of `NotInKernel` on any nonzero vector `v ∈ lineSubmodule p`. -/
theorem notInKernel_iff_of_ne_zero {A : Mat2ℂ} {p : CP1} {v : EuclideanSpace ℂ (Fin 2)}
    (hv : v ≠ 0) (hv_mem : v ∈ lineSubmodule p) :
    NotInKernel A p ↔ A.toEuclideanLin v ≠ 0 := by
  have hp : lineSubmodule p = ℂ ∙ v := by
    rw [← (ne_zero_mem_lineSubmodule_iff hv p).1 hv_mem, lineSubmodule_ofNeZero hv]
  rw [notInKernel_def, hp, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]

/-- Any matrix with nonzero determinant satisfies `NotInKernel A p` for all $p \in \mathbb{CP}^1$.
-/
theorem notInKernel_of_det_ne_zero {A : Mat2ℂ} (hA : A.det ≠ 0) (p : CP1) : NotInKernel A p := by
  obtain ⟨v, hv_norm, hv_mem⟩ := exists_unitVec_mem_lineSubmodule p
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  rw [notInKernel_iff_of_ne_zero hv0 hv_mem]
  intro hAv
  have hmul : A *ᵥ v.ofLp = 0 := by
    have := congrArg WithLp.ofLp hAv
    simpa [toEuclideanLin] using this
  have hv_zero : v.ofLp = 0 := Matrix.eq_zero_of_mulVec_eq_zero hA hmul
  exact hv0 (WithLp.ofLp_injective 2 hv_zero)

/-- Projective action $A \cdot p$ of $A \in \mathrm{M}(2, \mathbb{C})$ on $p \in \mathbb{CP}^1$,
agreeing with $\varpi_1(A v)$ whenever $v \in L_p \setminus \{0\}$ satisfies $A v \neq 0$ (and
returning `p` when $L_p \subseteq \ker A$). -/
def matAct (A : Mat2ℂ) (p : CP1) : CP1 :=
  let v := (mk_surjective 1 p).choose
  @dite CP1 (A.toEuclideanLin v.1 ≠ 0) (Classical.propDecidable _)
    (fun hv ↦ ofNeZero (A.toEuclideanLin v.1) hv) (fun _ ↦ p)

/-- On any nonzero representative $v \in L_p$ with $A v \neq 0$, `matAct A p = ofNeZero (A v)`. -/
theorem matAct_eq_ofNeZero {A : Mat2ℂ} {p : CP1} {v : EuclideanSpace ℂ (Fin 2)}
    (hv : v ≠ 0) (hv_mem : v ∈ lineSubmodule p) (hAv : A.toEuclideanLin v ≠ 0) :
    matAct A p = ofNeZero (A.toEuclideanLin v) hAv := by
  classical
  dsimp [matAct]
  let w := (mk_surjective 1 p).choose
  have hw : mk 1 w = p := (mk_surjective 1 p).choose_spec
  have hw_ne : (w : EuclideanSpace ℂ (Fin 2)) ≠ 0 := ne_zero_of_mem_unit_sphere w
  have hw_mem : (w : EuclideanSpace ℂ (Fin 2)) ∈ lineSubmodule p := by
    rw [← hw, lineSubmodule_mk]
    exact Submodule.mem_span_singleton_self _
  have hcol : ∃ c : ℂ, c ≠ 0 ∧ c • v = (w : EuclideanSpace ℂ (Fin 2)) := by
    rw [← ofNeZero_eq_ofNeZero_iff hw_ne hv, ofNeZero_coe_sphere, hw,
      (ne_zero_mem_lineSubmodule_iff hv p).1 hv_mem]
  rcases hcol with ⟨c, hc, hcv⟩
  have hAw : A.toEuclideanLin w.1 ≠ 0 := by
    rw [← hcv, map_smul]
    exact smul_ne_zero hc hAv
  rw [dite_eq_left hAw, ofNeZero_eq_ofNeZero_iff]
  refine ⟨c, hc, ?_⟩
  rw [← map_smul, hcv]

/-- Evaluation of `matAct` on unit-sphere representatives. -/
@[simp]
theorem matAct_mk {A : Mat2ℂ} {v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hv : A.toEuclideanLin v.1 ≠ 0) :
    matAct A (mk 1 v) = ofNeZero (A.toEuclideanLin v.1) hv :=
  matAct_eq_ofNeZero (ne_zero_of_mem_unit_sphere v)
    (by rw [lineSubmodule_mk]; exact Submodule.mem_span_singleton_self _) hv

/-- When `NotInKernel A p`, `LineInvariant A p q` holds iff `matAct A p = q`. -/
theorem lineInvariant_iff_matAct_eq {A : Mat2ℂ} {p q : CP1} (hp : NotInKernel A p) :
    LineInvariant A p q ↔ matAct A p = q := by
  obtain ⟨v, hv_norm, hv_mem⟩ := exists_unitVec_mem_lineSubmodule p
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have hAv : A.toEuclideanLin v ≠ 0 := (notInKernel_iff_of_ne_zero hv0 hv_mem).1 hp
  rw [matAct_eq_ofNeZero hv0 hv_mem hAv]
  constructor
  · intro h
    rw [← ne_zero_mem_lineSubmodule_iff hAv q]
    exact h (Submodule.mem_map_of_mem hv_mem)
  · intro h
    refine lineInvariant_of_unit_mem hv0 hv_mem ?_
    rw [ne_zero_mem_lineSubmodule_iff hAv q]
    exact h

/-- Action of a unitary matrix via `matAct` agrees with the `unitaryGroup` action on `CP1`. -/
@[simp, grind =]
theorem matAct_unitary (U : unitaryGroup (Fin 2) ℂ) (p : CP1) :
    matAct (U : Mat2ℂ) p = U • p := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    have hU : (U : Mat2ℂ).toEuclideanLin v.1 = UnitaryGroup.toLinearIsometryEquiv U v.1 := by
      ext i; simp [toEuclideanLin, UnitaryGroup.toLinearIsometryEquiv_apply]
    have hnormU : ‖(U : Mat2ℂ).toEuclideanLin v.1‖ = 1 := by
      rw [hU, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere v]
    have hv : (U : Mat2ℂ).toEuclideanLin v.1 ≠ 0 := by
      intro h0
      simp [h0] at hnormU
    rw [matAct_mk hv, smul_mk, ofNeZero_def]
    congr 1
    apply Subtype.ext
    change NormedSpace.normalize ((U : Mat2ℂ).toEuclideanLin v.1) =
      ↑(UnitaryGroup.toLinearIsometryEquiv U • v)
    rw [NormedSpace.normalize_eq_self_of_norm_eq_one hnormU,
      LinearIsometryEquiv.coe_smul_unitSphere, hU]

/-- Multiplicativity of `matAct` for invertible matrices (or whenever `NotInKernel A p` and
`NotInKernel B (matAct A p)`). -/
theorem matAct_mul {A B : Mat2ℂ} {p : CP1}
    (hp : NotInKernel A p) (hq : NotInKernel B (matAct A p)) :
    matAct (B * A) p = matAct B (matAct A p) := by
  have hp_inv : LineInvariant A p (matAct A p) := (lineInvariant_iff_matAct_eq hp).2 rfl
  have hq_inv : LineInvariant B (matAct A p) (matAct B (matAct A p)) :=
    (lineInvariant_iff_matAct_eq hq).2 rfl
  have hcomp : LineInvariant (B * A) p (matAct B (matAct A p)) := hp_inv.comp hq_inv
  obtain ⟨v, hv_norm, hv_mem⟩ := exists_unitVec_mem_lineSubmodule p
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have hAv : A.toEuclideanLin v ≠ 0 := (notInKernel_iff_of_ne_zero hv0 hv_mem).1 hp
  have hAv_mem : A.toEuclideanLin v ∈ lineSubmodule (matAct A p) :=
    hp_inv (Submodule.mem_map_of_mem hv_mem)
  have hBAv : (B * A).toEuclideanLin v ≠ 0 := by
    have hlin : (B * A).toEuclideanLin v = B.toEuclideanLin (A.toEuclideanLin v) := by
      ext i; simp [toEuclideanLin, Matrix.mulVec_mulVec]
    rw [hlin]
    exact (notInKernel_iff_of_ne_zero hAv hAv_mem).1 hq
  have hBA : NotInKernel (B * A) p := (notInKernel_iff_of_ne_zero hv0 hv_mem).2 hBAv
  exact (lineInvariant_iff_matAct_eq hBA).1 hcomp

/-- Invertible projective action cancels with its matrix inverse. -/
theorem matAct_inv_matAct {A : Mat2ℂ} (hA : A.det ≠ 0) (p : CP1) :
    matAct A⁻¹ (matAct A p) = p := by
  have hinvA : A⁻¹.det ≠ 0 :=
    left_ne_zero_of_mul_eq_one (Matrix.det_nonsing_inv_mul_det A (isUnit_iff_ne_zero.2 hA))
  rw [← matAct_mul (notInKernel_of_det_ne_zero hA p)
    (notInKernel_of_det_ne_zero hinvA (matAct A p)),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA)]
  have h1 : LineInvariant (1 : Mat2ℂ) p p := lineInvariant_one p
  exact (lineInvariant_iff_matAct_eq (notInKernel_of_det_ne_zero (by simp) p)).1 h1

/-- Affine Möbius formula for `matAct` on `cp1Affine z`: when $a + bz \neq 0$,
$A \cdot z = (c + dz) / (a + bz)$. -/
theorem matAct_cp1Affine (A : Mat2ℂ) (z : ℂ) (hden : A 0 0 + A 0 1 * z ≠ 0) :
    matAct A (cp1Affine z) = cp1Affine ((A 1 0 + A 1 1 * z) / (A 0 0 + A 0 1 * z)) := by
  let v : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun _ : Fin 1 ↦ z))
  have hv0 : v ≠ 0 := by
    intro h; simpa [v] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
  have hv_mem : v ∈ lineSubmodule (cp1Affine z) := by
    rw [cp1Affine_eq_ofNeZero z, lineSubmodule_ofNeZero hv0]
    exact Submodule.mem_span_singleton_self _
  have hAv0 : A.toEuclideanLin v 0 = A 0 0 + A 0 1 * z := by
    simp [toEuclideanLin, mulVec, dotProduct, Fin.sum_univ_two, v]
  have hAv1 : A.toEuclideanLin v 1 = A 1 0 + A 1 1 * z := by
    simp [toEuclideanLin, mulVec, dotProduct, Fin.sum_univ_two, v]
  have hAv_ne : A.toEuclideanLin v ≠ 0 := by
    intro h
    exact hden (by simpa [hAv0] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h)
  rw [matAct_eq_ofNeZero hv0 hv_mem hAv_ne, cp1Affine_eq_ofNeZero]
  let w : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 0 1
      (fun _ : Fin 1 ↦ (A 1 0 + A 1 1 * z) / (A 0 0 + A 0 1 * z)))
  have hsc : A.toEuclideanLin v = (A 0 0 + A 0 1 * z) • w := by
    ext i
    fin_cases i
    · simp [w, hAv0]
    · simp [w, hAv1, mul_div_cancel₀ _ hden]
  rw [ofNeZero_eq_ofNeZero_iff]
  exact ⟨A 0 0 + A 0 1 * z, hden, hsc.symm⟩

/-- Affine Möbius formula at `cp1Infty`: when $b \neq 0$, $A \cdot \infty = d / b$. -/
theorem matAct_cp1Infty (A : Mat2ℂ) (hb : A 0 1 ≠ 0) :
    matAct A cp1Infty = cp1Affine (A 1 1 / A 0 1) := by
  let v : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have hv0 : v ≠ 0 := by simp [v]
  have hv_mem : v ∈ lineSubmodule cp1Infty := by
    rw [cp1Infty_eq_ofNeZero, lineSubmodule_ofNeZero hv0]
    exact Submodule.mem_span_singleton_self _
  have hAv0 : A.toEuclideanLin v 0 = A 0 1 := by
    simp [toEuclideanLin, mulVec, dotProduct, Fin.sum_univ_two, v]
  have hAv1 : A.toEuclideanLin v 1 = A 1 1 := by
    simp [toEuclideanLin, mulVec, dotProduct, Fin.sum_univ_two, v]
  have hAv_ne : A.toEuclideanLin v ≠ 0 := by
    intro h
    exact hb (by simpa [hAv0] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h)
  rw [matAct_eq_ofNeZero hv0 hv_mem hAv_ne, cp1Affine_eq_ofNeZero]
  let w : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun _ : Fin 1 ↦ A 1 1 / A 0 1))
  have hsc : A.toEuclideanLin v = A 0 1 • w := by
    ext i
    fin_cases i
    · simp [w, hAv0]
    · simp [w, hAv1, mul_div_cancel₀ _ hb]
  rw [ofNeZero_eq_ofNeZero_iff]
  exact ⟨A 0 1, hb, hsc.symm⟩

/-- Projective distance distortion under a matrix (`\eqref{eq:matrix_change_d}`):
$d(A \cdot [u], A \cdot [v]) = \frac{\lvert\det(A)\rvert}{\|A u\| \cdot \|A v\|} d([u], [v])$. -/
theorem cp1Dist_matAct (A : Mat2ℂ) {u v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hu : A.toEuclideanLin u.1 ≠ 0) (hv : A.toEuclideanLin v.1 ≠ 0) :
    cp1Dist (matAct A (mk 1 u)) (matAct A (mk 1 v)) =
      (‖A.det‖ / (‖A.toEuclideanLin u.1‖ * ‖A.toEuclideanLin v.1‖)) *
        cp1Dist (mk 1 u) (mk 1 v) := by
  rw [matAct_mk hu, matAct_mk hv, cp1Dist_ofNeZero hu hv, cp1Dist_mk,
    ← mul_colMat A u.1 v.1, Matrix.det_mul, norm_mul]
  ring

/-- Unitary invariance of `cp1Dist` under `matAct` (`\eqref{eq:Unitary_pre_d}`). -/
theorem cp1Dist_unitary_matAct (U : unitaryGroup (Fin 2) ℂ) (p q : CP1) :
    cp1Dist (matAct (U : Mat2ℂ) p) (matAct (U : Mat2ℂ) q) = cp1Dist p q := by
  simp [matAct_unitary]

/-- On invertible matrices `A` (`A.det ≠ 0`), `p ↦ matAct A p` is continuous on
$\mathbb{CP}^1$. -/
theorem continuous_matAct {A : Mat2ℂ} (hA : A.det ≠ 0) : Continuous (matAct A) := by
  rw [(isOpenQuotientMap_mk 1).isQuotientMap.continuous_iff]
  have hf : ∀ v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, A.toEuclideanLin v.1 ≠ 0 := fun v ↦
    (notInKernel_iff_of_ne_zero (ne_zero_of_mem_unit_sphere v)
      (by rw [lineSubmodule_mk]; exact Submodule.mem_span_singleton_self _)).1
      (notInKernel_of_det_ne_zero hA (mk 1 v))
  have heq : (matAct A ∘ mk 1) = fun v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
      ofNeZero (A.toEuclideanLin v.1) (hf v) := by
    ext v; exact matAct_mk (hf v)
  rw [heq]
  exact continuous_ofNeZero
    ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A).continuous.comp continuous_subtype_val) hf

end InvarianceAndAction

end Papers.arxiv_2501_15940
