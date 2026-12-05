module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Bermudez, "Metric Signature as an
   Auxiliary Order Parameter: A Causal Viability Criterion", arXiv:2510.07891 (v1),
   https://arxiv.org/abs/2510.07891v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.MatrixLieGroup.Basic
public import PaperLib.KnotTheory.TristramLevine.Nullity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.HermitianSignature.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Signature Field: Action, Symmetry, Vacuum Orbits, and Stationarity

Formalizes Section 2.1 ("Action and symmetry") of Miguel Bermudez, *Metric Signature as an
Auxiliary Order Parameter: A Causal Viability Criterion* (`arXiv:2510.07891v1`).

## Main declarations

* `Papers.arxiv_2510_07891.compositeMetric`: composite metric `e * H * eᵀ` from tetrad `e` and
  internal symmetric field `H`, with symmetry, determinant, and inertia-preservation lemmas.
* `Papers.arxiv_2510_07891.quarticPotential`: $O(n)$-invariant quartic potential
  $(\lambda / 4)\,\mathrm{Tr}((H^2 - \mathbf{1})^2)$, nonnegativity, and characterization of
  global minima $H^2 = \mathbf{1}$.
* `Papers.arxiv_2510_07891.o4TetradAction`, `Papers.arxiv_2510_07891.o4FieldAction`: local
  $O(n)$ transformations $(e, H) \mapsto (e\Lambda^T, \Lambda H\Lambda^T)$ leaving both
  `compositeMetric` and `quarticPotential` invariant.
* `Papers.arxiv_2510_07891.signatureRep`: canonical diagonal signature representative $H_{p,q}$
  with $p$ entries $-1$ and $q = n - p$ entries $+1$.
* `Papers.arxiv_2510_07891.exists_orthogonal_conj_signatureRep`,
  `Papers.arxiv_2510_07891.exists_unique_signatureRep_o4_conj_four`: classification of the
  non-degenerate minima of `quarticPotential` into exact $O(n)$ orbits (five orbits in four
  dimensions).
* `Papers.arxiv_2510_07891.stabilizerSubgroup`,
  `Papers.arxiv_2510_07891.stabilizerEquiv`: group isomorphism between the $O(n)$-stabilizer
  of $H_{p,q}$ and $O(p) \times O(q)$ (establishing the coset $O(4)/[O(p)\times O(q)]$).
* `Papers.arxiv_2510_07891.hasFDerivAt_quarticPotential`,
  `Papers.arxiv_2510_07891.symm_variation_quarticPotential_eq_zero_iff`: Fréchet derivative
  $\nabla V(H) = \lambda H(H^2 - \mathbf{1})$, equivalence of stationarity with
  $H(H^2 - \mathbf{1}) = 0$, and degenerate vs. non-degenerate stationary points.

## Source correspondence

* Section 1 (`signature_order_parameter_note.tex`, lines 57–64), Equation `(1)`
  (`eq:composite-metric`), and Section 2.1 (`signature_order_parameter_note.tex`, lines 95–149),
  Equations `(3)`–`(7)` (`eq:potential`, `eq:o4`, `eq:minima`, `eq:representatives`,
  `eq:all-stationary`).

## Formalization Notes

None.
-/

public section

namespace Matrix

export PaperLib.Matrix (orthogonalMatrixSubgroup mem_orthogonalMatrixSubgroup_iff
  indefiniteOrthogonalSubgroup mem_indefiniteOrthogonalSubgroup_iff
  matrixLieSubmodule mem_matrixLieSubmodule_orthogonal_iff)

end Matrix

noncomputable section

namespace Papers.arxiv_2510_07891

open scoped Finset Matrix Matrix.Norms.Frobenius

/-! ### 1. Composite Metric and Matrix Inertia -/

section CompositeMetricBasic

variable {n : Type*} [Fintype n]

/-- The composite metric `g = e * H * eᵀ` constructed from a tetrad `e` and an internal symmetric
matrix `H`. -/
def compositeMetric (e H : Matrix n n ℝ) : Matrix n n ℝ :=
  e * H * eᵀ

/-- Unfolding formula for `compositeMetric`. -/
theorem compositeMetric_def (e H : Matrix n n ℝ) :
    compositeMetric e H = e * H * eᵀ := by rfl

/-- Entrywise expansion `g_{μν} = ∑ a b, e_{μa} H_{ab} e_{νb}`. -/
@[simp]
theorem compositeMetric_apply (e H : Matrix n n ℝ) (μ ν : n) :
    compositeMetric e H μ ν = ∑ a : n, ∑ b : n, e μ a * H a b * e ν b := by
  rw [compositeMetric_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The transpose of `compositeMetric e H` is `compositeMetric e Hᵀ`. -/
@[simp]
theorem compositeMetric_transpose (e H : Matrix n n ℝ) :
    (compositeMetric e H)ᵀ = compositeMetric e Hᵀ := by
  rw [compositeMetric_def, compositeMetric_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- The composite metric is symmetric whenever `H` is symmetric. -/
theorem compositeMetric_isSymm {e H : Matrix n n ℝ} (hH : H.IsSymm) :
    (compositeMetric e H).IsSymm := by
  rw [Matrix.IsSymm, compositeMetric_transpose, hH.eq]

/-- Hermiticity of the real composite metric `compositeMetric e H` when `H` is Hermitian. -/
theorem compositeMetric_isHermitian {e H : Matrix n n ℝ} (hH : Matrix.IsHermitian H) :
    Matrix.IsHermitian (compositeMetric e H) := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact compositeMetric_isSymm (by
    simpa only [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hH)

end CompositeMetricBasic

section CompositeMetricInertia

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma posInertia_congr_eq {m : Type*} [Fintype m]
    {A B : Matrix m m ℝ} (h : A = B) (hA : Matrix.IsHermitian A)
    (hB : Matrix.IsHermitian B) :
    Matrix.IsHermitian.posInertia hA = Matrix.IsHermitian.posInertia hB := by
  subst h; rfl

private lemma negInertia_congr_eq {m : Type*} [Fintype m]
    {A B : Matrix m m ℝ} (h : A = B) (hA : Matrix.IsHermitian A)
    (hB : Matrix.IsHermitian B) :
    Matrix.IsHermitian.negInertia hA = Matrix.IsHermitian.negInertia hB := by
  subst h; rfl

/-- Determinant formula `det(e * H * eᵀ) = (det e)^2 * det H`. -/
@[simp]
theorem compositeMetric_det (e H : Matrix n n ℝ) :
    (compositeMetric e H).det = e.det ^ 2 * H.det := by
  rw [compositeMetric_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- The composite metric is invertible if and only if both `e` and `H` are invertible. -/
theorem isUnit_det_compositeMetric_iff (e H : Matrix n n ℝ) :
    IsUnit (compositeMetric e H).det ↔ IsUnit e.det ∧ IsUnit H.det := by
  rw [compositeMetric_det, sq, IsUnit.mul_iff, IsUnit.mul_iff]
  exact ⟨fun ⟨⟨he, _⟩, hH⟩ ↦ ⟨he, hH⟩, fun ⟨he, hH⟩ ↦ ⟨⟨he, he⟩, hH⟩⟩

/-- Congruence by an invertible tetrad `e` preserves positive inertia. -/
theorem compositeMetric_posInertia {e H : Matrix n n ℝ} (he : IsUnit e.det)
    (hH : Matrix.IsHermitian H) :
    Matrix.IsHermitian.posInertia (compositeMetric_isHermitian (e := e) hH) =
      Matrix.IsHermitian.posInertia hH := by
  have hEq : compositeMetric e H = e * H * eᴴ := by
    simp only [compositeMetric_def, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [posInertia_congr_eq hEq _ (Matrix.isHermitian_mul_mul_conjTranspose e hH)]
  exact Matrix.IsHermitian.posInertia_congr he hH

/-- Congruence by an invertible tetrad `e` preserves negative inertia. -/
theorem compositeMetric_negInertia {e H : Matrix n n ℝ} (he : IsUnit e.det)
    (hH : Matrix.IsHermitian H) :
    Matrix.IsHermitian.negInertia (compositeMetric_isHermitian (e := e) hH) =
      Matrix.IsHermitian.negInertia hH := by
  have hEq : compositeMetric e H = e * H * eᴴ := by
    simp only [compositeMetric_def, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [negInertia_congr_eq hEq _ (Matrix.isHermitian_mul_mul_conjTranspose e hH)]
  exact Matrix.IsHermitian.negInertia_congr he hH

/-- Congruence by an invertible tetrad `e` preserves the Hermitian signature. -/
theorem compositeMetric_signature {e H : Matrix n n ℝ} (he : IsUnit e.det)
    (hH : Matrix.IsHermitian H) :
    Matrix.IsHermitian.signature (compositeMetric_isHermitian (e := e) hH) =
      Matrix.IsHermitian.signature hH := by
  simpa only [compositeMetric_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.IsHermitian.signature_congr he hH

end CompositeMetricInertia

/-! ### 2. Quartic Potential and $O(n)$ Gauge Invariance -/

section PotentialAndGauge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Minimal quartic $O(n)$-invariant algebraic potential
$V(H) = \frac{\lambda}{4}\mathrm{Tr}\bigl((H^2 - \mathbf{1})^2\bigr)$. -/
def quarticPotential (lam : ℝ) (H : Matrix n n ℝ) : ℝ :=
  (lam / 4) * ((H * H - 1) * (H * H - 1)).trace

/-- Unfolding formula for `quarticPotential`. -/
theorem quarticPotential_def (lam : ℝ) (H : Matrix n n ℝ) :
    quarticPotential lam H = (lam / 4) * ((H * H - 1) * (H * H - 1)).trace := by rfl

private lemma trace_sq_eq_sum_sq_of_isSymm {m : Type*} [Fintype m] {A : Matrix m m ℝ}
    (hA : A.IsSymm) :
    (A * A).trace = ∑ i : m, ∑ j : m, A i j ^ 2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : A j i = A i j := congrFun (congrFun hA.eq i) j
  rw [hij, sq]

private lemma sum_sum_sq_eq_zero_iff {m : Type*} [Fintype m] (A : Matrix m m ℝ) :
    (∑ i : m, ∑ j : m, A i j ^ 2) = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hle : A i j ^ 2 ≤ ∑ r : m, ∑ s : m, A r s ^ 2 :=
      le_trans (Finset.single_le_sum (fun s _ ↦ sq_nonneg (A i s)) (Finset.mem_univ j))
        (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ sq_nonneg (A r s))
          (Finset.mem_univ i))
    have hsq0 : A i j ^ 2 = 0 := le_antisymm (hle.trans_eq h) (sq_nonneg _)
    simpa only [sq_eq_zero_iff, Matrix.zero_apply] using hsq0
  · rintro rfl
    simp

private lemma isSymm_mul_self_sub_one {H : Matrix n n ℝ} (hH : H.IsSymm) :
    (H * H - 1).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one, hH.eq]

/-- For symmetric `H` and `0 ≤ lam`, `quarticPotential lam H` is nonnegative. -/
theorem quarticPotential_nonneg {lam : ℝ} (hlam : 0 ≤ lam) {H : Matrix n n ℝ}
    (hH : H.IsSymm) : 0 ≤ quarticPotential lam H := by
  rw [quarticPotential_def, trace_sq_eq_sum_sq_of_isSymm (isSymm_mul_self_sub_one hH)]
  exact mul_nonneg (div_nonneg hlam (by norm_num))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- For symmetric `H` and `0 < lam`, the global minima `V(H) = 0` are precisely involutions
`H * H = 1`. -/
@[simp]
theorem quarticPotential_eq_zero_iff {lam : ℝ} (hlam : 0 < lam) {H : Matrix n n ℝ}
    (hH : H.IsSymm) : quarticPotential lam H = 0 ↔ H * H = 1 := by
  rw [quarticPotential_def, trace_sq_eq_sum_sq_of_isSymm (isSymm_mul_self_sub_one hH)]
  have hlam4 : lam / 4 ≠ 0 := div_ne_zero hlam.ne' (by norm_num)
  rw [mul_eq_zero, or_iff_right hlam4, sum_sum_sq_eq_zero_iff, sub_eq_zero]

/-- Local $O(n)$ gauge transformation on the tetrad: `e ↦ e * Λᵀ`. -/
def o4TetradAction (e : Matrix n n ℝ) (Λ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ :=
  e * (Λ : Matrix n n ℝ)ᵀ

/-- Unfolding formula for `o4TetradAction`. -/
theorem o4TetradAction_def (e : Matrix n n ℝ) (Λ : Matrix.orthogonalGroup n ℝ) :
    o4TetradAction e Λ = e * (Λ : Matrix n n ℝ)ᵀ := by rfl

/-- Local $O(n)$ gauge transformation on the internal symmetric field: `H ↦ Λ * H * Λᵀ`. -/
def o4FieldAction (Λ : Matrix.orthogonalGroup n ℝ) (H : Matrix n n ℝ) : Matrix n n ℝ :=
  (Λ : Matrix n n ℝ) * H * (Λ : Matrix n n ℝ)ᵀ

/-- Unfolding formula for `o4FieldAction`. -/
theorem o4FieldAction_def (Λ : Matrix.orthogonalGroup n ℝ) (H : Matrix n n ℝ) :
    o4FieldAction Λ H = (Λ : Matrix n n ℝ) * H * (Λ : Matrix n n ℝ)ᵀ := by rfl

@[simp]
theorem o4FieldAction_one (H : Matrix n n ℝ) :
    o4FieldAction (1 : Matrix.orthogonalGroup n ℝ) H = H := by
  simp [o4FieldAction_def]

@[simp]
theorem o4FieldAction_mul (Λ₁ Λ₂ : Matrix.orthogonalGroup n ℝ) (H : Matrix n n ℝ) :
    o4FieldAction (Λ₁ * Λ₂) H = o4FieldAction Λ₁ (o4FieldAction Λ₂ H) := by
  simp only [o4FieldAction_def, Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]

/-- The $O(n)$ action preserves symmetry of `H`. -/
theorem o4FieldAction_isSymm (Λ : Matrix.orthogonalGroup n ℝ) {H : Matrix n n ℝ}
    (hH : H.IsSymm) : (o4FieldAction Λ H).IsSymm := by
  rw [Matrix.IsSymm, o4FieldAction_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hH.eq, Matrix.mul_assoc]

/-- The $O(n)$ action preserves `det`. -/
@[simp]
theorem o4FieldAction_det (Λ : Matrix.orthogonalGroup n ℝ) (H : Matrix n n ℝ) :
    (o4FieldAction Λ H).det = H.det := by
  have hmul : (Λ : Matrix n n ℝ) * (Λ : Matrix n n ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff n ℝ).mp Λ.2
  calc
    (o4FieldAction Λ H).det
      = (Λ : Matrix n n ℝ).det * H.det * (Λ : Matrix n n ℝ)ᵀ.det := by
        simp only [o4FieldAction_def, Matrix.det_mul]
    _ = ((Λ : Matrix n n ℝ) * (Λ : Matrix n n ℝ)ᵀ).det * H.det := by
        rw [Matrix.det_mul]; ring
    _ = H.det := by rw [hmul, Matrix.det_one, one_mul]

/-- The composite metric `g = e * H * eᵀ` is strictly invariant under the $O(n)$ transformation
`(e, H) ↦ (e * Λᵀ, Λ * H * Λᵀ)`. -/
@[simp]
theorem compositeMetric_o4_invariant (e H : Matrix n n ℝ)
    (Λ : Matrix.orthogonalGroup n ℝ) :
    compositeMetric (o4TetradAction e Λ) (o4FieldAction Λ H) = compositeMetric e H := by
  have hL : (Λ : Matrix n n ℝ)ᵀ * (Λ : Matrix n n ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp Λ.2
  calc
    compositeMetric (o4TetradAction e Λ) (o4FieldAction Λ H)
      = e * ((Λ : Matrix n n ℝ)ᵀ * (Λ : Matrix n n ℝ)) * H *
          ((Λ : Matrix n n ℝ)ᵀ * (Λ : Matrix n n ℝ)) * eᵀ := by
        simp only [compositeMetric_def, o4TetradAction_def, o4FieldAction_def,
          Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = compositeMetric e H := by
        rw [hL, Matrix.mul_one, Matrix.mul_one, compositeMetric_def]

/-- Squaring commutes with the $O(n)$ conjugation action on `H`. -/
@[simp]
theorem o4FieldAction_sq (Λ : Matrix.orthogonalGroup n ℝ) (H : Matrix n n ℝ) :
    o4FieldAction Λ H * o4FieldAction Λ H = o4FieldAction Λ (H * H) := by
  have hL : (Λ : Matrix n n ℝ)ᵀ * (Λ : Matrix n n ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp Λ.2
  calc
    o4FieldAction Λ H * o4FieldAction Λ H
      = (Λ : Matrix n n ℝ) * H * ((Λ : Matrix n n ℝ)ᵀ * (Λ : Matrix n n ℝ)) * H *
          (Λ : Matrix n n ℝ)ᵀ := by
        simp only [o4FieldAction_def, Matrix.mul_assoc]
    _ = o4FieldAction Λ (H * H) := by
        rw [hL, Matrix.mul_one]
        simp only [o4FieldAction_def, Matrix.mul_assoc]

/-- The quartic potential `V(H)` is invariant under the $O(n)$ action `H ↦ Λ * H * Λᵀ`. -/
@[simp]
theorem quarticPotential_o4_invariant (lam : ℝ) (Λ : Matrix.orthogonalGroup n ℝ)
    (H : Matrix n n ℝ) :
    quarticPotential lam (o4FieldAction Λ H) = quarticPotential lam H := by
  have hL : (Λ : Matrix n n ℝ)ᵀ * (Λ : Matrix n n ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp Λ.2
  have hL' : (Λ : Matrix n n ℝ) * (Λ : Matrix n n ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff n ℝ).mp Λ.2
  have hsub : o4FieldAction Λ H * o4FieldAction Λ H - 1 = o4FieldAction Λ (H * H - 1) := by
    rw [o4FieldAction_sq, o4FieldAction_def, o4FieldAction_def, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hL']
  have hsq :
      o4FieldAction Λ (H * H - 1) * o4FieldAction Λ (H * H - 1) =
        (Λ : Matrix n n ℝ) * ((H * H - 1) * (H * H - 1)) * (Λ : Matrix n n ℝ)ᵀ := by
    rw [o4FieldAction_sq, o4FieldAction_def, Matrix.mul_assoc]
  rw [quarticPotential_def, quarticPotential_def, hsub, hsq, Matrix.trace_mul_cycle, hL,
    Matrix.one_mul]

/-- The $O(n)$ subgroup `Matrix.orthogonalGroup n ℝ` embeds into `Matrix.orthogonalMatrixSubgroup n`
with identical underlying matrix. -/
def toOrthogonalMatrixSubgroup (Λ : Matrix.orthogonalGroup n ℝ) :
    Matrix.orthogonalMatrixSubgroup n :=
  ⟨Units.mkOfMulEqOne (Λ : Matrix n n ℝ) (Λ : Matrix n n ℝ)ᵀ
    ((Matrix.mem_orthogonalGroup_iff n ℝ).mp Λ.2),
    by
      rw [Matrix.mem_orthogonalMatrixSubgroup_iff]
      exact (Matrix.mem_orthogonalGroup_iff' n ℝ).mp Λ.2⟩

@[simp]
theorem coe_toOrthogonalMatrixSubgroup (Λ : Matrix.orthogonalGroup n ℝ) :
    ((toOrthogonalMatrixSubgroup Λ : GL n ℝ) : Matrix n n ℝ) = Λ := by rfl

end PotentialAndGauge

/-! ### 3. Canonical Signature Representatives and Vacuum Orbits -/

section SignatureRepresentatives

/-- Diagonal entries of the canonical signature representative $H_{p,q}$ on `Fin n` with
`p` entries `-1` and `n - p` entries `+1`. -/
def signatureDiag (n p : ℕ) (i : Fin n) : ℝ :=
  if i.val < p then -1 else 1

/-- Unfolding formula for `signatureDiag`. -/
theorem signatureDiag_apply (n p : ℕ) (i : Fin n) :
    signatureDiag n p i = if i.val < p then -1 else 1 := by rfl

/-- Canonical signature representative
$H_{p,q} = \mathrm{diag}(-1,\dots,-1,+1,\dots,+1)$ in `Matrix (Fin n) (Fin n) ℝ`, where
$q = n - p$. -/
def signatureRep (n p : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (signatureDiag n p)

/-- Unfolding formula for `signatureRep`. -/
theorem signatureRep_def (n p : ℕ) :
    signatureRep n p = Matrix.diagonal (signatureDiag n p) := by rfl

@[simp]
theorem signatureRep_apply (n p : ℕ) (i j : Fin n) :
    signatureRep n p i j = if i = j then (if i.val < p then (-1 : ℝ) else 1) else 0 := by
  simp only [signatureRep_def, Matrix.diagonal_apply, signatureDiag_apply]

/-- Every canonical representative `signatureRep n p` is symmetric. -/
theorem signatureRep_isSymm (n p : ℕ) : (signatureRep n p).IsSymm := by
  rw [signatureRep_def, Matrix.IsSymm, Matrix.diagonal_transpose]

/-- Every canonical representative `signatureRep n p` is Hermitian. -/
theorem signatureRep_isHermitian (n p : ℕ) : Matrix.IsHermitian (signatureRep n p) :=
  signatureRep_isSymm n p

/-- Every canonical representative satisfies `H_{p,q}^2 = 1`. -/
@[simp]
theorem signatureRep_mul_self (n p : ℕ) : signatureRep n p * signatureRep n p = 1 := by
  rw [signatureRep_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, signatureDiag_apply]
    split_ifs <;> norm_num
  · simp [hij]

/-- Determinant of `signatureRep n p` is `(-1)^(min p n)`. -/
theorem signatureRep_det (n p : ℕ) : (signatureRep n p).det = (-1 : ℝ) ^ min p n := by
  rw [signatureRep_def, Matrix.det_diagonal]
  have hcard : #{i : Fin n | i.val < p} = min p n := by
    trans (Finset.univ.filter fun i : Fin n ↦ i.val < min p n).card
    · refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
      omega
    · have himg : Finset.univ.filter (fun i : Fin n ↦ i.val < min p n) =
          (Finset.range (min p n)).attach.image fun x ↦
            ⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp x.2) (min_le_right _ _)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
        exact ⟨fun h ↦ ⟨i.val, h, rfl⟩, fun ⟨k, hk, hkeq⟩ ↦ hkeq ▸ hk⟩
      rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h))]
      simp
  calc
    ∏ i : Fin n, signatureDiag n p i
      = (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < p), signatureDiag n p i) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < p), signatureDiag n p i) :=
        (Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i : Fin n ↦ i.val < p) (signatureDiag n p)).symm
    _ = (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < p), (-1 : ℝ)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < p), (1 : ℝ)) := by
        congr 1
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [signatureDiag_apply,
            ite_eq_left_iff.mpr fun hn ↦ absurd (Finset.mem_filter.mp hi).2 hn]
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [signatureDiag_apply,
            ite_eq_right_iff.mpr fun hl ↦ absurd hl (Finset.mem_filter.mp hi).2]
    _ = (-1 : ℝ) ^ min p n := by
        rw [Finset.prod_const, Finset.prod_const, one_pow, mul_one, hcard]

/-- Every canonical representative has unit determinant. -/
theorem isUnit_det_signatureRep (n p : ℕ) : IsUnit (signatureRep n p).det := by
  rw [signatureRep_det]
  exact isUnit_neg_one.pow _

/-- The quartic potential vanishes on every canonical representative `signatureRep n p`. -/
@[simp]
theorem quarticPotential_signatureRep (lam : ℝ) (n p : ℕ) :
    quarticPotential lam (signatureRep n p) = 0 := by
  simp [quarticPotential_def]

/-- Negative inertia of `signatureRep n p` is `p` when `p ≤ n`. -/
theorem signatureRep_negInertia {n p : ℕ} (hp : p ≤ n) :
    Matrix.IsHermitian.negInertia (signatureRep_isHermitian n p) = p := by
  have hdiagHerm : Matrix.IsHermitian (Matrix.diagonal (signatureDiag n p)) :=
    Matrix.isHermitian_diagonal_of_self_adjoint (signatureDiag n p) (by ext i; simp)
  have hdiag : Matrix.IsHermitian.negInertia hdiagHerm =
      #{i : Fin n | signatureDiag n p i < 0} :=
    Matrix.IsHermitian.negInertia_diagonal
  rw [negInertia_congr_eq (signatureRep_def n p)
    (signatureRep_isHermitian n p) hdiagHerm, hdiag]
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ signatureDiag n p i < 0) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < p) := by
    refine Finset.filter_congr fun i _ ↦ ?_
    rw [signatureDiag_apply]
    split_ifs with h <;> norm_num [h]
  rw [hfilt]
  have himg : Finset.univ.filter (fun i : Fin n ↦ i.val < p) =
      (Finset.range p).attach.image fun x ↦
        ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hp⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
    exact ⟨fun h ↦ ⟨i.val, h, rfl⟩, fun ⟨k, hk, hkeq⟩ ↦ hkeq ▸ hk⟩
  rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h))]
  simp

/-- Positive inertia of `signatureRep n p` is `n - p` when `p ≤ n`. -/
theorem signatureRep_posInertia {n p : ℕ} (hp : p ≤ n) :
    Matrix.IsHermitian.posInertia (signatureRep_isHermitian n p) = n - p := by
  have hsum := Matrix.IsHermitian.posInertia_add_negInertia_eq_rank (signatureRep_isHermitian n p)
  have hrk : (signatureRep n p).rank = n := by
    rw [signatureRep_def, Matrix.rank_diagonal]
    have hne : ∀ i : Fin n, signatureDiag n p i ≠ 0 := fun i ↦ by
      rw [signatureDiag_apply]; split_ifs <;> norm_num
    simp [hne]
  rw [signatureRep_negInertia hp, hrk] at hsum
  omega

private lemma permMatrix_mul_diagonal_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (d : n → ℝ) :
    σ.permMatrix ℝ * Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ = Matrix.diagonal (d ∘ σ) := by
  ext i j
  rw [Matrix.mul_apply]
  have hrow : ∀ k : n, (σ.permMatrix ℝ * Matrix.diagonal d) i k =
      if σ i = k then d k else 0 := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, ↓reduceIte, Matrix.diagonal_apply]
      by_cases hk : σ i = k
      · subst hk; simp
      · simp [hk]
    · intro r _ hr
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq, ite_mul, one_mul, zero_mul]
      rw [ite_eq_right_iff]
      intro heq
      exact absurd heq.symm hr
    · intro hmem; exact absurd (Finset.mem_univ (σ i)) hmem
  rw [Finset.sum_eq_single (σ i)]
  · rw [hrow (σ i)]
    simp only [↓reduceIte, Matrix.transpose_apply]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, Matrix.diagonal_apply, Function.comp_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : σ j ≠ σ i := fun h ↦ hij (σ.injective h).symm
      simp [hij, hne]
  · intro k _ hk
    rw [hrow k, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk), zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ (σ i)) hmem

private lemma permMatrix_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) : σ.permMatrix ℝ ∈ Matrix.orthogonalGroup n ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one]

/-- Reversing sign exchanges `signatureRep n p` with an $O(n)$-conjugate of
`signatureRep n (n - p)`. -/
theorem neg_signatureRep_eq_o4Conj {n p : ℕ} (hp : p ≤ n) :
    ∃ Λ : Matrix.orthogonalGroup (Fin n) ℝ,
      o4FieldAction Λ (signatureRep n p) = -(signatureRep n (n - p)) := by
  let rev : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ ⟨n - 1 - i.val, by omega⟩
      invFun := fun i ↦ ⟨n - 1 - i.val, by omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp only; omega)
      right_inv := fun i ↦ Fin.ext (by dsimp only; omega) }
  refine ⟨⟨rev.permMatrix ℝ, permMatrix_mem_orthogonalGroup rev⟩, ?_⟩
  rw [o4FieldAction_def, signatureRep_def, signatureRep_def,
    permMatrix_mul_diagonal_mul_transpose]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Function.comp_apply, Matrix.diagonal_apply_eq, Matrix.neg_apply,
      signatureDiag_apply]
    change (if n - 1 - i.val < p then (-1 : ℝ) else 1) =
      -(if i.val < n - p then (-1 : ℝ) else 1)
    have hi : i.val < n := i.isLt
    split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- For a real symmetric involution `H * H = 1`, every eigenvalue is `-1` or `1`. -/
theorem eigenvalues_eq_neg_one_or_one_of_mul_self_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : Matrix.IsHermitian H) (hsq : H * H = 1) (i : n) :
    Matrix.IsHermitian.eigenvalues hH i = -1 ∨ Matrix.IsHermitian.eigenvalues hH i = 1 := by
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  have hU_mul' : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hspec : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have h := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  have hdiag_sq : Matrix.diagonal (fun k ↦ hH.eigenvalues k ^ 2) = 1 := by
    have h1 : Uᵀ * (H * H) * U = Matrix.diagonal (fun k ↦ hH.eigenvalues k ^ 2) := by
      calc
        Uᵀ * (H * H) * U
          = Uᵀ * ((U * Matrix.diagonal hH.eigenvalues * Uᵀ) *
              (U * Matrix.diagonal hH.eigenvalues * Uᵀ)) * U := by
            conv_lhs => rw [hspec]
        _ = (Uᵀ * U) * Matrix.diagonal hH.eigenvalues * (Uᵀ * U) *
              Matrix.diagonal hH.eigenvalues * (Uᵀ * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal hH.eigenvalues * Matrix.diagonal hH.eigenvalues := by
            simp only [hU_mul', Matrix.one_mul, Matrix.mul_one]
        _ = Matrix.diagonal (fun k ↦ hH.eigenvalues k ^ 2) := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext k; rw [sq]
    rw [hsq, Matrix.mul_one, hU_mul'] at h1
    exact h1.symm
  have hi := congrArg (fun M : Matrix n n ℝ ↦ M i i) hdiag_sq
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hi
  exact (sq_eq_one_iff.mp hi).symm

/-- **Five vacuum orbits theorem (general dimension `n`).** Every real symmetric matrix `H` on
`Fin n` with `H * H = 1` is $O(n)$-conjugate to `signatureRep n p`, where `p = hH.negInertia`. -/
theorem exists_orthogonal_conj_signatureRep {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : Matrix.IsHermitian H) (hsq : H * H = 1) :
    ∃ Λ : Matrix.orthogonalGroup (Fin n) ℝ,
      o4FieldAction Λ (signatureRep n (Matrix.IsHermitian.negInertia hH)) = H := by
  classical
  set p := Matrix.IsHermitian.negInertia hH
  have hcard_neg : Fintype.card {i : Fin n // hH.eigenvalues i < 0} = p := by
    dsimp only [p]
    rw [Matrix.IsHermitian.negInertia_def hH, Fintype.card_subtype]
  have hpn : p ≤ n := by
    calc
      p = Fintype.card {i : Fin n // hH.eigenvalues i < 0} := hcard_neg.symm
      _ ≤ Fintype.card (Fin n) := Fintype.card_subtype_le _
      _ = n := Fintype.card_fin n
  have hcard_pos : Fintype.card {i : Fin n // ¬ hH.eigenvalues i < 0} = n - p := by
    have hcomp := Fintype.card_subtype_compl (fun i : Fin n ↦ hH.eigenvalues i < 0)
    rw [hcard_neg, Fintype.card_fin] at hcomp
    omega
  let eNeg : {i : Fin n // hH.eigenvalues i < 0} ≃ Fin p :=
    Fintype.equivFinOfCardEq hcard_neg
  let ePos : {i : Fin n // ¬ hH.eigenvalues i < 0} ≃ Fin (n - p) :=
    Fintype.equivFinOfCardEq hcard_pos
  let eSplit : Fin n ≃ Fin p ⊕ Fin (n - p) :=
    (Equiv.sumCompl (fun i : Fin n ↦ hH.eigenvalues i < 0)).symm.trans (Equiv.sumCongr eNeg ePos)
  let eJoin : Fin p ⊕ Fin (n - p) ≃ Fin n :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hpn)).toEquiv
  let σ : Equiv.Perm (Fin n) := eSplit.trans eJoin
  have hσ_diag : ∀ j : Fin n, hH.eigenvalues (σ.symm j) = signatureDiag n p j := by
    intro j
    have hj_mem : ∀ k : Fin n, hH.eigenvalues k < 0 ↔ (σ k).val < p := by
      intro k
      change hH.eigenvalues k < 0 ↔
        ((Fin.castOrderIso (Nat.add_sub_of_le hpn))
          (finSumFinEquiv ((Equiv.sumCongr eNeg ePos)
            ((Equiv.sumCompl (fun i : Fin n ↦ hH.eigenvalues i < 0)).symm k)))).val < p
      by_cases hk : hH.eigenvalues k < 0
      · have hs : (Equiv.sumCompl (fun i : Fin n ↦ hH.eigenvalues i < 0)).symm k =
            Sum.inl ⟨k, hk⟩ := by
          apply (Equiv.sumCompl _).injective
          simp
        rw [hs, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
        simp [hk]
      · have hs : (Equiv.sumCompl (fun i : Fin n ↦ hH.eigenvalues i < 0)).symm k =
            Sum.inr ⟨k, hk⟩ := by
          apply (Equiv.sumCompl _).injective
          simp
        rw [hs, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
        simp only [Fin.coe_orderIso_apply, Fin.val_natAdd, hk, false_iff, not_lt]
        exact Nat.le_add_right p _
    have hj' := hj_mem (σ.symm j)
    rw [σ.apply_symm_apply] at hj'
    rw [signatureDiag_apply]
    rcases eigenvalues_eq_neg_one_or_one_of_mul_self_eq_one hH hsq (σ.symm j) with he | he
    · have hlt : hH.eigenvalues (σ.symm j) < 0 := by rw [he]; norm_num
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hj'.mp hlt) hn), he]
    · have hnlt : ¬ hH.eigenvalues (σ.symm j) < 0 := by rw [he]; norm_num
      rw [ite_eq_right_iff.mpr (fun hl ↦ absurd (hj'.mpr hl) hnlt), he]
  let P : Matrix (Fin n) (Fin n) ℝ := σ.permMatrix ℝ
  have hP_orth : P ∈ Matrix.orthogonalGroup (Fin n) ℝ := permMatrix_mem_orthogonalGroup σ
  have hU_orth : (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  let Λ : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * P,
      (Matrix.orthogonalGroup (Fin n) ℝ).mul_mem hU_orth hP_orth⟩
  refine ⟨Λ, ?_⟩
  have hconjP : P * signatureRep n p * Pᵀ = Matrix.diagonal hH.eigenvalues := by
    rw [signatureRep_def]
    calc
      P * Matrix.diagonal (signatureDiag n p) * Pᵀ
        = Matrix.diagonal (signatureDiag n p ∘ σ) :=
          permMatrix_mul_diagonal_mul_transpose σ (signatureDiag n p)
      _ = Matrix.diagonal hH.eigenvalues := by
          congr 1
          ext i
          simp only [Function.comp_apply]
          have h := hσ_diag (σ i)
          change hH.eigenvalues (σ.symm (σ i)) = signatureDiag n p (σ i) at h
          rw [σ.symm_apply_apply] at h
          exact h.symm
  have hspec : H = (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal hH.eigenvalues *
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    have h := hH.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  calc
    o4FieldAction Λ (signatureRep n p)
      = (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * (P * signatureRep n p * Pᵀ) *
          (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
        rw [o4FieldAction_def]
        simp only [Λ, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = H := by rw [hconjP, ← hspec]

/-- Two canonical representatives `signatureRep n p₁` and `signatureRep n p₂` (with `p₁, p₂ ≤ n`)
lie in the same $O(n)$-orbit if and only if `p₁ = p₂`. -/
theorem signatureRep_o4_conj_iff {n p₁ p₂ : ℕ} (hp₁ : p₁ ≤ n) (hp₂ : p₂ ≤ n) :
    (∃ Λ : Matrix.orthogonalGroup (Fin n) ℝ,
      o4FieldAction Λ (signatureRep n p₁) = signatureRep n p₂) ↔ p₁ = p₂ := by
  constructor
  · rintro ⟨Λ, hΛ⟩
    have he : IsUnit (Λ : Matrix (Fin n) (Fin n) ℝ).det := by
      have hmul : (Λ : Matrix (Fin n) (Fin n) ℝ) * (Λ : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
        (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Λ.2
      have hdet :
          (Λ : Matrix (Fin n) (Fin n) ℝ).det * (Λ : Matrix (Fin n) (Fin n) ℝ)ᵀ.det = 1 := by
        rw [← Matrix.det_mul, hmul, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
    have hneg := Matrix.IsHermitian.negInertia_congr he (signatureRep_isHermitian n p₁)
    have hEq : (Λ : Matrix (Fin n) (Fin n) ℝ) * signatureRep n p₁ *
        (Λ : Matrix (Fin n) (Fin n) ℝ)ᴴ = signatureRep n p₂ := by
      simpa only [o4FieldAction_def, Matrix.conjTranspose_eq_transpose_of_trivial] using hΛ
    have hleft := negInertia_congr_eq hEq
      (Matrix.isHermitian_mul_mul_conjTranspose (Λ : Matrix (Fin n) (Fin n) ℝ)
        (signatureRep_isHermitian n p₁))
      (signatureRep_isHermitian n p₂)
    rw [← signatureRep_negInertia hp₁, ← signatureRep_negInertia hp₂, ← hneg, hleft]
  · rintro rfl
    exact ⟨1, o4FieldAction_one _⟩

/-- In four dimensions, every non-degenerate minimum `H` of `quarticPotential` is $O(4)$-conjugate
to `signatureRep 4 p` for a **unique** `p : Fin 5` (five vacuum orbits `(p, 4 - p)`). -/
theorem exists_unique_signatureRep_o4_conj_four {lam : ℝ} (hlam : 0 < lam)
    {H : Matrix (Fin 4) (Fin 4) ℝ} (hH : Matrix.IsHermitian H)
    (hmin : quarticPotential lam H = 0) :
    ∃! p : Fin 5, ∃ Λ : Matrix.orthogonalGroup (Fin 4) ℝ,
      o4FieldAction Λ (signatureRep 4 p.val) = H := by
  have hSymm : H.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hH
  have hsq : H * H = 1 := (quarticPotential_eq_zero_iff hlam hSymm).mp hmin
  set p := Matrix.IsHermitian.negInertia hH
  have hp_le : p ≤ 4 := by
    have hsum := Matrix.IsHermitian.posInertia_add_negInertia_add_nullity hH
    rw [Fintype.card_fin] at hsum
    omega
  refine ⟨⟨p, Nat.lt_succ_of_le hp_le⟩, exists_orthogonal_conj_signatureRep hH hsq, ?_⟩
  rintro ⟨p', hp'⟩ ⟨Λ', hΛ'⟩
  obtain ⟨Λ, hΛ⟩ := exists_orthogonal_conj_signatureRep hH hsq
  have hconj : o4FieldAction (Λ⁻¹ * Λ') (signatureRep 4 p') = signatureRep 4 p := by
    rw [o4FieldAction_mul, hΛ', ← hΛ, ← o4FieldAction_mul, inv_mul_cancel, o4FieldAction_one]
  have heq : p' = p :=
    (signatureRep_o4_conj_iff (Nat.le_of_lt_succ hp') hp_le).mp ⟨Λ⁻¹ * Λ', hconj⟩
  exact Fin.ext heq

end SignatureRepresentatives

/-! ### 4. Orbit Stabilizer $O(p) \times O(q)$ -/

section OrbitStabilizer

/-- Index equivalence splitting `Fin n` into `Fin p ⊕ Fin q` when `p + q = n`. -/
def splitFinEquiv {n p q : ℕ} (hpq : p + q = n) : Fin p ⊕ Fin q ≃ Fin n :=
  finSumFinEquiv.trans (Fin.castOrderIso hpq).toEquiv

/-- Unfolding formula for `splitFinEquiv`. -/
theorem splitFinEquiv_def {n p q : ℕ} (hpq : p + q = n) :
    splitFinEquiv hpq = finSumFinEquiv.trans (Fin.castOrderIso hpq).toEquiv := by rfl

/-- Evaluation of `splitFinEquiv` on the left summand `Sum.inl i`. -/
@[simp]
theorem splitFinEquiv_apply_inl {n p q : ℕ} (hpq : p + q = n) (i : Fin p) :
    splitFinEquiv hpq (Sum.inl i) = Fin.cast hpq (Fin.castAdd q i) := by
  ext
  simp [splitFinEquiv]

/-- Evaluation of `splitFinEquiv` on the right summand `Sum.inr j`. -/
@[simp]
theorem splitFinEquiv_apply_inr {n p q : ℕ} (hpq : p + q = n) (j : Fin q) :
    splitFinEquiv hpq (Sum.inr j) = Fin.cast hpq (Fin.natAdd p j) := by
  ext
  simp [splitFinEquiv]

/-- Block-diagonal matrix `diag(A, B)` embedded into `Matrix (Fin n) (Fin n) ℝ` for `p + q = n`. -/
def blockDiagMatrix {n p q : ℕ} (hpq : p + q = n)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.reindex (splitFinEquiv hpq) (splitFinEquiv hpq) (Matrix.fromBlocks A 0 0 B)

/-- Unfolding formula for `blockDiagMatrix`. -/
theorem blockDiagMatrix_def {n p q : ℕ} (hpq : p + q = n)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin q) ℝ) :
    blockDiagMatrix hpq A B =
      Matrix.reindex (splitFinEquiv hpq) (splitFinEquiv hpq) (Matrix.fromBlocks A 0 0 B) := by rfl

private lemma blockDiagMatrix_one {n p q : ℕ} (hpq : p + q = n) :
    blockDiagMatrix hpq 1 1 = 1 := by
  rw [blockDiagMatrix_def, Matrix.fromBlocks_one, Matrix.reindex_apply]
  ext i j
  simp [Matrix.submatrix_apply, Matrix.one_apply]

private lemma blockDiagMatrix_mul {n p q : ℕ} (hpq : p + q = n)
    (A₁ A₂ : Matrix (Fin p) (Fin p) ℝ) (B₁ B₂ : Matrix (Fin q) (Fin q) ℝ) :
    blockDiagMatrix hpq (A₁ * A₂) (B₁ * B₂) =
      blockDiagMatrix hpq A₁ B₁ * blockDiagMatrix hpq A₂ B₂ := by
  simp only [blockDiagMatrix_def, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private lemma blockDiagMatrix_transpose {n p q : ℕ} (hpq : p + q = n)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin q) ℝ) :
    (blockDiagMatrix hpq A B)ᵀ = blockDiagMatrix hpq Aᵀ Bᵀ := by
  simp only [blockDiagMatrix_def, Matrix.reindex_apply, Matrix.transpose_submatrix,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero]

private lemma blockDiagMatrix_mem_orthogonalGroup {n p q : ℕ} (hpq : p + q = n)
    (A : Matrix.orthogonalGroup (Fin p) ℝ) (B : Matrix.orthogonalGroup (Fin q) ℝ) :
    blockDiagMatrix hpq A.1 B.1 ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, blockDiagMatrix_transpose, ← blockDiagMatrix_mul]
  have hA : (A : Matrix (Fin p) (Fin p) ℝ) * (A : Matrix (Fin p) (Fin p) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp A.2
  have hB : (B : Matrix (Fin q) (Fin q) ℝ) * (B : Matrix (Fin q) (Fin q) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin q) ℝ).mp B.2
  rw [hA, hB, blockDiagMatrix_one]

/-- Block-diagonal embedding `O(p) × O(q) →* O(n)` for `p + q = n`. -/
def blockOrthogonalEmbed {n p q : ℕ} (hpq : p + q = n) :
    Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ →*
      Matrix.orthogonalGroup (Fin n) ℝ where
  toFun x := ⟨blockDiagMatrix hpq x.1.1 x.2.1, blockDiagMatrix_mem_orthogonalGroup hpq x.1 x.2⟩
  map_one' := Subtype.ext (blockDiagMatrix_one hpq)
  map_mul' x y := Subtype.ext (blockDiagMatrix_mul hpq x.1.1 y.1.1 x.2.1 y.2.1)

@[simp]
theorem coe_blockOrthogonalEmbed {n p q : ℕ} (hpq : p + q = n)
    (x : Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ) :
    ((blockOrthogonalEmbed hpq x : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = blockDiagMatrix hpq x.1.1 x.2.1 := by rfl

private lemma blockDiagMatrix_signatureRep {n p q : ℕ} (hpq : p + q = n) :
    blockDiagMatrix hpq (-1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) =
      signatureRep n p := by
  ext i j
  rw [blockDiagMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases hsi : (splitFinEquiv hpq).symm i with a | a <;>
    rcases hsj : (splitFinEquiv hpq).symm j with b | b
  · have hij : i = j ↔ a = b := by
      rw [← (splitFinEquiv hpq).symm.apply_eq_iff_eq, hsi, hsj, Sum.inl.injEq]
    have hip : i.val < p := by
      have hi' := congrArg (splitFinEquiv hpq) hsi
      rw [(splitFinEquiv hpq).apply_symm_apply] at hi'
      subst hi'
      simp [splitFinEquiv]
    simp only [Matrix.fromBlocks_apply₁₁, signatureRep_apply, hip, ↓reduceIte, hij]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  · have hij : i ≠ j := by
      intro h; subst h; rw [hsi] at hsj; cases hsj
    simp [hij]
  · have hij : i ≠ j := by
      intro h; subst h; rw [hsi] at hsj; cases hsj
    simp [hij]
  · have hij : i = j ↔ a = b := by
      rw [← (splitFinEquiv hpq).symm.apply_eq_iff_eq, hsi, hsj, Sum.inr.injEq]
    have hip : ¬ i.val < p := by
      have hi' := congrArg (splitFinEquiv hpq) hsi
      rw [(splitFinEquiv hpq).apply_symm_apply] at hi'
      subst hi'
      simp [splitFinEquiv]
    simp only [Matrix.fromBlocks_apply₂₂, signatureRep_apply, hip, ↓reduceIte, hij]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]

/-- Injectivity of `blockOrthogonalEmbed`. -/
theorem blockOrthogonalEmbed_injective {n p q : ℕ} (hpq : p + q = n) :
    Function.Injective (blockOrthogonalEmbed hpq) := by
  intro x y hxy
  have hmat := congrArg (fun Λ : Matrix.orthogonalGroup (Fin n) ℝ ↦
    ((Λ : Matrix (Fin n) (Fin n) ℝ).submatrix (splitFinEquiv hpq) (splitFinEquiv hpq))) hxy
  simp only [coe_blockOrthogonalEmbed, blockDiagMatrix_def, Matrix.reindex_apply,
    Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id] at hmat
  have h1 : (x.1 : Matrix (Fin p) (Fin p) ℝ) = y.1 := by
    ext i j
    exact congrArg (fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
      M (Sum.inl i) (Sum.inl j)) hmat
  have h2 : (x.2 : Matrix (Fin q) (Fin q) ℝ) = y.2 := by
    ext i j
    exact congrArg (fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
      M (Sum.inr i) (Sum.inr j)) hmat
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- Characterization of the $O(n)$-stabilizer of `signatureRep n p` as the range of
`blockOrthogonalEmbed hpq` ($O(p) \times O(q)$). -/
theorem o4FieldAction_signatureRep_eq_iff {n p q : ℕ} (hpq : p + q = n)
    (Λ : Matrix.orthogonalGroup (Fin n) ℝ) :
    o4FieldAction Λ (signatureRep n p) = signatureRep n p ↔
      Λ ∈ (blockOrthogonalEmbed hpq).range := by
  have hL : (Λ : Matrix (Fin n) (Fin n) ℝ) * (Λ : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Λ.2
  have hL' : (Λ : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Λ : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Λ.2
  have hcomm : o4FieldAction Λ (signatureRep n p) = signatureRep n p ↔
      (Λ : Matrix (Fin n) (Fin n) ℝ) * signatureRep n p =
        signatureRep n p * (Λ : Matrix (Fin n) (Fin n) ℝ) := by
    rw [o4FieldAction_def]
    constructor
    · intro h
      calc
        (Λ : Matrix (Fin n) (Fin n) ℝ) * signatureRep n p
          = ((Λ : Matrix (Fin n) (Fin n) ℝ) * signatureRep n p *
              (Λ : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (Λ : Matrix (Fin n) (Fin n) ℝ) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hL', Matrix.mul_one]
        _ = signatureRep n p * (Λ : Matrix (Fin n) (Fin n) ℝ) := by rw [h]
    · intro h
      calc
        (Λ : Matrix (Fin n) (Fin n) ℝ) * signatureRep n p * (Λ : Matrix (Fin n) (Fin n) ℝ)ᵀ
          = signatureRep n p * ((Λ : Matrix (Fin n) (Fin n) ℝ) *
              (Λ : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
            rw [h, Matrix.mul_assoc]
        _ = signatureRep n p := by rw [hL, Matrix.mul_one]
  rw [hcomm]
  constructor
  · intro h
    let M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
      (Λ : Matrix (Fin n) (Fin n) ℝ).submatrix (splitFinEquiv hpq) (splitFinEquiv hpq)
    let A : Matrix (Fin p) (Fin p) ℝ := fun i j ↦ M (Sum.inl i) (Sum.inl j)
    let B : Matrix (Fin q) (Fin q) ℝ := fun i j ↦ M (Sum.inr i) (Sum.inr j)
    have hdiag_eq : (signatureRep n p).submatrix (splitFinEquiv hpq) (splitFinEquiv hpq) =
        Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 1 := by
      rw [← blockDiagMatrix_signatureRep hpq, blockDiagMatrix_def, Matrix.reindex_apply,
        Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
    have hdiag_comm : M * Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 1 =
        Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 1 * M := by
      calc
        M * Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 1
          = (Λ : Matrix (Fin n) (Fin n) ℝ).submatrix (splitFinEquiv hpq) (splitFinEquiv hpq) *
              (signatureRep n p).submatrix (splitFinEquiv hpq) (splitFinEquiv hpq) := by
            rw [← hdiag_eq]
        _ = ((Λ : Matrix (Fin n) (Fin n) ℝ) * signatureRep n p).submatrix
              (splitFinEquiv hpq) (splitFinEquiv hpq) :=
            Matrix.submatrix_mul_equiv _ _ _ (splitFinEquiv hpq) _
        _ = (signatureRep n p * (Λ : Matrix (Fin n) (Fin n) ℝ)).submatrix
              (splitFinEquiv hpq) (splitFinEquiv hpq) := by rw [h]
        _ = (signatureRep n p).submatrix (splitFinEquiv hpq) (splitFinEquiv hpq) * M :=
            (Matrix.submatrix_mul_equiv _ _ _ (splitFinEquiv hpq) _).symm
        _ = Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 1 * M := by rw [hdiag_eq]
    have hoff₁ : ∀ i : Fin p, ∀ j : Fin q, M (Sum.inl i) (Sum.inr j) = 0 := by
      intro i j
      have hij := congrArg (fun X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
        X (Sum.inl i) (Sum.inr j)) hdiag_comm
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.one_apply, Matrix.neg_apply, mul_zero, zero_add,
        mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero] at hij
      have hneg : M (Sum.inl i) (Sum.inr j) = -M (Sum.inl i) (Sum.inr j) := by
        simpa [Finset.sum_ite_eq] using hij
      linarith
    have hoff₂ : ∀ i : Fin q, ∀ j : Fin p, M (Sum.inr i) (Sum.inl j) = 0 := by
      intro i j
      have hij := congrArg (fun X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
        X (Sum.inr i) (Sum.inl j)) hdiag_comm
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.one_apply, Matrix.neg_apply, mul_zero, add_zero, zero_add,
        mul_ite, mul_one, mul_neg, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ite_mul, one_mul, zero_mul, Finset.sum_const_zero] at hij
      have hneg : -M (Sum.inr i) (Sum.inl j) = M (Sum.inr i) (Sum.inl j) := by
        simpa [Finset.sum_ite_eq'] using hij
      linarith
    have hM_eq : M = Matrix.fromBlocks A 0 0 B := by
      ext r s
      rcases r with i | i <;> rcases s with j | j
      · rfl
      · exact hoff₁ i j
      · exact hoff₂ i j
      · rfl
    have hM_orth : M * Mᵀ = 1 := by
      calc
        M * Mᵀ
          = (Λ : Matrix (Fin n) (Fin n) ℝ).submatrix (splitFinEquiv hpq) (splitFinEquiv hpq) *
              ((Λ : Matrix (Fin n) (Fin n) ℝ)ᵀ).submatrix
                (splitFinEquiv hpq) (splitFinEquiv hpq) := by
            rw [Matrix.transpose_submatrix]
        _ = ((Λ : Matrix (Fin n) (Fin n) ℝ) * (Λ : Matrix (Fin n) (Fin n) ℝ)ᵀ).submatrix
              (splitFinEquiv hpq) (splitFinEquiv hpq) :=
            Matrix.submatrix_mul_equiv _ _ _ (splitFinEquiv hpq) _
        _ = (1 : Matrix (Fin n) (Fin n) ℝ).submatrix
              (splitFinEquiv hpq) (splitFinEquiv hpq) := by rw [hL]
        _ = 1 := by
            ext r s
            simp [Matrix.submatrix_apply, Matrix.one_apply]
    simp only [hM_eq, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hM_orth
    have hA_orth : A ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      have hij := congrArg (fun X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
        X (Sum.inl i) (Sum.inl j)) hM_orth
      simpa only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Sum.inl.injEq] using hij
    have hB_orth : B ∈ Matrix.orthogonalGroup (Fin q) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      have hij := congrArg (fun X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
        X (Sum.inr i) (Sum.inr j)) hM_orth
      simpa only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Sum.inr.injEq] using hij
    refine ⟨(⟨A, hA_orth⟩, ⟨B, hB_orth⟩), Subtype.ext ?_⟩
    rw [coe_blockOrthogonalEmbed, blockDiagMatrix_def, ← hM_eq]
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.self_comp_symm,
      Matrix.submatrix_id_id]
  · rintro ⟨⟨A, B⟩, rfl⟩
    rw [coe_blockOrthogonalEmbed, ← blockDiagMatrix_signatureRep hpq, ← blockDiagMatrix_mul,
      ← blockDiagMatrix_mul]
    congr 1 <;> simp

/-- The $O(n)$-stabilizer subgroup of the canonical representative `signatureRep n p`. -/
def stabilizerSubgroup (n p : ℕ) : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ) where
  carrier := {Λ | o4FieldAction Λ (signatureRep n p) = signatureRep n p}
  one_mem' := o4FieldAction_one _
  mul_mem' {a b} ha hb := by
    change o4FieldAction (a * b) (signatureRep n p) = signatureRep n p
    rw [o4FieldAction_mul, hb, ha]
  inv_mem' {a} ha := by
    change o4FieldAction a⁻¹ (signatureRep n p) = signatureRep n p
    have h : o4FieldAction a⁻¹ (o4FieldAction a (signatureRep n p)) = signatureRep n p := by
      rw [← o4FieldAction_mul, inv_mul_cancel, o4FieldAction_one]
    rwa [ha] at h

/-- Membership characterization for `stabilizerSubgroup`. -/
@[simp]
theorem mem_stabilizerSubgroup_iff (n p : ℕ) (Λ : Matrix.orthogonalGroup (Fin n) ℝ) :
    Λ ∈ stabilizerSubgroup n p ↔ o4FieldAction Λ (signatureRep n p) = signatureRep n p :=
  Iff.rfl

/-- Group isomorphism between the $O(n)$-stabilizer of `signatureRep n p` and
$O(p) \times O(q)$ for `p + q = n` (identifying each vacuum orbit with the coset
$O(n) / [O(p) \times O(q)]$). -/
def stabilizerEquiv {n p q : ℕ} (hpq : p + q = n) :
    stabilizerSubgroup n p ≃*
      Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ :=
  let e : Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ ≃*
      stabilizerSubgroup n p :=
    { toFun := fun x ↦ ⟨blockOrthogonalEmbed hpq x,
        (o4FieldAction_signatureRep_eq_iff hpq (blockOrthogonalEmbed hpq x)).mpr ⟨x, rfl⟩⟩
      invFun := fun y ↦ Classical.choose
        ((o4FieldAction_signatureRep_eq_iff hpq y.1).mp y.2)
      left_inv := fun x ↦ by
        apply blockOrthogonalEmbed_injective hpq
        have hmem : blockOrthogonalEmbed hpq x ∈ (blockOrthogonalEmbed hpq).range := ⟨x, rfl⟩
        exact Classical.choose_spec hmem
      right_inv := fun y ↦ Subtype.ext <| Classical.choose_spec
        ((o4FieldAction_signatureRep_eq_iff hpq y.1).mp y.2)
      map_mul' := fun x y ↦ Subtype.ext (map_mul (blockOrthogonalEmbed hpq) x y) }
  e.symm

/-- Underlying `O(n)` element of `(stabilizerEquiv hpq).symm x` is `blockOrthogonalEmbed hpq x`. -/
@[simp] theorem coe_stabilizerEquiv_symm_apply {n p q : ℕ} (hpq : p + q = n)
    (x : Matrix.orthogonalGroup (Fin p) ℝ × Matrix.orthogonalGroup (Fin q) ℝ) :
    (((stabilizerEquiv hpq).symm x : stabilizerSubgroup n p) :
      Matrix.orthogonalGroup (Fin n) ℝ) = blockOrthogonalEmbed hpq x := by
  unfold stabilizerEquiv; rfl

/-- Applying `blockOrthogonalEmbed hpq` to `stabilizerEquiv hpq Λ` recovers `Λ`. -/
@[simp] theorem blockOrthogonalEmbed_stabilizerEquiv {n p q : ℕ} (hpq : p + q = n)
    (Λ : stabilizerSubgroup n p) :
    blockOrthogonalEmbed hpq (stabilizerEquiv hpq Λ) = (Λ : Matrix.orthogonalGroup (Fin n) ℝ) := by
  rw [← coe_stabilizerEquiv_symm_apply hpq, MulEquiv.symm_apply_apply]

end OrbitStabilizer

/-! ### 5. Fréchet Gradient and Algebraic Stationarity $H(H^2 - \mathbf{1}) = 0$ -/

section Stationarity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The continuous linear trace functional `δH ↦ (M * δH).trace` on `Matrix n n ℝ`. -/
def traceMulCLM (M : Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] ℝ :=
  (⟨Matrix.traceLinearMap n ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix n n ℝ →L[ℝ] ℝ).comp
    (ContinuousLinearMap.mul ℝ (Matrix n n ℝ) M)

/-- Evaluation formula for `traceMulCLM`. -/
@[simp]
theorem traceMulCLM_apply (M δH : Matrix n n ℝ) :
    traceMulCLM M δH = (M * δH).trace := by rfl

/-- The matrix gradient `∇V(H) = λ H (H² - 1)` of `quarticPotential lam`. -/
def quarticPotentialGrad (lam : ℝ) (H : Matrix n n ℝ) : Matrix n n ℝ :=
  lam • (H * (H * H - 1))

/-- Unfolding formula for `quarticPotentialGrad`. -/
theorem quarticPotentialGrad_def (lam : ℝ) (H : Matrix n n ℝ) :
    quarticPotentialGrad lam H = lam • (H * (H * H - 1)) := by rfl

/-- When `H` is symmetric, its potential gradient `∇V(H) = λ H (H² - 1)` is symmetric. -/
theorem quarticPotentialGrad_isSymm (lam : ℝ) {H : Matrix n n ℝ} (hH : H.IsSymm) :
    (quarticPotentialGrad lam H).IsSymm := by
  rw [quarticPotentialGrad_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one, hH.eq, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

/-- Exact Fréchet derivative of `quarticPotential lam` on `Matrix n n ℝ`:
$DV(H)(\delta H) = \lambda\,\mathrm{Tr}\bigl(H(H^2 - \mathbf{1})\,\delta H\bigr)$. -/
theorem hasFDerivAt_quarticPotential (lam : ℝ) (H : Matrix n n ℝ) :
    HasFDerivAt (quarticPotential lam) (traceMulCLM (quarticPotentialGrad lam H)) H := by
  let L_tr := (Matrix.traceLinearMap n ℝ ℝ).mkContinuous (Fintype.card n) fun A ↦ by
    rw [Matrix.traceLinearMap_apply, Matrix.trace, Real.norm_eq_abs]
    calc
      |∑ i : n, A i i| ≤ ∑ i : n, |A i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : n, ‖A‖ := Finset.sum_le_sum fun i _ ↦ by
          simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm A i i
      _ = (Fintype.card n : ℝ) * ‖A‖ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hL_tr : ∀ A : Matrix n n ℝ, L_tr A = A.trace := fun A ↦ by
    simp only [L_tr, LinearMap.mkContinuous_apply, Matrix.traceLinearMap_apply]
  have hid := hasFDerivAt_id (𝕜 := ℝ) H
  have hsq := (ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).hasFDerivAt_of_bilinear hid hid
  have hsub := hsq.sub (hasFDerivAt_const (1 : Matrix n n ℝ) H)
  have h4 := (ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).hasFDerivAt_of_bilinear hsub hsub
  have htr := L_tr.hasFDerivAt.comp H h4
  have hfull := htr.const_mul (lam / 4)
  have hfull' : HasFDerivAt (quarticPotential lam) _ H :=
    hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hfull'.congr_fderiv (ContinuousLinearMap.ext fun δH ↦ ?_)
  trans (lam / 4) * ((H * H - 1) * (H * δH + δH * H) +
      (H * δH + δH * H) * (H * H - 1)).trace
  · change (lam / 4) * L_tr ((H * H - 1) * (H * δH + δH * H - 0) +
      (H * δH + δH * H - 0) * (H * H - 1)) = _
    rw [hL_tr, sub_zero]
  · change _ = (quarticPotentialGrad lam H * δH).trace
    rw [quarticPotentialGrad_def, Matrix.smul_mul, Matrix.trace_smul]
    set A := H * H - 1
    have hcomm : A * H = H * A := by
      simp only [A, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc]
    have h1 : (A * (H * δH)).trace = (H * A * δH).trace := by
      rw [← Matrix.mul_assoc, hcomm]
    have h2 : (A * (δH * H)).trace = (H * A * δH).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (A * δH) H, ← Matrix.mul_assoc]
    have h3 : ((H * δH) * A).trace = (H * A * δH).trace := by
      rw [Matrix.trace_mul_comm (H * δH) A, h1]
    have h4t : ((δH * H) * A).trace = (H * A * δH).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm δH (H * A)]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, h1, h2, h3, h4t]
    ring

/-- Directional derivative of `quarticPotential lam` along `t ↦ H + t • δH` at `t = 0`. -/
theorem hasDerivAt_quarticPotential_line (lam : ℝ) (H δH : Matrix n n ℝ) :
    HasDerivAt (fun t : ℝ ↦ quarticPotential lam (H + t • δH))
      ((quarticPotentialGrad lam H * δH).trace) 0 := by
  have hsm := (hasDerivAt_id (0 : ℝ)).smul_const δH
  have hline := hsm.const_add H
  have hcomp := (hasFDerivAt_quarticPotential lam H).comp_hasDerivAt_of_eq 0 hline
    (by simp only [id_eq, zero_smul, add_zero])
  simpa only [Function.comp_def, id_eq, one_smul, traceMulCLM_apply] using! hcomp

/-- Pointwise evaluation of `fderiv ℝ (quarticPotential lam) H`. -/
theorem fderiv_quarticPotential_apply (lam : ℝ) (H δH : Matrix n n ℝ) :
    fderiv ℝ (quarticPotential lam) H δH = (quarticPotentialGrad lam H * δH).trace := by
  rw [(hasFDerivAt_quarticPotential lam H).fderiv, traceMulCLM_apply]

/-- For symmetric `H` and `lam ≠ 0`, vanishing of the Fréchet derivative along symmetric
variations is equivalent to the algebraic stationarity equation `H * (H * H - 1) = 0`. -/
theorem symm_variation_quarticPotential_eq_zero_iff {lam : ℝ} (hlam : lam ≠ 0)
    {H : Matrix n n ℝ} (hH : H.IsSymm) :
    (∀ δH : Matrix n n ℝ, δH.IsSymm → fderiv ℝ (quarticPotential lam) H δH = 0) ↔
      H * (H * H - 1) = 0 := by
  constructor
  · intro h
    have hgrad_symm : (quarticPotentialGrad lam H).IsSymm :=
      quarticPotentialGrad_isSymm lam hH
    have hzero := h (quarticPotentialGrad lam H) hgrad_symm
    rw [fderiv_quarticPotential_apply, trace_sq_eq_sum_sq_of_isSymm hgrad_symm,
      sum_sum_sq_eq_zero_iff, quarticPotentialGrad_def, smul_eq_zero] at hzero
    exact hzero.resolve_left hlam
  · intro h δH _
    rw [fderiv_quarticPotential_apply, quarticPotentialGrad_def, h, smul_zero, Matrix.zero_mul,
      Matrix.trace_zero]

/-- On all of `Matrix n n ℝ`, `fderiv ℝ (quarticPotential lam) H = 0` is equivalent to
`H * (H * H - 1) = 0` for `lam ≠ 0` and symmetric `H`. -/
theorem fderiv_quarticPotential_eq_zero_iff {lam : ℝ} (hlam : lam ≠ 0)
    {H : Matrix n n ℝ} (hH : H.IsSymm) :
    fderiv ℝ (quarticPotential lam) H = 0 ↔ H * (H * H - 1) = 0 := by
  constructor
  · intro h
    refine (symm_variation_quarticPotential_eq_zero_iff hlam hH).mp fun δH _ ↦ ?_
    simp [h]
  · intro h
    ext δH
    simp [fderiv_quarticPotential_apply, quarticPotentialGrad_def, h]

/-- In the non-degenerate sector (`IsUnit H.det`), the algebraic stationarity equation
`H * (H * H - 1) = 0` is equivalent to `H * H = 1` (the absolute minima of `quarticPotential`). -/
theorem nondegenerate_stationary_iff_sq_eq_one {H : Matrix n n ℝ} (hH : IsUnit H.det) :
    H * (H * H - 1) = 0 ↔ H * H = 1 := by
  constructor
  · intro h
    have hmul := congrArg (fun X ↦ H⁻¹ * X) h
    rw [← Matrix.mul_assoc, H.nonsing_inv_mul hH, Matrix.one_mul, Matrix.mul_zero] at hmul
    exact sub_eq_zero.mp hmul
  · intro h
    rw [h, sub_self, Matrix.mul_zero]

/-- Degenerate stationary points of `quarticPotential` exist in `4` dimensions (for example
`diag(0, 1, 1, 1)`), with `det H = 0` and strictly positive potential when `0 < lam`. -/
theorem exists_degenerate_stationary_point {lam : ℝ} (hlam : 0 < lam) :
    ∃ H : Matrix (Fin 4) (Fin 4) ℝ,
      H.IsSymm ∧ H ≠ 0 ∧ H.det = 0 ∧
        fderiv ℝ (quarticPotential lam) H = 0 ∧ 0 < quarticPotential lam H := by
  let H : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![0, 1, 1, 1]
  have hH : H.IsSymm := by rw [Matrix.IsSymm]; exact Matrix.diagonal_transpose _
  have hne : H ≠ 0 := by
    intro h
    have h1 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 1 1) h
    simp [H] at h1
  have hdet : H.det = 0 := by
    simp [H, Matrix.det_diagonal, Fin.prod_univ_four]
  have hstat : H * (H * H - 1) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_four]
  have hsq_ne : H * H ≠ 1 := by
    intro h
    have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0) h
    simp [H, Matrix.mul_apply, Fin.sum_univ_four] at h0
  have hVpos : 0 < quarticPotential lam H := by
    have hge := quarticPotential_nonneg hlam.le hH
    have hne0 : quarticPotential lam H ≠ 0 := by
      rwa [ne_eq, quarticPotential_eq_zero_iff hlam hH]
    exact lt_of_le_of_ne hge hne0.symm
  exact ⟨H, hH, hne, hdet, (fderiv_quarticPotential_eq_zero_iff hlam.ne' hH).mpr hstat, hVpos⟩

end Stationarity

end Papers.arxiv_2510_07891
