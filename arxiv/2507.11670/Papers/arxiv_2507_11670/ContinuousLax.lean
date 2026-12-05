module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Konstantinou-Rizos, P. Xenitidis,
   "Integrable discretisations of the noncommutative NLS equation", arXiv:2507.11670 (v1),
   https://arxiv.org/abs/2507.11670. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11670.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Continuous Noncommutative NLS Lax Pair, Symmetries, and Erratum 1

Formalization of the continuous noncommutative nonlinear Schrödinger (NLS) Lax pair, its
zero-curvature compatibility equivalence, commutative reduction, scaling symmetries, and
quaternion counterexamples documenting the cubic-term sign discrepancy in printed equation (12)
from Sections 1 and 3 of `Noncommutative_NLS.tex`
(`arXiv:2507.11670v1`), using standard Lean axioms.

## Main declarations

- **Lax Pair Matrices**: `nlsLaxU`, `nlsLaxV` and entrywise `@[simp]` lemmas `nlsLaxU_00`..`11`,
  `nlsLaxV_00`..`11`.
- **Zero-Curvature Computation**: `zeroCurvature_nlsLax_00`, `zeroCurvature_nlsLax_01`,
  `zeroCurvature_nlsLax_10`, `zeroCurvature_nlsLax_11`.
- **Noncommutative & Commutative NLS Systems**: `IsNoncommNLSSolution`,
  `isNoncommNLSSolution_iff`, `isNoncommNLSSolution_iff_div`, `isZeroCurvature_nlsLax_iff`,
  `IsCommNLSSolution`, `isCommNLSSolution_iff`, `isCommNLSSolution_iff_div`,
  `isNoncommNLSSolution_comm_iff`.
- **Scaling Symmetries**: `isNoncommNLSSolution_scale_left`, `isNoncommNLSSolution_scale_right`.
- **Non-Vacuity & Erratum 1 Counterexamples**: `IsPrintedEq12`, `isPrintedEq12_iff`,
  `exists_noncomm_quaternion_isNoncommNLSSolution`,
  `exists_quaternion_isZeroCurvature_not_isPrintedEq12`,
  `exists_quaternion_isPrintedEq12_not_isZeroCurvature`.

## Source correspondence

- Section 1: `IsCommNLSSolution`,
  `isCommNLSSolution_iff_div`, `isNoncommNLSSolution_comm_iff`.
- Section 3: `nlsLaxU`, `nlsLaxV`,
  `zeroCurvature_nlsLax_00`..`11`, `IsNoncommNLSSolution`, `isNoncommNLSSolution_iff_div`,
  `isZeroCurvature_nlsLax_iff`.
- Section 3, Footnote 2 (line 412): `isNoncommNLSSolution_scale_left`,
  `isNoncommNLSSolution_scale_right`.

## Formalization Notes

- Equation (12) (`\label{NLS-eq-NC}`, `Noncommutative_NLS.tex`, line 287): the printed system
  $\bm{p}_t = \frac{1}{2}\bm{p}_{xx} + 4\bm{p}\bm{q}\bm{p}$,
  $\bm{q}_t = -\frac{1}{2}\bm{q}_{xx} - 4\bm{q}\bm{p}\bm{q}$ (`IsPrintedEq12`) has opposite signs
  on the cubic interaction terms relative to the zero-curvature compatibility condition of
  `\label{Lax-NLS-NC}` and the commutative limit `\label{NLS-eq}`, which yield
  $\bm{p}_t = \frac{1}{2}\bm{p}_{xx} - 4\bm{p}\bm{q}\bm{p}$ and
  $\bm{q}_t = -\frac{1}{2}\bm{q}_{xx} + 4\bm{q}\bm{p}\bm{q}$ (`IsNoncommNLSSolution`). Both
  directions of the inequivalence are witnessed over `Quaternion ℝ` by
  `exists_quaternion_isZeroCurvature_not_isPrintedEq12` and
  `exists_quaternion_isPrintedEq12_not_isZeroCurvature`.
-/

public section

namespace Papers.arxiv_2507_11670

/-! ### 1. Continuous Noncommutative NLS Lax Pair and Zero-Curvature Equivalence -/

section ContinuousLaxPair

variable {R : Type*} [Ring R]

/-- The spatial Lax matrix
$\mathrm{U}(\bm{p}, \bm{q}; \lambda) =
\begin{pmatrix} \lambda & 2\bm{p} \\ 2\bm{q} & -\lambda \end{pmatrix}$
of the continuous noncommutative NLS system. -/
def nlsLaxU (p q lam : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then lam
    else if i = 0 ∧ j = 1 then 2 * p
    else if i = 1 ∧ j = 0 then 2 * q
    else -lam

theorem nlsLaxU_def (p q lam : R) :
    nlsLaxU p q lam =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then lam
        else if i = 0 ∧ j = 1 then 2 * p
        else if i = 1 ∧ j = 0 then 2 * q
        else -lam := by rfl

@[simp] theorem nlsLaxU_00 (p q lam : R) : nlsLaxU p q lam 0 0 = lam := by rfl
@[simp] theorem nlsLaxU_01 (p q lam : R) : nlsLaxU p q lam 0 1 = 2 * p := by rfl
@[simp] theorem nlsLaxU_10 (p q lam : R) : nlsLaxU p q lam 1 0 = 2 * q := by rfl
@[simp] theorem nlsLaxU_11 (p q lam : R) : nlsLaxU p q lam 1 1 = -lam := by rfl

/-- The temporal Lax matrix
$\mathrm{V}(\bm{p}, \bm{q}; \lambda) =
\begin{pmatrix} \lambda^2 - 2\bm{p}\bm{q} & 2\lambda\bm{p} + \bm{p}_x \\
2\lambda\bm{q} - \bm{q}_x & -\lambda^2 + 2\bm{q}\bm{p} \end{pmatrix}$
of the continuous noncommutative NLS system. -/
def nlsLaxV (dx : RingDerivation R) (p q lam : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then lam * lam - 2 * p * q
    else if i = 0 ∧ j = 1 then 2 * lam * p + dx p
    else if i = 1 ∧ j = 0 then 2 * lam * q - dx q
    else -(lam * lam) + 2 * q * p

theorem nlsLaxV_def (dx : RingDerivation R) (p q lam : R) :
    nlsLaxV dx p q lam =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then lam * lam - 2 * p * q
        else if i = 0 ∧ j = 1 then 2 * lam * p + dx p
        else if i = 1 ∧ j = 0 then 2 * lam * q - dx q
        else -(lam * lam) + 2 * q * p := by rfl

@[simp] theorem nlsLaxV_00 (dx : RingDerivation R) (p q lam : R) :
    nlsLaxV dx p q lam 0 0 = lam * lam - 2 * p * q := by rfl

@[simp] theorem nlsLaxV_01 (dx : RingDerivation R) (p q lam : R) :
    nlsLaxV dx p q lam 0 1 = 2 * lam * p + dx p := by rfl

@[simp] theorem nlsLaxV_10 (dx : RingDerivation R) (p q lam : R) :
    nlsLaxV dx p q lam 1 0 = 2 * lam * q - dx q := by rfl

@[simp] theorem nlsLaxV_11 (dx : RingDerivation R) (p q lam : R) :
    nlsLaxV dx p q lam 1 1 = -(lam * lam) + 2 * q * p := by rfl

private lemma derivation_map_two (d : RingDerivation R) : d 2 = 0 :=
  d.map_ofNat 2

/-- The $(0, 0)$ entry of the zero-curvature matrix for the noncommutative NLS Lax pair vanishes
identically when $\lambda \in C(R)$ is constant under $\partial_x$ and $\partial_t$. -/
theorem zeroCurvature_nlsLax_00 (dx dt : RingDerivation R) (p q lam : R)
    (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0) (hdt_lam : dt lam = 0) :
    zeroCurvature dx dt (nlsLaxU p q lam) (nlsLaxV dx p q lam) 0 0 = 0 := by
  rw [zeroCurvature_def]
  simp only [Matrix.sub_apply, Matrix.add_apply, mapMatrix_apply, mat2_mul_apply_00,
    nlsLaxU_00, nlsLaxU_01, nlsLaxU_10, nlsLaxV_00, nlsLaxV_01, nlsLaxV_10,
    hdt_lam, map_sub, mul_assoc, RingDerivation.leibniz,
    derivation_map_two, hdx_lam, zero_mul, mul_zero, add_zero, zero_add]
  have hc1 : (lam * lam - 2 * (p * q)) * lam = lam * (lam * lam - 2 * (p * q)) :=
    (mem_center_comm hlam (lam * lam - 2 * (p * q))).symm
  have hc2 : p * (2 * (lam * q) - dx q) = 2 * (lam * (p * q)) - p * dx q := by
    calc
      p * (2 * (lam * q) - dx q) = 2 * ((p * lam) * q) - p * dx q := by noncomm_ring
      _ = 2 * (lam * (p * q)) - p * dx q := by rw [← mem_center_comm hlam p, mul_assoc]
  rw [hc1, hc2]
  noncomm_ring

/-- The $(0, 1)$ entry of the zero-curvature matrix for the noncommutative NLS Lax pair equals
$2\bm{p}_t - \bm{p}_{xx} + 8\bm{p}\bm{q}\bm{p}$. -/
theorem zeroCurvature_nlsLax_01 (dx dt : RingDerivation R) (p q lam : R)
    (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0) :
    zeroCurvature dx dt (nlsLaxU p q lam) (nlsLaxV dx p q lam) 0 1 =
      2 * dt p - dx (dx p) + 8 * p * q * p := by
  rw [zeroCurvature_def]
  simp only [Matrix.sub_apply, Matrix.add_apply, mapMatrix_apply, mat2_mul_apply_01,
    nlsLaxU_00, nlsLaxU_01, nlsLaxU_11, nlsLaxV_00, nlsLaxV_01, nlsLaxV_11,
    map_add, mul_assoc, RingDerivation.leibniz,
    derivation_map_two, hdx_lam, zero_mul, zero_add]
  have hlam2 : lam * lam ∈ Subring.center R := Subring.mul_mem _ hlam hlam
  have hc1 : (2 * (lam * p) + dx p) * -lam = -lam * (2 * (lam * p) + dx p) := by
    rw [mul_neg, neg_mul, mem_center_comm hlam (2 * (lam * p) + dx p)]
  have hc2 : p * (-(lam * lam) + 2 * (q * p)) = -(lam * lam * p) + 2 * (p * (q * p)) := by
    calc
      p * (-(lam * lam) + 2 * (q * p)) = -(p * (lam * lam)) + 2 * (p * (q * p)) := by
        noncomm_ring
      _ = -(lam * lam * p) + 2 * (p * (q * p)) := by rw [← mem_center_comm hlam2 p]
  rw [hc1, hc2]
  noncomm_ring

/-- The $(1, 0)$ entry of the zero-curvature matrix for the noncommutative NLS Lax pair equals
$2\bm{q}_t + \bm{q}_{xx} - 8\bm{q}\bm{p}\bm{q}$. -/
theorem zeroCurvature_nlsLax_10 (dx dt : RingDerivation R) (p q lam : R)
    (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0) :
    zeroCurvature dx dt (nlsLaxU p q lam) (nlsLaxV dx p q lam) 1 0 =
      2 * dt q + dx (dx q) - 8 * q * p * q := by
  rw [zeroCurvature_def]
  simp only [Matrix.sub_apply, Matrix.add_apply, mapMatrix_apply, mat2_mul_apply_10,
    nlsLaxU_00, nlsLaxU_10, nlsLaxU_11, nlsLaxV_00, nlsLaxV_10, nlsLaxV_11,
    map_sub, mul_assoc, RingDerivation.leibniz,
    derivation_map_two, hdx_lam, zero_mul, zero_add]
  have hlam2 : lam * lam ∈ Subring.center R := Subring.mul_mem _ hlam hlam
  have hc1 : (2 * (lam * q) - dx q) * lam = lam * (2 * (lam * q) - dx q) :=
    (mem_center_comm hlam (2 * (lam * q) - dx q)).symm
  have hc2 : q * (lam * lam - 2 * (p * q)) = lam * lam * q - 2 * (q * (p * q)) := by
    calc
      q * (lam * lam - 2 * (p * q)) = q * (lam * lam) - 2 * (q * (p * q)) := by noncomm_ring
      _ = lam * lam * q - 2 * (q * (p * q)) := by rw [← mem_center_comm hlam2 q]
  rw [hc1, hc2]
  noncomm_ring

/-- The $(1, 1)$ entry of the zero-curvature matrix for the noncommutative NLS Lax pair vanishes
identically when $\lambda \in C(R)$ is constant under $\partial_x$ and $\partial_t$. -/
theorem zeroCurvature_nlsLax_11 (dx dt : RingDerivation R) (p q lam : R)
    (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0) (hdt_lam : dt lam = 0) :
    zeroCurvature dx dt (nlsLaxU p q lam) (nlsLaxV dx p q lam) 1 1 = 0 := by
  rw [zeroCurvature_def]
  simp only [Matrix.sub_apply, Matrix.add_apply, mapMatrix_apply, mat2_mul_apply_11,
    nlsLaxU_01, nlsLaxU_10, nlsLaxU_11, nlsLaxV_01, nlsLaxV_10, nlsLaxV_11,
    map_neg, map_add, mul_assoc, RingDerivation.leibniz,
    derivation_map_two, hdt_lam, hdx_lam, zero_mul, mul_zero, add_zero, zero_add, neg_zero]
  have hc1 : (-(lam * lam) + 2 * (q * p)) * -lam = -lam * (-(lam * lam) + 2 * (q * p)) := by
    rw [mul_neg, neg_mul, mem_center_comm hlam (-(lam * lam) + 2 * (q * p))]
  have hc2 : q * (2 * (lam * p) + dx p) = 2 * (lam * (q * p)) + q * dx p := by
    calc
      q * (2 * (lam * p) + dx p) = 2 * ((q * lam) * p) + q * dx p := by noncomm_ring
      _ = 2 * (lam * (q * p)) + q * dx p := by rw [← mem_center_comm hlam q, mul_assoc]
  rw [hc1, hc2]
  noncomm_ring

/-- A pair $(\bm{p}, \bm{q})$ in a ring $R$ with derivations $(\partial_x, \partial_t)$ solves
the continuous noncommutative NLS system when $2\bm{p}_t = \bm{p}_{xx} - 8\bm{p}\bm{q}\bm{p}$
and $2\bm{q}_t = -\bm{q}_{xx} + 8\bm{q}\bm{p}\bm{q}$. -/
def IsNoncommNLSSolution (dx dt : RingDerivation R) (p q : R) : Prop :=
  2 * dt p = dx (dx p) - 8 * p * q * p ∧
    2 * dt q = -dx (dx q) + 8 * q * p * q

theorem isNoncommNLSSolution_iff (dx dt : RingDerivation R) (p q : R) :
    IsNoncommNLSSolution dx dt p q ↔
      2 * dt p = dx (dx p) - 8 * p * q * p ∧
        2 * dt q = -dx (dx q) + 8 * q * p * q := by rfl

/-- The continuous Lax pair $(\mathrm{U}(\bm{p}, \bm{q}; \lambda),
\mathrm{V}(\bm{p}, \bm{q}; \lambda))$ satisfies the zero-curvature condition
$\partial_t \mathrm{U} - \partial_x \mathrm{V} + \mathrm{U}\mathrm{V} - \mathrm{V}\mathrm{U} = 0$
if and only if $(\bm{p}, \bm{q})$ solves the noncommutative NLS system. -/
theorem isZeroCurvature_nlsLax_iff (dx dt : RingDerivation R) (p q lam : R)
    (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0) (hdt_lam : dt lam = 0) :
    IsZeroCurvature dx dt (nlsLaxU p q lam) (nlsLaxV dx p q lam) ↔
      IsNoncommNLSSolution dx dt p q := by
  rw [isZeroCurvature_iff, isNoncommNLSSolution_iff]
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    rw [zeroCurvature_nlsLax_01 dx dt p q lam hlam hdx_lam, Matrix.zero_apply] at h01
    rw [zeroCurvature_nlsLax_10 dx dt p q lam hlam hdx_lam, Matrix.zero_apply] at h10
    constructor
    · calc
        2 * dt p = (2 * dt p - dx (dx p) + 8 * p * q * p) + (dx (dx p) - 8 * p * q * p) := by
          noncomm_ring
        _ = dx (dx p) - 8 * p * q * p := by rw [h01, zero_add]
    · calc
        2 * dt q = (2 * dt q + dx (dx q) - 8 * q * p * q) + (-dx (dx q) + 8 * q * p * q) := by
          noncomm_ring
        _ = -dx (dx q) + 8 * q * p * q := by rw [h10, zero_add]
  · rintro ⟨hp, hq⟩
    refine mat2_ext ?_ ?_ ?_ ?_
    · rw [zeroCurvature_nlsLax_00 dx dt p q lam hlam hdx_lam hdt_lam, Matrix.zero_apply]
    · rw [zeroCurvature_nlsLax_01 dx dt p q lam hlam hdx_lam, hp, Matrix.zero_apply]
      noncomm_ring
    · rw [zeroCurvature_nlsLax_10 dx dt p q lam hlam hdx_lam, hq, Matrix.zero_apply]
      noncomm_ring
    · rw [zeroCurvature_nlsLax_11 dx dt p q lam hlam hdx_lam hdt_lam, Matrix.zero_apply]

/-- The classical commutative NLS system $2 p_t = p_{xx} - 8 p^2 q$ and
$2 q_t = -q_{xx} + 8 p q^2$ in cleared-denominator form. -/
def IsCommNLSSolution (dx dt : RingDerivation R) (p q : R) : Prop :=
  2 * dt p = dx (dx p) - 8 * (p ^ 2 * q) ∧
    2 * dt q = -dx (dx q) + 8 * (p * q ^ 2)

theorem isCommNLSSolution_iff (dx dt : RingDerivation R) (p q : R) :
    IsCommNLSSolution dx dt p q ↔
      2 * dt p = dx (dx p) - 8 * (p ^ 2 * q) ∧
        2 * dt q = -dx (dx q) + 8 * (p * q ^ 2) := by rfl

/-- When $\bm{p}$ and $\bm{q}$ commute ($\bm{p}\bm{q} = \bm{q}\bm{p}$), the noncommutative NLS
system reduces to the classical commutative NLS system. -/
theorem isNoncommNLSSolution_comm_iff (dx dt : RingDerivation R) {p q : R}
    (hcomm : p * q = q * p) :
    IsNoncommNLSSolution dx dt p q ↔ IsCommNLSSolution dx dt p q := by
  rw [isNoncommNLSSolution_iff, isCommNLSSolution_iff]
  have hpqp : 8 * p * q * p = 8 * (p ^ 2 * q) := by
    rw [mul_assoc (8 * p), ← hcomm, sq]; noncomm_ring
  have hqpq : 8 * q * p * q = 8 * (p * q ^ 2) := by
    calc
      8 * q * p * q = 8 * (q * p) * q := by noncomm_ring
      _ = 8 * (p * q ^ 2) := by rw [← hcomm, sq]; noncomm_ring
  rw [hpqp, hqpq]

end ContinuousLaxPair

/-! ### 2. Division-Ring Evolution Form and Scaling Symmetries -/

section ContinuousLaxPairDiv

variable {R : Type*} [DivisionRing R]

private lemma two_mul_half_sub {x y : R} (h2 : (2 : R) ≠ 0) :
    2 * (2⁻¹ * x - 4 * y) = x - 8 * y := by
  calc
    2 * (2⁻¹ * x - 4 * y) = (2 * 2⁻¹) * x - 8 * y := by noncomm_ring
    _ = x - 8 * y := by rw [mul_inv_cancel₀ h2, one_mul]

private lemma two_mul_neg_half_add {x y : R} (h2 : (2 : R) ≠ 0) :
    2 * (-(2⁻¹ * x) + 4 * y) = -x + 8 * y := by
  calc
    2 * (-(2⁻¹ * x) + 4 * y) = -((2 * 2⁻¹) * x) + 8 * y := by noncomm_ring
    _ = -x + 8 * y := by rw [mul_inv_cancel₀ h2, one_mul]

/-- Over a division ring of characteristic not equal to $2$, `IsNoncommNLSSolution` is equivalent
to the solved evolution form $\bm{p}_t = \frac{1}{2}\bm{p}_{xx} - 4\bm{p}\bm{q}\bm{p}$ and
$\bm{q}_t = -\frac{1}{2}\bm{q}_{xx} + 4\bm{q}\bm{p}\bm{q}$. -/
theorem isNoncommNLSSolution_iff_div
    (dx dt : RingDerivation R) (p q : R) (h2 : (2 : R) ≠ 0) :
    IsNoncommNLSSolution dx dt p q ↔
      dt p = 2⁻¹ * dx (dx p) - 4 * p * q * p ∧
        dt q = -(2⁻¹ * dx (dx q)) + 4 * q * p * q := by
  rw [isNoncommNLSSolution_iff]
  have hp : 2 * (2⁻¹ * dx (dx p) - 4 * p * q * p) = dx (dx p) - 8 * p * q * p := by
    simpa only [mul_assoc] using two_mul_half_sub (x := dx (dx p)) (y := p * q * p) h2
  have hq : 2 * (-(2⁻¹ * dx (dx q)) + 4 * q * p * q) = -dx (dx q) + 8 * q * p * q := by
    simpa only [mul_assoc] using two_mul_neg_half_add (x := dx (dx q)) (y := q * p * q) h2
  rw [← hp, ← hq, mul_right_inj' h2, mul_right_inj' h2]

/-- Over a division ring of characteristic not equal to $2$, `IsCommNLSSolution` is equivalent to
the solved evolution form $p_t = \frac{1}{2} p_{xx} - 4 p^2 q$ and
$q_t = -\frac{1}{2} q_{xx} + 4 p q^2$. -/
theorem isCommNLSSolution_iff_div
    (dx dt : RingDerivation R) (p q : R) (h2 : (2 : R) ≠ 0) :
    IsCommNLSSolution dx dt p q ↔
      dt p = 2⁻¹ * dx (dx p) - 4 * (p ^ 2 * q) ∧
        dt q = -(2⁻¹ * dx (dx q)) + 4 * (p * q ^ 2) := by
  rw [isCommNLSSolution_iff]
  rw [← two_mul_half_sub (x := dx (dx p)) (y := p ^ 2 * q) h2,
    ← two_mul_neg_half_add (x := dx (dx q)) (y := p * q ^ 2) h2,
    mul_right_inj' h2, mul_right_inj' h2]

/-- Left-scaling invariance of the noncommutative NLS system under
$(\bm{p}, \bm{q}) \mapsto (\bm{a}\bm{p}, \bm{q}\bm{a}^{-1})$ for any nonzero constant element
$\bm{a}$ in a division ring. -/
theorem isNoncommNLSSolution_scale_left
    {dx dt : RingDerivation R} {p q a : R}
    (h : IsNoncommNLSSolution dx dt p q) (ha : a ≠ 0)
    (hdx_a : dx a = 0) (hdt_a : dt a = 0) :
    IsNoncommNLSSolution dx dt (a * p) (q * a⁻¹) := by
  rw [isNoncommNLSSolution_iff] at h ⊢
  rcases h with ⟨hp, hq⟩
  have hdx_ainv : dx a⁻¹ = 0 := by rw [derivation_map_inv dx ha, hdx_a, mul_zero, zero_mul]
  have hdt_ainv : dt a⁻¹ = 0 := by rw [derivation_map_inv dt ha, hdt_a, mul_zero, zero_mul]
  have hdt_ap : dt (a * p) = a * dt p := by rw [dt.leibniz, hdt_a, zero_mul, zero_add]
  have hdx2_ap : dx (dx (a * p)) = a * dx (dx p) := by
    rw [dx.leibniz, hdx_a, zero_mul, zero_add, dx.leibniz, hdx_a, zero_mul, zero_add]
  have hdt_qa : dt (q * a⁻¹) = dt q * a⁻¹ := by rw [dt.leibniz, hdt_ainv, mul_zero, add_zero]
  have hdx2_qa : dx (dx (q * a⁻¹)) = dx (dx q) * a⁻¹ := by
    rw [dx.leibniz, hdx_ainv, mul_zero, add_zero, dx.leibniz, hdx_ainv, mul_zero, add_zero]
  have hpqp : 8 * (a * p) * (q * a⁻¹) * (a * p) = a * (8 * p * q * p) := by
    calc
      8 * (a * p) * (q * a⁻¹) * (a * p) = 8 * a * p * q * (a⁻¹ * a) * p := by noncomm_ring
      _ = a * (8 * p * q * p) := by rw [inv_mul_cancel₀ ha]; noncomm_ring
  have hqpq : 8 * (q * a⁻¹) * (a * p) * (q * a⁻¹) = (8 * q * p * q) * a⁻¹ := by
    calc
      8 * (q * a⁻¹) * (a * p) * (q * a⁻¹) = 8 * q * (a⁻¹ * a) * p * q * a⁻¹ := by noncomm_ring
      _ = (8 * q * p * q) * a⁻¹ := by rw [inv_mul_cancel₀ ha]; noncomm_ring
  constructor
  · rw [hdt_ap, hdx2_ap, hpqp]
    calc
      2 * (a * dt p) = a * (2 * dt p) := by noncomm_ring
      _ = a * dx (dx p) - a * (8 * p * q * p) := by rw [hp]; noncomm_ring
  · rw [hdt_qa, hdx2_qa, hqpq]
    calc
      2 * (dt q * a⁻¹) = (2 * dt q) * a⁻¹ := by noncomm_ring
      _ = -(dx (dx q) * a⁻¹) + 8 * q * p * q * a⁻¹ := by rw [hq]; noncomm_ring

/-- Right-scaling invariance of the noncommutative NLS system under
$(\bm{p}, \bm{q}) \mapsto (\bm{p}\bm{b}, \bm{b}^{-1}\bm{q})$ for any nonzero constant element
$\bm{b}$ in a division ring. -/
theorem isNoncommNLSSolution_scale_right
    {dx dt : RingDerivation R} {p q b : R}
    (h : IsNoncommNLSSolution dx dt p q) (hb : b ≠ 0)
    (hdx_b : dx b = 0) (hdt_b : dt b = 0) :
    IsNoncommNLSSolution dx dt (p * b) (b⁻¹ * q) := by
  rw [isNoncommNLSSolution_iff] at h ⊢
  rcases h with ⟨hp, hq⟩
  have hdx_binv : dx b⁻¹ = 0 := by rw [derivation_map_inv dx hb, hdx_b, mul_zero, zero_mul]
  have hdt_binv : dt b⁻¹ = 0 := by rw [derivation_map_inv dt hb, hdt_b, mul_zero, zero_mul]
  have hdt_pb : dt (p * b) = dt p * b := by rw [dt.leibniz, hdt_b, mul_zero, add_zero]
  have hdx2_pb : dx (dx (p * b)) = dx (dx p) * b := by
    rw [dx.leibniz, hdx_b, mul_zero, add_zero, dx.leibniz, hdx_b, mul_zero, add_zero]
  have hdt_bq : dt (b⁻¹ * q) = b⁻¹ * dt q := by rw [dt.leibniz, hdt_binv, zero_mul, zero_add]
  have hdx2_bq : dx (dx (b⁻¹ * q)) = b⁻¹ * dx (dx q) := by
    rw [dx.leibniz, hdx_binv, zero_mul, zero_add, dx.leibniz, hdx_binv, zero_mul, zero_add]
  have hpqp : 8 * (p * b) * (b⁻¹ * q) * (p * b) = (8 * p * q * p) * b := by
    calc
      8 * (p * b) * (b⁻¹ * q) * (p * b) = 8 * p * (b * b⁻¹) * q * p * b := by noncomm_ring
      _ = (8 * p * q * p) * b := by rw [mul_inv_cancel₀ hb]; noncomm_ring
  have hqpq : 8 * (b⁻¹ * q) * (p * b) * (b⁻¹ * q) = b⁻¹ * (8 * q * p * q) := by
    calc
      8 * (b⁻¹ * q) * (p * b) * (b⁻¹ * q) = 8 * b⁻¹ * q * p * (b * b⁻¹) * q := by noncomm_ring
      _ = b⁻¹ * (8 * q * p * q) := by rw [mul_inv_cancel₀ hb]; noncomm_ring
  constructor
  · rw [hdt_pb, hdx2_pb, hpqp]
    calc
      2 * (dt p * b) = (2 * dt p) * b := by noncomm_ring
      _ = dx (dx p) * b - 8 * p * q * p * b := by rw [hp]; noncomm_ring
  · rw [hdt_bq, hdx2_bq, hqpq]
    calc
      2 * (b⁻¹ * dt q) = b⁻¹ * (2 * dt q) := by noncomm_ring
      _ = -(b⁻¹ * dx (dx q)) + b⁻¹ * (8 * q * p * q) := by rw [hq]; noncomm_ring

end ContinuousLaxPairDiv

/-! ### 3. Quaternion Non-Vacuity and Sign-Discrepancy Counterexamples -/

section QuaternionWitnesses

open scoped Quaternion QuaternionAlgebra

private lemma inner_eq_zero_of_mem_center {R : Type*} [Ring R] (a : R) {z : R}
    (hz : z ∈ Subring.center R) : RingDerivation.inner a z = 0 := by
  rw [RingDerivation.inner_def, mem_center_comm hz, sub_self]

private lemma inner_comm_of_commute {R : Type*} [Ring R] {a b : R} (hab : a * b = b * a)
    (r : R) :
    RingDerivation.inner a (RingDerivation.inner b r) =
      RingDerivation.inner b (RingDerivation.inner a r) := by
  have hlie : ⁅RingDerivation.inner a, RingDerivation.inner b⁆ = 0 := by
    rw [RingDerivation.inner_lie_inner, Ring.lie_def, hab.symm, sub_self,
      RingDerivation.inner_zero]
  have hx := RingDerivation.congr_fun hlie r
  rw [RingDerivation.commutator_apply, RingDerivation.zero_apply] at hx
  exact sub_eq_zero.mp hx

private lemma quat_two_inv : (2 : Quaternion ℝ)⁻¹ = ⟨2⁻¹, 0, 0, 0⟩ := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp

private lemma quat_two_ne_zero : (2 : Quaternion ℝ) ≠ 0 := by
  intro h
  have h1 := congrArg QuaternionAlgebra.re h
  norm_num at h1

/-- The printed system $\bm{p}_t = \frac{1}{2}\bm{p}_{xx} + 4\bm{p}\bm{q}\bm{p}$ and
$\bm{q}_t = -\frac{1}{2}\bm{q}_{xx} - 4\bm{q}\bm{p}\bm{q}$, whose cubic interaction terms have
the opposite signs from the zero-curvature compatibility condition of the noncommutative NLS
Lax pair. -/
def IsPrintedEq12 {R : Type*} [DivisionRing R] (dx dt : RingDerivation R) (p q : R) : Prop :=
  dt p = 2⁻¹ * dx (dx p) + 4 * p * q * p ∧
    dt q = -(2⁻¹ * dx (dx q)) - 4 * q * p * q

theorem isPrintedEq12_iff {R : Type*} [DivisionRing R] (dx dt : RingDerivation R) (p q : R) :
    IsPrintedEq12 dx dt p q ↔
      dt p = 2⁻¹ * dx (dx p) + 4 * p * q * p ∧
        dt q = -(2⁻¹ * dx (dx q)) - 4 * q * p * q := by rfl

private lemma isPrintedEq12_neg_right_iff {R : Type*} [DivisionRing R]
    (dx dt : RingDerivation R) (p q : R) (h2 : (2 : R) ≠ 0) :
    IsPrintedEq12 dx dt p (-q) ↔ IsNoncommNLSSolution dx dt p q := by
  rw [isPrintedEq12_iff, isNoncommNLSSolution_iff_div dx dt p q h2]
  simp only [map_neg, mul_neg, neg_mul, neg_neg, sub_eq_add_neg]
  refine and_congr Iff.rfl ?_
  constructor <;> intro h
  · calc
      dt q = -(-dt q) := by abel
      _ = -(2⁻¹ * dx (dx q)) + 4 * q * p * q := by rw [h]; noncomm_ring
  · rw [h]; noncomm_ring

/-- Genuine noncommutative counterexample over $\mathbb{H} = \mathrm{Quaternion}\ \mathbb{R}$
exhibiting nonzero commuting derivations $(\partial_x, \partial_t)$ and noncommuting quaternions
$(\bm{p}, \bm{q})$ that satisfy the noncommutative NLS system and the zero-curvature condition
for all central spectral parameters while refuting `IsPrintedEq12`. -/
theorem exists_quaternion_isZeroCurvature_not_isPrintedEq12 :
    ∃ (dx dt : RingDerivation (Quaternion ℝ)) (p q : Quaternion ℝ),
      (∀ r : Quaternion ℝ, dx (dt r) = dt (dx r)) ∧
      dx ≠ 0 ∧ dt ≠ 0 ∧
      p ≠ 0 ∧ q ≠ 0 ∧ p * q ≠ q * p ∧
      IsNoncommNLSSolution dx dt p q ∧
      (∀ lam ∈ Subring.center (Quaternion ℝ),
        IsZeroCurvature dx dt (nlsLaxU p q lam) (nlsLaxV dx p q lam)) ∧
      ¬ IsPrintedEq12 dx dt p q := by
  let a : Quaternion ℝ := ⟨0, 0, 0, 2⟩
  let b : Quaternion ℝ := ⟨0, 0, 0, 4⟩
  let dx : RingDerivation (Quaternion ℝ) := RingDerivation.inner a
  let dt : RingDerivation (Quaternion ℝ) := RingDerivation.inner b
  let p : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let q : Quaternion ℝ := ⟨0, 2, 2, 0⟩
  have hab : a * b = b * a := by ext <;> simp [a, b]; norm_num
  have hsol : IsNoncommNLSSolution dx dt p q := by
    rw [isNoncommNLSSolution_iff]
    constructor <;> (ext <;> simp [dx, dt, a, b, p, q, Ring.lie_def] <;> norm_num)
  refine ⟨dx, dt, p, q, inner_comm_of_commute hab, ?_, ?_, ?_, ?_, ?_, hsol, ?_, ?_⟩
  · intro hdx
    have h1 := congrArg QuaternionAlgebra.imJ (RingDerivation.congr_fun hdx p)
    simp [dx, a, p, Ring.lie_def] at h1; norm_num at h1
  · intro hdt
    have h1 := congrArg QuaternionAlgebra.imJ (RingDerivation.congr_fun hdt p)
    simp [dt, b, p, Ring.lie_def] at h1; norm_num at h1
  · intro hp; have h1 := congrArg QuaternionAlgebra.imI hp; norm_num [p] at h1
  · intro hq; have h1 := congrArg QuaternionAlgebra.imI hq; norm_num [q] at h1
  · intro hcomm; have h1 := congrArg QuaternionAlgebra.imK hcomm; norm_num [p, q] at h1
  · intro lam hlam
    exact (isZeroCurvature_nlsLax_iff dx dt p q lam hlam
      (inner_eq_zero_of_mem_center a hlam)
      (inner_eq_zero_of_mem_center b hlam)).mpr hsol
  · rintro ⟨hp, _⟩
    have h1 := congrArg QuaternionAlgebra.imJ hp
    rw [quat_two_inv] at h1
    simp [dx, dt, a, b, p, q, Ring.lie_def] at h1
    norm_num at h1

/-- Non-vacuity witness over $\mathbb{H} = \mathrm{Quaternion}\ \mathbb{R}$ exhibiting nonzero
commuting derivations $(\partial_x, \partial_t)$ and noncommuting nonzero quaternions
$(\bm{p}, \bm{q})$ solving `IsNoncommNLSSolution` and the zero-curvature condition for every
central spectral parameter. -/
theorem exists_noncomm_quaternion_isNoncommNLSSolution :
    ∃ (dx dt : RingDerivation (Quaternion ℝ)) (p q : Quaternion ℝ),
      (∀ r : Quaternion ℝ, dx (dt r) = dt (dx r)) ∧
      dx ≠ 0 ∧ dt ≠ 0 ∧
      p ≠ 0 ∧ q ≠ 0 ∧ p * q ≠ q * p ∧
      IsNoncommNLSSolution dx dt p q ∧
      ∀ lam ∈ Subring.center (Quaternion ℝ),
        IsZeroCurvature dx dt (nlsLaxU p q lam) (nlsLaxV dx p q lam) := by
  rcases exists_quaternion_isZeroCurvature_not_isPrintedEq12 with
    ⟨dx, dt, p, q, hcomm, hdx, hdt, hp, hq, hpq, hsol, hzc, _⟩
  exact ⟨dx, dt, p, q, hcomm, hdx, hdt, hp, hq, hpq, hsol, hzc⟩

/-- Dual noncommutative counterexample over $\mathbb{H} = \mathrm{Quaternion}\ \mathbb{R}$
exhibiting nonzero commuting derivations $(\partial_x, \partial_t)$ and noncommuting quaternions
$(\bm{p}, \bm{q})$ that satisfy `IsPrintedEq12` while failing `IsNoncommNLSSolution` and the
zero-curvature condition for every central spectral parameter. -/
theorem exists_quaternion_isPrintedEq12_not_isZeroCurvature :
    ∃ (dx dt : RingDerivation (Quaternion ℝ)) (p q : Quaternion ℝ),
      (∀ r : Quaternion ℝ, dx (dt r) = dt (dx r)) ∧
      dx ≠ 0 ∧ dt ≠ 0 ∧
      p ≠ 0 ∧ q ≠ 0 ∧ p * q ≠ q * p ∧
      IsPrintedEq12 dx dt p q ∧
      ¬ IsNoncommNLSSolution dx dt p q ∧
      ∀ lam ∈ Subring.center (Quaternion ℝ),
        ¬ IsZeroCurvature dx dt (nlsLaxU p q lam) (nlsLaxV dx p q lam) := by
  let a : Quaternion ℝ := ⟨0, 0, 0, 2⟩
  let b : Quaternion ℝ := ⟨0, 0, 0, 4⟩
  let dx : RingDerivation (Quaternion ℝ) := RingDerivation.inner a
  let dt : RingDerivation (Quaternion ℝ) := RingDerivation.inner b
  let p : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let q : Quaternion ℝ := ⟨0, 2, 2, 0⟩
  have hab : a * b = b * a := by ext <;> simp [a, b]; norm_num
  have hsol : IsNoncommNLSSolution dx dt p q := by
    rw [isNoncommNLSSolution_iff]
    constructor <;> (ext <;> simp [dx, dt, a, b, p, q, Ring.lie_def] <;> norm_num)
  have hnot_sol : ¬ IsNoncommNLSSolution dx dt p (-q) := by
    rw [isNoncommNLSSolution_iff]
    rintro ⟨hp, _⟩
    have h1 := congrArg QuaternionAlgebra.imJ hp
    simp [dx, dt, a, b, p, q, Ring.lie_def] at h1
    norm_num at h1
  refine ⟨dx, dt, p, -q, inner_comm_of_commute hab, ?_, ?_, ?_, ?_, ?_,
    (isPrintedEq12_neg_right_iff dx dt p q quat_two_ne_zero).mpr hsol, hnot_sol, ?_⟩
  · intro hdx
    have h1 := congrArg QuaternionAlgebra.imJ (RingDerivation.congr_fun hdx p)
    simp [dx, a, p, Ring.lie_def] at h1; norm_num at h1
  · intro hdt
    have h1 := congrArg QuaternionAlgebra.imJ (RingDerivation.congr_fun hdt p)
    simp [dt, b, p, Ring.lie_def] at h1; norm_num at h1
  · intro hp; have h1 := congrArg QuaternionAlgebra.imI hp; norm_num [p] at h1
  · intro hq; have h1 := congrArg QuaternionAlgebra.imI hq; norm_num [q] at h1
  · intro hcomm
    have h1 := congrArg QuaternionAlgebra.imK hcomm
    simp [p, q] at h1
    norm_num at h1
  · intro lam hlam hzc
    exact hnot_sol ((isZeroCurvature_nlsLax_iff dx dt p (-q) lam hlam
      (inner_eq_zero_of_mem_center a hlam)
      (inner_eq_zero_of_mem_center b hlam)).mp hzc)

end QuaternionWitnesses

end Papers.arxiv_2507_11670
