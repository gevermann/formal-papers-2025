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
import Mathlib.Tactic.NoncommRing

/-!
# Shared $2 \times 2$ Darboux and Lax Matrices and Schur-Complement Invertibility

Constructs the canonical $2 \times 2$ linear Darboux and Lax matrices appearing across Sections 3–5
of `Noncommutative_NLS.tex` (`arXiv:2507.11670v1`) together with
explicit two-sided inverses and `IsUnit` invertibility theorems over arbitrary division rings.

## Main declarations

- `darbouxMatM`, `darbouxMatMInv`, `darbouxMatM_mul_inv`, `darbouxMatMInv_mul`,
  `isUnit_darbouxMatM`: rank-1 linear Darboux matrix $\mathrm{M}(x, y, z; \lambda)$ (`DT-10`).
- `ayLaxMat`, `isUnit_ayLaxMat`: reduced Adler–Yamilov Lax/Darboux matrix
  $\mathrm{M}(x, y; a, \lambda)$ (`DT2-10`, `eq:matM-AY`).
- `darbouxMatK`, `darbouxMatKInv`, `darbouxMatK_mul_inv`, `darbouxMatKInv_mul`,
  `isUnit_darbouxMatK`: second rank-1 linear Darboux matrix
  $\mathrm{K}(g, \tilde{p}, q; \lambda)$ (`DT-01`).
- `darbouxMatMDege`, `darbouxMatMDegeInv`, `isUnit_darbouxMatMDege`: first degenerate Darboux
  matrix $\mathrm{M}(f, p; \lambda)$ (`DT-10-deg`).
- `darbouxMatKDege`, `darbouxMatKDegeInv`, `isUnit_darbouxMatKDege`: second degenerate Darboux
  matrix $\mathrm{K}(g, q; \lambda)$ (`DT-01-deg`).

## Source correspondence

- Section 3, Section 4, and Section 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_11670

/-! ### 1. Non-Degenerate Darboux Matrix `M` (`DT-10`) and Adler–Yamilov Matrix (`DT2-10`) -/

/-- The primary rank-1 linear Darboux matrix
$\mathrm{M}(x, y, z; \lambda) = \begin{pmatrix} \lambda + x & y \\ z & 1 \end{pmatrix}$
(`DT-10`). -/
def darbouxMatM {R : Type*} [Ring R] (x y z lam : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then lam + x
    else if i = 0 ∧ j = 1 then y
    else if i = 1 ∧ j = 0 then z
    else 1

theorem darbouxMatM_def {R : Type*} [Ring R] (x y z lam : R) :
    darbouxMatM x y z lam =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then lam + x
        else if i = 0 ∧ j = 1 then y
        else if i = 1 ∧ j = 0 then z
        else 1 := by rfl

@[simp]
theorem darbouxMatM_00 {R : Type*} [Ring R] (x y z lam : R) :
    darbouxMatM x y z lam 0 0 = lam + x := by rfl

@[simp]
theorem darbouxMatM_01 {R : Type*} [Ring R] (x y z lam : R) :
    darbouxMatM x y z lam 0 1 = y := by rfl

@[simp]
theorem darbouxMatM_10 {R : Type*} [Ring R] (x y z lam : R) :
    darbouxMatM x y z lam 1 0 = z := by rfl

@[simp]
theorem darbouxMatM_11 {R : Type*} [Ring R] (x y z lam : R) :
    darbouxMatM x y z lam 1 1 = 1 := by rfl

/-- Explicit Schur-complement inverse of `darbouxMatM x y z lam` when $\lambda + x - yz \ne 0$. -/
def darbouxMatMInv {R : Type*} [DivisionRing R] (x y z lam : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (lam + x - y * z)⁻¹
    else if i = 0 ∧ j = 1 then -(lam + x - y * z)⁻¹ * y
    else if i = 1 ∧ j = 0 then -z * (lam + x - y * z)⁻¹
    else 1 + z * (lam + x - y * z)⁻¹ * y

theorem darbouxMatMInv_def {R : Type*} [DivisionRing R] (x y z lam : R) :
    darbouxMatMInv x y z lam =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then (lam + x - y * z)⁻¹
        else if i = 0 ∧ j = 1 then -(lam + x - y * z)⁻¹ * y
        else if i = 1 ∧ j = 0 then -z * (lam + x - y * z)⁻¹
        else 1 + z * (lam + x - y * z)⁻¹ * y := by rfl

@[simp]
theorem darbouxMatMInv_00 {R : Type*} [DivisionRing R] (x y z lam : R) :
    darbouxMatMInv x y z lam 0 0 = (lam + x - y * z)⁻¹ := by rfl

@[simp]
theorem darbouxMatMInv_01 {R : Type*} [DivisionRing R] (x y z lam : R) :
    darbouxMatMInv x y z lam 0 1 = -(lam + x - y * z)⁻¹ * y := by rfl

@[simp]
theorem darbouxMatMInv_10 {R : Type*} [DivisionRing R] (x y z lam : R) :
    darbouxMatMInv x y z lam 1 0 = -z * (lam + x - y * z)⁻¹ := by rfl

@[simp]
theorem darbouxMatMInv_11 {R : Type*} [DivisionRing R] (x y z lam : R) :
    darbouxMatMInv x y z lam 1 1 = 1 + z * (lam + x - y * z)⁻¹ * y := by rfl

/-- Right-inverse identity $\mathrm{M}(x, y, z; \lambda) \mathrm{M}^{-1}(x, y, z; \lambda) = I_2$
when $\lambda + x - yz \ne 0$. -/
theorem darbouxMatM_mul_inv {R : Type*} [DivisionRing R] {x y z lam : R}
    (h : lam + x - y * z ≠ 0) :
    darbouxMatM x y z lam * darbouxMatMInv x y z lam = 1 := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · rw [mat2_mul_apply_00]
    simp only [darbouxMatM_00, darbouxMatM_01, darbouxMatMInv_00, darbouxMatMInv_10,
      Matrix.one_apply_eq]
    have h1 : (lam + x) * (lam + x - y * z)⁻¹ + y * (-z * (lam + x - y * z)⁻¹) =
        (lam + x - y * z) * (lam + x - y * z)⁻¹ := by noncomm_ring
    rw [h1, mul_inv_cancel₀ h]
  · rw [mat2_mul_apply_01]
    simp only [darbouxMatM_00, darbouxMatM_01, darbouxMatMInv_01, darbouxMatMInv_11,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    have h1 : (lam + x) * (-(lam + x - y * z)⁻¹ * y) +
        y * (1 + z * (lam + x - y * z)⁻¹ * y) =
        -(lam + x - y * z) * (lam + x - y * z)⁻¹ * y + y := by noncomm_ring
    rw [h1, neg_mul, mul_inv_cancel₀ h, neg_one_mul, neg_add_cancel]
  · rw [mat2_mul_apply_10]
    simp only [darbouxMatM_10, darbouxMatM_11, darbouxMatMInv_00, darbouxMatMInv_10,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    noncomm_ring
  · rw [mat2_mul_apply_11]
    simp only [darbouxMatM_10, darbouxMatM_11, darbouxMatMInv_01, darbouxMatMInv_11,
      Matrix.one_apply_eq]
    noncomm_ring

/-- Left-inverse identity $\mathrm{M}^{-1}(x, y, z; \lambda) \mathrm{M}(x, y, z; \lambda) = I_2$
when $\lambda + x - yz \ne 0$. -/
theorem darbouxMatMInv_mul {R : Type*} [DivisionRing R] {x y z lam : R}
    (h : lam + x - y * z ≠ 0) :
    darbouxMatMInv x y z lam * darbouxMatM x y z lam = 1 := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · rw [mat2_mul_apply_00]
    simp only [darbouxMatM_00, darbouxMatM_10, darbouxMatMInv_00, darbouxMatMInv_01,
      Matrix.one_apply_eq]
    have h1 : (lam + x - y * z)⁻¹ * (lam + x) + -(lam + x - y * z)⁻¹ * y * z =
        (lam + x - y * z)⁻¹ * (lam + x - y * z) := by noncomm_ring
    rw [h1, inv_mul_cancel₀ h]
  · rw [mat2_mul_apply_01]
    simp only [darbouxMatM_01, darbouxMatM_11, darbouxMatMInv_00, darbouxMatMInv_01,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    noncomm_ring
  · rw [mat2_mul_apply_10]
    simp only [darbouxMatM_00, darbouxMatM_10, darbouxMatMInv_10, darbouxMatMInv_11,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    have h1 : -z * (lam + x - y * z)⁻¹ * (lam + x) +
        (1 + z * (lam + x - y * z)⁻¹ * y) * z =
        -z * ((lam + x - y * z)⁻¹ * (lam + x - y * z)) + z := by noncomm_ring
    rw [h1, inv_mul_cancel₀ h, mul_one, neg_add_cancel]
  · rw [mat2_mul_apply_11]
    simp only [darbouxMatM_01, darbouxMatM_11, darbouxMatMInv_10, darbouxMatMInv_11,
      Matrix.one_apply_eq]
    noncomm_ring

/-- The Darboux matrix $\mathrm{M}(x, y, z; \lambda)$ is invertible in $M_2(R)$ whenever its
Schur complement $\lambda + x - yz$ is nonzero. -/
theorem isUnit_darbouxMatM {R : Type*} [DivisionRing R] {x y z lam : R}
    (h : lam + x - y * z ≠ 0) : IsUnit (darbouxMatM x y z lam) :=
  ⟨⟨darbouxMatM x y z lam, darbouxMatMInv x y z lam,
    darbouxMatM_mul_inv h, darbouxMatMInv_mul h⟩, rfl⟩

/-- The reduced Adler–Yamilov Lax/Darboux matrix
$\mathrm{M}(x, y; a, \lambda) = \begin{pmatrix} \lambda + a + xy & x \\ y & 1 \end{pmatrix}$
(`DT2-10`, `eq:matM-AY`). -/
def ayLaxMat {R : Type*} [Ring R] (x y a lam : R) : Matrix (Fin 2) (Fin 2) R :=
  darbouxMatM (a + x * y) x y lam

theorem ayLaxMat_def {R : Type*} [Ring R] (x y a lam : R) :
    ayLaxMat x y a lam = darbouxMatM (a + x * y) x y lam := by rfl

@[simp]
theorem ayLaxMat_00 {R : Type*} [Ring R] (x y a lam : R) :
    ayLaxMat x y a lam 0 0 = lam + (a + x * y) := by rfl

@[simp]
theorem ayLaxMat_01 {R : Type*} [Ring R] (x y a lam : R) :
    ayLaxMat x y a lam 0 1 = x := by rfl

@[simp]
theorem ayLaxMat_10 {R : Type*} [Ring R] (x y a lam : R) :
    ayLaxMat x y a lam 1 0 = y := by rfl

@[simp]
theorem ayLaxMat_11 {R : Type*} [Ring R] (x y a lam : R) :
    ayLaxMat x y a lam 1 1 = 1 := by rfl

/-- The reduced Adler–Yamilov matrix $\mathrm{M}(x, y; a, \lambda)$ is invertible in $M_2(R)$
whenever $\lambda + a \ne 0$. -/
theorem isUnit_ayLaxMat {R : Type*} [DivisionRing R] {x y a lam : R}
    (h : lam + a ≠ 0) : IsUnit (ayLaxMat x y a lam) := by
  rw [ayLaxMat_def]
  apply isUnit_darbouxMatM
  have h1 : lam + (a + x * y) - x * y = lam + a := by abel
  rwa [h1]

/-! ### 2. Non-Degenerate Darboux Matrix `K` (`DT-01`) -/

/-- The second rank-1 linear Darboux matrix
$\mathrm{K}(g, \tilde{p}, q; \lambda) =
\begin{pmatrix} 1 & \tilde{p} \\ q & -\lambda + g \end{pmatrix}$ (`DT-01`). -/
def darbouxMatK {R : Type*} [Ring R] (g ptilde q lam : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 0 ∧ j = 1 then ptilde
    else if i = 1 ∧ j = 0 then q
    else -lam + g

theorem darbouxMatK_def {R : Type*} [Ring R] (g ptilde q lam : R) :
    darbouxMatK g ptilde q lam =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1
        else if i = 0 ∧ j = 1 then ptilde
        else if i = 1 ∧ j = 0 then q
        else -lam + g := by rfl

@[simp]
theorem darbouxMatK_00 {R : Type*} [Ring R] (g ptilde q lam : R) :
    darbouxMatK g ptilde q lam 0 0 = 1 := by rfl

@[simp]
theorem darbouxMatK_01 {R : Type*} [Ring R] (g ptilde q lam : R) :
    darbouxMatK g ptilde q lam 0 1 = ptilde := by rfl

@[simp]
theorem darbouxMatK_10 {R : Type*} [Ring R] (g ptilde q lam : R) :
    darbouxMatK g ptilde q lam 1 0 = q := by rfl

@[simp]
theorem darbouxMatK_11 {R : Type*} [Ring R] (g ptilde q lam : R) :
    darbouxMatK g ptilde q lam 1 1 = -lam + g := by rfl

/-- Explicit Schur-complement inverse of `darbouxMatK g ptilde q lam` when
$-\lambda + g - q\tilde{p} \ne 0$. -/
def darbouxMatKInv {R : Type*} [DivisionRing R] (g ptilde q lam : R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 + ptilde * (-lam + g - q * ptilde)⁻¹ * q
    else if i = 0 ∧ j = 1 then -ptilde * (-lam + g - q * ptilde)⁻¹
    else if i = 1 ∧ j = 0 then -(-lam + g - q * ptilde)⁻¹ * q
    else (-lam + g - q * ptilde)⁻¹

theorem darbouxMatKInv_def {R : Type*} [DivisionRing R] (g ptilde q lam : R) :
    darbouxMatKInv g ptilde q lam =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1 + ptilde * (-lam + g - q * ptilde)⁻¹ * q
        else if i = 0 ∧ j = 1 then -ptilde * (-lam + g - q * ptilde)⁻¹
        else if i = 1 ∧ j = 0 then -(-lam + g - q * ptilde)⁻¹ * q
        else (-lam + g - q * ptilde)⁻¹ := by rfl

@[simp]
theorem darbouxMatKInv_00 {R : Type*} [DivisionRing R] (g ptilde q lam : R) :
    darbouxMatKInv g ptilde q lam 0 0 = 1 + ptilde * (-lam + g - q * ptilde)⁻¹ * q := by rfl

@[simp]
theorem darbouxMatKInv_01 {R : Type*} [DivisionRing R] (g ptilde q lam : R) :
    darbouxMatKInv g ptilde q lam 0 1 = -ptilde * (-lam + g - q * ptilde)⁻¹ := by rfl

@[simp]
theorem darbouxMatKInv_10 {R : Type*} [DivisionRing R] (g ptilde q lam : R) :
    darbouxMatKInv g ptilde q lam 1 0 = -(-lam + g - q * ptilde)⁻¹ * q := by rfl

@[simp]
theorem darbouxMatKInv_11 {R : Type*} [DivisionRing R] (g ptilde q lam : R) :
    darbouxMatKInv g ptilde q lam 1 1 = (-lam + g - q * ptilde)⁻¹ := by rfl

/-- Right-inverse identity
$\mathrm{K}(g, \tilde{p}, q; \lambda) \mathrm{K}^{-1}(g, \tilde{p}, q; \lambda) = I_2$ when
$-\lambda + g - q\tilde{p} \ne 0$. -/
theorem darbouxMatK_mul_inv {R : Type*} [DivisionRing R] {g ptilde q lam : R}
    (h : -lam + g - q * ptilde ≠ 0) :
    darbouxMatK g ptilde q lam * darbouxMatKInv g ptilde q lam = 1 := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · rw [mat2_mul_apply_00]
    simp only [darbouxMatK_00, darbouxMatK_01, darbouxMatKInv_00, darbouxMatKInv_10,
      Matrix.one_apply_eq]
    noncomm_ring
  · rw [mat2_mul_apply_01]
    simp only [darbouxMatK_00, darbouxMatK_01, darbouxMatKInv_01, darbouxMatKInv_11,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    noncomm_ring
  · rw [mat2_mul_apply_10]
    simp only [darbouxMatK_10, darbouxMatK_11, darbouxMatKInv_00, darbouxMatKInv_10,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    have h1 : q * (1 + ptilde * (-lam + g - q * ptilde)⁻¹ * q) +
        (-lam + g) * (-(-lam + g - q * ptilde)⁻¹ * q) =
        -(-lam + g - q * ptilde) * (-lam + g - q * ptilde)⁻¹ * q + q := by noncomm_ring
    rw [h1, neg_mul, mul_inv_cancel₀ h, neg_one_mul, neg_add_cancel]
  · rw [mat2_mul_apply_11]
    simp only [darbouxMatK_10, darbouxMatK_11, darbouxMatKInv_01, darbouxMatKInv_11,
      Matrix.one_apply_eq]
    have h1 : q * (-ptilde * (-lam + g - q * ptilde)⁻¹) +
        (-lam + g) * (-lam + g - q * ptilde)⁻¹ =
        (-lam + g - q * ptilde) * (-lam + g - q * ptilde)⁻¹ := by noncomm_ring
    rw [h1, mul_inv_cancel₀ h]

/-- Left-inverse identity
$\mathrm{K}^{-1}(g, \tilde{p}, q; \lambda) \mathrm{K}(g, \tilde{p}, q; \lambda) = I_2$ when
$-\lambda + g - q\tilde{p} \ne 0$. -/
theorem darbouxMatKInv_mul {R : Type*} [DivisionRing R] {g ptilde q lam : R}
    (h : -lam + g - q * ptilde ≠ 0) :
    darbouxMatKInv g ptilde q lam * darbouxMatK g ptilde q lam = 1 := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · rw [mat2_mul_apply_00]
    simp only [darbouxMatK_00, darbouxMatK_10, darbouxMatKInv_00, darbouxMatKInv_01,
      Matrix.one_apply_eq]
    noncomm_ring
  · rw [mat2_mul_apply_01]
    simp only [darbouxMatK_01, darbouxMatK_11, darbouxMatKInv_00, darbouxMatKInv_01,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    have h1 : (1 + ptilde * (-lam + g - q * ptilde)⁻¹ * q) * ptilde +
        -ptilde * (-lam + g - q * ptilde)⁻¹ * (-lam + g) =
        -ptilde * ((-lam + g - q * ptilde)⁻¹ * (-lam + g - q * ptilde)) + ptilde := by
      noncomm_ring
    rw [h1, inv_mul_cancel₀ h, mul_one, neg_add_cancel]
  · rw [mat2_mul_apply_10]
    simp only [darbouxMatK_00, darbouxMatK_10, darbouxMatKInv_10, darbouxMatKInv_11,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    noncomm_ring
  · rw [mat2_mul_apply_11]
    simp only [darbouxMatK_01, darbouxMatK_11, darbouxMatKInv_10, darbouxMatKInv_11,
      Matrix.one_apply_eq]
    have h1 : -(-lam + g - q * ptilde)⁻¹ * q * ptilde +
        (-lam + g - q * ptilde)⁻¹ * (-lam + g) =
        (-lam + g - q * ptilde)⁻¹ * (-lam + g - q * ptilde) := by noncomm_ring
    rw [h1, inv_mul_cancel₀ h]

/-- The Darboux matrix $\mathrm{K}(g, \tilde{p}, q; \lambda)$ is invertible in $M_2(R)$ whenever
$-\lambda + g - q\tilde{p} \ne 0$. -/
theorem isUnit_darbouxMatK {R : Type*} [DivisionRing R] {g ptilde q lam : R}
    (h : -lam + g - q * ptilde ≠ 0) : IsUnit (darbouxMatK g ptilde q lam) :=
  ⟨⟨darbouxMatK g ptilde q lam, darbouxMatKInv g ptilde q lam,
    darbouxMatK_mul_inv h, darbouxMatKInv_mul h⟩, rfl⟩

/-! ### 3. Degenerate Darboux Matrices (`DT-10-deg`, `DT-01-deg`) -/

/-- The first degenerate Darboux matrix
$\mathrm{M}(f, p; \lambda) = \begin{pmatrix} \lambda + f & p \\ p^{-1} & 0 \end{pmatrix}$
(`DT-10-deg`). -/
def darbouxMatMDege {R : Type*} [DivisionRing R] (f p lam : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then lam + f
    else if i = 0 ∧ j = 1 then p
    else if i = 1 ∧ j = 0 then p⁻¹
    else 0

theorem darbouxMatMDege_def {R : Type*} [DivisionRing R] (f p lam : R) :
    darbouxMatMDege f p lam =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then lam + f
        else if i = 0 ∧ j = 1 then p
        else if i = 1 ∧ j = 0 then p⁻¹
        else 0 := by rfl

@[simp]
theorem darbouxMatMDege_00 {R : Type*} [DivisionRing R] (f p lam : R) :
    darbouxMatMDege f p lam 0 0 = lam + f := by rfl

@[simp]
theorem darbouxMatMDege_01 {R : Type*} [DivisionRing R] (f p lam : R) :
    darbouxMatMDege f p lam 0 1 = p := by rfl

@[simp]
theorem darbouxMatMDege_10 {R : Type*} [DivisionRing R] (f p lam : R) :
    darbouxMatMDege f p lam 1 0 = p⁻¹ := by rfl

@[simp]
theorem darbouxMatMDege_11 {R : Type*} [DivisionRing R] (f p lam : R) :
    darbouxMatMDege f p lam 1 1 = 0 := by rfl

/-- Explicit inverse of `darbouxMatMDege f p lam` for $p \ne 0$. -/
def darbouxMatMDegeInv {R : Type*} [DivisionRing R] (f p lam : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 0
    else if i = 0 ∧ j = 1 then p
    else if i = 1 ∧ j = 0 then p⁻¹
    else -p⁻¹ * (lam + f) * p

@[simp]
theorem darbouxMatMDegeInv_00 {R : Type*} [DivisionRing R] (f p lam : R) :
    darbouxMatMDegeInv f p lam 0 0 = 0 := by rfl

@[simp]
theorem darbouxMatMDegeInv_01 {R : Type*} [DivisionRing R] (f p lam : R) :
    darbouxMatMDegeInv f p lam 0 1 = p := by rfl

@[simp]
theorem darbouxMatMDegeInv_10 {R : Type*} [DivisionRing R] (f p lam : R) :
    darbouxMatMDegeInv f p lam 1 0 = p⁻¹ := by rfl

@[simp]
theorem darbouxMatMDegeInv_11 {R : Type*} [DivisionRing R] (f p lam : R) :
    darbouxMatMDegeInv f p lam 1 1 = -p⁻¹ * (lam + f) * p := by rfl

/-- The degenerate Darboux matrix $\mathrm{M}(f, p; \lambda)$ is invertible in $M_2(R)$ whenever
$p \ne 0$. -/
theorem isUnit_darbouxMatMDege {R : Type*} [DivisionRing R] (f : R) {p : R} (hp : p ≠ 0)
    (lam : R) : IsUnit (darbouxMatMDege f p lam) := by
  refine ⟨⟨darbouxMatMDege f p lam, darbouxMatMDegeInv f p lam, ?_, ?_⟩, rfl⟩
  · refine mat2_ext ?_ ?_ ?_ ?_
    · rw [mat2_mul_apply_00]
      simp [mul_inv_cancel₀ hp]
    · rw [mat2_mul_apply_01]
      simp only [darbouxMatMDege_00, darbouxMatMDege_01, darbouxMatMDegeInv_01,
        darbouxMatMDegeInv_11, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      have h1 : (lam + f) * p + p * (-p⁻¹ * (lam + f) * p) =
          (lam + f) * p - (p * p⁻¹) * (lam + f) * p := by noncomm_ring
      rw [h1, mul_inv_cancel₀ hp, one_mul, sub_self]
    · rw [mat2_mul_apply_10]
      simp
    · rw [mat2_mul_apply_11]
      simp [inv_mul_cancel₀ hp]
  · refine mat2_ext ?_ ?_ ?_ ?_
    · rw [mat2_mul_apply_00]
      simp [mul_inv_cancel₀ hp]
    · rw [mat2_mul_apply_01]
      simp
    · rw [mat2_mul_apply_10]
      simp only [darbouxMatMDege_00, darbouxMatMDege_10, darbouxMatMDegeInv_10,
        darbouxMatMDegeInv_11, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      have h1 : p⁻¹ * (lam + f) + -p⁻¹ * (lam + f) * p * p⁻¹ =
          p⁻¹ * (lam + f) - p⁻¹ * (lam + f) * (p * p⁻¹) := by noncomm_ring
      rw [h1, mul_inv_cancel₀ hp, mul_one, sub_self]
    · rw [mat2_mul_apply_11]
      simp [inv_mul_cancel₀ hp]

/-- The second degenerate Darboux matrix
$\mathrm{K}(g, q; \lambda) = \begin{pmatrix} 0 & q^{-1} \\ q & -\lambda + g \end{pmatrix}$
(`DT-01-deg`). -/
def darbouxMatKDege {R : Type*} [DivisionRing R] (g q lam : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 0
    else if i = 0 ∧ j = 1 then q⁻¹
    else if i = 1 ∧ j = 0 then q
    else -lam + g

theorem darbouxMatKDege_def {R : Type*} [DivisionRing R] (g q lam : R) :
    darbouxMatKDege g q lam =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 0
        else if i = 0 ∧ j = 1 then q⁻¹
        else if i = 1 ∧ j = 0 then q
        else -lam + g := by rfl

@[simp]
theorem darbouxMatKDege_00 {R : Type*} [DivisionRing R] (g q lam : R) :
    darbouxMatKDege g q lam 0 0 = 0 := by rfl

@[simp]
theorem darbouxMatKDege_01 {R : Type*} [DivisionRing R] (g q lam : R) :
    darbouxMatKDege g q lam 0 1 = q⁻¹ := by rfl

@[simp]
theorem darbouxMatKDege_10 {R : Type*} [DivisionRing R] (g q lam : R) :
    darbouxMatKDege g q lam 1 0 = q := by rfl

@[simp]
theorem darbouxMatKDege_11 {R : Type*} [DivisionRing R] (g q lam : R) :
    darbouxMatKDege g q lam 1 1 = -lam + g := by rfl

/-- Explicit inverse of `darbouxMatKDege g q lam` for $q \ne 0$. -/
def darbouxMatKDegeInv {R : Type*} [DivisionRing R] (g q lam : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -q⁻¹ * (-lam + g) * q
    else if i = 0 ∧ j = 1 then q⁻¹
    else if i = 1 ∧ j = 0 then q
    else 0

@[simp]
theorem darbouxMatKDegeInv_00 {R : Type*} [DivisionRing R] (g q lam : R) :
    darbouxMatKDegeInv g q lam 0 0 = -q⁻¹ * (-lam + g) * q := by rfl

@[simp]
theorem darbouxMatKDegeInv_01 {R : Type*} [DivisionRing R] (g q lam : R) :
    darbouxMatKDegeInv g q lam 0 1 = q⁻¹ := by rfl

@[simp]
theorem darbouxMatKDegeInv_10 {R : Type*} [DivisionRing R] (g q lam : R) :
    darbouxMatKDegeInv g q lam 1 0 = q := by rfl

@[simp]
theorem darbouxMatKDegeInv_11 {R : Type*} [DivisionRing R] (g q lam : R) :
    darbouxMatKDegeInv g q lam 1 1 = 0 := by rfl

/-- The degenerate Darboux matrix $\mathrm{K}(g, q; \lambda)$ is invertible in $M_2(R)$ whenever
$q \ne 0$. -/
theorem isUnit_darbouxMatKDege {R : Type*} [DivisionRing R] (g : R) {q : R} (hq : q ≠ 0)
    (lam : R) : IsUnit (darbouxMatKDege g q lam) := by
  refine ⟨⟨darbouxMatKDege g q lam, darbouxMatKDegeInv g q lam, ?_, ?_⟩, rfl⟩
  · refine mat2_ext ?_ ?_ ?_ ?_
    · rw [mat2_mul_apply_00]
      simp [inv_mul_cancel₀ hq]
    · rw [mat2_mul_apply_01]
      simp
    · rw [mat2_mul_apply_10]
      simp only [darbouxMatKDege_10, darbouxMatKDege_11, darbouxMatKDegeInv_00,
        darbouxMatKDegeInv_10, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      have h1 : q * (-q⁻¹ * (-lam + g) * q) + (-lam + g) * q =
          -(q * q⁻¹) * (-lam + g) * q + (-lam + g) * q := by noncomm_ring
      rw [h1, mul_inv_cancel₀ hq]
      noncomm_ring
    · rw [mat2_mul_apply_11]
      simp [mul_inv_cancel₀ hq]
  · refine mat2_ext ?_ ?_ ?_ ?_
    · rw [mat2_mul_apply_00]
      simp [inv_mul_cancel₀ hq]
    · rw [mat2_mul_apply_01]
      simp only [darbouxMatKDege_01, darbouxMatKDege_11, darbouxMatKDegeInv_00,
        darbouxMatKDegeInv_01, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      have h1 : -q⁻¹ * (-lam + g) * q * q⁻¹ + q⁻¹ * (-lam + g) =
          -q⁻¹ * (-lam + g) * (q * q⁻¹) + q⁻¹ * (-lam + g) := by noncomm_ring
      rw [h1, mul_inv_cancel₀ hq]
      noncomm_ring
    · rw [mat2_mul_apply_10]
      simp
    · rw [mat2_mul_apply_11]
      simp [mul_inv_cancel₀ hq]

end Papers.arxiv_2507_11670
