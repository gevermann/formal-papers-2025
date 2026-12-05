module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Konstantinou-Rizos, P. Xenitidis,
   "Integrable discretisations of the noncommutative NLS equation", arXiv:2507.11670 (v1),
   https://arxiv.org/abs/2507.11670. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Papers.arxiv_2507_11670.DarbouxMatrices
public import Papers.arxiv_2507_11670.ContinuousLax
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Spectral Decomposition and Branch Normalizations for Theorem 1

Spectral-degree decomposition of the linear Darboux ansatz $\mathrm{M}(\lambda) =
\lambda \mathrm{M}^{(1)} + \mathrm{M}^{(0)}$, coefficient equations (`eq:der-DT`, `l2`, `l1`,
`l0`, `l0b`, `l0c`), and Branch 1 / Branch 2 scaling normalizations for Theorem 1 in Section 3 of
`Noncommutative_NLS.tex` (`arXiv:2507.11670v1`), using standard
Lean axioms.

## Main declarations

- **Spectral-Degree Decomposition & Linear Darboux Ansatz**:
  `nlsLaxU1`, `nlsLaxU0`, `nlsLaxU_eq_add`, `darbouxM0`, `darbouxM1Diag`, `contLinearDarbouxM`,
  `contLinearDarbouxM_defect_expand`.
- **Coefficient Equations (`eq:der-DT`, `l2`, `l1`, `l0`, `l0b`, `l0c`)**:
  `darboux_lambda_sq_comm_iff`, `darboux_lambda_one_iff`,
  `contLinearDarbouxM_intertwine_nlsLaxU_iff`, `finrank_span_darbouxM1Diag_eq_one_iff`.
- **Branch 1 & Branch 2 Normalizations (`l0c`)**:
  `IsContDarbouxBT10`, `IsContDarbouxBT10Dege`, `IsContDarbouxBT01`, `IsContDarbouxBT01Dege`,
  `darboux_lambda_zero_branch1_iff`,
  `contDarboux_branch1_nondeg_left_normalize`, `contDarboux_branch1_deg_normalize`,
  `darboux_lambda_zero_branch2_iff`, `contDarboux_branch2_nondeg_normalize`,
  `contDarboux_branch2_deg_normalize`.
-/

public section

namespace Papers.arxiv_2507_11670

/-! ### 1. Spectral-Degree Decomposition and Linear Darboux Ansatz -/

section SpectralDecomposition

variable {R : Type*}

/-- General $2 \times 2$ constant-term matrix
$\mathrm{M}^{(0)} = \begin{pmatrix} \bm{f} & \bm{r} \\ \bm{s} & \bm{g} \end{pmatrix}$
in the proof of Theorem 1. -/
def darbouxM0 (f r s g : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then f
    else if i = 0 ∧ j = 1 then r
    else if i = 1 ∧ j = 0 then s
    else g

theorem darbouxM0_def (f r s g : R) :
    darbouxM0 f r s g =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then f
        else if i = 0 ∧ j = 1 then r
        else if i = 1 ∧ j = 0 then s
        else g := by rfl

@[simp] theorem darbouxM0_00 (f r s g : R) : darbouxM0 f r s g 0 0 = f := by rfl
@[simp] theorem darbouxM0_01 (f r s g : R) : darbouxM0 f r s g 0 1 = r := by rfl
@[simp] theorem darbouxM0_10 (f r s g : R) : darbouxM0 f r s g 1 0 = s := by rfl
@[simp] theorem darbouxM0_11 (f r s g : R) : darbouxM0 f r s g 1 1 = g := by rfl

variable [Ring R]

/-- The leading coefficient matrix
$\mathrm{U}^{(1)} = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$
in the spectral-parameter expansion $\mathrm{U} = \lambda \mathrm{U}^{(1)} + \mathrm{U}^{(0)}$. -/
def nlsLaxU1 : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then -1
    else 0

theorem nlsLaxU1_def :
    (nlsLaxU1 : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1
        else if i = 1 ∧ j = 1 then -1
        else 0 := by rfl

@[simp] theorem nlsLaxU1_00 : (nlsLaxU1 : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := by rfl
@[simp] theorem nlsLaxU1_01 : (nlsLaxU1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by rfl
@[simp] theorem nlsLaxU1_10 : (nlsLaxU1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by rfl
@[simp] theorem nlsLaxU1_11 : (nlsLaxU1 : Matrix (Fin 2) (Fin 2) R) 1 1 = -1 := by rfl

/-- The constant-term matrix
$\mathrm{U}^{(0)}(\bm{p}, \bm{q}) = \begin{pmatrix} 0 & 2\bm{p} \\ 2\bm{q} & 0 \end{pmatrix}$
in the spectral-parameter expansion $\mathrm{U} = \lambda \mathrm{U}^{(1)} + \mathrm{U}^{(0)}$. -/
def nlsLaxU0 (p q : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 2 * p
    else if i = 1 ∧ j = 0 then 2 * q
    else 0

theorem nlsLaxU0_def (p q : R) :
    nlsLaxU0 p q =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then 2 * p
        else if i = 1 ∧ j = 0 then 2 * q
        else 0 := by rfl

@[simp] theorem nlsLaxU0_00 (p q : R) : nlsLaxU0 p q 0 0 = 0 := by rfl
@[simp] theorem nlsLaxU0_01 (p q : R) : nlsLaxU0 p q 0 1 = 2 * p := by rfl
@[simp] theorem nlsLaxU0_10 (p q : R) : nlsLaxU0 p q 1 0 = 2 * q := by rfl
@[simp] theorem nlsLaxU0_11 (p q : R) : nlsLaxU0 p q 1 1 = 0 := by rfl

/-- Spectral-degree decomposition
$\mathrm{U}(\bm{p}, \bm{q}; \lambda) =
  \lambda \mathrm{U}^{(1)} + \mathrm{U}^{(0)}(\bm{p}, \bm{q})$. -/
theorem nlsLaxU_eq_add (p q lam : R) :
    nlsLaxU p q lam = lam • (nlsLaxU1 : Matrix (Fin 2) (Fin 2) R) + nlsLaxU0 p q := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, nlsLaxU_00, nlsLaxU_01,
      nlsLaxU_10, nlsLaxU_11, nlsLaxU1_00, nlsLaxU1_01, nlsLaxU1_10, nlsLaxU1_11,
      nlsLaxU0_00, nlsLaxU0_01, nlsLaxU0_10, nlsLaxU0_11, mul_one, mul_zero, mul_neg,
      add_zero, zero_add]

/-- General $2 \times 2$ linear Darboux matrix ansatz
$\mathrm{M}(\lambda) = \lambda \mathrm{M}^{(1)} + \mathrm{M}^{(0)}$. -/
def contLinearDarbouxM (M1 M0 : Matrix (Fin 2) (Fin 2) R) (lam : R) : Matrix (Fin 2) (Fin 2) R :=
  lam • M1 + M0

theorem contLinearDarbouxM_def (M1 M0 : Matrix (Fin 2) (Fin 2) R) (lam : R) :
    contLinearDarbouxM M1 M0 lam = lam • M1 + M0 := by rfl

@[simp]
theorem contLinearDarbouxM_apply (M1 M0 : Matrix (Fin 2) (Fin 2) R) (lam : R) (i j : Fin 2) :
    contLinearDarbouxM M1 M0 lam i j = lam * M1 i j + M0 i j := by
  rw [contLinearDarbouxM_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- Diagonal leading coefficient matrix
$\mathrm{M}^{(1)} = \begin{pmatrix} \bm{\alpha} & 0 \\ 0 & \bm{\delta} \end{pmatrix}$
in the proof of Theorem 1. -/
def darbouxM1Diag (alpha delta : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then alpha
    else if i = 1 ∧ j = 1 then delta
    else 0

theorem darbouxM1Diag_def (alpha delta : R) :
    darbouxM1Diag alpha delta =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then alpha
        else if i = 1 ∧ j = 1 then delta
        else 0 := by rfl

@[simp] theorem darbouxM1Diag_00 (alpha delta : R) : darbouxM1Diag alpha delta 0 0 = alpha := by rfl
@[simp] theorem darbouxM1Diag_01 (alpha delta : R) : darbouxM1Diag alpha delta 0 1 = 0 := by rfl
@[simp] theorem darbouxM1Diag_10 (alpha delta : R) : darbouxM1Diag alpha delta 1 0 = 0 := by rfl
@[simp] theorem darbouxM1Diag_11 (alpha delta : R) : darbouxM1Diag alpha delta 1 1 = delta := by rfl

end SpectralDecomposition

/-! ### 2. Coefficient Equations (`eq:der-DT`) and Rank-1 Characterization -/

section CoefficientEquations

section RingCoeff

variable {R : Type*} [Ring R]

/-- The $\lambda^2$-coefficient condition
$\mathrm{M}^{(1)} \mathrm{U}^{(1)} - \mathrm{U}^{(1)} \mathrm{M}^{(1)} = 0$ (`l2`) holds if and
only if the off-diagonal entries $\bm{\beta} = \mathrm{M}^{(1)}_{0, 1}$ and
$\bm{\gamma} = \mathrm{M}^{(1)}_{1, 0}$ vanish, over any ring $R$ with left-regular `2`. -/
theorem darboux_lambda_sq_comm_iff
    (M1 : Matrix (Fin 2) (Fin 2) R) (h2 : IsLeftRegular (2 : R)) :
    M1 * nlsLaxU1 - nlsLaxU1 * M1 = 0 ↔ M1 0 1 = 0 ∧ M1 1 0 = 0 := by
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp only [Matrix.sub_apply, Matrix.zero_apply, mat2_mul_apply_01, mat2_mul_apply_10,
      nlsLaxU1_00, nlsLaxU1_01, nlsLaxU1_10, nlsLaxU1_11] at h01 h10
    have h01' : 2 * M1 0 1 = 2 * 0 := by
      calc
        2 * M1 0 1 = -((M1 0 0 * 0 + M1 0 1 * -1) - (1 * M1 0 1 + 0 * M1 1 1)) := by
          noncomm_ring
        _ = 2 * 0 := by rw [h01, neg_zero, mul_zero]
    have h10' : 2 * M1 1 0 = 2 * 0 := by
      calc
        2 * M1 1 0 = (M1 1 0 * 1 + M1 1 1 * 0) - (0 * M1 0 0 + -1 * M1 1 0) := by
          noncomm_ring
        _ = 2 * 0 := by rw [h10, mul_zero]
    exact ⟨h2 h01', h2 h10'⟩
  · rintro ⟨h01, h10⟩
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp only [Matrix.sub_apply, Matrix.zero_apply, mat2_mul_apply_00,
        nlsLaxU1_00, nlsLaxU1_01, nlsLaxU1_10]
      noncomm_ring
    · simp only [Matrix.sub_apply, Matrix.zero_apply, mat2_mul_apply_01,
        nlsLaxU1_00, nlsLaxU1_01, nlsLaxU1_11, h01]
      noncomm_ring
    · simp only [Matrix.sub_apply, Matrix.zero_apply, mat2_mul_apply_10,
        nlsLaxU1_00, nlsLaxU1_10, nlsLaxU1_11, h10]
      noncomm_ring
    · simp only [Matrix.sub_apply, Matrix.zero_apply, mat2_mul_apply_11,
        nlsLaxU1_01, nlsLaxU1_10, nlsLaxU1_11]
      noncomm_ring

private lemma mat2_eq_zero_iff (A : Matrix (Fin 2) (Fin 2) R) :
    A = 0 ↔ A 0 0 = 0 ∧ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = 0 := by
  refine ⟨fun h ↦ by simp [h], fun ⟨h00, h01, h10, h11⟩ ↦ ?_⟩
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [h00, h01, h10, h11]

/-- For diagonal $\mathrm{M}^{(1)} = \mathrm{diag}(\bm{\alpha}, \bm{\delta})$ and
$\mathrm{M}^{(0)} = \begin{pmatrix} \bm{f} & \bm{r} \\ \bm{s} & \bm{g} \end{pmatrix}$, the
$\lambda^1$-coefficient condition
$\mathrm{M}^{(1)}_x + \mathrm{M}^{(1)} \mathrm{U}^{(0)} + \mathrm{M}^{(0)} \mathrm{U}^{(1)} -
\mathrm{U}^{(1)} \mathrm{M}^{(0)} - \tilde{\mathrm{U}}^{(0)} \mathrm{M}^{(1)} = 0$ (`l1`, `l0b`)
is equivalent to $\bm{\alpha}_x = 0$, $\bm{\delta}_x = 0$,
$2\bm{r} = 2(\bm{\alpha}\bm{p} - \tilde{\bm{p}}\bm{\delta})$, and
$2\bm{s} = 2(\tilde{\bm{q}}\bm{\alpha} - \bm{\delta}\bm{q})$. -/
theorem darboux_lambda_one_iff (dx : RingDerivation R)
    (alpha delta f r s g p q ptilde qtilde : R) :
    mapMatrix dx (darbouxM1Diag alpha delta) +
        darbouxM1Diag alpha delta * nlsLaxU0 p q +
        darbouxM0 f r s g * nlsLaxU1 -
        nlsLaxU1 * darbouxM0 f r s g -
        nlsLaxU0 ptilde qtilde * darbouxM1Diag alpha delta = 0 ↔
      dx alpha = 0 ∧ dx delta = 0 ∧
        2 * r = 2 * (alpha * p - ptilde * delta) ∧
        2 * s = 2 * (qtilde * alpha - delta * q) := by
  rw [mat2_eq_zero_iff]
  simp only [Matrix.sub_apply, Matrix.add_apply, mapMatrix_apply,
    mat2_mul_apply_00, mat2_mul_apply_01, mat2_mul_apply_10, mat2_mul_apply_11,
    darbouxM1Diag_00, darbouxM1Diag_01, darbouxM1Diag_10, darbouxM1Diag_11,
    darbouxM0_00, darbouxM0_01, darbouxM0_10, darbouxM0_11,
    nlsLaxU1_00, nlsLaxU1_01, nlsLaxU1_10, nlsLaxU1_11,
    nlsLaxU0_00, nlsLaxU0_01, nlsLaxU0_10, nlsLaxU0_11, map_zero]
  constructor
  · rintro ⟨h00, h01, h10, h11⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        dx alpha = dx alpha + (alpha * 0 + 0 * (2 * q)) + (f * 1 + r * 0) -
            (1 * f + 0 * s) - (0 * alpha + 2 * ptilde * 0) := by noncomm_ring
        _ = 0 := h00
    · calc
        dx delta = dx delta + (0 * (2 * p) + delta * 0) + (s * 0 + g * -1) -
            (0 * r + -1 * g) - (2 * qtilde * 0 + 0 * delta) := by noncomm_ring
        _ = 0 := h11
    · calc
        2 * r = 2 * (alpha * p - ptilde * delta) -
            (0 + (alpha * (2 * p) + 0 * 0) + (f * 0 + r * -1) -
              (1 * r + 0 * g) - (0 * 0 + 2 * ptilde * delta)) := by noncomm_ring
        _ = 2 * (alpha * p - ptilde * delta) := by rw [h01, sub_zero]
    · calc
        2 * s = (0 + (0 * 0 + delta * (2 * q)) + (s * 1 + g * 0) -
              (0 * f + -1 * s) - (2 * qtilde * alpha + 0 * 0)) +
            2 * (qtilde * alpha - delta * q) := by noncomm_ring
        _ = 2 * (qtilde * alpha - delta * q) := by rw [h10, zero_add]
  · rintro ⟨ha, hd, hr, hs⟩
    refine ⟨by rw [ha]; noncomm_ring, ?_, ?_, by rw [hd]; noncomm_ring⟩
    · calc
        0 + (alpha * (2 * p) + 0 * 0) + (f * 0 + r * -1) - (1 * r + 0 * g) -
            (0 * 0 + 2 * ptilde * delta)
          = 2 * (alpha * p - ptilde * delta) - 2 * r := by noncomm_ring
        _ = 0 := by rw [hr, sub_self]
    · calc
        0 + (0 * 0 + delta * (2 * q)) + (s * 1 + g * 0) - (0 * f + -1 * s) -
            (2 * qtilde * alpha + 0 * 0)
          = 2 * s - 2 * (qtilde * alpha - delta * q) := by noncomm_ring
        _ = 0 := by rw [hs, sub_self]

private lemma quad_poly_eq_zero_iff (dx : RingDerivation R)
    (h2 : IsLeftRegular (2 : R)) (c2 c1 c0 : R) :
    (∀ lam ∈ Subring.center R, dx lam = 0 → lam * (lam * c2) + lam * c1 + c0 = 0) ↔
      c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  constructor
  · intro h
    have h0 := h 0 (Subring.zero_mem _) (map_zero dx)
    have h1 := h 1 (Subring.one_mem _) dx.map_one
    have hm1 := h (-1) (Subring.neg_mem _ (Subring.one_mem _))
      (by rw [map_neg, dx.map_one, neg_zero])
    simp only [zero_mul, zero_add, one_mul, neg_mul, neg_neg] at h0 h1 hm1
    have hc2 : c2 = 0 := h2 <| by
      calc
        2 * c2 = (c2 + c1 + c0) + (c2 + -c1 + c0) - c0 - c0 := by noncomm_ring
        _ = 2 * 0 := by rw [h1, hm1, h0]; noncomm_ring
    have hc1 : c1 = 0 := by
      calc
        c1 = (c2 + c1 + c0) - c2 - c0 := by abel
        _ = 0 := by rw [h1, hc2, h0]; abel
    exact ⟨hc2, hc1, h0⟩
  · rintro ⟨rfl, rfl, rfl⟩ _ _ _
    simp only [mul_zero, add_zero]

private lemma mat2_quad_poly_eq_zero_iff (dx : RingDerivation R) (h2 : IsLeftRegular (2 : R))
    (A2 A1 A0 : Matrix (Fin 2) (Fin 2) R) :
    (∀ lam ∈ Subring.center R, dx lam = 0 →
      lam • (lam • A2) + lam • A1 + A0 = 0) ↔
      A2 = 0 ∧ A1 = 0 ∧ A0 = 0 := by
  have hentry : ∀ i j : Fin 2,
      (∀ lam ∈ Subring.center R, dx lam = 0 →
        (lam • (lam • A2) + lam • A1 + A0) i j = 0) ↔
        A2 i j = 0 ∧ A1 i j = 0 ∧ A0 i j = 0 := by
    intro i j
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      quad_poly_eq_zero_iff dx h2 (A2 i j) (A1 i j) (A0 i j)
  constructor
  · intro h
    refine ⟨mat2_ext ?_ ?_ ?_ ?_, mat2_ext ?_ ?_ ?_ ?_, mat2_ext ?_ ?_ ?_ ?_⟩
    · exact ((hentry 0 0).mp fun l hl hdl ↦ congrFun (congrFun (h l hl hdl) 0) 0).1
    · exact ((hentry 0 1).mp fun l hl hdl ↦ congrFun (congrFun (h l hl hdl) 0) 1).1
    · exact ((hentry 1 0).mp fun l hl hdl ↦ congrFun (congrFun (h l hl hdl) 1) 0).1
    · exact ((hentry 1 1).mp fun l hl hdl ↦ congrFun (congrFun (h l hl hdl) 1) 1).1
    · exact ((hentry 0 0).mp fun l hl hdl ↦ congrFun (congrFun (h l hl hdl) 0) 0).2.1
    · exact ((hentry 0 1).mp fun l hl hdl ↦ congrFun (congrFun (h l hl hdl) 0) 1).2.1
    · exact ((hentry 1 0).mp fun l hl hdl ↦ congrFun (congrFun (h l hl hdl) 1) 0).2.1
    · exact ((hentry 1 1).mp fun l hl hdl ↦ congrFun (congrFun (h l hl hdl) 1) 1).2.1
    · exact ((hentry 0 0).mp fun l hl hdl ↦ congrFun (congrFun (h l hl hdl) 0) 0).2.2
    · exact ((hentry 0 1).mp fun l hl hdl ↦ congrFun (congrFun (h l hl hdl) 0) 1).2.2
    · exact ((hentry 1 0).mp fun l hl hdl ↦ congrFun (congrFun (h l hl hdl) 1) 0).2.2
    · exact ((hentry 1 1).mp fun l hl hdl ↦ congrFun (congrFun (h l hl hdl) 1) 1).2.2
  · rintro ⟨rfl, rfl, rfl⟩ _ _ _
    simp only [smul_zero, add_zero]

private lemma smul_mat2_mul_left
    (A B : Matrix (Fin 2) (Fin 2) R) (lam : R) :
    (lam • A) * B = lam • (A * B) := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    · simp only [mat2_mul_apply_00, mat2_mul_apply_01, mat2_mul_apply_10, mat2_mul_apply_11,
        Matrix.smul_apply, smul_eq_mul]
      noncomm_ring

private lemma smul_mat2_mul_right {lam : R} (hlam : lam ∈ Subring.center R)
    (A B : Matrix (Fin 2) (Fin 2) R) :
    A * (lam • B) = lam • (A * B) := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    · simp only [mat2_mul_apply_00, mat2_mul_apply_01, mat2_mul_apply_10, mat2_mul_apply_11,
        Matrix.smul_apply, smul_eq_mul]
      rw [← mul_assoc (A _ 0) lam (B 0 _), ← mem_center_comm hlam (A _ 0)]
      rw [← mul_assoc (A _ 1) lam (B 1 _), ← mem_center_comm hlam (A _ 1)]
      noncomm_ring

private lemma mapMatrix_contLinearDarbouxM (dx : RingDerivation R)
    (M1 M0 : Matrix (Fin 2) (Fin 2) R) {lam : R} (hdx_lam : dx lam = 0) :
    mapMatrix dx (contLinearDarbouxM M1 M0 lam) =
      lam • mapMatrix dx M1 + mapMatrix dx M0 := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    · simp only [mapMatrix_apply, contLinearDarbouxM_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, map_add, RingDerivation.leibniz, hdx_lam, zero_mul, zero_add]

/-- Expansion of the spatial Darboux defect
$\partial_x M(\lambda) + M(\lambda) U - \tilde{U} M(\lambda)$ in powers of the central spectral
parameter $\lambda$ (`eq:der-DT`). -/
theorem contLinearDarbouxM_defect_expand (dx : RingDerivation R)
    (M1 M0 : Matrix (Fin 2) (Fin 2) R) (p q ptilde qtilde : R)
    {lam : R} (hlam : lam ∈ Subring.center R) (hdx_lam : dx lam = 0) :
    (mapMatrix dx (contLinearDarbouxM M1 M0 lam) +
        contLinearDarbouxM M1 M0 lam * nlsLaxU p q lam =
      nlsLaxU ptilde qtilde lam * contLinearDarbouxM M1 M0 lam) ↔
      lam • (lam • (M1 * nlsLaxU1 - nlsLaxU1 * M1)) +
        lam • (mapMatrix dx M1 + M1 * nlsLaxU0 p q + M0 * nlsLaxU1 -
          nlsLaxU1 * M0 - nlsLaxU0 ptilde qtilde * M1) +
        (mapMatrix dx M0 + M0 * nlsLaxU0 p q - nlsLaxU0 ptilde qtilde * M0) = 0 := by
  have hM : contLinearDarbouxM M1 M0 lam = lam • M1 + M0 := contLinearDarbouxM_def M1 M0 lam
  have hU : nlsLaxU p q lam = lam • (nlsLaxU1 : Matrix (Fin 2) (Fin 2) R) + nlsLaxU0 p q :=
    nlsLaxU_eq_add p q lam
  have hUt :
      nlsLaxU ptilde qtilde lam =
        lam • (nlsLaxU1 : Matrix (Fin 2) (Fin 2) R) + nlsLaxU0 ptilde qtilde :=
    nlsLaxU_eq_add ptilde qtilde lam
  have hdxM :
      mapMatrix dx (contLinearDarbouxM M1 M0 lam) =
        lam • mapMatrix dx M1 + mapMatrix dx M0 :=
    mapMatrix_contLinearDarbouxM dx M1 M0 hdx_lam
  have h1 : (lam • M1) * (lam • (nlsLaxU1 : Matrix (Fin 2) (Fin 2) R)) =
      lam • (lam • (M1 * nlsLaxU1)) := by
    rw [smul_mat2_mul_left, smul_mat2_mul_right hlam]
  have h2 : (lam • (nlsLaxU1 : Matrix (Fin 2) (Fin 2) R)) * (lam • M1) =
      lam • (lam • (nlsLaxU1 * M1)) := by
    rw [smul_mat2_mul_left, smul_mat2_mul_right hlam]
  have hexp :
      mapMatrix dx (contLinearDarbouxM M1 M0 lam) +
          contLinearDarbouxM M1 M0 lam * nlsLaxU p q lam -
          nlsLaxU ptilde qtilde lam * contLinearDarbouxM M1 M0 lam =
        lam • (lam • (M1 * nlsLaxU1 - nlsLaxU1 * M1)) +
          lam • (mapMatrix dx M1 + M1 * nlsLaxU0 p q + M0 * nlsLaxU1 -
            nlsLaxU1 * M0 - nlsLaxU0 ptilde qtilde * M1) +
          (mapMatrix dx M0 + M0 * nlsLaxU0 p q - nlsLaxU0 ptilde qtilde * M0) := by
    rw [hdxM, hM, hU, hUt]
    simp only [add_mul, mul_add]
    rw [h1, h2, smul_mat2_mul_left, smul_mat2_mul_left,
      smul_mat2_mul_right hlam, smul_mat2_mul_right hlam]
    simp only [smul_add, smul_sub]
    abel
  rw [← sub_eq_zero, hexp]

end RingCoeff

section DivCoeff

variable {R : Type*} [DivisionRing R]

/-- Full coefficient characterization (`eq:der-DT`, `l2`, `l1`, `l0`, `l0b`) of the spatial
Darboux intertwining equation
$\partial_x \mathrm{M}(\lambda) + \mathrm{M}(\lambda)\mathrm{U}(\bm{p}, \bm{q}; \lambda) =
\mathrm{U}(\tilde{\bm{p}}, \tilde{\bm{q}}; \lambda)\mathrm{M}(\lambda)$
for a general $2 \times 2$ linear Darboux matrix
$\mathrm{M}(\lambda) = \lambda \mathrm{M}^{(1)} + \mathrm{M}^{(0)}$ over a division ring $R$
with $(2 : R) \ne 0$. -/
theorem contLinearDarbouxM_intertwine_nlsLaxU_iff (dx : RingDerivation R)
    (M1 M0 : Matrix (Fin 2) (Fin 2) R) (p q ptilde qtilde : R)
    (h2 : (2 : R) ≠ 0) :
    (∀ lam ∈ Subring.center R, dx lam = 0 →
      mapMatrix dx (contLinearDarbouxM M1 M0 lam) +
          contLinearDarbouxM M1 M0 lam * nlsLaxU p q lam =
        nlsLaxU ptilde qtilde lam * contLinearDarbouxM M1 M0 lam) ↔
      M1 0 1 = 0 ∧ M1 1 0 = 0 ∧
        dx (M1 0 0) = 0 ∧ dx (M1 1 1) = 0 ∧
        M0 0 1 = M1 0 0 * p - ptilde * M1 1 1 ∧
        M0 1 0 = qtilde * M1 0 0 - M1 1 1 * q ∧
        mapMatrix dx M0 + M0 * nlsLaxU0 p q - nlsLaxU0 ptilde qtilde * M0 = 0 := by
  have h2reg : IsLeftRegular (2 : R) := fun a b h ↦ mul_left_cancel₀ h2 h
  have hpoly :
      (∀ lam ∈ Subring.center R, dx lam = 0 →
        mapMatrix dx (contLinearDarbouxM M1 M0 lam) +
            contLinearDarbouxM M1 M0 lam * nlsLaxU p q lam =
          nlsLaxU ptilde qtilde lam * contLinearDarbouxM M1 M0 lam) ↔
        (M1 * nlsLaxU1 - nlsLaxU1 * M1 = 0) ∧
          (mapMatrix dx M1 + M1 * nlsLaxU0 p q + M0 * nlsLaxU1 -
            nlsLaxU1 * M0 - nlsLaxU0 ptilde qtilde * M1 = 0) ∧
          (mapMatrix dx M0 + M0 * nlsLaxU0 p q - nlsLaxU0 ptilde qtilde * M0 = 0) := by
    have hcongr :
        (∀ lam ∈ Subring.center R, dx lam = 0 →
          mapMatrix dx (contLinearDarbouxM M1 M0 lam) +
              contLinearDarbouxM M1 M0 lam * nlsLaxU p q lam =
            nlsLaxU ptilde qtilde lam * contLinearDarbouxM M1 M0 lam) ↔
          (∀ lam ∈ Subring.center R, dx lam = 0 →
            lam • (lam • (M1 * nlsLaxU1 - nlsLaxU1 * M1)) +
              lam • (mapMatrix dx M1 + M1 * nlsLaxU0 p q + M0 * nlsLaxU1 -
                nlsLaxU1 * M0 - nlsLaxU0 ptilde qtilde * M1) +
              (mapMatrix dx M0 + M0 * nlsLaxU0 p q - nlsLaxU0 ptilde qtilde * M0) = 0) :=
      forall₂_congr fun lam hlam ↦ imp_congr_right fun hdx_lam ↦
        contLinearDarbouxM_defect_expand dx M1 M0 p q ptilde qtilde hlam hdx_lam
    rw [hcongr, mat2_quad_poly_eq_zero_iff dx h2reg]
  rw [hpoly, darboux_lambda_sq_comm_iff M1 h2reg]
  constructor
  · rintro ⟨⟨h01, h10⟩, hl1, hl0⟩
    have hM1 : M1 = darbouxM1Diag (M1 0 0) (M1 1 1) := by
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [h01, h10]
    have hM0 : M0 = darbouxM0 (M0 0 0) (M0 0 1) (M0 1 0) (M0 1 1) := by
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
    rw [hM1, hM0, darboux_lambda_one_iff] at hl1
    rcases hl1 with ⟨ha, hd, hr, hs⟩
    exact ⟨h01, h10, ha, hd, mul_left_cancel₀ h2 hr, mul_left_cancel₀ h2 hs, hl0⟩
  · rintro ⟨h01, h10, ha, hd, hr, hs, hl0⟩
    have hM1 : M1 = darbouxM1Diag (M1 0 0) (M1 1 1) := by
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [h01, h10]
    have hM0 : M0 = darbouxM0 (M0 0 0) (M0 0 1) (M0 1 0) (M0 1 1) := by
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
    refine ⟨⟨h01, h10⟩, ?_, hl0⟩
    rw [hM1, hM0, darboux_lambda_one_iff]
    exact ⟨ha, hd, by rw [hr], by rw [hs]⟩

/-- Canonical rank-1 characterization of a diagonal leading matrix
$\mathrm{M}^{(1)} = \mathrm{diag}(\bm{\alpha}, \bm{\delta})$ over a division ring $R$:
$\mathrm{finrank}_R(\mathrm{span}_R(\mathrm{range}\ \mathrm{M}^{(1)})) = 1$ if and only if
$(\bm{\alpha} \ne 0 \wedge \bm{\delta} = 0) \vee (\bm{\alpha} = 0 \wedge \bm{\delta} \ne 0)$. -/
theorem finrank_span_darbouxM1Diag_eq_one_iff (alpha delta : R) :
    Module.finrank R (Submodule.span R (Set.range (darbouxM1Diag alpha delta))) = 1 ↔
      (alpha ≠ 0 ∧ delta = 0) ∨ (alpha = 0 ∧ delta ≠ 0) := by
  let r0 : Fin 2 → R := fun j ↦ if j = 0 then alpha else 0
  let r1 : Fin 2 → R := fun j ↦ if j = 1 then delta else 0
  have hrow0 : darbouxM1Diag alpha delta 0 = r0 := by
    ext j; fin_cases j <;> rfl
  have hrow1 : darbouxM1Diag alpha delta 1 = r1 := by
    ext j; fin_cases j <;> rfl
  have hspan :
      Submodule.span R (Set.range (darbouxM1Diag alpha delta)) = (R ∙ r0) ⊔ (R ∙ r1) := by
    have hrange : Set.range (darbouxM1Diag alpha delta) = insert r0 {r1} := by
      ext v
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact Or.inl (hi.symm.trans hrow0)
        · exact Or.inr (hi.symm.trans hrow1)
      · rintro (rfl | rfl)
        · exact ⟨0, hrow0⟩
        · exact ⟨1, hrow1⟩
    rw [hrange, Submodule.span_insert]
  rw [hspan]
  have hr0_ne : r0 ≠ 0 ↔ alpha ≠ 0 :=
    ⟨fun h ha ↦ h (funext fun j ↦ by simp [r0, ha]),
     fun ha h ↦ ha (by simpa [r0] using congrFun h 0)⟩
  have hr1_ne : r1 ≠ 0 ↔ delta ≠ 0 :=
    ⟨fun h hd ↦ h (funext fun j ↦ by simp [r1, hd]),
     fun hd h ↦ hd (by simpa [r1] using congrFun h 1)⟩
  by_cases ha : alpha = 0 <;> by_cases hd : delta = 0
  · have hr0 : r0 = 0 := not_not.mp (hr0_ne.not.mpr (not_not.mpr ha))
    have hr1 : r1 = 0 := not_not.mp (hr1_ne.not.mpr (not_not.mpr hd))
    rw [hr0, hr1, Submodule.span_zero_singleton, sup_bot_eq, finrank_bot]
    simp [ha, hd]
  · have hr0 : r0 = 0 := not_not.mp (hr0_ne.not.mpr (not_not.mpr ha))
    have hr1 : r1 ≠ 0 := hr1_ne.mpr hd
    rw [hr0, Submodule.span_zero_singleton, bot_sup_eq, finrank_span_singleton hr1]
    simp [ha, hd]
  · have hr0 : r0 ≠ 0 := hr0_ne.mpr ha
    have hr1 : r1 = 0 := not_not.mp (hr1_ne.not.mpr (not_not.mpr hd))
    rw [hr1, Submodule.span_zero_singleton, sup_bot_eq, finrank_span_singleton hr0]
    simp [ha, hd]
  · let rows : Fin 2 → Fin 2 → R := ![r0, r1]
    have hli : LinearIndependent R rows := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      simp only [rows, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        r0, r1, ↓reduceIte, zero_ne_one, mul_zero, add_zero] at h0 h1
      have h1' : c 1 * delta = 0 := by simpa using h1
      fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_right ha
      · exact (mul_eq_zero.mp h1').resolve_right hd
    have hspan_rows : Submodule.span R (Set.range rows) = (R ∙ r0) ⊔ (R ∙ r1) := by
      have hrange : Set.range rows = insert r0 {r1} := by
        ext v
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      rw [hrange, Submodule.span_insert]
    have hcard : Module.finrank R ↥((R ∙ r0) ⊔ (R ∙ r1)) = 2 := by
      rw [← hspan_rows, finrank_span_eq_card hli, Fintype.card_fin]
    rw [hcard]
    simp [ha, hd]

end DivCoeff

end CoefficientEquations

/-! ### 3. Branch 1 and Branch 2 Normalizations (`l0c`) -/

section BranchNormalizations

section Branch1

variable {R : Type*}

/-- Branch 1 ($\bm{\delta} = 0$, $\bm{r} = \bm{\alpha}\bm{p}$, $\bm{s} = \tilde{\bm{q}}\bm{\alpha}$,
$\bm{\alpha}_x = 0$) $\lambda^0$-coefficient condition (`l0`, `l0c`):
$\bm{g}_x = 0$,
$\bm{f}_x = 2\tilde{\bm{p}}\tilde{\bm{q}}\bm{\alpha} - 2\bm{\alpha}\bm{p}\bm{q}$,
$\bm{\alpha}\bm{p}_x = 2\tilde{\bm{p}}\bm{g} - 2\bm{f}\bm{p}$, and
$\tilde{\bm{q}}_x\bm{\alpha} = 2\tilde{\bm{q}}\bm{f} - 2\bm{g}\bm{q}$. -/
theorem darboux_lambda_zero_branch1_iff [Ring R] (dx : RingDerivation R)
    (alpha f g p q ptilde qtilde : R) (halpha : dx alpha = 0) :
    mapMatrix dx (darbouxM0 f (alpha * p) (qtilde * alpha) g) +
        darbouxM0 f (alpha * p) (qtilde * alpha) g * nlsLaxU0 p q -
        nlsLaxU0 ptilde qtilde * darbouxM0 f (alpha * p) (qtilde * alpha) g = 0 ↔
      dx g = 0 ∧
        dx f = 2 * ptilde * qtilde * alpha - 2 * alpha * p * q ∧
        alpha * dx p = 2 * ptilde * g - 2 * f * p ∧
        dx qtilde * alpha = 2 * qtilde * f - 2 * g * q := by
  rw [mat2_eq_zero_iff]
  simp only [Matrix.sub_apply, Matrix.add_apply, mapMatrix_apply,
    mat2_mul_apply_00, mat2_mul_apply_01, mat2_mul_apply_10, mat2_mul_apply_11,
    darbouxM0_00, darbouxM0_01, darbouxM0_10, darbouxM0_11,
    nlsLaxU0_00, nlsLaxU0_01, nlsLaxU0_10, nlsLaxU0_11,
    RingDerivation.leibniz, halpha, zero_mul, mul_zero, zero_add, add_zero]
  constructor
  · rintro ⟨h00, h01, h10, h11⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        dx g = dx g + qtilde * alpha * (2 * p) - 2 * qtilde * (alpha * p) := by noncomm_ring
        _ = 0 := h11
    · calc
        dx f = (dx f + alpha * p * (2 * q) - 2 * ptilde * (qtilde * alpha)) +
            (2 * ptilde * qtilde * alpha - 2 * alpha * p * q) := by noncomm_ring
        _ = 2 * ptilde * qtilde * alpha - 2 * alpha * p * q := by rw [h00, zero_add]
    · calc
        alpha * dx p = (alpha * dx p + f * (2 * p) - 2 * ptilde * g) +
            (2 * ptilde * g - 2 * f * p) := by noncomm_ring
        _ = 2 * ptilde * g - 2 * f * p := by rw [h01, zero_add]
    · calc
        dx qtilde * alpha = (dx qtilde * alpha + g * (2 * q) - 2 * qtilde * f) +
            (2 * qtilde * f - 2 * g * q) := by noncomm_ring
        _ = 2 * qtilde * f - 2 * g * q := by rw [h10, zero_add]
  · rintro ⟨hg, hf, hp, hqtilde⟩
    exact ⟨by rw [hf]; noncomm_ring, by rw [hp]; noncomm_ring,
      by rw [hqtilde]; noncomm_ring, by rw [hg]; noncomm_ring⟩

/-- The system of differential equations (`BT-10`) governing the primary non-degenerate rank-1
Darboux transformation $\mathrm{M}(\bm{f}, \bm{p}, \tilde{\bm{q}})$ of Theorem 1:
$\bm{f}_x = 2\tilde{\bm{p}}\tilde{\bm{q}} - 2\bm{p}\bm{q}$,
$\bm{p}_x = 2\tilde{\bm{p}} - 2\bm{f}\bm{p}$, and
$\tilde{\bm{q}}_x = 2\tilde{\bm{q}}\bm{f} - 2\bm{q}$. -/
def IsContDarbouxBT10 [Ring R] (dx : RingDerivation R) (f p q ptilde qtilde : R) : Prop :=
  dx f = 2 * ptilde * qtilde - 2 * p * q ∧
    dx p = 2 * ptilde - 2 * f * p ∧
    dx qtilde = 2 * qtilde * f - 2 * q

theorem isContDarbouxBT10_iff [Ring R] (dx : RingDerivation R) (f p q ptilde qtilde : R) :
    IsContDarbouxBT10 dx f p q ptilde qtilde ↔
      dx f = 2 * ptilde * qtilde - 2 * p * q ∧
        dx p = 2 * ptilde - 2 * f * p ∧
        dx qtilde = 2 * qtilde * f - 2 * q := by rfl

/-- The algebraic-differential system (`BT-10-deg`) governing the first degenerate rank-1 Darboux
transformation $\mathrm{M}(\bm{f}, \bm{p})$ of Theorem 1:
$2\tilde{\bm{p}} = (2\bm{p}\bm{q} + \bm{f}_x)\bm{p}$, $\tilde{\bm{q}} = \bm{p}^{-1}$, and
$\bm{f} = -\frac{1}{2}\bm{p}_x \bm{p}^{-1}$. -/
def IsContDarbouxBT10Dege [DivisionRing R] (dx : RingDerivation R) (f p q ptilde qtilde : R) :
    Prop :=
  2 * ptilde = (2 * p * q + dx f) * p ∧
    qtilde = p⁻¹ ∧
    f = -(2⁻¹ * (dx p * p⁻¹))

theorem isContDarbouxBT10Dege_iff [DivisionRing R]
    (dx : RingDerivation R) (f p q ptilde qtilde : R) :
    IsContDarbouxBT10Dege dx f p q ptilde qtilde ↔
      2 * ptilde = (2 * p * q + dx f) * p ∧
        qtilde = p⁻¹ ∧
        f = -(2⁻¹ * (dx p * p⁻¹)) := by rfl

/-- Branch 1 left-factored non-degenerate normalization ($\bm{\alpha} \ne 0, \bm{g} \ne 0$) with
unchanged source fields $(\bm{p}, \bm{q})$ and scaled targets
$(\bm{\alpha}^{-1}\tilde{\bm{p}}\bm{g}, \bm{g}^{-1}\tilde{\bm{q}}\bm{\alpha})$. -/
theorem contDarboux_branch1_nondeg_left_normalize [DivisionRing R] {dx : RingDerivation R}
    {alpha f g p q ptilde qtilde : R}
    (halpha : alpha ≠ 0) (hg : g ≠ 0) (hdx_alpha : dx alpha = 0) (hdx_g : dx g = 0)
    (hf_eq : dx f = 2 * ptilde * qtilde * alpha - 2 * alpha * p * q)
    (hp_eq : alpha * dx p = 2 * ptilde * g - 2 * f * p)
    (hqt_eq : dx qtilde * alpha = 2 * qtilde * f - 2 * g * q) :
    IsContDarbouxBT10 dx (alpha⁻¹ * f) p q
      (alpha⁻¹ * ptilde * g) (g⁻¹ * qtilde * alpha) := by
  have hdx_ainv : dx alpha⁻¹ = 0 := by
    rw [derivation_map_inv dx halpha, hdx_alpha, mul_zero, zero_mul]
  have hdx_ginv : dx g⁻¹ = 0 := by
    rw [derivation_map_inv dx hg, hdx_g, mul_zero, zero_mul]
  have ha_inv : alpha⁻¹ * alpha = 1 := inv_mul_cancel₀ halpha
  have ha_mul : alpha * alpha⁻¹ = 1 := mul_inv_cancel₀ halpha
  have hg_inv : g⁻¹ * g = 1 := inv_mul_cancel₀ hg
  have hg_mul : g * g⁻¹ = 1 := mul_inv_cancel₀ hg
  refine ⟨?_, ?_, ?_⟩
  · rw [dx.leibniz, hdx_ainv, zero_mul, zero_add, hf_eq, mul_sub]
    congr 1
    · calc
        alpha⁻¹ * (2 * ptilde * qtilde * alpha)
          = 2 * alpha⁻¹ * ptilde * 1 * qtilde * alpha := by noncomm_ring
        _ = 2 * alpha⁻¹ * ptilde * (g * g⁻¹) * qtilde * alpha := by rw [hg_mul]
        _ = 2 * (alpha⁻¹ * ptilde * g) * (g⁻¹ * qtilde * alpha) := by noncomm_ring
    · calc
        alpha⁻¹ * (2 * alpha * p * q)
          = 2 * (alpha⁻¹ * alpha) * p * q := by noncomm_ring
        _ = 2 * p * q := by rw [ha_inv, mul_one]
  · calc
      dx p = (alpha⁻¹ * alpha) * dx p := by rw [ha_inv, one_mul]
      _ = alpha⁻¹ * (alpha * dx p) := by rw [mul_assoc]
      _ = alpha⁻¹ * (2 * ptilde * g - 2 * f * p) := by rw [hp_eq]
      _ = 2 * (alpha⁻¹ * ptilde * g) - 2 * (alpha⁻¹ * f) * p := by noncomm_ring
  · rw [dx.leibniz, dx.leibniz, hdx_ginv, zero_mul, zero_add, hdx_alpha, mul_zero, add_zero]
    rw [mul_assoc g⁻¹ (dx qtilde) alpha, hqt_eq, mul_sub]
    congr 1
    · calc
        g⁻¹ * (2 * qtilde * f)
          = 2 * g⁻¹ * qtilde * 1 * f := by noncomm_ring
        _ = 2 * g⁻¹ * qtilde * (alpha * alpha⁻¹) * f := by rw [ha_mul]
        _ = 2 * (g⁻¹ * qtilde * alpha) * (alpha⁻¹ * f) := by noncomm_ring
    · calc
        g⁻¹ * (2 * g * q)
          = 2 * (g⁻¹ * g) * q := by noncomm_ring
        _ = 2 * q := by rw [hg_inv, mul_one]

/-- Branch 1 degenerate normalization ($\bm{\alpha} \ne 0, \bm{g} = 0$) with invertibility
$\bm{p} \ne 0$ and $\tilde{\bm{q}} \ne 0$: setting $\bm{\epsilon} =
\tilde{\bm{q}}\bm{\alpha}\bm{p}$,
we have $\bm{\epsilon} \ne 0$, $\bm{\epsilon}_x = 0$, and after constant scaling by $\bm{\alpha}$
and $\bm{\epsilon}$, the fields satisfy `IsContDarbouxBT10Dege` (`BT-10-deg`). -/
theorem contDarboux_branch1_deg_normalize [DivisionRing R] {dx : RingDerivation R}
    {alpha f p q ptilde qtilde : R}
    (h2 : (2 : R) ≠ 0) (halpha : alpha ≠ 0) (hp0 : p ≠ 0) (hqt0 : qtilde ≠ 0)
    (hdx_alpha : dx alpha = 0)
    (hf_eq : dx f = 2 * ptilde * qtilde * alpha - 2 * alpha * p * q)
    (hp_eq : alpha * dx p = -(2 * f * p))
    (hqt_eq : dx qtilde * alpha = 2 * qtilde * f) :
    let eps : R := qtilde * alpha * p
    eps ≠ 0 ∧ dx eps = 0 ∧
      IsContDarbouxBT10Dege dx (alpha⁻¹ * f) p q
        (alpha⁻¹ * ptilde * eps) (eps⁻¹ * (qtilde * alpha)) := by
  intro eps
  have hqta : qtilde * alpha ≠ 0 := mul_ne_zero hqt0 halpha
  have heps : eps ≠ 0 := mul_ne_zero hqta hp0
  have ha_inv : alpha⁻¹ * alpha = 1 := inv_mul_cancel₀ halpha
  have hp_mul : p * p⁻¹ = 1 := mul_inv_cancel₀ hp0
  have hdx_ainv : dx alpha⁻¹ = 0 := by
    rw [derivation_map_inv dx halpha, hdx_alpha, mul_zero, zero_mul]
  have hdx_eps : dx eps = 0 := by
    dsimp [eps]
    rw [dx.leibniz, dx.leibniz, hdx_alpha, mul_zero, add_zero]
    calc
      dx qtilde * alpha * p + qtilde * alpha * dx p
        = (dx qtilde * alpha) * p + qtilde * (alpha * dx p) := by noncomm_ring
      _ = (2 * qtilde * f) * p + qtilde * (-(2 * f * p)) := by rw [hqt_eq, hp_eq]
      _ = 0 := by noncomm_ring
  have hdx_af : dx (alpha⁻¹ * f) = alpha⁻¹ * dx f := by
    rw [dx.leibniz, hdx_ainv, zero_mul, zero_add]
  have hdx_p : dx p = -(2 * (alpha⁻¹ * f) * p) := by
    calc
      dx p = (alpha⁻¹ * alpha) * dx p := by rw [ha_inv, one_mul]
      _ = alpha⁻¹ * (alpha * dx p) := by rw [mul_assoc]
      _ = alpha⁻¹ * (-(2 * f * p)) := by rw [hp_eq]
      _ = -(2 * (alpha⁻¹ * f) * p) := by noncomm_ring
  refine ⟨heps, hdx_eps, ?_, ?_, ?_⟩
  · rw [hdx_af, hf_eq]
    have hterm : alpha⁻¹ * (2 * alpha * p * q) = 2 * p * q := by
      calc
        alpha⁻¹ * (2 * alpha * p * q)
          = 2 * (alpha⁻¹ * alpha) * p * q := by noncomm_ring
        _ = 2 * p * q := by rw [ha_inv, mul_one]
    rw [mul_sub, hterm]
    dsimp [eps]
    noncomm_ring
  · calc
      eps⁻¹ * (qtilde * alpha)
        = p⁻¹ * ((qtilde * alpha)⁻¹ * (qtilde * alpha)) := by
          dsimp [eps]; rw [mul_inv_rev, mul_assoc]
      _ = p⁻¹ := by rw [inv_mul_cancel₀ hqta, mul_one]
  · rw [hdx_p]
    calc
      alpha⁻¹ * f = ((2⁻¹ * 2) * (alpha⁻¹ * f)) * (p * p⁻¹) := by
        rw [inv_mul_cancel₀ h2, hp_mul, one_mul, mul_one]
      _ = -(2⁻¹ * (-(2 * (alpha⁻¹ * f) * p) * p⁻¹)) := by noncomm_ring

/-- Matrix factorization for non-degenerate Branch 1 ($\bm{\alpha} \ne 0, \bm{g} \ne 0$) at any
central spectral parameter $\lambda \in C(R)$. -/
theorem contLinearDarbouxM_branch1_nondeg_eq [DivisionRing R]
    {alpha f g p qtilde lam : R} (halpha : alpha ≠ 0) (hg : g ≠ 0)
    (hlam : lam ∈ Subring.center R) :
    contLinearDarbouxM (darbouxM1Diag alpha 0)
        (darbouxM0 f (alpha * p) (qtilde * alpha) g) lam =
      darbouxM1Diag alpha g * darbouxMatM (alpha⁻¹ * f) p (g⁻¹ * qtilde * alpha) lam := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [contLinearDarbouxM_apply, darbouxM1Diag_00, darbouxM1Diag_01, darbouxM0_00,
      mat2_mul_apply_00, darbouxMatM_00, darbouxMatM_10]
    calc
      lam * alpha + f = alpha * lam + (alpha * alpha⁻¹) * f := by
        rw [mem_center_comm hlam alpha, mul_inv_cancel₀ halpha, one_mul]
      _ = alpha * (lam + alpha⁻¹ * f) + 0 * (g⁻¹ * qtilde * alpha) := by noncomm_ring
  · simp only [contLinearDarbouxM_apply, darbouxM1Diag_01, darbouxM0_01,
      mat2_mul_apply_01, darbouxM1Diag_00, darbouxMatM_01, darbouxMatM_11]
    noncomm_ring
  · simp only [contLinearDarbouxM_apply, darbouxM1Diag_10, darbouxM0_10,
      mat2_mul_apply_10, darbouxM1Diag_11, darbouxMatM_00, darbouxMatM_10]
    calc
      lam * 0 + qtilde * alpha = (g * g⁻¹) * qtilde * alpha := by
        rw [mul_inv_cancel₀ hg, one_mul]; noncomm_ring
      _ = 0 * (lam + alpha⁻¹ * f) + g * (g⁻¹ * qtilde * alpha) := by noncomm_ring
  · simp only [contLinearDarbouxM_apply, darbouxM1Diag_11, darbouxM0_11,
      mat2_mul_apply_11, darbouxM1Diag_10, darbouxMatM_01, darbouxMatM_11]
    noncomm_ring

/-- Matrix factorization for degenerate Branch 1 ($\bm{\alpha} \ne 0, \bm{g} = 0$) at any
central spectral parameter $\lambda \in C(R)$. -/
theorem contLinearDarbouxM_branch1_deg_eq [DivisionRing R]
    {alpha f p qtilde lam : R} (hp0 : p ≠ 0) (halpha : alpha ≠ 0)
    (hlam : lam ∈ Subring.center R) :
    let eps : R := qtilde * alpha * p
    contLinearDarbouxM (darbouxM1Diag alpha 0)
        (darbouxM0 f (alpha * p) (qtilde * alpha) 0) lam =
      darbouxM1Diag alpha eps * darbouxMatMDege (alpha⁻¹ * f) p lam := by
  intro eps
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [contLinearDarbouxM_apply, darbouxM1Diag_00, darbouxM1Diag_01, darbouxM0_00,
      mat2_mul_apply_00, darbouxMatMDege_00, darbouxMatMDege_10]
    calc
      lam * alpha + f = alpha * lam + (alpha * alpha⁻¹) * f := by
        rw [mem_center_comm hlam alpha, mul_inv_cancel₀ halpha, one_mul]
      _ = alpha * (lam + alpha⁻¹ * f) + 0 * p⁻¹ := by noncomm_ring
  · simp only [contLinearDarbouxM_apply, darbouxM1Diag_01, darbouxM0_01,
      mat2_mul_apply_01, darbouxM1Diag_00, darbouxMatMDege_01, darbouxMatMDege_11]
    noncomm_ring
  · simp only [contLinearDarbouxM_apply, darbouxM1Diag_10, darbouxM0_10,
      mat2_mul_apply_10, darbouxM1Diag_11, darbouxMatMDege_00, darbouxMatMDege_10]
    calc
      lam * 0 + qtilde * alpha = qtilde * alpha * (p * p⁻¹) := by
        rw [mul_inv_cancel₀ hp0, mul_one]; noncomm_ring
      _ = 0 * (lam + alpha⁻¹ * f) + eps * p⁻¹ := by dsimp [eps]; noncomm_ring
  · simp only [contLinearDarbouxM_apply, darbouxM1Diag_11, darbouxM0_11,
      mat2_mul_apply_11, darbouxM1Diag_10, darbouxMatMDege_01, darbouxMatMDege_11]
    noncomm_ring

end Branch1

section Branch2

variable {R : Type*}

/-- Branch 2 ($\bm{\alpha} = 0$, $\bm{r} = -\tilde{\bm{p}}\bm{\delta}$,
$\bm{s} = -\bm{\delta}\bm{q}$, $\bm{\delta}_x = 0$) $\lambda^0$-coefficient condition (`l0`):
$\bm{f}_x = 0$,
$\bm{g}_x = 2\bm{\delta}\bm{q}\bm{p} - 2\tilde{\bm{q}}\tilde{\bm{p}}\bm{\delta}$,
$\tilde{\bm{p}}_x\bm{\delta} = 2\bm{f}\bm{p} - 2\tilde{\bm{p}}\bm{g}$, and
$\bm{\delta}\bm{q}_x = 2\bm{g}\bm{q} - 2\tilde{\bm{q}}\bm{f}$. -/
theorem darboux_lambda_zero_branch2_iff [Ring R] (dx : RingDerivation R)
    (delta f g p q ptilde qtilde : R) (hdelta : dx delta = 0) :
    mapMatrix dx (darbouxM0 f (-(ptilde * delta)) (-(delta * q)) g) +
        darbouxM0 f (-(ptilde * delta)) (-(delta * q)) g * nlsLaxU0 p q -
        nlsLaxU0 ptilde qtilde * darbouxM0 f (-(ptilde * delta)) (-(delta * q)) g = 0 ↔
      dx f = 0 ∧
        dx g = 2 * delta * q * p - 2 * qtilde * ptilde * delta ∧
        dx ptilde * delta = 2 * f * p - 2 * ptilde * g ∧
        delta * dx q = 2 * g * q - 2 * qtilde * f := by
  rw [mat2_eq_zero_iff]
  simp only [Matrix.sub_apply, Matrix.add_apply, mapMatrix_apply,
    mat2_mul_apply_00, mat2_mul_apply_01, mat2_mul_apply_10, mat2_mul_apply_11,
    darbouxM0_00, darbouxM0_01, darbouxM0_10, darbouxM0_11,
    nlsLaxU0_00, nlsLaxU0_01, nlsLaxU0_10, nlsLaxU0_11,
    map_neg, RingDerivation.leibniz, hdelta, zero_mul, mul_zero, zero_add, add_zero]
  constructor
  · rintro ⟨h00, h01, h10, h11⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        dx f = dx f + -(ptilde * delta) * (2 * q) - 2 * ptilde * -(delta * q) := by noncomm_ring
        _ = 0 := h00
    · calc
        dx g = (dx g + -(delta * q) * (2 * p) - 2 * qtilde * -(ptilde * delta)) +
            (2 * delta * q * p - 2 * qtilde * ptilde * delta) := by noncomm_ring
        _ = 2 * delta * q * p - 2 * qtilde * ptilde * delta := by rw [h11, zero_add]
    · calc
        dx ptilde * delta = -(-(dx ptilde * delta) + f * (2 * p) - 2 * ptilde * g) +
            (2 * f * p - 2 * ptilde * g) := by noncomm_ring
        _ = 2 * f * p - 2 * ptilde * g := by rw [h01, neg_zero, zero_add]
    · calc
        delta * dx q = -(-(delta * dx q) + g * (2 * q) - 2 * qtilde * f) +
            (2 * g * q - 2 * qtilde * f) := by noncomm_ring
        _ = 2 * g * q - 2 * qtilde * f := by rw [h10, neg_zero, zero_add]
  · rintro ⟨hf, hg, hpt, hq⟩
    exact ⟨by rw [hf]; noncomm_ring, by rw [hpt]; noncomm_ring,
      by rw [hq]; noncomm_ring, by rw [hg]; noncomm_ring⟩

/-- The system of differential equations (`BT-01`) governing the second non-degenerate rank-1
Darboux transformation $\mathrm{K}(\bm{g}, \tilde{\bm{p}}, \bm{q})$ of Theorem 1:
$\bm{g}_x = 2\tilde{\bm{q}}\tilde{\bm{p}} - 2\bm{q}\bm{p}$,
$\tilde{\bm{p}}_x = 2\tilde{\bm{p}}\bm{g} - 2\bm{p}$, and
$\bm{q}_x = 2\tilde{\bm{q}} - 2\bm{g}\bm{q}$. -/
def IsContDarbouxBT01 [Ring R] (dx : RingDerivation R) (g p q ptilde qtilde : R) : Prop :=
  dx g = 2 * qtilde * ptilde - 2 * q * p ∧
    dx ptilde = 2 * ptilde * g - 2 * p ∧
    dx q = 2 * qtilde - 2 * g * q

theorem isContDarbouxBT01_iff [Ring R] (dx : RingDerivation R) (g p q ptilde qtilde : R) :
    IsContDarbouxBT01 dx g p q ptilde qtilde ↔
      dx g = 2 * qtilde * ptilde - 2 * q * p ∧
        dx ptilde = 2 * ptilde * g - 2 * p ∧
        dx q = 2 * qtilde - 2 * g * q := by rfl

/-- The algebraic-differential system (`BT-01-deg`) governing the second degenerate rank-1 Darboux
transformation $\mathrm{K}(\bm{g}, \bm{q})$ of Theorem 1:
$\tilde{\bm{p}} = \bm{q}^{-1}$, $2\tilde{\bm{q}} = (2\bm{q}\bm{p} + \bm{g}_x)\bm{q}$, and
$\bm{g} = -\frac{1}{2}\bm{q}_x \bm{q}^{-1}$. -/
def IsContDarbouxBT01Dege [DivisionRing R] (dx : RingDerivation R) (g p q ptilde qtilde : R) :
    Prop :=
  ptilde = q⁻¹ ∧
    2 * qtilde = (2 * q * p + dx g) * q ∧
    g = -(2⁻¹ * (dx q * q⁻¹))

theorem isContDarbouxBT01Dege_iff [DivisionRing R]
    (dx : RingDerivation R) (g p q ptilde qtilde : R) :
    IsContDarbouxBT01Dege dx g p q ptilde qtilde ↔
      ptilde = q⁻¹ ∧
        2 * qtilde = (2 * q * p + dx g) * q ∧
        g = -(2⁻¹ * (dx q * q⁻¹)) := by rfl

/-- Branch 2 non-degenerate normalization ($\bm{\delta} \ne 0, \bm{f} \ne 0$): factoring out
$\mathrm{diag}(\bm{f}, -\bm{\delta})$ reduces the Branch 2 system to `IsContDarbouxBT01`
(`BT-01`). -/
theorem contDarboux_branch2_nondeg_normalize [DivisionRing R] {dx : RingDerivation R}
    {delta f g p q ptilde qtilde : R}
    (hdelta : delta ≠ 0) (hf : f ≠ 0) (hdx_delta : dx delta = 0) (hdx_f : dx f = 0)
    (hg_eq : dx g = 2 * delta * q * p - 2 * qtilde * ptilde * delta)
    (hpt_eq : dx ptilde * delta = 2 * f * p - 2 * ptilde * g)
    (hq_eq : delta * dx q = 2 * g * q - 2 * qtilde * f) :
    IsContDarbouxBT01 dx (-(delta⁻¹ * g)) p q
      (-(f⁻¹ * ptilde * delta)) (-(delta⁻¹ * qtilde * f)) := by
  have hdx_dinv : dx delta⁻¹ = 0 := by
    rw [derivation_map_inv dx hdelta, hdx_delta, mul_zero, zero_mul]
  have hdx_finv : dx f⁻¹ = 0 := by
    rw [derivation_map_inv dx hf, hdx_f, mul_zero, zero_mul]
  have hd_inv : delta⁻¹ * delta = 1 := inv_mul_cancel₀ hdelta
  have hd_mul : delta * delta⁻¹ = 1 := mul_inv_cancel₀ hdelta
  have hf_inv : f⁻¹ * f = 1 := inv_mul_cancel₀ hf
  have hf_mul : f * f⁻¹ = 1 := mul_inv_cancel₀ hf
  refine ⟨?_, ?_, ?_⟩
  · rw [map_neg, dx.leibniz, hdx_dinv, zero_mul, zero_add, hg_eq, mul_sub, neg_sub]
    congr 1
    · calc
        delta⁻¹ * (2 * qtilde * ptilde * delta)
          = 2 * delta⁻¹ * qtilde * 1 * ptilde * delta := by noncomm_ring
        _ = 2 * delta⁻¹ * qtilde * (f * f⁻¹) * ptilde * delta := by rw [hf_mul]
        _ = 2 * -(delta⁻¹ * qtilde * f) * -(f⁻¹ * ptilde * delta) := by noncomm_ring
    · calc
        delta⁻¹ * (2 * delta * q * p)
          = 2 * (delta⁻¹ * delta) * q * p := by noncomm_ring
        _ = 2 * q * p := by rw [hd_inv, mul_one]
  · rw [map_neg, dx.leibniz, dx.leibniz, hdx_finv, zero_mul, zero_add, hdx_delta, mul_zero,
      add_zero, mul_assoc f⁻¹ (dx ptilde) delta, hpt_eq, mul_sub, neg_sub]
    congr 1
    · calc
        f⁻¹ * (2 * ptilde * g)
          = 2 * f⁻¹ * ptilde * 1 * g := by noncomm_ring
        _ = 2 * f⁻¹ * ptilde * (delta * delta⁻¹) * g := by rw [hd_mul]
        _ = 2 * -(f⁻¹ * ptilde * delta) * -(delta⁻¹ * g) := by noncomm_ring
    · calc
        f⁻¹ * (2 * f * p)
          = 2 * (f⁻¹ * f) * p := by noncomm_ring
        _ = 2 * p := by rw [hf_inv, mul_one]
  · calc
      dx q = (delta⁻¹ * delta) * dx q := by rw [hd_inv, one_mul]
      _ = delta⁻¹ * (delta * dx q) := by rw [mul_assoc]
      _ = delta⁻¹ * (2 * g * q - 2 * qtilde * f) := by rw [hq_eq]
      _ = 2 * -(delta⁻¹ * qtilde * f) - 2 * -(delta⁻¹ * g) * q := by noncomm_ring

/-- Branch 2 degenerate normalization ($\bm{\delta} \ne 0, \bm{f} = 0$) with invertibility
$\bm{q} \ne 0$ and $\tilde{\bm{p}} \ne 0$: setting
$\bm{\epsilon} = -\tilde{\bm{p}}\bm{\delta}\bm{q}$, we have $\bm{\epsilon} \ne 0$,
$\bm{\epsilon}_x = 0$, and after scaling, the fields satisfy `IsContDarbouxBT01Dege`
(`BT-01-deg`). -/
theorem contDarboux_branch2_deg_normalize [DivisionRing R] {dx : RingDerivation R}
    {delta g p q ptilde qtilde : R}
    (h2 : (2 : R) ≠ 0) (hdelta : delta ≠ 0) (hq0 : q ≠ 0) (hpt0 : ptilde ≠ 0)
    (hdx_delta : dx delta = 0)
    (hg_eq : dx g = 2 * delta * q * p - 2 * qtilde * ptilde * delta)
    (hpt_eq : dx ptilde * delta = -(2 * ptilde * g))
    (hq_eq : delta * dx q = 2 * g * q) :
    let eps : R := -(ptilde * delta * q)
    eps ≠ 0 ∧ dx eps = 0 ∧
      IsContDarbouxBT01Dege dx (-(delta⁻¹ * g)) p q
        (-(eps⁻¹ * ptilde * delta)) (-(delta⁻¹ * qtilde * eps)) := by
  intro eps
  have hptd : ptilde * delta ≠ 0 := mul_ne_zero hpt0 hdelta
  have heps : eps ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hptd hq0)
  have hd_inv : delta⁻¹ * delta = 1 := inv_mul_cancel₀ hdelta
  have hq_mul : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
  have hdx_dinv : dx delta⁻¹ = 0 := by
    rw [derivation_map_inv dx hdelta, hdx_delta, mul_zero, zero_mul]
  have hdx_eps : dx eps = 0 := by
    dsimp [eps]
    rw [map_neg, dx.leibniz, dx.leibniz, hdx_delta, mul_zero, add_zero]
    calc
      -(dx ptilde * delta * q + ptilde * delta * dx q)
        = -((dx ptilde * delta) * q + ptilde * (delta * dx q)) := by noncomm_ring
      _ = -((-(2 * ptilde * g)) * q + ptilde * (2 * g * q)) := by rw [hpt_eq, hq_eq]
      _ = 0 := by noncomm_ring
  have hdx_dg : dx (-(delta⁻¹ * g)) = -(delta⁻¹ * dx g) := by
    rw [map_neg, dx.leibniz, hdx_dinv, zero_mul, zero_add]
  have hdx_q : dx q = 2 * (delta⁻¹ * g) * q := by
    calc
      dx q = (delta⁻¹ * delta) * dx q := by rw [hd_inv, one_mul]
      _ = delta⁻¹ * (delta * dx q) := by rw [mul_assoc]
      _ = delta⁻¹ * (2 * g * q) := by rw [hq_eq]
      _ = 2 * (delta⁻¹ * g) * q := by noncomm_ring
  refine ⟨heps, hdx_eps, ?_, ?_, ?_⟩
  · have heps_inv : eps⁻¹ = -(q⁻¹ * (ptilde * delta)⁻¹) := by
      dsimp [eps]; rw [inv_neg, mul_inv_rev]
    rw [heps_inv]
    calc
      -(-(q⁻¹ * (ptilde * delta)⁻¹) * ptilde * delta)
        = q⁻¹ * ((ptilde * delta)⁻¹ * (ptilde * delta)) := by noncomm_ring
      _ = q⁻¹ := by rw [inv_mul_cancel₀ hptd, mul_one]
  · rw [hdx_dg, hg_eq]
    have hterm : delta⁻¹ * (2 * delta * q * p) = 2 * q * p := by
      calc
        delta⁻¹ * (2 * delta * q * p)
          = 2 * (delta⁻¹ * delta) * q * p := by noncomm_ring
        _ = 2 * q * p := by rw [hd_inv, mul_one]
    rw [mul_sub, hterm]
    dsimp [eps]
    noncomm_ring
  · rw [hdx_q]
    calc
      -(delta⁻¹ * g) = -((2⁻¹ * 2) * (delta⁻¹ * g) * (q * q⁻¹)) := by
        rw [inv_mul_cancel₀ h2, hq_mul, one_mul, mul_one]
      _ = -(2⁻¹ * (2 * (delta⁻¹ * g) * q * q⁻¹)) := by noncomm_ring

/-- Matrix factorization for non-degenerate Branch 2 ($\bm{\delta} \ne 0, \bm{f} \ne 0$) at any
central spectral parameter $\lambda \in C(R)$. -/
theorem contLinearDarbouxM_branch2_nondeg_eq [DivisionRing R]
    {delta f g ptilde q lam : R} (hdelta : delta ≠ 0) (hf : f ≠ 0)
    (hlam : lam ∈ Subring.center R) :
    contLinearDarbouxM (darbouxM1Diag 0 delta)
        (darbouxM0 f (-(ptilde * delta)) (-(delta * q)) g) lam =
      darbouxM1Diag f (-delta) *
        darbouxMatK (-(delta⁻¹ * g)) (-(f⁻¹ * ptilde * delta)) q lam := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [contLinearDarbouxM_apply, darbouxM1Diag_00, darbouxM1Diag_01, darbouxM0_00,
      mat2_mul_apply_00, darbouxMatK_00, darbouxMatK_10]
    noncomm_ring
  · simp only [contLinearDarbouxM_apply, darbouxM1Diag_01, darbouxM0_01,
      mat2_mul_apply_01, darbouxM1Diag_00, darbouxMatK_01, darbouxMatK_11]
    calc
      lam * 0 + -(ptilde * delta) = -((f * f⁻¹) * ptilde * delta) := by
        rw [mul_inv_cancel₀ hf, one_mul]; noncomm_ring
      _ = f * -(f⁻¹ * ptilde * delta) + 0 * (-lam + -(delta⁻¹ * g)) := by noncomm_ring
  · simp only [contLinearDarbouxM_apply, darbouxM1Diag_10, darbouxM0_10,
      mat2_mul_apply_10, darbouxM1Diag_11, darbouxMatK_00, darbouxMatK_10]
    noncomm_ring
  · simp only [contLinearDarbouxM_apply, darbouxM1Diag_11, darbouxM0_11,
      mat2_mul_apply_11, darbouxM1Diag_10, darbouxMatK_01, darbouxMatK_11]
    calc
      lam * delta + g = delta * lam + (delta * delta⁻¹) * g := by
        rw [mem_center_comm hlam delta, mul_inv_cancel₀ hdelta, one_mul]
      _ = 0 * -(f⁻¹ * ptilde * delta) + (-delta) * (-lam + -(delta⁻¹ * g)) := by noncomm_ring

/-- Matrix factorization for degenerate Branch 2 ($\bm{\delta} \ne 0, \bm{f} = 0$) at any
central spectral parameter $\lambda \in C(R)$. -/
theorem contLinearDarbouxM_branch2_deg_eq [DivisionRing R]
    {delta g ptilde q lam : R} (hq0 : q ≠ 0) (hdelta : delta ≠ 0)
    (hlam : lam ∈ Subring.center R) :
    let eps : R := -(ptilde * delta * q)
    contLinearDarbouxM (darbouxM1Diag 0 delta)
        (darbouxM0 0 (-(ptilde * delta)) (-(delta * q)) g) lam =
      darbouxM1Diag eps (-delta) * darbouxMatKDege (-(delta⁻¹ * g)) q lam := by
  intro eps
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [contLinearDarbouxM_apply, darbouxM1Diag_00, darbouxM1Diag_01, darbouxM0_00,
      mat2_mul_apply_00, darbouxMatKDege_00, darbouxMatKDege_10]
    noncomm_ring
  · simp only [contLinearDarbouxM_apply, darbouxM1Diag_01, darbouxM0_01,
      mat2_mul_apply_01, darbouxM1Diag_00, darbouxMatKDege_01, darbouxMatKDege_11]
    calc
      lam * 0 + -(ptilde * delta) = -(ptilde * delta * (q * q⁻¹)) := by
        rw [mul_inv_cancel₀ hq0, mul_one]; noncomm_ring
      _ = eps * q⁻¹ + 0 * (-lam + -(delta⁻¹ * g)) := by dsimp [eps]; noncomm_ring
  · simp only [contLinearDarbouxM_apply, darbouxM1Diag_10, darbouxM0_10,
      mat2_mul_apply_10, darbouxM1Diag_11, darbouxMatKDege_00, darbouxMatKDege_10]
    noncomm_ring
  · simp only [contLinearDarbouxM_apply, darbouxM1Diag_11, darbouxM0_11,
      mat2_mul_apply_11, darbouxM1Diag_10, darbouxMatKDege_01, darbouxMatKDege_11]
    calc
      lam * delta + g = delta * lam + (delta * delta⁻¹) * g := by
        rw [mem_center_comm hlam delta, mul_inv_cancel₀ hdelta, one_mul]
      _ = 0 * q⁻¹ + (-delta) * (-lam + -(delta⁻¹ * g)) := by noncomm_ring

end Branch2

end BranchNormalizations

end Papers.arxiv_2507_11670
