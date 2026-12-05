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

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2507_11670.DarbouxMatrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Linear Darboux Ansatz, Rank-1 Classification, and One-Step Bäcklund Systems for Adler–Yamilov

Formalization of the general linear Darboux ansatz, rank-1 classification and gauge normalization,
potential Bäcklund systems, one-step Proposition 4 characterizations, and Erratum 2 from Section
5 of `Noncommutative_NLS.tex`
(`arXiv:2507.11670v1`).

## Main declarations

- **General Linear Darboux Ansatz (`BM`, `gen-BT-sys`)**: `ayGenLinearDarbouxB`,
  `ayGenLinearDarbouxB_intertwine_iff`, `ayGenLinearDarbouxB_intertwine_diag_iff`,
  `ayGenLinearDarbouxB_lattice_diag_and_const`, `ayDiagDarbouxB`, `IsAYGenDarbouxSys`,
  `ayDiagDarbouxB_intertwine_iff_isAYGenDarbouxSys`.
- **Potential Systems & Rank-1 Classification**: `IsAYPotentialBT1`, `IsAYPotentialBT2`,
  `isAYGenDarbouxSys_one_zero_iff_isAYPotentialBT1`,
  `isAYGenDarbouxSys_zero_one_iff_isAYPotentialBT2`, `isAYGenDarbouxSys_branch1_normalize`,
  `isAYGenDarbouxSys_branch2_normalize`, `isAYGenDarbouxSys_rankOne_classification`.
- **Case 1 (`gen-BT-AY-10`, `gen-BT-AY-10-cons`, `Darboux-matrix-AY`, `BT-AY-10`)**:
  `diff_p_qtilde_sub_A_of_isAYPotentialBT1`, `ayDarbouxB1`, `ayDarbouxB1Inv`,
  `isUnit_ayDarbouxB1`, `IsAYBaecklundStep1`, `isAYPotentialBT1_iff_isAYBaecklundStep1`,
  `lie_zero_of_isAYBaecklundStep1`, `ayDarbouxB1_intertwine_iff_isAYBaecklundStep1`.
- **Case 2 (`Darboux-matrix-AY-2`, `BT-AY-01`)**: `diff_q_ptilde_sub_D_of_isAYPotentialBT2`,
  `ayDarbouxB2`, `ayDarbouxB2Inv`, `isUnit_ayDarbouxB2`, `IsAYBaecklundStep2`,
  `isAYPotentialBT2_iff_isAYBaecklundStep2`, `lie_zero_of_isAYBaecklundStep2`,
  `ayDarbouxB2_intertwine_iff_isAYBaecklundStep2`.
- **Erratum 2 (`Darboux-matrix-AY-2`)**: `ayDarbouxB2Printed`, `quatI`, `quatJ`,
  `quatI_mul_quatJ_ne_quatJ_mul_quatI`, `exists_quaternion_isAYBaecklundStep2_not_printedDarboux`.

## Formalization Notes

- **Erratum 2**: In Case 2 ($\alpha = 0, \delta = 1$), the printed
  constant matrix $\mathrm{B}^{(0)}$ swaps its diagonal entries, placing $\bm{q}\tilde{\bm{p}} +
  \epsilon$ at $(0, 0)$ and $1$ at $(1, 1)$. The general Darboux system forces $1$ at $(0, 0)$ and
  $\bm{q}\tilde{\bm{p}} + \epsilon$ at $(1, 1)$ (`ayDarbouxB2`). The counterexample
  `exists_quaternion_isAYBaecklundStep2_not_printedDarboux` witnesses on `Quaternion ℝ` that
  `ayDarbouxB2Printed` fails the Darboux intertwining equation while `ayDarbouxB2` satisfies it.
-/

public section

namespace Papers.arxiv_2507_11670

/-! ### 1. General Linear Darboux Ansatz (`BM`, `gen-BT-sys`) -/

section GeneralDarbouxAnsatz

variable {R : Type*} [Ring R]

/-- The general $2 \times 2$ linear Darboux matrix ansatz
$\mathrm{B}(\lambda) = \lambda \mathrm{B}^{(1)} + \mathrm{B}^{(0)}$ (`BM`). -/
def ayGenLinearDarbouxB (B1 B0 : Matrix (Fin 2) (Fin 2) R) (lam : R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ lam * B1 i j + B0 i j

theorem ayGenLinearDarbouxB_def (B1 B0 : Matrix (Fin 2) (Fin 2) R) (lam : R) :
    ayGenLinearDarbouxB B1 B0 lam = Matrix.of fun i j ↦ lam * B1 i j + B0 i j := by rfl

@[simp]
theorem ayGenLinearDarbouxB_apply (B1 B0 : Matrix (Fin 2) (Fin 2) R) (lam : R) (i j : Fin 2) :
    ayGenLinearDarbouxB B1 B0 lam i j = lam * B1 i j + B0 i j := by rfl

/-- The diagonal-leading linear Darboux matrix ansatz
$\mathrm{B}(\lambda) = \lambda \mathrm{diag}(\alpha, \delta) +
\begin{pmatrix} A & B \\ \Gamma & \Delta \end{pmatrix}$ (`BM`). -/
def ayDiagDarbouxB (alpha delta A B Gamma Delta lam : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then lam * alpha + A
    else if i = 0 ∧ j = 1 then B
    else if i = 1 ∧ j = 0 then Gamma
    else lam * delta + Delta

theorem ayDiagDarbouxB_def (alpha delta A B Gamma Delta lam : R) :
    ayDiagDarbouxB alpha delta A B Gamma Delta lam =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then lam * alpha + A else if i = 0 ∧ j = 1 then B
        else if i = 1 ∧ j = 0 then Gamma else lam * delta + Delta := by rfl

@[simp] theorem ayDiagDarbouxB_00 (alpha delta A B Gamma Delta lam : R) :
    ayDiagDarbouxB alpha delta A B Gamma Delta lam 0 0 = lam * alpha + A := by rfl
@[simp] theorem ayDiagDarbouxB_01 (alpha delta A B Gamma Delta lam : R) :
    ayDiagDarbouxB alpha delta A B Gamma Delta lam 0 1 = B := by rfl
@[simp] theorem ayDiagDarbouxB_10 (alpha delta A B Gamma Delta lam : R) :
    ayDiagDarbouxB alpha delta A B Gamma Delta lam 1 0 = Gamma := by rfl
@[simp] theorem ayDiagDarbouxB_11 (alpha delta A B Gamma Delta lam : R) :
    ayDiagDarbouxB alpha delta A B Gamma Delta lam 1 1 = lam * delta + Delta := by rfl

/-- Coefficient system obtained by equating powers of the central spectral parameter $\lambda$ in
the one-step Darboux intertwining relation for diagonal $\mathrm{B}^{(1)}$ (`gen-BT-sys`). -/
def IsAYGenDarbouxSys
    (a alpha delta delta10 A A10 B B10 Gamma Gamma10 Delta Delta10 p q10 ptilde qtilde10 : R) :
    Prop :=
  delta10 = delta ∧
    A + ptilde * qtilde10 * alpha = alpha * p * q10 + A10 ∧
    (a + ptilde * qtilde10) * A + ptilde * Gamma = A10 * (a + p * q10) + B10 * q10 ∧
    B + ptilde * delta = alpha * p ∧
    qtilde10 * alpha = Gamma10 + delta10 * q10 ∧
    (a + ptilde * qtilde10) * B + ptilde * Delta = A10 * p + B10 ∧
    qtilde10 * A + Gamma = Gamma10 * (a + p * q10) + Delta10 * q10 ∧
    qtilde10 * B + Delta = Gamma10 * p + Delta10

theorem isAYGenDarbouxSys_iff
    (a alpha delta delta10 A A10 B B10 Gamma Gamma10 Delta Delta10 p q10 ptilde qtilde10 : R) :
    IsAYGenDarbouxSys a alpha delta delta10 A A10 B B10 Gamma Gamma10 Delta Delta10
      p q10 ptilde qtilde10 ↔
      delta10 = delta ∧
        A + ptilde * qtilde10 * alpha = alpha * p * q10 + A10 ∧
        (a + ptilde * qtilde10) * A + ptilde * Gamma = A10 * (a + p * q10) + B10 * q10 ∧
        B + ptilde * delta = alpha * p ∧
        qtilde10 * alpha = Gamma10 + delta10 * q10 ∧
        (a + ptilde * qtilde10) * B + ptilde * Delta = A10 * p + B10 ∧
        qtilde10 * A + Gamma = Gamma10 * (a + p * q10) + Delta10 * q10 ∧
        qtilde10 * B + Delta = Gamma10 * p + Delta10 := by rfl

private lemma eq_of_quad_center (h2 : IsLeftRegular (2 : R)) {c2 c1 c0 d2 d1 d0 : R}
    (h : ∀ lam ∈ Subring.center R,
      lam * (lam * c2) + lam * c1 + c0 = lam * (lam * d2) + lam * d1 + d0) :
    c2 = d2 ∧ c1 = d1 ∧ c0 = d0 := by
  have h0 := h 0 (Subring.zero_mem _)
  have h1 := h 1 (Subring.one_mem _)
  have hm1 := h (-1) (Subring.neg_mem _ (Subring.one_mem _))
  simp only [zero_mul, zero_add, one_mul, neg_mul, neg_neg] at h0 h1 hm1
  have hc2 : c2 = d2 := h2 <| by
    calc 2 * c2 = (c2 + c1 + c0) + (c2 + -c1 + c0) - c0 - c0 := by noncomm_ring
      _ = (d2 + d1 + d0) + (d2 + -d1 + d0) - d0 - d0 := by rw [h1, hm1, h0]
      _ = 2 * d2 := by noncomm_ring
  have hc1 : c1 = d1 := by
    calc c1 = (c2 + c1 + c0) - c2 - c0 := by abel
      _ = (d2 + d1 + d0) - d2 - d0 := by rw [h1, hc2, h0]
      _ = d1 := by abel
  exact ⟨hc2, hc1, h0⟩

private lemma quad_left {lam : R} (hlam : lam ∈ Subring.center R) (x1 x0 y1 y0 u v : R) :
    (lam * x1 + x0) * (lam + u) + (lam * y1 + y0) * v =
      lam * (lam * x1) + lam * (x1 * u + x0 + y1 * v) + (x0 * u + y0 * v) := by
  have h1 : (lam * x1 + x0) * (lam + u) + (lam * y1 + y0) * v =
      lam * (x1 * lam) + (x0 * lam - lam * x0) +
        lam * (x1 * u + x0 + y1 * v) + (x0 * u + y0 * v) := by noncomm_ring
  rw [h1, (mem_center_comm hlam x1).symm, (mem_center_comm hlam x0).symm, sub_self, add_zero]

private lemma quad_right {lam : R} (hlam : lam ∈ Subring.center R) (u v x1 x0 y1 y0 : R) :
    (lam + u) * (lam * x1 + x0) + v * (lam * y1 + y0) =
      lam * (lam * x1) + lam * (u * x1 + x0 + v * y1) + (u * x0 + v * y0) := by
  have h1 : (lam + u) * (lam * x1 + x0) + v * (lam * y1 + y0) =
      lam * (lam * x1) + (u * lam - lam * u) * x1 + (v * lam - lam * v) * y1 +
        lam * (u * x1 + x0 + v * y1) + (u * x0 + v * y0) := by noncomm_ring
  rw [h1, (mem_center_comm hlam u).symm, (mem_center_comm hlam v).symm]
  simp only [sub_self, zero_mul, add_zero]

private lemma lin_right {lam : R} (hlam : lam ∈ Subring.center R) (u x1 x0 y1 y0 : R) :
    u * (lam * x1 + x0) + 1 * (lam * y1 + y0) =
      lam * (lam * 0) + lam * (u * x1 + y1) + (u * x0 + y0) := by
  have h1 : u * (lam * x1 + x0) + 1 * (lam * y1 + y0) =
      (u * lam - lam * u) * x1 + lam * (lam * 0) + lam * (u * x1 + y1) + (u * x0 + y0) := by
    noncomm_ring
  rw [h1, (mem_center_comm hlam u).symm, sub_self, zero_mul, zero_add]

/-- Full coefficient characterization of the one-step Darboux intertwining equation for the
general $2 \times 2$ linear ansatz `ayGenLinearDarbouxB`: over any ring with left-regular `2` and
central $a \in C(R)$, equating powers of $\lambda \in C(R)$ derives $\alpha_{10} = \alpha$,
$\beta = 0$, $\gamma_{10} = 0$, $\delta_{10} = \delta$, together with the linear and
constant-order relations (`BM`). -/
theorem ayGenLinearDarbouxB_intertwine_iff
    {B1 B0 B1_10 B0_10 : Matrix (Fin 2) (Fin 2) R} {a p q10 ptilde qtilde10 : R}
    (h2 : IsLeftRegular (2 : R)) (ha : a ∈ Subring.center R) :
    (∀ lam ∈ Subring.center R,
      ayGenLinearDarbouxB B1_10 B0_10 lam * ayLaxMat p q10 a lam =
        ayLaxMat ptilde qtilde10 a lam * ayGenLinearDarbouxB B1 B0 lam) ↔
      B1_10 0 0 = B1 0 0 ∧ B1 0 1 = 0 ∧ B1_10 1 0 = 0 ∧ B1_10 1 1 = B1 1 1 ∧
        B0 0 0 + ptilde * qtilde10 * B1 0 0 + ptilde * B1 1 0 =
          B1 0 0 * p * q10 + B0_10 0 0 + B1_10 0 1 * q10 ∧
        (a + ptilde * qtilde10) * B0 0 0 + ptilde * B0 1 0 =
          B0_10 0 0 * (a + p * q10) + B0_10 0 1 * q10 ∧
        B0 0 1 + ptilde * B1 1 1 = B1 0 0 * p + B1_10 0 1 ∧
        qtilde10 * B1 0 0 + B1 1 0 = B0_10 1 0 + B1_10 1 1 * q10 ∧
        (a + ptilde * qtilde10) * B0 0 1 + ptilde * B0 1 1 = B0_10 0 0 * p + B0_10 0 1 ∧
        qtilde10 * B0 0 0 + B0 1 0 = B0_10 1 0 * (a + p * q10) + B0_10 1 1 * q10 ∧
        qtilde10 * B0 0 1 + B0 1 1 = B0_10 1 0 * p + B0_10 1 1 := by
  have ha_a00 : a * B1 0 0 = B1 0 0 * a := mem_center_comm ha (B1 0 0)
  have hpoly : ∀ lam ∈ Subring.center R,
      (ayGenLinearDarbouxB B1_10 B0_10 lam * ayLaxMat p q10 a lam =
        ayLaxMat ptilde qtilde10 a lam * ayGenLinearDarbouxB B1 B0 lam) ↔
      (lam * (lam * B1_10 0 0) +
          lam * (B1_10 0 0 * (a + p * q10) + B0_10 0 0 + B1_10 0 1 * q10) +
          (B0_10 0 0 * (a + p * q10) + B0_10 0 1 * q10) =
        lam * (lam * B1 0 0) +
          lam * ((a + ptilde * qtilde10) * B1 0 0 + B0 0 0 + ptilde * B1 1 0) +
          ((a + ptilde * qtilde10) * B0 0 0 + ptilde * B0 1 0)) ∧
      (lam * (lam * 0) + lam * (B1_10 0 0 * p + B1_10 0 1) + (B0_10 0 0 * p + B0_10 0 1) =
        lam * (lam * B1 0 1) +
          lam * ((a + ptilde * qtilde10) * B1 0 1 + B0 0 1 + ptilde * B1 1 1) +
          ((a + ptilde * qtilde10) * B0 0 1 + ptilde * B0 1 1)) ∧
      (lam * (lam * B1_10 1 0) +
          lam * (B1_10 1 0 * (a + p * q10) + B0_10 1 0 + B1_10 1 1 * q10) +
          (B0_10 1 0 * (a + p * q10) + B0_10 1 1 * q10) =
        lam * (lam * 0) + lam * (qtilde10 * B1 0 0 + B1 1 0) + (qtilde10 * B0 0 0 + B0 1 0)) ∧
      (lam * (lam * 0) + lam * (B1_10 1 0 * p + B1_10 1 1) + (B0_10 1 0 * p + B0_10 1 1) =
        lam * (lam * 0) + lam * (qtilde10 * B1 0 1 + B1 1 1) + (qtilde10 * B0 0 1 + B0 1 1)) := by
    intro lam hlam
    have hl01 : (lam * B1_10 0 0 + B0_10 0 0) * p + (lam * B1_10 0 1 + B0_10 0 1) * 1 =
        lam * (lam * 0) + lam * (B1_10 0 0 * p + B1_10 0 1) + (B0_10 0 0 * p + B0_10 0 1) := by
      noncomm_ring
    have hl11 : (lam * B1_10 1 0 + B0_10 1 0) * p + (lam * B1_10 1 1 + B0_10 1 1) * 1 =
        lam * (lam * 0) + lam * (B1_10 1 0 * p + B1_10 1 1) + (B0_10 1 0 * p + B0_10 1 1) := by
      noncomm_ring
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h00 := congrFun (congrFun h 0) 0
        rw [mat2_mul_apply_00, mat2_mul_apply_00] at h00
        simpa only [ayGenLinearDarbouxB_apply, ayLaxMat_00, ayLaxMat_01, ayLaxMat_10,
          quad_left hlam, quad_right hlam] using h00
      · have h01 := congrFun (congrFun h 0) 1
        rw [mat2_mul_apply_01, mat2_mul_apply_01] at h01
        simpa only [ayGenLinearDarbouxB_apply, ayLaxMat_00, ayLaxMat_01, ayLaxMat_11,
          quad_right hlam, hl01] using h01
      · have h10 := congrFun (congrFun h 1) 0
        rw [mat2_mul_apply_10, mat2_mul_apply_10] at h10
        simpa only [ayGenLinearDarbouxB_apply, ayLaxMat_00, ayLaxMat_10, ayLaxMat_11,
          quad_left hlam, lin_right hlam] using h10
      · have h11 := congrFun (congrFun h 1) 1
        rw [mat2_mul_apply_11, mat2_mul_apply_11] at h11
        simpa only [ayGenLinearDarbouxB_apply, ayLaxMat_01, ayLaxMat_10, ayLaxMat_11,
          lin_right hlam, hl11] using h11
    · rintro ⟨h00, h01, h10, h11⟩
      refine mat2_ext ?_ ?_ ?_ ?_
      · rw [mat2_mul_apply_00, mat2_mul_apply_00]
        simpa only [ayGenLinearDarbouxB_apply, ayLaxMat_00, ayLaxMat_01, ayLaxMat_10,
          quad_left hlam, quad_right hlam] using h00
      · rw [mat2_mul_apply_01, mat2_mul_apply_01]
        simpa only [ayGenLinearDarbouxB_apply, ayLaxMat_00, ayLaxMat_01, ayLaxMat_11,
          quad_right hlam, hl01] using h01
      · rw [mat2_mul_apply_10, mat2_mul_apply_10]
        simpa only [ayGenLinearDarbouxB_apply, ayLaxMat_00, ayLaxMat_10, ayLaxMat_11,
          quad_left hlam, lin_right hlam] using h10
      · rw [mat2_mul_apply_11, mat2_mul_apply_11]
        simpa only [ayGenLinearDarbouxB_apply, ayLaxMat_01, ayLaxMat_10, ayLaxMat_11,
          lin_right hlam, hl11] using h11
  constructor
  · intro h
    obtain ⟨ha00, h00_1, h00_0⟩ := eq_of_quad_center h2 (fun l hl ↦ ((hpoly l hl).mp (h l hl)).1)
    obtain ⟨hb01, h01_1, h01_0⟩ :=
      eq_of_quad_center h2 (fun l hl ↦ ((hpoly l hl).mp (h l hl)).2.1)
    obtain ⟨hg10, h10_1, h10_0⟩ :=
      eq_of_quad_center h2 (fun l hl ↦ ((hpoly l hl).mp (h l hl)).2.2.1)
    obtain ⟨_, h11_1, h11_0⟩ := eq_of_quad_center h2 (fun l hl ↦ ((hpoly l hl).mp (h l hl)).2.2.2)
    have hbeta : B1 0 1 = 0 := hb01.symm
    have hdelta : B1_10 1 1 = B1 1 1 := by
      simpa only [hg10, hbeta, zero_mul, mul_zero, zero_add] using h11_1
    have h40a : B0 0 0 + ptilde * qtilde10 * B1 0 0 + ptilde * B1 1 0 =
        B1 0 0 * p * q10 + B0_10 0 0 + B1_10 0 1 * q10 := by
      rw [ha00] at h00_1
      have h1 : B1 0 0 * (a + p * q10) + B0_10 0 0 + B1_10 0 1 * q10 - B1 0 0 * a =
          B1 0 0 * p * q10 + B0_10 0 0 + B1_10 0 1 * q10 := by noncomm_ring
      have h2' : (a + ptilde * qtilde10) * B1 0 0 + B0 0 0 + ptilde * B1 1 0 - a * B1 0 0 =
          B0 0 0 + ptilde * qtilde10 * B1 0 0 + ptilde * B1 1 0 := by noncomm_ring
      rw [← h2', ← h1, h00_1, ha_a00]
    rw [ha00, hbeta, mul_zero, zero_add] at h01_1
    rw [hg10, zero_mul, zero_add] at h10_1
    exact ⟨ha00, hbeta, hg10, hdelta, h40a, h00_0.symm, h01_1.symm, h10_1.symm,
      h01_0.symm, h10_0.symm, h11_0.symm⟩
  · rintro ⟨ha00, hbeta, hg10, hdelta, h40a, h40b, h40c1, h40c2, h40d, h40e, h40f⟩ lam hlam
    refine (hpoly lam hlam).mpr ⟨?_, ?_, ?_, ?_⟩
    · have h00_1 : B1_10 0 0 * (a + p * q10) + B0_10 0 0 + B1_10 0 1 * q10 =
          (a + ptilde * qtilde10) * B1 0 0 + B0 0 0 + ptilde * B1 1 0 := by
        rw [ha00]
        calc B1 0 0 * (a + p * q10) + B0_10 0 0 + B1_10 0 1 * q10
            = B1 0 0 * a + (B1 0 0 * p * q10 + B0_10 0 0 + B1_10 0 1 * q10) := by noncomm_ring
          _ = a * B1 0 0 + (B0 0 0 + ptilde * qtilde10 * B1 0 0 + ptilde * B1 1 0) := by
            rw [ha_a00, h40a]
          _ = (a + ptilde * qtilde10) * B1 0 0 + B0 0 0 + ptilde * B1 1 0 := by noncomm_ring
      rw [h00_1, ha00, h40b]
    · simp only [ha00, hbeta, mul_zero, zero_add, h40c1, h40d]
    · simp only [hg10, zero_mul, zero_add, h40c2, h40e]
    · simp only [hg10, hbeta, zero_mul, mul_zero, zero_add, hdelta, h40f]

/-- When the off-diagonal leading entries vanish at both sites (`B1_10 0 1 = 0` and `B1 1 0 = 0`),
the general linear Darboux intertwining equation is equivalent to $\alpha_{10} = \alpha$,
$\beta = \gamma_{10} = 0$, and `IsAYGenDarbouxSys` (`gen-BT-sys`). -/
theorem ayGenLinearDarbouxB_intertwine_diag_iff
    {B1 B0 B1_10 B0_10 : Matrix (Fin 2) (Fin 2) R} {a p q10 ptilde qtilde10 : R}
    (h2 : IsLeftRegular (2 : R)) (ha : a ∈ Subring.center R)
    (hB1_10_01 : B1_10 0 1 = 0) (hB1_10 : B1 1 0 = 0) :
    (∀ lam ∈ Subring.center R,
      ayGenLinearDarbouxB B1_10 B0_10 lam * ayLaxMat p q10 a lam =
        ayLaxMat ptilde qtilde10 a lam * ayGenLinearDarbouxB B1 B0 lam) ↔
      B1_10 0 0 = B1 0 0 ∧ B1 0 1 = 0 ∧ B1_10 1 0 = 0 ∧
        IsAYGenDarbouxSys a (B1 0 0) (B1 1 1) (B1_10 1 1)
          (B0 0 0) (B0_10 0 0) (B0 0 1) (B0_10 0 1)
          (B0 1 0) (B0_10 1 0) (B0 1 1) (B0_10 1 1) p q10 ptilde qtilde10 := by
  rw [ayGenLinearDarbouxB_intertwine_iff h2 ha, isAYGenDarbouxSys_iff, hB1_10_01, hB1_10]
  simp only [mul_zero, zero_mul, add_zero]

private lemma lattice_const_of_shifts {u : ℤ → ℤ → R}
    (hS : ∀ n m, u (n + 1) m = u n m) (hT : ∀ n m, u n (m + 1) = u n m) :
    ∀ n m, u n m = u 0 0 := by
  obtain ⟨a, ha⟩ := (diffT_eq_zero_iff_exists u).mp (fun n m ↦ by simp [hT n m])
  obtain ⟨b, hb⟩ := (diffS_eq_zero_iff_exists u).mp (fun n m ↦ by simp [hS n m])
  intro n m
  calc u n m = a n := ha n m
    _ = u n 0 := (ha n 0).symm
    _ = b 0 := hb n 0
    _ = u 0 0 := (hb 0 0).symm

/-- Lattice-level consequence of the general linear Darboux ansatz (`BM`): horizontal and vertical
intertwining on $\mathbb{Z}^2$ forces $\mathrm{B}^{(1)}$ to be diagonal ($\beta = \gamma = 0$)
with lattice-constant entries $\alpha, \delta$, yielding `IsAYGenDarbouxSys` in both
directions. -/
theorem ayGenLinearDarbouxB_lattice_diag_and_const
    {B1 B0 : ℤ → ℤ → Matrix (Fin 2) (Fin 2) R} {a b : ℤ → R} {p q ptilde qtilde : ℤ → ℤ → R}
    (h2 : IsLeftRegular (2 : R))
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (hS : ∀ n m : ℤ, ∀ lam ∈ Subring.center R,
      ayGenLinearDarbouxB (B1 (n + 1) m) (B0 (n + 1) m) lam *
          ayLaxMat (p n m) (q (n + 1) m) (a n) lam =
        ayLaxMat (ptilde n m) (qtilde (n + 1) m) (a n) lam *
          ayGenLinearDarbouxB (B1 n m) (B0 n m) lam)
    (hT : ∀ n m : ℤ, ∀ lam ∈ Subring.center R,
      ayGenLinearDarbouxB (B1 n (m + 1)) (B0 n (m + 1)) lam *
          ayLaxMat (p n m) (q n (m + 1)) (b m) lam =
        ayLaxMat (ptilde n m) (qtilde n (m + 1)) (b m) lam *
          ayGenLinearDarbouxB (B1 n m) (B0 n m) lam) :
    (∀ n m : ℤ, B1 n m 0 1 = 0) ∧ (∀ n m : ℤ, B1 n m 1 0 = 0) ∧
      (∀ n m : ℤ, B1 n m 0 0 = B1 0 0 0 0) ∧ (∀ n m : ℤ, B1 n m 1 1 = B1 0 0 1 1) ∧
      (∀ n m : ℤ, IsAYGenDarbouxSys (a n) (B1 0 0 0 0) (B1 0 0 1 1) (B1 0 0 1 1)
        (B0 n m 0 0) (B0 (n + 1) m 0 0) (B0 n m 0 1) (B0 (n + 1) m 0 1)
        (B0 n m 1 0) (B0 (n + 1) m 1 0) (B0 n m 1 1) (B0 (n + 1) m 1 1)
        (p n m) (q (n + 1) m) (ptilde n m) (qtilde (n + 1) m)) ∧
      (∀ n m : ℤ, IsAYGenDarbouxSys (b m) (B1 0 0 0 0) (B1 0 0 1 1) (B1 0 0 1 1)
        (B0 n m 0 0) (B0 n (m + 1) 0 0) (B0 n m 0 1) (B0 n (m + 1) 0 1)
        (B0 n m 1 0) (B0 n (m + 1) 1 0) (B0 n m 1 1) (B0 n (m + 1) 1 1)
        (p n m) (q n (m + 1)) (ptilde n m) (qtilde n (m + 1))) := by
  have hS_iff := fun n m ↦ (ayGenLinearDarbouxB_intertwine_iff h2 (ha n)).mp (hS n m)
  have hT_iff := fun n m ↦ (ayGenLinearDarbouxB_intertwine_iff h2 (hb m)).mp (hT n m)
  have hbeta : ∀ n m : ℤ, B1 n m 0 1 = 0 := fun n m ↦ (hS_iff n m).2.1
  have hgamma : ∀ n m : ℤ, B1 n m 1 0 = 0 := fun n m ↦ by
    have h := (hS_iff (n - 1) m).2.2.1; rwa [sub_add_cancel] at h
  have halpha : ∀ n m : ℤ, B1 n m 0 0 = B1 0 0 0 0 :=
    lattice_const_of_shifts (fun n m ↦ (hS_iff n m).1) (fun n m ↦ (hT_iff n m).1)
  have hdelta : ∀ n m : ℤ, B1 n m 1 1 = B1 0 0 1 1 :=
    lattice_const_of_shifts (fun n m ↦ (hS_iff n m).2.2.2.1) (fun n m ↦ (hT_iff n m).2.2.2.1)
  refine ⟨hbeta, hgamma, halpha, hdelta, fun n m ↦ ?_, fun n m ↦ ?_⟩
  · have hs := ((ayGenLinearDarbouxB_intertwine_diag_iff h2 (ha n)
      (hbeta (n + 1) m) (hgamma n m)).mp (hS n m)).2.2.2
    rwa [halpha n m, hdelta n m, hdelta (n + 1) m] at hs
  · have ht := ((ayGenLinearDarbouxB_intertwine_diag_iff h2 (hb m)
      (hbeta n (m + 1)) (hgamma n m)).mp (hT n m)).2.2.2
    rwa [halpha n m, hdelta n m, hdelta n (m + 1)] at ht

/-- For a central lattice parameter $a \in C(R)$ over any ring $R$ (without requiring `2` to be
regular), the diagonal-leading one-step Darboux intertwining relation holds for all central
$\lambda \in C(R)$ if and only if `IsAYGenDarbouxSys` holds (`gen-BT-sys`). -/
theorem ayDiagDarbouxB_intertwine_iff_isAYGenDarbouxSys
    {a alpha delta delta10 A A10 B B10 Gamma Gamma10 Delta Delta10 p q10 ptilde qtilde10 : R}
    (ha : a ∈ Subring.center R) :
    (∀ lam ∈ Subring.center R,
      ayDiagDarbouxB alpha delta10 A10 B10 Gamma10 Delta10 lam * ayLaxMat p q10 a lam =
        ayLaxMat ptilde qtilde10 a lam * ayDiagDarbouxB alpha delta A B Gamma Delta lam) ↔
      IsAYGenDarbouxSys a alpha delta delta10 A A10 B B10 Gamma Gamma10 Delta Delta10
        p q10 ptilde qtilde10 := by
  have ha_alpha : a * alpha = alpha * a := mem_center_comm ha alpha
  constructor
  · intro h
    have h0 := h 0 (Subring.zero_mem _); have h1 := h 1 (Subring.one_mem _)
    have h0_00 := congrFun (congrFun h0 0) 0; have h0_01 := congrFun (congrFun h0 0) 1
    have h0_10 := congrFun (congrFun h0 1) 0; have h0_11 := congrFun (congrFun h0 1) 1
    have h1_00 := congrFun (congrFun h1 0) 0; have h1_01 := congrFun (congrFun h1 0) 1
    have h1_10 := congrFun (congrFun h1 1) 0; have h1_11 := congrFun (congrFun h1 1) 1
    simp only [mat2_mul_apply_00, mat2_mul_apply_01, mat2_mul_apply_10, mat2_mul_apply_11,
      ayDiagDarbouxB_00, ayDiagDarbouxB_01, ayDiagDarbouxB_10, ayDiagDarbouxB_11,
      ayLaxMat_00, ayLaxMat_01, ayLaxMat_10, ayLaxMat_11,
      zero_mul, zero_add, one_mul, mul_one] at h0_00 h0_01 h0_10 h0_11 h1_00 h1_01 h1_10 h1_11
    have hdelta : delta10 = delta := by
      calc delta10 = (Gamma10 * p + (delta10 + Delta10)) - (Gamma10 * p + Delta10) := by abel
        _ = (qtilde10 * B + (delta + Delta)) - (qtilde10 * B + Delta) := by rw [h1_11, h0_11]
        _ = delta := by abel
    have h40a : A + ptilde * qtilde10 * alpha = alpha * p * q10 + A10 := by
      have lhs_eq : A + ptilde * qtilde10 * alpha =
          ((1 + (a + ptilde * qtilde10)) * (alpha + A) + ptilde * Gamma) -
            ((a + ptilde * qtilde10) * A + ptilde * Gamma) - alpha - a * alpha := by noncomm_ring
      have rhs_eq : alpha * p * q10 + A10 =
          ((alpha + A10) * (1 + (a + p * q10)) + B10 * q10) -
            (A10 * (a + p * q10) + B10 * q10) - alpha - alpha * a := by noncomm_ring
      rw [lhs_eq, rhs_eq, ← h1_00, ← h0_00, ha_alpha]
    have h40c1 : B + ptilde * delta = alpha * p := by
      calc B + ptilde * delta = ((1 + (a + ptilde * qtilde10)) * B + ptilde * (delta + Delta)) -
            ((a + ptilde * qtilde10) * B + ptilde * Delta) := by noncomm_ring
        _ = ((alpha + A10) * p + B10) - (A10 * p + B10) := by rw [h1_01, h0_01]
        _ = alpha * p := by noncomm_ring
    have h40c2 : qtilde10 * alpha = Gamma10 + delta10 * q10 := by
      calc qtilde10 * alpha = (qtilde10 * (alpha + A) + Gamma) - (qtilde10 * A + Gamma) := by
            noncomm_ring
        _ = (Gamma10 * (1 + (a + p * q10)) + (delta10 + Delta10) * q10) -
              (Gamma10 * (a + p * q10) + Delta10 * q10) := by rw [← h1_10, ← h0_10]
        _ = Gamma10 + delta10 * q10 := by noncomm_ring
    exact ⟨hdelta, h40a, h0_00.symm, h40c1, h40c2, h0_01.symm, h0_10.symm, h0_11.symm⟩
  · rintro ⟨hdelta, h40a, h40b, h40c1, h40c2, h40d, h40e, h40f⟩ lam hlam
    refine mat2_ext ?_ ?_ ?_ ?_
    · rw [mat2_mul_apply_00, mat2_mul_apply_00]
      simp only [ayDiagDarbouxB_00, ayDiagDarbouxB_01, ayDiagDarbouxB_10,
        ayLaxMat_00, ayLaxMat_01, ayLaxMat_10]
      have hL := quad_left hlam alpha A10 0 B10 (a + p * q10) q10
      have hR := quad_right hlam (a + ptilde * qtilde10) ptilde alpha A 0 Gamma
      simp only [mul_zero, zero_mul, zero_add, add_zero] at hL hR
      rw [hL, hR, h40b]
      have h1 : alpha * (a + p * q10) + A10 = (a + ptilde * qtilde10) * alpha + A := by
        calc alpha * (a + p * q10) + A10 = alpha * a + (alpha * p * q10 + A10) := by noncomm_ring
          _ = a * alpha + (A + ptilde * qtilde10 * alpha) := by rw [ha_alpha, h40a]
          _ = (a + ptilde * qtilde10) * alpha + A := by noncomm_ring
      rw [h1]
    · rw [mat2_mul_apply_01, mat2_mul_apply_01]
      simp only [ayDiagDarbouxB_00, ayDiagDarbouxB_01, ayDiagDarbouxB_11,
        ayLaxMat_00, ayLaxMat_01, ayLaxMat_11, mul_one]
      have hR := quad_right hlam (a + ptilde * qtilde10) ptilde 0 B delta Delta
      simp only [mul_zero, zero_add] at hR
      rw [hR, h40c1, h40d]; noncomm_ring
    · rw [mat2_mul_apply_10, mat2_mul_apply_10]
      simp only [ayDiagDarbouxB_00, ayDiagDarbouxB_10, ayDiagDarbouxB_11,
        ayLaxMat_00, ayLaxMat_10, ayLaxMat_11]
      have hL := quad_left hlam 0 Gamma10 delta10 Delta10 (a + p * q10) q10
      have hR := lin_right hlam qtilde10 alpha A 0 Gamma
      simp only [mul_zero, zero_mul, zero_add, add_zero] at hL hR
      rw [hL, hR, h40c2, h40e]
    · rw [mat2_mul_apply_11, mat2_mul_apply_11]
      simp only [ayDiagDarbouxB_01, ayDiagDarbouxB_10, ayDiagDarbouxB_11,
        ayLaxMat_01, ayLaxMat_10, ayLaxMat_11, mul_one, one_mul]
      calc Gamma10 * p + (lam * delta10 + Delta10) = lam * delta10 + (Gamma10 * p + Delta10) := by
            abel
        _ = lam * delta + (qtilde10 * B + Delta) := by rw [hdelta, h40f]
        _ = qtilde10 * B + (lam * delta + Delta) := by abel

end GeneralDarbouxAnsatz

/-! ### 2. Potential Bäcklund Systems and Rank-1 Classification -/

section PotentialSystemsAndClassification

/-- Potential Bäcklund system for Case 1 ($\alpha = 1, \delta = 0, \Delta = 1$) (`gen-BT-AY-10`):
$$A_{\text{shift}} - A = \tilde{p}\tilde{q}_{\text{shift}} - p q_{\text{shift}}, \quad
  p_{\text{shift}} = (p q_{\text{shift}} - A + c) p + \tilde{p}, \quad
  \tilde{q} = \tilde{q}_{\text{shift}}(p q_{\text{shift}} - A + c) + q_{\text{shift}}.$$ -/
def IsAYPotentialBT1 {R : Type*} [Ring R]
    (c A AShift p pShift qShift ptilde qtilde qtildeShift : R) : Prop :=
  AShift - A = ptilde * qtildeShift - p * qShift ∧
    pShift = (p * qShift - A + c) * p + ptilde ∧
    qtilde = qtildeShift * (p * qShift - A + c) + qShift

theorem isAYPotentialBT1_iff {R : Type*} [Ring R]
    (c A AShift p pShift qShift ptilde qtilde qtildeShift : R) :
    IsAYPotentialBT1 c A AShift p pShift qShift ptilde qtilde qtildeShift ↔
      AShift - A = ptilde * qtildeShift - p * qShift ∧
        pShift = (p * qShift - A + c) * p + ptilde ∧
        qtilde = qtildeShift * (p * qShift - A + c) + qShift := by rfl

/-- Symmetric potential Bäcklund system for Case 2 ($\alpha = 0, \delta = 1, A = 1$):
$$\Delta_{\text{shift}} - \Delta = q_{\text{shift}} p - \tilde{q}_{\text{shift}} \tilde{p}, \quad
  \tilde{p}_{\text{shift}} = p + \tilde{p}(q_{\text{shift}} p - \Delta_{\text{shift}} + c), \quad
  q = \tilde{q}_{\text{shift}} + (q_{\text{shift}} p - \Delta_{\text{shift}} + c)
  q_{\text{shift}}.$$ -/
def IsAYPotentialBT2 {R : Type*} [Ring R]
    (c Delta DeltaShift p q qShift ptilde ptildeShift qtildeShift : R) : Prop :=
  DeltaShift - Delta = qShift * p - qtildeShift * ptilde ∧
    ptildeShift = p + ptilde * (qShift * p - DeltaShift + c) ∧
    q = qtildeShift + (qShift * p - DeltaShift + c) * qShift

theorem isAYPotentialBT2_iff {R : Type*} [Ring R]
    (c Delta DeltaShift p q qShift ptilde ptildeShift qtildeShift : R) :
    IsAYPotentialBT2 c Delta DeltaShift p q qShift ptilde ptildeShift qtildeShift ↔
      DeltaShift - Delta = qShift * p - qtildeShift * ptilde ∧
        ptildeShift = p + ptilde * (qShift * p - DeltaShift + c) ∧
        q = qtildeShift + (qShift * p - DeltaShift + c) * qShift := by rfl

/-- Specialization of `IsAYGenDarbouxSys` to $\alpha = 1, \delta = 0, B = p, \Gamma = \tilde{q},
\Delta = 1$ is equivalent to `IsAYPotentialBT1` (`gen-BT-AY-10`). -/
theorem isAYGenDarbouxSys_one_zero_iff_isAYPotentialBT1 {R : Type*} [Ring R]
    {c A AShift p pShift qShift ptilde qtilde qtildeShift : R}
    (hc : c ∈ Subring.center R) :
    IsAYGenDarbouxSys c 1 0 0 A AShift p pShift qtilde qtildeShift 1 1
      p qShift ptilde qtildeShift ↔
      IsAYPotentialBT1 c A AShift p pShift qShift ptilde qtilde qtildeShift := by
  constructor
  · rintro ⟨_, h40a, _, _, _, h40d, h40e, _⟩
    have hA : AShift = A + ptilde * qtildeShift - p * qShift := by
      calc AShift = (1 * p * qShift + AShift) - p * qShift := by noncomm_ring
        _ = (A + ptilde * qtildeShift * 1) - p * qShift := by rw [← h40a]
        _ = A + ptilde * qtildeShift - p * qShift := by noncomm_ring
    refine ⟨by rw [hA]; abel, ?_, ?_⟩
    · calc pShift = (AShift * p + pShift) - AShift * p := by abel
        _ = ((c + ptilde * qtildeShift) * p + ptilde * 1) -
              (A + ptilde * qtildeShift - p * qShift) * p := by rw [← h40d, hA]
        _ = (p * qShift - A + c) * p + ptilde := by noncomm_ring
    · calc qtilde = (qtildeShift * A + qtilde) - qtildeShift * A := by abel
        _ = (qtildeShift * (c + p * qShift) + 1 * qShift) - qtildeShift * A := by rw [h40e]
        _ = qtildeShift * (p * qShift - A + c) + qShift := by noncomm_ring
  · rintro ⟨hA_diff, hpShift, hqtilde⟩
    have hAShift : AShift = A + ptilde * qtildeShift - p * qShift := by
      rw [add_sub_assoc, ← hA_diff]; abel
    refine ⟨rfl, by rw [hAShift]; noncomm_ring, ?_, by noncomm_ring, by noncomm_ring,
      by rw [hAShift, hpShift]; noncomm_ring, by rw [hqtilde]; noncomm_ring, rfl⟩
    rw [hAShift, hpShift, hqtilde]
    have h1 : (c + ptilde * qtildeShift) * A +
        ptilde * (qtildeShift * (p * qShift - A + c) + qShift) =
        c * A + ptilde * qtildeShift * (p * qShift + c) + ptilde * qShift := by noncomm_ring
    have h2 : (A + ptilde * qtildeShift - p * qShift) * (c + p * qShift) +
        ((p * qShift - A + c) * p + ptilde) * qShift =
        A * c + ptilde * qtildeShift * (p * qShift + c) + ptilde * qShift +
          (c * (p * qShift) - p * qShift * c) := by noncomm_ring
    rw [h1, h2, mem_center_comm hc A, mem_center_comm hc (p * qShift), sub_self, add_zero]

/-- Specialization of `IsAYGenDarbouxSys` to $\alpha = 0, \delta = 1, A = 1, B = -\tilde{p},
\Gamma = -q$ is equivalent to `IsAYPotentialBT2`. -/
theorem isAYGenDarbouxSys_zero_one_iff_isAYPotentialBT2 {R : Type*} [Ring R]
    {c Delta DeltaShift p q qShift ptilde ptildeShift qtildeShift : R}
    (hc : c ∈ Subring.center R) :
    IsAYGenDarbouxSys c 0 1 1 1 1 (-ptilde) (-ptildeShift) (-q) (-qShift) Delta DeltaShift
      p qShift ptilde qtildeShift ↔
      IsAYPotentialBT2 c Delta DeltaShift p q qShift ptilde ptildeShift qtildeShift := by
  have hc_pt : c * ptilde = ptilde * c := mem_center_comm hc ptilde
  have hc_qs : c * qShift = qShift * c := mem_center_comm hc qShift
  constructor
  · rintro ⟨_, _, _, _, _, h40d, h40e, h40f⟩
    have hD : DeltaShift - Delta = qShift * p - qtildeShift * ptilde := by
      calc DeltaShift - Delta = (-qShift * p + DeltaShift) - Delta + qShift * p := by noncomm_ring
        _ = (qtildeShift * -ptilde + Delta) - Delta + qShift * p := by rw [← h40f]
        _ = qShift * p - qtildeShift * ptilde := by noncomm_ring
    have hD' : qShift * p - DeltaShift = qtildeShift * ptilde - Delta := by
      apply sub_eq_zero.mp
      have h1 : (qShift * p - DeltaShift) - (qtildeShift * ptilde - Delta) =
          -((DeltaShift - Delta) - (qShift * p - qtildeShift * ptilde)) := by abel
      rw [h1, hD, sub_self, neg_zero]
    refine ⟨hD, ?_, ?_⟩
    · calc ptildeShift = p - ((c + ptilde * qtildeShift) * -ptilde + ptilde * Delta) := by
            rw [h40d]; noncomm_ring
        _ = p + ptilde * (qtildeShift * ptilde - Delta + c) + (c * ptilde - ptilde * c) := by
          noncomm_ring
        _ = p + ptilde * (qShift * p - DeltaShift + c) := by rw [hD', hc_pt, sub_self, add_zero]
    · calc q = qtildeShift - (-qShift * (c + p * qShift) + DeltaShift * qShift) := by
            rw [← h40e]; noncomm_ring
        _ = qtildeShift + (qShift * p - DeltaShift + c) * qShift + (qShift * c - c * qShift) := by
          noncomm_ring
        _ = qtildeShift + (qShift * p - DeltaShift + c) * qShift := by
          rw [hc_qs, sub_self, add_zero]
  · rintro ⟨hD, hpt, hq⟩
    have hD' : qtildeShift * ptilde - Delta = qShift * p - DeltaShift := by
      apply sub_eq_zero.mp
      have h1 : (qtildeShift * ptilde - Delta) - (qShift * p - DeltaShift) =
          (DeltaShift - Delta) - (qShift * p - qtildeShift * ptilde) := by abel
      rw [h1, hD, sub_self]
    refine ⟨rfl, by noncomm_ring, by rw [hpt, hq]; noncomm_ring, by noncomm_ring,
      by noncomm_ring, ?_, ?_, ?_⟩
    · rw [hpt]
      have h1 : (c + ptilde * qtildeShift) * -ptilde + ptilde * Delta =
          -(ptilde * (qtildeShift * ptilde - Delta + c)) - (c * ptilde - ptilde * c) := by
        noncomm_ring
      rw [h1, hD', hc_pt, sub_self, sub_zero]; noncomm_ring
    · rw [hq]
      have h1 : -qShift * (c + p * qShift) + DeltaShift * qShift =
          -((qShift * p - DeltaShift + c) * qShift) - (qShift * c - c * qShift) := by noncomm_ring
      rw [h1, hc_qs, sub_self, sub_zero]; noncomm_ring
    · apply sub_eq_zero.mp
      have h1 : (qtildeShift * -ptilde + Delta) - (-qShift * p + DeltaShift) =
          -((DeltaShift - Delta) - (qShift * p - qtildeShift * ptilde)) := by noncomm_ring
      rw [h1, hD, sub_self, neg_zero]

/-- Branch 1 of the rank-1 classification ($\alpha \ne 0, \delta = 0$): `IsAYGenDarbouxSys` forces
$\delta_{10} = 0$, $B = \alpha p$, $\Gamma_{10} = \tilde{q}_{10}\alpha$, and
$\Delta_{10} = \Delta$; when $\Delta \ne 0$ and the adjacent lattice relations
$B_{10} = \alpha p_{10}$ and $\Gamma = \tilde{q}\alpha$ hold, diagonal gauge rescaling reduces
the system to `IsAYPotentialBT1` (`gen-BT-AY-10`). -/
theorem isAYGenDarbouxSys_branch1_normalize {R : Type*} [DivisionRing R]
    {c alpha delta10 A A10 B B10 Gamma Gamma10 Delta Delta10 p p10 q10 ptilde qtilde qtilde10 : R}
    (hc : c ∈ Subring.center R) (halpha : alpha ≠ 0)
    (hsys : IsAYGenDarbouxSys c alpha 0 delta10 A A10 B B10 Gamma Gamma10 Delta Delta10
      p q10 ptilde qtilde10) :
    delta10 = 0 ∧ B = alpha * p ∧ Gamma10 = qtilde10 * alpha ∧ Delta10 = Delta ∧
      (Delta ≠ 0 → B10 = alpha * p10 → Gamma = qtilde * alpha →
        IsAYPotentialBT1 c (alpha⁻¹ * A) (alpha⁻¹ * A10) p p10 q10
          (alpha⁻¹ * ptilde * Delta) (Delta⁻¹ * qtilde * alpha)
          (Delta⁻¹ * qtilde10 * alpha)) := by
  rcases hsys with ⟨hdelta, h40a, _, h40c1, h40c2, h40d, h40e, h40f⟩
  have hB : B = alpha * p := by simpa only [mul_zero, add_zero] using h40c1
  have hG10 : Gamma10 = qtilde10 * alpha := by
    simpa only [hdelta, zero_mul, add_zero] using h40c2.symm
  have hDelta : Delta10 = Delta := by
    rw [hB, hG10, mul_assoc] at h40f; exact (add_left_cancel h40f).symm
  refine ⟨hdelta, hB, hG10, hDelta, fun hD0 hB10 hG ↦ ?_⟩
  have hA10 : A10 = A + ptilde * qtilde10 * alpha - alpha * p * q10 := by
    calc A10 = (alpha * p * q10 + A10) - alpha * p * q10 := by abel
      _ = (A + ptilde * qtilde10 * alpha) - alpha * p * q10 := by rw [← h40a]
  refine ⟨?_, ?_, ?_⟩
  · calc alpha⁻¹ * A10 - alpha⁻¹ * A
        = alpha⁻¹ * (ptilde * qtilde10 * alpha) - (alpha⁻¹ * alpha) * (p * q10) := by
          rw [hA10]; noncomm_ring
      _ = alpha⁻¹ * ptilde * (Delta * Delta⁻¹) * (qtilde10 * alpha) - p * q10 := by
          rw [mul_inv_cancel₀ hD0, inv_mul_cancel₀ halpha]; noncomm_ring
      _ = alpha⁻¹ * ptilde * Delta * (Delta⁻¹ * qtilde10 * alpha) - p * q10 := by noncomm_ring
  · have hp : alpha * p10 = (alpha * p * q10 - A + alpha * c) * p + ptilde * Delta := by
      calc alpha * p10 = (A10 * p + B10) - A10 * p := by rw [hB10]; abel
        _ = ((c + ptilde * qtilde10) * (alpha * p) + ptilde * Delta) -
              (A + ptilde * qtilde10 * alpha - alpha * p * q10) * p := by rw [← h40d, hB, hA10]
        _ = (alpha * p * q10 - A + alpha * c) * p + ptilde * Delta +
              (c * alpha - alpha * c) * p := by noncomm_ring
        _ = (alpha * p * q10 - A + alpha * c) * p + ptilde * Delta := by
            rw [mem_center_comm hc alpha, sub_self, zero_mul, add_zero]
    calc p10 = alpha⁻¹ * (alpha * p10) := by rw [← mul_assoc, inv_mul_cancel₀ halpha, one_mul]
      _ = ((alpha⁻¹ * alpha) * p * q10 - alpha⁻¹ * A + (alpha⁻¹ * alpha) * c) * p +
            alpha⁻¹ * ptilde * Delta := by rw [hp]; noncomm_ring
      _ = (p * q10 - alpha⁻¹ * A + c) * p + alpha⁻¹ * ptilde * Delta := by
            rw [inv_mul_cancel₀ halpha, one_mul, one_mul]
  · have hq : qtilde * alpha = qtilde10 * alpha * (p * q10 - alpha⁻¹ * A + c) + Delta * q10 := by
      calc qtilde * alpha = (qtilde10 * A + Gamma) - qtilde10 * A := by rw [hG]; abel
        _ = (qtilde10 * alpha * (c + p * q10) + Delta * q10) - qtilde10 * A := by
            rw [h40e, hG10, hDelta]
        _ = qtilde10 * alpha * (p * q10 - alpha⁻¹ * A + c) + Delta * q10 +
              qtilde10 * ((alpha * alpha⁻¹) * A - A) := by noncomm_ring
        _ = qtilde10 * alpha * (p * q10 - alpha⁻¹ * A + c) + Delta * q10 := by
            rw [mul_inv_cancel₀ halpha, one_mul, sub_self, mul_zero, add_zero]
    calc Delta⁻¹ * qtilde * alpha = Delta⁻¹ * (qtilde * alpha) := by rw [mul_assoc]
      _ = (Delta⁻¹ * qtilde10 * alpha) * (p * q10 - alpha⁻¹ * A + c) +
            (Delta⁻¹ * Delta) * q10 := by rw [hq]; noncomm_ring
      _ = (Delta⁻¹ * qtilde10 * alpha) * (p * q10 - alpha⁻¹ * A + c) + q10 := by
            rw [inv_mul_cancel₀ hD0, one_mul]

/-- Branch 2 of the rank-1 classification ($\alpha = 0, \delta \ne 0$): `IsAYGenDarbouxSys` forces
$\delta_{10} = \delta$, $A_{10} = A$, $B = -\tilde{p}\delta$, and $\Gamma_{10} = -\delta q_{10}$;
when $A \ne 0$ and the adjacent lattice relations $B_{10} = -\tilde{p}_{10}\delta$ and
$\Gamma = -\delta q$ hold, diagonal gauge rescaling reduces the system to `IsAYPotentialBT2`. -/
theorem isAYGenDarbouxSys_branch2_normalize {R : Type*} [DivisionRing R]
    {c delta delta10 A A10 B B10 Gamma Gamma10 Delta Delta10 p q q10 ptilde ptilde10 qtilde10 : R}
    (hc : c ∈ Subring.center R) (hdelta0 : delta ≠ 0)
    (hsys : IsAYGenDarbouxSys c 0 delta delta10 A A10 B B10 Gamma Gamma10 Delta Delta10
      p q10 ptilde qtilde10) :
    delta10 = delta ∧ A10 = A ∧ B = -ptilde * delta ∧ Gamma10 = -delta * q10 ∧
      (A ≠ 0 → B10 = -ptilde10 * delta → Gamma = -delta * q →
        IsAYPotentialBT2 c (delta⁻¹ * Delta) (delta⁻¹ * Delta10) p q q10
          (A⁻¹ * ptilde * delta) (A⁻¹ * ptilde10 * delta) (delta⁻¹ * qtilde10 * A)) := by
  rcases hsys with ⟨hdelta, h40a, _, h40c1, h40c2, h40d, h40e, h40f⟩
  have hA : A10 = A := by simpa only [mul_zero, zero_mul, add_zero, zero_add] using h40a.symm
  have hB : B = -ptilde * delta := by
    have h1 : B + ptilde * delta = 0 := by simpa only [zero_mul] using h40c1
    rw [eq_neg_of_add_eq_zero_left h1, neg_mul]
  have hG10 : Gamma10 = -delta * q10 := by
    have h1 : Gamma10 + delta * q10 = 0 := by simpa only [mul_zero, hdelta] using h40c2.symm
    rw [eq_neg_of_add_eq_zero_left h1, neg_mul]
  refine ⟨hdelta, hA, hB, hG10, fun hA0 hB10 hG ↦ ?_⟩
  have hD_diff : Delta10 - Delta = delta * q10 * p - qtilde10 * ptilde * delta := by
    calc Delta10 - Delta = (qtilde10 * B + Delta) - Delta - Gamma10 * p := by rw [h40f]; abel
      _ = delta * q10 * p - qtilde10 * ptilde * delta := by rw [hB, hG10]; noncomm_ring
  refine ⟨?_, ?_, ?_⟩
  · calc delta⁻¹ * Delta10 - delta⁻¹ * Delta
        = (delta⁻¹ * delta) * (q10 * p) - delta⁻¹ * (qtilde10 * ptilde * delta) := by
          have h1 : delta⁻¹ * Delta10 - delta⁻¹ * Delta = delta⁻¹ * (Delta10 - Delta) := by
            noncomm_ring
          rw [h1, hD_diff]; noncomm_ring
      _ = q10 * p - delta⁻¹ * qtilde10 * (A * A⁻¹) * (ptilde * delta) := by
          rw [inv_mul_cancel₀ hdelta0, mul_inv_cancel₀ hA0]; noncomm_ring
      _ = q10 * p - (delta⁻¹ * qtilde10 * A) * (A⁻¹ * ptilde * delta) := by noncomm_ring
  · have hpt : ptilde10 * delta =
        A * p + ptilde * (qtilde10 * ptilde * delta - Delta + delta * c) := by
      calc ptilde10 * delta
          = A * p - ((c + ptilde * qtilde10) * (-ptilde * delta) + ptilde * Delta) := by
              rw [← hB, ← hA, h40d, hB10]; noncomm_ring
        _ = A * p + ptilde * (qtilde10 * ptilde * delta - Delta + delta * c) +
              (c * (ptilde * delta) - ptilde * delta * c) := by noncomm_ring
        _ = A * p + ptilde * (qtilde10 * ptilde * delta - Delta + delta * c) := by
            rw [mem_center_comm hc (ptilde * delta), sub_self, add_zero]
    have h2 : qtilde10 * ptilde * delta - Delta + delta * c =
        delta * (q10 * p - delta⁻¹ * Delta10 + c) := by
      calc qtilde10 * ptilde * delta - Delta + delta * c
          = delta * q10 * p - Delta10 + delta * c +
              ((Delta10 - Delta) - (delta * q10 * p - qtilde10 * ptilde * delta)) := by abel
        _ = delta * q10 * p - (delta * delta⁻¹) * Delta10 + delta * c := by
            rw [hD_diff, sub_self, add_zero, mul_inv_cancel₀ hdelta0, one_mul]
        _ = delta * (q10 * p - delta⁻¹ * Delta10 + c) := by noncomm_ring
    calc A⁻¹ * ptilde10 * delta = A⁻¹ * (ptilde10 * delta) := by rw [mul_assoc]
      _ = (A⁻¹ * A) * p + A⁻¹ * ptilde * (delta * (q10 * p - delta⁻¹ * Delta10 + c)) := by
          rw [hpt, h2]; noncomm_ring
      _ = p + A⁻¹ * ptilde * delta * (q10 * p - delta⁻¹ * Delta10 + c) := by
          rw [inv_mul_cancel₀ hA0, one_mul]; noncomm_ring
  · have hc_dq : delta * q10 * c = delta * c * q10 := by
      rw [mul_assoc, ← mem_center_comm hc q10, mul_assoc]
    have hq : delta * q = qtilde10 * A + (delta * q10 * p - Delta10 + delta * c) * q10 := by
      calc delta * q = qtilde10 * A - ((-delta * q10) * (c + p * q10) + Delta10 * q10) := by
            rw [← hG10, ← h40e, hG]; noncomm_ring
        _ = qtilde10 * A + (delta * q10 * p - Delta10 + delta * c) * q10 +
              (delta * q10 * c - delta * c * q10) := by noncomm_ring
        _ = qtilde10 * A + (delta * q10 * p - Delta10 + delta * c) * q10 := by
            rw [hc_dq, sub_self, add_zero]
    calc q = delta⁻¹ * (delta * q) := by rw [← mul_assoc, inv_mul_cancel₀ hdelta0, one_mul]
      _ = delta⁻¹ * qtilde10 * A +
            ((delta⁻¹ * delta) * q10 * p - delta⁻¹ * Delta10 + (delta⁻¹ * delta) * c) * q10 := by
          rw [hq]; noncomm_ring
      _ = delta⁻¹ * qtilde10 * A + (q10 * p - delta⁻¹ * Delta10 + c) * q10 := by
          rw [inv_mul_cancel₀ hdelta0, one_mul, one_mul]

/-- Complete rank-1 dichotomy for diagonal $\mathrm{B}^{(1)} = \mathrm{diag}(\alpha, \delta)$
satisfying `IsAYGenDarbouxSys` over a division ring. -/
theorem isAYGenDarbouxSys_rankOne_classification {R : Type*} [DivisionRing R]
    {c alpha delta delta10 A A10 B B10 Gamma Gamma10 Delta Delta10
      p p10 q q10 ptilde ptilde10 qtilde qtilde10 : R}
    (hc : c ∈ Subring.center R)
    (hrank : (alpha ≠ 0 ∧ delta = 0) ∨ (alpha = 0 ∧ delta ≠ 0))
    (hsys : IsAYGenDarbouxSys c alpha delta delta10 A A10 B B10 Gamma Gamma10 Delta Delta10
      p q10 ptilde qtilde10) :
    (alpha ≠ 0 ∧ delta = 0 ∧ delta10 = 0 ∧ B = alpha * p ∧ Gamma10 = qtilde10 * alpha ∧
        Delta10 = Delta ∧
        (Delta ≠ 0 → B10 = alpha * p10 → Gamma = qtilde * alpha →
          IsAYPotentialBT1 c (alpha⁻¹ * A) (alpha⁻¹ * A10) p p10 q10
            (alpha⁻¹ * ptilde * Delta) (Delta⁻¹ * qtilde * alpha) (Delta⁻¹ * qtilde10 * alpha))) ∨
      (alpha = 0 ∧ delta ≠ 0 ∧ delta10 = delta ∧ A10 = A ∧ B = -ptilde * delta ∧
        Gamma10 = -delta * q10 ∧
        (A ≠ 0 → B10 = -ptilde10 * delta → Gamma = -delta * q →
          IsAYPotentialBT2 c (delta⁻¹ * Delta) (delta⁻¹ * Delta10) p q q10
            (A⁻¹ * ptilde * delta) (A⁻¹ * ptilde10 * delta) (delta⁻¹ * qtilde10 * A))) := by
  rcases hrank with ⟨halpha, rfl⟩ | ⟨rfl, hdelta⟩
  · left; exact ⟨halpha, rfl, isAYGenDarbouxSys_branch1_normalize hc halpha hsys⟩
  · right; exact ⟨rfl, hdelta, isAYGenDarbouxSys_branch2_normalize hc hdelta hsys⟩

end PotentialSystemsAndClassification

/-! ### 3. Case 1 Darboux Matrix and One-Step Bäcklund Equivalence -/

section Case1Baecklund

/-- Commutator consequence of `IsAYPotentialBT1` (`gen-BT-AY-10-cons`):
$(p_{\text{shift}}\tilde{q}_{\text{shift}} - A_{\text{shift}}) - (p\tilde{q} - A) =
[p\tilde{q}_{\text{shift}}, A - p q_{\text{shift}}]$. -/
theorem diff_p_qtilde_sub_A_of_isAYPotentialBT1 {R : Type*} [Ring R]
    {c A AShift p pShift qShift ptilde qtilde qtildeShift : R}
    (hc : c ∈ Subring.center R)
    (h : IsAYPotentialBT1 c A AShift p pShift qShift ptilde qtilde qtildeShift) :
    (pShift * qtildeShift - AShift) - (p * qtilde - A) =
      ⁅p * qtildeShift, A - p * qShift⁆ := by
  rcases h with ⟨hA, hp, hq⟩
  have hAShift : AShift = A + ptilde * qtildeShift - p * qShift := by
    rw [add_sub_assoc, ← hA]; abel
  rw [hp, hq, hAShift, Ring.lie_def]
  have h1 : (((p * qShift - A + c) * p + ptilde) * qtildeShift -
      (A + ptilde * qtildeShift - p * qShift)) -
      (p * (qtildeShift * (p * qShift - A + c) + qShift) - A) =
      p * qtildeShift * (A - p * qShift) - (A - p * qShift) * (p * qtildeShift) +
        (c * (p * qtildeShift) - p * qtildeShift * c) := by noncomm_ring
  rw [h1, mem_center_comm hc (p * qtildeShift), sub_self, add_zero]

/-- The Case 1 Darboux matrix
$\mathrm{B}_1(\lambda) = \begin{pmatrix} \lambda + p\tilde{q} + \epsilon & p \\
\tilde{q} & 1 \end{pmatrix}$ (`Darboux-matrix-AY`). -/
def ayDarbouxB1 {R : Type*} [Ring R] (eps p qtilde lam : R) : Matrix (Fin 2) (Fin 2) R :=
  darbouxMatM (p * qtilde + eps) p qtilde lam

theorem ayDarbouxB1_def {R : Type*} [Ring R] (eps p qtilde lam : R) :
    ayDarbouxB1 eps p qtilde lam = darbouxMatM (p * qtilde + eps) p qtilde lam := by rfl

@[simp] theorem ayDarbouxB1_00 {R : Type*} [Ring R] (eps p qtilde lam : R) :
    ayDarbouxB1 eps p qtilde lam 0 0 = lam + (p * qtilde + eps) := by
  rw [ayDarbouxB1_def, darbouxMatM_00]
@[simp] theorem ayDarbouxB1_01 {R : Type*} [Ring R] (eps p qtilde lam : R) :
    ayDarbouxB1 eps p qtilde lam 0 1 = p := by rw [ayDarbouxB1_def, darbouxMatM_01]
@[simp] theorem ayDarbouxB1_10 {R : Type*} [Ring R] (eps p qtilde lam : R) :
    ayDarbouxB1 eps p qtilde lam 1 0 = qtilde := by rw [ayDarbouxB1_def, darbouxMatM_10]
@[simp] theorem ayDarbouxB1_11 {R : Type*} [Ring R] (eps p qtilde lam : R) :
    ayDarbouxB1 eps p qtilde lam 1 1 = 1 := by rw [ayDarbouxB1_def, darbouxMatM_11]

/-- `ayDarbouxB1` coincides with `ayDiagDarbouxB` at
$\alpha = 1, \delta = 0, A = p\tilde{q} + \epsilon, B = p, \Gamma = \tilde{q}, \Delta = 1$. -/
theorem ayDarbouxB1_eq_ayDiagDarbouxB {R : Type*} [Ring R] (eps p qtilde lam : R) :
    ayDarbouxB1 eps p qtilde lam = ayDiagDarbouxB 1 0 (p * qtilde + eps) p qtilde 1 lam := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp

/-- Explicit Schur-complement inverse of `ayDarbouxB1 eps p qtilde lam` for
$\lambda + \epsilon \ne 0$. -/
def ayDarbouxB1Inv {R : Type*} [DivisionRing R] (eps p qtilde lam : R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (lam + eps)⁻¹
    else if i = 0 ∧ j = 1 then -(lam + eps)⁻¹ * p
    else if i = 1 ∧ j = 0 then -qtilde * (lam + eps)⁻¹
    else 1 + qtilde * (lam + eps)⁻¹ * p

theorem ayDarbouxB1Inv_def {R : Type*} [DivisionRing R] (eps p qtilde lam : R) :
    ayDarbouxB1Inv eps p qtilde lam =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then (lam + eps)⁻¹ else if i = 0 ∧ j = 1 then -(lam + eps)⁻¹ * p
        else if i = 1 ∧ j = 0 then -qtilde * (lam + eps)⁻¹
        else 1 + qtilde * (lam + eps)⁻¹ * p := by rfl

@[simp] theorem ayDarbouxB1Inv_00 {R : Type*} [DivisionRing R] (eps p qtilde lam : R) :
    ayDarbouxB1Inv eps p qtilde lam 0 0 = (lam + eps)⁻¹ := by rfl
@[simp] theorem ayDarbouxB1Inv_01 {R : Type*} [DivisionRing R] (eps p qtilde lam : R) :
    ayDarbouxB1Inv eps p qtilde lam 0 1 = -(lam + eps)⁻¹ * p := by rfl
@[simp] theorem ayDarbouxB1Inv_10 {R : Type*} [DivisionRing R] (eps p qtilde lam : R) :
    ayDarbouxB1Inv eps p qtilde lam 1 0 = -qtilde * (lam + eps)⁻¹ := by rfl
@[simp] theorem ayDarbouxB1Inv_11 {R : Type*} [DivisionRing R] (eps p qtilde lam : R) :
    ayDarbouxB1Inv eps p qtilde lam 1 1 = 1 + qtilde * (lam + eps)⁻¹ * p := by rfl

private lemma ayDarbouxB1Inv_eq_darbouxMatMInv {R : Type*} [DivisionRing R]
    (eps p qtilde lam : R) :
    ayDarbouxB1Inv eps p qtilde lam = darbouxMatMInv (p * qtilde + eps) p qtilde lam := by
  have h1 : lam + (p * qtilde + eps) - p * qtilde = lam + eps := by abel
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [h1]

/-- Right-inverse identity $\mathrm{B}_1(\lambda) \mathrm{B}_1^{-1}(\lambda) = I_2$ for
$\lambda + \epsilon \ne 0$. -/
theorem ayDarbouxB1_mul_inv {R : Type*} [DivisionRing R] {eps p qtilde lam : R}
    (h : lam + eps ≠ 0) : ayDarbouxB1 eps p qtilde lam * ayDarbouxB1Inv eps p qtilde lam = 1 := by
  rw [ayDarbouxB1_def, ayDarbouxB1Inv_eq_darbouxMatMInv]
  exact darbouxMatM_mul_inv
    (by rwa [show lam + (p * qtilde + eps) - p * qtilde = lam + eps by abel])

/-- Left-inverse identity $\mathrm{B}_1^{-1}(\lambda) \mathrm{B}_1(\lambda) = I_2$ for
$\lambda + \epsilon \ne 0$. -/
theorem ayDarbouxB1Inv_mul {R : Type*} [DivisionRing R] {eps p qtilde lam : R}
    (h : lam + eps ≠ 0) : ayDarbouxB1Inv eps p qtilde lam * ayDarbouxB1 eps p qtilde lam = 1 := by
  rw [ayDarbouxB1_def, ayDarbouxB1Inv_eq_darbouxMatMInv]
  exact darbouxMatMInv_mul
    (by rwa [show lam + (p * qtilde + eps) - p * qtilde = lam + eps by abel])

/-- The Case 1 Darboux matrix `ayDarbouxB1` is invertible whenever $\lambda + \epsilon \ne 0$. -/
theorem isUnit_ayDarbouxB1 {R : Type*} [DivisionRing R] {eps p qtilde lam : R}
    (h : lam + eps ≠ 0) : IsUnit (ayDarbouxB1 eps p qtilde lam) :=
  ⟨⟨ayDarbouxB1 eps p qtilde lam, ayDarbouxB1Inv eps p qtilde lam,
    ayDarbouxB1_mul_inv h, ayDarbouxB1Inv_mul h⟩, rfl⟩

/-- One-step Case 1 auto-Bäcklund relation (`gen-BT-AY-10-inter`, `BT-AY-10`):
$$p_{\text{shift}} = \tilde{p} + (c - \epsilon) p (\tilde{q}_{\text{shift}} p + 1)^{-1}, \quad
  q_{\text{shift}} = \tilde{q} - (c - \epsilon) (\tilde{q}_{\text{shift}} p + 1)^{-1}
  \tilde{q}_{\text{shift}}.$$ -/
def IsAYBaecklundStep1 {R : Type*} [DivisionRing R]
    (c eps p pShift qShift ptilde qtilde qtildeShift : R) : Prop :=
  pShift = ptilde + (c - eps) * p * (qtildeShift * p + 1)⁻¹ ∧
    qShift = qtilde - (c - eps) * (qtildeShift * p + 1)⁻¹ * qtildeShift

theorem isAYBaecklundStep1_iff {R : Type*} [DivisionRing R]
    (c eps p pShift qShift ptilde qtilde qtildeShift : R) :
    IsAYBaecklundStep1 c eps p pShift qShift ptilde qtilde qtildeShift ↔
      pShift = ptilde + (c - eps) * p * (qtildeShift * p + 1)⁻¹ ∧
        qShift = qtilde - (c - eps) * (qtildeShift * p + 1)⁻¹ * qtildeShift := by rfl

/-- With $A = p\tilde{q} + \epsilon$ and $A_{\text{shift}} = p_{\text{shift}}
\tilde{q}_{\text{shift}} + \epsilon$ for central $c, \epsilon \in C(R)$ and
$\tilde{q}_{\text{shift}} p + 1 \ne 0$, `IsAYPotentialBT1` is equivalent to `IsAYBaecklundStep1`
(`gen-BT-AY-10-inter`). -/
theorem isAYPotentialBT1_iff_isAYBaecklundStep1 {R : Type*} [DivisionRing R]
    {c eps p pShift qShift ptilde qtilde qtildeShift : R}
    (hc : c ∈ Subring.center R) (heps : eps ∈ Subring.center R)
    (hinv : qtildeShift * p + 1 ≠ 0) :
    IsAYPotentialBT1 c (p * qtilde + eps) (pShift * qtildeShift + eps)
      p pShift qShift ptilde qtilde qtildeShift ↔
      IsAYBaecklundStep1 c eps p pShift qShift ptilde qtilde qtildeShift := by
  have hce : c - eps ∈ Subring.center R := Subring.sub_mem _ hc heps
  let u := qtildeShift * p + 1
  have hu : u ≠ 0 := hinv
  have hce_qt : qtildeShift * (c - eps) = (c - eps) * qtildeShift :=
    (mem_center_comm hce qtildeShift).symm
  have hce_uinv : u⁻¹ * (c - eps) = (c - eps) * u⁻¹ := (mem_center_comm hce u⁻¹).symm
  have hce_p : p * (c - eps) = (c - eps) * p := (mem_center_comm hce p).symm
  have hu_left : 1 - u⁻¹ * (qtildeShift * p) = u⁻¹ := by
    calc 1 - u⁻¹ * (qtildeShift * p) = u⁻¹ * (qtildeShift * p + 1) - u⁻¹ * (qtildeShift * p) := by
          rw [inv_mul_cancel₀ hu]
      _ = u⁻¹ := by noncomm_ring
  constructor
  · rintro ⟨_, hp, hq⟩
    have hq_lin : u * (qtilde - qShift) = (c - eps) * qtildeShift := by
      calc u * (qtilde - qShift)
          = qtildeShift * p * (qtilde - qShift) +
              (qtildeShift * (p * qShift - (p * qtilde + eps) + c) + qShift - qShift) := by
            dsimp [u]; rw [← hq]; noncomm_ring
        _ = (c - eps) * qtildeShift := by rw [← hce_qt]; noncomm_ring
    have hq_diff : qtilde - qShift = (c - eps) * u⁻¹ * qtildeShift := by
      calc qtilde - qShift = u⁻¹ * (u * (qtilde - qShift)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
        _ = (c - eps) * u⁻¹ * qtildeShift := by rw [hq_lin, ← mul_assoc, hce_uinv]
    refine ⟨?_, by rw [← hq_diff]; abel⟩
    have hp1 : (p * qShift - (p * qtilde + eps) + c) * p =
        (c - eps) * p * (1 - u⁻¹ * (qtildeShift * p)) +
          ((c - eps) * p - p * (c - eps)) * u⁻¹ * qtildeShift * p := by
      calc (p * qShift - (p * qtilde + eps) + c) * p
          = -p * (qtilde - qShift) * p + (c - eps) * p := by noncomm_ring
        _ = _ := by rw [hq_diff]; noncomm_ring
    rw [hp, hp1, hce_p, sub_self, zero_mul, zero_mul, zero_mul, add_zero, hu_left]; abel
  · rintro ⟨hpShift, hqShift⟩
    have hq_diff : qtilde - qShift = (c - eps) * u⁻¹ * qtildeShift := by rw [hqShift]; abel
    have hp_diff : pShift - ptilde = (c - eps) * p * u⁻¹ := by rw [hpShift]; abel
    refine ⟨?_, ?_, ?_⟩
    · apply sub_eq_zero.mp
      calc (pShift * qtildeShift + eps) - (p * qtilde + eps) - (ptilde * qtildeShift - p * qShift)
          = (pShift - ptilde) * qtildeShift - p * (qtilde - qShift) := by noncomm_ring
        _ = ((c - eps) * p - p * (c - eps)) * u⁻¹ * qtildeShift := by
            rw [hp_diff, hq_diff]; noncomm_ring
        _ = 0 := by rw [hce_p, sub_self, zero_mul, zero_mul]
    · have hp1 : (p * qShift - (p * qtilde + eps) + c) * p + ptilde =
          ptilde + ((c - eps) * p * (1 - u⁻¹ * (qtildeShift * p)) +
            ((c - eps) * p - p * (c - eps)) * u⁻¹ * qtildeShift * p) := by
        calc (p * qShift - (p * qtilde + eps) + c) * p + ptilde
            = ptilde + (-p * (qtilde - qShift) * p + (c - eps) * p) := by noncomm_ring
          _ = _ := by rw [hq_diff]; noncomm_ring
      rw [hp1, hce_p, sub_self, zero_mul, zero_mul, zero_mul, add_zero, hu_left, ← hpShift]
    · have hq3 : (c - eps) * u - (qtildeShift * p) * (c - eps) = c - eps := by
        dsimp [u]; rw [(mem_center_comm hce (qtildeShift * p)).symm]; noncomm_ring
      calc qtilde = qShift + (c - eps) * u⁻¹ * qtildeShift := by rw [← hq_diff]; abel
        _ = qShift + ((c - eps) * u - (qtildeShift * p) * (c - eps)) * u⁻¹ * qtildeShift := by
            rw [hq3]
        _ = qShift + ((c - eps) * (u * u⁻¹) * qtildeShift -
              (qtildeShift * p) * ((c - eps) * u⁻¹ * qtildeShift)) := by noncomm_ring
        _ = qtildeShift * (p * qShift - (p * qtilde + eps) + c) + qShift := by
            rw [mul_inv_cancel₀ hu, mul_one, ← hq_diff, ← hce_qt]; noncomm_ring

/-- The commutator $[p \tilde{q}_{\text{shift}}, p \tilde{q} + \epsilon - p q_{\text{shift}}]$
vanishes modulo `IsAYBaecklundStep1` (`gen-BT-AY-10-cons`). -/
theorem lie_zero_of_isAYBaecklundStep1 {R : Type*} [DivisionRing R]
    {c eps p pShift qShift ptilde qtilde qtildeShift : R}
    (hc : c ∈ Subring.center R) (heps : eps ∈ Subring.center R)
    (hinv : qtildeShift * p + 1 ≠ 0)
    (h : IsAYBaecklundStep1 c eps p pShift qShift ptilde qtilde qtildeShift) :
    ⁅p * qtildeShift, p * qtilde + eps - p * qShift⁆ = 0 := by
  have hpot := (isAYPotentialBT1_iff_isAYBaecklundStep1 hc heps hinv).mpr h
  rw [← diff_p_qtilde_sub_A_of_isAYPotentialBT1 hc hpot]; abel

/-- One-step Case 1 Darboux equivalence (`Darboux-matrix-AY`, `BT-AY-10`): for central
$c, \epsilon \in C(R)$ and $\tilde{q}_{\text{shift}} p + 1 \ne 0$, `ayDarbouxB1` intertwines the
Adler–Yamilov Lax matrices for all central $\lambda \in C(R)$ iff `IsAYBaecklundStep1` holds. -/
theorem ayDarbouxB1_intertwine_iff_isAYBaecklundStep1 {R : Type*} [DivisionRing R]
    {c eps p pShift qShift ptilde qtilde qtildeShift : R}
    (hc : c ∈ Subring.center R) (heps : eps ∈ Subring.center R)
    (hinv : qtildeShift * p + 1 ≠ 0) :
    (∀ lam ∈ Subring.center R,
      ayDarbouxB1 eps pShift qtildeShift lam * ayLaxMat p qShift c lam =
        ayLaxMat ptilde qtildeShift c lam * ayDarbouxB1 eps p qtilde lam) ↔
      IsAYBaecklundStep1 c eps p pShift qShift ptilde qtilde qtildeShift := by
  simp only [ayDarbouxB1_eq_ayDiagDarbouxB]
  rw [ayDiagDarbouxB_intertwine_iff_isAYGenDarbouxSys hc,
    isAYGenDarbouxSys_one_zero_iff_isAYPotentialBT1 hc,
    isAYPotentialBT1_iff_isAYBaecklundStep1 hc heps hinv]

end Case1Baecklund

/-! ### 4. Case 2 Darboux Matrix, Potential System, and One-Step Bäcklund Equivalence -/

section Case2Baecklund

/-- Symmetric commutator consequence of `IsAYPotentialBT2`:
$(q_{\text{shift}}\tilde{p}_{\text{shift}} - \Delta_{\text{shift}}) - (q\tilde{p} - \Delta) =
[q_{\text{shift}}\tilde{p}, q_{\text{shift}} p - \Delta_{\text{shift}}]$. -/
theorem diff_q_ptilde_sub_D_of_isAYPotentialBT2 {R : Type*} [Ring R]
    {c Delta DeltaShift p q qShift ptilde ptildeShift qtildeShift : R}
    (hc : c ∈ Subring.center R)
    (h : IsAYPotentialBT2 c Delta DeltaShift p q qShift ptilde ptildeShift qtildeShift) :
    (qShift * ptildeShift - DeltaShift) - (q * ptilde - Delta) =
      ⁅qShift * ptilde, qShift * p - DeltaShift⁆ := by
  rcases h with ⟨hD, hpt, hq⟩
  rw [hpt, hq, Ring.lie_def]
  have h1 : (qShift * (p + ptilde * (qShift * p - DeltaShift + c)) - DeltaShift) -
      ((qtildeShift + (qShift * p - DeltaShift + c) * qShift) * ptilde - Delta) =
      qShift * ptilde * (qShift * p - DeltaShift) -
        (qShift * p - DeltaShift) * (qShift * ptilde) +
        (qShift * ptilde * c - c * (qShift * ptilde)) +
        ((qShift * p - qtildeShift * ptilde) - (DeltaShift - Delta)) := by noncomm_ring
  rw [h1, (mem_center_comm hc (qShift * ptilde)).symm, hD, sub_self, sub_self, add_zero, add_zero]

/-- Repaired Case 2 Darboux matrix ($\alpha = 0, \delta = 1$) with $1$ at $(0, 0)$ and
$\lambda + q\tilde{p} + \epsilon$ at $(1, 1)$ (`Darboux-matrix-AY-2`). -/
def ayDarbouxB2 {R : Type*} [Ring R] (eps ptilde q lam : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 0 ∧ j = 1 then -ptilde
    else if i = 1 ∧ j = 0 then -q
    else lam + (q * ptilde + eps)

theorem ayDarbouxB2_def {R : Type*} [Ring R] (eps ptilde q lam : R) :
    ayDarbouxB2 eps ptilde q lam =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -ptilde
        else if i = 1 ∧ j = 0 then -q else lam + (q * ptilde + eps) := by rfl

@[simp] theorem ayDarbouxB2_00 {R : Type*} [Ring R] (eps ptilde q lam : R) :
    ayDarbouxB2 eps ptilde q lam 0 0 = 1 := by rfl
@[simp] theorem ayDarbouxB2_01 {R : Type*} [Ring R] (eps ptilde q lam : R) :
    ayDarbouxB2 eps ptilde q lam 0 1 = -ptilde := by rfl
@[simp] theorem ayDarbouxB2_10 {R : Type*} [Ring R] (eps ptilde q lam : R) :
    ayDarbouxB2 eps ptilde q lam 1 0 = -q := by rfl
@[simp] theorem ayDarbouxB2_11 {R : Type*} [Ring R] (eps ptilde q lam : R) :
    ayDarbouxB2 eps ptilde q lam 1 1 = lam + (q * ptilde + eps) := by rfl

/-- `ayDarbouxB2` is an instance of `darbouxMatK` at spectral parameter $-\lambda$. -/
theorem ayDarbouxB2_eq_darbouxMatK {R : Type*} [Ring R] (eps ptilde q lam : R) :
    ayDarbouxB2 eps ptilde q lam = darbouxMatK (q * ptilde + eps) (-ptilde) (-q) (-lam) := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp

/-- `ayDarbouxB2` coincides with `ayDiagDarbouxB` at
$\alpha = 0, \delta = 1, A = 1, B = -\tilde{p}, \Gamma = -q, \Delta = q\tilde{p} + \epsilon$. -/
theorem ayDarbouxB2_eq_ayDiagDarbouxB {R : Type*} [Ring R] (eps ptilde q lam : R) :
    ayDarbouxB2 eps ptilde q lam =
      ayDiagDarbouxB 0 1 1 (-ptilde) (-q) (q * ptilde + eps) lam := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp

/-- Explicit Schur-complement inverse of `ayDarbouxB2 eps ptilde q lam` for
$\lambda + \epsilon \ne 0$. -/
def ayDarbouxB2Inv {R : Type*} [DivisionRing R] (eps ptilde q lam : R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 + ptilde * (lam + eps)⁻¹ * q
    else if i = 0 ∧ j = 1 then ptilde * (lam + eps)⁻¹
    else if i = 1 ∧ j = 0 then (lam + eps)⁻¹ * q
    else (lam + eps)⁻¹

theorem ayDarbouxB2Inv_def {R : Type*} [DivisionRing R] (eps ptilde q lam : R) :
    ayDarbouxB2Inv eps ptilde q lam =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1 + ptilde * (lam + eps)⁻¹ * q
        else if i = 0 ∧ j = 1 then ptilde * (lam + eps)⁻¹
        else if i = 1 ∧ j = 0 then (lam + eps)⁻¹ * q
        else (lam + eps)⁻¹ := by rfl

@[simp] theorem ayDarbouxB2Inv_00 {R : Type*} [DivisionRing R] (eps ptilde q lam : R) :
    ayDarbouxB2Inv eps ptilde q lam 0 0 = 1 + ptilde * (lam + eps)⁻¹ * q := by rfl
@[simp] theorem ayDarbouxB2Inv_01 {R : Type*} [DivisionRing R] (eps ptilde q lam : R) :
    ayDarbouxB2Inv eps ptilde q lam 0 1 = ptilde * (lam + eps)⁻¹ := by rfl
@[simp] theorem ayDarbouxB2Inv_10 {R : Type*} [DivisionRing R] (eps ptilde q lam : R) :
    ayDarbouxB2Inv eps ptilde q lam 1 0 = (lam + eps)⁻¹ * q := by rfl
@[simp] theorem ayDarbouxB2Inv_11 {R : Type*} [DivisionRing R] (eps ptilde q lam : R) :
    ayDarbouxB2Inv eps ptilde q lam 1 1 = (lam + eps)⁻¹ := by rfl

private lemma ayDarbouxB2Inv_eq_darbouxMatKInv {R : Type*} [DivisionRing R]
    (eps ptilde q lam : R) :
    ayDarbouxB2Inv eps ptilde q lam =
      darbouxMatKInv (q * ptilde + eps) (-ptilde) (-q) (-lam) := by
  have h1 : lam + (q * ptilde + eps) - q * ptilde = lam + eps := by abel
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [h1]

/-- Right-inverse identity $\mathrm{B}_2(\lambda) \mathrm{B}_2^{-1}(\lambda) = I_2$ for
$\lambda + \epsilon \ne 0$. -/
theorem ayDarbouxB2_mul_inv {R : Type*} [DivisionRing R] {eps ptilde q lam : R}
    (h : lam + eps ≠ 0) : ayDarbouxB2 eps ptilde q lam * ayDarbouxB2Inv eps ptilde q lam = 1 := by
  rw [ayDarbouxB2_eq_darbouxMatK, ayDarbouxB2Inv_eq_darbouxMatKInv]
  exact darbouxMatK_mul_inv
    (by rwa [show - -lam + (q * ptilde + eps) - -q * -ptilde = lam + eps by noncomm_ring])

/-- Left-inverse identity $\mathrm{B}_2^{-1}(\lambda) \mathrm{B}_2(\lambda) = I_2$ for
$\lambda + \epsilon \ne 0$. -/
theorem ayDarbouxB2Inv_mul {R : Type*} [DivisionRing R] {eps ptilde q lam : R}
    (h : lam + eps ≠ 0) : ayDarbouxB2Inv eps ptilde q lam * ayDarbouxB2 eps ptilde q lam = 1 := by
  rw [ayDarbouxB2_eq_darbouxMatK, ayDarbouxB2Inv_eq_darbouxMatKInv]
  exact darbouxMatKInv_mul
    (by rwa [show - -lam + (q * ptilde + eps) - -q * -ptilde = lam + eps by noncomm_ring])

/-- The Case 2 Darboux matrix `ayDarbouxB2` is invertible whenever $\lambda + \epsilon \ne 0$. -/
theorem isUnit_ayDarbouxB2 {R : Type*} [DivisionRing R] {eps ptilde q lam : R}
    (h : lam + eps ≠ 0) : IsUnit (ayDarbouxB2 eps ptilde q lam) :=
  ⟨⟨ayDarbouxB2 eps ptilde q lam, ayDarbouxB2Inv eps ptilde q lam,
    ayDarbouxB2_mul_inv h, ayDarbouxB2Inv_mul h⟩, rfl⟩

/-- One-step Case 2 auto-Bäcklund relation (`BT-AY-01`):
$$\tilde{p}_{\text{shift}} = p + (c - \epsilon)(1 + \tilde{p} q_{\text{shift}})^{-1} \tilde{p},
  \quad
  \tilde{q}_{\text{shift}} = q - (c - \epsilon) q_{\text{shift}}
  (1 + \tilde{p} q_{\text{shift}})^{-1}.$$ -/
def IsAYBaecklundStep2 {R : Type*} [DivisionRing R]
    (c eps p q qShift ptilde ptildeShift qtildeShift : R) : Prop :=
  ptildeShift = p + (c - eps) * (1 + ptilde * qShift)⁻¹ * ptilde ∧
    qtildeShift = q - (c - eps) * qShift * (1 + ptilde * qShift)⁻¹

theorem isAYBaecklundStep2_iff {R : Type*} [DivisionRing R]
    (c eps p q qShift ptilde ptildeShift qtildeShift : R) :
    IsAYBaecklundStep2 c eps p q qShift ptilde ptildeShift qtildeShift ↔
      ptildeShift = p + (c - eps) * (1 + ptilde * qShift)⁻¹ * ptilde ∧
        qtildeShift = q - (c - eps) * qShift * (1 + ptilde * qShift)⁻¹ := by rfl

/-- With $\Delta = q\tilde{p} + \epsilon$ and
$\Delta_{\text{shift}} = q_{\text{shift}}\tilde{p}_{\text{shift}} + \epsilon$ for central
$c, \epsilon \in C(R)$ and $1 + \tilde{p} q_{\text{shift}} \ne 0$, `IsAYPotentialBT2` is
equivalent to `IsAYBaecklundStep2` (`BT-AY-01`). -/
theorem isAYPotentialBT2_iff_isAYBaecklundStep2 {R : Type*} [DivisionRing R]
    {c eps p q qShift ptilde ptildeShift qtildeShift : R}
    (hc : c ∈ Subring.center R) (heps : eps ∈ Subring.center R)
    (hinv : 1 + ptilde * qShift ≠ 0) :
    IsAYPotentialBT2 c (q * ptilde + eps) (qShift * ptildeShift + eps)
      p q qShift ptilde ptildeShift qtildeShift ↔
      IsAYBaecklundStep2 c eps p q qShift ptilde ptildeShift qtildeShift := by
  have hce : c - eps ∈ Subring.center R := Subring.sub_mem _ hc heps
  let v := 1 + ptilde * qShift
  have hv : v ≠ 0 := hinv
  have hce_pt : (c - eps) * ptilde = ptilde * (c - eps) := mem_center_comm hce ptilde
  have hce_qs : (c - eps) * qShift = qShift * (c - eps) := mem_center_comm hce qShift
  have hce_vinv : v⁻¹ * (c - eps) = (c - eps) * v⁻¹ := (mem_center_comm hce v⁻¹).symm
  have hv_left : 1 - v⁻¹ * ptilde * qShift = v⁻¹ := one_sub_one_add_mul_inv_mul ptilde qShift hv
  have hv_right : 1 - ptilde * qShift * v⁻¹ = v⁻¹ := by
    calc 1 - ptilde * qShift * v⁻¹ = (1 + ptilde * qShift) * v⁻¹ - ptilde * qShift * v⁻¹ := by
          rw [mul_inv_cancel₀ hv]
      _ = v⁻¹ := by noncomm_ring
  constructor
  · rintro ⟨_, hpt, hq⟩
    have hp_lin : v * (ptildeShift - p) = (c - eps) * ptilde := by
      have h1 : (1 + ptilde * qShift) * (ptildeShift - p) =
          (ptildeShift - (p + ptilde * (qShift * p - (qShift * ptildeShift + eps) + c))) +
            ptilde * (c - eps) := by noncomm_ring
      dsimp [v]; rw [h1, ← hpt, sub_self, zero_add, hce_pt]
    have hp_diff : ptildeShift - p = (c - eps) * v⁻¹ * ptilde := by
      calc ptildeShift - p = v⁻¹ * (v * (ptildeShift - p)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hv, one_mul]
        _ = (c - eps) * v⁻¹ * ptilde := by rw [hp_lin, ← mul_assoc, hce_vinv]
    have hq_diff : q - qtildeShift = (c - eps) * qShift * v⁻¹ := by
      calc q - qtildeShift = (c - eps) * qShift - qShift * (ptildeShift - p) * qShift := by
            rw [hq]; noncomm_ring
        _ = (c - eps) * qShift * (1 - v⁻¹ * ptilde * qShift) -
              (qShift * (c - eps) - (c - eps) * qShift) * v⁻¹ * ptilde * qShift := by
            rw [hp_diff]; noncomm_ring
        _ = (c - eps) * qShift * v⁻¹ := by
            rw [← hce_qs, sub_self, zero_mul, zero_mul, zero_mul, sub_zero, hv_left]
    exact ⟨by rw [← hp_diff]; abel, by rw [← hq_diff]; abel⟩
  · rintro ⟨hptShift, hqtShift⟩
    have hp_diff : ptildeShift - p = (c - eps) * v⁻¹ * ptilde := by rw [hptShift]; abel
    have hq_diff : q - qtildeShift = (c - eps) * qShift * v⁻¹ := by rw [hqtShift]; abel
    refine ⟨?_, ?_, ?_⟩
    · apply sub_eq_zero.mp
      calc (qShift * ptildeShift + eps) - (q * ptilde + eps) - (qShift * p - qtildeShift * ptilde)
          = qShift * (ptildeShift - p) - (q - qtildeShift) * ptilde := by noncomm_ring
        _ = (qShift * (c - eps) - (c - eps) * qShift) * v⁻¹ * ptilde := by
            rw [hp_diff, hq_diff]; noncomm_ring
        _ = 0 := by rw [← hce_qs, sub_self, zero_mul, zero_mul]
    · calc ptildeShift = p + (c - eps) * (1 - ptilde * qShift * v⁻¹) * ptilde := by
            rw [hv_right, hptShift]
        _ = p + ptilde * (c - eps) - ptilde * qShift * ((c - eps) * v⁻¹ * ptilde) +
              ((c - eps) * ptilde - ptilde * (c - eps)) +
              (ptilde * qShift * (c - eps) - (c - eps) * (ptilde * qShift)) * v⁻¹ * ptilde := by
            noncomm_ring
        _ = p + ptilde * (qShift * p - (qShift * ptildeShift + eps) + c) := by
            rw [hce_pt, (mem_center_comm hce (ptilde * qShift)).symm, ← hp_diff]
            simp only [sub_self, zero_mul, add_zero]; noncomm_ring
    · calc q = qtildeShift + (c - eps) * qShift * (1 - v⁻¹ * ptilde * qShift) := by
            rw [hv_left, ← hq_diff]; abel
        _ = qtildeShift + ((c - eps) * qShift - qShift * ((c - eps) * v⁻¹ * ptilde) * qShift) +
              (qShift * (c - eps) - (c - eps) * qShift) * v⁻¹ * ptilde * qShift := by noncomm_ring
        _ = qtildeShift + (qShift * p - (qShift * ptildeShift + eps) + c) * qShift := by
            rw [← hce_qs, sub_self, zero_mul, zero_mul, zero_mul, add_zero, ← hp_diff]
            noncomm_ring

/-- The commutator
$[q_{\text{shift}} \tilde{p}, q_{\text{shift}} p - (q_{\text{shift}} \tilde{p}_{\text{shift}} +
\epsilon)]$ vanishes modulo `IsAYBaecklundStep2`. -/
theorem lie_zero_of_isAYBaecklundStep2 {R : Type*} [DivisionRing R]
    {c eps p q qShift ptilde ptildeShift qtildeShift : R}
    (hc : c ∈ Subring.center R) (heps : eps ∈ Subring.center R)
    (hinv : 1 + ptilde * qShift ≠ 0)
    (h : IsAYBaecklundStep2 c eps p q qShift ptilde ptildeShift qtildeShift) :
    ⁅qShift * ptilde, qShift * p - (qShift * ptildeShift + eps)⁆ = 0 := by
  have hpot := (isAYPotentialBT2_iff_isAYBaecklundStep2 hc heps hinv).mpr h
  rw [← diff_q_ptilde_sub_D_of_isAYPotentialBT2 hc hpot]; abel

/-- One-step Case 2 Darboux equivalence (`Darboux-matrix-AY-2`, `BT-AY-01`): for central
$c, \epsilon \in C(R)$ and $1 + \tilde{p} q_{\text{shift}} \ne 0$, `ayDarbouxB2` intertwines the
Adler–Yamilov Lax matrices for all central $\lambda \in C(R)$ iff `IsAYBaecklundStep2` holds. -/
theorem ayDarbouxB2_intertwine_iff_isAYBaecklundStep2 {R : Type*} [DivisionRing R]
    {c eps p q qShift ptilde ptildeShift qtildeShift : R}
    (hc : c ∈ Subring.center R) (heps : eps ∈ Subring.center R)
    (hinv : 1 + ptilde * qShift ≠ 0) :
    (∀ lam ∈ Subring.center R,
      ayDarbouxB2 eps ptildeShift qShift lam * ayLaxMat p qShift c lam =
        ayLaxMat ptilde qtildeShift c lam * ayDarbouxB2 eps ptilde q lam) ↔
      IsAYBaecklundStep2 c eps p q qShift ptilde ptildeShift qtildeShift := by
  simp only [ayDarbouxB2_eq_ayDiagDarbouxB]
  rw [ayDiagDarbouxB_intertwine_iff_isAYGenDarbouxSys hc,
    isAYGenDarbouxSys_zero_one_iff_isAYPotentialBT2 hc,
    isAYPotentialBT2_iff_isAYBaecklundStep2 hc heps hinv]

end Case2Baecklund

/-! ### 5. Erratum 2: Printed Case 2 Darboux Matrix Counterexample on `Quaternion ℝ` -/

section Erratum2

/-- Literal printed Case 2 Darboux matrix with swapped diagonal entries in $\mathrm{B}^{(0)}$
(`Darboux-matrix-AY-2`). -/
def ayDarbouxB2Printed {R : Type*} [Ring R] (eps ptilde q lam : R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then q * ptilde + eps
    else if i = 0 ∧ j = 1 then -ptilde
    else if i = 1 ∧ j = 0 then -q
    else lam + 1

theorem ayDarbouxB2Printed_def {R : Type*} [Ring R] (eps ptilde q lam : R) :
    ayDarbouxB2Printed eps ptilde q lam =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then q * ptilde + eps else if i = 0 ∧ j = 1 then -ptilde
        else if i = 1 ∧ j = 0 then -q else lam + 1 := by rfl

@[simp] theorem ayDarbouxB2Printed_00 {R : Type*} [Ring R] (eps ptilde q lam : R) :
    ayDarbouxB2Printed eps ptilde q lam 0 0 = q * ptilde + eps := by rfl
@[simp] theorem ayDarbouxB2Printed_01 {R : Type*} [Ring R] (eps ptilde q lam : R) :
    ayDarbouxB2Printed eps ptilde q lam 0 1 = -ptilde := by rfl
@[simp] theorem ayDarbouxB2Printed_10 {R : Type*} [Ring R] (eps ptilde q lam : R) :
    ayDarbouxB2Printed eps ptilde q lam 1 0 = -q := by rfl
@[simp] theorem ayDarbouxB2Printed_11 {R : Type*} [Ring R] (eps ptilde q lam : R) :
    ayDarbouxB2Printed eps ptilde q lam 1 1 = lam + 1 := by rfl

/-- The quaternion unit $\mathbf{i} = (0, 1, 0, 0) \in \mathbb{H}$. -/
def quatI : Quaternion ℝ := ⟨0, 1, 0, 0⟩

/-- The quaternion unit $\mathbf{j} = (0, 0, 1, 0) \in \mathbb{H}$. -/
def quatJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩

theorem quatI_def : quatI = ⟨0, 1, 0, 0⟩ := by rfl
theorem quatJ_def : quatJ = ⟨0, 0, 1, 0⟩ := by rfl

/-- The quaternion units $\mathbf{i}$ and $\mathbf{j}$ do not commute in `Quaternion ℝ`. -/
theorem quatI_mul_quatJ_ne_quatJ_mul_quatI : quatI * quatJ ≠ quatJ * quatI := by
  intro h
  have hk := congrArg QuaternionAlgebra.imK h
  simp [quatI_def, quatJ_def] at hk
  linarith

/-- Quaternionic counterexample to the printed Case 2 Darboux matrix (`Darboux-matrix-AY-2`):
there exist central $c, \epsilon \in C(\mathbb{H})$ with $c \ne \epsilon$ and noncommuting,
nonzero quaternionic fields ($p q \ne q p$,
$p \tilde{q}_{\text{shift}} \ne \tilde{q}_{\text{shift}} p$, $q_{\text{shift}} \ne 0$,
$1 + \tilde{p} q_{\text{shift}} \ne 0$) satisfying `IsAYBaecklundStep2` and the repaired Darboux
intertwining equation for `ayDarbouxB2`, while `ayDarbouxB2Printed` fails the intertwining
equation at $\lambda = 0$. -/
theorem exists_quaternion_isAYBaecklundStep2_not_printedDarboux :
    ∃ c eps p q qShift ptilde ptildeShift qtildeShift : Quaternion ℝ,
      c ∈ Subring.center (Quaternion ℝ) ∧ eps ∈ Subring.center (Quaternion ℝ) ∧
        c ≠ eps ∧ qShift ≠ 0 ∧ 1 + ptilde * qShift ≠ 0 ∧
        p * q ≠ q * p ∧ p * qtildeShift ≠ qtildeShift * p ∧
        IsAYBaecklundStep2 c eps p q qShift ptilde ptildeShift qtildeShift ∧
        (∀ lam ∈ Subring.center (Quaternion ℝ),
          ayDarbouxB2 eps ptildeShift qShift lam * ayLaxMat p qShift c lam =
            ayLaxMat ptilde qtildeShift c lam * ayDarbouxB2 eps ptilde q lam) ∧
        ayDarbouxB2Printed eps ptildeShift qShift 0 * ayLaxMat p qShift c 0 ≠
          ayLaxMat ptilde qtildeShift c 0 * ayDarbouxB2Printed eps ptilde q 0 := by
  have h2eq : (2 : Quaternion ℝ) = ⟨2, 0, 0, 0⟩ := by
    rw [← one_add_one_eq_two]; ext <;> simp; norm_num
  have h2c : (2 : Quaternion ℝ) ∈ Subring.center (Quaternion ℝ) :=
    Subring.mem_center_iff.mpr fun _ ↦ by noncomm_ring
  have h0c : (0 : Quaternion ℝ) ∈ Subring.center (Quaternion ℝ) := Subring.zero_mem _
  have h2ne0 : (2 : Quaternion ℝ) ≠ 0 := fun h ↦ by
    have hr := congrArg QuaternionAlgebra.re h; rw [h2eq] at hr; simp at hr
  have hnj : -quatJ ≠ 0 := fun h ↦ by
    have hj := congrArg QuaternionAlgebra.imJ h; simp [quatJ_def] at hj
  have hv_eq : (1 : Quaternion ℝ) + quatJ * (-quatJ) = 2 := by
    rw [h2eq]; ext <;> simp [quatJ_def]; norm_num
  have hv : (1 : Quaternion ℝ) + quatJ * (-quatJ) ≠ 0 := by rw [hv_eq]; exact h2ne0
  have hpqt : quatI * (2 * quatJ) ≠ (2 * quatJ) * quatI := fun h ↦ by
    have hk := congrArg QuaternionAlgebra.imK h
    rw [h2eq] at hk; simp [quatI_def, quatJ_def] at hk; linarith
  have hstep : IsAYBaecklundStep2 (2 : Quaternion ℝ) 0 quatI quatJ (-quatJ) quatJ
      (quatI + quatJ) (2 * quatJ) := by
    rw [isAYBaecklundStep2_iff, hv_eq]
    refine ⟨by rw [sub_zero, mul_inv_cancel₀ h2ne0, one_mul], ?_⟩
    have hcomm : quatJ * (2 : Quaternion ℝ)⁻¹ = (2 : Quaternion ℝ)⁻¹ * quatJ := by
      calc quatJ * (2 : Quaternion ℝ)⁻¹
          = (2 : Quaternion ℝ)⁻¹ * (2 * quatJ) * (2 : Quaternion ℝ)⁻¹ := by
            rw [← mul_assoc, inv_mul_cancel₀ h2ne0, one_mul]
        _ = (2 : Quaternion ℝ)⁻¹ * (quatJ * 2) * (2 : Quaternion ℝ)⁻¹ := by
            rw [mem_center_comm h2c quatJ]
        _ = (2 : Quaternion ℝ)⁻¹ * quatJ := by
            rw [mul_assoc, mul_assoc, mul_inv_cancel₀ h2ne0, mul_one]
    rw [sub_zero, mul_neg, neg_mul, sub_neg_eq_add, mul_assoc, hcomm, ← mul_assoc,
      mul_inv_cancel₀ h2ne0, one_mul, two_mul]
  refine ⟨2, 0, quatI, quatJ, -quatJ, quatJ, quatI + quatJ, 2 * quatJ,
    h2c, h0c, h2ne0, hnj, hv, quatI_mul_quatJ_ne_quatJ_mul_quatI, hpqt, hstep,
    (ayDarbouxB2_intertwine_iff_isAYBaecklundStep2 h2c h0c hv).mpr hstep, ?_⟩
  intro h
  have h10 := congrArg QuaternionAlgebra.imJ (congrFun (congrFun h 1) 0)
  simp [mat2_mul_apply_10, h2eq, quatI_def, quatJ_def] at h10
  linarith

end Erratum2

end Papers.arxiv_2507_11670
