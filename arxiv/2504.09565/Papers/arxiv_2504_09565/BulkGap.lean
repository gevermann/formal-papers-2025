module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borui Miao, Yi Zhu, "Zero-energy Edge
   States of Tight-Binding Models for Generalized Honeycomb-Structured Materials",
   arXiv:2504.09565 (v2), https://arxiv.org/abs/2504.09565. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.Matrix.EuclideanLin
public import Papers.arxiv_2504_09565.Lattice

import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Bulk Tight-Binding Hamiltonian and Spectral Gap

Floquet–Bloch bulk operator $\widehat{H}_{\mathrm{bulk}}(\mathbf{k})$ on the generalized
honeycomb Brillouin zone $Y^*$, uniform Hilbert-space sum-of-squares coercivity for commuting
unitary $3 \times 3$ blocks ($w_1 w_2 w_3 = 1$), chiral symmetry $\widehat{V}$, and Appendix A
Proposition 1 (spectral gap $|\varepsilon|$ across $Y^*$ and exact $\Gamma$-point eigenvalues)
in Borui Miao and Yi Zhu, *Zero-energy Edge States of Tight-Binding Models for Generalized
Honeycomb-Structured Materials* (`arXiv:2504.09565v2`,
`Manuscript_rev2.tex`, Appendix A).

## Main declarations

* `Papers.«arxiv-2504.09565».commuting_unitary_block_sos`,
  `Papers.«arxiv-2504.09565».commuting_unitary_block_norm_sq_ge`: exact three-term sum-of-squares
  identity and $|\varepsilon|^2$ lower bound in an arbitrary complex Hilbert space.
* `Papers.«arxiv-2504.09565».kAlpha`, `Papers.«arxiv-2504.09565».kBeta`,
  `Papers.«arxiv-2504.09565».brillouinZone`, `Papers.«arxiv-2504.09565».bulkOffDiag`,
  `Papers.«arxiv-2504.09565».bulkMatrix`, `Papers.«arxiv-2504.09565».bulkOp`,
  `Papers.«arxiv-2504.09565».siteChiralV`, `Papers.«arxiv-2504.09565».bulkEigenvaluesAsc`:
  dual basis, Brillouin zone, Hermitian bulk Bloch operator, chiral symmetry, and ascending
  eigenvalues.
* `Papers.«arxiv-2504.09565».bulkEigenvaluesAsc_le_neg_abs`,
  `Papers.«arxiv-2504.09565».abs_le_bulkEigenvaluesAsc`,
  `Papers.«arxiv-2504.09565».bulkEigenvaluesAsc_zero_eq`: Appendix A Proposition 1 (spectral gap
  and exact $\mathbf{k} = 0$ eigenvalues).
* `Papers.«arxiv-2504.09565».gammaVec0`, `Papers.«arxiv-2504.09565».gammaVecD`,
  `Papers.«arxiv-2504.09565».gammaVecP`: normalized $\Gamma$-point eigenmodes.

## Source correspondence

Corresponds to `Manuscript_rev2.tex`, Appendix A
(`\label{apsec:bulk}`):
- Lines 1718–1730: `kAlpha`, `kBeta`, `brillouinZone`, `bulkOffDiag`, `bulkMatrix`, `bulkOp`.
- Lines 1732–1737 (`\label{approp:bulk_gap}`): `bulkEigenvaluesAsc_le_neg_abs`,
  `abs_le_bulkEigenvaluesAsc`, `bulkEigenvaluesAsc_zero_eq`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Topology Matrix
open scoped InnerProduct InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2504_09565

/-! ### 1. General Hilbert-space SOS identity for $3 \times 3$ commuting unitary blocks -/

section BlockSOS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma norm_sq_add_two (u v : H) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * RCLike.re ⟪u, v⟫_ℂ := by
  rw [norm_add_sq (𝕜 := ℂ) u v]
  ring

private lemma norm_sq_add_three (u v w : H) :
    ‖u + v + w‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 +
        2 * RCLike.re ⟪u, v⟫_ℂ + 2 * RCLike.re ⟪u, w⟫_ℂ + 2 * RCLike.re ⟪v, w⟫_ℂ := by
  rw [norm_sq_add_two (u + v) w, norm_sq_add_two u v, inner_add_left, map_add]
  ring

private lemma norm_sq_real_smul_add (r s : ℝ) (u v : H) :
    ‖(r : ℂ) • u + (s : ℂ) • v‖ ^ 2 =
      r ^ 2 * ‖u‖ ^ 2 + s ^ 2 * ‖v‖ ^ 2 + 2 * r * s * RCLike.re ⟪u, v⟫_ℂ := by
  have h1 : RCLike.re ⟪(r : ℂ) • u, (s : ℂ) • v⟫_ℂ = r * s * RCLike.re ⟪u, v⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
    exact Complex.re_ofReal_mul (r * s) ⟪u, v⟫_ℂ
  rw [norm_sq_add_two, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, h1]
  ring

private lemma re_inner_symm (x y : H) : RCLike.re ⟪x, y⟫_ℂ = RCLike.re ⟪y, x⟫_ℂ := by
  rw [← inner_conj_symm y x]
  exact Complex.conj_re _

private lemma re_inner_symm_unitary (w : H ≃ₗᵢ[ℂ] H) (x y : H) :
    RCLike.re ⟪x, w.symm y⟫_ℂ = RCLike.re ⟪y, w x⟫_ℂ := by
  rw [← w.inner_map_map x (w.symm y), w.apply_symm_apply, re_inner_symm]

/-- **Three-term commuting unitary block SOS identity** on an arbitrary complex inner-product
space `H`. For commuting linear isometries `w₁ w₂ w₃ : H ≃ₗᵢ[ℂ] H` with `w₁ * w₂ * w₃ = 1`
and scalars `b, ε : ℝ`, the norm squared of `((b • (v₁ + v₂) + (b + ε) • w₁ v₃), ...)`
equals `ε^2 (‖v₁‖^2 + ‖v₂‖^2 + ‖v₃‖^2)` plus an explicit positive combination of three
norm squares whenever `0 ≤ b` and `0 ≤ b + ε`. -/
theorem commuting_unitary_block_sos (w₁ w₂ w₃ : H ≃ₗᵢ[ℂ] H)
    (h12 : ∀ x, w₁ (w₂ x) = w₂ (w₁ x)) (h13 : ∀ x, w₁ (w₃ x) = w₃ (w₁ x))
    (h23 : ∀ x, w₂ (w₃ x) = w₃ (w₂ x)) (hprod : ∀ x, w₁ (w₂ (w₃ x)) = x)
    (b ε : ℝ) (v₁ v₂ v₃ : H) :
    ‖(b : ℂ) • (v₁ + v₂) + ((b + ε : ℝ) : ℂ) • w₁ v₃‖ ^ 2 +
        ‖(b : ℂ) • (v₁ + v₃) + ((b + ε : ℝ) : ℂ) • w₂ v₂‖ ^ 2 +
        ‖(b : ℂ) • (v₂ + v₃) + ((b + ε : ℝ) : ℂ) • w₃ v₁‖ ^ 2 =
      ε ^ 2 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + ‖v₃‖ ^ 2) +
        b * (b + ε) *
          (‖v₁ + w₂ v₂ + w₃.symm v₃‖ ^ 2 + ‖v₁ + w₃.symm v₂ + w₁ v₃‖ ^ 2) +
        b ^ 2 * ‖v₁ + v₂ + v₃‖ ^ 2 := by
  have hw21 : w₂ (w₁ v₃) = w₃.symm v₃ := by
    apply w₃.injective
    calc w₃ (w₂ (w₁ v₃)) = w₂ (w₃ (w₁ v₃)) := (h23 _).symm
      _ = w₂ (w₁ (w₃ v₃)) := by rw [← h13]
      _ = w₁ (w₂ (w₃ v₃)) := (h12 _).symm
      _ = w₃ (w₃.symm v₃) := by rw [hprod, w₃.apply_symm_apply]
  have hw31 : w₃ (w₁ v₃) = w₂.symm v₃ := by
    apply w₂.injective
    calc w₂ (w₃ (w₁ v₃)) = w₂ (w₁ (w₃ v₃)) := by rw [h13]
      _ = w₁ (w₂ (w₃ v₃)) := (h12 _).symm
      _ = w₂ (w₂.symm v₃) := by rw [hprod, w₂.apply_symm_apply]
  have hw23_inner : ⟪w₂ v₂, w₃.symm v₃⟫_ℂ = ⟪v₂, w₁ v₃⟫_ℂ := by
    rw [← hw21]
    exact w₂.inner_map_map v₂ (w₁ v₃)
  have hw31_inner : RCLike.re ⟪w₃.symm v₂, w₁ v₃⟫_ℂ = RCLike.re ⟪v₃, w₂ v₂⟫_ℂ := by
    calc RCLike.re ⟪w₃.symm v₂, w₁ v₃⟫_ℂ
        = RCLike.re ⟪v₂, w₃ (w₁ v₃)⟫_ℂ := by
          rw [← w₃.inner_map_map (w₃.symm v₂) (w₁ v₃), w₃.apply_symm_apply]
      _ = RCLike.re ⟪v₂, w₂.symm v₃⟫_ℂ := by rw [hw31]
      _ = RCLike.re ⟪v₃, w₂ v₂⟫_ℂ := re_inner_symm_unitary w₂ v₂ v₃
  have hn1 : ‖w₁ v₃‖ ^ 2 = ‖v₃‖ ^ 2 := by rw [w₁.norm_map]
  have hn2 : ‖w₂ v₂‖ ^ 2 = ‖v₂‖ ^ 2 := by rw [w₂.norm_map]
  have hn3 : ‖w₃ v₁‖ ^ 2 = ‖v₁‖ ^ 2 := by rw [w₃.norm_map]
  have hn4 : ‖w₃.symm v₃‖ ^ 2 = ‖v₃‖ ^ 2 := by rw [w₃.symm.norm_map]
  have hn5 : ‖w₃.symm v₂‖ ^ 2 = ‖v₂‖ ^ 2 := by rw [w₃.symm.norm_map]
  rw [norm_sq_real_smul_add, norm_sq_real_smul_add, norm_sq_real_smul_add]
  rw [norm_sq_add_two v₁ v₂, norm_sq_add_two v₁ v₃, norm_sq_add_two v₂ v₃]
  rw [norm_sq_add_three v₁ (w₂ v₂) (w₃.symm v₃), norm_sq_add_three v₁ (w₃.symm v₂) (w₁ v₃),
    norm_sq_add_three v₁ v₂ v₃]
  rw [hn1, hn2, hn3, hn4, hn5]
  rw [inner_add_left, inner_add_left, inner_add_left, map_add, map_add, map_add]
  rw [hw23_inner, hw31_inner, re_inner_symm_unitary w₃ v₁ v₃, re_inner_symm_unitary w₃ v₁ v₂]
  ring

/-- Coercive $|\varepsilon|^2$ lower bound from `commuting_unitary_block_sos` whenever `0 ≤ b`
and `0 ≤ b + ε`. -/
theorem commuting_unitary_block_norm_sq_ge (w₁ w₂ w₃ : H ≃ₗᵢ[ℂ] H)
    (h12 : ∀ x, w₁ (w₂ x) = w₂ (w₁ x)) (h13 : ∀ x, w₁ (w₃ x) = w₃ (w₁ x))
    (h23 : ∀ x, w₂ (w₃ x) = w₃ (w₂ x)) (hprod : ∀ x, w₁ (w₂ (w₃ x)) = x)
    {b ε : ℝ} (hb : 0 ≤ b) (hbe : 0 ≤ b + ε) (v₁ v₂ v₃ : H) :
    ε ^ 2 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + ‖v₃‖ ^ 2) ≤
      ‖(b : ℂ) • (v₁ + v₂) + ((b + ε : ℝ) : ℂ) • w₁ v₃‖ ^ 2 +
        ‖(b : ℂ) • (v₁ + v₃) + ((b + ε : ℝ) : ℂ) • w₂ v₂‖ ^ 2 +
        ‖(b : ℂ) • (v₂ + v₃) + ((b + ε : ℝ) : ℂ) • w₃ v₁‖ ^ 2 := by
  rw [commuting_unitary_block_sos w₁ w₂ w₃ h12 h13 h23 hprod]
  have h1 : 0 ≤ b * (b + ε) *
      (‖v₁ + w₂ v₂ + w₃.symm v₃‖ ^ 2 + ‖v₁ + w₃.symm v₂ + w₁ v₃‖ ^ 2) := by positivity
  have h2 : 0 ≤ b ^ 2 * ‖v₁ + v₂ + v₃‖ ^ 2 := by positivity
  linarith

end BlockSOS

/-! ### 2. Dual basis, Brillouin zone $Y^*$, and bulk Bloch Hamiltonian (Appendix A) -/

/-- Dual lattice vector $\mathring{\mathbf{k}}_\alpha = \frac{2\pi}{\sqrt{3}}(1, -\sqrt{3})^T$. -/
def kAlpha : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * Real.pi / Real.sqrt 3, -2 * Real.pi]

/-- Dual lattice vector $\mathring{\mathbf{k}}_\beta = \frac{2\pi}{\sqrt{3}}(1, \sqrt{3})^T$. -/
def kBeta : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * Real.pi / Real.sqrt 3, 2 * Real.pi]

/-- Unfolded definition of the dual lattice vector `kAlpha`. -/
theorem kAlpha_def : kAlpha = !₂[2 * Real.pi / Real.sqrt 3, -2 * Real.pi] := by
  rw [kAlpha]

/-- Unfolded definition of the dual lattice vector `kBeta`. -/
theorem kBeta_def : kBeta = !₂[2 * Real.pi / Real.sqrt 3, 2 * Real.pi] := by
  rw [kBeta]

/-- First coordinate of the dual basis vector `kAlpha`. -/
@[simp]
theorem kAlpha_zero : kAlpha 0 = 2 * Real.pi / Real.sqrt 3 := by
  rw [kAlpha_def]; rfl

/-- Second coordinate of the dual basis vector `kAlpha`. -/
@[simp]
theorem kAlpha_one : kAlpha 1 = -2 * Real.pi := by
  rw [kAlpha_def]; rfl

/-- First coordinate of the dual basis vector `kBeta`. -/
@[simp]
theorem kBeta_zero : kBeta 0 = 2 * Real.pi / Real.sqrt 3 := by
  rw [kBeta_def]; rfl

/-- Second coordinate of the dual basis vector `kBeta`. -/
@[simp]
theorem kBeta_one : kBeta 1 = 2 * Real.pi := by
  rw [kBeta_def]; rfl

/-- Biorthogonality relation $\mathring{\mathbf{k}}_\alpha \cdot \mathring{\mathbf{v}}_\alpha =
2\pi$ (`L1719`). -/
theorem inner_kAlpha_vAlpha : ⟪kAlpha, vAlpha⟫_ℝ = 2 * Real.pi := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, kAlpha_zero, kAlpha_one, vAlpha_zero, vAlpha_one]
  have hsq : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hsq]
  ring

/-- Biorthogonality relation $\mathring{\mathbf{k}}_\alpha \cdot \mathring{\mathbf{v}}_\beta = 0$
(`L1719`). -/
theorem inner_kAlpha_vBeta : ⟪kAlpha, vBeta⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, kAlpha_zero, kAlpha_one, vBeta_zero, vBeta_one]
  have hsq : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hsq]
  ring

/-- Biorthogonality relation $\mathring{\mathbf{k}}_\beta \cdot \mathring{\mathbf{v}}_\alpha = 0$
(`L1719`). -/
theorem inner_kBeta_vAlpha : ⟪kBeta, vAlpha⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, kBeta_zero, kBeta_one, vAlpha_zero, vAlpha_one]
  have hsq : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hsq]
  ring

/-- Biorthogonality relation $\mathring{\mathbf{k}}_\beta \cdot \mathring{\mathbf{v}}_\beta =
2\pi$ (`L1719`). -/
theorem inner_kBeta_vBeta : ⟪kBeta, vBeta⟫_ℝ = 2 * Real.pi := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, kBeta_zero, kBeta_one, vBeta_zero, vBeta_one]
  have hsq : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hsq]
  ring

/-- The fundamental Brillouin zone $Y^* = \{s \mathring{\mathbf{k}}_\alpha +
t \mathring{\mathbf{k}}_\beta : s, t \in [0, 1)\}$ (`L1718`). -/
def brillouinZone : Set (EuclideanSpace ℝ (Fin 2)) :=
  {k | ∃ s ∈ Set.Ico (0 : ℝ) 1, ∃ t ∈ Set.Ico (0 : ℝ) 1, k = s • kAlpha + t • kBeta}

/-- Unfolded membership description of the Brillouin zone `brillouinZone`. -/
theorem brillouinZone_def :
    brillouinZone =
      {k | ∃ s ∈ Set.Ico (0 : ℝ) 1, ∃ t ∈ Set.Ico (0 : ℝ) 1, k = s • kAlpha + t • kBeta} := by
  rw [brillouinZone]

/-- The $\Gamma$-point $\mathbf{k} = 0$ lies in the Brillouin zone `brillouinZone`. -/
theorem zero_mem_brillouinZone : (0 : EuclideanSpace ℝ (Fin 2)) ∈ brillouinZone := by
  rw [brillouinZone_def]
  exact ⟨0, Set.left_mem_Ico.mpr zero_lt_one, 0, Set.left_mem_Ico.mpr zero_lt_one, by simp⟩

/-- Off-diagonal $3 \times 3$ Bloch matrix $M(\mathbf{k}) = M_{b,\varepsilon}(\mathbf{k})$
such that $\widehat{H}_{\mathrm{bulk}}(\mathbf{k}) = \begin{pmatrix} 0 & M(\mathbf{k}) \\
M(\mathbf{k})^H & 0 \end{pmatrix}$. -/
def bulkOffDiag (b ε : ℝ) (k : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℂ :=
  let t : ℂ := -((b + ε : ℝ) : ℂ)
  let bC : ℂ := -(b : ℂ)
  let θ₁ : ℂ := (⟪k, vAlpha⟫_ℝ : ℂ)
  let θ₂ : ℂ := (⟪k, vBeta⟫_ℝ : ℂ)
  Matrix.of fun
    | 0, 0 => bC
    | 0, 1 => bC
    | 0, 2 => t * Complex.exp (-Complex.I * θ₁)
    | 1, 0 => bC
    | 1, 1 => t * Complex.exp (Complex.I * (θ₁ - θ₂))
    | 1, 2 => bC
    | 2, 0 => t * Complex.exp (Complex.I * θ₂)
    | 2, 1 => bC
    | 2, 2 => bC

/-- Entrywise formula for the $3 \times 3$ off-diagonal Bloch matrix `bulkOffDiag`. -/
theorem bulkOffDiag_apply (b ε : ℝ) (k : EuclideanSpace ℝ (Fin 2)) (i j : Fin 3) :
    bulkOffDiag b ε k i j =
      let t : ℂ := -((b + ε : ℝ) : ℂ)
      let bC : ℂ := -(b : ℂ)
      let θ₁ : ℂ := (⟪k, vAlpha⟫_ℝ : ℂ)
      let θ₂ : ℂ := (⟪k, vBeta⟫_ℝ : ℂ)
      match i, j with
      | 0, 0 => bC
      | 0, 1 => bC
      | 0, 2 => t * Complex.exp (-Complex.I * θ₁)
      | 1, 0 => bC
      | 1, 1 => t * Complex.exp (Complex.I * (θ₁ - θ₂))
      | 1, 2 => bC
      | 2, 0 => t * Complex.exp (Complex.I * θ₂)
      | 2, 1 => bC
      | 2, 2 => bC := by
  rw [bulkOffDiag]
  fin_cases i <;> fin_cases j <;> rfl

/-- $6 \times 6$ Hermitian Bloch matrix of $\widehat{H}_{\mathrm{bulk}}(\mathbf{k})$
(`L1721–1730`). -/
def bulkMatrix (b ε : ℝ) (k : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 6) (Fin 6) ℂ :=
  let M := bulkOffDiag b ε k
  Matrix.of fun i j ↦
    if hi : i.1 < 3 then
      if hj : j.1 < 3 then 0 else M ⟨i.1, hi⟩ ⟨j.1 - 3, by omega⟩
    else
      if hj : j.1 < 3 then Mᴴ ⟨i.1 - 3, by omega⟩ ⟨j.1, hj⟩ else 0

/-- Unfolded block definition of the $6 \times 6$ Bloch matrix `bulkMatrix`. -/
theorem bulkMatrix_def (b ε : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    bulkMatrix b ε k =
      let M := bulkOffDiag b ε k
      Matrix.of fun i j ↦
        if hi : i.1 < 3 then
          if hj : j.1 < 3 then 0 else M ⟨i.1, hi⟩ ⟨j.1 - 3, by omega⟩
        else
          if hj : j.1 < 3 then Mᴴ ⟨i.1 - 3, by omega⟩ ⟨j.1, hj⟩ else 0 := by
  rw [bulkMatrix]

/-- Hermiticity of the $6 \times 6$ Bloch matrix `bulkMatrix b ε k`. -/
theorem isHermitian_bulkMatrix (b ε : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    (bulkMatrix b ε k).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, bulkMatrix_def, Matrix.of_apply]
  by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceDIte, star_star]
  · simp only [hi, hj, ↓reduceDIte]
  · simp [hi, hj]

/-- Bulk Bloch Hamiltonian $\widehat{H}_{\mathrm{bulk}}(\mathbf{k}) : \mathbb{C}^6 \to
\mathbb{C}^6$ (`L1720–1730`). -/
def bulkOp (b ε : ℝ) (k : EuclideanSpace ℝ (Fin 2)) : SiteVec →L[ℂ] SiteVec :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (bulkMatrix b ε k)

/-- Unfolded definition of the bulk Bloch operator `bulkOp`. -/
theorem bulkOp_def (b ε : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    bulkOp b ε k = Matrix.toEuclideanCLM (𝕜 := ℂ) (bulkMatrix b ε k) := by
  rw [bulkOp]

/-- Self-adjointness of the bulk Bloch operator `bulkOp b ε k` on `SiteVec`. -/
theorem isSelfAdjoint_bulkOp (b ε : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    IsSelfAdjoint (bulkOp b ε k) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', bulkOp_def, Matrix.adjoint_toEuclideanCLM,
    (isHermitian_bulkMatrix b ε k).eq]

private lemma star_cexp_I_mul_real (θ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [← Complex.exp_conj]
  simp

private lemma star_cexp_neg_I_mul_real (θ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (-(Complex.I * (θ : ℂ)))) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [← Complex.exp_conj]
  simp

/-- Coordinatewise action of the bulk Bloch Hamiltonian $\widehat{H}_{\mathrm{bulk}}(\mathbf{k})$
(`L1721–1730`). -/
theorem bulkOp_apply (b ε : ℝ) (k : EuclideanSpace ℝ (Fin 2)) (ν : SiteVec) :
    (bulkOp b ε k ν 0 = -(b : ℂ) * ν 3 - (b : ℂ) * ν 4 -
      ((b + ε : ℝ) : ℂ) * Complex.exp (-Complex.I * (⟪k, vAlpha⟫_ℝ : ℂ)) * ν 5) ∧
    (bulkOp b ε k ν 1 = -(b : ℂ) * ν 3 -
      ((b + ε : ℝ) : ℂ) * Complex.exp (Complex.I * ((⟪k, vAlpha⟫_ℝ : ℂ) -
        (⟪k, vBeta⟫_ℝ : ℂ))) * ν 4 - (b : ℂ) * ν 5) ∧
    (bulkOp b ε k ν 2 = -((b + ε : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪k, vBeta⟫_ℝ : ℂ)) * ν 3 -
      (b : ℂ) * ν 4 - (b : ℂ) * ν 5) ∧
    (bulkOp b ε k ν 3 = -(b : ℂ) * ν 0 - (b : ℂ) * ν 1 -
      ((b + ε : ℝ) : ℂ) * Complex.exp (-Complex.I * (⟪k, vBeta⟫_ℝ : ℂ)) * ν 2) ∧
    (bulkOp b ε k ν 4 = -(b : ℂ) * ν 0 -
      ((b + ε : ℝ) : ℂ) * Complex.exp (-Complex.I * ((⟪k, vAlpha⟫_ℝ : ℂ) -
        (⟪k, vBeta⟫_ℝ : ℂ))) * ν 1 - (b : ℂ) * ν 2) ∧
    (bulkOp b ε k ν 5 = -((b + ε : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪k, vAlpha⟫_ℝ : ℂ)) * ν 0 -
      (b : ℂ) * ν 1 - (b : ℂ) * ν 2) := by
  have hstarDiff :
      (starRingEnd ℂ) (Complex.exp (Complex.I * ((⟪k, vAlpha⟫_ℝ : ℂ) -
          (⟪k, vBeta⟫_ℝ : ℂ)))) =
        Complex.exp (-Complex.I * ((⟪k, vAlpha⟫_ℝ : ℂ) - (⟪k, vBeta⟫_ℝ : ℂ))) := by
    rw [← Complex.exp_conj]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bulkOp_def, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_six]
    simp [bulkMatrix_def, bulkOffDiag_apply]
    ring
  · rw [bulkOp_def, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_six]
    simp [bulkMatrix_def, bulkOffDiag_apply]
    ring
  · rw [bulkOp_def, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_six]
    simp [bulkMatrix_def, bulkOffDiag_apply]
    ring
  · rw [bulkOp_def, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_six]
    simp [bulkMatrix_def, bulkOffDiag_apply, star_cexp_I_mul_real]
    ring
  · rw [bulkOp_def, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_six]
    simp [bulkMatrix_def, bulkOffDiag_apply, hstarDiff]
    ring
  · rw [bulkOp_def, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_six]
    simp [bulkMatrix_def, bulkOffDiag_apply, star_cexp_neg_I_mul_real]
    ring

/-- Coordinatewise action of $\widehat{H}_{\mathrm{bulk}}(0)$ at the $\Gamma$-point. -/
theorem bulkOp_zero_apply (b ε : ℝ) (ν : SiteVec) :
    (bulkOp b ε 0 ν 0 = -(b : ℂ) * ν 3 - (b : ℂ) * ν 4 - ((b + ε : ℝ) : ℂ) * ν 5) ∧
    (bulkOp b ε 0 ν 1 = -(b : ℂ) * ν 3 - ((b + ε : ℝ) : ℂ) * ν 4 - (b : ℂ) * ν 5) ∧
    (bulkOp b ε 0 ν 2 = -((b + ε : ℝ) : ℂ) * ν 3 - (b : ℂ) * ν 4 - (b : ℂ) * ν 5) ∧
    (bulkOp b ε 0 ν 3 = -(b : ℂ) * ν 0 - (b : ℂ) * ν 1 - ((b + ε : ℝ) : ℂ) * ν 2) ∧
    (bulkOp b ε 0 ν 4 = -(b : ℂ) * ν 0 - ((b + ε : ℝ) : ℂ) * ν 1 - (b : ℂ) * ν 2) ∧
    (bulkOp b ε 0 ν 5 = -((b + ε : ℝ) : ℂ) * ν 0 - (b : ℂ) * ν 1 - (b : ℂ) * ν 2) := by
  have ha := bulkOp_apply b ε 0 ν
  have h0 : (⟪(0 : EuclideanSpace ℝ (Fin 2)), vAlpha⟫_ℝ : ℂ) = 0 := by simp
  have h1 : (⟪(0 : EuclideanSpace ℝ (Fin 2)), vBeta⟫_ℝ : ℂ) = 0 := by simp
  simpa only [h0, h1, sub_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] using ha

/-- Chiral sublattice symmetry $\widehat{V} = \mathrm{diag}(I_3, -I_3)$ on `SiteVec`. -/
def siteChiralV : SiteVec ≃ₗ[ℂ] SiteVec where
  toFun v := WithLp.toLp 2 (fun j : Fin 6 ↦ if j.1 < 3 then v j else -v j)
  invFun v := WithLp.toLp 2 (fun j : Fin 6 ↦ if j.1 < 3 then v j else -v j)
  left_inv v := by ext j; dsimp; split_ifs <;> simp
  right_inv v := by ext j; dsimp; split_ifs <;> simp
  map_add' u v := by ext j; dsimp; split_ifs <;> simp; ring
  map_smul' c u := by ext j; dsimp; split_ifs <;> simp

/-- Componentwise evaluation of `siteChiralV`. -/
@[simp]
theorem siteChiralV_apply (v : SiteVec) (j : Fin 6) :
    siteChiralV v j = if j.1 < 3 then v j else -v j := by
  rw [siteChiralV]; rfl

private lemma siteChiralV_lt {v : SiteVec} {j : Fin 6} (hj : j.1 < 3) :
    siteChiralV v j = v j := by
  rw [siteChiralV_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hj h

private lemma siteChiralV_ge {v : SiteVec} {j : Fin 6} (hj : ¬j.1 < 3) :
    siteChiralV v j = -v j := by
  rw [siteChiralV_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hj

/-- Chiral anticommutation $\widehat{H}_{\mathrm{bulk}}(\mathbf{k})\widehat{V} +
\widehat{V}\widehat{H}_{\mathrm{bulk}}(\mathbf{k}) = 0$. -/
theorem bulkOp_anticommute_siteChiralV (b ε : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    (bulkOp b ε k).toLinearMap * siteChiralV.toLinearMap +
      siteChiralV.toLinearMap * (bulkOp b ε k).toLinearMap = 0 := by
  ext x j
  change bulkOp b ε k (siteChiralV x) j + siteChiralV (bulkOp b ε k x) j = 0
  have ha := bulkOp_apply b ε k (siteChiralV x)
  have hb := bulkOp_apply b ε k x
  have hs0 : siteChiralV x 0 = x 0 := siteChiralV_lt (by decide)
  have hs1 : siteChiralV x 1 = x 1 := siteChiralV_lt (by decide)
  have hs2 : siteChiralV x 2 = x 2 := siteChiralV_lt (by decide)
  have hs3 : siteChiralV x 3 = -x 3 := siteChiralV_ge (by decide)
  have hs4 : siteChiralV x 4 = -x 4 := siteChiralV_ge (by decide)
  have hs5 : siteChiralV x 5 = -x 5 := siteChiralV_ge (by decide)
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [siteChiralV_lt (by decide), ha.1, hb.1, hs3, hs4, hs5]; ring
  · rw [siteChiralV_lt (by decide), ha.2.1, hb.2.1, hs3, hs4, hs5]; ring
  · rw [siteChiralV_lt (by decide), ha.2.2.1, hb.2.2.1, hs3, hs4, hs5]; ring
  · rw [siteChiralV_ge (by decide), ha.2.2.2.1, hb.2.2.2.1, hs0, hs1, hs2]; ring
  · rw [siteChiralV_ge (by decide), ha.2.2.2.2.1, hb.2.2.2.2.1, hs0, hs1, hs2]; ring
  · rw [siteChiralV_ge (by decide), ha.2.2.2.2.2, hb.2.2.2.2.2, hs0, hs1, hs2]; ring

/-! ### 3. Ascending eigenvalues and Appendix A Proposition 1 -/

/-- Six real eigenvalues $\lambda_1(\mathbf{k}) \le \dots \le \lambda_6(\mathbf{k})$ of
$\widehat{H}_{\mathrm{bulk}}(\mathbf{k})$ in ascending order (`L1733`). -/
def bulkEigenvaluesAsc (b ε : ℝ) (k : EuclideanSpace ℝ (Fin 2)) (j : Fin 6) : ℝ :=
  (isHermitian_bulkMatrix b ε k).eigenvalues₀ (j.rev.cast (by simp))

/-- Unfolded definition of the ascending bulk eigenvalues `bulkEigenvaluesAsc`. -/
theorem bulkEigenvaluesAsc_def (b ε : ℝ) (k : EuclideanSpace ℝ (Fin 2)) (j : Fin 6) :
    bulkEigenvaluesAsc b ε k j =
      (isHermitian_bulkMatrix b ε k).eigenvalues₀ (j.rev.cast (by simp)) := by
  rw [bulkEigenvaluesAsc]

/-- Monotonicity of `bulkEigenvaluesAsc b ε k` in the band index `j : Fin 6`. -/
theorem bulkEigenvaluesAsc_monotone (b ε : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    Monotone (bulkEigenvaluesAsc b ε k) := by
  intro i j hij
  rw [bulkEigenvaluesAsc_def, bulkEigenvaluesAsc_def]
  exact (isHermitian_bulkMatrix b ε k).eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Symmetry of the linear map underlying `bulkOp b ε k`. -/
theorem bulkOp_isSymmetric (b ε : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    (bulkOp b ε k).toLinearMap.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_bulkMatrix b ε k)

/-- Agreement between `bulkEigenvaluesAsc` and operator-level `IsSymmetric.eigenvalues`. -/
theorem bulkEigenvaluesAsc_eq_operator (b ε : ℝ) (k : EuclideanSpace ℝ (Fin 2))
    (j : Fin 6) :
    bulkEigenvaluesAsc b ε k j =
      (bulkOp_isSymmetric b ε k).eigenvalues (finrank_euclideanSpace (ι := Fin 6)) j.rev := by
  rw [bulkEigenvaluesAsc_def]
  rfl

/-- Chiral spectral reflection symmetry $\lambda_{5 - j}(\mathbf{k}) = -\lambda_j(\mathbf{k})$. -/
theorem bulkEigenvaluesAsc_rev_eq_neg (b ε : ℝ) (k : EuclideanSpace ℝ (Fin 2)) (j : Fin 6) :
    bulkEigenvaluesAsc b ε k j.rev = -bulkEigenvaluesAsc b ε k j := by
  rw [bulkEigenvaluesAsc_eq_operator, bulkEigenvaluesAsc_eq_operator]
  exact (bulkOp_isSymmetric b ε k).eigenvalues_rev_of_anticommute
    (finrank_euclideanSpace (ι := Fin 6)) siteChiralV
    (bulkOp_anticommute_siteChiralV b ε k) j.rev

private def phaseUnitary (z : ℂ) (hz : ‖z‖ = 1) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun u := z * u
  invFun u := star z * u
  left_inv u := by
    have hmul : star z * z = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
        Complex.ofReal_one]
    change star z * (z * u) = u
    rw [← mul_assoc, hmul, one_mul]
  right_inv u := by
    have hmul : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
        Complex.ofReal_one]
    change z * (star z * u) = u
    rw [← mul_assoc, hmul, one_mul]
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := by simp [mul_left_comm]
  norm_map' u := by simp [hz]

private lemma unitary_symm_comm {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b : H ≃ₗᵢ[ℂ] H) (hab : ∀ x, a (b x) = b (a x)) (x : H) :
    a.symm (b.symm x) = b.symm (a.symm x) := by
  apply b.injective; apply a.injective
  calc a (b (a.symm (b.symm x))) = b (a (a.symm (b.symm x))) := hab _
    _ = b (b.symm x) := by rw [a.apply_symm_apply]
    _ = x := b.apply_symm_apply x
    _ = a (a.symm x) := (a.apply_symm_apply x).symm
    _ = a (b (b.symm (a.symm x))) := by rw [b.apply_symm_apply]

/-- Coercive bulk spectral lower bound $\varepsilon^2 \|\nu\|^2 \le
\|\widehat{H}_{\mathrm{bulk}}(\mathbf{k})\nu\|^2$. -/
theorem bulkOp_norm_sq_ge (b ε : ℝ) (hb : 0 ≤ b) (hbe : 0 ≤ b + ε)
    (k : EuclideanSpace ℝ (Fin 2)) (ν : SiteVec) :
    ε ^ 2 * ‖ν‖ ^ 2 ≤ ‖bulkOp b ε k ν‖ ^ 2 := by
  let θ₁ : ℝ := ⟪k, vAlpha⟫_ℝ
  let θ₂ : ℝ := ⟪k, vBeta⟫_ℝ
  let z₁ : ℂ := Complex.exp (-Complex.I * θ₁)
  let z₂ : ℂ := Complex.exp (Complex.I * (θ₁ - θ₂))
  let z₃ : ℂ := Complex.exp (Complex.I * θ₂)
  have hz₁ : ‖z₁‖ = 1 := by
    simpa [z₁, neg_mul, mul_comm] using Complex.norm_exp_ofReal_mul_I (-θ₁)
  have hz₂ : ‖z₂‖ = 1 := by
    simpa [z₂, mul_comm] using Complex.norm_exp_ofReal_mul_I (θ₁ - θ₂)
  have hz₃ : ‖z₃‖ = 1 := by
    simp [z₃]
  let w₁ := phaseUnitary z₁ hz₁
  let w₂ := phaseUnitary z₂ hz₂
  let w₃ := phaseUnitary z₃ hz₃
  have hprod : ∀ x : ℂ, w₁ (w₂ (w₃ x)) = x := fun x ↦ by
    have hzprod : z₁ * (z₂ * z₃) = 1 := by
      simp only [z₁, z₂, z₃, ← Complex.exp_add]
      convert Complex.exp_zero using 2
      ring
    change z₁ * (z₂ * (z₃ * x)) = x
    rw [← mul_assoc z₂ z₃ x, ← mul_assoc z₁ (z₂ * z₃) x, hzprod, one_mul]
  have h12 : ∀ x : ℂ, w₁ (w₂ x) = w₂ (w₁ x) := fun x ↦ by
    change z₁ * (z₂ * x) = z₂ * (z₁ * x); ring
  have h13 : ∀ x : ℂ, w₁ (w₃ x) = w₃ (w₁ x) := fun x ↦ by
    change z₁ * (z₃ * x) = z₃ * (z₁ * x); ring
  have h23 : ∀ x : ℂ, w₂ (w₃ x) = w₃ (w₂ x) := fun x ↦ by
    change z₂ * (z₃ * x) = z₃ * (z₂ * x); ring
  have hupper := commuting_unitary_block_norm_sq_ge w₁ w₂ w₃ h12 h13 h23 hprod hb hbe
    (ν 3) (ν 4) (ν 5)
  have hprod_symm : ∀ x : ℂ, w₃.symm (w₂.symm (w₁.symm x)) = x := fun x ↦ by
    calc w₃.symm (w₂.symm (w₁.symm x))
        = w₁ (w₂ (w₃ (w₃.symm (w₂.symm (w₁.symm x))))) := (hprod _).symm
      _ = x := by rw [w₃.apply_symm_apply, w₂.apply_symm_apply, w₁.apply_symm_apply]
  have h12s : ∀ x : ℂ, w₃.symm (w₂.symm x) = w₂.symm (w₃.symm x) :=
    unitary_symm_comm w₃ w₂ fun x ↦ (h23 x).symm
  have h13s : ∀ x : ℂ, w₃.symm (w₁.symm x) = w₁.symm (w₃.symm x) :=
    unitary_symm_comm w₃ w₁ fun x ↦ (h13 x).symm
  have h23s : ∀ x : ℂ, w₂.symm (w₁.symm x) = w₁.symm (w₂.symm x) :=
    unitary_symm_comm w₂ w₁ fun x ↦ (h12 x).symm
  have hlower := commuting_unitary_block_norm_sq_ge w₃.symm w₂.symm w₁.symm
    h12s h13s h23s hprod_symm hb hbe (ν 0) (ν 1) (ν 2)
  have hrow := bulkOp_apply b ε k ν
  have hneg : ∀ z : ℂ, ‖-z‖ ^ 2 = ‖z‖ ^ 2 := fun z ↦ by rw [norm_neg]
  have hw_val1 : w₁ (ν 5) = z₁ * ν 5 := rfl
  have hw_val2 : w₂ (ν 4) = z₂ * ν 4 := rfl
  have hw_val3 : w₃ (ν 3) = z₃ * ν 3 := rfl
  have hws_val1 : w₁.symm (ν 0) = star z₁ * ν 0 := rfl
  have hws_val2 : w₂.symm (ν 1) = star z₂ * ν 1 := rfl
  have hws_val3 : w₃.symm (ν 2) = star z₃ * ν 2 := rfl
  have hs1 : star z₁ = Complex.exp (Complex.I * θ₁) := by
    rw [Complex.star_def]; dsimp only [z₁]; rw [← Complex.exp_conj]; simp
  have hs2 : star z₂ = Complex.exp (-Complex.I * ((θ₁ : ℂ) - (θ₂ : ℂ))) := by
    rw [Complex.star_def]; dsimp only [z₂]; rw [← Complex.exp_conj]; simp
  have hs3 : star z₃ = Complex.exp (-Complex.I * θ₂) := by
    rw [Complex.star_def]; dsimp only [z₃]; rw [← Complex.exp_conj]; simp
  have hn0 : ‖bulkOp b ε k ν 0‖ ^ 2 =
      ‖(b : ℂ) • (ν 3 + ν 4) + ((b + ε : ℝ) : ℂ) • w₁ (ν 5)‖ ^ 2 := by
    rw [hrow.1, ← hneg]
    congr 1; rw [hw_val1]; dsimp only [z₁, θ₁]; simp only [smul_eq_mul, Complex.ofReal_add]; ring
  have hn1 : ‖bulkOp b ε k ν 1‖ ^ 2 =
      ‖(b : ℂ) • (ν 3 + ν 5) + ((b + ε : ℝ) : ℂ) • w₂ (ν 4)‖ ^ 2 := by
    rw [hrow.2.1, ← hneg]
    congr 1; rw [hw_val2]; dsimp only [z₂, θ₁, θ₂]
    simp only [smul_eq_mul, Complex.ofReal_add]; ring
  have hn2 : ‖bulkOp b ε k ν 2‖ ^ 2 =
      ‖(b : ℂ) • (ν 4 + ν 5) + ((b + ε : ℝ) : ℂ) • w₃ (ν 3)‖ ^ 2 := by
    rw [hrow.2.2.1, ← hneg]
    congr 1; rw [hw_val3]; dsimp only [z₃, θ₂]; simp only [smul_eq_mul, Complex.ofReal_add]; ring
  have hn3 : ‖bulkOp b ε k ν 3‖ ^ 2 =
      ‖(b : ℂ) • (ν 0 + ν 1) + ((b + ε : ℝ) : ℂ) • w₃.symm (ν 2)‖ ^ 2 := by
    rw [hrow.2.2.2.1, ← hneg]
    congr 1; rw [hws_val3, hs3]; dsimp only [θ₂]
    simp only [smul_eq_mul, Complex.ofReal_add]; ring
  have hn4 : ‖bulkOp b ε k ν 4‖ ^ 2 =
      ‖(b : ℂ) • (ν 0 + ν 2) + ((b + ε : ℝ) : ℂ) • w₂.symm (ν 1)‖ ^ 2 := by
    rw [hrow.2.2.2.2.1, ← hneg]
    congr 1; rw [hws_val2, hs2]; dsimp only [θ₁, θ₂]
    simp only [smul_eq_mul, Complex.ofReal_add]; ring
  have hn5 : ‖bulkOp b ε k ν 5‖ ^ 2 =
      ‖(b : ℂ) • (ν 1 + ν 2) + ((b + ε : ℝ) : ℂ) • w₁.symm (ν 0)‖ ^ 2 := by
    rw [hrow.2.2.2.2.2, ← hneg]
    congr 1; rw [hws_val1, hs1]; dsimp only [θ₁]
    simp only [smul_eq_mul, Complex.ofReal_add]; ring
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_six]
  rw [hn0, hn1, hn2, hn3, hn4, hn5]
  linarith

/-- **Appendix A Proposition 1 (lower bands)**: for $b \ge 0$, $b + \varepsilon \ge 0$, and
any $\mathbf{k} \in \mathbb{R}^2$ (in particular $\mathbf{k} \in Y^*$), the three lower
bands satisfy $\lambda_j(\mathbf{k}) \le -|\varepsilon|$ for $j \in \{0, 1, 2\}$. -/
theorem bulkEigenvaluesAsc_le_neg_abs {b ε : ℝ} (hb : 0 ≤ b) (hbe : 0 ≤ b + ε)
    (k : EuclideanSpace ℝ (Fin 2)) (j : Fin 6) (hj : j.1 < 3) :
    bulkEigenvaluesAsc b ε k j ≤ -|ε| := by
  have hmono : bulkEigenvaluesAsc b ε k j ≤ bulkEigenvaluesAsc b ε k ⟨2, by omega⟩ :=
    bulkEigenvaluesAsc_monotone b ε k (Fin.mk_le_mk.mpr (by omega))
  have hrev2 : (⟨2, by omega⟩ : Fin 6).rev = ⟨3, by omega⟩ := rfl
  have h23 : bulkEigenvaluesAsc b ε k ⟨2, by omega⟩ ≤ bulkEigenvaluesAsc b ε k ⟨3, by omega⟩ :=
    bulkEigenvaluesAsc_monotone b ε k (Fin.mk_le_mk.mpr (by omega))
  have hneg2 : bulkEigenvaluesAsc b ε k ⟨2, by omega⟩ ≤ 0 := by
    have hsym := bulkEigenvaluesAsc_rev_eq_neg b ε k ⟨2, by omega⟩
    rw [hrev2] at hsym
    linarith
  have hj_le0 : bulkEigenvaluesAsc b ε k j ≤ 0 := hmono.trans hneg2
  have heig := (bulkOp_isSymmetric b ε k).apply_eigenvectorBasis
    (finrank_euclideanSpace (ι := Fin 6)) j.rev
  let v : SiteVec := (bulkOp_isSymmetric b ε k).eigenvectorBasis
    (finrank_euclideanSpace (ι := Fin 6)) j.rev
  have hv1 : ‖v‖ = 1 :=
    ((bulkOp_isSymmetric b ε k).eigenvectorBasis
      (finrank_euclideanSpace (ι := Fin 6))).orthonormal.norm_eq_one j.rev
  have hnorm_eig : ‖bulkOp b ε k v‖ ^ 2 = (bulkEigenvaluesAsc b ε k j) ^ 2 := by
    change ‖(bulkOp b ε k).toLinearMap v‖ ^ 2 = _
    have heig' : (bulkOp b ε k).toLinearMap v = ((bulkEigenvaluesAsc b ε k j : ℝ) : ℂ) • v := by
      rw [heig, ← bulkEigenvaluesAsc_eq_operator]; rfl
    rw [heig', norm_smul, Complex.norm_real, Real.norm_eq_abs, hv1, mul_one, sq_abs]
  have hgap_sq := bulkOp_norm_sq_ge b ε hb hbe k v
  rw [hv1, one_pow, mul_one, hnorm_eig] at hgap_sq
  have habs_sq : |ε| ^ 2 ≤ |bulkEigenvaluesAsc b ε k j| ^ 2 := by simpa [sq_abs] using hgap_sq
  have habs : |ε| ≤ |bulkEigenvaluesAsc b ε k j| :=
    (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp habs_sq
  rw [abs_of_nonpos hj_le0] at habs
  linarith

/-- **Appendix A Proposition 1 (upper bands)**: for $b \ge 0$, $b + \varepsilon \ge 0$, and
any $\mathbf{k} \in \mathbb{R}^2$, the three upper bands satisfy $\lambda_l(\mathbf{k}) \ge
|\varepsilon|$ for $l \in \{3, 4, 5\}$. -/
theorem abs_le_bulkEigenvaluesAsc {b ε : ℝ} (hb : 0 ≤ b) (hbe : 0 ≤ b + ε)
    (k : EuclideanSpace ℝ (Fin 2)) (j : Fin 6) (hj : 3 ≤ j.1) :
    |ε| ≤ bulkEigenvaluesAsc b ε k j := by
  have hjrev : j.rev.1 < 3 := by
    simp only [Fin.val_rev]
    omega
  have hlow := bulkEigenvaluesAsc_le_neg_abs hb hbe k j.rev hjrev
  have hsym := bulkEigenvaluesAsc_rev_eq_neg b ε k j.rev
  rw [Fin.rev_rev] at hsym
  linarith

private def gammaEigs (b ε : ℝ) : Fin 6 → ℝ
  | 0 => -(3 * b + ε)
  | 1 => -|ε|
  | 2 => -|ε|
  | 3 => |ε|
  | 4 => |ε|
  | 5 => 3 * b + ε

private lemma gammaEigs_monotone {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε) :
    Monotone (gammaEigs b ε) := by
  have h1 : |ε| < 3 * b + ε := by
    by_cases hε : 0 ≤ ε
    · rw [abs_of_nonneg hε]; linarith
    · rw [abs_of_neg (lt_of_not_ge hε)]; linarith
  intro i j hij
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [gammaEigs, Fin.le_def, Fin.val_zero, Fin.val_one, Fin.val_two] at hij ⊢ <;>
  try omega
  all_goals linarith [abs_nonneg ε]

/-- Normalized $s$-mode $\frac{1}{\sqrt{6}}(1,1,1,s,s,s)^T$ at $\mathbf{k} = 0$. -/
def gammaVec0 (s : ℝ) : SiteVec :=
  (1 / Real.sqrt 6 : ℂ) • WithLp.toLp 2 ![1, 1, 1, (s : ℂ), (s : ℂ), (s : ℂ)]

/-- Normalized $d$-mode $\frac{1}{\sqrt{12}}(1,-2,1,s,-2s,s)^T$ at $\mathbf{k} = 0$. -/
def gammaVecD (s : ℝ) : SiteVec :=
  (1 / Real.sqrt 12 : ℂ) • WithLp.toLp 2 ![1, -2, 1, (s : ℂ), -(2 * (s : ℂ)), (s : ℂ)]

/-- Normalized $p$-mode $\frac{1}{2}(1,0,-1,s,0,-s)^T$ at $\mathbf{k} = 0$. -/
def gammaVecP (s : ℝ) : SiteVec :=
  (1 / 2 : ℂ) • WithLp.toLp 2 ![1, 0, -1, (s : ℂ), 0, -(s : ℂ)]

/-- Unfolded definition of the $s$-mode `gammaVec0 s`. -/
theorem gammaVec0_def (s : ℝ) :
    gammaVec0 s =
      (1 / Real.sqrt 6 : ℂ) • WithLp.toLp 2 ![1, 1, 1, (s : ℂ), (s : ℂ), (s : ℂ)] := by
  rw [gammaVec0]

/-- Unfolded definition of the $d$-mode `gammaVecD s`. -/
theorem gammaVecD_def (s : ℝ) :
    gammaVecD s =
      (1 / Real.sqrt 12 : ℂ) • WithLp.toLp 2 ![1, -2, 1, (s : ℂ), -(2 * (s : ℂ)), (s : ℂ)] := by
  rw [gammaVecD]

/-- Unfolded definition of the $p$-mode `gammaVecP s`. -/
theorem gammaVecP_def (s : ℝ) :
    gammaVecP s = (1 / 2 : ℂ) • WithLp.toLp 2 ![1, 0, -1, (s : ℂ), 0, -(s : ℂ)] := by
  rw [gammaVecP]

/-- Componentwise evaluation of `gammaVec0 s`. -/
@[simp]
theorem gammaVec0_apply (s : ℝ) (j : Fin 6) :
    gammaVec0 s j = (1 / Real.sqrt 6 : ℂ) * ![1, 1, 1, (s : ℂ), (s : ℂ), (s : ℂ)] j := by
  rw [gammaVec0_def]; rfl

/-- Componentwise evaluation of `gammaVecD s`. -/
@[simp]
theorem gammaVecD_apply (s : ℝ) (j : Fin 6) :
    gammaVecD s j =
      (1 / Real.sqrt 12 : ℂ) * ![1, -2, 1, (s : ℂ), -(2 * (s : ℂ)), (s : ℂ)] j := by
  rw [gammaVecD_def]; rfl

/-- Componentwise evaluation of `gammaVecP s`. -/
@[simp]
theorem gammaVecP_apply (s : ℝ) (j : Fin 6) :
    gammaVecP s j = (1 / 2 : ℂ) * ![1, 0, -1, (s : ℂ), 0, -(s : ℂ)] j := by
  rw [gammaVecP_def]; rfl

private lemma inner_gammaVec0_gammaVec0 (s₁ s₂ : ℝ) :
    ⟪gammaVec0 s₁, gammaVec0 s₂⟫_ℂ = (3 + 3 * (s₁ : ℂ) * (s₂ : ℂ)) / 6 := by
  have h6 : ((Real.sqrt 6 : ℝ) : ℂ) ^ 2 = 6 := by
    exact_mod_cast Real.sq_sqrt (by norm_num)
  have h6ne : ((Real.sqrt 6 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
  simp [gammaVec0_apply, Complex.conj_ofReal]
  field_simp [h6ne]
  rw [h6]; ring

private lemma inner_gammaVecD_gammaVecD (s₁ s₂ : ℝ) :
    ⟪gammaVecD s₁, gammaVecD s₂⟫_ℂ = (6 + 6 * (s₁ : ℂ) * (s₂ : ℂ)) / 12 := by
  have h12 : ((Real.sqrt 12 : ℝ) : ℂ) ^ 2 = 12 := by
    exact_mod_cast Real.sq_sqrt (by norm_num)
  have h12ne : ((Real.sqrt 12 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
  simp [gammaVecD_apply, Complex.conj_ofReal]
  field_simp [h12ne]
  rw [h12]; ring

private lemma inner_gammaVecP_gammaVecP (s₁ s₂ : ℝ) :
    ⟪gammaVecP s₁, gammaVecP s₂⟫_ℂ = (2 + 2 * (s₁ : ℂ) * (s₂ : ℂ)) / 4 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
  simp [gammaVecP_apply, Complex.conj_ofReal]
  ring

private lemma inner_gammaVec0_gammaVecD (s₁ s₂ : ℝ) :
    ⟪gammaVec0 s₁, gammaVecD s₂⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
  simp [gammaVec0_apply, gammaVecD_apply, Complex.conj_ofReal]
  ring

private lemma inner_gammaVec0_gammaVecP (s₁ s₂ : ℝ) :
    ⟪gammaVec0 s₁, gammaVecP s₂⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
  simp [gammaVec0_apply, gammaVecP_apply, Complex.conj_ofReal]

private lemma inner_gammaVecD_gammaVecP (s₁ s₂ : ℝ) :
    ⟪gammaVecD s₁, gammaVecP s₂⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
  simp [gammaVecD_apply, gammaVecP_apply, Complex.conj_ofReal]

private def gammaBasis (s : ℝ) : Fin 6 → SiteVec
  | 0 => gammaVec0 1
  | 1 => gammaVecD s
  | 2 => gammaVecP (-s)
  | 3 => gammaVecP s
  | 4 => gammaVecD (-s)
  | 5 => gammaVec0 (-1)

private lemma inner_gammaVecD_self (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ⟪gammaVecD s, gammaVecD s⟫_ℂ = 1 := by
  rw [inner_gammaVecD_gammaVecD]; rcases hs with rfl | rfl <;> norm_num

private lemma inner_gammaVecD_neg (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ⟪gammaVecD s, gammaVecD (-s)⟫_ℂ = 0 := by
  rw [inner_gammaVecD_gammaVecD]; rcases hs with rfl | rfl <;> norm_num

private lemma inner_gammaVecP_self (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ⟪gammaVecP s, gammaVecP s⟫_ℂ = 1 := by
  rw [inner_gammaVecP_gammaVecP]; rcases hs with rfl | rfl <;> norm_num

private lemma inner_gammaVecP_neg (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ⟪gammaVecP s, gammaVecP (-s)⟫_ℂ = 0 := by
  rw [inner_gammaVecP_gammaVecP]; rcases hs with rfl | rfl <;> norm_num

private lemma gammaBasis_orthonormal (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Orthonormal ℂ (gammaBasis s) := by
  have hns : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  have h01 : ⟪gammaVec0 1, gammaVec0 1⟫_ℂ = 1 := by rw [inner_gammaVec0_gammaVec0]; norm_num
  have h0m : ⟪gammaVec0 (-1), gammaVec0 (-1)⟫_ℂ = 1 := by rw [inner_gammaVec0_gammaVec0]; norm_num
  have h0d : ⟪gammaVec0 1, gammaVec0 (-1)⟫_ℂ = 0 := by rw [inner_gammaVec0_gammaVec0]; norm_num
  have hsymm {a b : SiteVec} (h : ⟪a, b⟫_ℂ = 0) : ⟪b, a⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h, map_zero]
  rw [orthonormal_iff_ite]
  intro i j
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [gammaBasis]
  · exact h01
  · exact inner_gammaVec0_gammaVecD 1 s
  · exact inner_gammaVec0_gammaVecP 1 (-s)
  · exact inner_gammaVec0_gammaVecP 1 s
  · exact inner_gammaVec0_gammaVecD 1 (-s)
  · exact h0d
  · exact hsymm (inner_gammaVec0_gammaVecD 1 s)
  · exact inner_gammaVecD_self s hs
  · exact inner_gammaVecD_gammaVecP s (-s)
  · exact inner_gammaVecD_gammaVecP s s
  · exact inner_gammaVecD_neg s hs
  · exact hsymm (inner_gammaVec0_gammaVecD (-1) s)
  · exact hsymm (inner_gammaVec0_gammaVecP 1 (-s))
  · exact hsymm (inner_gammaVecD_gammaVecP s (-s))
  · exact inner_gammaVecP_self (-s) hns
  · exact hsymm (inner_gammaVecP_neg s hs)
  · exact hsymm (inner_gammaVecD_gammaVecP (-s) (-s))
  · exact hsymm (inner_gammaVec0_gammaVecP (-1) (-s))
  · exact hsymm (inner_gammaVec0_gammaVecP 1 s)
  · exact hsymm (inner_gammaVecD_gammaVecP s s)
  · exact inner_gammaVecP_neg s hs
  · exact inner_gammaVecP_self s hs
  · exact hsymm (inner_gammaVecD_gammaVecP (-s) s)
  · exact hsymm (inner_gammaVec0_gammaVecP (-1) s)
  · exact hsymm (inner_gammaVec0_gammaVecD 1 (-s))
  · exact hsymm (inner_gammaVecD_neg s hs)
  · exact inner_gammaVecD_gammaVecP (-s) (-s)
  · exact inner_gammaVecD_gammaVecP (-s) s
  · exact inner_gammaVecD_self (-s) hns
  · exact hsymm (inner_gammaVec0_gammaVecD (-1) (-s))
  · exact hsymm h0d
  · exact inner_gammaVec0_gammaVecD (-1) s
  · exact inner_gammaVec0_gammaVecP (-1) (-s)
  · exact inner_gammaVec0_gammaVecP (-1) s
  · exact inner_gammaVec0_gammaVecD (-1) (-s)
  · exact h0m

private lemma gammaVec0_vals (s : ℝ) :
    gammaVec0 s 0 = (1 / Real.sqrt 6 : ℂ) ∧
    gammaVec0 s 1 = (1 / Real.sqrt 6 : ℂ) ∧
    gammaVec0 s 2 = (1 / Real.sqrt 6 : ℂ) ∧
    gammaVec0 s 3 = (1 / Real.sqrt 6 : ℂ) * s ∧
    gammaVec0 s 4 = (1 / Real.sqrt 6 : ℂ) * s ∧
    gammaVec0 s 5 = (1 / Real.sqrt 6 : ℂ) * s := by
  simp only [gammaVec0_apply]
  exact ⟨by simp, by simp, by simp, rfl, rfl, rfl⟩

private lemma gammaVecD_vals (s : ℝ) :
    gammaVecD s 0 = (1 / Real.sqrt 12 : ℂ) ∧
    gammaVecD s 1 = (1 / Real.sqrt 12 : ℂ) * (-2) ∧
    gammaVecD s 2 = (1 / Real.sqrt 12 : ℂ) ∧
    gammaVecD s 3 = (1 / Real.sqrt 12 : ℂ) * s ∧
    gammaVecD s 4 = (1 / Real.sqrt 12 : ℂ) * (-(2 * (s : ℂ))) ∧
    gammaVecD s 5 = (1 / Real.sqrt 12 : ℂ) * s := by
  simp only [gammaVecD_apply]
  exact ⟨by simp, by simp, by simp, rfl, rfl, rfl⟩

private lemma gammaVecP_vals (s : ℝ) :
    gammaVecP s 0 = (1 / 2 : ℂ) ∧
    gammaVecP s 1 = 0 ∧
    gammaVecP s 2 = -(1 / 2 : ℂ) ∧
    gammaVecP s 3 = (1 / 2 : ℂ) * s ∧
    gammaVecP s 4 = 0 ∧
    gammaVecP s 5 = (1 / 2 : ℂ) * (-(s : ℂ)) := by
  simp only [gammaVecP_apply]
  exact ⟨by simp, by simp, by simp, rfl, by simp, rfl⟩

/-- Eigenvalue equation of `bulkOp b ε 0` on the $s$-mode `gammaVec0 s` ($s = \pm 1$). -/
theorem gammaVec0_eig (b ε : ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    bulkOp b ε 0 (gammaVec0 s) = (-(s * (3 * b + ε)) : ℂ) • gammaVec0 s := by
  ext j
  have ha := bulkOp_zero_apply b ε (gammaVec0 s)
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := gammaVec0_vals s
  change (gammaVec0 s).ofLp 0 = _ at v0; change (gammaVec0 s).ofLp 1 = _ at v1
  change (gammaVec0 s).ofLp 2 = _ at v2; change (gammaVec0 s).ofLp 3 = _ at v3
  change (gammaVec0 s).ofLp 4 = _ at v4; change (gammaVec0 s).ofLp 5 = _ at v5
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [ha, PiLp.smul_apply, smul_eq_mul, v0, v1, v2, v3, v4, v5]
    rcases hs with rfl | rfl <;> push_cast <;> ring

/-- Eigenvalue equation of `bulkOp b ε 0` on the $d$-mode `gammaVecD s` ($s = \pm 1$). -/
theorem gammaVecD_eig (b ε : ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    bulkOp b ε 0 (gammaVecD s) = (-(s * ε) : ℂ) • gammaVecD s := by
  ext j
  have ha := bulkOp_zero_apply b ε (gammaVecD s)
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := gammaVecD_vals s
  change (gammaVecD s).ofLp 0 = _ at v0; change (gammaVecD s).ofLp 1 = _ at v1
  change (gammaVecD s).ofLp 2 = _ at v2; change (gammaVecD s).ofLp 3 = _ at v3
  change (gammaVecD s).ofLp 4 = _ at v4; change (gammaVecD s).ofLp 5 = _ at v5
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [ha, PiLp.smul_apply, smul_eq_mul, v0, v1, v2, v3, v4, v5]
    rcases hs with rfl | rfl <;> push_cast <;> ring

/-- Eigenvalue equation of `bulkOp b ε 0` on the $p$-mode `gammaVecP s` ($s = \pm 1$). -/
theorem gammaVecP_eig (b ε : ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    bulkOp b ε 0 (gammaVecP s) = (s * ε : ℂ) • gammaVecP s := by
  ext j
  have ha := bulkOp_zero_apply b ε (gammaVecP s)
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := gammaVecP_vals s
  change (gammaVecP s).ofLp 0 = _ at v0; change (gammaVecP s).ofLp 1 = _ at v1
  change (gammaVecP s).ofLp 2 = _ at v2; change (gammaVecP s).ofLp 3 = _ at v3
  change (gammaVecP s).ofLp 4 = _ at v4; change (gammaVecP s).ofLp 5 = _ at v5
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [ha, PiLp.smul_apply, smul_eq_mul, v0, v1, v2, v3, v4, v5]
    rcases hs with rfl | rfl <;> push_cast <;> ring

/-- **Appendix A Proposition 1 (exact $\Gamma$-point eigenvalues)**: for $b > 0$ and
$\varepsilon > -b$, the ascending eigenvalues of $\widehat{H}_{\mathrm{bulk}}(0)$ are
$(-(3b+\varepsilon), -|\varepsilon|, -|\varepsilon|, |\varepsilon|, |\varepsilon|,
3b+\varepsilon)$. -/
theorem bulkEigenvaluesAsc_zero_eq {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε) :
    (bulkEigenvaluesAsc b ε 0 0 = -(3 * b + ε)) ∧
    (bulkEigenvaluesAsc b ε 0 1 = -|ε|) ∧
    (bulkEigenvaluesAsc b ε 0 2 = -|ε|) ∧
    (bulkEigenvaluesAsc b ε 0 3 = |ε|) ∧
    (bulkEigenvaluesAsc b ε 0 4 = |ε|) ∧
    (bulkEigenvaluesAsc b ε 0 5 = 3 * b + ε) := by
  let s : ℝ := if ε < 0 then -1 else 1
  have hs_disj : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  have hns_disj : -s = 1 ∨ -s = -1 := by rcases hs_disj with h | h <;> [right; left] <;> linarith
  have hs_abs : s * ε = |ε| := by
    dsimp [s]
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  let onb : OrthonormalBasis (Fin 6) ℂ SiteVec :=
    OrthonormalBasis.mk (gammaBasis_orthonormal s hs_disj) <| by
      rw [LinearIndependent.span_eq_top_of_card_eq_finrank
        (gammaBasis_orthonormal s hs_disj).linearIndependent (by simp)]
  have hanti : Antitone (fun i : Fin 6 ↦ gammaEigs b ε i.rev) := fun i j hij ↦
    gammaEigs_monotone hb hbe (Fin.rev_le_rev.mpr hij)
  let onbRev : OrthonormalBasis (Fin 6) ℂ SiteVec := onb.reindex Fin.revPerm
  have hdiag : ∀ i : Fin 6, (bulkOp b ε 0).toLinearMap (onbRev i) =
      ((gammaEigs b ε i.rev : ℝ) : ℂ) • onbRev i := fun i ↦ by
    dsimp only [onbRev, onb]
    rw [OrthonormalBasis.coe_reindex, Function.comp_apply, Fin.revPerm_symm,
      Fin.revPerm_apply, OrthonormalBasis.coe_mk]
    change bulkOp b ε 0 (gammaBasis s i.rev) = ((gammaEigs b ε i.rev : ℝ) : ℂ) •
      gammaBasis s i.rev
    rcases (show i.rev = 0 ∨ i.rev = 1 ∨ i.rev = 2 ∨ i.rev = 3 ∨ i.rev = 4 ∨ i.rev = 5 by
      omega) with h | h | h | h | h | h <;> rw [h]
    · have hv : gammaBasis s 0 = gammaVec0 1 := rfl
      rw [hv]; convert gammaVec0_eig b ε 1 (Or.inl rfl) using 2
      simp only [gammaEigs]; push_cast; ring
    · have hv : gammaBasis s 1 = gammaVecD s := rfl
      rw [hv]; convert gammaVecD_eig b ε s hs_disj using 2
      simp only [gammaEigs]; norm_cast; linarith [hs_abs]
    · have hv : gammaBasis s 2 = gammaVecP (-s) := rfl
      rw [hv]; convert gammaVecP_eig b ε (-s) hns_disj using 2
      simp only [gammaEigs]; norm_cast; linarith [hs_abs]
    · have hv : gammaBasis s 3 = gammaVecP s := rfl
      rw [hv]; convert gammaVecP_eig b ε s hs_disj using 2
      simp only [gammaEigs]; norm_cast; linarith [hs_abs]
    · have hv : gammaBasis s 4 = gammaVecD (-s) := rfl
      rw [hv]; convert gammaVecD_eig b ε (-s) hns_disj using 2
      simp only [gammaEigs]; norm_cast; linarith [hs_abs]
    · have hv : gammaBasis s 5 = gammaVec0 (-1) := rfl
      rw [hv]; convert gammaVec0_eig b ε (-1) (Or.inr rfl) using 2
      simp only [gammaEigs]; push_cast; ring
  have heig_eq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (bulkOp_isSymmetric b ε 0) (finrank_euclideanSpace (ι := Fin 6)) onbRev hanti hdiag
  have hpt : ∀ j : Fin 6, bulkEigenvaluesAsc b ε 0 j = gammaEigs b ε j := fun j ↦ by
    rw [bulkEigenvaluesAsc_eq_operator, congrFun heig_eq j.rev, Fin.rev_rev]
  exact ⟨hpt 0, hpt 1, hpt 2, hpt 3, hpt 4, hpt 5⟩

end Papers.arxiv_2504_09565

end
