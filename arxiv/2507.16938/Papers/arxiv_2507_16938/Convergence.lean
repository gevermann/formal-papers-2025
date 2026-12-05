module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Khojasteh Salkuyeh, "A parameterized
   block-splitting preconditioner for indefinite least squares problem", arXiv:2507.16938 (v3),
   https://arxiv.org/abs/2507.16938. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2507.16938/README.md.
-/

public import Papers.arxiv_2507_16938.IndefiniteLeastSquares

import PaperLib.Analysis.Complex.UnitDiskStability
import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Convergence Theory for the PBS Iteration

This module formalizes Section 2 (`\label{Sec2}`, `\label{Lem1}`, `\label{Lem2}`, `\label{Thm1}`,
Remark 1) and the Section 1 convergence remark for the Xin–Meng block splittings
(`\label{BS1}`–`\label{BS3}`) of Davod Khojasteh Salkuyeh, *A parameterized block-splitting
preconditioner for indefinite least squares problem* (`arXiv:2507.16938v3`,
`IndLS-Revised.tex`):

1. **Quadratic unit-disk root criterion (`Lem1`)**: `forall_norm_lt_one_sub_quadratic_iff`
   characterizes when all complex roots of `z ^ 2 - b * z + c = 0` satisfy `‖z‖ < 1` as
   `|c| < 1 ∧ |b| < 1 + c`.
2. **Eigenvalue bounds for `Q = (A₁ᵀ * A₁)⁻¹ * (A₂ᵀ * A₂)` (`Lem2`)**: using symmetric congruence
   by `P⁻¹/²` (`Matrix.PosDef.invSqrt`), every real or complex eigenvalue `μ` of `pbsQMatrix`
   lies in `[0, 1)`. We define `pbsMuMax` as the largest eigenvalue of `Q` and show
   `0 ≤ pbsMuMax < 1` and `0 < pbsMuMax ↔ A₂ ≠ 0`.
3. **Convergence region of the PBS iteration (`Thm1`, Remark 1)**: exact eigenpair correspondence
   between `pbsIterMatrix` and `pbsQMatrix`, yielding necessary and sufficient
   convergence (`spectralRadius ℂ < 1` and global convergence of `pbsStep`) for `0 < α`:
   - `α < 1 + 1 / pbsMuMax A₁ A₂` when `A₂ ≠ 0` (and unrestricted iff
     `1 / 2 - 1 / (2 * pbsMuMax A₁ A₂) < α ∧ α < 1 + 1 / pbsMuMax A₁ A₂`, showing in
     particular that `α = 0` also gives `spectralRadius < 1` so `0 < α` is a standing
     assumption rather than necessary);
   - unconditional convergence `spectralRadius = 0 < 1` for all `α` when `A₂ = 0`;
   - unconditional convergence at `α = 1` (Remark 1) and for the Xin–Meng splittings (`BS1`–`BS3`).

## Main declarations

- `forall_norm_lt_one_sub_quadratic_iff` (`\label{Lem1}`).
- `pbsQMatrix`, `pbsQMatrix_complex_eigenvalue_mem_Ico`,
  `pbsQMatrix_eigenvalue_mem_Ico` (`\label{Lem2}`).
- `pbsMuMax`, `pbsMuMax_eq_opNorm_sq`, `isGreatest_pbsMuMax`,
  `pbsMuMax_mem_Ico`, `pbsMuMax_pos_iff`.
- `pbsIterMatrix_eigenpair_eq_zero_or_eigenvalue_pbsQMatrix`,
  `exists_eigenvector_pbsIterMatrix_of_quadratic_root`,
  `spectralRadius_le_ofReal_of_forall_eigenvalue_norm_le`,
  `pbsIterMatrix_nonzero_eigenvalue_quadratic`.
- `forall_tendsto_pbsStep_iterate_iff_spectralRadius_lt_one`,
  `spectralRadius_pbsIterMatrix_lt_one_iff`,
  `spectralRadius_pbsIterMatrix_lt_one_iff_of_pos`,
  `forall_tendsto_pbsStep_iterate_iff_of_pos`,
  `spectralRadius_pbsIterMatrix_eq_zero_of_zero`,
  `forall_tendsto_pbsStep_iterate_of_zero`,
  `spectralRadius_pbsIterMatrix_one_lt_one`,
  `forall_tendsto_pbsStep_iterate_one`,
  `spectralRadius_pbsIterMatrix_zero_lt_one`.
- `spectralRadius_xinMengIterMatrix₁_lt_one`, `forall_tendsto_xinMengStep₁_iterate`,
  `spectralRadius_xinMengIterMatrix₂_lt_one`, `forall_tendsto_xinMengStep₂_iterate`,
  `spectralRadius_xinMengIterMatrix₃_lt_one`, `forall_tendsto_xinMengStep₃_iterate`.

## Source correspondence

- `\label{Lem1}` (`IndLS-Revised.tex`, Section 2): `forall_norm_lt_one_sub_quadratic_iff`.
- `\label{Lem2}` (`IndLS-Revised.tex`, Section 2): `pbsQMatrix`,
  `pbsQMatrix_complex_eigenvalue_mem_Ico`, `pbsQMatrix_eigenvalue_mem_Ico`.
- `\label{Thm1}` (`IndLS-Revised.tex`, Section 2):
  `spectralRadius_pbsIterMatrix_lt_one_iff_of_pos`,
  `forall_tendsto_pbsStep_iterate_iff_of_pos`,
  `spectralRadius_pbsIterMatrix_lt_one_iff`,
  `spectralRadius_pbsIterMatrix_eq_zero_of_zero`,
  `forall_tendsto_pbsStep_iterate_of_zero`,
  `spectralRadius_pbsIterMatrix_zero_lt_one`.
- Remark 1 (`IndLS-Revised.tex`, Section 2):
  `spectralRadius_pbsIterMatrix_one_lt_one`, `forall_tendsto_pbsStep_iterate_one`.
- Section 1 Xin–Meng convergence (`IndLS-Revised.tex`, Section 1):
  `spectralRadius_xinMengIterMatrix₁_lt_one`, `forall_tendsto_xinMengStep₁_iterate`,
  `spectralRadius_xinMengIterMatrix₂_lt_one`, `forall_tendsto_xinMengStep₂_iterate`,
  `spectralRadius_xinMengIterMatrix₃_lt_one`, `forall_tendsto_xinMengStep₃_iterate`.

## Formalization notes

None in the statements of `Lem1`, `Lem2`, `Thm1`, or Remark 1.
-/

@[expose] public section

namespace Papers.arxiv_2507_16938

open Filter Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator NNReal ENNReal

/-! ### 1. Quadratic Unit-Disk Stability (`Lem1`) -/

section Lemma1

/-- **Quadratic unit-disk root criterion (`\label{Lem1}`)**: for real `b` and `c`, every complex
root of `z ^ 2 - b * z + c = 0` has modulus strictly less than `1` if and only if `|c| < 1` and
`|b| < 1 + c`. -/
theorem forall_norm_lt_one_sub_quadratic_iff (b c : ℝ) :
    (∀ z : ℂ, z ^ 2 - (b : ℂ) * z + (c : ℂ) = 0 → ‖z‖ < 1) ↔
      |c| < 1 ∧ |b| < 1 + c := by
  have heq : ∀ z : ℂ,
      z ^ 2 - (b : ℂ) * z + (c : ℂ) = z ^ 2 + ((-b : ℝ) : ℂ) * z + (c : ℂ) := fun z ↦ by
    push_cast; ring
  simp_rw [heq, Polynomial.forall_norm_lt_one_of_quadratic_iff]
  rw [abs_lt, abs_lt]
  constructor
  · rintro ⟨h1, h2, hc⟩
    exact ⟨hc, by linarith, by linarith⟩
  · rintro ⟨hc, hb1, hb2⟩
    exact ⟨by linarith, by linarith, hc⟩

end Lemma1

/-! ### 2. Eigenvalue Analysis of `Q = (A₁ᵀ * A₁)⁻¹ * (A₂ᵀ * A₂)` (`Lem2`) -/

section QMatrix

variable {p q n : Type*}

/-- The matrix `Q = (A₁ᵀ * A₁)⁻¹ * (A₂ᵀ * A₂)` governing PBS convergence (`\label{Lem2}`). -/
noncomputable def pbsQMatrix [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) : Matrix n n ℝ :=
  (A₁ᵀ * A₁)⁻¹ * (A₂ᵀ * A₂)

/-- Definitional unfolding of `pbsQMatrix`. -/
theorem pbsQMatrix_def [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) :
    pbsQMatrix A₁ A₂ = (A₁ᵀ * A₁)⁻¹ * (A₂ᵀ * A₂) := rfl

/-- When `A₂ = 0`, `pbsQMatrix A₁ 0 = 0`. -/
@[simp, grind =]
theorem pbsQMatrix_zero_right [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) :
    pbsQMatrix A₁ (0 : Matrix q n ℝ) = 0 := by
  simp [pbsQMatrix_def]

/-- Largest real eigenvalue `μ_max` of `Q = (A₁ᵀ * A₁)⁻¹ * (A₂ᵀ * A₂)`. -/
noncomputable def pbsMuMax [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) : ℝ :=
  sSup {μ : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ pbsQMatrix A₁ A₂ *ᵥ v = μ • v}

/-- Definitional unfolding of `pbsMuMax`. -/
theorem pbsMuMax_def [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) :
    pbsMuMax A₁ A₂ = sSup {μ : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ pbsQMatrix A₁ A₂ *ᵥ v = μ • v} := rfl

/-- When `A₂ = 0`, `pbsMuMax A₁ 0 = 0`. -/
@[simp, grind =]
theorem pbsMuMax_zero_right [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (A₁ : Matrix p n ℝ) :
    pbsMuMax A₁ (0 : Matrix q n ℝ) = 0 := by
  rw [pbsMuMax_def]
  rcases isEmpty_or_nonempty n with hempty | hne
  · have : {μ : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ pbsQMatrix A₁ (0 : Matrix q n ℝ) *ᵥ v = μ • v} = ∅ := by
      ext μ; simp [Subsingleton.elim _ (0 : n → ℝ)]
    rw [this, Real.sSup_empty]
  · have hset : {μ : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ pbsQMatrix A₁ (0 : Matrix q n ℝ) *ᵥ v = μ • v} =
        {(0 : ℝ)} := by
      ext μ
      simp only [Set.mem_ofPred_eq, pbsQMatrix_zero_right, zero_mulVec, Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, hv, h0⟩
        by_contra hμ
        exact hv ((smul_eq_zero_iff_right hμ).mp h0.symm)
      · rintro rfl
        obtain ⟨i₀⟩ := hne
        exact ⟨Pi.single i₀ 1, fun h0 ↦ by simpa using congrFun h0 i₀, by simp⟩
    rw [hset, csSup_singleton]

private lemma map_ofReal_zero {r c : Type*} :
    (0 : Matrix r c ℝ).map Complex.ofReal = 0 := by
  ext i j; simp

private lemma map_ofReal_one {r : Type*} [DecidableEq r] :
    (1 : Matrix r r ℝ).map Complex.ofReal = 1 :=
  Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one

private lemma map_ofReal_neg {r c : Type*} (M : Matrix r c ℝ) :
    (-M).map Complex.ofReal = -(M.map Complex.ofReal) := by
  ext i j; simp

private lemma map_ofReal_smul {r c : Type*} (a : ℝ) (M : Matrix r c ℝ) :
    (a • M).map Complex.ofReal = (a : ℂ) • (M.map Complex.ofReal) := by
  ext i j; simp

private lemma map_ofReal_mul_ofReal {r₁ r₂ s₂ : Type*} [Fintype r₂]
    (A : Matrix r₁ r₂ ℝ) (B : Matrix r₂ s₂ ℝ) :
    A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_mulVec_real {r c : Type*} [Fintype c]
    (M : Matrix r c ℝ) (x : c → ℝ) :
    (M.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ x) = Complex.ofReal ∘ (M *ᵥ x) := by
  ext i
  exact (Complex.ofRealHom.map_mulVec M x i).symm

section QSpectral

variable [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]

private noncomputable def pbsSymmQ {A₁ : Matrix p n ℝ} (hP : (A₁ᵀ * A₁).PosDef)
    (A₂ : Matrix q n ℝ) : Matrix n n ℝ :=
  hP.invSqrt * (A₂ᵀ * A₂) * hP.invSqrt

private lemma pbsSymmQ_eq_gram {A₁ : Matrix p n ℝ} (hP : (A₁ᵀ * A₁).PosDef)
    (A₂ : Matrix q n ℝ) :
    pbsSymmQ hP A₂ = (A₂ * hP.invSqrt)ᵀ * (A₂ * hP.invSqrt) := by
  rw [pbsSymmQ, transpose_mul, hP.isSymm_invSqrt.eq, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc]

private lemma pbsSymmQ_isSymm {A₁ : Matrix p n ℝ} (hP : (A₁ᵀ * A₁).PosDef)
    (A₂ : Matrix q n ℝ) : (pbsSymmQ hP A₂).IsSymm :=
  hP.isSymm_invSqrt_mul_mul_invSqrt (isHermitian_conjTranspose_mul_self A₂).isSymm

private lemma pbsSymmQ_posSemidef {A₁ : Matrix p n ℝ} (hP : (A₁ᵀ * A₁).PosDef)
    (A₂ : Matrix q n ℝ) : (pbsSymmQ hP A₂).PosSemidef := by
  rw [pbsSymmQ_eq_gram]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (A₂ * hP.invSqrt)

private lemma one_sub_pbsSymmQ_posDef {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hP : (A₁ᵀ * A₁).PosDef) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    (1 - pbsSymmQ hP A₂).PosDef := by
  have hid : (1 : Matrix n n ℝ) - pbsSymmQ hP A₂ =
      hP.invSqrt * (A₁ᵀ * A₁ - A₂ᵀ * A₂) * hP.invSqrt := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hP.invSqrt_mul_self_mul_invSqrt, pbsSymmQ]
  rw [hid]
  exact hP.posDef_invSqrt_mul_mul_invSqrt hSPD

private lemma sqrt_mul_pbsQMatrix_eq {A₁ : Matrix p n ℝ} (hP : (A₁ᵀ * A₁).PosDef)
    (A₂ : Matrix q n ℝ) :
    CFC.sqrt (A₁ᵀ * A₁) * pbsQMatrix A₁ A₂ = pbsSymmQ hP A₂ * CFC.sqrt (A₁ᵀ * A₁) := by
  rw [pbsQMatrix_def, pbsSymmQ, ← hP.invSqrt_mul_invSqrt]
  calc
    CFC.sqrt (A₁ᵀ * A₁) * (hP.invSqrt * hP.invSqrt * (A₂ᵀ * A₂))
        = (CFC.sqrt (A₁ᵀ * A₁) * hP.invSqrt) * hP.invSqrt * (A₂ᵀ * A₂) := by
          simp only [Matrix.mul_assoc]
    _ = hP.invSqrt * (A₂ᵀ * A₂) := by rw [hP.sqrt_mul_invSqrt, Matrix.one_mul]
    _ = hP.invSqrt * (A₂ᵀ * A₂) * (hP.invSqrt * CFC.sqrt (A₁ᵀ * A₁)) := by
          rw [hP.invSqrt_mul_sqrt, Matrix.mul_one]
    _ = hP.invSqrt * (A₂ᵀ * A₂) * hP.invSqrt * CFC.sqrt (A₁ᵀ * A₁) := by
          simp only [Matrix.mul_assoc]

private lemma invSqrt_mul_pbsSymmQ_eq {A₁ : Matrix p n ℝ} (hP : (A₁ᵀ * A₁).PosDef)
    (A₂ : Matrix q n ℝ) :
    hP.invSqrt * pbsSymmQ hP A₂ = pbsQMatrix A₁ A₂ * hP.invSqrt := by
  rw [pbsQMatrix_def, pbsSymmQ, ← hP.invSqrt_mul_invSqrt]
  simp only [Matrix.mul_assoc]

private lemma pbsQMatrix_complex_eigenvalue_rayleigh {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (hQv : (pbsQMatrix A₁ A₂).map Complex.ofReal *ᵥ v = μ • v) :
    let hP := posDef_transpose_mul_self_of_rank hA₁
    ∃ w : n → ℂ, w ≠ 0 ∧ μ.im = 0 ∧
      μ.re * complexNormSq w = complexQuadForm (pbsSymmQ hP A₂) w := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  let S : Matrix n n ℝ := CFC.sqrt (A₁ᵀ * A₁)
  let K : Matrix n n ℝ := pbsSymmQ hP A₂
  let SC : Matrix n n ℂ := S.map Complex.ofReal
  let InvSC : Matrix n n ℂ := hP.invSqrt.map Complex.ofReal
  let KC : Matrix n n ℂ := K.map Complex.ofReal
  let w : n → ℂ := SC *ᵥ v
  have hInvS : InvSC * SC = 1 := by
    dsimp only [InvSC, SC]
    rw [map_ofReal_mul_ofReal, show hP.invSqrt * S = 1 from hP.invSqrt_mul_sqrt, map_ofReal_one]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hmul : InvSC *ᵥ w = 0 := by rw [hw0, mulVec_zero]
    rw [show w = SC *ᵥ v from rfl, mulVec_mulVec, hInvS, one_mulVec] at hmul
    exact hv hmul
  have hinterC : SC * (pbsQMatrix A₁ A₂).map Complex.ofReal = KC * SC := by
    dsimp only [SC, K, KC]
    rw [map_ofReal_mul_ofReal, map_ofReal_mul_ofReal,
      show S * pbsQMatrix A₁ A₂ = pbsSymmQ hP A₂ * S from sqrt_mul_pbsQMatrix_eq hP A₂]
  have hKw : KC *ᵥ w = μ • w := by
    calc
      KC *ᵥ w = (KC * SC) *ᵥ v := mulVec_mulVec _ _ _
      _ = (SC * (pbsQMatrix A₁ A₂).map Complex.ofReal) *ᵥ v := by rw [hinterC]
      _ = SC *ᵥ ((pbsQMatrix A₁ A₂).map Complex.ofReal *ᵥ v) := (mulVec_mulVec _ _ _).symm
      _ = SC *ᵥ (μ • v) := by rw [hQv]
      _ = μ • w := mulVec_smul SC μ v
  have hnorm_pos : 0 < complexNormSq w := complexNormSq_pos_iff.mpr hw_ne
  have hquad_K : star w ⬝ᵥ (KC *ᵥ w) = (complexQuadForm K w : ℂ) :=
    (pbsSymmQ_isSymm hP A₂).star_dotProduct_map_ofReal_mulVec_eq_ofReal w
  have hdot_K : star w ⬝ᵥ (KC *ᵥ w) = μ * (complexNormSq w : ℂ) := by
    rw [hKw, dotProduct_smul, star_dotProduct_self_eq_ofReal_complexNormSq, smul_eq_mul]
  have hμ_eq : μ * (complexNormSq w : ℂ) = (complexQuadForm K w : ℂ) :=
    hdot_K.symm.trans hquad_K
  have him : μ.im * complexNormSq w = 0 := by
    simpa [Complex.mul_im] using congrArg Complex.im hμ_eq
  have hre : μ.re * complexNormSq w = complexQuadForm K w := by
    simpa [Complex.mul_re] using congrArg Complex.re hμ_eq
  exact ⟨w, hw_ne, (mul_eq_zero.mp him).resolve_right hnorm_pos.ne', hre⟩

/-- **Eigenvalue localization in `[0, 1)` (`\label{Lem2}`, complex form)**: if `A₁` has full
column rank and `A₁ᵀ * A₁ - A₂ᵀ * A₂` is symmetric positive definite, then every complex
eigenvalue `μ` of `pbsQMatrix A₁ A₂` is real and satisfies `0 ≤ μ.re ∧ μ.re < 1`. -/
theorem pbsQMatrix_complex_eigenvalue_mem_Ico {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (hQv : (pbsQMatrix A₁ A₂).map Complex.ofReal *ᵥ v = μ • v) :
    μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re < 1 := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  obtain ⟨w, hw_ne, hμ_im, hre⟩ := pbsQMatrix_complex_eigenvalue_rayleigh hA₁ hv hQv
  let K : Matrix n n ℝ := pbsSymmQ hP A₂
  have hnorm_pos : 0 < complexNormSq w := complexNormSq_pos_iff.mpr hw_ne
  have hμ_nonneg : 0 ≤ μ.re := by
    have hq_nn : 0 ≤ complexQuadForm K w := (pbsSymmQ_posSemidef hP A₂).complexQuadForm_nonneg w
    rw [eq_div_of_mul_eq hnorm_pos.ne' hre]
    exact div_nonneg hq_nn hnorm_pos.le
  have h1K_pos : 0 < complexQuadForm (1 - K) w :=
    (one_sub_pbsSymmQ_posDef hP hSPD).complexQuadForm_pos hw_ne
  have hquad_1K : complexQuadForm (1 - K) w = complexNormSq w - complexQuadForm K w := by
    rw [complexQuadForm_def, complexQuadForm_def, complexNormSq_def]
    have hmap : ((1 - K).map Complex.ofReal) = 1 - K.map Complex.ofReal := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hmap, sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re,
      star_dotProduct_self_eq_ofReal_complexNormSq, Complex.ofReal_re]
    simp [complexNormSq_def]
  exact ⟨hμ_im, hμ_nonneg, by nlinarith [hre, h1K_pos, hquad_1K, hnorm_pos]⟩

/-- **Eigenvalue localization in `[0, 1)` (`\label{Lem2}`, real form)**: if `A₁` has full column
rank and `A₁ᵀ * A₁ - A₂ᵀ * A₂` is symmetric positive definite, then every real eigenvalue `μ` of
`pbsQMatrix A₁ A₂` satisfies `0 ≤ μ ∧ μ < 1`. -/
theorem pbsQMatrix_eigenvalue_mem_Ico {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    {μ : ℝ} {v : n → ℝ} (hv : v ≠ 0) (hQv : pbsQMatrix A₁ A₂ *ᵥ v = μ • v) :
    0 ≤ μ ∧ μ < 1 := by
  have hvc : Complex.ofReal ∘ v ≠ 0 := fun h0 ↦ hv <| funext fun i ↦
    Complex.ofReal_injective (by simpa using congrFun h0 i)
  have hQvc : (pbsQMatrix A₁ A₂).map Complex.ofReal *ᵥ (Complex.ofReal ∘ v) =
      (μ : ℂ) • (Complex.ofReal ∘ v) := by
    rw [map_ofReal_mulVec_real, hQv]
    ext i
    simp
  have ⟨_, h0, h1⟩ := pbsQMatrix_complex_eigenvalue_mem_Ico hA₁ hSPD hvc hQvc
  simpa using And.intro h0 h1

private lemma pbsQMatrix_eigenvalues_eq_spectrum_pbsSymmQ {A₁ : Matrix p n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (A₂ : Matrix q n ℝ) :
    {μ : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ pbsQMatrix A₁ A₂ *ᵥ v = μ • v} =
      spectrum ℝ (pbsSymmQ (posDef_transpose_mul_self_of_rank hA₁) A₂) := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  let S := CFC.sqrt (A₁ᵀ * A₁)
  let K := pbsSymmQ hP A₂
  ext μ
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, hQv⟩
    let w := S *ᵥ v
    have hw : w ≠ 0 := fun hw0 ↦ by
      have hmul : hP.invSqrt *ᵥ w = 0 := by rw [hw0, mulVec_zero]
      rw [show w = S *ᵥ v from rfl, mulVec_mulVec] at hmul
      dsimp only [S] at hmul
      rw [hP.invSqrt_mul_sqrt, one_mulVec] at hmul
      exact hv hmul
    have hKw : K *ᵥ w = μ • w := by
      calc
        K *ᵥ w = (K * S) *ᵥ v := mulVec_mulVec _ _ _
        _ = (S * pbsQMatrix A₁ A₂) *ᵥ v := by rw [sqrt_mul_pbsQMatrix_eq hP A₂]
        _ = S *ᵥ (pbsQMatrix A₁ A₂ *ᵥ v) := (mulVec_mulVec _ _ _).symm
        _ = S *ᵥ (μ • v) := by rw [hQv]
        _ = μ • w := mulVec_smul S μ v
    exact mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw, hKw⟩
  · intro hμ
    have hK_herm : K.IsHermitian := (pbsSymmQ_posSemidef hP A₂).isHermitian
    obtain ⟨j, hj⟩ := hK_herm.spectrum_real_eq_range_eigenvalues ▸ hμ
    let w : n → ℝ := ⇑(hK_herm.eigenvectorBasis j)
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have hnorm : ‖hK_herm.eigenvectorBasis j‖ = 1 := hK_herm.eigenvectorBasis.norm_eq_one j
      have hw_eq : hK_herm.eigenvectorBasis j = 0 := WithLp.ofLp_injective 2 hw0
      rw [hw_eq, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hKw : K *ᵥ w = μ • w := by
      have hmul := hK_herm.mulVec_eigenvectorBasis j
      rw [hj, RCLike.real_smul_eq_coe_smul (K := ℝ)] at hmul
      exact hmul
    let v := hP.invSqrt *ᵥ w
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      have hmul : S *ᵥ v = 0 := by rw [hv0, mulVec_zero]
      rw [show v = hP.invSqrt *ᵥ w from rfl, mulVec_mulVec] at hmul
      dsimp only [S] at hmul
      rw [hP.sqrt_mul_invSqrt, one_mulVec] at hmul
      exact hw_ne hmul
    refine ⟨v, hv_ne, ?_⟩
    calc
      pbsQMatrix A₁ A₂ *ᵥ v = (pbsQMatrix A₁ A₂ * hP.invSqrt) *ᵥ w := mulVec_mulVec _ _ _
      _ = (hP.invSqrt * K) *ᵥ w := by rw [invSqrt_mul_pbsSymmQ_eq hP A₂]
      _ = hP.invSqrt *ᵥ (K *ᵥ w) := (mulVec_mulVec _ _ _).symm
      _ = hP.invSqrt *ᵥ (μ • w) := by rw [hKw]
      _ = μ • v := mulVec_smul hP.invSqrt μ w

/-- When `A₁` has full column rank, `pbsMuMax A₁ A₂` equals `‖A₂ * hP.invSqrt‖ ^ 2`. -/
theorem pbsMuMax_eq_opNorm_sq {A₁ : Matrix p n ℝ} (A₂ : Matrix q n ℝ)
    (hA₁ : A₁.rank = Fintype.card n) :
    pbsMuMax A₁ A₂ = ‖A₂ * (posDef_transpose_mul_self_of_rank hA₁).invSqrt‖ ^ 2 := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · rw [Subsingleton.elim A₂ 0, pbsMuMax_zero_right, Matrix.zero_mul, norm_zero,
      zero_pow two_ne_zero]
  · have hP := posDef_transpose_mul_self_of_rank hA₁
    have hset := pbsQMatrix_eigenvalues_eq_spectrum_pbsSymmQ hA₁ A₂
    have hgr := isGreatest_spectrum_conjTranspose_mul_self (A₂ * hP.invSqrt)
    have hgram : (A₂ * hP.invSqrt)ᴴ * (A₂ * hP.invSqrt) = pbsSymmQ hP A₂ := by
      rw [conjTranspose_eq_transpose_of_trivial, ← pbsSymmQ_eq_gram hP A₂]
    rw [hgram] at hgr
    rw [pbsMuMax_def, hset]
    exact hgr.csSup_eq

/-- Under `[Nonempty n]` and `A₁.rank = Fintype.card n`, `pbsMuMax A₁ A₂` is the greatest real
eigenvalue of `pbsQMatrix A₁ A₂`. -/
theorem isGreatest_pbsMuMax [Nonempty n] {A₁ : Matrix p n ℝ} (A₂ : Matrix q n ℝ)
    (hA₁ : A₁.rank = Fintype.card n) :
    IsGreatest {μ : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ pbsQMatrix A₁ A₂ *ᵥ v = μ • v} (pbsMuMax A₁ A₂) := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  have hset := pbsQMatrix_eigenvalues_eq_spectrum_pbsSymmQ hA₁ A₂
  have hgr := isGreatest_spectrum_conjTranspose_mul_self (A₂ * hP.invSqrt)
  have hgram : (A₂ * hP.invSqrt)ᴴ * (A₂ * hP.invSqrt) = pbsSymmQ hP A₂ := by
    rw [conjTranspose_eq_transpose_of_trivial, ← pbsSymmQ_eq_gram hP A₂]
  rw [hgram] at hgr
  rwa [pbsMuMax_eq_opNorm_sq A₂ hA₁, hset]

/-- Under `A₁.rank = Fintype.card n` and `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`,
`0 ≤ pbsMuMax A₁ A₂ < 1`. -/
theorem pbsMuMax_mem_Ico {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    0 ≤ pbsMuMax A₁ A₂ ∧ pbsMuMax A₁ A₂ < 1 := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · rw [Subsingleton.elim A₂ 0, pbsMuMax_zero_right]
    exact ⟨le_rfl, zero_lt_one⟩
  · obtain ⟨v, hv, hQv⟩ := (isGreatest_pbsMuMax A₂ hA₁).1
    exact pbsQMatrix_eigenvalue_mem_Ico hA₁ hSPD hv hQv

/-- Under `A₁.rank = Fintype.card n`, `0 < pbsMuMax A₁ A₂ ↔ A₂ ≠ 0`. -/
theorem pbsMuMax_pos_iff {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) :
    0 < pbsMuMax A₁ A₂ ↔ A₂ ≠ 0 := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  rw [pbsMuMax_eq_opNorm_sq A₂ hA₁, sq_pos_iff, norm_ne_zero_iff]
  refine not_congr ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, Matrix.zero_mul]⟩
  calc
    A₂ = A₂ * (hP.invSqrt * CFC.sqrt (A₁ᵀ * A₁)) := by rw [hP.invSqrt_mul_sqrt, Matrix.mul_one]
    _ = (A₂ * hP.invSqrt) * CFC.sqrt (A₁ᵀ * A₁) := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [h0, Matrix.zero_mul]

private lemma dotProduct_mulVec_pbsSymmQ_le {A₁ : Matrix p n ℝ} (A₂ : Matrix q n ℝ)
    (hA₁ : A₁.rank = Fintype.card n) (u : n → ℝ) :
    u ⬝ᵥ (pbsSymmQ (posDef_transpose_mul_self_of_rank hA₁) A₂ *ᵥ u) ≤
      pbsMuMax A₁ A₂ * (u ⬝ᵥ u) := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  let B : Matrix q n ℝ := A₂ * hP.invSqrt
  have hquad : u ⬝ᵥ (pbsSymmQ hP A₂ *ᵥ u) = (B *ᵥ u) ⬝ᵥ (B *ᵥ u) := by
    rw [pbsSymmQ_eq_gram hP A₂, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  let x : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm u
  let y : EuclideanSpace ℝ q := (EuclideanSpace.equiv q ℝ).symm (B *ᵥ x)
  have hsq_le : ‖y‖ ^ 2 ≤ (‖B‖ * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg y) (B.l2_opNorm_mulVec x) 2
  have hx_sq : ‖x‖ ^ 2 = u ⬝ᵥ u := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖u i‖ ^ 2 = u i * u i
    rw [Real.norm_eq_abs, sq_abs, sq]
  have hy_sq : ‖y‖ ^ 2 = (B *ᵥ u) ⬝ᵥ (B *ᵥ u) := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(B *ᵥ u) i‖ ^ 2 = (B *ᵥ u) i * (B *ᵥ u) i
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hquad, ← hy_sq, pbsMuMax_eq_opNorm_sq A₂ hA₁, ← hx_sq]
  simpa [B, mul_pow] using hsq_le

private lemma complexQuadForm_pbsSymmQ_le {A₁ : Matrix p n ℝ} (A₂ : Matrix q n ℝ)
    (hA₁ : A₁.rank = Fintype.card n) (w : n → ℂ) :
    complexQuadForm (pbsSymmQ (posDef_transpose_mul_self_of_rank hA₁) A₂) w ≤
      pbsMuMax A₁ A₂ * complexNormSq w := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  rw [(pbsSymmQ_isSymm hP A₂).complexQuadForm_eq_re_im_sum w, complexNormSq_eq_re_im_sum w,
    mul_add]
  exact add_le_add
    (dotProduct_mulVec_pbsSymmQ_le A₂ hA₁ fun i ↦ (w i).re)
    (dotProduct_mulVec_pbsSymmQ_le A₂ hA₁ fun i ↦ (w i).im)

private lemma complex_eigenvalue_pbsQMatrix_mem_Icc_pbsMuMax {A₁ : Matrix p n ℝ}
    {A₂ : Matrix q n ℝ} (hA₁ : A₁.rank = Fintype.card n)
    (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) {μC : ℂ} {x : n → ℂ} (hx : x ≠ 0)
    (hQx : (pbsQMatrix A₁ A₂).map Complex.ofReal *ᵥ x = μC • x) :
    ∃ μ : ℝ, μC = (μ : ℂ) ∧ 0 ≤ μ ∧ μ ≤ pbsMuMax A₁ A₂ ∧ μ < 1 := by
  obtain ⟨hμ_im, hμ_ge, hμ_lt1⟩ := pbsQMatrix_complex_eigenvalue_mem_Ico hA₁ hSPD hx hQx
  obtain ⟨w, hw, _, hre_K⟩ := pbsQMatrix_complex_eigenvalue_rayleigh hA₁ hx hQx
  have hnorm_pos : 0 < complexNormSq w := complexNormSq_pos_iff.mpr hw
  have hle_quad := complexQuadForm_pbsSymmQ_le A₂ hA₁ w
  exact ⟨μC.re, Complex.ext rfl hμ_im, hμ_ge, by nlinarith, hμ_lt1⟩

end QSpectral

end QMatrix

/-! ### 3. Eigenpair Bridge and Convergence of the PBS Method (`Thm1` and Remark 1) -/

section Theorem1AndRemark1

private lemma splittingIterMatrix_map_ofReal_mulVec_iff
    {I : Type*} [Fintype I] [DecidableEq I]
    {M N : Matrix I I ℝ} (hM : IsUnit M) (lam : ℂ) (v : I → ℂ) :
    (splittingIterMatrix M N).map Complex.ofReal *ᵥ v = lam • v ↔
      N.map Complex.ofReal *ᵥ v = lam • (M.map Complex.ofReal *ᵥ v) := by
  have hMC : IsUnit (M.map Complex.ofReal) := isUnit_map_ofReal_iff.mpr hM
  have hdetC : IsUnit (M.map Complex.ofReal).det :=
    (M.map Complex.ofReal).isUnit_iff_isUnit_det.mp hMC
  rw [← splittingIterMatrix_map_ofReal hM, splittingIterMatrix_def, ← mulVec_mulVec]
  constructor
  · intro h
    have hmul := congrArg (M.map Complex.ofReal *ᵥ ·) h
    rwa [mulVec_mulVec, mul_nonsing_inv _ hdetC, one_mulVec, mulVec_smul] at hmul
  · intro h
    have hmul := congrArg ((M.map Complex.ofReal)⁻¹ *ᵥ ·) h
    conv_rhs at hmul =>
      rw [mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hdetC, one_mulVec]
    exact hmul

variable {p q n : Type*} [Fintype p] [Fintype q] [Fintype n]

private lemma pbsIterMatrix_map_ofReal_mulVec_iff [DecidableEq q] [DecidableEq n]
    {A₁ : Matrix p n ℝ} (A₂ : Matrix q n ℝ) (α : ℝ) (hP : (A₁ᵀ * A₁).PosDef)
    (lam : ℂ) (x : n → ℂ) (y : q → ℂ) (z : n → ℂ) :
    (pbsIterMatrix A₁ A₂ α).map Complex.ofReal *ᵥ vec3 x y z = lam • vec3 x y z ↔
      -z = lam • ((A₁ᵀ * A₁).map Complex.ofReal *ᵥ x) ∧
        (((α - 1 : ℝ) : ℂ) - (α : ℂ) * lam) • (A₂.map Complex.ofReal *ᵥ x) = lam • y ∧
        0 = lam • (-(A₂ᵀ.map Complex.ofReal *ᵥ y) + z) := by
  have hM : IsUnit (pbsM A₁ A₂ α) := (isUnit_pbsM_iff A₁ A₂ α).mpr hP.isUnit
  rw [pbsIterMatrix_def, splittingIterMatrix_map_ofReal_mulVec_iff hM, pbsN_def, pbsM_def,
    fromBlocks3_map, fromBlocks3_map]
  simp only [map_ofReal_zero, map_ofReal_neg, map_ofReal_one, map_ofReal_smul,
    fromBlocks3_mulVec_vec3, vec3_smul, vec3_ext_iff, zero_mulVec, neg_mulVec, one_mulVec,
    smul_mulVec, add_zero, zero_add]
  refine ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, ?_, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, ?_, h₃⟩⟩
  · ext j
    have hj := congrFun h₂ j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hj ⊢
    push_cast at hj ⊢
    linear_combination hj
  · ext j
    have hj := congrFun h₂ j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hj ⊢
    push_cast at hj ⊢
    linear_combination hj

section WithDecidableQN

variable [DecidableEq q] [DecidableEq n]

/-- **Eigenpair bridge (forward)**: any nonzero eigenpair `(lam, (x; y; z))` of
`(pbsIterMatrix A₁ A₂ α).map Complex.ofReal` with `lam ≠ 0` satisfies `x ≠ 0`,
`α - 1 - α * lam ≠ 0`, and induces an eigenpair `(μ, x)` of `pbsQMatrix A₁ A₂` with
`μ = -(lam ^ 2) / (α - 1 - α * lam)` and `lam ^ 2 - α * μ * lam + (α - 1) * μ = 0`. -/
theorem pbsIterMatrix_eigenpair_eq_zero_or_eigenvalue_pbsQMatrix {A₁ : Matrix p n ℝ}
    (A₂ : Matrix q n ℝ) (α : ℝ) (hP : (A₁ᵀ * A₁).PosDef) {lam : ℂ} (hlam : lam ≠ 0)
    {x : n → ℂ} {y : q → ℂ} {z : n → ℂ} (hvec : vec3 x y z ≠ 0)
    (heig : (pbsIterMatrix A₁ A₂ α).map Complex.ofReal *ᵥ vec3 x y z = lam • vec3 x y z) :
    x ≠ 0 ∧ ((α : ℂ) - 1 - (α : ℂ) * lam) ≠ 0 ∧
      let μ : ℂ := -(lam ^ 2) / ((α : ℂ) - 1 - (α : ℂ) * lam)
      (pbsQMatrix A₁ A₂).map Complex.ofReal *ᵥ x = μ • x ∧
        lam ^ 2 - (α : ℂ) * μ * lam + ((α : ℂ) - 1) * μ = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := (pbsIterMatrix_map_ofReal_mulVec_iff A₂ α hP lam x y z).mp heig
  have hx : x ≠ 0 := by
    intro hx0
    rw [hx0, mulVec_zero, smul_zero, neg_eq_zero] at h₁
    rw [hx0, mulVec_zero, smul_zero] at h₂
    have hy0 : y = 0 := (smul_eq_zero_iff_right hlam).mp h₂.symm
    exact hvec (vec3_eq_zero_iff.mpr ⟨hx0, hy0, h₁⟩)
  have hz : z = A₂ᵀ.map Complex.ofReal *ᵥ y := by
    have hneg : -(A₂ᵀ.map Complex.ofReal *ᵥ y) + z = 0 :=
      (smul_eq_zero_iff_right hlam).mp h₃.symm
    exact (eq_of_neg_add_eq_zero hneg).symm
  have hz_val : z = -(lam • ((A₁ᵀ * A₁).map Complex.ofReal *ᵥ x)) := by
    linear_combination -h₁
  have hQ_raw : (((α - 1 : ℝ) : ℂ) - (α : ℂ) * lam) •
      ((pbsQMatrix A₁ A₂).map Complex.ofReal *ᵥ x) = -(lam ^ 2) • x := by
    have hmul₂ := congrArg (A₂ᵀ.map Complex.ofReal *ᵥ ·) h₂
    rw [mulVec_smul, mulVec_smul, ← hz, hz_val, smul_neg, mulVec_mulVec,
      map_ofReal_mul_ofReal] at hmul₂
    have hPinv := congrArg (((A₁ᵀ * A₁).map Complex.ofReal)⁻¹ *ᵥ ·) hmul₂
    have hPC : IsUnit ((A₁ᵀ * A₁).map Complex.ofReal) := isUnit_map_ofReal_iff.mpr hP.isUnit
    have hPCdet : IsUnit ((A₁ᵀ * A₁).map Complex.ofReal).det :=
      ((A₁ᵀ * A₁).map Complex.ofReal).isUnit_iff_isUnit_det.mp hPC
    rw [mulVec_smul, mulVec_neg, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec,
      nonsing_inv_mul _ hPCdet, one_mulVec, inv_map_ofReal hP.isUnit, map_ofReal_mul_ofReal,
      ← pbsQMatrix_def] at hPinv
    have hsm : -(lam • (lam • x)) = -(lam ^ 2) • x := by
      ext i; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    rwa [hsm] at hPinv
  have hden : ((α : ℂ) - 1 - (α : ℂ) * lam) ≠ 0 := by
    intro h0
    have h0' : (((α - 1 : ℝ) : ℂ) - (α : ℂ) * lam) = 0 := by
      simpa [Complex.ofReal_sub] using h0
    rw [h0', zero_smul, eq_comm, smul_eq_zero] at hQ_raw
    rcases hQ_raw with hneg | hx0
    · exact hlam (sq_eq_zero_iff.mp (neg_eq_zero.mp hneg))
    · exact hx hx0
  have hden' : (((α - 1 : ℝ) : ℂ) - (α : ℂ) * lam) ≠ 0 := by
    simpa [Complex.ofReal_sub] using hden
  refine ⟨hx, hden, ?_, ?_⟩
  · have hdiv := congrArg ((((α - 1 : ℝ) : ℂ) - (α : ℂ) * lam)⁻¹ • ·) hQ_raw
    rw [smul_smul, inv_mul_cancel₀ hden', one_smul, smul_smul] at hdiv
    simpa [div_eq_inv_mul, Complex.ofReal_sub] using hdiv
  · apply mul_right_cancel₀ hden
    rw [zero_mul]
    have hmul : (-(lam ^ 2) / ((α : ℂ) - 1 - (α : ℂ) * lam)) * ((α : ℂ) - 1 - (α : ℂ) * lam) =
        -(lam ^ 2) := div_mul_cancel₀ _ hden
    linear_combination (-(α : ℂ) * lam + ((α : ℂ) - 1)) * hmul

/-- **Eigenpair bridge (backward)**: given a real eigenvalue `μ` of `pbsQMatrix A₁ A₂` with
eigenvector `x ≠ 0` and any nonzero complex root `lam` of
`lam ^ 2 - α * μ * lam + (α - 1) * μ = 0`, `lam` is an eigenvalue of
`(pbsIterMatrix A₁ A₂ α).map Complex.ofReal`. -/
theorem exists_eigenvector_pbsIterMatrix_of_quadratic_root {A₁ : Matrix p n ℝ}
    (A₂ : Matrix q n ℝ) (α : ℝ) (hP : (A₁ᵀ * A₁).PosDef) {μ : ℝ} {x : n → ℝ} (hx : x ≠ 0)
    (hQx : pbsQMatrix A₁ A₂ *ᵥ x = μ • x) {lam : ℂ} (hlam : lam ≠ 0)
    (hquad : lam ^ 2 - (α : ℂ) * (μ : ℂ) * lam + ((α : ℂ) - 1) * (μ : ℂ) = 0) :
    ∃ v : (n ⊕ q) ⊕ n → ℂ, v ≠ 0 ∧
      (pbsIterMatrix A₁ A₂ α).map Complex.ofReal *ᵥ v = lam • v := by
  let xC : n → ℂ := Complex.ofReal ∘ x
  let yC : q → ℂ := ((((α - 1 : ℝ) : ℂ) - (α : ℂ) * lam) / lam) • (A₂.map Complex.ofReal *ᵥ xC)
  let zC : n → ℂ := -(lam • ((A₁ᵀ * A₁).map Complex.ofReal *ᵥ xC))
  have hxC : xC ≠ 0 := fun h0 ↦ hx <| funext fun i ↦
    Complex.ofReal_injective (by simpa [xC] using congrFun h0 i)
  refine ⟨vec3 xC yC zC, fun h0 ↦ hxC (vec3_eq_zero_iff.mp h0).1, ?_⟩
  rw [pbsIterMatrix_map_ofReal_mulVec_iff A₂ α hP]
  refine ⟨by simp [zC], ?_, ?_⟩
  · dsimp only [yC]
    rw [smul_smul, mul_div_cancel₀ _ hlam]
  · have hPdet : IsUnit (A₁ᵀ * A₁).det := (A₁ᵀ * A₁).isUnit_iff_isUnit_det.mp hP.isUnit
    have hAx : (A₂ᵀ * A₂) *ᵥ x = μ • ((A₁ᵀ * A₁) *ᵥ x) := by
      have hmul := congrArg ((A₁ᵀ * A₁) *ᵥ ·) hQx
      rw [pbsQMatrix_def, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hPdet,
        Matrix.one_mul, mulVec_smul] at hmul
      exact hmul
    have hAxC : (A₂ᵀ.map Complex.ofReal) *ᵥ (A₂.map Complex.ofReal *ᵥ xC) =
        (μ : ℂ) • ((A₁ᵀ * A₁).map Complex.ofReal *ᵥ xC) := by
      rw [mulVec_mulVec, map_ofReal_mul_ofReal, map_ofReal_mulVec_real, hAx,
        map_ofReal_mulVec_real]
      ext i
      simp
    have hAyC : A₂ᵀ.map Complex.ofReal *ᵥ yC = zC := by
      dsimp only [yC, zC]
      rw [mulVec_smul, hAxC, smul_smul]
      have hcoeff : ((((α - 1 : ℝ) : ℂ) - (α : ℂ) * lam) / lam) * (μ : ℂ) = -lam := by
        push_cast
        field_simp [hlam]
        linear_combination hquad
      rw [hcoeff, neg_smul]
    rw [hAyC, neg_add_cancel, smul_zero]

/-- If every complex eigenvalue of `T` has norm at most `r`, then
`spectralRadius ℂ T ≤ ENNReal.ofReal r`. -/
theorem spectralRadius_le_ofReal_of_forall_eigenvalue_norm_le {I : Type*} [Fintype I]
    {T : Matrix I I ℂ} {r : ℝ}
    (heig : ∀ (μ : ℂ) (v : I → ℂ), v ≠ 0 → T *ᵥ v = μ • v → ‖μ‖ ≤ r) :
    spectralRadius ℂ T ≤ ENNReal.ofReal r := by
  classical
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · simp [spectrum.SpectralRadius.of_subsingleton]
  · have hdeg : T.charpoly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (charpoly_monic T).ne_zero, charpoly_natDegree_eq_dim]
      exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    obtain ⟨μ₁, hμ₁⟩ := (IsAlgClosed.splits T.charpoly).exists_eval_eq_zero hdeg
    obtain ⟨μ₀, hμ₀_mem, hμ₀_eq⟩ :=
      spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
        ⟨μ₁, mem_spectrum_iff_isRoot_charpoly.mpr hμ₁⟩
    obtain ⟨v, hv, hTv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ₀_mem
    have hle : ‖μ₀‖ ≤ r := heig μ₀ v hv hTv
    rw [← hμ₀_eq, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal hle

/-- Every nonzero complex eigenvalue `lam` of `(pbsIterMatrix A₁ A₂ α).map Complex.ofReal`
satisfies `lam ^ 2 - α * μ * lam + (α - 1) * μ = 0` for some `μ ∈ [0, pbsMuMax A₁ A₂]` with
`μ < 1`. -/
theorem pbsIterMatrix_nonzero_eigenvalue_quadratic {A₁ : Matrix p n ℝ}
    {A₂ : Matrix q n ℝ} (hA₁ : A₁.rank = Fintype.card n)
    (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (α : ℝ) {lam : ℂ} (hlam : lam ≠ 0)
    {v : (n ⊕ q) ⊕ n → ℂ} (hv : v ≠ 0)
    (heig : (pbsIterMatrix A₁ A₂ α).map Complex.ofReal *ᵥ v = lam • v) :
    ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ pbsMuMax A₁ A₂ ∧ μ < 1 ∧
      lam ^ 2 - (α : ℂ) * (μ : ℂ) * lam + ((α : ℂ) - 1) * (μ : ℂ) = 0 := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, v = vec3 x y z :=
    ⟨fun i ↦ v (Sum.inl (Sum.inl i)), fun j ↦ v (Sum.inl (Sum.inr j)),
      fun k ↦ v (Sum.inr k), (vec3_surjective v).symm⟩
  obtain ⟨hx, _, hQx, hq⟩ :=
    pbsIterMatrix_eigenpair_eq_zero_or_eigenvalue_pbsQMatrix A₂ α hP hlam hv heig
  obtain ⟨μ, hμC, hμ0, hμmax, hμ1⟩ :=
    complex_eigenvalue_pbsQMatrix_mem_Icc_pbsMuMax hA₁ hSPD hx hQx
  rw [hμC] at hq
  exact ⟨μ, hμ0, hμmax, hμ1, hq⟩

/-- **Global convergence equivalence for `pbsStep`**: under `A₁.rank = Fintype.card n` and
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, for fixed right-hand side blocks `b₁, b₂`, the PBS stationary
iteration converges to the exact solution of `\label{Eq06}` for every initial guess `x₀` if and
only if `spectralRadius ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal) < 1`. -/
theorem forall_tendsto_pbsStep_iterate_iff_spectralRadius_lt_one {A₁ : Matrix p n ℝ}
    {A₂ : Matrix q n ℝ} (hA₁ : A₁.rank = Fintype.card n)
    (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (α : ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) :
    (∀ x₀ : (n ⊕ q) ⊕ n → ℝ,
      Tendsto (fun k : ℕ ↦ (pbsStep A₁ A₂ α b₁ b₂)^[k] x₀) atTop
        (nhds ((pbsSystemMatrix A₁ A₂)⁻¹ *ᵥ pbsRhs A₁ b₁ b₂))) ↔
      spectralRadius ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal) < 1 := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  have hsplit := isMatrixSplitting_pbs A₁ A₂ α hP.isUnit
  have hA := isUnit_pbsSystemMatrix_of_posDef hSPD
  refine ⟨fun hconv ↦ ?_, fun hrho x₀ ↦ ?_⟩
  · set G : Matrix ((n ⊕ q) ⊕ n) ((n ⊕ q) ⊕ n) ℝ := pbsIterMatrix A₁ A₂ α
    set GC : Matrix ((n ⊕ q) ⊕ n) ((n ⊕ q) ⊕ n) ℂ := G.map Complex.ofReal
    set xStar : (n ⊕ q) ⊕ n → ℝ := (pbsSystemMatrix A₁ A₂)⁻¹ *ᵥ pbsRhs A₁ b₁ b₂
    have hpow_real : ∀ v : (n ⊕ q) ⊕ n → ℝ,
        Tendsto (fun k : ℕ ↦ (G ^ k) *ᵥ v) atTop (nhds 0) := fun v ↦ by
      have hx : Tendsto (fun k : ℕ ↦ (pbsStep A₁ A₂ α b₁ b₂)^[k] (xStar + v) - xStar)
          atTop (nhds 0) := by
        simpa only [sub_self] using (hconv (xStar + v)).sub_const xStar
      have herr : ∀ k : ℕ,
          (pbsStep A₁ A₂ α b₁ b₂)^[k] (xStar + v) - xStar = (G ^ k) *ᵥ v := fun k ↦ by
        have hs := splittingStep_iterate_sub_inv_mulVec hsplit hA (pbsRhs A₁ b₁ b₂) (xStar + v) k
        change (pbsStep A₁ A₂ α b₁ b₂)^[k] (xStar + v) - xStar =
          (pbsIterMatrix A₁ A₂ α) ^ k *ᵥ ((xStar + v) - xStar) at hs
        rwa [add_sub_cancel_left] at hs
      simpa only [herr] using hx
    rw [← forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one GC]
    intro w
    let u : (n ⊕ q) ⊕ n → ℝ := fun i ↦ (w i).re
    let v : (n ⊕ q) ⊕ n → ℝ := fun i ↦ (w i).im
    have hw : w = (Complex.ofReal ∘ u) + Complex.I • (Complex.ofReal ∘ v) := by
      funext i; apply Complex.ext <;> simp [u, v]
    have hpow_map : ∀ k : ℕ, GC ^ k = (G ^ k).map Complex.ofReal := fun k ↦
      (Matrix.map_pow G Complex.ofRealHom k).symm
    have hlift : ∀ y : (n ⊕ q) ⊕ n → ℝ,
        Tendsto (fun k : ℕ ↦ Complex.ofReal ∘ ((G ^ k) *ᵥ y)) atTop (nhds 0) := fun y ↦ by
      rw [tendsto_pi_nhds]; intro i
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
        (((continuous_apply i).tendsto 0).comp (hpow_real y))
    have hfun : (fun k : ℕ ↦ (GC ^ k) *ᵥ w) = fun k ↦
        Complex.ofReal ∘ ((G ^ k) *ᵥ u) + Complex.I • (Complex.ofReal ∘ ((G ^ k) *ᵥ v)) := by
      ext k i
      rw [hw, mulVec_add, mulVec_smul, hpow_map k, map_ofReal_mulVec_real, map_ofReal_mulVec_real]
    rw [hfun]
    simpa using (hlift u).add ((hlift v).const_smul Complex.I)
  · exact ((forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one hsplit hA).mpr
      hrho) (pbsRhs A₁ b₁ b₂) x₀

/-- **Unrestricted convergence interval (`\label{Thm1}`)**: assuming `A₁.rank = Fintype.card n`,
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, and `A₂ ≠ 0`, the PBS iteration matrix satisfies
`spectralRadius ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal) < 1` if and only if
`1 / 2 - 1 / (2 * pbsMuMax A₁ A₂) < α ∧ α < 1 + 1 / pbsMuMax A₁ A₂`. -/
theorem spectralRadius_pbsIterMatrix_lt_one_iff {A₁ : Matrix p n ℝ}
    {A₂ : Matrix q n ℝ} (hA₁ : A₁.rank = Fintype.card n)
    (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hA₂ : A₂ ≠ 0) (α : ℝ) :
    spectralRadius ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal) < 1 ↔
      1 / 2 - 1 / (2 * pbsMuMax A₁ A₂) < α ∧ α < 1 + 1 / pbsMuMax A₁ A₂ := by
  have hne_n : Nonempty n := not_isEmpty_iff.mp fun _ ↦ hA₂ (Subsingleton.elim A₂ 0)
  have hP := posDef_transpose_mul_self_of_rank hA₁
  have ⟨_, hμ_lt⟩ := pbsMuMax_mem_Ico hA₁ hSPD
  have hμ_pos : 0 < pbsMuMax A₁ A₂ := (pbsMuMax_pos_iff hA₁).mpr hA₂
  rw [spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  refine ⟨fun hspec ↦ ?_, fun ⟨hlo, hhi⟩ lam v hv heig ↦ ?_⟩
  · obtain ⟨x, hx, hQx⟩ := (isGreatest_pbsMuMax A₂ hA₁).1
    have hroots : ∀ lam : ℂ,
        lam ^ 2 - (α : ℂ) * (pbsMuMax A₁ A₂ : ℂ) * lam +
          ((α : ℂ) - 1) * (pbsMuMax A₁ A₂ : ℂ) = 0 → ‖lam‖ < 1 := fun lam hq ↦ by
      by_cases hlam0 : lam = 0
      · simp [hlam0]
      · obtain ⟨v, hv, hGv⟩ := exists_eigenvector_pbsIterMatrix_of_quadratic_root A₂ α hP hx hQx
          hlam0 hq
        exact hspec lam v hv hGv
    have hlem1 := (forall_norm_lt_one_sub_quadratic_iff (α * pbsMuMax A₁ A₂)
      ((α - 1) * pbsMuMax A₁ A₂)).mp
      (by simpa [Complex.ofReal_mul, Complex.ofReal_sub] using hroots)
    obtain ⟨habs1, habs2⟩ := hlem1
    rw [abs_lt] at habs1 habs2
    have h1 : (1 / 2 - 1 / (2 * pbsMuMax A₁ A₂)) * (2 * pbsMuMax A₁ A₂) =
        pbsMuMax A₁ A₂ - 1 := by field_simp [hμ_pos.ne']
    have h2 : (1 + 1 / pbsMuMax A₁ A₂) * pbsMuMax A₁ A₂ = pbsMuMax A₁ A₂ + 1 := by
      field_simp [hμ_pos.ne']
    exact ⟨by nlinarith [habs2.1, hμ_pos], by nlinarith [habs1.2, hμ_pos]⟩
  · by_cases hlam0 : lam = 0
    · simp [hlam0]
    · obtain ⟨μ, hμ0, hμmax, hμ1, hq⟩ :=
        pbsIterMatrix_nonzero_eigenvalue_quadratic hA₁ hSPD α hlam0 hv heig
      have hmul_hi : α * pbsMuMax A₁ A₂ < pbsMuMax A₁ A₂ + 1 := by
        have h := mul_lt_mul_of_pos_right hhi hμ_pos
        have h2 : (1 + 1 / pbsMuMax A₁ A₂) * pbsMuMax A₁ A₂ = pbsMuMax A₁ A₂ + 1 := by
          field_simp [hμ_pos.ne']
        linarith
      have hmul_lo : pbsMuMax A₁ A₂ - 1 < 2 * α * pbsMuMax A₁ A₂ := by
        have h := mul_lt_mul_of_pos_right hlo (mul_pos two_pos hμ_pos)
        have h1 : (1 / 2 - 1 / (2 * pbsMuMax A₁ A₂)) * (2 * pbsMuMax A₁ A₂) =
            pbsMuMax A₁ A₂ - 1 := by field_simp [hμ_pos.ne']
        linarith
      have habs_c : |(α - 1) * μ| < 1 := by
        rw [abs_lt]
        rcases hμ0.eq_or_lt with rfl | hμ_pos'
        · norm_num
        · constructor <;> nlinarith
      have habs_b : |α * μ| < 1 + (α - 1) * μ := by
        rw [abs_lt]
        rcases hμ0.eq_or_lt with rfl | hμ_pos'
        · norm_num
        · constructor <;> nlinarith
      have hroot : lam ^ 2 - ((α * μ : ℝ) : ℂ) * lam + (((α - 1) * μ : ℝ) : ℂ) = 0 := by
        push_cast; linear_combination hq
      exact (forall_norm_lt_one_sub_quadratic_iff (α * μ) ((α - 1) * μ)).mpr
        ⟨habs_c, habs_b⟩ lam hroot

/-- **Convergence region for positive parameter (`\label{Thm1}`)**: assuming
`A₁.rank = Fintype.card n`, `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, `A₂ ≠ 0`, and `0 < α`,
`spectralRadius ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal) < 1` if and only if
`α < 1 + 1 / pbsMuMax A₁ A₂`. -/
theorem spectralRadius_pbsIterMatrix_lt_one_iff_of_pos {A₁ : Matrix p n ℝ}
    {A₂ : Matrix q n ℝ} (hA₁ : A₁.rank = Fintype.card n)
    (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hA₂ : A₂ ≠ 0) {α : ℝ} (hα : 0 < α) :
    spectralRadius ℂ ((pbsIterMatrix A₁ A₂ α).map Complex.ofReal) < 1 ↔
      α < 1 + 1 / pbsMuMax A₁ A₂ := by
  have ⟨_, hμ_lt⟩ := pbsMuMax_mem_Ico hA₁ hSPD
  have hμ_pos : 0 < pbsMuMax A₁ A₂ := (pbsMuMax_pos_iff hA₁).mpr hA₂
  have hlo : 1 / 2 - 1 / (2 * pbsMuMax A₁ A₂) < α := by
    have hinv : 1 / 2 < 1 / (2 * pbsMuMax A₁ A₂) := by
      rw [div_lt_div_iff₀ two_pos (mul_pos two_pos hμ_pos)]
      nlinarith
    linarith
  rw [spectralRadius_pbsIterMatrix_lt_one_iff hA₁ hSPD hA₂ α]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlo, h⟩⟩

/-- **Global convergence characterization for positive parameter (`\label{Thm1}`)**: assuming
`A₁.rank = Fintype.card n`, `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, `A₂ ≠ 0`, and `0 < α`, for fixed
right-hand side blocks `b₁, b₂`, the PBS iteration converges to the exact solution of
`\label{Eq06}` for every initial guess `x₀` if and only if `α < 1 + 1 / pbsMuMax A₁ A₂`. -/
theorem forall_tendsto_pbsStep_iterate_iff_of_pos {A₁ : Matrix p n ℝ}
    {A₂ : Matrix q n ℝ} (hA₁ : A₁.rank = Fintype.card n)
    (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hA₂ : A₂ ≠ 0) {α : ℝ} (hα : 0 < α)
    (b₁ : p → ℝ) (b₂ : q → ℝ) :
    (∀ x₀ : (n ⊕ q) ⊕ n → ℝ,
      Tendsto (fun k : ℕ ↦ (pbsStep A₁ A₂ α b₁ b₂)^[k] x₀) atTop
        (nhds ((pbsSystemMatrix A₁ A₂)⁻¹ *ᵥ pbsRhs A₁ b₁ b₂))) ↔
      α < 1 + 1 / pbsMuMax A₁ A₂ :=
  (forall_tendsto_pbsStep_iterate_iff_spectralRadius_lt_one hA₁ hSPD α b₁ b₂).trans
    (spectralRadius_pbsIterMatrix_lt_one_iff_of_pos hA₁ hSPD hA₂ hα)

/-- When `A₂ = 0` and `A₁.rank = Fintype.card n`, the PBS iteration matrix has zero spectral
radius `spectralRadius ℂ ((pbsIterMatrix A₁ 0 α).map Complex.ofReal) = 0` for every `α : ℝ`. -/
theorem spectralRadius_pbsIterMatrix_eq_zero_of_zero {A₁ : Matrix p n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (α : ℝ) :
    spectralRadius ℂ ((pbsIterMatrix A₁ (0 : Matrix q n ℝ) α).map Complex.ofReal) = 0 := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  have hle : spectralRadius ℂ ((pbsIterMatrix A₁ (0 : Matrix q n ℝ) α).map Complex.ofReal) ≤
      ENNReal.ofReal 0 := by
    refine spectralRadius_le_ofReal_of_forall_eigenvalue_norm_le fun lam v hv heig ↦ ?_
    by_cases hlam0 : lam = 0
    · simp [hlam0]
    · let x : n → ℂ := fun i ↦ v (Sum.inl (Sum.inl i))
      let y : q → ℂ := fun j ↦ v (Sum.inl (Sum.inr j))
      let z : n → ℂ := fun k ↦ v (Sum.inr k)
      have hv' : v = vec3 x y z := (vec3_surjective v).symm
      rw [hv'] at hv heig
      obtain ⟨hx, hden, hQx, _⟩ :=
        pbsIterMatrix_eigenpair_eq_zero_or_eigenvalue_pbsQMatrix (0 : Matrix q n ℝ) α hP hlam0
          hv heig
      rw [pbsQMatrix_zero_right, map_ofReal_zero, zero_mulVec] at hQx
      have hμ0 : -(lam ^ 2) / ((α : ℂ) - 1 - (α : ℂ) * lam) = 0 :=
        (smul_eq_zero_iff_left hx).mp hQx.symm
      have hsq : lam ^ 2 = 0 := neg_eq_zero.mp ((div_eq_zero_iff.mp hμ0).resolve_right hden)
      exact False.elim (hlam0 (sq_eq_zero_iff.mp hsq))
  rw [ENNReal.ofReal_zero] at hle
  exact le_antisymm hle bot_le

/-- When `A₂ = 0` and `A₁.rank = Fintype.card n`, the PBS iteration converges to the exact
solution of `\label{Eq06}` for every `α : ℝ`, every right-hand side, and every initial guess. -/
theorem forall_tendsto_pbsStep_iterate_of_zero {A₁ : Matrix p n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (α : ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ)
    (x₀ : (n ⊕ q) ⊕ n → ℝ) :
    Tendsto (fun k : ℕ ↦ (pbsStep A₁ (0 : Matrix q n ℝ) α b₁ b₂)^[k] x₀) atTop
      (nhds ((pbsSystemMatrix A₁ (0 : Matrix q n ℝ))⁻¹ *ᵥ pbsRhs A₁ b₁ b₂)) := by
  have hSPD : (A₁ᵀ * A₁ - (0 : Matrix q n ℝ)ᵀ * (0 : Matrix q n ℝ)).PosDef := by
    simpa only [transpose_zero, Matrix.zero_mul, sub_zero] using
      posDef_transpose_mul_self_of_rank hA₁
  refine (forall_tendsto_pbsStep_iterate_iff_spectralRadius_lt_one hA₁ hSPD α b₁ b₂).mpr ?_ x₀
  rw [spectralRadius_pbsIterMatrix_eq_zero_of_zero hA₁ α]
  exact zero_lt_one

/-- **Unconditional convergence at `α = 1`**: assuming `A₁.rank = Fintype.card n` and
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, `spectralRadius ℂ ((pbsIterMatrix A₁ A₂ 1).map
Complex.ofReal) < 1`. -/
theorem spectralRadius_pbsIterMatrix_one_lt_one {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    spectralRadius ℂ ((pbsIterMatrix A₁ A₂ 1).map Complex.ofReal) < 1 := by
  rw [spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  intro lam v hv heig
  by_cases hlam0 : lam = 0
  · simp [hlam0]
  · obtain ⟨μ, hμ0, _, hμ1, hq⟩ :=
      pbsIterMatrix_nonzero_eigenvalue_quadratic hA₁ hSPD 1 hlam0 hv heig
    have hmul : lam * (lam - (μ : ℂ)) = 0 := by
      push_cast at hq
      linear_combination hq
    have hlam_eq : lam = (μ : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hlam0)
    rw [hlam_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
    exact hμ1

/-- **Global convergence at `α = 1`**: assuming `A₁.rank = Fintype.card n` and
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, the PBS iteration with `α = 1` converges to the exact solution
of the premultiplied block system for every right-hand side and initial guess. -/
theorem forall_tendsto_pbsStep_iterate_one {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (b₁ : p → ℝ) (b₂ : q → ℝ) (x₀ : (n ⊕ q) ⊕ n → ℝ) :
    Tendsto (fun k : ℕ ↦ (pbsStep A₁ A₂ 1 b₁ b₂)^[k] x₀) atTop
      (nhds ((pbsSystemMatrix A₁ A₂)⁻¹ *ᵥ pbsRhs A₁ b₁ b₂)) :=
  (forall_tendsto_pbsStep_iterate_iff_spectralRadius_lt_one hA₁ hSPD 1 b₁ b₂).mpr
    (spectralRadius_pbsIterMatrix_one_lt_one hA₁ hSPD) x₀

/-- **Sharpness at `α = 0`**: assuming `A₁.rank = Fintype.card n` and
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, `spectralRadius ℂ ((pbsIterMatrix A₁ A₂ 0).map
Complex.ofReal) < 1`, showing that `0 < α` in `\label{Thm1}` is a standing assumption rather
than a necessary condition for convergence. -/
theorem spectralRadius_pbsIterMatrix_zero_lt_one {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    spectralRadius ℂ ((pbsIterMatrix A₁ A₂ 0).map Complex.ofReal) < 1 := by
  by_cases hA₂ : A₂ = 0
  · subst hA₂
    rw [spectralRadius_pbsIterMatrix_eq_zero_of_zero hA₁ 0]
    exact zero_lt_one
  · rw [spectralRadius_pbsIterMatrix_lt_one_iff hA₁ hSPD hA₂ 0]
    have ⟨_, hμ_lt⟩ := pbsMuMax_mem_Ico hA₁ hSPD
    have hμ_pos : 0 < pbsMuMax A₁ A₂ := (pbsMuMax_pos_iff hA₁).mpr hA₂
    have hinv : 1 / 2 < 1 / (2 * pbsMuMax A₁ A₂) := by
      rw [div_lt_div_iff₀ two_pos (mul_pos two_pos hμ_pos)]
      nlinarith
    exact ⟨sub_neg.mpr hinv, add_pos zero_lt_one (one_div_pos.mpr hμ_pos)⟩

end WithDecidableQN

end Theorem1AndRemark1

/-! ### 4. Unconditional Convergence of the Xin–Meng Block Splittings (`BS1`–`BS3`) -/

section XinMengConvergence

section XinMengHelper

variable {p q n : Type*} [Fintype p] [Fintype q] [Fintype n]

private lemma norm_lt_one_of_sq_eigenpair_pbsQMatrix {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    {lam : ℂ} {x : n → ℂ} (hx : x ≠ 0) {w : q → ℂ}
    (hw : -(A₂.map Complex.ofReal *ᵥ x) = lam • w)
    (hPx : -(A₂ᵀ.map Complex.ofReal *ᵥ w) = lam • ((A₁ᵀ * A₁).map Complex.ofReal *ᵥ x)) :
    ‖lam‖ < 1 := by
  classical
  have hP := posDef_transpose_mul_self_of_rank hA₁
  have hPC : IsUnit ((A₁ᵀ * A₁).map Complex.ofReal) := isUnit_map_ofReal_iff.mpr hP.isUnit
  have hPCdet : IsUnit ((A₁ᵀ * A₁).map Complex.ofReal).det :=
    ((A₁ᵀ * A₁).map Complex.ofReal).isUnit_iff_isUnit_det.mp hPC
  have hAx : (A₂ᵀ * A₂).map Complex.ofReal *ᵥ x =
      (lam ^ 2) • ((A₁ᵀ * A₁).map Complex.ofReal *ᵥ x) := by
    have hPx' : A₂ᵀ.map Complex.ofReal *ᵥ w =
        -(lam • ((A₁ᵀ * A₁).map Complex.ofReal *ᵥ x)) := by
      linear_combination -hPx
    have h1 := congrArg (A₂ᵀ.map Complex.ofReal *ᵥ ·) hw
    rw [mulVec_neg, mulVec_smul, hPx', smul_neg, smul_smul, mulVec_mulVec,
      map_ofReal_mul_ofReal] at h1
    have h2 : -((A₂ᵀ * A₂).map Complex.ofReal *ᵥ x) =
        -((lam ^ 2) • ((A₁ᵀ * A₁).map Complex.ofReal *ᵥ x)) := by
      simpa [sq, neg_smul] using h1
    exact neg_inj.mp h2
  have hQx : (pbsQMatrix A₁ A₂).map Complex.ofReal *ᵥ x = (lam ^ 2) • x := by
    have hmul := congrArg (((A₁ᵀ * A₁).map Complex.ofReal)⁻¹ *ᵥ ·) hAx
    rw [mulVec_mulVec, inv_map_ofReal hP.isUnit, map_ofReal_mul_ofReal, ← pbsQMatrix_def] at hmul
    rw [mulVec_smul, mulVec_mulVec, ← inv_map_ofReal hP.isUnit, nonsing_inv_mul _ hPCdet,
      one_mulVec] at hmul
    exact hmul
  have ⟨him, hre0, hre1⟩ := pbsQMatrix_complex_eigenvalue_mem_Ico hA₁ hSPD hx hQx
  have hnorm_sq : ‖lam‖ ^ 2 < 1 := by
    rw [← norm_pow, show lam ^ 2 = ((lam ^ 2).re : ℂ) from Complex.ext rfl him,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre0]
    exact hre1
  nlinarith [norm_nonneg lam]

end XinMengHelper

variable {p q n : Type*} [Fintype p] [Fintype q] [Fintype n]
  [DecidableEq p] [DecidableEq q] [DecidableEq n]

private lemma spectralRadius_xinMeng_lt_one_of {M N : Matrix ((p ⊕ n) ⊕ q) ((p ⊕ n) ⊕ q) ℝ}
    (hM : IsUnit M)
    (h : ∀ (lam : ℂ) (u : p → ℂ) (x : n → ℂ) (w : q → ℂ),
      lam ≠ 0 → vec3 u x w ≠ 0 →
      N.map Complex.ofReal *ᵥ vec3 u x w = lam • (M.map Complex.ofReal *ᵥ vec3 u x w) →
      ‖lam‖ < 1) :
    spectralRadius ℂ ((splittingIterMatrix M N).map Complex.ofReal) < 1 := by
  rw [spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  intro lam v hv heig
  by_cases hlam0 : lam = 0
  · simp [hlam0]
  · obtain ⟨u, x, w, hveq⟩ : ∃ u x w, v = vec3 u x w :=
      ⟨fun i ↦ v (Sum.inl (Sum.inl i)), fun j ↦ v (Sum.inl (Sum.inr j)),
        fun k ↦ v (Sum.inr k), (vec3_surjective v).symm⟩
    rw [hveq] at hv heig
    rw [splittingIterMatrix_map_ofReal_mulVec_iff hM] at heig
    exact h lam u x w hlam0 hv heig

/-- **Unconditional convergence of Xin–Meng splitting (`\label{BS1}`)**: if
`A₁.rank = Fintype.card n` and `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, then the iteration matrix of
`\label{BS1}` has spectral radius strictly less than `1`. -/
theorem spectralRadius_xinMengIterMatrix₁_lt_one {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    spectralRadius ℂ ((splittingIterMatrix (xinMengM₁ A₁) (xinMengN₁ A₁ A₂)).map Complex.ofReal) <
      1 := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  have hM : IsUnit (xinMengM₁ (q := q) A₁) :=
    (isMatrixSplitting_xinMeng₁ A₁ A₂ hP.isUnit).isUnit
  refine spectralRadius_xinMeng_lt_one_of hM fun lam u x w hlam0 hv heig ↦ ?_
  rw [xinMengN₁_def, xinMengM₁_def, fromBlocks3_map, fromBlocks3_map] at heig
  simp only [map_ofReal_zero, map_ofReal_neg, map_ofReal_one, fromBlocks3_mulVec_vec3,
    vec3_smul, zero_mulVec, neg_mulVec, one_mulVec, add_zero, zero_add, vec3_ext_iff] at heig
  obtain ⟨h₁, h₂, h₃⟩ := heig
  have hx : x ≠ 0 := fun hx0 ↦ by
    rw [hx0, mulVec_zero, neg_zero] at h₁ h₃
    exact hv (vec3_eq_zero_iff.mpr ⟨(smul_eq_zero_iff_right hlam0).mp h₁.symm, hx0,
      (smul_eq_zero_iff_right hlam0).mp h₃.symm⟩)
  exact norm_lt_one_of_sq_eigenpair_pbsQMatrix hA₁ hSPD hx h₃ h₂

/-- **Global convergence of Xin–Meng splitting (`\label{BS1}`)**: if `A₁.rank = Fintype.card n` and
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, the stationary iteration of `\label{BS1}` converges to the exact
solution of `\label{EqBS}` for every right-hand side and initial guess. -/
theorem forall_tendsto_xinMengStep₁_iterate {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (b x₀ : (p ⊕ n) ⊕ q → ℝ) :
    Tendsto (fun k : ℕ ↦ (splittingStep (xinMengM₁ A₁) (xinMengN₁ A₁ A₂) b)^[k] x₀) atTop
      (nhds ((xinMengMatrix A₁ A₂)⁻¹ *ᵥ b)) := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  exact (forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one
    (isMatrixSplitting_xinMeng₁ A₁ A₂ hP.isUnit)
    ((isUnit_xinMengMatrix_iff A₁ A₂).mpr hSPD.isUnit)).mpr
    (spectralRadius_xinMengIterMatrix₁_lt_one hA₁ hSPD) b x₀

/-- **Unconditional convergence of Xin–Meng splitting (`\label{BS2}`)**: if
`A₁.rank = Fintype.card n` and `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, then the iteration matrix of
`\label{BS2}` has spectral radius strictly less than `1`. -/
theorem spectralRadius_xinMengIterMatrix₂_lt_one {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    spectralRadius ℂ
        ((splittingIterMatrix (xinMengM₂ A₁ A₂) (xinMengN₂ A₁ A₂)).map Complex.ofReal) <
      1 := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  have hPC : IsUnit ((A₁ᵀ * A₁).map Complex.ofReal) := isUnit_map_ofReal_iff.mpr hP.isUnit
  have hPCdet : IsUnit ((A₁ᵀ * A₁).map Complex.ofReal).det :=
    ((A₁ᵀ * A₁).map Complex.ofReal).isUnit_iff_isUnit_det.mp hPC
  have hM : IsUnit (xinMengM₂ A₁ A₂) := (isMatrixSplitting_xinMeng₂ A₁ A₂ hP.isUnit).isUnit
  refine spectralRadius_xinMeng_lt_one_of hM fun lam u x w hlam0 hv heig ↦ ?_
  rw [xinMengN₂_def, xinMengM₂_def, fromBlocks3_map, fromBlocks3_map] at heig
  simp only [map_ofReal_zero, map_ofReal_neg, map_ofReal_one, fromBlocks3_mulVec_vec3,
    vec3_smul, zero_mulVec, neg_mulVec, one_mulVec, add_zero, zero_add, vec3_ext_iff] at heig
  obtain ⟨h₁, h₂, h₃⟩ := heig
  have hx : x ≠ 0 := fun hx0 ↦ by
    rw [hx0, mulVec_zero, neg_zero] at h₁ h₃
    exact hv (vec3_eq_zero_iff.mpr ⟨(smul_eq_zero_iff_right hlam0).mp h₁.symm, hx0,
      (smul_eq_zero_iff_right hlam0).mp h₃.symm⟩)
  have hsum0 : (A₁ᵀ * A₁).map Complex.ofReal *ᵥ x + A₂ᵀ.map Complex.ofReal *ᵥ w = 0 :=
    (smul_eq_zero_iff_right hlam0).mp h₂.symm
  have hAx : (A₂ᵀ * A₂).map Complex.ofReal *ᵥ x =
      lam • ((A₁ᵀ * A₁).map Complex.ofReal *ᵥ x) := by
    have hmul := congrArg (A₂ᵀ.map Complex.ofReal *ᵥ ·) h₃
    rw [mulVec_neg, mulVec_mulVec, map_ofReal_mul_ofReal, mulVec_smul] at hmul
    have hneg : A₂ᵀ.map Complex.ofReal *ᵥ w = -((A₁ᵀ * A₁).map Complex.ofReal *ᵥ x) :=
      eq_neg_of_add_eq_zero_right hsum0
    rw [hneg, smul_neg] at hmul
    exact neg_inj.mp hmul
  have hQx : (pbsQMatrix A₁ A₂).map Complex.ofReal *ᵥ x = lam • x := by
    have hmul := congrArg (((A₁ᵀ * A₁).map Complex.ofReal)⁻¹ *ᵥ ·) hAx
    rw [mulVec_mulVec, inv_map_ofReal hP.isUnit, map_ofReal_mul_ofReal, ← pbsQMatrix_def] at hmul
    rw [mulVec_smul, mulVec_mulVec, ← inv_map_ofReal hP.isUnit, nonsing_inv_mul _ hPCdet,
      one_mulVec] at hmul
    exact hmul
  have ⟨him, hre0, hre1⟩ := pbsQMatrix_complex_eigenvalue_mem_Ico hA₁ hSPD hx hQx
  rw [show lam = (lam.re : ℂ) from Complex.ext rfl him, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hre0]
  exact hre1

/-- **Global convergence of Xin–Meng splitting (`\label{BS2}`)**: if `A₁.rank = Fintype.card n` and
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, the stationary iteration of `\label{BS2}` converges to the exact
solution of `\label{EqBS}` for every right-hand side and initial guess. -/
theorem forall_tendsto_xinMengStep₂_iterate {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (b x₀ : (p ⊕ n) ⊕ q → ℝ) :
    Tendsto (fun k : ℕ ↦ (splittingStep (xinMengM₂ A₁ A₂) (xinMengN₂ A₁ A₂) b)^[k] x₀) atTop
      (nhds ((xinMengMatrix A₁ A₂)⁻¹ *ᵥ b)) := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  exact (forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one
    (isMatrixSplitting_xinMeng₂ A₁ A₂ hP.isUnit)
    ((isUnit_xinMengMatrix_iff A₁ A₂).mpr hSPD.isUnit)).mpr
    (spectralRadius_xinMengIterMatrix₂_lt_one hA₁ hSPD) b x₀

/-- **Unconditional convergence of Xin–Meng splitting (`\label{BS3}`)**: if
`A₁.rank = Fintype.card n` and `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, then the iteration matrix of
`\label{BS3}` has spectral radius strictly less than `1`. -/
theorem spectralRadius_xinMengIterMatrix₃_lt_one {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    spectralRadius ℂ
        ((splittingIterMatrix (xinMengM₃ A₁) (xinMengN₃ (p := p) A₂)).map Complex.ofReal) <
      1 := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  have hM : IsUnit (xinMengM₃ (q := q) A₁) :=
    (isMatrixSplitting_xinMeng₃ A₁ A₂ hP.isUnit).isUnit
  refine spectralRadius_xinMeng_lt_one_of hM fun lam u x w hlam0 hv heig ↦ ?_
  rw [xinMengN₃_def, xinMengM₃_def, fromBlocks3_map, fromBlocks3_map] at heig
  simp only [map_ofReal_zero, map_ofReal_neg, map_ofReal_one, fromBlocks3_mulVec_vec3,
    vec3_smul, zero_mulVec, neg_mulVec, one_mulVec, add_zero, zero_add, vec3_ext_iff] at heig
  obtain ⟨h₁, h₂, h₃⟩ := heig
  have hx : x ≠ 0 := fun hx0 ↦ by
    rw [hx0, mulVec_zero, neg_zero] at h₃
    have hw0 : w = 0 := (smul_eq_zero_iff_right hlam0).mp h₃.symm
    rw [hx0, mulVec_zero, add_zero] at h₁
    exact hv (vec3_eq_zero_iff.mpr ⟨(smul_eq_zero_iff_right hlam0).mp h₁.symm, hx0, hw0⟩)
  exact norm_lt_one_of_sq_eigenpair_pbsQMatrix hA₁ hSPD hx h₃ h₂

/-- **Global convergence of Xin–Meng splitting (`\label{BS3}`)**: if `A₁.rank = Fintype.card n` and
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, the stationary iteration of `\label{BS3}` converges to the exact
solution of `\label{EqBS}` for every right-hand side and initial guess. -/
theorem forall_tendsto_xinMengStep₃_iterate {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (b x₀ : (p ⊕ n) ⊕ q → ℝ) :
    Tendsto (fun k : ℕ ↦ (splittingStep (xinMengM₃ A₁) (xinMengN₃ (p := p) A₂) b)^[k] x₀) atTop
      (nhds ((xinMengMatrix A₁ A₂)⁻¹ *ᵥ b)) := by
  have hP := posDef_transpose_mul_self_of_rank hA₁
  exact (forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one
    (isMatrixSplitting_xinMeng₃ A₁ A₂ hP.isUnit)
    ((isUnit_xinMengMatrix_iff A₁ A₂).mpr hSPD.isUnit)).mpr
    (spectralRadius_xinMengIterMatrix₃_lt_one hA₁ hSPD) b x₀

end XinMengConvergence

end Papers.arxiv_2507_16938
