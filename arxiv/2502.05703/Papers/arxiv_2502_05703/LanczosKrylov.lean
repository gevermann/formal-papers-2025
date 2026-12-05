module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear Inverse
   Problems", arXiv:2502.05703, https://arxiv.org/abs/2502.05703. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Papers.arxiv_2502_05703.GolubKahanBidiag

/-!
# Constructive Lanczos Bidiagonalization and Krylov Subspaces

Formalization of the Golub–Kahan–Lanczos bidiagonalization algorithm and its Krylov subspace
identifications from Section 2.2 ("Matrix-free sampling") of Daniela Calvetti and Erkki Somersalo,
*"Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear Inverse
Problems"* (`arXiv:2502.05703v1`):

1. **Constructive Lanczos state (`lanczosState`)**: iterative generator for
   `(u_j, v_j, β_{j+1}, α_j)` along with projections `lanczosU`, `lanczosV`, `lanczosBeta`,
   `lanczosAlpha`, step equations, and basis matrices `lanczosUMat` and `lanczosVMat`.
2. **Unconditional 3-term and matrix recurrences**: `mulVec_lanczosV`,
   `transpose_mulVec_lanczosU_succ`, `mul_lanczosVMat`, and `transpose_mul_lanczosUMat`.
3. **Orthonormality, Golub–Kahan realization, and Krylov spans**: inductive orthonormality under
   non-breakdown (`lanczos_orthonormal`), realization of `IsPaperGolubKahan` and
   `Matrix.IsGolubKahanBidiag`, and exact equalities with `K_l(b, A * Aᵀ)` and
   `K_l(Aᵀ *ᵥ b, Aᵀ * A)`.

## Main declarations

* `Papers.«arxiv-2502.05703».{lanczosState, lanczosU, lanczosV, lanczosBeta, lanczosAlpha,
  lanczosUMat, lanczosVMat}`
* `Papers.«arxiv-2502.05703».{mulVec_lanczosV, transpose_mulVec_lanczosU_succ, mul_lanczosVMat,
  transpose_mul_lanczosUMat}`
* `Papers.«arxiv-2502.05703».{lanczos_orthonormal, isPaperGolubKahan_lanczos,
  isGolubKahanBidiag_lanczos, span_col_lanczosUMat_eq_krylovSubspace,
  span_col_lanczosVMat_eq_krylovSubspace}`

## Source correspondence

Corresponds to `FastGaussianSampler.tex` (`arXiv:2502.05703v1`),
Section 2.2 ("Matrix-free sampling", Lanczos algorithm and Krylov subspace spans):
* `lanczosState`, `lanczosUMat`, `lanczosVMat`, `lanczos_orthonormal`,
  `isPaperGolubKahan_lanczos`, `isGolubKahanBidiag_lanczos`,
  `span_col_lanczosUMat_eq_krylovSubspace`, `span_col_lanczosVMat_eq_krylovSubspace`.
-/

@[expose] public section

namespace Papers.arxiv_2502_05703

open Finset Matrix

private lemma norm_toLp_sq {k : ℕ} (x : Fin k → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma norm_toLp_eq_zero_iff {k : ℕ} {x : Fin k → ℝ} :
    ‖WithLp.toLp 2 x‖ = 0 ↔ x = 0 := by
  rw [norm_eq_zero]
  exact ⟨fun h ↦ funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v i) h,
    fun h ↦ by subst h; rfl⟩

/-! ### Constructive Lanczos bidiagonalization and Krylov subspaces -/

section LanczosAlgorithm

/-- Recursive Lanczos bidiagonalization state at 0-based index `j : ℕ`, returning
`(u_j, v_j, β_{j+1}, α_j)` in 1-based paper indexing (so `β` at `j = 0` is `β₁ = ‖b‖`,
and `β` at `j + 1` is `β_{j+2} = ‖A *ᵥ v_j - α_j • u_j‖`). -/
noncomputable def lanczosState {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ℕ → (Fin m → ℝ) × (Fin n → ℝ) × ℝ × ℝ
  | 0 =>
    let β₁ := ‖WithLp.toLp 2 b‖
    let u₀ := if β₁ = 0 then 0 else β₁⁻¹ • b
    let w₀ := Aᵀ *ᵥ u₀
    let α₀ := ‖WithLp.toLp 2 w₀‖
    let v₀ := if α₀ = 0 then 0 else α₀⁻¹ • w₀
    (u₀, v₀, β₁, α₀)
  | j + 1 =>
    let (uPrev, vPrev, _, αPrev) := lanczosState A b j
    let uTilde := A *ᵥ vPrev - αPrev • uPrev
    let βNext := ‖WithLp.toLp 2 uTilde‖
    let uNext := if βNext = 0 then 0 else βNext⁻¹ • uTilde
    let vTilde := Aᵀ *ᵥ uNext - βNext • vPrev
    let αNext := ‖WithLp.toLp 2 vTilde‖
    let vNext := if αNext = 0 then 0 else αNext⁻¹ • vTilde
    (uNext, vNext, βNext, αNext)

/-- The `j`-th left Lanczos vector `u_j : Fin m → ℝ` (`u^{(j+1)}` in 1-based notation). -/
noncomputable def lanczosU {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (j : ℕ) : Fin m → ℝ := (lanczosState A b j).1

/-- Definitional expansion of `lanczosU`. -/
theorem lanczosU_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (j : ℕ) :
    lanczosU A b j = (lanczosState A b j).1 := rfl

/-- The `j`-th right Lanczos vector `v_j : Fin n → ℝ` (`v^{(j+1)}` in 1-based notation). -/
noncomputable def lanczosV {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (j : ℕ) : Fin n → ℝ := (lanczosState A b j).2.1

/-- Definitional expansion of `lanczosV`. -/
theorem lanczosV_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (j : ℕ) :
    lanczosV A b j = (lanczosState A b j).2.1 := rfl

/-- The `j`-th Lanczos subdiagonal coefficient `β_{j+1}` (`lanczosBeta A b 0 = ‖b‖`). -/
noncomputable def lanczosBeta {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (j : ℕ) : ℝ := (lanczosState A b j).2.2.1

/-- Definitional expansion of `lanczosBeta`. -/
theorem lanczosBeta_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (j : ℕ) :
    lanczosBeta A b j = (lanczosState A b j).2.2.1 := rfl

/-- The `j`-th Lanczos diagonal coefficient `α_{j+1}`. -/
noncomputable def lanczosAlpha {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (j : ℕ) : ℝ := (lanczosState A b j).2.2.2

/-- Definitional expansion of `lanczosAlpha`. -/
theorem lanczosAlpha_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (j : ℕ) :
    lanczosAlpha A b j = (lanczosState A b j).2.2.2 := rfl

/-- Initial subdiagonal scaling `lanczosBeta A b 0 = ‖b‖`. -/
theorem lanczosBeta_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    lanczosBeta A b 0 = ‖WithLp.toLp 2 b‖ := rfl

/-- Initial left Lanczos vector `lanczosU A b 0`. -/
theorem lanczosU_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    lanczosU A b 0 = if lanczosBeta A b 0 = 0 then 0 else (lanczosBeta A b 0)⁻¹ • b := rfl

/-- Initial diagonal scaling `lanczosAlpha A b 0 = ‖Aᵀ *ᵥ lanczosU A b 0‖`. -/
theorem lanczosAlpha_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    lanczosAlpha A b 0 = ‖WithLp.toLp 2 (Aᵀ *ᵥ lanczosU A b 0)‖ := rfl

/-- Initial right Lanczos vector `lanczosV A b 0`. -/
theorem lanczosV_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    lanczosV A b 0 = if lanczosAlpha A b 0 = 0 then 0
      else (lanczosAlpha A b 0)⁻¹ • (Aᵀ *ᵥ lanczosU A b 0) := rfl

/-- Recurrence for `lanczosBeta A b (j + 1)`. -/
theorem lanczosBeta_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (j : ℕ) :
    lanczosBeta A b (j + 1) =
      ‖WithLp.toLp 2 (A *ᵥ lanczosV A b j - lanczosAlpha A b j • lanczosU A b j)‖ := rfl

/-- Recurrence for `lanczosU A b (j + 1)`. -/
theorem lanczosU_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (j : ℕ) :
    lanczosU A b (j + 1) = if lanczosBeta A b (j + 1) = 0 then 0
      else (lanczosBeta A b (j + 1))⁻¹ •
        (A *ᵥ lanczosV A b j - lanczosAlpha A b j • lanczosU A b j) := rfl

/-- Recurrence for `lanczosAlpha A b (j + 1)`. -/
theorem lanczosAlpha_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (j : ℕ) :
    lanczosAlpha A b (j + 1) =
      ‖WithLp.toLp 2 (Aᵀ *ᵥ lanczosU A b (j + 1) - lanczosBeta A b (j + 1) • lanczosV A b j)‖ :=
  rfl

/-- Recurrence for `lanczosV A b (j + 1)`. -/
theorem lanczosV_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (j : ℕ) :
    lanczosV A b (j + 1) = if lanczosAlpha A b (j + 1) = 0 then 0
      else (lanczosAlpha A b (j + 1))⁻¹ •
        (Aᵀ *ᵥ lanczosU A b (j + 1) - lanczosBeta A b (j + 1) • lanczosV A b j) := rfl

/-- Matrix `U_k ∈ ℝ^{m × k}` whose columns are the first `k` left Lanczos vectors. -/
noncomputable def lanczosUMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (k : ℕ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin k) ↦ lanczosU A b j i

/-- Definitional expansion of `lanczosUMat`. -/
theorem lanczosUMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    lanczosUMat A b k = Matrix.of fun (i : Fin m) (j : Fin k) ↦ lanczosU A b j i := rfl

@[simp, grind =] theorem lanczosUMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (k : ℕ) (i : Fin m) (j : Fin k) :
    lanczosUMat A b k i j = lanczosU A b j i := rfl

@[simp, grind =] theorem lanczosUMat_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (k : ℕ) (j : Fin k) : (lanczosUMat A b k).col j = lanczosU A b j := rfl

@[simp, grind =] theorem lanczosUMat_submatrix_castSucc {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (l : ℕ) :
    (lanczosUMat A b (l + 1)).submatrix id Fin.castSucc = lanczosUMat A b l := by ext i j; rfl

/-- Matrix `V_k ∈ ℝ^{n × k}` whose columns are the first `k` right Lanczos vectors. -/
noncomputable def lanczosVMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun (i : Fin n) (j : Fin k) ↦ lanczosV A b j i

/-- Definitional expansion of `lanczosVMat`. -/
theorem lanczosVMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    lanczosVMat A b k = Matrix.of fun (i : Fin n) (j : Fin k) ↦ lanczosV A b j i := rfl

@[simp, grind =] theorem lanczosVMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (k : ℕ) (i : Fin n) (j : Fin k) :
    lanczosVMat A b k i j = lanczosV A b j i := rfl

@[simp, grind =] theorem lanczosVMat_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (k : ℕ) (j : Fin k) : (lanczosVMat A b k).col j = lanczosV A b j := rfl

private lemma norm_smul_normalized {k : ℕ} (w : Fin k → ℝ) :
    ‖WithLp.toLp 2 w‖ • (if ‖WithLp.toLp 2 w‖ = 0 then (0 : Fin k → ℝ)
      else (‖WithLp.toLp 2 w‖)⁻¹ • w) = w := by
  by_cases hw : ‖WithLp.toLp 2 w‖ = 0
  · rw [ite_eq_left hw, hw, zero_smul, (norm_toLp_eq_zero_iff.mp hw).symm]
  · rw [ite_eq_right hw, smul_smul, mul_inv_cancel₀ hw, one_smul]

private lemma dotProduct_normalized_self {k : ℕ} {w : Fin k → ℝ}
    (hw : ‖WithLp.toLp 2 w‖ ≠ 0) :
    (‖WithLp.toLp 2 w‖⁻¹ • w) ⬝ᵥ (‖WithLp.toLp 2 w‖⁻¹ • w) = 1 := by
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← norm_toLp_sq]
  field_simp [hw]

/-- Unconditional initial alignment `β₁ • u₀ = b`. -/
theorem lanczosBeta_zero_smul_lanczosU_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : lanczosBeta A b 0 • lanczosU A b 0 = b := norm_smul_normalized b

/-- Unconditional first right-vector alignment `α₀ • v₀ = Aᵀ *ᵥ u₀`. -/
theorem lanczosAlpha_zero_smul_lanczosV_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : lanczosAlpha A b 0 • lanczosV A b 0 = Aᵀ *ᵥ lanczosU A b 0 :=
  norm_smul_normalized (Aᵀ *ᵥ lanczosU A b 0)

/-- Unconditional 3-term forward recurrence `A *ᵥ v_j = α_j • u_j + β_{j+1} • u_{j+1}`. -/
theorem mulVec_lanczosV {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (j : ℕ) :
    A *ᵥ lanczosV A b j =
      lanczosAlpha A b j • lanczosU A b j + lanczosBeta A b (j + 1) • lanczosU A b (j + 1) := by
  have h := norm_smul_normalized (A *ᵥ lanczosV A b j - lanczosAlpha A b j • lanczosU A b j)
  change lanczosBeta A b (j + 1) • lanczosU A b (j + 1) =
    A *ᵥ lanczosV A b j - lanczosAlpha A b j • lanczosU A b j at h
  rw [h, add_sub_cancel]

/-- Unconditional 3-term adjoint recurrence
`Aᵀ *ᵥ u_{j+1} = β_{j+1} • v_j + α_{j+1} • v_{j+1}`. -/
theorem transpose_mulVec_lanczosU_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (j : ℕ) :
    Aᵀ *ᵥ lanczosU A b (j + 1) =
      lanczosBeta A b (j + 1) • lanczosV A b j +
        lanczosAlpha A b (j + 1) • lanczosV A b (j + 1) := by
  have h :=
    norm_smul_normalized (Aᵀ *ᵥ lanczosU A b (j + 1) - lanczosBeta A b (j + 1) • lanczosV A b j)
  change lanczosAlpha A b (j + 1) • lanczosV A b (j + 1) =
    Aᵀ *ᵥ lanczosU A b (j + 1) - lanczosBeta A b (j + 1) • lanczosV A b j at h
  rw [h, add_sub_cancel]

/-- Unconditional forward matrix recurrence `A * V_l = U_{l+1} * B_l` for `lanczosUMat`,
`lanczosVMat`, and `rectLowerBidiag`. -/
theorem mul_lanczosVMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (l : ℕ) :
    A * lanczosVMat A b l =
      lanczosUMat A b (l + 1) *
        rectLowerBidiag (fun j : Fin l ↦ lanczosAlpha A b j)
          (fun j : Fin (l - 1) ↦ lanczosBeta A b ((j : ℕ) + 1)) (lanczosBeta A b l) := by
  ext i j
  have hjlt := j.isLt
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hcol : (∑ k : Fin n, A i k * lanczosVMat A b l k j) =
      lanczosAlpha A b j * lanczosU A b j i + lanczosBeta A b (j + 1) * lanczosU A b (j + 1) i := by
    simpa only [mulVec, dotProduct, lanczosVMat_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      using congrFun (mulVec_lanczosV A b j) i
  rw [hcol]
  by_cases h : (j : ℕ) + 1 < l
  · let j1 : Fin l := ⟨(j : ℕ) + 1, h⟩
    have hne : j ≠ j1 := fun e ↦ by have := congrArg Fin.val e; dsimp [j1] at this; omega
    have hsum : (∑ r : Fin l, lanczosUMat A b (l + 1) i r.castSucc *
        rectLowerBidiag (fun k : Fin l ↦ lanczosAlpha A b k)
          (fun k : Fin (l - 1) ↦ lanczosBeta A b ((k : ℕ) + 1)) (lanczosBeta A b l)
          r.castSucc j) =
        lanczosAlpha A b j * lanczosU A b j i +
          lanczosBeta A b (j + 1) * lanczosU A b (j + 1) i := by
      rw [← Finset.sum_filter_of_ne (p := fun r : Fin l ↦ r = j ∨ r = j1) fun r _ hr ↦ by
          by_contra hmem; push Not at hmem
          exact hr (by rw [rectLowerBidiag_apply_ne _ _ _ ⟨fun e ↦ hmem.1 (Fin.ext e),
            fun e ↦ hmem.2 (Fin.ext (by dsimp [j1]; exact e))⟩, mul_zero]),
        show (Finset.univ : Finset (Fin l)).filter (fun r : Fin l ↦ r = j ∨ r = j1) = {j, j1} by
          ext r; simp, Finset.sum_pair hne]
      simp only [lanczosUMat_apply, Fin.val_castSucc, rectLowerBidiag_apply_castSucc]
      rw [rectLowerBidiag_apply_of_eq_add_one_lt _ _ _ (by rfl) h]; dsimp only [j1]; ring
    rw [hsum, rectLowerBidiag_apply_last_of_ne _ _ _ (Nat.ne_of_lt h), mul_zero, add_zero]
  · have hl0 : 0 < l := Nat.zero_lt_of_lt hjlt
    have hjeq : j = ⟨l - 1, Nat.sub_one_lt_of_lt hl0⟩ := Fin.ext (by dsimp; omega)
    have hsum : (∑ r : Fin l, lanczosUMat A b (l + 1) i r.castSucc *
        rectLowerBidiag (fun k : Fin l ↦ lanczosAlpha A b k)
          (fun k : Fin (l - 1) ↦ lanczosBeta A b ((k : ℕ) + 1)) (lanczosBeta A b l)
          r.castSucc j) = lanczosAlpha A b j * lanczosU A b j i := by
      rw [Finset.sum_eq_single j]
      · simp only [lanczosUMat_apply, Fin.val_castSucc, rectLowerBidiag_apply_castSucc]; ring
      · intro r _ hr
        rw [rectLowerBidiag_apply_ne _ _ _ ⟨fun e ↦ hr (Fin.ext e),
          by simp only [Fin.val_castSucc]; omega⟩, mul_zero]
      · intro hc; exact absurd (Finset.mem_univ j) hc
    rw [hsum, hjeq, rectLowerBidiag_apply_last _ _ _ hl0, lanczosUMat_apply, Fin.val_last]
    have hjl : (l - 1) + 1 = l := by omega
    simp only [hjl]; ring

/-- Unconditional adjoint matrix recurrence `Aᵀ * U_{l+1} = V_l * B_lᵀ + α_l • v_l e_{l+1}ᵀ` for
`lanczosUMat`, `lanczosVMat`, and `rectLowerBidiag`. -/
theorem transpose_mul_lanczosUMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (l : ℕ) :
    Aᵀ * lanczosUMat A b (l + 1) =
      lanczosVMat A b l *
        (rectLowerBidiag (fun j : Fin l ↦ lanczosAlpha A b j)
          (fun j : Fin (l - 1) ↦ lanczosBeta A b ((j : ℕ) + 1)) (lanczosBeta A b l))ᵀ +
      lanczosAlpha A b l • vecMulVec (lanczosV A b l) (Pi.single (Fin.last l) 1) := by
  ext i c
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul,
    show (∑ k : Fin m, Aᵀ i k * lanczosUMat A b (l + 1) k c) = (Aᵀ *ᵥ lanczosU A b c) i from rfl]
  cases c using Fin.cases with
  | zero =>
    have h0 := congrFun (lanczosAlpha_zero_smul_lanczosV_zero A b) i
    simp only [Pi.smul_apply, smul_eq_mul, Fin.val_zero] at h0 ⊢; rw [← h0]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp [Fin.last]
    · have hne : (0 : Fin (l + 1)) ≠ Fin.last l := Fin.ext_iff.ne.mpr (Nat.ne_of_lt hl)
      rw [Pi.single_eq_of_ne hne, mul_zero, mul_zero, add_zero, Finset.sum_eq_single ⟨0, hl⟩]
      · simp only [lanczosVMat_apply, Matrix.transpose_apply]
        rw [show (0 : Fin (l + 1)) = (⟨0, hl⟩ : Fin l).castSucc from rfl,
          rectLowerBidiag_apply_castSucc]; ring
      · intro r _ hr; rw [Matrix.transpose_apply, rectLowerBidiag_apply_ne _ _ _
          ⟨fun e ↦ hr (Fin.ext e.symm), by simp⟩, mul_zero]
      · intro hc; exact absurd (Finset.mem_univ _) hc
  | succ c' =>
    have hc'lt := c'.isLt
    have hstep := congrFun (transpose_mulVec_lanczosU_succ A b c') i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.val_succ] at hstep ⊢; rw [hstep]
    by_cases hlast : (c' : ℕ) + 1 = l
    · have hc_last : c'.succ = Fin.last l := Fin.ext (by simp [hlast])
      have hl : 0 < l := by omega
      let c0 : Fin l := ⟨c', by omega⟩
      rw [hc_last, Pi.single_eq_same, mul_one, Finset.sum_eq_single c0]
      · simp only [lanczosVMat_apply, Matrix.transpose_apply, c0, hlast]
        have heq : (⟨l - 1, Nat.sub_one_lt_of_lt hl⟩ : Fin l) = ⟨c', by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [← heq, rectLowerBidiag_apply_last _ _ _ hl]; simp only [← hlast]; ring
      · intro r _ hr; rw [Matrix.transpose_apply, rectLowerBidiag_apply_last_of_ne _ _ _
          (fun e ↦ hr (Fin.ext (by dsimp [c0]; omega))), mul_zero]
      · intro hc; exact absurd (Finset.mem_univ c0) hc
    · have hne_last : c'.succ ≠ Fin.last l := fun e ↦ hlast (by simpa using congrArg Fin.val e)
      have hlt : (c' : ℕ) + 1 < l := by omega
      let j0 : Fin l := ⟨c', by omega⟩; let j1 : Fin l := ⟨(c' : ℕ) + 1, hlt⟩
      have hne01 : j0 ≠ j1 := fun e ↦ by have := congrArg Fin.val e; dsimp [j0, j1] at this; omega
      rw [Pi.single_eq_of_ne hne_last, mul_zero, mul_zero, add_zero,
        ← Finset.sum_filter_of_ne (p := fun r : Fin l ↦ r = j0 ∨ r = j1) fun r _ hr ↦ by
          by_contra hmem; push Not at hmem; rw [Matrix.transpose_apply] at hr
          exact hr (by rw [rectLowerBidiag_apply_ne _ _ _
            ⟨fun e ↦ hmem.2 (Fin.ext (by simpa [j1] using e.symm)),
              fun e ↦ hmem.1 (Fin.ext (by simp only [Fin.val_succ] at e; dsimp [j0]; omega))⟩,
            mul_zero]),
        show (Finset.univ : Finset (Fin l)).filter (fun r : Fin l ↦ r = j0 ∨ r = j1) = {j0, j1} by
          ext r; simp, Finset.sum_pair hne01]
      simp only [lanczosVMat_apply, Matrix.transpose_apply, j0, j1]
      rw [rectLowerBidiag_apply_of_eq_add_one_lt _ _ _ (by simp) hlt]
      have hdiag : c'.succ = j1.castSucc := Fin.ext (by simp [j1])
      rw [hdiag, rectLowerBidiag_apply_castSucc]; dsimp only [j1]; ring

/-- Inductive orthonormality invariant for the Lanczos bidiagonalization algorithm: under
`∀ j ≤ k, lanczosBeta A b j ≠ 0` and `∀ j < k, lanczosAlpha A b j ≠ 0`, `u_0..u_k` are
orthonormal, `v_0..v_{k-1}` are orthonormal, `v_k` is orthogonal to `v_0..v_{k-1}`, and either
`α_k = 0` or `v_k ⬝ᵥ v_k = 1`. -/
theorem lanczos_orthonormal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ∀ k : ℕ, (∀ j ≤ k, lanczosBeta A b j ≠ 0) → (∀ j < k, lanczosAlpha A b j ≠ 0) →
      (∀ i ≤ k, ∀ j ≤ k, lanczosU A b i ⬝ᵥ lanczosU A b j = if i = j then 1 else 0) ∧
      (∀ i < k, ∀ j < k, lanczosV A b i ⬝ᵥ lanczosV A b j = if i = j then 1 else 0) ∧
      (∀ i < k, lanczosV A b i ⬝ᵥ lanczosV A b k = 0) ∧
      (lanczosAlpha A b k = 0 ∨ lanczosV A b k ⬝ᵥ lanczosV A b k = 1)
  | 0, hβ, _ => by
    have hβ0 : lanczosBeta A b 0 ≠ 0 := hβ 0 le_rfl
    have hβ0' : ‖WithLp.toLp 2 b‖ ≠ 0 := hβ0
    have hu0 : lanczosU A b 0 ⬝ᵥ lanczosU A b 0 = 1 := by
      rw [lanczosU_zero, ite_eq_right hβ0, lanczosBeta_zero]; exact dotProduct_normalized_self hβ0'
    refine ⟨fun i hi j hj ↦ ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i),
      fun i hi ↦ absurd hi (Nat.not_lt_zero i), ?_⟩
    · obtain rfl := Nat.le_zero.mp hi; obtain rfl := Nat.le_zero.mp hj; simpa using hu0
    · by_cases hα0 : lanczosAlpha A b 0 = 0
      · exact Or.inl hα0
      · have hα0' : ‖WithLp.toLp 2 (Aᵀ *ᵥ lanczosU A b 0)‖ ≠ 0 := hα0
        right; rw [lanczosV_zero, ite_eq_right hα0, lanczosAlpha_zero]
        exact dotProduct_normalized_self hα0'
  | k + 1, hβ, hα => by
    obtain ⟨ihU, ihV, ihVnext, ihNorm⟩ :=
      lanczos_orthonormal A b k (fun j hj ↦ hβ j (Nat.le_succ_of_le hj))
        (fun j hj ↦ hα j (Nat.lt_succ_of_lt hj))
    have hvk_self : lanczosV A b k ⬝ᵥ lanczosV A b k = 1 :=
      ihNorm.resolve_left (hα k (Nat.lt_succ_self k))
    have hVk : ∀ i ≤ k, ∀ j ≤ k,
        lanczosV A b i ⬝ᵥ lanczosV A b j = if i = j then 1 else 0 := fun i hi j hj ↦ by
      rcases eq_or_lt_of_le hi with rfl | hi_lt <;> rcases eq_or_lt_of_le hj with rfl | hj_lt
      · simpa using hvk_self
      · rw [ite_eq_right hj_lt.ne', dotProduct_comm]; exact ihVnext j hj_lt
      · rw [ite_eq_right hi_lt.ne]; exact ihVnext i hi_lt
      · exact ihV i hi_lt j hj_lt
    have hβk1 : lanczosBeta A b (k + 1) ≠ 0 := hβ (k + 1) le_rfl
    have hβk1' :
        ‖WithLp.toLp 2 (A *ᵥ lanczosV A b k - lanczosAlpha A b k • lanczosU A b k)‖ ≠ 0 := hβk1
    have hu_orth : ∀ i ≤ k, lanczosU A b i ⬝ᵥ lanczosU A b (k + 1) = 0 := fun i hi ↦ by
      rw [lanczosU_succ, ite_eq_right hβk1, dotProduct_smul, smul_eq_mul]
      suffices hzero : lanczosU A b i ⬝ᵥ
          (A *ᵥ lanczosV A b k - lanczosAlpha A b k • lanczosU A b k) = 0 by rw [hzero, mul_zero]
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
        show lanczosU A b i ᵥ* A = Aᵀ *ᵥ lanczosU A b i by rw [← mulVec_transpose]]
      cases i with
      | zero =>
        rw [← lanczosAlpha_zero_smul_lanczosV_zero A b, smul_dotProduct, smul_eq_mul,
          hVk 0 (Nat.zero_le k) k le_rfl, ihU 0 (Nat.zero_le k) k le_rfl]
        by_cases h0k : 0 = k
        · subst h0k; rw [ite_eq_left rfl]; ring
        · rw [ite_eq_right h0k]; ring
      | succ r =>
        have hrk : r < k := Nat.lt_of_succ_le hi
        rw [transpose_mulVec_lanczosU_succ A b r, add_dotProduct, smul_dotProduct, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, hVk r hrk.le k le_rfl, hVk (r + 1) hi k le_rfl,
          ihU (r + 1) hi k le_rfl, ite_eq_right hrk.ne]
        by_cases h1 : r + 1 = k
        · rw [ite_eq_left h1, h1]; ring
        · rw [ite_eq_right h1]; ring
    have huk1_self : lanczosU A b (k + 1) ⬝ᵥ lanczosU A b (k + 1) = 1 := by
      rw [lanczosU_succ, ite_eq_right hβk1, lanczosBeta_succ]
      exact dotProduct_normalized_self hβk1'
    have hUk1 : ∀ i ≤ k + 1, ∀ j ≤ k + 1,
        lanczosU A b i ⬝ᵥ lanczosU A b j = if i = j then 1 else 0 := fun i hi j hj ↦ by
      rcases eq_or_lt_of_le hi with rfl | hi_lt <;> rcases eq_or_lt_of_le hj with rfl | hj_lt
      · simpa using huk1_self
      · rw [ite_eq_right hj_lt.ne', dotProduct_comm]; exact hu_orth j (Nat.lt_succ_iff.mp hj_lt)
      · rw [ite_eq_right hi_lt.ne]; exact hu_orth i (Nat.lt_succ_iff.mp hi_lt)
      · exact ihU i (Nat.lt_succ_iff.mp hi_lt) j (Nat.lt_succ_iff.mp hj_lt)
    have hv_orth : ∀ i < k + 1, lanczosV A b i ⬝ᵥ lanczosV A b (k + 1) = 0 := fun i hi ↦ by
      have hi' : i ≤ k := Nat.lt_succ_iff.mp hi
      by_cases hαk1 : lanczosAlpha A b (k + 1) = 0
      · rw [lanczosV_succ, ite_eq_left hαk1, dotProduct_zero]
      · rw [lanczosV_succ, ite_eq_right hαk1, dotProduct_smul, smul_eq_mul]
        suffices hzero : lanczosV A b i ⬝ᵥ
            (Aᵀ *ᵥ lanczosU A b (k + 1) - lanczosBeta A b (k + 1) • lanczosV A b k) = 0 by
          rw [hzero, mul_zero]
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
          show lanczosV A b i ᵥ* Aᵀ = A *ᵥ lanczosV A b i by
            rw [← mulVec_transpose, transpose_transpose],
          mulVec_lanczosV A b i, add_dotProduct, smul_dotProduct, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, hUk1 i (Nat.le_succ_of_le hi') (k + 1) le_rfl,
          hUk1 (i + 1) (Nat.succ_le_succ hi') (k + 1) le_rfl, hVk i hi' k le_rfl,
          ite_eq_right hi.ne]
        by_cases hik : i = k
        · subst hik; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
        · have hi1 : i + 1 ≠ k + 1 := fun e ↦ hik (by omega)
          rw [ite_eq_right hi1, ite_eq_right hik]; ring
    refine ⟨hUk1, fun i hi j hj ↦ hVk i (Nat.lt_succ_iff.mp hi) j (Nat.lt_succ_iff.mp hj),
      hv_orth, ?_⟩
    by_cases hαk1 : lanczosAlpha A b (k + 1) = 0
    · exact Or.inl hαk1
    · have hαk1' : ‖WithLp.toLp 2
          (Aᵀ *ᵥ lanczosU A b (k + 1) - lanczosBeta A b (k + 1) • lanczosV A b k)‖ ≠ 0 := hαk1
      right; rw [lanczosV_succ, ite_eq_right hαk1, lanczosAlpha_succ]
      exact dotProduct_normalized_self hαk1'

/-- Under non-breakdown (`∀ j < l, α_j ≠ 0` and `∀ j ≤ l, β_j ≠ 0`), the constructive Lanczos
matrices satisfy `IsPaperGolubKahan`. -/
theorem isPaperGolubKahan_lanczos {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hα : ∀ j < l, lanczosAlpha A b j ≠ 0) (hβ : ∀ j ≤ l, lanczosBeta A b j ≠ 0) :
    IsPaperGolubKahan A b (lanczosUMat A b (l + 1)) (lanczosVMat A b l)
      (fun j : Fin l ↦ lanczosAlpha A b j) (lanczosBeta A b 0)
      (fun j : Fin (l - 1) ↦ lanczosBeta A b ((j : ℕ) + 1))
      (lanczosBeta A b l) (lanczosAlpha A b l) (lanczosV A b l) := by
  obtain ⟨hU, hV, hVnext, hNorm⟩ := lanczos_orthonormal A b l hβ hα
  refine ⟨?_, ?_, ?_, ?_, ?_, hNorm, mul_lanczosVMat A b l, transpose_mul_lanczosUMat A b l⟩
  · ext i j; simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct, Fin.val_inj] using
      hU i (Nat.le_of_lt_succ i.isLt) j (Nat.le_of_lt_succ j.isLt)
  · ext i j; simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct, Fin.val_inj] using
      hV i i.isLt j j.isLt
  · rw [lanczosUMat_col, Fin.val_zero]; exact lanczosBeta_zero_smul_lanczosU_zero A b
  · intro hl; rw [lanczosVMat_col, lanczosUMat_col, Fin.val_zero]
    exact lanczosAlpha_zero_smul_lanczosV_zero A b
  · ext i; simpa [mulVec, dotProduct] using hVnext i i.isLt

/-- Under non-breakdown, the constructive Lanczos matrices also satisfy `Matrix.IsGolubKahanBidiag`
with `uNext = lanczosU A b l`. -/
theorem isGolubKahanBidiag_lanczos {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hα : ∀ j < l, lanczosAlpha A b j ≠ 0) (hβ : ∀ j ≤ l, lanczosBeta A b j ≠ 0) :
    Matrix.IsGolubKahanBidiag A b (lanczosUMat A b l) (lanczosVMat A b l)
      (fun j : Fin l ↦ lanczosAlpha A b j) (lanczosBeta A b 0)
      (fun j : Fin (l - 1) ↦ lanczosBeta A b ((j : ℕ) + 1))
      (lanczosBeta A b l) (lanczosU A b l) := by
  simpa [lanczosUMat_submatrix_castSucc, lanczosUMat_col] using
    (isPaperGolubKahan_lanczos A b hα hβ).isGolubKahanBidiag

private lemma mem_krylovSubspace_map {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : Module.End R M) (v : M) {k : ℕ} {x : M} (hx : x ∈ f.krylovSubspace v k) :
    f x ∈ f.krylovSubspace v (k + 1) := by
  rw [Module.End.krylovSubspace_def] at hx ⊢
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨i, hi, rfl⟩
  refine Submodule.subset_span ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩; dsimp only; rw [pow_succ']; rfl

private lemma span_seq_eq_krylovSubspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : Module.End ℝ E) (w : E) (q : ℕ → E) (l : ℕ) (c₀ a₀ b₀ : ℝ) (a b c : ℕ → ℝ)
    (hw : w = c₀ • q 0) (h0 : M (q 0) = a₀ • q 0 + b₀ • q 1)
    (hsucc : ∀ r : ℕ, M (q (r + 1)) = a r • q r + b r • q (r + 1) + c r • q (r + 2))
    (hc₀ : 0 < l → c₀ ≠ 0) (hb₀ : 1 < l → b₀ ≠ 0) (hc : ∀ r : ℕ, r + 2 < l → c r ≠ 0) :
    Submodule.span ℝ (Set.range fun j : Fin l ↦ q j) = M.krylovSubspace w l := by
  have hmem : ∀ j < l, q j ∈ M.krylovSubspace w (j + 1) := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj; rcases j with _ | _ | r
      · have hfin := Submodule.smul_mem _ c₀⁻¹ (show c₀ • q 0 ∈ M.krylovSubspace w 1 by
          rw [← hw]; exact Module.End.mem_krylovSubspace_self (le_refl 1))
        rwa [smul_smul, inv_mul_cancel₀ (hc₀ hj), one_smul] at hfin
      · have hq0 := ih 0 (by omega) (by omega)
        have hsub := sub_mem (mem_krylovSubspace_map M w hq0)
          (Submodule.smul_mem _ a₀ (M.krylovSubspace_mono w (by omega : 1 ≤ 2) hq0))
        rw [h0, add_sub_cancel_left] at hsub
        have hfin := Submodule.smul_mem _ b₀⁻¹ hsub
        rwa [smul_smul, inv_mul_cancel₀ (hb₀ hj), one_smul] at hfin
      · have hqr := M.krylovSubspace_mono w (by omega : r + 1 ≤ r + 3) (ih r (by omega) (by omega))
        have hqr1 := ih (r + 1) (by omega) (by omega)
        have hsub := sub_mem (mem_krylovSubspace_map M w hqr1) (add_mem
          (Submodule.smul_mem _ (a r) hqr)
          (Submodule.smul_mem _ (b r) (M.krylovSubspace_mono w (by omega : r + 2 ≤ r + 3) hqr1)))
        rw [hsucc r, add_sub_cancel_left] at hsub
        have hfin := Submodule.smul_mem _ (c r)⁻¹ hsub
        rwa [smul_smul, inv_mul_cancel₀ (hc r hj), one_smul] at hfin
  have hpow : ∀ k : ℕ, (M ^ k) w ∈ Submodule.span ℝ (q '' Set.Iic k) := by
    intro k; induction k with
    | zero =>
      rw [pow_zero, one_apply_eq_self, hw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, Set.mem_Iic.mpr le_rfl, rfl⟩)
    | succ k ih =>
      rw [show (M ^ (k + 1)) w = M ((M ^ k) w) by rw [pow_succ']; rfl]
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
        (fun s _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ s ha) ih
      rintro _ ⟨j, hj, rfl⟩; have hjle : j ≤ k := hj
      cases j with
      | zero =>
        rw [h0]; exact add_mem
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, Nat.zero_le _, rfl⟩))
          (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨1, Nat.succ_le_succ (Nat.zero_le _), rfl⟩))
      | succ r =>
        have hrle : r ≤ k := Nat.le_of_succ_le hjle
        rw [hsucc r]
        exact add_mem (add_mem
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, Set.mem_Iic.mpr (by omega), rfl⟩))
          (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨r + 1, Set.mem_Iic.mpr (by omega), rfl⟩)))
          (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨r + 2, Set.mem_Iic.mpr (by omega), rfl⟩))
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact M.krylovSubspace_mono w j.2 (hmem j j.2)
  · rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨k, hk, rfl⟩
    refine Submodule.span_mono ?_ (hpow k)
    rintro _ ⟨j, hj, rfl⟩; exact ⟨⟨j, Nat.lt_of_le_of_lt hj hk⟩, rfl⟩

private lemma transpose_self_mul_lanczosU {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ((A * Aᵀ) *ᵥ lanczosU A b 0 =
      (lanczosAlpha A b 0 ^ 2) • lanczosU A b 0 +
        (lanczosAlpha A b 0 * lanczosBeta A b 1) • lanczosU A b 1) ∧
    ∀ r : ℕ, (A * Aᵀ) *ᵥ lanczosU A b (r + 1) =
      (lanczosBeta A b (r + 1) * lanczosAlpha A b r) • lanczosU A b r +
      (lanczosBeta A b (r + 1) ^ 2 + lanczosAlpha A b (r + 1) ^ 2) • lanczosU A b (r + 1) +
      (lanczosAlpha A b (r + 1) * lanczosBeta A b (r + 2)) • lanczosU A b (r + 2) := by
  refine ⟨?_, fun r ↦ ?_⟩
  · rw [← mulVec_mulVec, ← lanczosAlpha_zero_smul_lanczosV_zero A b, mulVec_smul,
      mulVec_lanczosV A b 0, smul_add, smul_smul, smul_smul, ← sq]
  · rw [← mulVec_mulVec, transpose_mulVec_lanczosU_succ A b r, mulVec_add, mulVec_smul,
      mulVec_smul, mulVec_lanczosV A b r, mulVec_lanczosV A b (r + 1)]
    module

private lemma self_transpose_mul_lanczosV {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ((Aᵀ * A) *ᵥ lanczosV A b 0 =
      (lanczosAlpha A b 0 ^ 2 + lanczosBeta A b 1 ^ 2) • lanczosV A b 0 +
        (lanczosBeta A b 1 * lanczosAlpha A b 1) • lanczosV A b 1) ∧
    ∀ r : ℕ, (Aᵀ * A) *ᵥ lanczosV A b (r + 1) =
      (lanczosAlpha A b (r + 1) * lanczosBeta A b (r + 1)) • lanczosV A b r +
      (lanczosAlpha A b (r + 1) ^ 2 + lanczosBeta A b (r + 2) ^ 2) • lanczosV A b (r + 1) +
      (lanczosBeta A b (r + 2) * lanczosAlpha A b (r + 2)) • lanczosV A b (r + 2) := by
  refine ⟨?_, fun r ↦ ?_⟩
  · rw [← mulVec_mulVec, mulVec_lanczosV A b 0, mulVec_add, mulVec_smul, mulVec_smul,
      ← lanczosAlpha_zero_smul_lanczosV_zero A b, transpose_mulVec_lanczosU_succ A b 0]
    module
  · rw [← mulVec_mulVec, mulVec_lanczosV A b (r + 1), mulVec_add, mulVec_smul, mulVec_smul,
      transpose_mulVec_lanczosU_succ A b r, transpose_mulVec_lanczosU_succ A b (r + 1)]
    module

/-- Left Krylov subspace equality: under non-breakdown up to step `l`, the span of the columns of
`U_l = lanczosUMat A b l` equals `K_l(b, A * Aᵀ)`. -/
theorem span_col_lanczosUMat_eq_krylovSubspace {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (hα : ∀ j < l, lanczosAlpha A b j ≠ 0)
    (hβ : ∀ j < l, lanczosBeta A b j ≠ 0) :
    Submodule.span ℝ (Set.range (fun j : Fin l ↦ WithLp.toLp 2 ((lanczosUMat A b l).col j))) =
      Module.End.krylovSubspace (A * Aᵀ).toEuclideanLin (WithLp.toLp 2 b) l := by
  have hrec := transpose_self_mul_lanczosU A b
  simpa only [lanczosUMat_col] using span_seq_eq_krylovSubspace (A * Aᵀ).toEuclideanLin
    (WithLp.toLp 2 b) (fun j ↦ WithLp.toLp 2 (lanczosU A b j)) l (lanczosBeta A b 0)
    (lanczosAlpha A b 0 ^ 2) (lanczosAlpha A b 0 * lanczosBeta A b 1)
    (fun r ↦ lanczosBeta A b (r + 1) * lanczosAlpha A b r)
    (fun r ↦ lanczosBeta A b (r + 1) ^ 2 + lanczosAlpha A b (r + 1) ^ 2)
    (fun r ↦ lanczosAlpha A b (r + 1) * lanczosBeta A b (r + 2))
    (by ext i; simpa using (congrFun (lanczosBeta_zero_smul_lanczosU_zero A b) i).symm)
    (by ext i; simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hrec.1 i)
    (fun r ↦ by
      ext i; simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun (hrec.2 r) i)
    (fun hl ↦ hβ 0 hl) (fun hl ↦ mul_ne_zero (hα 0 (by omega)) (hβ 1 hl))
    (fun r hr ↦ mul_ne_zero (hα (r + 1) (by omega)) (hβ (r + 2) hr))

/-- Right Krylov subspace equality: under non-breakdown up to step `l`, the span of the columns of
`V_l = lanczosVMat A b l` equals `K_l(Aᵀ *ᵥ b, Aᵀ * A)`. -/
theorem span_col_lanczosVMat_eq_krylovSubspace {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (hα : ∀ j < l, lanczosAlpha A b j ≠ 0)
    (hβ : ∀ j < l, lanczosBeta A b j ≠ 0) :
    Submodule.span ℝ (Set.range (fun j : Fin l ↦ WithLp.toLp 2 ((lanczosVMat A b l).col j))) =
      Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin
        (Aᵀ.toEuclideanLin (WithLp.toLp 2 b)) l := by
  have hrec := self_transpose_mul_lanczosV A b
  have h0 : Aᵀ *ᵥ b = (lanczosBeta A b 0 * lanczosAlpha A b 0) • lanczosV A b 0 := by
    conv_lhs => rw [← lanczosBeta_zero_smul_lanczosU_zero A b]
    rw [mulVec_smul, ← lanczosAlpha_zero_smul_lanczosV_zero A b, smul_smul]
  simpa only [lanczosVMat_col] using span_seq_eq_krylovSubspace (Aᵀ * A).toEuclideanLin
    (Aᵀ.toEuclideanLin (WithLp.toLp 2 b)) (fun j ↦ WithLp.toLp 2 (lanczosV A b j)) l
    (lanczosBeta A b 0 * lanczosAlpha A b 0)
    (lanczosAlpha A b 0 ^ 2 + lanczosBeta A b 1 ^ 2) (lanczosBeta A b 1 * lanczosAlpha A b 1)
    (fun r ↦ lanczosAlpha A b (r + 1) * lanczosBeta A b (r + 1))
    (fun r ↦ lanczosAlpha A b (r + 1) ^ 2 + lanczosBeta A b (r + 2) ^ 2)
    (fun r ↦ lanczosBeta A b (r + 2) * lanczosAlpha A b (r + 2))
    (by ext i; simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun h0 i)
    (by ext i; simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hrec.1 i)
    (fun r ↦ by
      ext i; simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun (hrec.2 r) i)
    (fun hl ↦ mul_ne_zero (hβ 0 hl) (hα 0 hl))
    (fun hl ↦ mul_ne_zero (hβ 1 hl) (hα 1 hl))
    (fun r hr ↦ mul_ne_zero (hβ (r + 2) hr) (hα (r + 2) hr))

end LanczosAlgorithm

end Papers.arxiv_2502_05703
