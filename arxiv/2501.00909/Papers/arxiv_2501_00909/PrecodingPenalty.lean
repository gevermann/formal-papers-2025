module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongnan Xia, Cunhua Pan, Hong Ren, Zhiyuan
   Yu, Yasheng Jin, Jiangzhou Wang, "RIS-Aided Integrated Sensing and Communication Systems
   under Dual-polarized Channels", arXiv:2501.00909 (v1), https://arxiv.org/abs/2501.00909.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00909.Defs
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Dual-Polarized Precoding Penalty Reformulation and Subproblem Optimality

Penalty-based DP beamforming decomposition, closed-form optimality for `{F_k}`, KKT strong duality
and bisection for `{X_k}`, dual unboundedness and global optimality for `{Y_k}` and `{Z_k}`
(`M > 0` and `M = 0`), and the `literalH` counterexample.

## Main declarations

* `precodingWmmseObj`, `penaltyResidual`, `penaltyInnerObj`, `calFA`, `calFb`, `calFSol`,
  `calFA_posDef`, `penaltyInnerObj_sub_calFSol`, `calFSol_global_min`: `{F_k}` optimality.
* `calXObj`, `IsCalXFeasible`, `calXSol`, `bisectG`, `calXOptTau`, `bisectTauStep`,
  `calXSol_global_min`, `bisectTauStep_invariant`: `{X_k}` KKT optimality and bisection.
* `sensingAuxObj`, `IsSensingAuxFeasible`, `sensingAuxLagrangian`, `sensingAuxSol`,
  `sensingAuxH`, `sensingAuxOptMu`: unified sensing QCQP KKT and dual unboundedness.
* `calYObj`, `calYSol`, `calZObj`, `calZSol`, `literalDelta`, `literalH`,
  `literalH_errata_counterexample`: `{Y_k}`/`{Z_k}` wrappers and literal-formula counterexample.

## Source correspondence & formalization notes

* `isac_polarization.tex` (`arXiv:2501.00909v1`), Section IV-C (lines 576–816).
* `E₁ = vertSelect N_t`, `E₂ = horizSelect N_t` are omitted in `V₁ F_k`, `V₂ F_k`, and `I_{N_t}`
  at line 663 is repaired to `I_{2N_t}`.
* Lines 781–786 (`label h_u`) write `Δ({Y_k}, V₁) = ∑_k V₁ Y_k Y_kᴴ V₁ᴴ` and sum over `N_t`;
  disproved in `literalH_errata_counterexample`. When `M = 0` and `γ_{1,th} σ_r² > 0`, `h(μ₁)` has
  no root in `[0, 1)` and optimal solutions lie on `∑_k ‖Y_k‖_F² = γ_{1,th} σ_r²`.
-/

public section

namespace Papers.arxiv_2501_00909

open Complex Matrix
open scoped Matrix ComplexOrder

open scoped Matrix.Norms.Frobenius InnerProductSpace

section Helpers
private lemma re_trace_conjTranspose_mul_comm {p q : Type*} [Fintype p] [Fintype q]
    (A B : Matrix p q ℂ) : ((Aᴴ * B).trace).re = ((Bᴴ * A).trace).re := by
  have h : (Bᴴ * A).trace = star (Aᴴ * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]
private lemma re_trace_conjTranspose_mul {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p q ℂ) : ((Aᴴ * A).trace).re = ‖A‖ ^ 2 := by
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, ← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq]
private lemma frobenius_norm_sq_add_eq {p q : Type*} [Fintype p] [Fintype q]
    (A B : Matrix p q ℂ) : ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + 2 * ((Aᴴ * B).trace).re + ‖B‖ ^ 2 := by
  rw [← re_trace_conjTranspose_mul (A + B), Matrix.conjTranspose_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Complex.add_re, Complex.add_re, Complex.add_re, re_trace_conjTranspose_mul,
    re_trace_conjTranspose_mul, re_trace_conjTranspose_mul_comm B A]
  ring
private lemma frobenius_norm_sq_sub_eq {p q : Type*} [Fintype p] [Fintype q]
    (A B : Matrix p q ℂ) : ‖A - B‖ ^ 2 = ‖A‖ ^ 2 - 2 * ((Aᴴ * B).trace).re + ‖B‖ ^ 2 := by
  rw [sub_eq_add_neg, frobenius_norm_sq_add_eq, norm_neg, Matrix.mul_neg, Matrix.trace_neg,
    Complex.neg_re]
  ring
private lemma frobenius_norm_sq_smul {p q : Type*} [Fintype p] [Fintype q]
    (r : ℝ) (A : Matrix p q ℂ) : ‖(r : ℂ) • A‖ ^ 2 = r ^ 2 * ‖A‖ ^ 2 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
private lemma re_trace_ofReal_smul {p : Type*} [Fintype p] (r : ℝ) (M : Matrix p p ℂ) :
    (((r : ℂ) • M).trace).re = r * (M.trace).re := by
  rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
private lemma ofReal_smul_matrix {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) :
    ((r : ℂ) • M) = r • M := by ext i j; simp [Complex.real_smul]
private lemma sum_frobeniusNormSq_nonneg {ι p q : Type*} [Fintype ι] [Fintype p] [Fintype q]
    (M : ι → Matrix p q ℂ) : 0 ≤ ∑ k, ‖M k‖ ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
private lemma sum_frobeniusNormSq_eq_zero_iff {ι p q : Type*} [Fintype ι] [Fintype p] [Fintype q]
    {M : ι → Matrix p q ℂ} : ∑ k, ‖M k‖ ^ 2 = 0 ↔ ∀ k, M k = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, norm_eq_zero]
private lemma re_trace_posDef_spec {p q : Type*} [Fintype p] [Fintype q] {A : Matrix p p ℂ}
    (hA : A.PosDef) (M : Matrix p q ℂ) :
    0 ≤ ((Mᴴ * A * M).trace).re ∧ (((Mᴴ * A * M).trace).re = 0 ↔ M = 0) := by
  have hsum : ((Mᴴ * A * M).trace).re = ∑ j : q, (star (M.col j) ⬝ᵥ (A *ᵥ M.col j)).re := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, star_def, dotProduct, mulVec, Matrix.col_apply, Complex.re_sum,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by congr 1; ring
  have hnn : ∀ j ∈ (Finset.univ : Finset q), 0 ≤ (star (M.col j) ⬝ᵥ (A *ᵥ M.col j)).re :=
    fun j _ ↦ by simpa using hA.posSemidef.re_dotProduct_nonneg (M.col j)
  rw [hsum]; refine ⟨Finset.sum_nonneg hnn, ?_⟩; rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, by rintro rfl; simp [dotProduct]⟩
  by_contra hne; have hcol : M.col j ≠ 0 := fun hc ↦ hne (by simpa using congrFun hc i)
  exact (by simpa using hA.re_dotProduct_pos hcol :
    0 < (star (M.col j) ⬝ᵥ A *ᵥ M.col j).re).ne' (h j (Finset.mem_univ j))
private def singleMatrix {m n : Type*} [DecidableEq m] [DecidableEq n] (i₀ : m) (j₀ : n) (z : ℂ) :
    Matrix m n ℂ := Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then z else 0
private lemma frobeniusNormSq_singleMatrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (i₀ : m) (j₀ : n) (z : ℂ) :
    ‖singleMatrix i₀ j₀ z‖ ^ 2 = Complex.normSq z := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_eq_single i₀
    (fun i _ hi ↦ by simp [singleMatrix, hi]) (by simp),
    Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [singleMatrix, hj]) (by simp)]
  simp [singleMatrix]
private lemma re_trace_conjTranspose_mul_singleMatrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℂ) (i₀ : m) (j₀ : n) (z : ℂ) :
    ((Bᴴ * singleMatrix i₀ j₀ z).trace).re = (starRingEnd ℂ (B i₀ j₀) * z).re := by
  rw [Matrix.trace, Complex.re_sum, Finset.sum_eq_single j₀ (fun j _ hj ↦ by
    simp [Matrix.diag_apply, Matrix.mul_apply, singleMatrix, hj]) (by simp)]
  simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, singleMatrix]
private lemma sum_frobeniusNormSq_sub_scaled {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    {α : ℝ} (hα : α ≠ 0) (B Y Ys : ι → Matrix m n ℂ)
    (hYs : ∀ k, Ys k = ((α⁻¹ : ℝ) : ℂ) • B k) :
    ∑ k, ‖Y k - B k‖ ^ 2 = ∑ k, ‖Ys k - B k‖ ^ 2 +
      α * ∑ k, ‖Y k - Ys k‖ ^ 2 +
      (1 - α) * (∑ k, ‖Y k‖ ^ 2 - ∑ k, ‖Ys k‖ ^ 2) := by
  have hsplit (k : ι) : ‖Y k - B k‖ ^ 2 = ‖Ys k - B k‖ ^ 2 +
      α * ‖Y k - Ys k‖ ^ 2 +
      (1 - α) * (‖Y k‖ ^ 2 - ‖Ys k‖ ^ 2) := by
    have hB : B k = (α : ℂ) • Ys k := by rw [hYs k, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hα, Complex.ofReal_one, one_smul]
    have hre : (((Y k - Ys k)ᴴ * (Ys k - B k)).trace).re =
        (1 - α) * ((((Y k)ᴴ * Ys k).trace).re - ‖Ys k‖ ^ 2) := by
      rw [show Ys k - B k = ((1 - α : ℝ) : ℂ) • Ys k by rw [hB, Complex.ofReal_sub,
        Complex.ofReal_one, sub_smul, one_smul], Matrix.mul_smul, re_trace_ofReal_smul,
        Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
        re_trace_conjTranspose_mul]
    rw [show Y k - B k = (Y k - Ys k) + (Ys k - B k) by abel, frobenius_norm_sq_add_eq, hre,
      show (((Y k)ᴴ * Ys k).trace).re = (‖Y k‖ ^ 2 + ‖Ys k‖ ^ 2 -
        ‖Y k - Ys k‖ ^ 2) / 2 by linarith [frobenius_norm_sq_sub_eq (Y k) (Ys k)]]; ring
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
end Helpers

section PrecodingSubproblemF
variable {K N_t N_r : ℕ}
/-- WMMSE objective for DP precoding optimization with fixed `{U_k}` and `{W_k}`. -/
def precodingWmmseObj (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) :
    ℝ := ∑ k, (-((W k * (U k)ᴴ * H k * F k).trace).re +
  (((F k)ᴴ * (∑ m, (H m)ᴴ * U m * W m * (U m)ᴴ * H m) * F k).trace).re -
  ((W k * (F k)ᴴ * (H k)ᴴ * U k).trace).re)
lemma precodingWmmseObj_def (H U W F) : precodingWmmseObj (K := K) (N_t := N_t) H U W F =
    ∑ k, (-((W k * (U k)ᴴ * H k * F k).trace).re + (((F k)ᴴ * (∑ m, (H m)ᴴ * U m * W m *
    (U m)ᴴ * H m) * F k).trace).re - ((W k * (F k)ᴴ * (H k)ᴴ * U k).trace).re) := by rfl
/-- Total quadratic penalty residual enforcing `{X_k = F_k, Y_k = V₁ E₁ F_k, Z_k = V₂ E₂ F_k}`. -/
noncomputable def penaltyResidual (V₁ V₂ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (F X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (Y Z : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) :
    ℝ := ∑ k, ‖X k - F k‖ ^ 2 +
  ∑ k, ‖Y k - (V₁ * vertSelect N_t) * F k‖ ^ 2 +
  ∑ k, ‖Z k - (V₂ * horizSelect N_t) * F k‖ ^ 2
lemma penaltyResidual_def (V₁ V₂ F X Y Z) : penaltyResidual (K := K) (N_t := N_t) (N_r := N_r)
    V₁ V₂ F X Y Z = ∑ k, ‖X k - F k‖ ^ 2 + ∑ k, ‖Y k - (V₁ *
    vertSelect N_t) * F k‖ ^ 2 + ∑ k, ‖Z k - (V₂ * horizSelect N_t) * F k‖ ^ 2 := by rfl
/-- The quadratic penalty residual is nonnegative. -/
theorem penaltyResidual_nonneg (V₁ V₂ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (F X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (Y Z : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) :
    0 ≤ penaltyResidual V₁ V₂ F X Y Z := by
  rw [penaltyResidual_def]; exact add_nonneg (add_nonneg (sum_frobeniusNormSq_nonneg _)
    (sum_frobeniusNormSq_nonneg _)) (sum_frobeniusNormSq_nonneg _)
/-- The quadratic penalty residual vanishes iff all auxiliary consensus equalities hold. -/
theorem penaltyResidual_eq_zero_iff (V₁ V₂ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (F X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (Y Z : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) :
    penaltyResidual V₁ V₂ F X Y Z = 0 ↔ (∀ k, X k = F k) ∧
      (∀ k, Y k = V₁ * vertSelect N_t * F k) ∧ (∀ k, Z k = V₂ * horizSelect N_t * F k) := by
  rw [penaltyResidual_def, add_eq_zero_iff_of_nonneg (add_nonneg (sum_frobeniusNormSq_nonneg _)
      (sum_frobeniusNormSq_nonneg _)) (sum_frobeniusNormSq_nonneg _),
    add_eq_zero_iff_of_nonneg (sum_frobeniusNormSq_nonneg _) (sum_frobeniusNormSq_nonneg _)]
  simp only [sum_frobeniusNormSq_eq_zero_iff, sub_eq_zero, and_assoc]
section
variable (H : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
  (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) (V₁ V₂ : Matrix (Fin N_r) (Fin N_t) ℂ)
/-- Inner-layer penalized precoding objective. -/
noncomputable def penaltyInnerObj (ρ : ℝ) (X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (Y Z : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) :
    ℝ := precodingWmmseObj H U W F + (1 / (2 * ρ)) * penaltyResidual V₁ V₂ F X Y Z
lemma penaltyInnerObj_def (ρ X Y Z F) : penaltyInnerObj H U W V₁ V₂ ρ X Y Z F =
    precodingWmmseObj H U W F + (1 / (2 * ρ)) * penaltyResidual V₁ V₂ F X Y Z := by rfl
/-- For `ρ > 0`, the penalized objective lower-bounds the original WMMSE objective. -/
theorem penaltyInnerObj_ge_precodingWmmseObj {ρ : ℝ} (hρ : 0 < ρ)
    (X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (Y Z : Fin K → Matrix (Fin N_r) (Fin 2) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) :
    precodingWmmseObj H U W F ≤ penaltyInnerObj H U W V₁ V₂ ρ X Y Z F := by
  rw [penaltyInnerObj_def]; linarith [mul_nonneg (by positivity : 0 ≤ 1 / (2 * ρ))
    (penaltyResidual_nonneg V₁ V₂ F X Y Z)]
/-- Equality holds in the penalty lower bound iff all consensus equalities hold. -/
theorem penaltyInnerObj_eq_precodingWmmseObj_iff {ρ : ℝ} (hρ : 0 < ρ)
    (X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (Y Z : Fin K → Matrix (Fin N_r) (Fin 2) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) :
    penaltyInnerObj H U W V₁ V₂ ρ X Y Z F = precodingWmmseObj H U W F ↔ (∀ k, X k = F k) ∧
      (∀ k, Y k = V₁ * vertSelect N_t * F k) ∧ (∀ k, Z k = V₂ * horizSelect N_t * F k) := by
  rw [penaltyInnerObj_def, add_eq_left, mul_eq_zero, or_iff_right (by positivity),
    penaltyResidual_eq_zero_iff]
/-- Normal-equation Hessian matrix `A` (repaired with `I_{2N_t}`, `E₁`, `E₂`) for `{F_k}`. -/
noncomputable def calFA (ρ : ℝ) : Matrix (Fin 2 × Fin N_t) (Fin 2 × Fin N_t) ℂ :=
  (2 : ℂ) • (∑ m, (H m)ᴴ * U m * W m * (U m)ᴴ * H m) + (ρ⁻¹ : ℂ) •
    (1 + (V₁ * vertSelect N_t)ᴴ * (V₁ * vertSelect N_t) +
      (V₂ * horizSelect N_t)ᴴ * (V₂ * horizSelect N_t))
lemma calFA_def (ρ : ℝ) : calFA H U W V₁ V₂ ρ = (2 : ℂ) • (∑ m, (H m)ᴴ * U m * W m * (U m)ᴴ *
    H m) + (ρ⁻¹ : ℂ) • (1 + (V₁ * vertSelect N_t)ᴴ * (V₁ * vertSelect N_t) +
    (V₂ * horizSelect N_t)ᴴ * (V₂ * horizSelect N_t)) := by rfl
/-- Normal-equation right-hand side `b_k` for user `k`. -/
noncomputable def calFb (ρ : ℝ) (X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (Y Z : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) (k : Fin K) :
    Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ := (ρ⁻¹ : ℂ) • (X k + (V₁ * vertSelect N_t)ᴴ * Y k +
  (V₂ * horizSelect N_t)ᴴ * Z k) + (2 : ℂ) • ((H k)ᴴ * U k * W k)
lemma calFb_def (ρ X Y Z k) : calFb H U W V₁ V₂ ρ X Y Z k = (ρ⁻¹ : ℂ) • (X k +
    (V₁ * vertSelect N_t)ᴴ * Y k + (V₂ * horizSelect N_t)ᴴ * Z k) +
    (2 : ℂ) • ((H k)ᴴ * U k * W k) := by rfl
/-- Closed-form optimal precoding matrix `F_k = A⁻¹ b_k`. -/
noncomputable def calFSol (ρ : ℝ) (X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (Y Z : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) (k : Fin K) :
    Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ := (calFA H U W V₁ V₂ ρ)⁻¹ * calFb H U W V₁ V₂ ρ X Y Z k
lemma calFSol_def (ρ X Y Z k) : calFSol H U W V₁ V₂ ρ X Y Z k =
    (calFA H U W V₁ V₂ ρ)⁻¹ * calFb H U W V₁ V₂ ρ X Y Z k := by rfl
/-- For `ρ > 0` and positive semidefinite weights `W_m`, `calFA` is positive definite. -/
theorem calFA_posDef {ρ : ℝ} (hρ : 0 < ρ) (hW : ∀ m, (W m).PosSemidef) :
    (calFA H U W V₁ V₂ ρ).PosDef := by
  rw [calFA_def]
  have hsum : (∑ m, (H m)ᴴ * U m * W m * (U m)ᴴ * H m).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun m _ ↦ by
      have ht : ((U m)ᴴ * H m)ᴴ * W m * ((U m)ᴴ * H m) = (H m)ᴴ * U m * W m * (U m)ᴴ * H m := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← ht]; exact (hW m).conjTranspose_mul_mul_same _
  have hpd : (ρ⁻¹ • (1 + (V₁ * vertSelect N_t)ᴴ * (V₁ * vertSelect N_t) +
      (V₂ * horizSelect N_t)ᴴ * (V₂ * horizSelect N_t))).PosDef :=
    ((Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)).add_posSemidef
      (Matrix.posSemidef_conjTranspose_mul_self _)).smul (inv_pos.mpr hρ)
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_inv, ofReal_smul_matrix,
    ofReal_smul_matrix, add_comm]; exact hpd.add_posSemidef (hsum.smul (by norm_num))
/-- Consequently `calFA` is invertible when `ρ > 0` and each `W_m` is positive semidefinite. -/
theorem calFA_isUnit {ρ : ℝ} (hρ : 0 < ρ) (hW : ∀ m, (W m).PosSemidef) :
    IsUnit (calFA H U W V₁ V₂ ρ) := (calFA_posDef H U W V₁ V₂ hρ hW).isUnit
private lemma penaltyInnerObj_eq_half_quad {ρ : ℝ} (hρ : 0 < ρ)
    (hW : ∀ m, (W m).PosSemidef) (X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (Y Z : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) :
    penaltyInnerObj H U W V₁ V₂ ρ X Y Z F = ∑ k, ((1 / 2 : ℝ) *
      (((F k)ᴴ * calFA H U W V₁ V₂ ρ * F k).trace).re - (((F k)ᴴ * calFb H U W V₁ V₂ ρ X Y Z
      k).trace).re) + (1 / (2 * ρ)) * ∑ k, (‖X k‖ ^ 2 + ‖Y k‖ ^ 2 +
      ‖Z k‖ ^ 2) := by
  set M₁ := V₁ * vertSelect N_t; set M₂ := V₂ * horizSelect N_t
  set S := ∑ m, (H m)ᴴ * U m * W m * (U m)ᴴ * H m
  have hterm (k : Fin K) : (-((W k * (U k)ᴴ * H k * F k).trace).re + (((F k)ᴴ * S * F k).trace).re
      - ((W k * (F k)ᴴ * (H k)ᴴ * U k).trace).re) + (1 / (2 * ρ)) * (‖X k - F k‖ ^ 2 +
      ‖Y k - M₁ * F k‖ ^ 2 + ‖Z k - M₂ * F k‖ ^ 2) = ((1 / 2 : ℝ) *
      (((F k)ᴴ * calFA H U W V₁ V₂ ρ * F k).trace).re - (((F k)ᴴ * calFb H U W V₁ V₂ ρ X Y Z
      k).trace).re) + (1 / (2 * ρ)) * (‖X k‖ ^ 2 + ‖Y k‖ ^ 2 +
      ‖Z k‖ ^ 2) := by
    have h1 : ((W k * (U k)ᴴ * H k * F k).trace).re =
        (((F k)ᴴ * ((H k)ᴴ * U k * W k)).trace).re := by
      rw [← show ((H k)ᴴ * U k * W k)ᴴ = W k * (U k)ᴴ * H k by simp only [Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, (hW k).isHermitian.eq, Matrix.mul_assoc],
        re_trace_conjTranspose_mul_comm]
    have h2 : ((W k * (F k)ᴴ * (H k)ᴴ * U k).trace).re =
        (((F k)ᴴ * ((H k)ᴴ * U k * W k)).trace).re := by rw [Matrix.mul_assoc (W k),
      Matrix.mul_assoc (W k), Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hsq (M : Matrix (Fin N_r) (Fin 2 × Fin N_t) ℂ) : (F k)ᴴ * (Mᴴ * M) * F k =
        (M * F k)ᴴ * (M * F k) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hA : (((F k)ᴴ * calFA H U W V₁ V₂ ρ * F k).trace).re = 2 * (((F k)ᴴ * S * F k).trace).re +
        ρ⁻¹ * (‖F k‖ ^ 2 + ‖M₁ * F k‖ ^ 2 +
          ‖M₂ * F k‖ ^ 2) := by
      simp only [calFA_def, S, M₁, M₂, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
        Complex.add_re, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, show (2 : ℂ) = ((2 : ℝ)
        : ℂ) by norm_num, ← Complex.ofReal_inv, re_trace_ofReal_smul, hsq M₁, hsq M₂,
        re_trace_conjTranspose_mul]
    have hb : (((F k)ᴴ * calFb H U W V₁ V₂ ρ X Y Z k).trace).re = ρ⁻¹ * ((((X k)ᴴ * F k).trace).re
        + (((Y k)ᴴ * (M₁ * F k)).trace).re + (((Z k)ᴴ * (M₂ * F k)).trace).re) +
        2 * (((F k)ᴴ * ((H k)ᴴ * U k * W k)).trace).re := by
      simp only [calFb_def, M₁, M₂, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
        Matrix.mul_smul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_inv,
        re_trace_ofReal_smul]
      rw [re_trace_conjTranspose_mul_comm (F k) (X k), re_trace_conjTranspose_mul_comm (F k)
        (M₁ᴴ * Y k), re_trace_conjTranspose_mul_comm (F k) (M₂ᴴ * Z k)]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      dsimp only [M₁, M₂]; simp only [Matrix.mul_assoc]
    rw [h1, h2, hA, hb, frobenius_norm_sq_sub_eq, frobenius_norm_sq_sub_eq,
      frobenius_norm_sq_sub_eq]
    field_simp [hρ.ne']; ring
  rw [penaltyInnerObj_def, precodingWmmseObj_def, penaltyResidual_def]
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ hterm k
  simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum] at hsum ⊢
  dsimp only [S, M₁, M₂] at hsum; linarith
/-- Exact quadratic excess between any precoder `F` and the closed-form minimizer `calFSol`. -/
theorem penaltyInnerObj_sub_calFSol {ρ : ℝ} (hρ : 0 < ρ)
    (hW : ∀ m, (W m).PosSemidef) (X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (Y Z : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) :
    penaltyInnerObj H U W V₁ V₂ ρ X Y Z F -
        penaltyInnerObj H U W V₁ V₂ ρ X Y Z (calFSol H U W V₁ V₂ ρ X Y Z) =
      (1 / 2 : ℝ) * ∑ k, (((F k - calFSol H U W V₁ V₂ ρ X Y Z k)ᴴ *
        calFA H U W V₁ V₂ ρ * (F k - calFSol H U W V₁ V₂ ρ X Y Z k)).trace).re := by
  set A := calFA H U W V₁ V₂ ρ; set Fs := calFSol H U W V₁ V₂ ρ X Y Z
  have hApd := calFA_posDef H U W V₁ V₂ hρ hW; let _ := hApd.isUnit.invertible
  have hAh : Aᴴ = A := hApd.isHermitian.eq
  have hAinv (k : Fin K) : A * Fs k = calFb H U W V₁ V₂ ρ X Y Z k := by
    dsimp only [Fs]; rw [calFSol_def, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
      Matrix.one_mul]
  have hquad (k : Fin K) : ((1 / 2 : ℝ) * (((F k)ᴴ * A * F k).trace).re - (((F k)ᴴ * calFb H U W
      V₁ V₂ ρ X Y Z k).trace).re) - ((1 / 2 : ℝ) * (((Fs k)ᴴ * A * Fs k).trace).re - (((Fs k)ᴴ *
      calFb H U W V₁ V₂ ρ X Y Z k).trace).re) = (1 / 2 : ℝ) * (((F k - Fs k)ᴴ * A *
      (F k - Fs k)).trace).re := by
    have hcross : (((Fs k)ᴴ * A * F k).trace).re = (((F k)ᴴ * A * Fs k).trace).re := by
      rw [Matrix.mul_assoc (Fs k)ᴴ A, show ((F k)ᴴ * A * Fs k).trace = ((A * F k)ᴴ * Fs k).trace
        by simp only [Matrix.conjTranspose_mul, hAh, Matrix.mul_assoc],
        re_trace_conjTranspose_mul_comm]
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
      Complex.sub_re]; rw [hcross, ← hAinv k]; simp only [Matrix.mul_assoc] at *; linarith
  rw [penaltyInnerObj_eq_half_quad H U W V₁ V₂ hρ hW X Y Z F,
    penaltyInnerObj_eq_half_quad H U W V₁ V₂ hρ hW X Y Z Fs, add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ ↦ hquad k, ← Finset.mul_sum]
/-- Closed-form `F_k = A⁻¹ b_k` is the unique global minimizer of the penalized precoding
problem. -/
theorem calFSol_global_min {ρ : ℝ} (hρ : 0 < ρ)
    (hW : ∀ m, (W m).PosSemidef) (X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (Y Z : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) :
    penaltyInnerObj H U W V₁ V₂ ρ X Y Z (calFSol H U W V₁ V₂ ρ X Y Z) ≤
        penaltyInnerObj H U W V₁ V₂ ρ X Y Z F ∧
      (penaltyInnerObj H U W V₁ V₂ ρ X Y Z F =
          penaltyInnerObj H U W V₁ V₂ ρ X Y Z (calFSol H U W V₁ V₂ ρ X Y Z) ↔
        F = calFSol H U W V₁ V₂ ρ X Y Z) := by
  have hApd := calFA_posDef H U W V₁ V₂ hρ hW
  have hspec := fun k ↦ re_trace_posDef_spec hApd (F k - calFSol H U W V₁ V₂ ρ X Y Z k)
  refine ⟨by linarith [penaltyInnerObj_sub_calFSol H U W V₁ V₂ hρ hW X Y Z F,
    Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ (hspec k).1], ?_⟩
  rw [← sub_eq_zero, penaltyInnerObj_sub_calFSol H U W V₁ V₂ hρ hW X Y Z F, mul_eq_zero,
    or_iff_right (by norm_num), Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ (hspec k).1]
  simp only [Finset.mem_univ, forall_const, fun k ↦ (hspec k).2, sub_eq_zero, funext_iff]
end
end PrecodingSubproblemF

section SubproblemX
variable {K N_t : ℕ}
/-- Total transmit power feasibility constraint `∑_k ‖X_k‖_F² ≤ P₀` for `{X_k}`. -/
def IsCalXFeasible (P₀ : ℝ) (X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) : Prop :=
  totalTransmitPower X ≤ P₀
@[simp] lemma isCalXFeasible_iff (P₀ : ℝ) (X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) :
    IsCalXFeasible P₀ X ↔ totalTransmitPower X ≤ P₀ := Iff.rfl
/-- Closed-form KKT candidate `X_k(τ) = (1 + τ)⁻¹ • F_k`. -/
noncomputable def calXSol (τ : ℝ) (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (k : Fin K) :
    Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ := (((1 + τ)⁻¹ : ℝ) : ℂ) • F k
lemma calXSol_def (τ F k) : calXSol (K := K) (N_t := N_t) τ F k =
    (((1 + τ)⁻¹ : ℝ) : ℂ) • F k := by rfl
/-- Auxiliary scalar power function `g(τ) = Λ / (1 + τ)²` used in bisection for `τ`. -/
noncomputable def bisectG (Λ τ : ℝ) : ℝ := Λ / (1 + τ) ^ 2
lemma bisectG_def (Λ τ : ℝ) : bisectG Λ τ = Λ / (1 + τ) ^ 2 := by rfl
/-- For `Λ > 0`, `bisectG Λ` is strictly decreasing on `[0, ∞)`. -/
theorem bisectG_strictAntiOn {Λ : ℝ} (hΛ : 0 < Λ) : StrictAntiOn (bisectG Λ) (Set.Ici 0) := by
  intro a ha b hb hab; rw [Set.mem_Ici] at ha hb; rw [bisectG_def, bisectG_def]
  exact div_lt_div_of_pos_left hΛ (by positivity) (sq_lt_sq' (by linarith) (by linarith))
/-- Total transmit power of `calXSol τ F` equals `bisectG (totalTransmitPower F) τ`. -/
theorem totalTransmitPower_calXSol {τ : ℝ} (_hτ : 0 ≤ τ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) :
    totalTransmitPower (calXSol τ F) = bisectG (totalTransmitPower F) τ := by
  rw [totalTransmitPower_def, bisectG_def, totalTransmitPower_def]
  simp only [calXSol_def, frobenius_norm_sq_smul]
  rw [← Finset.mul_sum, inv_pow, mul_comm, ← div_eq_mul_inv]
section
variable (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
/-- Consensus projection objective `∑_k ‖X_k - F_k‖_F²` for the `{X_k}` subproblem. -/
noncomputable def calXObj (X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) : ℝ :=
  ∑ k, ‖X k - F k‖ ^ 2
lemma calXObj_def (X) : calXObj F X = ∑ k, ‖X k - F k‖ ^ 2 := by rfl
/-- Exact optimal dual multiplier `τ*` for the `{X_k}` subproblem. -/
noncomputable def calXOptTau (P₀ : ℝ) : ℝ :=
  if totalTransmitPower F ≤ P₀ then 0 else Real.sqrt (totalTransmitPower F / P₀) - 1
lemma calXOptTau_def (P₀ : ℝ) : calXOptTau F P₀ =
    if totalTransmitPower F ≤ P₀ then 0 else Real.sqrt (totalTransmitPower F / P₀) - 1 := by rfl
/-- When `0 < P₀ < totalTransmitPower F`, `√(Λ / P₀)` upper-bounds `τ*` and `g(√(Λ / P₀)) < P₀`. -/
theorem bisectG_ub_lt {P₀ : ℝ} (hP₀ : 0 < P₀) (hgt : P₀ < totalTransmitPower F) :
    bisectG (totalTransmitPower F) (Real.sqrt (totalTransmitPower F / P₀)) < P₀ ∧
      0 < calXOptTau F P₀ ∧ calXOptTau F P₀ < Real.sqrt (totalTransmitPower F / P₀) := by
  set Λ := totalTransmitPower F; set u := Real.sqrt (Λ / P₀); have hΛ : 0 < Λ := lt_trans hP₀ hgt
  have hu1 : 1 < u := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) ((one_lt_div hP₀).mpr hgt)
  have hPeq : Λ / u ^ 2 = P₀ := by rw [Real.sq_sqrt (by positivity)]; field_simp [hP₀.ne']
  have hopt : calXOptTau F P₀ = u - 1 := by
    rw [calXOptTau_def]; exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hgt)
  refine ⟨?_, by linarith, by linarith⟩; rw [bisectG_def, ← hPeq]
  exact div_lt_div_of_pos_left hΛ (by positivity) (sq_lt_sq' (by linarith) (by linarith))
private lemma calXOptTau_nonneg {P₀ : ℝ} (hP₀ : 0 < P₀) : 0 ≤ calXOptTau F P₀ := by
  by_cases h : totalTransmitPower F ≤ P₀
  · rw [calXOptTau_def, ite_eq_left_iff.mpr fun hne ↦ absurd h hne]
  · exact (bisectG_ub_lt F hP₀ (lt_of_not_ge h)).2.1.le
private lemma calXSol_opt_spec {P₀ : ℝ} (hP₀ : 0 < P₀) :
    totalTransmitPower (calXSol (calXOptTau F P₀) F) ≤ P₀ ∧
      calXOptTau F P₀ * (totalTransmitPower (calXSol (calXOptTau F P₀) F) - P₀) = 0 := by
  rw [totalTransmitPower_calXSol (calXOptTau_nonneg F hP₀), bisectG_def, calXOptTau_def]
  split_ifs with h
  · exact ⟨by simpa using h, by simp⟩
  · have hΛ : 0 < totalTransmitPower F := lt_trans hP₀ (lt_of_not_ge h)
    have heq : totalTransmitPower F / (1 + (Real.sqrt (totalTransmitPower F / P₀) - 1)) ^ 2 =
        P₀ := by rw [add_sub_cancel, Real.sq_sqrt (div_nonneg hΛ.le hP₀.le), div_div_eq_mul_div,
      mul_div_cancel_left₀ _ hΛ.ne']
    exact ⟨heq.le, by rw [heq, sub_self, mul_zero]⟩
/-- The KKT candidate `calXSol (calXOptTau F P₀) F` is feasible for `P₀ > 0`. -/
theorem calXSol_feasible {P₀ : ℝ} (hP₀ : 0 < P₀) :
    IsCalXFeasible P₀ (calXSol (calXOptTau F P₀) F) := (calXSol_opt_spec F hP₀).1
/-- Complementary slackness `τ* (‖X*‖_F² - P₀) = 0` holds at the KKT solution. -/
theorem calXSol_complementary_slackness {P₀ : ℝ} (hP₀ : 0 < P₀) :
    calXOptTau F P₀ * (totalTransmitPower (calXSol (calXOptTau F P₀) F) - P₀) = 0 :=
  (calXSol_opt_spec F hP₀).2
/-- Strong convexity bound and unique global optimality for `calXSol (calXOptTau F P₀) F`. -/
theorem calXSol_global_min {P₀ : ℝ} (hP₀ : 0 < P₀)
    {X : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ} (hX : IsCalXFeasible P₀ X) :
    calXObj F (calXSol (calXOptTau F P₀) F) +
        (1 + calXOptTau F P₀) * calXObj (calXSol (calXOptTau F P₀) F) X ≤ calXObj F X ∧
      (calXObj F X ≤ calXObj F (calXSol (calXOptTau F P₀) F) ↔
        X = calXSol (calXOptTau F P₀) F) := by
  set τ := calXOptTau F P₀; set Xs := calXSol τ F; have hτ : 0 ≤ τ := calXOptTau_nonneg F hP₀
  have hslack : 0 ≤ (1 - (1 + τ)) * (totalTransmitPower X - totalTransmitPower Xs) := by
    rw [show (1 - (1 + τ)) * (totalTransmitPower X - totalTransmitPower Xs) =
      τ * (P₀ - totalTransmitPower X) + τ * (totalTransmitPower Xs - P₀) by ring,
      calXSol_complementary_slackness F hP₀, add_zero]
    exact mul_nonneg hτ (sub_nonneg.mpr ((isCalXFeasible_iff P₀ X).mp hX))
  have hbound : calXObj F Xs + (1 + τ) * calXObj Xs X ≤ calXObj F X := by
    rw [calXObj_def, calXObj_def, calXObj_def, sum_frobeniusNormSq_sub_scaled (by linarith) F X Xs
      fun k ↦ (calXSol_def τ F k).symm, ← totalTransmitPower_def X, ← totalTransmitPower_def Xs]
    linarith
  refine ⟨hbound, ⟨fun hle ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  have hz : calXObj Xs X = 0 := le_antisymm (by nlinarith) (sum_frobeniusNormSq_nonneg _)
  simp only [calXObj_def, sum_frobeniusNormSq_eq_zero_iff, sub_eq_zero] at hz; exact funext hz
end
/-- Perform `n` bisection steps on `[τ_lb, τ_ub]` for solving `bisectG Λ τ = P₀`. -/
noncomputable def bisectTauStep (Λ P₀ : ℝ) : ℕ → ℝ → ℝ → ℝ × ℝ
  | 0, τ_lb, τ_ub => (τ_lb, τ_ub)
  | n + 1, τ_lb, τ_ub => let mid := (τ_lb + τ_ub) / 2
      if P₀ < bisectG Λ mid then bisectTauStep Λ P₀ n mid τ_ub
      else bisectTauStep Λ P₀ n τ_lb mid
/-- Bracketing invariant and geometric interval contraction `(τ_ub - τ_lb) / 2^n`. -/
theorem bisectTauStep_invariant {Λ P₀ τ_star : ℝ} (hΛ : 0 < Λ) (hroot : bisectG Λ τ_star = P₀) :
    ∀ (n : ℕ) {τ_lb τ_ub : ℝ}, 0 ≤ τ_lb → τ_lb ≤ τ_star → τ_star ≤ τ_ub →
      let res := bisectTauStep Λ P₀ n τ_lb τ_ub
      0 ≤ res.1 ∧ res.1 ≤ τ_star ∧ τ_star ≤ res.2 ∧ res.2 - res.1 = (τ_ub - τ_lb) / 2 ^ n := by
  intro n; induction n with
  | zero => exact fun h0 hl hu ↦ ⟨h0, hl, hu, by simp [bisectTauStep]⟩
  | succ n ih =>
    intro τ_lb τ_ub h0 hl hu; let mid := (τ_lb + τ_ub) / 2
    have hmid0 : 0 ≤ mid := by dsimp only [mid]; linarith
    have hτs0 : 0 ≤ τ_star := le_trans h0 hl
    by_cases hcmp : P₀ < bisectG Λ mid
    · have hle : mid ≤ τ_star := by
        by_contra hlt; linarith [bisectG_strictAntiOn hΛ hτs0 hmid0 (lt_of_not_ge hlt)]
      have hrec := ih hmid0 hle hu
      simpa [bisectTauStep, mid, hcmp] using ⟨hrec.1, hrec.2.1, hrec.2.2.1, by
        rw [hrec.2.2.2]; dsimp only [mid]; ring⟩
    · have hge : τ_star ≤ mid := by
        by_contra hlt; linarith [bisectG_strictAntiOn hΛ hmid0 hτs0 (lt_of_not_ge hlt)]
      have hrec := ih h0 hl hge
      simpa [bisectTauStep, mid, hcmp] using ⟨hrec.1, hrec.2.1, hrec.2.2.1, by
        rw [hrec.2.2.2]; dsimp only [mid]; ring⟩
end SubproblemX

section SensingAux
variable {ι m n : Type*}
/-- Closed-form sensing KKT candidate `Y_k(μ) = (1 - μ)⁻¹ • B_k`. -/
noncomputable def sensingAuxSol (μ : ℝ) (B : ι → Matrix m n ℂ) (k : ι) : Matrix m n ℂ :=
  (((1 - μ)⁻¹ : ℝ) : ℂ) • B k
lemma sensingAuxSol_def (μ B k) : sensingAuxSol (ι := ι) (m := m) (n := n) μ B k =
    (((1 - μ)⁻¹ : ℝ) : ℂ) • B k := by rfl
variable [Fintype ι] [Fintype m] [Fintype n]
/-- Generic auxiliary sensing objective `∑_k ‖Y_k - B_k‖_F²`. -/
noncomputable def sensingAuxObj (B Y : ι → Matrix m n ℂ) : ℝ := ∑ k, ‖Y k - B k‖ ^ 2
lemma sensingAuxObj_def (B Y) : sensingAuxObj (ι := ι) (m := m) (n := n) B Y =
    ∑ k, ‖Y k - B k‖ ^ 2 := by rfl
/-- Generic sensing lower-bound feasibility `r_th ≤ ∑_k ‖Y_k‖_F²`. -/
def IsSensingAuxFeasible (r_th : ℝ) (Y : ι → Matrix m n ℂ) : Prop :=
  r_th ≤ ∑ k, ‖Y k‖ ^ 2
@[simp] lemma isSensingAuxFeasible_iff (r_th : ℝ) (Y : ι → Matrix m n ℂ) :
    IsSensingAuxFeasible r_th Y ↔ r_th ≤ ∑ k, ‖Y k‖ ^ 2 := Iff.rfl
/-- Lagrangian `∑_k ‖Y_k - B_k‖_F² + μ (r_th - ∑_k ‖Y_k‖_F²)` for the sensing QCQP. -/
noncomputable def sensingAuxLagrangian (B : ι → Matrix m n ℂ) (r_th : ℝ)
    (Y : ι → Matrix m n ℂ) (μ : ℝ) : ℝ :=
  sensingAuxObj B Y + μ * (r_th - ∑ k, ‖Y k‖ ^ 2)
lemma sensingAuxLagrangian_def (B r_th Y μ) : sensingAuxLagrangian (ι := ι) (m := m) (n := n)
    B r_th Y μ = sensingAuxObj B Y + μ * (r_th - ∑ k, ‖Y k‖ ^ 2) := by rfl
/-- Repaired scalar function `h(μ) = (∑_k ‖B_k‖_F²) / (1 - μ)²` giving `∑_k ‖Y_k(μ)‖_F²`. -/
noncomputable def sensingAuxH (B : ι → Matrix m n ℂ) (μ : ℝ) : ℝ :=
  (∑ k, ‖B k‖ ^ 2) / (1 - μ) ^ 2
lemma sensingAuxH_def (B μ) : sensingAuxH (ι := ι) (m := m) (n := n) B μ =
    (∑ k, ‖B k‖ ^ 2) / (1 - μ) ^ 2 := by rfl
/-- Optimal dual multiplier `μ* ∈ [0, 1)` when `∑_k ‖B_k‖_F² > 0`. -/
noncomputable def sensingAuxOptMu (B : ι → Matrix m n ℂ) (r_th : ℝ) : ℝ :=
  if r_th ≤ ∑ k, ‖B k‖ ^ 2 then 0
  else 1 - Real.sqrt ((∑ k, ‖B k‖ ^ 2) / r_th)
lemma sensingAuxOptMu_def (B r_th) : sensingAuxOptMu (ι := ι) (m := m) (n := n) B r_th =
    if r_th ≤ ∑ k, ‖B k‖ ^ 2 then 0
    else 1 - Real.sqrt ((∑ k, ‖B k‖ ^ 2) / r_th) := by rfl
private lemma sensingAuxLagrangian_eq (B : ι → Matrix m n ℂ) (r_th : ℝ)
    (Y : ι → Matrix m n ℂ) (μ : ℝ) :
    sensingAuxLagrangian B r_th Y μ = (1 - μ) * ∑ k, ‖Y k‖ ^ 2 -
      2 * ∑ k, (((B k)ᴴ * Y k).trace).re + ∑ k, ‖B k‖ ^ 2 + μ * r_th := by
  rw [sensingAuxLagrangian_def, sensingAuxObj_def]
  have h (k : ι) : ‖Y k - B k‖ ^ 2 = ‖Y k‖ ^ 2 + ‖B k‖ ^ 2 -
      2 * (((B k)ᴴ * Y k).trace).re := by
    rw [frobenius_norm_sq_sub_eq, re_trace_conjTranspose_mul_comm]; ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
/-- When `μ > 1`, the sensing Lagrangian is unbounded below (dual function is `-∞`). -/
theorem sensingAuxLagrangian_unbounded_gt_one [Nonempty ι] [Nonempty m] [Nonempty n]
    (B : ι → Matrix m n ℂ) (r_th : ℝ) {μ : ℝ} (hμ : 1 < μ) (C : ℝ) :
    ∃ Y : ι → Matrix m n ℂ, sensingAuxLagrangian B r_th Y μ < C := by classical
  obtain ⟨k₀⟩ := ‹Nonempty ι›; obtain ⟨i₀⟩ := ‹Nonempty m›; obtain ⟨j₀⟩ := ‹Nonempty n›
  let a := μ - 1; have ha : 0 < a := sub_pos.mpr hμ
  let b := -2 * (B k₀ i₀ j₀).re; let c := ∑ k, ‖B k‖ ^ 2 + μ * r_th
  let s := max 1 ((|b| + |c - C| + 1) / a); have hs1 : 1 ≤ s := le_max_left _ _
  have hs2 : |b| + |c - C| + 1 ≤ a * s :=
    (div_le_iff₀ ha).mp (le_max_right _ _) |>.trans_eq (mul_comm _ _)
  let Y : ι → Matrix m n ℂ := fun k ↦ if k = k₀ then singleMatrix i₀ j₀ (s : ℂ) else 0
  have hYn : ∑ k, ‖Y k‖ ^ 2 = s ^ 2 := by
    rw [Finset.sum_eq_single k₀ (fun _ _ hk ↦ by simp [Y, hk]) (by simp)]
    simp only [Y, ↓reduceIte, frobeniusNormSq_singleMatrix, Complex.normSq_ofReal, ← sq]
  have hYt : ∑ k, (((B k)ᴴ * Y k).trace).re = s * (B k₀ i₀ j₀).re := by
    rw [Finset.sum_eq_single k₀ (fun _ _ hk ↦ by simp [Y, hk]) (by simp)]
    simp [Y, re_trace_conjTranspose_mul_singleMatrix, Complex.mul_re]; ring
  refine ⟨Y, ?_⟩; rw [sensingAuxLagrangian_eq, hYn, hYt]
  have hv : (1 - μ) * s ^ 2 - 2 * (s * (B k₀ i₀ j₀).re) + ∑ k, ‖B k‖ ^ 2 +
      μ * r_th = -a * s ^ 2 + b * s + c := by dsimp only [a, b, c]; ring
  nlinarith [le_abs_self b, le_abs_self (c - C), abs_nonneg (c - C)]
/-- At `μ = 1`, if some `B k` is nonzero, the sensing Lagrangian is unbounded below. -/
theorem sensingAuxLagrangian_unbounded_eq_one (B : ι → Matrix m n ℂ) (r_th : ℝ)
    (hB : ∃ k, B k ≠ 0) (C : ℝ) : ∃ Y : ι → Matrix m n ℂ, sensingAuxLagrangian B r_th Y 1 < C := by
  classical
  obtain ⟨k₀, hk₀⟩ := hB; obtain ⟨i₀, j₀, hz⟩ : ∃ i₀ j₀, B k₀ i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hk₀ (Matrix.ext hall)
  let z₀ := B k₀ i₀ j₀; have hnz : 0 < Complex.normSq z₀ := Complex.normSq_pos.mpr hz
  let c := ∑ k, ‖B k‖ ^ 2 + r_th; let s := (c - C + 1) / (2 * Complex.normSq z₀)
  let Y : ι → Matrix m n ℂ := fun k ↦ if k = k₀ then singleMatrix i₀ j₀ ((s : ℂ) * z₀) else 0
  have hYt : ∑ k, (((B k)ᴴ * Y k).trace).re = s * Complex.normSq z₀ := by
    rw [Finset.sum_eq_single k₀ (fun _ _ hk ↦ by simp [Y, hk]) (by simp)]
    simp only [Y, ite_true, re_trace_conjTranspose_mul_singleMatrix]
    rw [show starRingEnd ℂ z₀ * ((s : ℂ) * z₀) = (s : ℂ) * (z₀ * starRingEnd ℂ z₀) by ring,
      Complex.mul_conj, Complex.mul_re]; simp
  refine ⟨Y, ?_⟩; rw [sensingAuxLagrangian_eq, hYt]
  have hk : 2 * (s * Complex.normSq z₀) = c - C + 1 := by dsimp only [s]; field_simp [hnz.ne']
  dsimp only [c] at hk; linarith
/-- On `[0, 1)`, `sensingAuxH B` is strictly increasing whenever `∑_k ‖B_k‖_F² > 0`. -/
theorem sensingAuxH_strictMonoOn (B : ι → Matrix m n ℂ)
    (hB : 0 < ∑ k, ‖B k‖ ^ 2) : StrictMonoOn (sensingAuxH B) (Set.Ico 0 1) := by
  intro a ha b hb hab; rw [Set.mem_Ico] at ha hb; rw [sensingAuxH_def, sensingAuxH_def]
  exact div_lt_div_of_pos_left hB (by nlinarith [hb.2])
    (sq_lt_sq' (by linarith [ha.2, hb.2]) (by linarith))
private lemma sum_frobeniusNormSq_sensingAuxSol (B : ι → Matrix m n ℂ) (μ : ℝ) :
    ∑ k, ‖sensingAuxSol μ B k‖ ^ 2 = sensingAuxH B μ := by
  rw [sensingAuxH_def]
  simp only [sensingAuxSol_def, frobenius_norm_sq_smul]
  rw [← Finset.mul_sum, inv_pow, mul_comm, ← div_eq_mul_inv]
/-- Global optimality, KKT, and strong duality for sensing QCQP when `M = ∑_k ‖B_k‖_F² > 0`. -/
theorem sensingAux_global_min_of_pos (B : ι → Matrix m n ℂ) {r_th : ℝ}
    (hB : 0 < ∑ k, ‖B k‖ ^ 2) (_hr : 0 ≤ r_th) :
    let μ := sensingAuxOptMu B r_th; let Ys := sensingAuxSol μ B
    μ ∈ Set.Ico 0 1 ∧ IsSensingAuxFeasible r_th Ys ∧
      μ * (∑ k, ‖Ys k‖ ^ 2 - r_th) = 0 ∧
      sensingAuxLagrangian B r_th Ys μ = sensingAuxObj B Ys ∧
      (∀ Y, sensingAuxObj B Ys ≤ sensingAuxLagrangian B r_th Y μ) ∧
      (∀ Y, IsSensingAuxFeasible r_th Y →
        sensingAuxObj B Ys + (1 - μ) * sensingAuxObj Ys Y ≤ sensingAuxObj B Y ∧
        (sensingAuxObj B Y ≤ sensingAuxObj B Ys ↔ Y = Ys)) := by
  set M := ∑ k, ‖B k‖ ^ 2; set μ := sensingAuxOptMu B r_th; set Ys := sensingAuxSol μ B
  have hμ : μ ∈ Set.Ico 0 1 := by
    rw [Set.mem_Ico]; dsimp only [μ]; rw [sensingAuxOptMu_def]; split_ifs with h
    · norm_num
    · have hgt : M < r_th := lt_of_not_ge h; have hrp : 0 < r_th := lt_trans hB hgt
      have h0 : 0 < Real.sqrt (M / r_th) := Real.sqrt_pos.mpr (div_pos hB hrp)
      have h1 : Real.sqrt (M / r_th) < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_one hrp).mpr hgt)
      exact ⟨by linarith, by linarith⟩
  have hfc : IsSensingAuxFeasible r_th Ys ∧ μ * (∑ k, ‖Ys k‖ ^ 2 - r_th) = 0 := by
    rw [isSensingAuxFeasible_iff, sum_frobeniusNormSq_sensingAuxSol, sensingAuxH_def]
    dsimp only [μ]; rw [sensingAuxOptMu_def]; split_ifs with h
    · exact ⟨by simpa using h, by simp⟩
    · have hrp : 0 < r_th := lt_trans hB (lt_of_not_ge h)
      have heq : M / (1 - (1 - Real.sqrt (M / r_th))) ^ 2 = r_th := by rw [sub_sub_cancel,
        Real.sq_sqrt (div_nonneg hB.le hrp.le), div_div_eq_mul_div, mul_div_cancel_left₀ _ hB.ne']
      exact ⟨heq.ge, by rw [heq, sub_self, mul_zero]⟩
  have hlag (Y) : sensingAuxLagrangian B r_th Y μ =
      sensingAuxObj B Ys + (1 - μ) * sensingAuxObj Ys Y := by
    rw [sensingAuxLagrangian_def, sensingAuxObj_def, sensingAuxObj_def, sensingAuxObj_def,
      sum_frobeniusNormSq_sub_scaled (by linarith [hμ.2] : 1 - μ ≠ 0) B Y Ys
        fun k ↦ (sensingAuxSol_def μ B k).symm]; linarith
  refine ⟨hμ, hfc.1, hfc.2, ?_, ?_, fun Y hY ↦ ?_⟩
  · rw [hlag]; dsimp only [Ys]; simp [sensingAuxObj_def]
  · intro Y; rw [hlag]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith [hμ.2]) (sum_frobeniusNormSq_nonneg _))
  have hbd : sensingAuxObj B Ys + (1 - μ) * sensingAuxObj Ys Y ≤ sensingAuxObj B Y := by
    have hpen : μ * (r_th - ∑ k, ‖Y k‖ ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      hμ.1 (sub_nonpos.mpr ((isSensingAuxFeasible_iff r_th Y).mp hY))
    have hle := hlag Y; rw [sensingAuxLagrangian_def] at hle; linarith
  refine ⟨hbd, ⟨fun hle ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  have h1m : 0 < 1 - μ := by linarith [hμ.2]
  have hz : sensingAuxObj Ys Y = 0 :=
    le_antisymm (by dsimp only [Ys] at hbd; nlinarith) (sum_frobeniusNormSq_nonneg _)
  simp only [sensingAuxObj_def, sum_frobeniusNormSq_eq_zero_iff, sub_eq_zero] at hz; exact funext hz
/-- Sphere optimality and absence of `[0, 1)` dual root when `M = ∑_k ‖B_k‖_F² = 0`. -/
theorem sensingAux_global_min_of_zero (B : ι → Matrix m n ℂ) {r_th : ℝ}
    (hB : ∑ k, ‖B k‖ ^ 2 = 0) (hr : 0 ≤ r_th) :
    (∀ Y, IsSensingAuxFeasible r_th Y → r_th ≤ sensingAuxObj B Y) ∧
      (∀ Y, ∑ k, ‖Y k‖ ^ 2 = r_th →
        IsSensingAuxFeasible r_th Y ∧ sensingAuxObj B Y = r_th) ∧
      (Nonempty ι → Nonempty m → Nonempty n →
        ∃ Y : ι → Matrix m n ℂ, IsSensingAuxFeasible r_th Y ∧ sensingAuxObj B Y = r_th) ∧
      (0 < r_th → ∀ μ, sensingAuxH B μ < r_th) := by
  have hobj (Y) : sensingAuxObj B Y = ∑ k, ‖Y k‖ ^ 2 := by
    simp [sensingAuxObj_def, sum_frobeniusNormSq_eq_zero_iff.mp hB]
  refine ⟨fun Y hY ↦ by rw [hobj]; exact hY, fun Y hY ↦ by
    rw [isSensingAuxFeasible_iff, hobj, hY]; exact ⟨le_rfl, rfl⟩,
    ?_, fun hrp _ ↦ by rw [sensingAuxH_def, hB, zero_div]; exact hrp⟩
  rintro ⟨k₀⟩ ⟨i₀⟩ ⟨j₀⟩; classical
  let Y : ι → Matrix m n ℂ := fun k ↦ if k = k₀ then singleMatrix i₀ j₀ (Real.sqrt r_th : ℂ) else 0
  have hYs : ∑ k, ‖Y k‖ ^ 2 = r_th := by
    rw [Finset.sum_eq_single k₀ (fun _ _ hk ↦ by simp [Y, hk]) (by simp)]
    simp only [Y, ↓reduceIte, frobeniusNormSq_singleMatrix, Complex.normSq_ofReal, ← sq,
      Real.sq_sqrt hr]
  exact ⟨Y, hYs.ge, by rw [hobj, hYs]⟩
end SensingAux

section SubproblemsYZ
variable {K N_t N_r : ℕ}
/-- Target-1 sensing SNR feasibility `γ_{1,th} σ_r² ≤ ∑_k ‖Y_k‖_F²`. -/
def IsCalYFeasible (γ₁_th σ_r : ℝ) (Y : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) : Prop :=
  IsSensingAuxFeasible (γ₁_th * σ_r ^ 2) Y
@[simp] lemma isCalYFeasible_iff (γ₁_th σ_r : ℝ) (Y : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) :
    IsCalYFeasible γ₁_th σ_r Y ↔ γ₁_th * σ_r ^ 2 ≤ ∑ k, ‖Y k‖ ^ 2 := Iff.rfl
/-- Closed-form KKT candidate `Y_k(μ₁) = (1 - μ₁)⁻¹ • (V₁ E₁ F_k)`. -/
noncomputable def calYSol (μ₁ : ℝ) (V₁ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) : Fin K → Matrix (Fin N_r) (Fin 2) ℂ :=
  sensingAuxSol μ₁ (fun k ↦ V₁ * vertSelect N_t * F k)
lemma calYSol_def (μ₁ V₁ F) : calYSol (K := K) (N_t := N_t) (N_r := N_r) μ₁ V₁ F =
    sensingAuxSol μ₁ (fun k ↦ V₁ * vertSelect N_t * F k) := by rfl
section
variable (V₁ : Matrix (Fin N_r) (Fin N_t) ℂ) (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
/-- Objective `∑_k ‖Y_k - V₁ E₁ F_k‖_F²` for the `{Y_k}` subproblem. -/
noncomputable def calYObj (Y : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) : ℝ :=
  sensingAuxObj (fun k ↦ V₁ * vertSelect N_t * F k) Y
lemma calYObj_def (Y) : calYObj V₁ F Y =
    sensingAuxObj (fun k ↦ V₁ * vertSelect N_t * F k) Y := by rfl
/-- Optimal dual multiplier `μ₁*` for the `{Y_k}` subproblem. -/
noncomputable def calYOptMu (γ₁_th σ_r : ℝ) : ℝ :=
  sensingAuxOptMu (fun k ↦ V₁ * vertSelect N_t * F k) (γ₁_th * σ_r ^ 2)
lemma calYOptMu_def (γ₁_th σ_r : ℝ) : calYOptMu V₁ F γ₁_th σ_r =
    sensingAuxOptMu (fun k ↦ V₁ * vertSelect N_t * F k) (γ₁_th * σ_r ^ 2) := by rfl
/-- Global optimality and strong duality for `{Y_k}` when `∑_k ‖V₁ E₁ F_k‖_F² > 0`. -/
theorem calY_global_min_of_M_pos {γ₁_th σ_r : ℝ}
    (hM : 0 < ∑ k, ‖V₁ * vertSelect N_t * F k‖ ^ 2) (hγ : 0 ≤ γ₁_th) :
    let μ₁ := calYOptMu V₁ F γ₁_th σ_r; let Ys := calYSol μ₁ V₁ F
    μ₁ ∈ Set.Ico 0 1 ∧ IsCalYFeasible γ₁_th σ_r Ys ∧
      μ₁ * (∑ k, ‖Ys k‖ ^ 2 - γ₁_th * σ_r ^ 2) = 0 ∧
      (∀ Y, IsCalYFeasible γ₁_th σ_r Y → calYObj V₁ F Ys + (1 - μ₁) * sensingAuxObj Ys Y ≤
        calYObj V₁ F Y ∧ (calYObj V₁ F Y ≤ calYObj V₁ F Ys ↔ Y = Ys)) :=
  let h := sensingAux_global_min_of_pos (fun k ↦ V₁ * vertSelect N_t * F k) hM
    (mul_nonneg hγ (sq_nonneg σ_r)); ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩
/-- Sphere optimality and no `[0, 1)` dual root for `{Y_k}` when `∑_k ‖V₁ E₁ F_k‖_F² = 0`. -/
theorem calY_global_min_of_M_zero {γ₁_th σ_r : ℝ}
    (hM : ∑ k, ‖V₁ * vertSelect N_t * F k‖ ^ 2 = 0) (hγ : 0 ≤ γ₁_th) :
    (∀ Y, IsCalYFeasible γ₁_th σ_r Y → γ₁_th * σ_r ^ 2 ≤ calYObj V₁ F Y) ∧
      (∀ Y, ∑ k, ‖Y k‖ ^ 2 = γ₁_th * σ_r ^ 2 →
        IsCalYFeasible γ₁_th σ_r Y ∧ calYObj V₁ F Y = γ₁_th * σ_r ^ 2) ∧
      (0 < K → 0 < N_r → ∃ Y, IsCalYFeasible γ₁_th σ_r Y ∧ calYObj V₁ F Y = γ₁_th * σ_r ^ 2) ∧
      (0 < γ₁_th * σ_r ^ 2 → ∀ μ₁, sensingAuxH (fun k ↦ V₁ * vertSelect N_t * F k) μ₁ <
        γ₁_th * σ_r ^ 2) :=
  let h := sensingAux_global_min_of_zero _ hM (mul_nonneg hγ (sq_nonneg σ_r))
  ⟨h.1, h.2.1, fun hK hNr ↦ h.2.2.1 ⟨⟨0, hK⟩⟩ ⟨⟨0, hNr⟩⟩ ⟨0⟩, h.2.2.2⟩
end
/-- Target-2 sensing SNR feasibility `γ_{2,th} σ_r² ≤ ∑_k ‖Z_k‖_F²`. -/
def IsCalZFeasible (γ₂_th σ_r : ℝ) (Z : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) : Prop :=
  IsSensingAuxFeasible (γ₂_th * σ_r ^ 2) Z
@[simp] lemma isCalZFeasible_iff (γ₂_th σ_r : ℝ) (Z : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) :
    IsCalZFeasible γ₂_th σ_r Z ↔ γ₂_th * σ_r ^ 2 ≤ ∑ k, ‖Z k‖ ^ 2 := Iff.rfl
/-- Closed-form KKT candidate `Z_k(μ₂) = (1 - μ₂)⁻¹ • (V₂ E₂ F_k)`. -/
noncomputable def calZSol (μ₂ : ℝ) (V₂ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) : Fin K → Matrix (Fin N_r) (Fin 2) ℂ :=
  sensingAuxSol μ₂ (fun k ↦ V₂ * horizSelect N_t * F k)
lemma calZSol_def (μ₂ V₂ F) : calZSol (K := K) (N_t := N_t) (N_r := N_r) μ₂ V₂ F =
    sensingAuxSol μ₂ (fun k ↦ V₂ * horizSelect N_t * F k) := by rfl
section
variable (V₂ : Matrix (Fin N_r) (Fin N_t) ℂ) (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
/-- Objective `∑_k ‖Z_k - V₂ E₂ F_k‖_F²` for the `{Z_k}` subproblem. -/
noncomputable def calZObj (Z : Fin K → Matrix (Fin N_r) (Fin 2) ℂ) : ℝ :=
  sensingAuxObj (fun k ↦ V₂ * horizSelect N_t * F k) Z
lemma calZObj_def (Z) : calZObj V₂ F Z =
    sensingAuxObj (fun k ↦ V₂ * horizSelect N_t * F k) Z := by rfl
/-- Optimal dual multiplier `μ₂*` for the `{Z_k}` subproblem. -/
noncomputable def calZOptMu (γ₂_th σ_r : ℝ) : ℝ :=
  sensingAuxOptMu (fun k ↦ V₂ * horizSelect N_t * F k) (γ₂_th * σ_r ^ 2)
lemma calZOptMu_def (γ₂_th σ_r : ℝ) : calZOptMu V₂ F γ₂_th σ_r =
    sensingAuxOptMu (fun k ↦ V₂ * horizSelect N_t * F k) (γ₂_th * σ_r ^ 2) := by rfl
/-- Global optimality and strong duality for `{Z_k}` when `∑_k ‖V₂ E₂ F_k‖_F² > 0`. -/
theorem calZ_global_min_of_M_pos {γ₂_th σ_r : ℝ}
    (hM : 0 < ∑ k, ‖V₂ * horizSelect N_t * F k‖ ^ 2) (hγ : 0 ≤ γ₂_th) :
    let μ₂ := calZOptMu V₂ F γ₂_th σ_r; let Zs := calZSol μ₂ V₂ F
    μ₂ ∈ Set.Ico 0 1 ∧ IsCalZFeasible γ₂_th σ_r Zs ∧
      μ₂ * (∑ k, ‖Zs k‖ ^ 2 - γ₂_th * σ_r ^ 2) = 0 ∧
      (∀ Z, IsCalZFeasible γ₂_th σ_r Z → calZObj V₂ F Zs + (1 - μ₂) * sensingAuxObj Zs Z ≤
        calZObj V₂ F Z ∧ (calZObj V₂ F Z ≤ calZObj V₂ F Zs ↔ Z = Zs)) :=
  let h := sensingAux_global_min_of_pos (fun k ↦ V₂ * horizSelect N_t * F k) hM
    (mul_nonneg hγ (sq_nonneg σ_r)); ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩
/-- Sphere optimality and no `[0, 1)` dual root for `{Z_k}` when `∑_k ‖V₂ E₂ F_k‖_F² = 0`. -/
theorem calZ_global_min_of_M_zero {γ₂_th σ_r : ℝ}
    (hM : ∑ k, ‖V₂ * horizSelect N_t * F k‖ ^ 2 = 0) (hγ : 0 ≤ γ₂_th) :
    (∀ Z, IsCalZFeasible γ₂_th σ_r Z → γ₂_th * σ_r ^ 2 ≤ calZObj V₂ F Z) ∧
      (∀ Z, ∑ k, ‖Z k‖ ^ 2 = γ₂_th * σ_r ^ 2 →
        IsCalZFeasible γ₂_th σ_r Z ∧ calZObj V₂ F Z = γ₂_th * σ_r ^ 2) ∧
      (0 < K → 0 < N_r → ∃ Z, IsCalZFeasible γ₂_th σ_r Z ∧ calZObj V₂ F Z = γ₂_th * σ_r ^ 2) ∧
      (0 < γ₂_th * σ_r ^ 2 → ∀ μ₂, sensingAuxH (fun k ↦ V₂ * horizSelect N_t * F k) μ₂ <
        γ₂_th * σ_r ^ 2) :=
  let h := sensingAux_global_min_of_zero _ hM (mul_nonneg hγ (sq_nonneg σ_r))
  ⟨h.1, h.2.1, fun hK hNr ↦ h.2.2.1 ⟨⟨0, hK⟩⟩ ⟨⟨0, hNr⟩⟩ ⟨0⟩, h.2.2.2⟩
end
/-- Equivalence between `(P1)` feasibility and consensus auxiliary feasibility when `σ_r > 0`. -/
theorem isP1Feasible_iff_auxFeasible {L : ℕ} (V₁ V₂ : Matrix (Fin N_r) (Fin N_t) ℂ)
    {σ_r : ℝ} (hσ : 0 < σ_r) (P₀ γ₁_th γ₂_th : ℝ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (φ : (Fin 2 × Fin 2) × Fin L → ℂ) :
    IsP1Feasible L V₁ V₂ σ_r P₀ γ₁_th γ₂_th F φ ↔
      IsCalYFeasible γ₁_th σ_r (fun k ↦ V₁ * vertSelect N_t * F k) ∧
        IsCalZFeasible γ₂_th σ_r (fun k ↦ V₂ * horizSelect N_t * F k) ∧
        IsCalXFeasible P₀ F ∧ IsUnitModulus φ := by
  rw [isP1Feasible_iff, radarSnr₁_eq_sum_norm_sq, radarSnr₂_eq_sum_norm_sq,
    le_div_iff₀ (sq_pos_of_pos hσ), le_div_iff₀ (sq_pos_of_pos hσ), isCalYFeasible_iff,
    isCalZFeasible_iff, isCalXFeasible_iff]
/-- Literal matrix `Δ({Y_k}, V₁) = ∑_k V₁ Y_k Y_kᴴ V₁ᴴ` from the source paper. -/
def literalDelta (V₁ : Matrix (Fin N_t) (Fin N_t) ℂ) (Y : Fin K → Matrix (Fin N_t) (Fin 2) ℂ) :
    Matrix (Fin N_t) (Fin N_t) ℂ := ∑ k, V₁ * Y k * (Y k)ᴴ * V₁ᴴ
lemma literalDelta_def (V₁ Y) : literalDelta (K := K) (N_t := N_t) V₁ Y =
    ∑ k, V₁ * Y k * (Y k)ᴴ * V₁ᴴ := by rfl
/-- Literal auxiliary function `h(μ₁, {Y_k}, V₁)` from the source paper. -/
noncomputable def literalH (μ₁ : ℝ) (V₁ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (Y : Fin K → Matrix (Fin N_t) (Fin 2) ℂ) : ℝ :=
  ∑ i : Fin N_t, (literalDelta V₁ Y i i).re / (1 - μ₁) ^ 2
lemma literalH_def (μ₁ V₁ Y) : literalH (K := K) (N_t := N_t) μ₁ V₁ Y =
    ∑ i : Fin N_t, (literalDelta V₁ Y i i).re / (1 - μ₁) ^ 2 := by rfl
/-- Disproof for `literalH`: when `M = 0` and `γ_{1,th} σ_r² > 0` (`V₁, F ≠ 0`),
`h(μ₁) < γ_{1,th} σ_r²` on `[0, 1)` while sphere solutions attain the minimum, and `literalH`
fails on `V₁, F'`. -/
theorem literalH_errata_counterexample :
    ∃ (V₁ : Matrix (Fin 1) (Fin 1) ℂ) (F F' : Fin 1 → Matrix (Fin 2 × Fin 1) (Fin 2) ℂ)
      (γ₁_th σ_r : ℝ), V₁ ≠ 0 ∧ F 0 ≠ 0 ∧ F' 0 ≠ 0 ∧ 0 < γ₁_th * σ_r ^ 2 ∧
      ∑ k, ‖V₁ * vertSelect 1 * F k‖ ^ 2 = 0 ∧
      (∀ μ₁ ∈ Set.Ico 0 1, sensingAuxH (fun k ↦ V₁ * vertSelect 1 * F k) μ₁ < γ₁_th * σ_r ^ 2) ∧
      (∃ Y, IsCalYFeasible γ₁_th σ_r Y ∧ calYObj V₁ F Y = γ₁_th * σ_r ^ 2) ∧
      literalH 0 V₁ (fun k ↦ V₁ * vertSelect 1 * F' k) ≠
        ∑ k, ((calYSol 0 V₁ F' k * (calYSol 0 V₁ F' k)ᴴ).trace).re := by
  let V₁ : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℂ) • 1
  let F : Fin 1 → Matrix (Fin 2 × Fin 1) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of fun (p, _) j ↦ if p = 1 ∧ j = 0 then 1 else 0
  let F' : Fin 1 → Matrix (Fin 2 × Fin 1) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of fun (p, _) j ↦ if p = 0 ∧ j = 0 then 1 else 0
  have hVF : V₁ * vertSelect 1 * F 0 = 0 := by ext i j; simp [V₁, F, Matrix.mul_apply,
    vertSelect_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hM0 : ∑ k, ‖V₁ * vertSelect 1 * F k‖ ^ 2 = 0 := by simp [hVF]
  have hmin0 := calY_global_min_of_M_zero V₁ F hM0 (by norm_num : (0 : ℝ) ≤ 1) (σ_r := 1)
  have hVF' : V₁ * vertSelect 1 * F' 0 = Matrix.of fun _ j ↦ if j = 0 then (2 : ℂ) else 0 := by
    ext i j; fin_cases i; fin_cases j <;> simp [V₁, F', Matrix.mul_apply, Fintype.sum_prod_type]
  have hlit : literalH 0 V₁ (fun k ↦ V₁ * vertSelect 1 * F' k) = 16 := by
    rw [literalH_def, literalDelta_def, Fin.sum_univ_one, Fin.sum_univ_one, hVF']
    norm_num [V₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hact : ∑ k, ((calYSol 0 V₁ F' k * (calYSol 0 V₁ F' k)ᴴ).trace).re = 4 := by
    rw [Fin.sum_univ_one, show calYSol 0 V₁ F' 0 = V₁ * vertSelect 1 * F' 0 by
      simp [calYSol_def, sensingAuxSol_def], hVF']
    norm_num [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
  refine ⟨V₁, F, F', 1, 1, fun h ↦ by simpa [V₁] using congrFun (congrFun h 0) 0,
    fun h ↦ by simpa [F] using congrFun (congrFun h (1, 0)) 0,
    fun h ↦ by simpa [F'] using congrFun (congrFun h (0, 0)) 0, by norm_num, hM0,
    fun μ₁ _ ↦ hmin0.2.2.2 (by norm_num) μ₁, hmin0.2.2.1 (by omega) (by omega),
    by rw [hlit, hact]; norm_num⟩
end SubproblemsYZ

end Papers.arxiv_2501_00909
