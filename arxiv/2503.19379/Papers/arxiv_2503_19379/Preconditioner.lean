module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhao Jin, Yinhua Xia, Yan Xu, "Kernel
   compensation method for Maxwell eigenproblem with mimetic finite difference discretization",
   arXiv:2503.19379, https://arxiv.org/abs/2503.19379v1, DOI: https://doi.org/10.1002/num.23171.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2503_19379.DeRhamAndHarmonic
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Kernel-Compensation Preconditioner and Condition-Number Bounds

Formalization of Section 5.1 (including Remark 5.1) of Jin, Xia, and Xu (`arXiv:2503.19379v1`),
proved under standard Lean axioms: preconditioner block form, Rayleigh-quotient and
functional-calculus condition-number bounds (`≤ max ε₁ 1 / min ε₀ 1`, and `≤ ε₁ / ε₀` when
`ε₀ ≤ 1 ≤ ε₁`) with disproof of unguarded `[ε₀, ε₁]`, and Remark 5.1 eigenvalue shift.
-/

public section
namespace Papers.arxiv_2503_19379
open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Preconditioner, Rayleigh Quotient, Condition Number, and Shift Remark (Section 5.1) -/
section PreconditionerSection
private lemma re_star_dotProduct_self {α : Type*} [Fintype α] (v : α → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : α, ‖v i‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
private lemma sum_norm_sq_eq_zero_iff {α : Type*} [Fintype α] (v : α → ℂ) :
    ∑ i : α, ‖v i‖ ^ 2 = 0 ↔ v = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), funext_iff]; simp
private lemma re_star_dotProduct_self_pos {α : Type*} [Fintype α] {v : α → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ v).re := by
  rw [re_star_dotProduct_self]; exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    fun h0 ↦ hv ((sum_norm_sq_eq_zero_iff v).mp h0.symm)
private lemma dot_mul_conjTranspose_self {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (x : m → ℂ) :
    star x ⬝ᵥ ((M * Mᴴ) *ᵥ x) = star (Mᴴ *ᵥ x) ⬝ᵥ (Mᴴ *ᵥ x) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]
private lemma dot_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (x : n → ℂ) : star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) = star (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

section
variable {ι : Type*} [Fintype ι]
/-- Kernel-compensation preconditioner `𝒫 = curl * curlᴴ + γ • (divᴴ * div)`. -/
def preconditioner (D : Fin 3 → Matrix ι ι ℂ) (γ : ℝ) : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ :=
  discreteCurl D * (discreteCurl D)ᴴ + (γ : ℂ) • ((discreteDiv D)ᴴ * discreteDiv D)
theorem preconditioner_def (D : Fin 3 → Matrix ι ι ℂ) (γ : ℝ) : preconditioner D γ =
    discreteCurl D * (discreteCurl D)ᴴ + (γ : ℂ) • ((discreteDiv D)ᴴ * discreteDiv D) := by rfl
@[simp, grind =] theorem preconditioner_apply (D : Fin 3 → Matrix ι ι ℂ) (γ : ℝ)
    (p q : Fin 3 × ι) : preconditioner D γ p q = (discreteCurl D * (discreteCurl D)ᴴ) p q +
      (γ : ℂ) * ((discreteDiv D)ᴴ * discreteDiv D) p q := by rfl
@[simp] theorem preconditioner_one_eq_vecLaplacian (D : Fin 3 → Matrix ι ι ℂ) :
    preconditioner D 1 = vecLaplacian D := by
  rw [preconditioner_def, vecLaplacian_eq, Complex.ofReal_one, one_smul]
theorem isHermitian_preconditioner (D : Fin 3 → Matrix ι ι ℂ) (γ : ℝ) :
    (preconditioner D γ).IsHermitian := by
  rw [preconditioner_def]; refine (Matrix.isHermitian_mul_conjTranspose_self _).add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (Matrix.isHermitian_conjTranspose_mul_self (discreteDiv D)).eq]
theorem posSemidef_preconditioner (D : Fin 3 → Matrix ι ι ℂ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (preconditioner D γ).PosSemidef := by
  rw [preconditioner_def]; exact (Matrix.posSemidef_self_mul_conjTranspose _).add
    ((Matrix.posSemidef_conjTranspose_mul_self _).smul (by exact_mod_cast hγ))
theorem preconditioner_apply_of_commute {D : Fin 3 → Matrix ι ι ℂ}
    (hcomm : ∀ i j, D i * (D j)ᴴ = (D j)ᴴ * D i) (γ : ℝ) (c₁ c₂ : Fin 3) (x y : ι) :
    preconditioner D γ (c₁, x) (c₂, y) = if c₁ = c₂ then
        ((γ : ℂ) • (D c₁ * (D c₁)ᴴ) + ∑ j ∈ Finset.univ.erase c₁, D j * (D j)ᴴ) x y
      else (((γ - 1 : ℝ) : ℂ) • ((D c₁)ᴴ * D c₂)) x y := by
  rw [preconditioner_def, Matrix.add_apply, Matrix.smul_apply, curl_mul_curl_conjTranspose_apply,
    div_conjTranspose_mul_div_apply, smul_eq_mul]
  fin_cases c₁ <;> fin_cases c₂ <;>
    (simp [Finset.sum_erase_eq_sub, Fin.sum_univ_three, ← hcomm _ _]; ring)
theorem posDef_preconditioner_of_finrank_harmonic_eq_zero [DecidableEq ι]
    {D : Fin 3 → Matrix ι ι ℂ} {γ : ℝ} (hγ : 0 < γ)
    (hdim : Module.finrank ℂ ↥(LinearMap.ker (discreteCurl D)ᴴ.toEuclideanLin ⊓
      LinearMap.ker (discreteDiv D).toEuclideanLin) = 0) : (preconditioner D γ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨isHermitian_preconditioner D γ, fun x hx ↦ ?_⟩
  refine lt_of_le_of_ne ((posSemidef_preconditioner D hγ.le).dotProduct_mulVec_nonneg x)
    fun h0 ↦ hx ?_
  have hre : (star x ⬝ᵥ (preconditioner D γ *ᵥ x)).re = 0 := by rw [← h0]; simp
  rw [preconditioner_def, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
    dot_mul_conjTranspose_self, re_star_dotProduct_self, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, Complex.re_ofReal_mul, dot_conjTranspose_mul_self,
    re_star_dotProduct_self] at hre
  have hs1 : 0 ≤ ∑ p, ‖((discreteCurl D)ᴴ *ᵥ x) p‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs2 : 0 ≤ ∑ q, ‖(discreteDiv D *ᵥ x) q‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : (discreteCurl D)ᴴ *ᵥ x = 0 := (sum_norm_sq_eq_zero_iff _).mp (by nlinarith)
  have h2 : discreteDiv D *ᵥ x = 0 := (sum_norm_sq_eq_zero_iff _).mp (by nlinarith)
  have hmem : WithLp.toLp 2 x ∈ LinearMap.ker (discreteCurl D)ᴴ.toEuclideanLin ⊓
      LinearMap.ker (discreteDiv D).toEuclideanLin := by
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]; simp [h1, h2]
  rw [Submodule.finrank_eq_zero.mp hdim, Submodule.mem_bot] at hmem
  exact congrArg WithLp.ofLp hmem
end

/-- Generalized Rayleigh quotient `ρ(x)` of `A (diagonal d) Aᴴ + γ Bᴴ B` over `A Aᴴ + γ Bᴴ B`. -/
noncomputable def rayleighQuotient {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m]
    (A : Matrix m m ℂ) (B : Matrix p m ℂ) (d : m → ℝ) (γ : ℝ) (x : m → ℂ) : ℝ :=
  (star x ⬝ᵥ ((A * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Aᴴ + (γ : ℂ) • (Bᴴ * B)) *ᵥ x)).re /
    (star x ⬝ᵥ ((A * Aᴴ + (γ : ℂ) • (Bᴴ * B)) *ᵥ x)).re
theorem rayleighQuotient_def {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m]
    (A : Matrix m m ℂ) (B : Matrix p m ℂ) (d : m → ℝ) (γ : ℝ) : rayleighQuotient A B d γ = fun x ↦
      (star x ⬝ᵥ ((A * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Aᴴ + (γ : ℂ) • (Bᴴ * B)) *ᵥ x)).re /
        (star x ⬝ᵥ ((A * Aᴴ + (γ : ℂ) • (Bᴴ * B)) *ᵥ x)).re := by rfl
@[simp, grind =] theorem rayleighQuotient_apply {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] (A : Matrix m m ℂ) (B : Matrix p m ℂ) (d : m → ℝ) (γ : ℝ) (x : m → ℂ) :
    rayleighQuotient A B d γ x =
      (star x ⬝ᵥ ((A * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Aᴴ + (γ : ℂ) • (Bᴴ * B)) *ᵥ x)).re /
        (star x ⬝ᵥ ((A * Aᴴ + (γ : ℂ) • (Bᴴ * B)) *ᵥ x)).re := by rfl
private lemma re_star_dot_mul_diag_conjTranspose {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (d : m → ℝ) (x : m → ℂ) :
    (star x ⬝ᵥ ((A * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Aᴴ) *ᵥ x)).re =
      ∑ i : m, d i * ‖(Aᴴ *ᵥ x) i‖ ^ 2 := by
  have hrew : star x ⬝ᵥ ((A * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Aᴴ) *ᵥ x) =
      star (Aᴴ *ᵥ x) ⬝ᵥ (Matrix.diagonal (fun i ↦ (d i : ℂ)) *ᵥ (Aᴴ *ᵥ x)) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hrew, dotProduct, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Matrix.mulVec_diagonal, Complex.star_def, ← mul_assoc, mul_comm _ (d i : ℂ),
    mul_assoc, Complex.re_ofReal_mul, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
theorem rayleighQuotient_mem_Icc {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m]
    (A : Matrix m m ℂ) (B : Matrix p m ℂ) {d : m → ℝ} {ε₀ ε₁ γ : ℝ} (hγ : 0 < γ)
    (hd : ∀ i, ε₀ ≤ d i ∧ d i ≤ ε₁) {x : m → ℂ}
    (hdenom : 0 < (star x ⬝ᵥ ((A * Aᴴ + (γ : ℂ) • (Bᴴ * B)) *ᵥ x)).re) :
    min ε₀ 1 ≤ rayleighQuotient A B d γ x ∧ rayleighQuotient A B d γ x ≤ max ε₁ 1 := by
  have hform : ∀ f : m → ℝ,
      (star x ⬝ᵥ ((A * Matrix.diagonal (fun i ↦ (f i : ℂ)) * Aᴴ + (γ : ℂ) • (Bᴴ * B)) *ᵥ x)).re =
        (∑ i : m, f i * ‖(Aᴴ *ᵥ x) i‖ ^ 2) + γ * ∑ j : p, ‖(B *ᵥ x) j‖ ^ 2 := fun f ↦ by
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, re_star_dot_mul_diag_conjTranspose,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
      dot_conjTranspose_mul_self, re_star_dotProduct_self]
  have hden : (star x ⬝ᵥ ((A * Aᴴ + (γ : ℂ) • (Bᴴ * B)) *ᵥ x)).re =
      (∑ i : m, ‖(Aᴴ *ᵥ x) i‖ ^ 2) + γ * ∑ j : p, ‖(B *ᵥ x) j‖ ^ 2 := by
    simpa [one_mul] using hform (fun _ ↦ 1)
  set S₁ := ∑ i : m, ‖(Aᴴ *ᵥ x) i‖ ^ 2; set S₂ := γ * ∑ j : p, ‖(B *ᵥ x) j‖ ^ 2
  set N₁ := ∑ i : m, d i * ‖(Aᴴ *ᵥ x) i‖ ^ 2
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS₂ : 0 ≤ S₂ := mul_nonneg hγ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlo : ε₀ * S₁ ≤ N₁ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hd i).1 (sq_nonneg _)
  have hhi : N₁ ≤ ε₁ * S₁ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hd i).2 (sq_nonneg _)
  rw [rayleighQuotient_apply, hform d, hden]; rw [hden] at hdenom
  exact ⟨(le_div_iff₀ hdenom).mpr (by nlinarith [min_le_left ε₀ 1, min_le_right ε₀ 1]),
    (div_le_iff₀ hdenom).mpr (by nlinarith [le_max_left ε₁ 1, le_max_right ε₁ 1])⟩
theorem rayleighQuotient_mem_Icc_of_le_one_le {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] (A : Matrix m m ℂ) (B : Matrix p m ℂ) {d : m → ℝ} {ε₀ ε₁ γ : ℝ} (hγ : 0 < γ)
    (hε₀ : ε₀ ≤ 1) (hε₁ : 1 ≤ ε₁) (hd : ∀ i, ε₀ ≤ d i ∧ d i ≤ ε₁) {x : m → ℂ}
    (hdenom : 0 < (star x ⬝ᵥ ((A * Aᴴ + (γ : ℂ) • (Bᴴ * B)) *ᵥ x)).re) :
    ε₀ ≤ rayleighQuotient A B d γ x ∧ rayleighQuotient A B d γ x ≤ ε₁ := by
  have h := rayleighQuotient_mem_Icc A B hγ hd hdenom; rwa [min_eq_left hε₀, max_eq_left hε₁] at h
/-- Without `ε₀ ≤ 1 ≤ ε₁`, `rayleighQuotient ∈ [ε₀, ε₁]` fails on `N = 2` with `M₀ = 2 • I`. -/
theorem erratum_preconditioner_rayleigh_disproof :
    let D := dOp (diffMat1D 2) (avgMat1D 2) 1 0; let A := discreteCurl D; let B := discreteDiv D
    let d : VecGrid3D 2 → ℝ := fun _ ↦ 2; let ε₀ : ℝ := 2; let ε₁ : ℝ := 2; let γ : ℝ := 1
    let x : VecGrid3D 2 → ℂ := Bᴴ *ᵥ Pi.single (0, 0, 0) (1 : ℂ)
    0 < ε₀ ∧ 0 < γ ∧ (∀ i, ε₀ ≤ d i ∧ d i ≤ ε₁) ∧
      0 < (star x ⬝ᵥ ((A * Aᴴ + (γ : ℂ) • (Bᴴ * B)) *ᵥ x)).re ∧ rayleighQuotient A B d γ x = 1 ∧
      ¬ (ε₀ ≤ rayleighQuotient A B d γ x ∧ rayleighQuotient A B d γ x ≤ ε₁) := by
  intro D A B d ε₀ ε₁ γ x
  have hAx : Aᴴ *ᵥ x = 0 := by
    have hdc : discreteDiv D * discreteCurl D = 0 := by
      simpa only [D, diffMat1D_def, avgMat1D_def] using
        discreteDiv_dOp_mul_discreteCurl_eq_zero (diffVec1D 2) (avgVec1D 2) 1 0
    change (discreteCurl D)ᴴ *ᵥ ((discreteDiv D)ᴴ *ᵥ _) = 0
    rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, hdc, Matrix.conjTranspose_zero,
      Matrix.zero_mulVec]
  have hBx_pos : 0 < (star (B *ᵥ x) ⬝ᵥ (B *ᵥ x)).re := re_star_dotProduct_self_pos fun h0 ↦ by
    have hB6 : (B *ᵥ x) (0, 0, 0) = 6 := by
      simp only [B, x, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, discreteDiv_apply,
        Matrix.conjTranspose_apply, Pi.single_apply, Fin.sum_univ_three, Fin.sum_univ_two]
      norm_num [D, dOp_apply, kOp_zero, kOp_one, kOp_two, lOp_zero, lOp_one, lOp_two,
        diffMat1D_apply, diffVec1D_apply, avgMat1D_apply]
    have hx0 := congrFun h0 (0, 0, 0); rw [hB6] at hx0; norm_num at hx0
  have hform : ∀ c : ℝ, (star x ⬝ᵥ ((A * Matrix.diagonal (fun _ ↦ (c : ℂ)) * Aᴴ +
      (γ : ℂ) • (Bᴴ * B)) *ᵥ x)).re = (star (B *ᵥ x) ⬝ᵥ (B *ᵥ x)).re := fun c ↦ by
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, re_star_dot_mul_diag_conjTranspose,
      hAx]; simp [dot_conjTranspose_mul_self, γ]
  have hden : (star x ⬝ᵥ ((A * Aᴴ + (γ : ℂ) • (Bᴴ * B)) *ᵥ x)).re =
      (star (B *ᵥ x) ⬝ᵥ (B *ᵥ x)).re := by simpa using hform 1
  have hrq : rayleighQuotient A B d γ x = 1 := by
    rw [rayleighQuotient_apply, hform 2, hden, div_self hBx_pos.ne']
  exact ⟨by norm_num, by norm_num, fun _ ↦ ⟨le_rfl, le_rfl⟩, hden ▸ hBx_pos, hrq,
    by rw [hrq]; norm_num [ε₀]⟩

section PreconditionedSpectrum
variable {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m]
private lemma pos_of_mem_spectrum_posDef {P : Matrix m m ℂ} (hP : P.PosDef)
    {t : ℝ} (ht : t ∈ spectrum ℝ P) : 0 < t := by
  rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
  rcases ht with ⟨i, rfl⟩; exact hP.eigenvalues_pos i
theorem isHermitian_invSqrt_cfc_and_mul_self {P : Matrix m m ℂ} (hP : P.PosDef) :
    let S : Matrix m m ℂ := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) P
    S.IsHermitian ∧ IsUnit S ∧ S * S = P⁻¹ ∧ S * P * S = 1 := by
  intro S
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ P) := P.finite_real_spectrum.continuousOn
  have hmul_id : ∀ f g : ℝ → ℝ, (∀ t ∈ spectrum ℝ P, f t * g t = 1) → cfc f P * cfc g P = 1 :=
    fun f g hfg ↦ by
      rw [← cfc_mul f g P (hc f) (hc g), ← cfc_one ℝ P hP.isHermitian.isSelfAdjoint]
      exact cfc_congr fun t ht ↦ by simpa only [Pi.one_apply] using hfg t ht
  have hsc : ∀ t ∈ spectrum ℝ P, (Real.sqrt t)⁻¹ * t * (Real.sqrt t)⁻¹ = 1 := fun t ht ↦ by
    have hp := pos_of_mem_spectrum_posDef hP ht
    rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hSPS : S * P * S = 1 := by
    dsimp only [S]; rw [hP.isHermitian.cfc_mul]; exact hmul_id _ _ hsc
  have hSS_P : (S * S) * P = 1 := by
    dsimp only [S]; rw [Matrix.mul_assoc, hP.isHermitian.cfc_mul]
    exact hmul_id _ _ fun t ht ↦ by simpa only [mul_assoc, mul_comm t] using hsc t ht
  exact ⟨(IsSelfAdjoint.cfc : IsSelfAdjoint S), isUnit_iff_exists.mpr ⟨cfc Real.sqrt P,
    hmul_id _ _ fun t ht ↦ inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (pos_of_mem_spectrum_posDef hP
      ht)), hmul_id _ _ fun t ht ↦ mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr
      (pos_of_mem_spectrum_posDef hP ht))⟩, by rw [← Matrix.mul_one (S * S),
      ← P.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit), ← Matrix.mul_assoc,
      hSS_P, Matrix.one_mul], hSPS⟩
/-- Similarity `P⁻¹ * K = S * (S * K * S) * S⁻¹`, preserving `charpoly` and `spectrum ℂ`. -/
theorem inv_mul_eq_invSqrt_cfc_conj {P : Matrix m m ℂ} (hP : P.PosDef) (K : Matrix m m ℂ) :
    let S : Matrix m m ℂ := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) P
    P⁻¹ * K = S * (S * K * S) * S⁻¹ ∧ (P⁻¹ * K).charpoly = (S * K * S).charpoly ∧
      spectrum ℂ (P⁻¹ * K) = spectrum ℂ (S * K * S) := by
  intro S; obtain ⟨_, hUnit, hSS, _⟩ := isHermitian_invSqrt_cfc_and_mul_self hP
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hUnit
  have hconj : P⁻¹ * K = S * (S * K * S) * S⁻¹ := by
    dsimp only [S] at hS_det ⊢; rw [← hSS, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      S.mul_nonsing_inv hS_det, Matrix.mul_one]
  refine ⟨hconj, by dsimp only [S]; rw [← hSS, Matrix.mul_assoc,
    Matrix.charpoly_mul_comm S (S * K), Matrix.mul_assoc], ?_⟩
  rw [hconj]; ext z; simp only [spectrum.mem_iff, not_iff_not, Matrix.isUnit_iff_isUnit_det]
  dsimp only [S] at hS_det ⊢
  have hsub : algebraMap ℂ (Matrix m m ℂ) z - S * (S * K * S) * S⁻¹ =
      S * (algebraMap ℂ (Matrix m m ℂ) z - S * K * S) * S⁻¹ := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, S.mul_nonsing_inv hS_det]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    S.mul_nonsing_inv hS_det, Matrix.det_one, one_mul]

section
variable (A : Matrix m m ℂ) (B : Matrix p m ℂ) {d : m → ℝ} {ε₀ ε₁ γ : ℝ}
private lemma isHermitian_kcmDiag (d : m → ℝ) (γ : ℝ) :
    (A * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Aᴴ + (γ : ℂ) • (Bᴴ * B)).IsHermitian := by
  refine Matrix.IsHermitian.add ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
      show star (fun i ↦ (d i : ℂ)) = fun i ↦ (d i : ℂ) by ext i; simp, Matrix.mul_assoc]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (Matrix.isHermitian_conjTranspose_mul_self B).eq]
private lemma preconditioned_rayleigh_bounds (hγ : 0 < γ) (hd : ∀ i, ε₀ ≤ d i ∧ d i ≤ ε₁)
    (hP : (A * Aᴴ + (γ : ℂ) • (Bᴴ * B)).PosDef) {v : m → ℂ} (hv : v ≠ 0) :
    let P := A * Aᴴ + (γ : ℂ) • (Bᴴ * B); let S := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) P
    let K := A * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Aᴴ + (γ : ℂ) • (Bᴴ * B)
    min ε₀ 1 * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((S * K * S) *ᵥ v)).re ∧
      (star v ⬝ᵥ ((S * K * S) *ᵥ v)).re ≤ max ε₁ 1 * (star v ⬝ᵥ v).re := by
  intro P S K; obtain ⟨hS, _, _, hSPS⟩ := isHermitian_invSqrt_cfc_and_mul_self hP
  set x : m → ℂ := S *ᵥ v; have hv_pos := re_star_dotProduct_self_pos hv
  have hxP : star x ⬝ᵥ (P *ᵥ x) = star v ⬝ᵥ v := by
    dsimp only [x]; rw [Matrix.star_mulVec]; dsimp only [S, P]
    rw [hS.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSPS,
      Matrix.one_mulVec]
  have hxK : star x ⬝ᵥ (K *ᵥ x) = star v ⬝ᵥ ((S * K * S) *ᵥ v) := by
    dsimp only [x]; rw [Matrix.star_mulVec]; dsimp only [S, P]
    rw [hS.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  obtain ⟨hlo, hhi⟩ := rayleighQuotient_mem_Icc A B hγ hd (hxP ▸ hv_pos)
  rw [rayleighQuotient_apply, hxK, hxP] at hlo hhi
  exact ⟨(le_div_iff₀ hv_pos).mp hlo, (div_le_iff₀ hv_pos).mp hhi⟩
theorem posDef_preconditioned_kcm (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hd : ∀ i, ε₀ ≤ d i ∧ d i ≤ ε₁)
    (hP : (A * Aᴴ + (γ : ℂ) • (Bᴴ * B)).PosDef) :
    let P := A * Aᴴ + (γ : ℂ) • (Bᴴ * B); let S := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) P
    let K := A * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Aᴴ + (γ : ℂ) • (Bᴴ * B)
    (S * K * S).PosDef := by
  intro P S K; obtain ⟨hS, _, _, _⟩ := isHermitian_invSqrt_cfc_and_mul_self hP
  have hSKS_herm : (S * K * S).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    dsimp only [S, K, P]; rw [hS.eq, (isHermitian_kcmDiag A B d γ).eq, ← Matrix.mul_assoc]
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hSKS_herm, fun v hv ↦ ?_⟩
  rw [Complex.pos_iff]; refine ⟨lt_of_lt_of_le (mul_pos (lt_min hε₀ zero_lt_one)
    (re_star_dotProduct_self_pos hv)) (preconditioned_rayleigh_bounds A B hγ hd hP hv).1, ?_⟩
  have hconj : star (star v ⬝ᵥ ((S * K * S) *ᵥ v)) = star v ⬝ᵥ ((S * K * S) *ᵥ v) := by
    conv_lhs => rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, hSKS_herm.eq,
      ← Matrix.dotProduct_mulVec]
  exact (Complex.conj_eq_iff_im.mp hconj).symm
theorem eigenvalues_preconditioned_kcm_mem_Icc (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (hd : ∀ i, ε₀ ≤ d i ∧ d i ≤ ε₁) (hP : (A * Aᴴ + (γ : ℂ) • (Bᴴ * B)).PosDef) (i : m) :
    let hSKS := (posDef_preconditioned_kcm A B hγ hε₀ hd hP).isHermitian
    min ε₀ 1 ≤ hSKS.eigenvalues i ∧ hSKS.eigenvalues i ≤ max ε₁ 1 := by
  intro hSKS; set v : EuclideanSpace ℂ m := hSKS.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hSKS.eigenvectorBasis.orthonormal.1 i
  have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ by
    have : v = 0 := congrArg (WithLp.toLp 2) h0; simp [this] at hv_norm
  have hv_dot : (star v.ofLp ⬝ᵥ v.ofLp).re = 1 := by
    have h1 : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv_norm]; simp
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    simpa using congrArg Complex.re h1
  obtain ⟨hlo, hhi⟩ := preconditioned_rayleigh_bounds A B hγ hd hP hv_ne
  rw [hSKS.mulVec_eigenvectorBasis i, dotProduct_smul, Complex.smul_re, hv_dot, smul_eq_mul,
    mul_one, mul_one] at hlo hhi; exact ⟨hlo, hhi⟩
/-- Spectral condition-number bound `‖S * K * S‖ * ‖(S * K * S)⁻¹‖ ≤ max ε₁ 1 / min ε₀ 1`. -/
theorem condNumber_preconditioned_kcm_le [Nonempty m] (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (hd : ∀ i, ε₀ ≤ d i ∧ d i ≤ ε₁) (hP : (A * Aᴴ + (γ : ℂ) • (Bᴴ * B)).PosDef) :
    let P := A * Aᴴ + (γ : ℂ) • (Bᴴ * B); let S := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) P
    let K := A * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Aᴴ + (γ : ℂ) • (Bᴴ * B)
    ‖S * K * S‖ * ‖(S * K * S)⁻¹‖ ≤ max ε₁ 1 / min ε₀ 1 := by
  intro P S K; have hSKS := posDef_preconditioned_kcm A B hγ hε₀ hd hP
  rw [hSKS.l2_opNorm_mul_l2_opNorm_inv]
  obtain ⟨⟨i_min, hi_min⟩, _⟩ := hSKS.isHermitian.isLeast_range_eigenvalues_minEigenvalue
  obtain ⟨⟨i_max, hi_max⟩, _⟩ := hSKS.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue
  exact (div_le_div_of_nonneg_right
    (hi_max ▸ (eigenvalues_preconditioned_kcm_mem_Icc A B hγ hε₀ hd hP i_max).2)
    hSKS.minEigenvalue_pos.le).trans (div_le_div_of_nonneg_left
      (le_trans zero_le_one (le_max_right ε₁ 1)) (lt_min hε₀ zero_lt_one)
      (hi_min ▸ (eigenvalues_preconditioned_kcm_mem_Icc A B hγ hε₀ hd hP i_min).1))
theorem condNumber_preconditioned_kcm_le_of_le_one_le [Nonempty m] (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (hε₀_one : ε₀ ≤ 1) (hε₁_one : 1 ≤ ε₁) (hd : ∀ i, ε₀ ≤ d i ∧ d i ≤ ε₁)
    (hP : (A * Aᴴ + (γ : ℂ) • (Bᴴ * B)).PosDef) :
    let P := A * Aᴴ + (γ : ℂ) • (Bᴴ * B); let S := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) P
    let K := A * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Aᴴ + (γ : ℂ) • (Bᴴ * B)
    let hSKS := (posDef_preconditioned_kcm A B hγ hε₀ hd hP).isHermitian
    (∀ i, ε₀ ≤ hSKS.eigenvalues i ∧ hSKS.eigenvalues i ≤ ε₁) ∧
      ‖S * K * S‖ * ‖(S * K * S)⁻¹‖ ≤ ε₁ / ε₀ := by
  intro P S K hSKS; refine ⟨fun i ↦ ?_, ?_⟩
  · have h := eigenvalues_preconditioned_kcm_mem_Icc A B hγ hε₀ hd hP i
    rwa [min_eq_left hε₀_one, max_eq_left hε₁_one] at h
  · have h := condNumber_preconditioned_kcm_le A B hγ hε₀ hd hP
    rwa [min_eq_left hε₀_one, max_eq_left hε₁_one] at h
end
end PreconditionedSpectrum

theorem isHermitian_add_smul_one {n : Type*} [DecidableEq n] {T : Matrix n n ℂ}
    (hT : T.IsHermitian) (c : ℝ) : (T + (c : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
  refine hT.add ?_; rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal]
theorem eigenvalues_add_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {T : Matrix n n ℂ} (hT : T.IsHermitian) (c : ℝ) (i : n) :
    (isHermitian_add_smul_one hT c).eigenvalues i = hT.eigenvalues i + c := by
  set hS := isHermitian_add_smul_one hT c
  have hchar : (T + (c : ℂ) • (1 : Matrix n n ℂ)).charpoly =
      T.charpoly.comp (Polynomial.X - Polynomial.C (c : ℂ)) := by
    rw [show T + (c : ℂ) • (1 : Matrix n n ℂ) = T - Matrix.scalar n (-(c : ℂ)) by
      rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, neg_smul, sub_neg_eq_add],
      Matrix.charpoly_sub_scalar, map_neg, sub_eq_add_neg]
  have hroots : (T + (c : ℂ) • (1 : Matrix n n ℂ)).charpoly.roots =
      Multiset.map (Complex.ofReal ∘ (fun j ↦ hT.eigenvalues₀ j + c)) Finset.univ.val := by
    rw [hchar, hT.charpoly_eq, Polynomial.prod_comp]
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      RCLike.ofReal_eq_complex_ofReal]
    let e : n ≃ Fin (Fintype.card n) :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) : Fin (Fintype.card n) ≃ n).symm
    have hprod_eq : (∏ x : n, (Polynomial.X - Polynomial.C (c : ℂ) -
        Polynomial.C (Complex.ofReal (hT.eigenvalues x)))) =
        ∏ j, (Polynomial.X - Polynomial.C ((hT.eigenvalues₀ j + c : ℝ) : ℂ)) :=
      Fintype.prod_equiv e _ _ fun x ↦ by
        change _ = Polynomial.X - Polynomial.C ((hT.eigenvalues₀ (e x) + c : ℝ) : ℂ)
        rw [Matrix.IsHermitian.eigenvalues, sub_sub, ← map_add, ← Complex.ofReal_add, add_comm]
    rw [hprod_eq, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]; rfl
    · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _
  have h0 : hS.eigenvalues₀ = fun j ↦ hT.eigenvalues₀ j + c := by
    rw [← List.ofFn_inj, ← hS.sort_roots_charpoly_eq_eigenvalues₀, hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_apply,
      RCLike.re_to_complex, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise; simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact (hT.eigenvalues₀_antitone.add_const c).sortedGE_ofFn
  change hS.eigenvalues₀ _ = hT.eigenvalues₀ _ + c; rw [h0]
theorem posDef_add_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {T : Matrix n n ℂ} (hT : T.PosSemidef) {c : ℝ} (hc : 0 < c) :
    (T + (c : ℂ) • (1 : Matrix n n ℂ)).PosDef ∧ IsUnit (T + (c : ℂ) • (1 : Matrix n n ℂ)) := by
  have hc1 : ((c : ℂ) • (1 : Matrix n n ℂ)).PosDef := by
    rw [show (c : ℂ) • (1 : Matrix n n ℂ) = Matrix.diagonal (fun _ ↦ (c : ℂ)) by
      ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]]
    exact Matrix.PosDef.diagonal fun _ ↦ by exact_mod_cast hc
  have hpd := Matrix.PosDef.posSemidef_add hT hc1; exact ⟨hpd, hpd.isUnit⟩
end PreconditionerSection

end Papers.arxiv_2503_19379
