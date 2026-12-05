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

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2503_19379.CoordinateTransform
public import Papers.arxiv_2503_19379.FFTSolver
public import Papers.arxiv_2503_19379.KernelCompensationFEM

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Distributive Smoother, Multigrid V-Cycle, Crystal Lattices, and End-to-End Witnesses

Formalization of Section 5.3 (`\label{MG_ilu}` and distributive smoother) and Section 6
(SC/FCC/BCC lattices, Brillouin high-symmetry points, band-gap ratio, curved dielectric domains,
BCC gyroid periodicity, and end-to-end photonic crystal theorems) of Jin, Xia, and Xu
(`arXiv:2503.19379v1`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_19379

open MeasureTheory
open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator

/-! ### 1. Section 5.3 Multigrid V-Cycle (`\label{MG_ilu}`, lines 958–974) -/
section MultigridVCycle
/-- Pre/post-smoothing update `x + SInv *ᵥ (b - A *ᵥ x)` with approximate inverse `SInv ≈ A⁻¹`. -/
def iluSmoothStep {m : Type*} [Fintype m]
    (A SInv : Matrix m m ℂ) (b x : m → ℂ) : m → ℂ := x + SInv *ᵥ (b - A *ᵥ x)
theorem iluSmoothStep_def {m : Type*} [Fintype m] (A SInv : Matrix m m ℂ) (b : m → ℂ) :
    iluSmoothStep A SInv b = fun x ↦ x + SInv *ᵥ (b - A *ᵥ x) := by rfl
@[simp, grind =] theorem iluSmoothStep_apply {m : Type*} [Fintype m]
    (A SInv : Matrix m m ℂ) (b x : m → ℂ) (i : m) :
    iluSmoothStep A SInv b x i = x i + (SInv *ᵥ (b - A *ᵥ x)) i := by rfl
@[simp] theorem iluSmoothStep_zero {m : Type*} [Fintype m] (A SInv : Matrix m m ℂ) :
    iluSmoothStep A SInv 0 0 = 0 := by ext i; simp [iluSmoothStep]
theorem iluSmoothStep_exact {m : Type*} [Fintype m] {A SInv : Matrix m m ℂ} {b x : m → ℂ}
    (hx : A *ᵥ x = b) : iluSmoothStep A SInv b x = x := by
  rw [iluSmoothStep_def]; dsimp only; rw [hx, sub_self, Matrix.mulVec_zero, add_zero]
theorem iluSmoothStep_iterate_exact {m : Type*} [Fintype m] {A SInv : Matrix m m ℂ}
    {b x : m → ℂ} (hx : A *ᵥ x = b) (k : ℕ) : (iluSmoothStep A SInv b)^[k] x = x := by
  induction k with
  | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, iluSmoothStep_exact hx]
theorem iluSmoothStep_error {m : Type*} [Fintype m] [DecidableEq m]
    {A SInv : Matrix m m ℂ} {b xExact : m → ℂ} (hx : A *ᵥ xExact = b) (x : m → ℂ) :
    xExact - iluSmoothStep A SInv b x = (1 - SInv * A) *ᵥ (xExact - x) := by
  rw [iluSmoothStep_def]; dsimp only
  rw [← hx, ← Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]; abel
theorem iluSmoothStep_iterate_error {m : Type*} [Fintype m] [DecidableEq m]
    {A SInv : Matrix m m ℂ} {b xExact : m → ℂ} (hx : A *ᵥ xExact = b) (x : m → ℂ) (k : ℕ) :
    xExact - (iluSmoothStep A SInv b)^[k] x = (1 - SInv * A) ^ k *ᵥ (xExact - x) := by
  induction k with | zero => simp | succ k ih =>
    rw [Function.iterate_succ_apply', iluSmoothStep_error hx, ih, Matrix.mulVec_mulVec, ← pow_succ']

section MGHierarchy
/-- Repaired recursive multigrid V-cycle (Algorithm 5.2, lines 958–974): level `0` solves
`(A 0)⁻¹ *ᵥ b`, and level `l + 1` applies `n₁` pre-smooths, coarse correction, and `n₂`
post-smooths. -/
noncomputable def multigridVCycle (n : ℕ → ℕ) (A SInv : ∀ l, Matrix (Fin (n l)) (Fin (n l)) ℂ)
    (R : ∀ l, Matrix (Fin (n l)) (Fin (n (l + 1))) ℂ)
    (P : ∀ l, Matrix (Fin (n (l + 1))) (Fin (n l)) ℂ) (n₁ n₂ : ℕ) :
    (l : ℕ) → (Fin (n l) → ℂ) → (Fin (n l) → ℂ) → (Fin (n l) → ℂ)
  | 0, _, b => (A 0)⁻¹ *ᵥ b
  | l + 1, x₀, b =>
    let x₁ := (iluSmoothStep (A (l + 1)) (SInv (l + 1)) b)^[n₁] x₀
    let r := b - A (l + 1) *ᵥ x₁
    let e := multigridVCycle n A SInv R P n₁ n₂ l 0 (R l *ᵥ r)
    (iluSmoothStep (A (l + 1)) (SInv (l + 1)) b)^[n₂] (x₁ + P l *ᵥ e)

section
variable (n : ℕ → ℕ) (A SInv : ∀ l, Matrix (Fin (n l)) (Fin (n l)) ℂ)
  (R : ∀ l, Matrix (Fin (n l)) (Fin (n (l + 1))) ℂ)
  (P : ∀ l, Matrix (Fin (n (l + 1))) (Fin (n l)) ℂ) (n₁ n₂ : ℕ)

@[simp, grind =] theorem multigridVCycle_zero (x₀ b : Fin (n 0) → ℂ) :
    multigridVCycle n A SInv R P n₁ n₂ 0 x₀ b = (A 0)⁻¹ *ᵥ b := by rfl
theorem multigridVCycle_succ (l : ℕ) (x₀ b : Fin (n (l + 1)) → ℂ) :
    multigridVCycle n A SInv R P n₁ n₂ (l + 1) x₀ b =
      let x₁ := (iluSmoothStep (A (l + 1)) (SInv (l + 1)) b)^[n₁] x₀
      let e := multigridVCycle n A SInv R P n₁ n₂ l 0 (R l *ᵥ (b - A (l + 1) *ᵥ x₁))
      (iluSmoothStep (A (l + 1)) (SInv (l + 1)) b)^[n₂] (x₁ + P l *ᵥ e) := by rfl
theorem multigridVCycle_zero_rhs (l : ℕ) : multigridVCycle n A SInv R P n₁ n₂ l 0 0 = 0 := by
  induction l with | zero => simp | succ l ih =>
    rw [multigridVCycle_succ]; dsimp only
    rw [iluSmoothStep_iterate_exact (Matrix.mulVec_zero _) n₁, Matrix.mulVec_zero, sub_self,
      Matrix.mulVec_zero, ih, Matrix.mulVec_zero, add_zero]
    exact iluSmoothStep_iterate_exact (Matrix.mulVec_zero _) n₂
/-- Fixed-point property of Algorithm 5.2: any exact solution `A l *ᵥ x = b` is preserved when
`IsUnit (A 0)`. -/
theorem multigridVCycle_exact_of_isUnit (hA0 : IsUnit (A 0)) (l : ℕ) {x b : Fin (n l) → ℂ}
    (hx : A l *ᵥ x = b) : multigridVCycle n A SInv R P n₁ n₂ l x b = x := by
  cases l with
  | zero => rw [multigridVCycle_zero, ← hx, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA0), Matrix.one_mulVec]
  | succ l =>
    rw [multigridVCycle_succ]; dsimp only
    rw [iluSmoothStep_iterate_exact hx n₁, hx, sub_self, Matrix.mulVec_zero,
      multigridVCycle_zero_rhs, Matrix.mulVec_zero, add_zero]
    exact iluSmoothStep_iterate_exact hx n₂
end

/-- Recursive V-cycle error propagation operator `E_l` for Algorithm 5.2. -/
noncomputable def mgErrorOp (n : ℕ → ℕ) (A SInv : ∀ l, Matrix (Fin (n l)) (Fin (n l)) ℂ)
    (R : ∀ l, Matrix (Fin (n l)) (Fin (n (l + 1))) ℂ)
    (P : ∀ l, Matrix (Fin (n (l + 1))) (Fin (n l)) ℂ) (n₁ n₂ : ℕ) :
    ∀ l, Matrix (Fin (n l)) (Fin (n l)) ℂ
  | 0 => 0
  | l + 1 => let K := 1 - SInv (l + 1) * A (l + 1)
    K ^ n₂ * (1 - P l * (1 - mgErrorOp n A SInv R P n₁ n₂ l) * (A l)⁻¹ * R l * A (l + 1)) *
      K ^ n₁

section
variable (n : ℕ → ℕ) (A SInv : ∀ l, Matrix (Fin (n l)) (Fin (n l)) ℂ)
  (R : ∀ l, Matrix (Fin (n l)) (Fin (n (l + 1))) ℂ)
  (P : ∀ l, Matrix (Fin (n (l + 1))) (Fin (n l)) ℂ) (n₁ n₂ : ℕ)

@[simp] theorem mgErrorOp_zero : mgErrorOp n A SInv R P n₁ n₂ 0 = 0 := by rfl
theorem mgErrorOp_succ (l : ℕ) : mgErrorOp n A SInv R P n₁ n₂ (l + 1) =
    let K := 1 - SInv (l + 1) * A (l + 1)
    K ^ n₂ * (1 - P l * (1 - mgErrorOp n A SInv R P n₁ n₂ l) * (A l)⁻¹ * R l * A (l + 1)) *
      K ^ n₁ := by rfl
/-- V-cycle error propagation: if `IsUnit (A k)` for all `k ≤ l` and `A l *ᵥ xExact = b`, then
`xExact - multigridVCycle ... l x b = mgErrorOp ... l *ᵥ (xExact - x)`. -/
theorem multigridVCycle_error_op :
    ∀ l, (∀ k ≤ l, IsUnit (A k)) → ∀ {xExact b : Fin (n l) → ℂ}, A l *ᵥ xExact = b →
      ∀ x : Fin (n l) → ℂ,
      xExact - multigridVCycle n A SInv R P n₁ n₂ l x b =
        mgErrorOp n A SInv R P n₁ n₂ l *ᵥ (xExact - x)
  | 0, hA, xExact, b, hx, x => by
    rw [multigridVCycle_zero, mgErrorOp_zero, Matrix.zero_mulVec, ← hx, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA 0 le_rfl)),
      Matrix.one_mulVec, sub_self]
  | l + 1, hA, xExact, b, hx, x => by
    rw [multigridVCycle_succ, mgErrorOp_succ]
    set x₁ := (iluSmoothStep (A (l + 1)) (SInv (l + 1)) b)^[n₁] x
    set r := b - A (l + 1) *ᵥ x₁; set e := multigridVCycle n A SInv R P n₁ n₂ l 0 (R l *ᵥ r)
    set eExact := (A l)⁻¹ *ᵥ (R l *ᵥ r)
    have heExact : A l *ᵥ eExact = R l *ᵥ r := by
      dsimp only [eExact]; rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA l (Nat.le_succ l))),
        Matrix.one_mulVec]
    have hIH := multigridVCycle_error_op l
      (fun k hk ↦ hA k (Nat.le_trans hk (Nat.le_succ l))) heExact 0
    rw [sub_zero] at hIH
    have he_eq : e = (1 - mgErrorOp n A SInv R P n₁ n₂ l) *ᵥ eExact := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← hIH]; ring
    have hx2 : xExact - (x₁ + P l *ᵥ e) = (1 - P l * (1 - mgErrorOp n A SInv R P n₁ n₂ l) *
        (A l)⁻¹ * R l * A (l + 1)) *ᵥ (xExact - x₁) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, he_eq, show eExact = (A l)⁻¹ *ᵥ (R l *ᵥ r) from rfl,
        show r = A (l + 1) *ᵥ (xExact - x₁) from by dsimp only [r]; rw [← hx, Matrix.mulVec_sub]]
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]; abel
    rw [iluSmoothStep_iterate_error hx (x₁ + P l *ᵥ e) n₂, hx2,
      iluSmoothStep_iterate_error hx x n₁, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end
end MGHierarchy

/-- **Erratum (`paper.tex`, Algorithm 5.2, line 966)**: `A₁⁻¹ *ᵥ x⁽⁰⁾` ignores `b₁`. -/
theorem erratum_alg52_base_uses_x0_disproof :
    let A₁ : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℂ) • 1; let b₁ : Fin 1 → ℂ := ![2]
    let xExact : Fin 1 → ℂ := ![1]; let x₀ : Fin 1 → ℂ := 0
    IsUnit A₁ ∧ A₁ *ᵥ xExact = b₁ ∧ A₁⁻¹ *ᵥ x₀ ≠ xExact := by
  intro A₁ b₁ xExact x₀
  refine ⟨by rw [Matrix.isUnit_iff_isUnit_det]; simp [A₁],
    by ext i; fin_cases i; simp [A₁, xExact, b₁, Matrix.smul_mulVec],
    fun heq ↦ by have := congrFun heq 0; simp [x₀, xExact] at this⟩

/-- **Erratum (`paper.tex`, Algorithm 5.2, line 968)**: the minus sign in
`x - SInv *ᵥ (b - A *ᵥ x)` doubles the error at exact `SInv = A⁻¹`, whereas `iluSmoothStep`
solves in one step. -/
theorem erratum_alg52_smooth_sign_disproof :
    let A : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℂ) • 1; let SInv : Matrix (Fin 1) (Fin 1) ℂ := A⁻¹
    let b : Fin 1 → ℂ := ![2]; let xExact : Fin 1 → ℂ := ![1]; let x₀ : Fin 1 → ℂ := 0
    let xPaper := x₀ - SInv *ᵥ (b - A *ᵥ x₀)
    A *ᵥ xExact = b ∧ xExact - xPaper = (2 : ℂ) • (xExact - x₀) ∧ xExact - xPaper ≠ 0 ∧
      iluSmoothStep A SInv b x₀ = xExact := by
  intro A SInv b xExact x₀ xPaper
  have hAinv : SInv = (2 : ℂ)⁻¹ • 1 := Matrix.inv_eq_right_inv
    (by ext i j; fin_cases i; fin_cases j; simp [A])
  have hxP : xPaper = ![-1] := by
    dsimp only [xPaper]; rw [hAinv]; ext i; fin_cases i; simp [A, b, x₀, Matrix.smul_mulVec]
  refine ⟨by ext i; fin_cases i; simp [A, xExact, b, Matrix.smul_mulVec],
    by rw [hxP]; ext i; fin_cases i; simp [xExact, x₀]; norm_num,
    fun h0 ↦ by rw [hxP] at h0; have := congrFun h0 0; simp [xExact] at this,
    by rw [iluSmoothStep_def, hAinv]; ext i; fin_cases i; simp [A, b, x₀, xExact,
      Matrix.smul_mulVec]⟩

/-- **Erratum (`paper.tex`, Algorithm 5.2, line 970)**: overwriting `x` with coarse correction
`MG(0, R *ᵥ r, A_c)` without adding `x₁ + P *ᵥ ·` fails even on exact `x₀`. -/
theorem erratum_alg52_correction_overwrites_disproof :
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ := 1; let A₀ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let R : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 1]]; let P : Matrix (Fin 2) (Fin 1) ℂ := Rᴴ
    let x₀ : Fin 2 → ℂ := ![1, -1]; let b : Fin 2 → ℂ := ![1, -1]
    A₁ *ᵥ x₀ = b ∧ (A₀⁻¹ *ᵥ (R *ᵥ (b - A₁ *ᵥ x₀)) = 0 ∧
      P *ᵥ (A₀⁻¹ *ᵥ (R *ᵥ (b - A₁ *ᵥ x₀))) ≠ x₀) := by
  intro A₁ A₀ R P x₀ b; refine ⟨by simp [A₁, x₀, b], by simp [A₁, x₀, b], ?_⟩
  simp only [A₁, Matrix.one_mulVec, show b - x₀ = 0 from by simp [b, x₀], Matrix.mulVec_zero]
  intro h0; have h1 := congrFun h0 0; simp [x₀] at h1
end MultigridVCycle

/-! ### 2. Distributive Smoother and MFD Specialization (Section 5.3, lines 976–1010) -/
section DistributiveSmoother
section AbstractSmoother
variable {ι₁ ι₂ : Type*} [Fintype ι₁]
/-- Right distributive smoother matrix `ℒ₀` (Section 5.3, line 995). -/
def distSmootherRight [DecidableEq ι₁] (B : Matrix ι₂ ι₁ ℂ) (γ : ℂ) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ := Matrix.fromBlocks 1 Bᴴ (γ • B) ((γ + 1) • (B * Bᴴ))
theorem distSmootherRight_def [DecidableEq ι₁] (B : Matrix ι₂ ι₁ ℂ) (γ : ℂ) :
    distSmootherRight B γ = Matrix.fromBlocks 1 Bᴴ (γ • B) ((γ + 1) • (B * Bᴴ)) := by rfl
@[simp, grind =] theorem distSmootherRight_apply [DecidableEq ι₁] (B : Matrix ι₂ ι₁ ℂ) (γ : ℂ)
    (i j : ι₁ ⊕ ι₂) : distSmootherRight B γ i j =
      Matrix.fromBlocks 1 Bᴴ (γ • B) ((γ + 1) • (B * Bᴴ)) i j := by rfl
variable [Fintype ι₂]
/-- Augmented `2 × 2` block system matrix `ℒ` (Section 5.3, line 991). -/
def augSystemMat [DecidableEq ι₂] (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₁ ℂ) (γ : ℂ) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ := Matrix.fromBlocks (A * Aᴴ + (γ + 1) • (Bᴴ * B)) (-Bᴴ) (-B) 1
theorem augSystemMat_def [DecidableEq ι₂] (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₁ ℂ) (γ : ℂ) :
    augSystemMat A B γ = Matrix.fromBlocks (A * Aᴴ + (γ + 1) • (Bᴴ * B)) (-Bᴴ) (-B) 1 := by rfl
@[simp, grind =] theorem augSystemMat_apply [DecidableEq ι₂] (A : Matrix ι₁ ι₁ ℂ)
    (B : Matrix ι₂ ι₁ ℂ) (γ : ℂ) (i j : ι₁ ⊕ ι₂) : augSystemMat A B γ i j =
      Matrix.fromBlocks (A * Aᴴ + (γ + 1) • (Bᴴ * B)) (-Bᴴ) (-B) 1 i j := by rfl
/-- Augmented-system equivalence: `(A Aᴴ + γ Bᴴ B) x = f ↔ ∃ p, ℒ [x; p] = [f; 0]`. -/
theorem augSystemMat_mulVec_iff [DecidableEq ι₂] (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₁ ℂ)
    (γ : ℂ) (x f : ι₁ → ℂ) : (A * Aᴴ + γ • (Bᴴ * B)) *ᵥ x = f ↔
      ∃ p : ι₂ → ℂ, augSystemMat A B γ *ᵥ Sum.elim x p = Sum.elim f 0 := by
  rw [augSystemMat_def]; constructor
  · intro hx; refine ⟨B *ᵥ x, ?_⟩
    rw [Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
    ext i; rcases i with i₁ | i₂
    · have hx₁ := congrFun hx i₁; simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, add_smul, one_smul, Pi.neg_apply] at hx₁ ⊢; linear_combination hx₁
    · simp
  · rintro ⟨p, hp⟩; rw [Matrix.fromBlocks_mulVec] at hp
    have hp_bot := congrArg (· ∘ Sum.inr) hp; have hp_top := congrArg (· ∘ Sum.inl) hp
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.neg_mulVec,
      Matrix.add_mulVec, Matrix.smul_mulVec] at hp_bot hp_top
    have hp_eq : p = B *ᵥ x := by ext i₂; have hb := congrFun hp_bot i₂; simp only [Pi.add_apply,
      Pi.neg_apply, Pi.zero_apply] at hb; linear_combination hb
    ext i₁; have ht := congrFun hp_top i₁; rw [hp_eq] at ht; simp only [Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_smul, one_smul, Pi.neg_apply] at ht ⊢; linear_combination ht
/-- **Distributive-smoother factorization**: when `B * A = 0`,
`ℒ * ℒ₀ = [[A Aᴴ + Bᴴ B, 0], [(γ - 1) B, γ B Bᴴ]]`. -/
theorem augSystemMat_mul_distSmootherRight [DecidableEq ι₁] [DecidableEq ι₂]
    {A : Matrix ι₁ ι₁ ℂ} {B : Matrix ι₂ ι₁ ℂ} (hBA : B * A = 0) (γ : ℂ) :
    augSystemMat A B γ * distSmootherRight B γ =
      Matrix.fromBlocks (A * Aᴴ + Bᴴ * B) 0 ((γ - 1) • B) (γ • (B * Bᴴ)) := by
  rw [augSystemMat_def, distSmootherRight_def, Matrix.fromBlocks_multiply]; congr 1
  · rw [Matrix.mul_one, Matrix.neg_mul, Matrix.mul_smul, add_smul, one_smul]; abel
  · rw [Matrix.add_mul, show A * Aᴴ * Bᴴ = 0 by rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
      hBA, Matrix.conjTranspose_zero, Matrix.mul_zero], zero_add, Matrix.smul_mul,
      Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_smul, add_neg_cancel]
  · rw [Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, sub_smul, one_smul, sub_eq_neg_add]
  · rw [Matrix.neg_mul, Matrix.one_mul, add_smul, one_smul]; abel
/-- **Solution recovery**: if `(ℒ ℒ₀) [y; q] = [f; 0]` and `B * A = 0`, then
`x := y + Bᴴ *ᵥ q` solves `(A Aᴴ + γ Bᴴ B) *ᵥ x = f`. -/
theorem distSmoother_recover_sol {A : Matrix ι₁ ι₁ ℂ} {B : Matrix ι₂ ι₁ ℂ} (hBA : B * A = 0)
    (γ : ℂ) {y f : ι₁ → ℂ} {q : ι₂ → ℂ}
    (hsol : Matrix.fromBlocks (A * Aᴴ + Bᴴ * B) 0 ((γ - 1) • B) (γ • (B * Bᴴ)) *ᵥ Sum.elim y q =
        Sum.elim f 0) : (A * Aᴴ + γ • (Bᴴ * B)) *ᵥ (y + Bᴴ *ᵥ q) = f := by
  classical
  rw [← augSystemMat_mul_distSmootherRight hBA γ, ← Matrix.mulVec_mulVec] at hsol
  set u := distSmootherRight B γ *ᵥ Sum.elim y q
  have hu : u = Sum.elim (y + Bᴴ *ᵥ q) (u ∘ Sum.inr) := by
    ext i; cases i <;> simp [u, distSmootherRight_def, Matrix.fromBlocks_mulVec]
  rw [hu] at hsol; exact (augSystemMat_mulVec_iff A B γ (y + Bᴴ *ᵥ q) f).mpr ⟨u ∘ Sum.inr, hsol⟩
/-- **Erratum (`paper.tex`, line 1000)**: stray `+ c` in the `(2, 1)` block of `ℒ ℒ₀` fails. -/
theorem erratum_distributive_smoother_shift_disproof [DecidableEq ι₁] [DecidableEq ι₂]
    {A : Matrix ι₁ ι₁ ℂ} {B : Matrix ι₂ ι₁ ℂ} (hBA : B * A = 0) (γ : ℂ) {c : Matrix ι₂ ι₁ ℂ}
    (hc : c ≠ 0) : augSystemMat A B γ * distSmootherRight B γ ≠
      Matrix.fromBlocks (A * Aᴴ + Bᴴ * B) 0 ((γ - 1) • B + c) (γ • (B * Bᴴ)) := by
  rw [augSystemMat_mul_distSmootherRight hBA γ]; intro heq
  exact hc (left_eq_add.mp (Matrix.fromBlocks_inj.mp heq).2.2.1)
end AbstractSmoother

section MFDSmoother
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- MFD distributive-smoother factorization (line 1000): `(1, 1)` block is
`1 ⊗ₖ scalarLaplacian D` and `(2, 2)` block is `γ • scalarLaplacian D`. -/
theorem augSystemMat_mul_distSmootherRight_mfd {D : Fin 3 → Matrix ι ι ℂ}
    (hcomm_mul : ∀ i j, D i * D j = D j * D i)
    (hcomm_adj : ∀ i j, D i * (D j)ᴴ = (D j)ᴴ * D i) (γ : ℂ) :
    augSystemMat (discreteCurl D) (discreteDiv D) γ * distSmootherRight (discreteDiv D) γ =
      Matrix.fromBlocks ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ scalarLaplacian D) 0
        ((γ - 1) • discreteDiv D) (γ • scalarLaplacian D) := by
  rw [augSystemMat_mul_distSmootherRight (discreteDiv_mul_discreteCurl_eq_zero hcomm_mul) γ,
    ← vecLaplacian_eq, vecLaplacian_eq_one_kronecker_scalarLaplacian hcomm_adj,
    ← scalarLaplacian_eq]
theorem augSystemMat_mul_distSmootherRight_dHatOp {N : ℕ} (v₁ v₀ : Fin N → ℝ) (h : ℝ)
    (α : Fin 3 → ℝ) (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (γ : ℂ) :
    let D := dHatOp (Matrix.rowCirculant v₁) (Matrix.rowCirculant v₀) h α Bmat
    augSystemMat (discreteCurl D) (discreteDiv D) γ * distSmootherRight (discreteDiv D) γ =
      Matrix.fromBlocks ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ scalarLaplacian D) 0
        ((γ - 1) • discreteDiv D) (γ • scalarLaplacian D) :=
  augSystemMat_mul_distSmootherRight_mfd (dHatOp_rowCirculant_mul_comm v₁ v₀ h α Bmat)
    (dHatOp_rowCirculant_mul_conjTranspose_comm v₁ v₀ h α Bmat) γ
/-- Lower-triangular block solve characterization when `IsUnit (scalarLaplacian D)` and `γ ≠ 0`. -/
theorem distSmoother_block_solve_iff {D : Fin 3 → Matrix ι ι ℂ}
    (hL : IsUnit (scalarLaplacian D)) {γ : ℂ} (hγ : γ ≠ 0) (y f : Fin 3 × ι → ℂ) (q : ι → ℂ) :
    Matrix.fromBlocks (vecLaplacian D) 0 ((γ - 1) • discreteDiv D) (γ • scalarLaplacian D) *ᵥ
        Sum.elim y q = Sum.elim f 0 ↔ vecLaplacian D *ᵥ y = f ∧
      q = -(((γ - 1) / γ) • ((scalarLaplacian D)⁻¹ *ᵥ (discreteDiv D *ᵥ y))) := by
  have hLdet : IsUnit (scalarLaplacian D).det := (Matrix.isUnit_iff_isUnit_det _).mp hL
  rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]; constructor
  · intro hsum
    have htop : vecLaplacian D *ᵥ y = f := by ext p; simpa using congrFun hsum (Sum.inl p)
    have hbot : ((γ - 1) • discreteDiv D) *ᵥ y + (γ • scalarLaplacian D) *ᵥ q = 0 := by
      ext p; simpa using congrFun hsum (Sum.inr p)
    have hLq : scalarLaplacian D *ᵥ q = -(((γ - 1) / γ) • (discreteDiv D *ᵥ y)) := by
      rw [Matrix.smul_mulVec, Matrix.smul_mulVec] at hbot
      have h2 := eq_neg_of_add_eq_zero_right hbot
      calc scalarLaplacian D *ᵥ q = γ⁻¹ • (γ • (scalarLaplacian D *ᵥ q)) := by
            rw [smul_smul, inv_mul_cancel₀ hγ, one_smul]
        _ = -((γ⁻¹ * (γ - 1)) • (discreteDiv D *ᵥ y)) := by rw [h2, smul_neg, smul_smul]
        _ = -(((γ - 1) / γ) • (discreteDiv D *ᵥ y)) := by rw [show γ⁻¹ * (γ - 1) = (γ - 1) / γ by
            ring]
    refine ⟨htop, ?_⟩
    calc q = ((scalarLaplacian D)⁻¹ * scalarLaplacian D) *ᵥ q := by
          rw [Matrix.nonsing_inv_mul _ hLdet, Matrix.one_mulVec]
      _ = (scalarLaplacian D)⁻¹ *ᵥ (scalarLaplacian D *ᵥ q) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = -(((γ - 1) / γ) • ((scalarLaplacian D)⁻¹ *ᵥ (discreteDiv D *ᵥ y))) := by
          rw [hLq, Matrix.mulVec_neg, Matrix.mulVec_smul]
  · rintro ⟨hy, rfl⟩
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, hy]
    congr 1
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_neg, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hLdet, Matrix.one_mulVec]
    ext p; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    field_simp [hγ]; ring
/-- Full 3D-FFT distributive-smoother solver on a simple cubic grid inside the Brillouin zone. -/
theorem distSmoother_fft_solve_dOp (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h) {α : Fin 3 → ℝ}
    (hα_ne : α ≠ 0) (hα_bz : ∀ c : Fin 3, |α c| ≤ Real.pi / ((N : ℝ) * h)) {γ : ℂ} (hγ : γ ≠ 0)
    (f : VecGrid3D N → ℂ) :
    let D := dOp (diffMat1D N) (avgMat1D N) h α
    let d : Grid3D N → ℂ := fun q ↦ (scalarLaplacianSimpleEig N h α q : ℂ)
    let y : VecGrid3D N → ℂ := fun (c, p) ↦ fftSolve3D N d (fun q ↦ f (c, q)) p
    let q : Grid3D N → ℂ := -(((γ - 1) / γ) • fftSolve3D N d (discreteDiv D *ᵥ y))
    let x : VecGrid3D N → ℂ := y + (discreteDiv D)ᴴ *ᵥ q
    (augSystemMat (discreteCurl D) (discreteDiv D) γ * distSmootherRight (discreteDiv D) γ) *ᵥ
        Sum.elim y q = Sum.elim f 0 ∧
      (discreteCurl D * (discreteCurl D)ᴴ + γ • ((discreteDiv D)ᴴ * discreteDiv D)) *ᵥ x = f := by
  intro D d y q x
  have hD_eq : D = dHatOp (Matrix.rowCirculant (diffVec1D N))
      (Matrix.rowCirculant (avgVec1D N)) h α 1 := by
    ext c p r; dsimp only [D]; rw [← diffMat1D_def, ← avgMat1D_def, dHatOp_one]
  have hcomm_mul : ∀ i j, D i * D j = D j * D i := by
    simpa only [← hD_eq] using dHatOp_rowCirculant_mul_comm (diffVec1D N) (avgVec1D N) h α 1
  have hL_unit : IsUnit (scalarLaplacian D) :=
    (posDef_scalarLaplacian_dOp_of_brillouinZone N hh hα_ne hα_bz).isUnit
  have hL_det : IsUnit (scalarLaplacian D).det := (Matrix.isUnit_iff_isUnit_det _).mp hL_unit
  obtain ⟨hfft_L, hfft_P1⟩ := fftSolve3D_scalarLaplacian_dOp_spec N hh hα_ne hα_bz
  have hy_vec : vecLaplacian D *ᵥ y = f := by
    rw [← preconditioner_one_eq_vecLaplacian, hfft_P1 f y]; intro c; ext p; rfl
  have hinv_fft : ∀ b : Grid3D N → ℂ, (scalarLaplacian D)⁻¹ *ᵥ b = fftSolve3D N d b := fun b ↦ by
    calc (scalarLaplacian D)⁻¹ *ᵥ b
        = (scalarLaplacian D)⁻¹ *ᵥ (scalarLaplacian D *ᵥ fftSolve3D N d b) := by
            dsimp only [D, d]; rw [hfft_L b]
      _ = ((scalarLaplacian D)⁻¹ * scalarLaplacian D) *ᵥ fftSolve3D N d b :=
            Matrix.mulVec_mulVec _ _ _
      _ = fftSolve3D N d b := by rw [Matrix.nonsing_inv_mul _ hL_det, Matrix.one_mulVec]
  have hblock' : Matrix.fromBlocks (discreteCurl D * (discreteCurl D)ᴴ +
        (discreteDiv D)ᴴ * discreteDiv D) 0 ((γ - 1) • discreteDiv D)
      (γ • (discreteDiv D * (discreteDiv D)ᴴ)) *ᵥ Sum.elim y q = Sum.elim f 0 := by
    rw [← vecLaplacian_eq, ← scalarLaplacian_eq]
    exact (distSmoother_block_solve_iff hL_unit hγ y f q).mpr
      ⟨hy_vec, by dsimp only [q]; rw [hinv_fft]⟩
  have hfact : (augSystemMat (discreteCurl D) (discreteDiv D) γ *
      distSmootherRight (discreteDiv D) γ) *ᵥ Sum.elim y q = Sum.elim f 0 := by
    rwa [augSystemMat_mul_distSmootherRight (discreteDiv_mul_discreteCurl_eq_zero hcomm_mul) γ]
  exact ⟨hfact, distSmoother_recover_sol (discreteDiv_mul_discreteCurl_eq_zero hcomm_mul) γ hblock'⟩
/-- Concrete 3D MFD specialization of the line 1000 distributive-smoother erratum. -/
theorem erratum_distributive_smoother_mfd_shift_disproof (γ : ℂ)
    {c : Matrix (Grid3D 2) (VecGrid3D 2) ℂ} (hc : c ≠ 0) :
    let D := dOp (diffMat1D 2) (avgMat1D 2) 1 0
    augSystemMat (discreteCurl D) (discreteDiv D) γ * distSmootherRight (discreteDiv D) γ ≠
      Matrix.fromBlocks (vecLaplacian D) 0 ((γ - 1) • discreteDiv D + c)
        (γ • scalarLaplacian D) := by
  intro D; have hBA : discreteDiv D * discreteCurl D = 0 := by
    simpa only [D, diffMat1D_def, avgMat1D_def] using
      discreteDiv_dOp_mul_discreteCurl_eq_zero (diffVec1D 2) (avgVec1D 2) 1 0
  rw [vecLaplacian_eq, scalarLaplacian_eq]
  exact erratum_distributive_smoother_shift_disproof hBA γ hc
/-- Concrete 3D MFD counterexample to unguarded Prop. 4.4 (`N = 2, h = 1, α = ![1,0,0], ε₀ = 1`). -/
theorem erratum_prop44_mfd_zero_eig_disproof :
    let D := dOp (diffMat1D 2) (avgMat1D 2) 1 ![1, 0, 0]; let A := discreteCurl D
    let B := discreteDiv D; let M₀ := edgePermInvMat (fun _ : Grid3D 2 ↦ (1 : ℝ))
    let v : VecGrid3D 2 → ℂ := Bᴴ *ᵥ Pi.single ((0, 0, 0) : Grid3D 2) (1 : ℂ)
    M₀.PosDef ∧ B * A = 0 ∧ v ≠ 0 ∧ (A * M₀ * Aᴴ) *ᵥ v = (0 : ℂ) • v ∧ B *ᵥ v ≠ 0 := by
  intro D A B M₀ v
  have hM₀ : M₀.PosDef := posDef_edgePermInvMat one_pos fun _ ↦ le_rfl
  have hBA : B * A = 0 := by simpa only [B, A, D, diffMat1D_def, avgMat1D_def] using
    discreteDiv_dOp_mul_discreteCurl_eq_zero (diffVec1D 2) (avgVec1D 2) 1 ![1, 0, 0]
  have hL_pd : (scalarLaplacian D).PosDef := posDef_scalarLaplacian_dOp_of_brillouinZone 2 one_pos
    (fun h ↦ by have := congrFun h 0; norm_num at this)
    (fun c ↦ by fin_cases c <;> dsimp <;> norm_num <;> linarith [Real.pi_gt_three])
  let x₀ : Grid3D 2 → ℂ := Pi.single ((0, 0, 0) : Grid3D 2) (1 : ℂ)
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ by have := congrFun h0 (0, 0, 0); simp [x₀] at this
  have hBv_ne : B *ᵥ v ≠ 0 := fun hBv0 ↦ lt_irrefl (0 : ℂ) (by
    have hLv0 : scalarLaplacian D *ᵥ x₀ = 0 := by
      simpa only [scalarLaplacian_eq, B, v, Matrix.mulVec_mulVec] using hBv0
    have hpos := hL_pd.dotProduct_mulVec_pos hx₀; rwa [hLv0, dotProduct_zero] at hpos)
  have hAv : (A * M₀ * Aᴴ) *ᵥ v = (0 : ℂ) • v := by
    have hAconj : Aᴴ *ᵥ v = 0 := by dsimp only [v]; rw [Matrix.mulVec_mulVec,
      ← Matrix.conjTranspose_mul, hBA, Matrix.conjTranspose_zero, Matrix.zero_mulVec]
    rw [← Matrix.mulVec_mulVec v (A * M₀) Aᴴ, hAconj, Matrix.mulVec_zero, zero_smul]
  exact ⟨hM₀, hBA, fun hv0 ↦ hBv_ne (by rw [hv0, Matrix.mulVec_zero]), hAv, hBv_ne⟩
end MFDSmoother
end DistributiveSmoother

/-! ### 3. Section 6 Lattices, High-Symmetry Points, Band-Gap Ratio, and Domains -/
section Section6LatticesAndDomains
section LatticeMatrices
variable (l : ℝ)
/-- Simple cubic (SC) lattice translation matrix `A = l I₃`. -/
def scLatticeMat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun _ : Fin 3 ↦ l
theorem scLatticeMat_def : scLatticeMat l = Matrix.diagonal fun _ : Fin 3 ↦ l := by rfl
@[simp, grind =] theorem scLatticeMat_apply (i j : Fin 3) :
    scLatticeMat l i j = if i = j then l else 0 := by rfl
/-- Face-centered cubic (FCC) lattice translation matrix. -/
noncomputable def fccLatticeMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else l / 2
theorem fccLatticeMat_def :
    fccLatticeMat l = Matrix.of fun i j ↦ if i = j then 0 else l / 2 := by rfl
@[simp, grind =] theorem fccLatticeMat_apply (i j : Fin 3) :
    fccLatticeMat l i j = if i = j then 0 else l / 2 := by rfl
/-- Body-centered cubic (BCC) lattice translation matrix. -/
noncomputable def bccLatticeMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then -l / 2 else l / 2
theorem bccLatticeMat_def :
    bccLatticeMat l = Matrix.of fun i j ↦ if i = j then -l / 2 else l / 2 := by rfl
@[simp, grind =] theorem bccLatticeMat_apply (i j : Fin 3) :
    bccLatticeMat l i j = if i = j then -l / 2 else l / 2 := by rfl
theorem det_scLatticeMat : (scLatticeMat l).det = l ^ 3 := by
  rw [scLatticeMat_def, Matrix.det_diagonal]; simp
theorem det_fccLatticeMat : (fccLatticeMat l).det = l ^ 3 / 4 := by
  rw [Matrix.det_fin_three]; simp [fccLatticeMat_apply]; ring
theorem det_bccLatticeMat : (bccLatticeMat l).det = l ^ 3 / 2 := by
  rw [Matrix.det_fin_three]; simp [bccLatticeMat_apply]; ring
end LatticeMatrices

theorem isUnit_scLatticeMat {l : ℝ} (hl : l ≠ 0) : IsUnit (scLatticeMat l) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_scLatticeMat]; exact (pow_ne_zero 3 hl).isUnit
theorem isUnit_fccLatticeMat {l : ℝ} (hl : l ≠ 0) : IsUnit (fccLatticeMat l) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_fccLatticeMat]
  exact (div_ne_zero (pow_ne_zero 3 hl) (by norm_num)).isUnit
theorem isUnit_bccLatticeMat {l : ℝ} (hl : l ≠ 0) : IsUnit (bccLatticeMat l) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_bccLatticeMat]
  exact (div_ne_zero (pow_ne_zero 3 hl) (by norm_num)).isUnit
theorem scLatticeMat_inv {l : ℝ} (hl : l ≠ 0) :
    (scLatticeMat l)⁻¹ = l⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := Matrix.inv_eq_right_inv (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scLatticeMat_apply, Matrix.mul_apply, hl])
theorem fccLatticeMat_inv {l : ℝ} (hl : l ≠ 0) :
    (fccLatticeMat l)⁻¹ = Matrix.of fun i j ↦ if i = j then -l⁻¹ else l⁻¹ :=
  Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [fccLatticeMat_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hl] <;> ring)
theorem bccLatticeMat_inv {l : ℝ} (hl : l ≠ 0) :
    (bccLatticeMat l)⁻¹ = Matrix.of fun i j ↦ if i = j then 0 else l⁻¹ :=
  Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [bccLatticeMat_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hl] <;> ring)

section SymmetryPoints
/-- SC Brillouin high-symmetry point `Γ = (0, 0, 0)` (Section 6, line 1040). -/
noncomputable def scSymmetryGamma : Euclid3 := 0
/-- SC Brillouin high-symmetry point `L = (π / l, 0, 0)` (Section 6, line 1040). -/
noncomputable def scSymmetryL (l : ℝ) : Euclid3 := WithLp.toLp 2 ![Real.pi / l, 0, 0]
/-- SC Brillouin high-symmetry point `M = (π / l, π / l, 0)` (Section 6, line 1040). -/
noncomputable def scSymmetryM (l : ℝ) : Euclid3 := WithLp.toLp 2 ![Real.pi / l, Real.pi / l, 0]
/-- SC Brillouin high-symmetry point `N = (π / l, π / l, π / l)` (Section 6, line 1040). -/
noncomputable def scSymmetryN (l : ℝ) : Euclid3 :=
  WithLp.toLp 2 ![Real.pi / l, Real.pi / l, Real.pi / l]
/-- FCC Brillouin high-symmetry point `X = (0, 2π / l, 0)` (Section 6, line 1041). -/
noncomputable def fccSymmetryX (l : ℝ) : Euclid3 := WithLp.toLp 2 ![0, 2 * Real.pi / l, 0]
/-- FCC Brillouin high-symmetry point `U = (π / (2 l), 0, π / (2 l))` (Section 6, line 1041). -/
noncomputable def fccSymmetryU (l : ℝ) : Euclid3 :=
  WithLp.toLp 2 ![Real.pi / (2 * l), 0, Real.pi / (2 * l)]
/-- FCC Brillouin high-symmetry point `L = (π / l, π / l, π / l)` (Section 6, line 1041). -/
noncomputable def fccSymmetryL (l : ℝ) : Euclid3 :=
  WithLp.toLp 2 ![Real.pi / l, Real.pi / l, Real.pi / l]
/-- FCC Brillouin high-symmetry point `Γ = (0, 0, 0)` (Section 6, line 1041). -/
noncomputable def fccSymmetryGamma : Euclid3 := 0
/-- FCC Brillouin high-symmetry point `W = (π / l, 2π / l, 0)` (Section 6, line 1041). -/
noncomputable def fccSymmetryW (l : ℝ) : Euclid3 :=
  WithLp.toLp 2 ![Real.pi / l, 2 * Real.pi / l, 0]
/-- FCC Brillouin high-symmetry point `K = (3π / (2 l), 3π / (2 l), 0)` (Section 6, line 1041). -/
noncomputable def fccSymmetryK (l : ℝ) : Euclid3 :=
  WithLp.toLp 2 ![3 * Real.pi / (2 * l), 3 * Real.pi / (2 * l), 0]
/-- BCC Brillouin high-symmetry point `H' = (0, 0, 2π / l)` (Section 6, line 1042). -/
noncomputable def bccSymmetryHPrime (l : ℝ) : Euclid3 := WithLp.toLp 2 ![0, 0, 2 * Real.pi / l]
/-- BCC Brillouin high-symmetry point `Γ = (0, 0, 0)` (Section 6, line 1042). -/
noncomputable def bccSymmetryGamma : Euclid3 := 0
/-- BCC Brillouin high-symmetry point `P = (π / l, π / l, π / l)` (Section 6, line 1042). -/
noncomputable def bccSymmetryP (l : ℝ) : Euclid3 :=
  WithLp.toLp 2 ![Real.pi / l, Real.pi / l, Real.pi / l]
/-- BCC Brillouin high-symmetry point `N = (π / l, 0, π / l)` (Section 6, line 1042). -/
noncomputable def bccSymmetryN (l : ℝ) : Euclid3 := WithLp.toLp 2 ![Real.pi / l, 0, Real.pi / l]
/-- BCC Brillouin high-symmetry point `H = (0, 2π / l, 0)` (Section 6, line 1042). -/
noncomputable def bccSymmetryH (l : ℝ) : Euclid3 := WithLp.toLp 2 ![0, 2 * Real.pi / l, 0]

/-- All nonzero SC high-symmetry points lie in the discrete first Brillouin zone `|α c| ≤ π / l`.
-/
theorem scSymmetry_in_brillouinZone (N : ℕ) [NeZero N] {l : ℝ} (hl : 0 < l) :
    let h := l / N
    ∀ α ∈ ({scSymmetryL l, scSymmetryM l, scSymmetryN l} : Set Euclid3),
      α ≠ 0 ∧ ∀ c : Fin 3, |α c| ≤ Real.pi / ((N : ℝ) * h) := by
  intro h α hα; have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNh : Real.pi / ((N : ℝ) * h) = Real.pi / l := by dsimp only [h]; field_simp [hN]
  have hpi : 0 < Real.pi / l := div_pos Real.pi_pos hl
  rw [hNh]; rcases hα with rfl | rfl | rfl <;> refine ⟨fun h0 ↦ ?_, fun c ↦ ?_⟩
  · have := congrFun (congrArg WithLp.ofLp h0) 0; simp [scSymmetryL] at this; linarith
  · fin_cases c <;> simp [scSymmetryL, abs_of_pos hpi, hpi.le]
  · have := congrFun (congrArg WithLp.ofLp h0) 0; simp [scSymmetryM] at this; linarith
  · fin_cases c <;> simp [scSymmetryM, abs_of_pos hpi, hpi.le]
  · have := congrFun (congrArg WithLp.ofLp h0) 0; simp [scSymmetryN] at this; linarith
  · fin_cases c <;> simp [scSymmetryN, abs_of_pos hpi]

/-- Every BCC high-symmetry point lies in the dual BCC Brillouin cube `|a_j · α| ≤ π`. -/
theorem bccSymmetry_dual_bound {l : ℝ} (hl : 0 < l) :
    ∀ α ∈ ({bccSymmetryHPrime l, bccSymmetryGamma, bccSymmetryP l, bccSymmetryN l,
        bccSymmetryH l} : Set Euclid3),
      ∀ j : Fin 3, |∑ i : Fin 3, bccLatticeMat l i j * α i| ≤ Real.pi := by
  intro α hα j
  have hpt : ∀ (sa sb sc : ℝ) {α' : Euclid3},
      (∀ i : Fin 3, α' i = ![sa, sb, sc] i * (Real.pi / l)) →
      |-sa + sb + sc| ≤ 2 → |sa - sb + sc| ≤ 2 → |sa + sb - sc| ≤ 2 →
      |∑ i : Fin 3, bccLatticeMat l i j * α' i| ≤ Real.pi := by
    intro sa sb sc α' hα' h0 h1 h2
    have hs : ∑ i : Fin 3, bccLatticeMat l i j * α' i =
        ((match j with | 0 => -sa + sb + sc | 1 => sa - sb + sc | 2 => sa + sb - sc) / 2) *
          Real.pi := by
      fin_cases j <;> simp [bccLatticeMat_apply, Fin.sum_univ_three, hα'] <;>
        field_simp [hl.ne'] <;> ring
    rw [hs, abs_mul, abs_of_pos Real.pi_pos, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    refine mul_le_of_le_one_left Real.pi_pos.le ((div_le_one two_pos).mpr ?_)
    fin_cases j <;> assumption
  rcases hα with rfl | rfl | rfl | rfl | rfl
  · exact hpt 0 0 2 (fun i ↦ by fin_cases i <;> simp [bccSymmetryHPrime, mul_div_assoc])
      (by norm_num) (by norm_num) (by norm_num)
  · exact hpt 0 0 0 (fun i ↦ by fin_cases i <;> simp [bccSymmetryGamma])
      (by norm_num) (by norm_num) (by norm_num)
  · exact hpt 1 1 1 (fun i ↦ by fin_cases i <;> simp [bccSymmetryP])
      (by norm_num) (by norm_num) (by norm_num)
  · exact hpt 1 0 1 (fun i ↦ by fin_cases i <;> simp [bccSymmetryN])
      (by norm_num) (by norm_num) (by norm_num)
  · exact hpt 0 2 0 (fun i ↦ by fin_cases i <;> simp [bccSymmetryH, mul_div_assoc])
      (by norm_num) (by norm_num) (by norm_num)
end SymmetryPoints

section BandGapAndPermittivity
/-- Relative band-gap width `(ωUp - ωLow) / ((ωUp + ωLow) / 2)` (Section 6.2, line 1196). -/
noncomputable def bandGapRatio (ωLow ωUp : ℝ) : ℝ := (ωUp - ωLow) / ((ωUp + ωLow) / 2)
theorem bandGapRatio_def (ωLow ωUp : ℝ) :
    bandGapRatio ωLow ωUp = (ωUp - ωLow) / ((ωUp + ωLow) / 2) := by rfl
@[simp, grind =] theorem bandGapRatio_apply (ωLow ωUp : ℝ) :
    bandGapRatio ωLow ωUp = (ωUp - ωLow) / ((ωUp + ωLow) / 2) := by rfl
theorem bandGapRatio_nonneg {ωLow ωUp : ℝ} (hLow : 0 < ωLow) (hle : ωLow ≤ ωUp) :
    0 ≤ bandGapRatio ωLow ωUp := by
  rw [bandGapRatio_apply]; exact div_nonneg (by linarith) (by linarith)
theorem bandGapRatio_lt_two {ωLow ωUp : ℝ} (hLow : 0 < ωLow) (hle : ωLow ≤ ωUp) :
    bandGapRatio ωLow ωUp < 2 := by
  rw [bandGapRatio_apply, div_lt_iff₀ (by linarith)]; linarith

/-- Two-phase dielectric permittivity `ε(x) = ε₁` on `D` and `ε₀` outside `D` (line 1194). -/
noncomputable def piecewisePermittivity (D : Set Euclid3) (ε₁ ε₀ : ℝ) (x : Euclid3) : ℝ :=
  @ite _ (x ∈ D) (Classical.propDecidable _) ε₁ ε₀
theorem piecewisePermittivity_def (D : Set Euclid3) (ε₁ ε₀ : ℝ) :
    piecewisePermittivity D ε₁ ε₀ = fun x ↦ @ite _ (x ∈ D) (Classical.propDecidable _) ε₁ ε₀ :=
  by rfl
@[simp, grind =] theorem piecewisePermittivity_of_mem {D : Set Euclid3} {ε₁ ε₀ : ℝ}
    {x : Euclid3} (hx : x ∈ D) : piecewisePermittivity D ε₁ ε₀ x = ε₁ := by
  rw [piecewisePermittivity_def]; dsimp only; split_ifs; rfl
@[simp, grind =] theorem piecewisePermittivity_of_notMem {D : Set Euclid3} {ε₁ ε₀ : ℝ}
    {x : Euclid3} (hx : x ∉ D) : piecewisePermittivity D ε₁ ε₀ x = ε₀ := by
  rw [piecewisePermittivity_def]; dsimp only; split_ifs; rfl
theorem piecewisePermittivity_pos {D : Set Euclid3} {ε₁ ε₀ : ℝ} (h₀ : 0 < ε₀) (h₁ : 0 < ε₁)
    (x : Euclid3) : 0 < piecewisePermittivity D ε₁ ε₀ x := by
  by_cases hx : x ∈ D <;> simp [hx, h₀, h₁]
theorem piecewisePermittivity_mem_Icc (D : Set Euclid3) (ε₁ ε₀ : ℝ) (x : Euclid3) :
    min ε₀ ε₁ ≤ piecewisePermittivity D ε₁ ε₀ x ∧
      piecewisePermittivity D ε₁ ε₀ x ≤ max ε₀ ε₁ := by
  by_cases hx : x ∈ D <;> simp [hx]
theorem piecewisePermittivity_periodic {a : Fin 3 → Euclid3} {D : Set Euclid3} (ε₁ ε₀ : ℝ)
    (hD : ∀ x v, v ∈ bravaisLattice a → (x + v ∈ D ↔ x ∈ D)) :
    ∀ x v, v ∈ bravaisLattice a →
      piecewisePermittivity D ε₁ ε₀ (x + v) = piecewisePermittivity D ε₁ ε₀ x := by
  intro x v hv; by_cases hx : x ∈ D
  · simp [hx, (hD x v hv).mpr hx]
  · simp [hx, mt (hD x v hv).mp hx]
end BandGapAndPermittivity

section GeometricDomains
/-- Curved SC dielectric domain inside `[0, l]³`: center sphere of radius `0.345 l` union three
axial cylinders of radius `0.11 l` (Section 6.2, lines 1202–1206). -/
def scCurvedMaterialDomain (l : ℝ) : Set Euclid3 := cubeCell l ∩
  ({x : Euclid3 |
      (x 0 - l / 2) ^ 2 + (x 1 - l / 2) ^ 2 + (x 2 - l / 2) ^ 2 ≤ (0.345 * l) ^ 2} ∪
    {x : Euclid3 | (x 1 - l / 2) ^ 2 + (x 2 - l / 2) ^ 2 ≤ (0.11 * l) ^ 2} ∪
    {x : Euclid3 | (x 0 - l / 2) ^ 2 + (x 2 - l / 2) ^ 2 ≤ (0.11 * l) ^ 2} ∪
    {x : Euclid3 | (x 0 - l / 2) ^ 2 + (x 1 - l / 2) ^ 2 ≤ (0.11 * l) ^ 2})
theorem scCurvedMaterialDomain_def (l : ℝ) : scCurvedMaterialDomain l = cubeCell l ∩
    ({x : Euclid3 |
        (x 0 - l / 2) ^ 2 + (x 1 - l / 2) ^ 2 + (x 2 - l / 2) ^ 2 ≤ (0.345 * l) ^ 2} ∪
      {x : Euclid3 | (x 1 - l / 2) ^ 2 + (x 2 - l / 2) ^ 2 ≤ (0.11 * l) ^ 2} ∪
      {x : Euclid3 | (x 0 - l / 2) ^ 2 + (x 2 - l / 2) ^ 2 ≤ (0.11 * l) ^ 2} ∪
      {x : Euclid3 | (x 0 - l / 2) ^ 2 + (x 1 - l / 2) ^ 2 ≤ (0.11 * l) ^ 2}) := by rfl
@[simp, grind =] theorem mem_scCurvedMaterialDomain {l : ℝ} {x : Euclid3} :
    x ∈ scCurvedMaterialDomain l ↔ x ∈ cubeCell l ∧
      ((x 0 - l / 2) ^ 2 + (x 1 - l / 2) ^ 2 + (x 2 - l / 2) ^ 2 ≤ (0.345 * l) ^ 2 ∨
        (x 1 - l / 2) ^ 2 + (x 2 - l / 2) ^ 2 ≤ (0.11 * l) ^ 2 ∨
        (x 0 - l / 2) ^ 2 + (x 2 - l / 2) ^ 2 ≤ (0.11 * l) ^ 2 ∨
        (x 0 - l / 2) ^ 2 + (x 1 - l / 2) ^ 2 ≤ (0.11 * l) ^ 2) := by
  simp only [scCurvedMaterialDomain_def, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
  tauto
theorem scCurvedMaterialDomain_nonempty_and_strict {l : ℝ} (hl : 0 < l) :
    WithLp.toLp 2 ![l / 2, l / 2, l / 2] ∈ scCurvedMaterialDomain l ∧
      (0 : Euclid3) ∉ scCurvedMaterialDomain l := by
  rw [mem_scCurvedMaterialDomain, mem_scCurvedMaterialDomain, mem_cubeCell, mem_cubeCell]
  refine ⟨⟨fun n ↦ by fin_cases n <;> simp <;> constructor <;> linarith,
    Or.inl (by
      simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero,
        sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Matrix.cons_val_one,
        add_zero, Matrix.cons_val]
      positivity)⟩, ?_⟩
  rintro ⟨_, h⟩; have hl2 : 0 < l ^ 2 := sq_pos_of_pos hl
  rcases h with h | h | h | h <;> simp only [PiLp.zero_apply] at h <;> nlinarith

/-- Single-gyroid level-set function `g(x, y, z)` (Section 6.3, line 1239). -/
noncomputable def gyroidFunc (l : ℝ) (x : Euclid3) : ℝ :=
  Real.sin (2 * Real.pi / l * x 0) * Real.cos (2 * Real.pi / l * x 1) +
    Real.sin (2 * Real.pi / l * x 1) * Real.cos (2 * Real.pi / l * x 2) +
    Real.sin (2 * Real.pi / l * x 2) * Real.cos (2 * Real.pi / l * x 0)
theorem gyroidFunc_def (l : ℝ) : gyroidFunc l = fun x ↦
    Real.sin (2 * Real.pi / l * x 0) * Real.cos (2 * Real.pi / l * x 1) +
      Real.sin (2 * Real.pi / l * x 1) * Real.cos (2 * Real.pi / l * x 2) +
      Real.sin (2 * Real.pi / l * x 2) * Real.cos (2 * Real.pi / l * x 0) := by rfl
@[simp, grind =] theorem gyroidFunc_apply (l : ℝ) (x : Euclid3) : gyroidFunc l x =
    Real.sin (2 * Real.pi / l * x 0) * Real.cos (2 * Real.pi / l * x 1) +
      Real.sin (2 * Real.pi / l * x 1) * Real.cos (2 * Real.pi / l * x 2) +
      Real.sin (2 * Real.pi / l * x 2) * Real.cos (2 * Real.pi / l * x 0) := by rfl
/-- BCC single-gyroid dielectric domain `{x | g(x) > 1.1}` (Section 6.3, line 1237). -/
noncomputable def bccGyroidDomain (l : ℝ) : Set Euclid3 := {x : Euclid3 | 1.1 < gyroidFunc l x}
theorem bccGyroidDomain_def (l : ℝ) : bccGyroidDomain l = {x : Euclid3 | 1.1 < gyroidFunc l x} :=
  by rfl
@[simp, grind =] theorem mem_bccGyroidDomain {l : ℝ} {x : Euclid3} :
    x ∈ bccGyroidDomain l ↔ 1.1 < gyroidFunc l x := by rfl
/-- BCC-lattice periodicity of the gyroid level-set function `gyroidFunc`. -/
theorem gyroidFunc_bcc_periodic {l : ℝ} (hl : l ≠ 0) {v : Euclid3}
    (hv : v ∈ bravaisLattice (latticeCols (bccLatticeMat l))) (x : Euclid3) :
    gyroidFunc l (x + v) = gyroidFunc l x := by
  obtain ⟨k, rfl⟩ := mem_bravaisLattice.mp hv; let s : ℤ := k 0 + k 1 + k 2
  have hcoord : ∀ i : Fin 3, 2 * Real.pi / l * ((x + ∑ n : Fin 3, (k n : ℝ) •
      latticeCols (bccLatticeMat l) n) i) =
      2 * Real.pi / l * x i + (s : ℝ) * Real.pi - (k i : ℝ) * (2 * Real.pi) := fun i ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, latticeCols_apply,
      bccLatticeMat_apply, Fin.sum_univ_three]
    fin_cases i <;> simp only [s] <;> push_cast <;> field_simp [hl] <;> ring
  have hsc : ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ i : Fin 3,
      Real.sin (2 * Real.pi / l * ((x + ∑ n : Fin 3, (k n : ℝ) •
        latticeCols (bccLatticeMat l) n) i)) = σ * Real.sin (2 * Real.pi / l * x i) ∧
      Real.cos (2 * Real.pi / l * ((x + ∑ n : Fin 3, (k n : ℝ) •
        latticeCols (bccLatticeMat l) n) i)) = σ * Real.cos (2 * Real.pi / l * x i) := by
    rcases Int.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨1, one_pow 2, fun i ↦ ?_⟩; rw [hcoord i, hm]; push_cast
      rw [show 2 * Real.pi / l * x i + ((m : ℝ) + (m : ℝ)) * Real.pi - (k i : ℝ) * (2 * Real.pi) =
        2 * Real.pi / l * x i + ((m - k i : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
      rw [Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, one_mul, one_mul]
      exact ⟨rfl, rfl⟩
    · refine ⟨-1, by norm_num, fun i ↦ ?_⟩; rw [hcoord i, hm]; push_cast
      rw [show 2 * Real.pi / l * x i + (2 * (m : ℝ) + 1) * Real.pi - (k i : ℝ) * (2 * Real.pi) =
        (2 * Real.pi / l * x i + ((m - k i : ℤ) : ℝ) * (2 * Real.pi)) + Real.pi by
        push_cast; ring]
      rw [Real.sin_add_pi, Real.cos_add_pi, Real.sin_add_int_mul_two_pi,
        Real.cos_add_int_mul_two_pi]
      exact ⟨by ring, by ring⟩
  obtain ⟨σ, hσ, hs⟩ := hsc; simp only [gyroidFunc_apply, (hs 0).1, (hs 0).2, (hs 1).1, (hs 1).2,
    (hs 2).1, (hs 2).2]
  linear_combination (Real.sin (2 * Real.pi / l * x 0) * Real.cos (2 * Real.pi / l * x 1) +
    Real.sin (2 * Real.pi / l * x 1) * Real.cos (2 * Real.pi / l * x 2) +
    Real.sin (2 * Real.pi / l * x 2) * Real.cos (2 * Real.pi / l * x 0)) * hσ
theorem bccGyroidDomain_periodic {l : ℝ} (hl : l ≠ 0) {v : Euclid3}
    (hv : v ∈ bravaisLattice (latticeCols (bccLatticeMat l))) (x : Euclid3) :
    x + v ∈ bccGyroidDomain l ↔ x ∈ bccGyroidDomain l := by
  simp only [mem_bccGyroidDomain, gyroidFunc_bcc_periodic hl hv x]
theorem bccGyroidDomain_nonempty_and_strict {l : ℝ} (hl : 0 < l) :
    WithLp.toLp 2 ![l / 8, l / 8, l / 8] ∈ bccGyroidDomain l ∧
      (0 : Euclid3) ∉ bccGyroidDomain l := by
  refine ⟨?_, ?_⟩
  · rw [mem_bccGyroidDomain, gyroidFunc_apply]
    have hq : ∀ c : Fin 3, 2 * Real.pi / l * (WithLp.toLp 2 ![l / 8, l / 8, l / 8] c) =
        Real.pi / 4 := fun c ↦ by fin_cases c <;> simp <;> field_simp [hl.ne'] <;> norm_num
    have hsq : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [hq 0, hq 1, hq 2, Real.sin_pi_div_four, Real.cos_pi_div_four, hsq]; norm_num
  · rw [mem_bccGyroidDomain, gyroidFunc_apply]; simp; norm_num
end GeometricDomains
end Section6LatticesAndDomains

section EndToEndWitnesses
/-- Concrete non-vacuity witness on `N = 3` verifying the discrete de Rham complex, vector
Laplacian diagonalization, FFT diagonalization, and `dim H = 3` at `α = 0` on both SC and FCC
lattices. -/
theorem witness_maxwell_sc_fcc_n3 :
    let h : ℝ := 1 / 2; let α : Fin 3 → ℝ := ![1, 2, 3]
    let Bsc := (scLatticeMat 2)⁻¹; let Bfcc := (fccLatticeMat 2)⁻¹
    let Dsc := dHatOp (diffMat1D 3) (avgMat1D 3) h α Bsc
    let Dfcc := dHatOp (diffMat1D 3) (avgMat1D 3) h α Bfcc
    let Dsc0 := dHatOp (diffMat1D 3) (avgMat1D 3) h 0 Bsc
    let Dfcc0 := dHatOp (diffMat1D 3) (avgMat1D 3) h 0 Bfcc
    IsUnit Bsc ∧ IsUnit Bfcc ∧
      (discreteCurl Dsc * discreteGrad Dsc = 0 ∧ discreteDiv Dsc * discreteCurl Dsc = 0) ∧
      (discreteCurl Dfcc * discreteGrad Dfcc = 0 ∧ discreteDiv Dfcc * discreteCurl Dfcc = 0) ∧
      vecLaplacian Dfcc = (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ scalarLaplacian Dfcc ∧
      (∃ d : Grid3D 3 → ℂ, (fftMat3D 3)ᴴ * scalarLaplacian Dfcc * fftMat3D 3 = Matrix.diagonal d) ∧
      Module.finrank ℂ ↥(LinearMap.ker (discreteCurl Dsc0)ᴴ.toEuclideanLin ⊓
        LinearMap.ker (discreteDiv Dsc0).toEuclideanLin) = 3 ∧
      Module.finrank ℂ ↥(LinearMap.ker (discreteCurl Dfcc0)ᴴ.toEuclideanLin ⊓
        LinearMap.ker (discreteDiv Dfcc0).toEuclideanLin) = 3 := by
  intro h α Bsc Bfcc Dsc Dfcc Dsc0 Dfcc0
  have hBsc : IsUnit Bsc := Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_scLatticeMat (by norm_num))
  have hBfcc : IsUnit Bfcc := Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_fccLatticeMat (by norm_num))
  refine ⟨hBsc, hBfcc, ?_, ?_, ?_, ?_,
    finrank_harmonic_dHatOp_zero_eq_three 3 (by norm_num) hBsc,
    finrank_harmonic_dHatOp_zero_eq_three 3 (by norm_num) hBfcc⟩
  · simpa only [Dsc, diffMat1D_def, avgMat1D_def] using
      ⟨discreteCurl_dHatOp_mul_discreteGrad_eq_zero (diffVec1D 3) (avgVec1D 3) h α Bsc,
       discreteDiv_dHatOp_mul_discreteCurl_eq_zero (diffVec1D 3) (avgVec1D 3) h α Bsc⟩
  · simpa only [Dfcc, diffMat1D_def, avgMat1D_def] using
      ⟨discreteCurl_dHatOp_mul_discreteGrad_eq_zero (diffVec1D 3) (avgVec1D 3) h α Bfcc,
       discreteDiv_dHatOp_mul_discreteCurl_eq_zero (diffVec1D 3) (avgVec1D 3) h α Bfcc⟩
  · simpa only [Dfcc, diffMat1D_def, avgMat1D_def] using
      vecLaplacian_eq_one_kronecker_scalarLaplacian
        (dHatOp_rowCirculant_mul_conjTranspose_comm (diffVec1D 3) (avgVec1D 3) h α Bfcc)
  · rw [show Dfcc = dHatOp (Matrix.rowCirculant (diffVec1D 3))
        (Matrix.rowCirculant (avgVec1D 3)) h α Bfcc by
      dsimp only [Dfcc]; rw [diffMat1D_def, avgMat1D_def]]
    exact ⟨_, conjTranspose_fftMat3D_mul_scalarLaplacian 3 (diffVec1D 3) (avgVec1D 3) h α Bfcc⟩

private lemma kcm_spectral_summary_of_diag {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [Nonempty m] (A : Matrix m m ℂ) (B : Matrix p m ℂ) (d : m → ℝ)
    {M₀ : Matrix m m ℂ} (hM₀_eq : M₀ = Matrix.diagonal fun i ↦ (d i : ℂ))
    {ε₀ ε₁ γ : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hε₀_one : ε₀ ≤ 1) (hε₁_one : 1 ≤ ε₁)
    (hd : ∀ i, ε₀ ≤ d i ∧ d i ≤ ε₁) (hBA : B * A = 0) (hM₀ : M₀.PosDef)
    (hH0 : Module.finrank ℂ ↥(harmonicSubspace A B) = 0)
    (hP : (A * Aᴴ + (γ : ℂ) • (Bᴴ * B)).PosDef) :
    let P := A * Aᴴ + (γ : ℂ) • (Bᴴ * B)
    let S := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) P
    let K := A * M₀ * Aᴴ + (γ : ℂ) • (Bᴴ * B)
    (S * K * S).PosDef ∧ ‖S * K * S‖ * ‖(S * K * S)⁻¹‖ ≤ ε₁ / ε₀ ∧
      (∀ (hSKS : (S * K * S).IsHermitian) (i : m),
        ε₀ ≤ hSKS.eigenvalues i ∧ hSKS.eigenvalues i ≤ ε₁) ∧
      (∀ (hK : (kcmOperator A B M₀ γ).IsHermitian)
        (hA : (A * M₀ * Aᴴ).IsHermitian) (hB : (Bᴴ * B).IsHermitian),
        Finset.univ.val.map hK.eigenvalues =
          (Finset.univ.val.map hA.eigenvalues).filter (0 < ·) +
            ((Finset.univ.val.map hB.eigenvalues).filter (0 < ·)).map (γ * ·)) ∧
      (∃ k : ℕ, let γ' := (2 : ℝ) ^ k * γ
        ∀ (hT : (kcmOperator A B M₀ γ').IsHermitian) (hA : (A * M₀ * Aᴴ).IsHermitian)
          (i : ℕ) (_ : i < (A * M₀ * Aᴴ).rank) (hidx : i < Fintype.card m),
          hT.eigenvaluesInc ⟨i, hidx⟩ = posEigenvalue (A * M₀ * Aᴴ) hA (i + 1)) := by
  subst hM₀_eq
  have hSKS_pd := posDef_preconditioned_kcm A B hγ hε₀ hd hP
  have hcond_raw := condNumber_preconditioned_kcm_le_of_le_one_le A B hγ hε₀ hε₀_one hε₁_one hd hP
  have hm := kcmOperator_eigenvalues_multiset hM₀ hBA hγ
  rw [hH0, Multiset.replicate_zero, zero_add] at hm
  obtain ⟨k, hk⟩ := algKcm_doubling_terminates hM₀ hBA hγ
    (le_rfl : (A * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Aᴴ).rank ≤ _)
  refine ⟨hSKS_pd, hcond_raw.2, fun hSKS i ↦ ?_, fun hK hA hB ↦ ?_, ⟨k, fun hT hA i hi hidx ↦ ?_⟩⟩
  · simpa only [Subsingleton.elim hSKS hSKS_pd.isHermitian] using hcond_raw.1 i
  · simpa only [Subsingleton.elim hK (isHermitian_kcmOperator A B hM₀.isHermitian γ),
      Subsingleton.elim hA (isHermitian_mul_mul_conjTranspose A hM₀.isHermitian),
      Subsingleton.elim hB (Matrix.isHermitian_conjTranspose_mul_self B)] using hm
  · have hidx' : Module.finrank ℂ ↥(harmonicSubspace A B) + i < Fintype.card m := by
      rwa [hH0, zero_add]
    have hres := (hk i hi hidx').1
    rw [show hT = isHermitian_kcmOperator A B hM₀.isHermitian ((2 : ℝ) ^ k * γ) from
        Subsingleton.elim _ _,
      show (⟨i, hidx⟩ : Fin (Fintype.card m)) =
        ⟨Module.finrank ℂ ↥(harmonicSubspace A B) + i, hidx'⟩ from Fin.ext (by simp [hH0]),
      show hA = isHermitian_mul_mul_conjTranspose A hM₀.isHermitian from Subsingleton.elim _ _]
    exact hres

/-- End-to-end non-vacuity and pipeline consistency theorem on the Section 6.2 curved simple
cubic photonic crystal (`N = 3`, `l = 2π`, Bloch point `α = L`, `ε₁ = 13`, `ε₀ = 1`,
`γ = safetyPenalty h α`): establishes inhomogeneous permittivity on `cellPoint`, discrete de Rham
identities, `dim H = 0`, positive-definite preconditioning with condition number `≤ 13`,
KCM eigenvalue multiset decomposition, finite termination of Algorithm 4.1 penalty doubling, exact
3D FFT preconditioner solve, and exact distributive-smoother solution recovery. -/
theorem photonicCrystal_endToEnd_sc_witness :
    let l : ℝ := 2 * Real.pi
    let h : ℝ := l / 3
    let α : Fin 3 → ℝ := fun c ↦ scSymmetryL l c
    let γ : ℝ := safetyPenalty h α
    let D := dOp (diffMat1D 3) (avgMat1D 3) h α
    let A := discreteCurl D
    let B := discreteDiv D
    let εCell : Grid3D 3 → ℝ :=
      fun p ↦ piecewisePermittivity (scCurvedMaterialDomain l) 13 1 (cellPoint h p)
    let M₀ := edgePermInvMat εCell
    let P := A * Aᴴ + (γ : ℂ) • (Bᴴ * B)
    let S := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) P
    let K := A * M₀ * Aᴴ + (γ : ℂ) • (Bᴴ * B)
    0 < γ ∧ (εCell (1, 1, 1) = 13 ∧ εCell (0, 0, 0) = 1) ∧ M₀.PosDef ∧
      (∀ s, (13 : ℝ)⁻¹ ≤ edgePermInvDiag εCell s ∧ edgePermInvDiag εCell s ≤ 1) ∧
      (A * discreteGrad D = 0 ∧ B * A = 0) ∧
      Module.finrank ℂ ↥(harmonicSubspace A B) = 0 ∧
      P.PosDef ∧ (S * K * S).PosDef ∧ ‖S * K * S‖ * ‖(S * K * S)⁻¹‖ ≤ 13 ∧
      (∀ (hSKS : (S * K * S).IsHermitian) (i : VecGrid3D 3),
        (13 : ℝ)⁻¹ ≤ hSKS.eigenvalues i ∧ hSKS.eigenvalues i ≤ 1) ∧
      (∀ (hK : (kcmOperator A B M₀ γ).IsHermitian)
        (hA : (A * M₀ * Aᴴ).IsHermitian) (hB : (Bᴴ * B).IsHermitian),
        Finset.univ.val.map hK.eigenvalues =
          (Finset.univ.val.map hA.eigenvalues).filter (0 < ·) +
            ((Finset.univ.val.map hB.eigenvalues).filter (0 < ·)).map (γ * ·)) ∧
      (∃ k : ℕ, let γ' := (2 : ℝ) ^ k * γ
        ∀ (hT : (kcmOperator A B M₀ γ').IsHermitian) (hA : (A * M₀ * Aᴴ).IsHermitian)
          (i : ℕ) (_ : i < (A * M₀ * Aᴴ).rank) (hidx : i < Fintype.card (VecGrid3D 3)),
          hT.eigenvaluesInc ⟨i, hidx⟩ = posEigenvalue (A * M₀ * Aᴴ) hA (i + 1)) ∧
      (let d : Grid3D 3 → ℂ := fun p ↦ (scalarLaplacianSimpleEig 3 h α p : ℂ)
       ∀ b u : VecGrid3D 3 → ℂ, preconditioner D 1 *ᵥ u = b ↔
         ∀ c : Fin 3, (fun p ↦ u (c, p)) = fftSolve3D 3 d (fun p ↦ b (c, p))) ∧
      (∀ f : VecGrid3D 3 → ℂ, ∃ y q,
        (augSystemMat A B (γ : ℂ) * distSmootherRight B (γ : ℂ)) *ᵥ Sum.elim y q = Sum.elim f 0 ∧
          (A * Aᴴ + (γ : ℂ) • (Bᴴ * B)) *ᵥ (y + Bᴴ *ᵥ q) = f) := by
  intro l h α γ D A B εCell M₀ P S K
  have hl : 0 < l := by positivity
  have hh : 0 < h := by positivity
  have hγ : 0 < γ := safetyPenalty_pos hh α
  have hsb := scSymmetry_in_brillouinZone 3 hl (scSymmetryL l) (by simp)
  have hα_ne : α ≠ 0 := fun h0 ↦ hsb.1 (WithLp.ofLp_injective 2 (funext fun c ↦ congrFun h0 c))
  have hα_bz : ∀ c : Fin 3, |α c| ≤ Real.pi / ((3 : ℝ) * h) := fun c ↦ hsb.2 c
  have hcell1 : cellPoint h ((1, 1, 1) : Grid3D 3) ∈ scCurvedMaterialDomain l := by
    rw [mem_scCurvedMaterialDomain, mem_cubeCell]
    refine ⟨fun c ↦ ?_, Or.inl ?_⟩
    · fin_cases c <;> simp [cellPoint_def, h] <;> constructor <;> linarith
    · have hhalf : ∀ c : Fin 3, cellPoint h ((1, 1, 1) : Grid3D 3) c = l / 2 := fun c ↦ by
        fin_cases c <;> simp [cellPoint_def, h] <;> ring
      simp only [hhalf 0, hhalf 1, hhalf 2, sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, add_zero]
      positivity
  have hcell0 : cellPoint h ((0, 0, 0) : Grid3D 3) ∉ scCurvedMaterialDomain l := by
    rw [mem_scCurvedMaterialDomain]; rintro ⟨_, hdom⟩
    have hc : ∀ c : Fin 3, cellPoint h ((0, 0, 0) : Grid3D 3) c = l / 6 := fun c ↦ by
      fin_cases c <;> simp [cellPoint_def, h] <;> ring
    have hl2 : 0 < l ^ 2 := sq_pos_of_pos hl
    rcases hdom with hd | hd | hd | hd <;>
      simp only [hc 0, hc 1, hc 2] at hd <;> nlinarith
  have hε_bounds : ∀ p : Grid3D 3, 1 ≤ εCell p ∧ εCell p ≤ 13 := fun p ↦ by
    simpa [εCell, min_eq_left (by norm_num : (1 : ℝ) ≤ 13),
      max_eq_right (by norm_num : (1 : ℝ) ≤ 13)] using
      piecewisePermittivity_mem_Icc (scCurvedMaterialDomain l) 13 1 (cellPoint h p)
  have hd_bounds : ∀ s : VecGrid3D 3,
      (13 : ℝ)⁻¹ ≤ edgePermInvDiag εCell s ∧ edgePermInvDiag εCell s ≤ 1 := fun s ↦ by
    simpa only [inv_one] using edgePermInvDiag_mem_Icc one_pos hε_bounds s
  have hM₀ : M₀.PosDef := posDef_edgePermInvMat one_pos fun p ↦ (hε_bounds p).1
  have hCA : A * discreteGrad D = 0 := by
    simpa only [A, D, diffMat1D_def, avgMat1D_def] using
      discreteCurl_dOp_mul_discreteGrad_eq_zero (diffVec1D 3) (avgVec1D 3) h α
  have hBA : B * A = 0 := by
    simpa only [B, A, D, diffMat1D_def, avgMat1D_def] using
      discreteDiv_dOp_mul_discreteCurl_eq_zero (diffVec1D 3) (avgVec1D 3) h α
  have hH0 : Module.finrank ℂ ↥(harmonicSubspace A B) = 0 := by
    rw [harmonicSubspace_def]
    exact (finrank_harmonic_dOp_brillouinZone_eq_zero 3 hh hα_ne hα_bz).2
  have hP_pd : P.PosDef := by
    simpa only [P, preconditioner_def, A, B] using
      posDef_preconditioner_dOp_of_brillouinZone 3 hh hγ hα_ne hα_bz
  obtain ⟨hSKS_pd, hcond_raw, heigs, hmult, hterm⟩ := kcm_spectral_summary_of_diag A B
    (edgePermInvDiag εCell) (edgePermInvMat_def εCell) hγ (by norm_num) (by norm_num) le_rfl
    hd_bounds hBA hM₀ hH0 hP_pd
  have hcond : ‖S * K * S‖ * ‖(S * K * S)⁻¹‖ ≤ 13 := by
    simpa only [one_div, inv_inv] using hcond_raw
  have hfft := (fftSolve3D_scalarLaplacian_dOp_spec 3 hh hα_ne hα_bz).2
  have hsmoother : ∀ f : VecGrid3D 3 → ℂ, ∃ y q,
      (augSystemMat A B (γ : ℂ) * distSmootherRight B (γ : ℂ)) *ᵥ Sum.elim y q = Sum.elim f 0 ∧
        (A * Aᴴ + (γ : ℂ) • (Bᴴ * B)) *ᵥ (y + Bᴴ *ᵥ q) = f := fun f ↦
    ⟨_, _, distSmoother_fft_solve_dOp 3 hh hα_ne hα_bz (Complex.ofReal_ne_zero.mpr hγ.ne') f⟩
  refine ⟨hγ, ⟨by simp [εCell, hcell1], by simp [εCell, hcell0]⟩, hM₀, hd_bounds,
    ⟨hCA, hBA⟩, hH0, hP_pd, hSKS_pd, hcond, heigs, hmult, hterm, hfft, hsmoother⟩
end EndToEndWitnesses
end Papers.arxiv_2503_19379
