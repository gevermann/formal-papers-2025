module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Wu, Guangxu Yang, Penghui Yao, "A
   Lifting Theorem for Hybrid Classical-Quantum Communication Complexity", arXiv:2511.17227,
   https://arxiv.org/abs/2511.17227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2511_17227.ReadOnceSpan
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Belovs / Reichardt 2-Reflection Quantum Walk for Read-Once Formulas

Constructs the orthogonal Householder reflection `uniformHouseholderMat` and the `O(√n)`-step
Belovs/Reichardt 2-reflection quantum walk (`exists_belovs_walk`, `[CKK12]`) from the weighted
span program in `Papers.arxiv_2511_17227.ReadOnceSpan`.
-/

public section

namespace Papers.arxiv_2511_17227

open Cslib Cslib.BitString Finset Matrix

/-! ### Linear isometries as unitary complex matrices and Belovs' 2-reflection walk -/

/-- Matrix of a real linear isometry `U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι`. -/
private noncomputable def isometryMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (U (EuclideanSpace.single j (1 : ℝ))).ofLp i

private theorem isometryMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (v : ι → ℝ) :
    isometryMat U *ᵥ v = (U (WithLp.toLp 2 v)).ofLp := by
  have hv : (WithLp.toLp 2 v : EuclideanSpace ℝ ι) =
      ∑ j : ι, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  funext i
  rw [hv, map_sum]
  simp only [Matrix.mulVec, dotProduct, isometryMat, Matrix.of_apply, map_smul,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem isometryMat_transpose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    (isometryMat U)ᵀ * isometryMat U = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, isometryMat, Matrix.of_apply,
    Matrix.one_apply]
  have hinner : inner ℝ (U (EuclideanSpace.single j 1)) (U (EuclideanSpace.single i 1)) =
      inner ℝ (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) :=
    U.inner_map_map _ _
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hinner
  simpa [dotProduct, Pi.single_apply, eq_comm, mul_comm] using hinner

private theorem isometryMat_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    isometryMat U * (isometryMat U)ᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (isometryMat_transpose_mul U)

private theorem isometryMat_symm_eq_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (hsymm : U.symm = U) :
    (isometryMat U)ᵀ = isometryMat U := by
  ext i j
  simp only [Matrix.transpose_apply, isometryMat, Matrix.of_apply]
  have h1 : inner ℝ (EuclideanSpace.single j (1 : ℝ)) (U (EuclideanSpace.single i 1)) =
      inner ℝ (U (EuclideanSpace.single j 1)) (EuclideanSpace.single i (1 : ℝ)) := by
    calc inner ℝ (EuclideanSpace.single j (1 : ℝ)) (U (EuclideanSpace.single i 1))
        = inner ℝ (U.symm (EuclideanSpace.single j (1 : ℝ)))
            (U.symm (U (EuclideanSpace.single i 1))) := (U.symm.inner_map_map _ _).symm
      _ = inner ℝ (U (EuclideanSpace.single j 1)) (EuclideanSpace.single i (1 : ℝ)) := by
          rw [U.symm_apply_apply, hsymm]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at h1
  simpa [dotProduct, Pi.single_apply] using h1

/-- Orthogonal Householder reflection on `Fin T` (`T ≥ 1`) swapping `e₀` and the uniform vector
`(1 / √T, ..., 1 / √T)`. -/
private noncomputable def uniformHouseholder {T : ℕ} (hT : 0 < T) :
    EuclideanSpace ℝ (Fin T) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin T) :=
  let e₀ : EuclideanSpace ℝ (Fin T) := EuclideanSpace.single ⟨0, hT⟩ 1
  let u : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 (fun _ => 1 / √(T : ℝ))
  Submodule.reflection (ℝ ∙ (e₀ - u))ᗮ

private theorem uniformHouseholder_symm {T : ℕ} (hT : 0 < T) :
    (uniformHouseholder hT).symm = uniformHouseholder hT :=
  Submodule.reflection_symm

private theorem uniformHouseholder_e0 {T : ℕ} (hT : 0 < T) :
    uniformHouseholder hT (EuclideanSpace.single ⟨0, hT⟩ 1) =
      WithLp.toLp 2 (fun _ => 1 / √(T : ℝ)) := by
  let e₀ : EuclideanSpace ℝ (Fin T) := EuclideanSpace.single ⟨0, hT⟩ 1
  let u : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 (fun _ => 1 / √(T : ℝ))
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [u, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
        Real.sq_sqrt (Nat.cast_nonneg T), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr hT.ne']
    nlinarith [norm_nonneg u]
  exact Submodule.reflection_sub (he₀_norm.trans hu_norm.symm)

private theorem uniformHouseholder_mat_zero_col {T : ℕ} (hT : 0 < T) (k : Fin T) :
    isometryMat (uniformHouseholder hT) k ⟨0, hT⟩ = 1 / √(T : ℝ) := by
  simp only [isometryMat, Matrix.of_apply, uniformHouseholder_e0 hT]

private theorem uniformHouseholder_mat_zero_row {T : ℕ} (hT : 0 < T) (k : Fin T) :
    isometryMat (uniformHouseholder hT) ⟨0, hT⟩ k = 1 / √(T : ℝ) := by
  have hsym := congrFun (congrFun (isometryMat_symm_eq_transpose (uniformHouseholder hT)
    (uniformHouseholder_symm hT)) k) ⟨0, hT⟩
  simp only [Matrix.transpose_apply] at hsym
  rw [hsym, uniformHouseholder_mat_zero_col hT k]

/-- Real orthogonal Householder reflection matrix on `Fin T` (`T ≥ 1`) whose row `0` and
column `0` are identically `1 / √T`. -/
noncomputable def uniformHouseholderMat {T : ℕ} (hT : 0 < T) : Matrix (Fin T) (Fin T) ℝ :=
  isometryMat (uniformHouseholder hT)

theorem uniformHouseholderMat_orth {T : ℕ} (hT : 0 < T) :
    uniformHouseholderMat hT * (uniformHouseholderMat hT)ᵀ = 1 :=
  isometryMat_mul_transpose (uniformHouseholder hT)

theorem uniformHouseholderMat_zero_col {T : ℕ} (hT : 0 < T) (k : Fin T) :
    uniformHouseholderMat hT k ⟨0, hT⟩ = 1 / √(T : ℝ) :=
  uniformHouseholder_mat_zero_col hT k

theorem uniformHouseholderMat_zero_row {T : ℕ} (hT : 0 < T) (k : Fin T) :
    uniformHouseholderMat hT ⟨0, hT⟩ k = 1 / √(T : ℝ) :=
  uniformHouseholder_mat_zero_row hT k

/-- **Belovs / Reichardt 2-reflection quantum walk for any read-once formula**: constructs the
input-independent reflection `R_A` on `Fin (n + 1)`, polarity `pol : Fin n → Bool`, and walk
horizon `T = ⌈15 √n⌉` such that the Cesàro average `(1 / T) ∑_{k < T} (R_A R_{B_x})^k e₀` has
squared `ℓ²`-norm `≥ 9 / 10` when `F.evalBool x = true` and `≤ 1 / 10` when `F.evalBool x = false`.
-/
theorem exists_belovs_walk {n : ℕ} (F : ReadOnceFormula n) :
    let T := Nat.ceil (15 * √(n : ℝ))
    ∃ (pol : Fin n → Bool) (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      RA * RAᵀ = 1 ∧
      ∀ x : BitString n,
        let RB : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
          Matrix.diagonal (Fin.cases 1 fun i => if xor (x i) (pol i) then 1 else -1)
        let e0 : Fin (n + 1) → ℝ := fun idx => if idx = 0 then 1 else 0
        let avg : Fin (n + 1) → ℝ :=
          fun idx => (1 / (T : ℝ)) * ∑ k : Fin T, (((RA * RB) ^ k.1) *ᵥ e0) idx
        (F.evalBool x = true → (9 / 10 : ℝ) ≤ ∑ idx : Fin (n + 1), avg idx ^ 2) ∧
        (F.evalBool x = false → ∑ idx : Fin (n + 1), avg idx ^ 2 ≤ (1 / 10 : ℝ)) := by
  intro T
  obtain ⟨auxDim, pol, mat, hpos_sp, hneg_sp⟩ := exists_readOnce_span_program F
  have hn_pos : 0 < n := F.pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
  have hT_ge : 15 * √(n : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  have hT_pos : 0 < T := by
    have h1 : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT_ge
    exact Nat.cast_pos.mp h1
  let r₀ : ℝ := 15 * √(n : ℝ)
  have hr₀ : 0 < r₀ := by positivity
  let A : Matrix (Fin (1 + auxDim)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r c => Fin.cases (if r.1 = 0 then 1 / √r₀ else 0) (fun i => mat r i) c
  let Alin : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (1 + auxDim)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (1 + auxDim) → ℝ)).symm.toLinearMap.comp
      ((Matrix.mulVecLin A).comp (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toLinearMap)
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := LinearMap.ker Alin
  let RAiso : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    K.reflection
  let RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := isometryMat RAiso
  have hRA_orth : RA * RAᵀ = 1 := isometryMat_mul_transpose RAiso
  have hRA_symm : RAᵀ = RA := isometryMat_symm_eq_transpose RAiso Submodule.reflection_symm
  have hRA_sq : RA * RA = 1 := by simpa [hRA_symm] using hRA_orth
  refine ⟨pol, RA, hRA_orth, fun x => ?_⟩
  dsimp only
  let RB : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.diagonal (Fin.cases 1 fun i => if xor (x i) (pol i) then 1 else -1)
  have hRB_symm : RBᵀ = RB := Matrix.diagonal_transpose _
  have hRB_sq : RB * RB = 1 := by
    simp only [RB, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; funext c
    refine Fin.cases (by norm_num) (fun i => ?_) c
    cases hx : x i <;> cases hp : pol i <;> simp [hx, hp]
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := RA * RB
  let Uinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := RB * RA
  have hU_orth : Uᵀ * U = 1 := by
    simp only [U, Matrix.transpose_mul, hRA_symm, hRB_symm, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc RA RA, hRA_sq, Matrix.one_mul, hRB_sq]
  have hU_mul_inv : U * Uinv = 1 := by
    simp only [U, Uinv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc RB RB, hRB_sq, Matrix.one_mul, hRA_sq]
  have hU_inv_mul : Uinv * U = 1 := by
    simp only [U, Uinv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc RA RA, hRA_sq, Matrix.one_mul, hRB_sq]
  have hU_T : Uᵀ = Uinv := by simp [U, Uinv, Matrix.transpose_mul, hRA_symm, hRB_symm]
  have hU_pow_norm (k : ℕ) (v : Fin (n + 1) → ℝ) :
      ∑ idx, ((U ^ k) *ᵥ v) idx ^ 2 = ∑ idx, v idx ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have hone (w : Fin (n + 1) → ℝ) : ∑ idx, (U *ᵥ w) idx ^ 2 = ∑ idx, w idx ^ 2 := by
        have hdot : dotProduct (U *ᵥ w) (U *ᵥ w) = dotProduct w w := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hU_orth,
            Matrix.vecMul_one]
        simpa [dotProduct, sq] using hdot
      rw [hone, ih]
  have hUinv_norm (v : Fin (n + 1) → ℝ) : ∑ idx, (Uinv *ᵥ v) idx ^ 2 = ∑ idx, v idx ^ 2 := by
    have hdot : dotProduct (Uinv *ᵥ v) (Uinv *ᵥ v) = dotProduct v v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul]
      have h1 : Uinvᵀ * Uinv = 1 := by
        rw [← hU_T, Matrix.transpose_transpose, hU_T, hU_mul_inv]
      rw [h1, Matrix.vecMul_one]
    simpa [dotProduct, sq] using hdot
  let e0 : Fin (n + 1) → ℝ := fun idx => if idx = 0 then 1 else 0
  let avg : Fin (n + 1) → ℝ :=
    fun idx => (1 / (T : ℝ)) * ∑ k : Fin T, (((RA * RB) ^ k.1) *ᵥ e0) idx
  constructor
  · -- Positive case (`F.evalBool x = true`): explicit `+1`-eigenvector `φ = (-√r₀, w)` of `U`!
    intro htrue
    obtain ⟨w, hw_supp, hw_mv, hw_norm⟩ := hpos_sp x htrue
    let φ : Fin (n + 1) → ℝ := Fin.cases (-√r₀) w
    have hAφ : A *ᵥ φ = 0 := by
      funext r
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      simp only [A, φ, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply]
      have hw := hw_mv r
      simp only [Matrix.mulVec, dotProduct] at hw
      rw [hw]
      split_ifs with hr0
      · have hne : √r₀ ≠ 0 := (Real.sqrt_pos.mpr hr₀).ne'
        field_simp [hne]; ring
      · ring
    have hφ_ker : (WithLp.toLp 2 φ : EuclideanSpace ℝ (Fin (n + 1))) ∈ K := by
      change Alin (WithLp.toLp 2 φ) = 0
      ext r
      simpa [Alin] using congrFun hAφ r
    have hRAφ : RA *ᵥ φ = φ := by
      rw [isometryMat_mulVec, Submodule.reflection_mem_subspace_eq_self hφ_ker]
    have hRBφ : RB *ᵥ φ = φ := by
      funext c
      simp only [RB, Matrix.mulVec_diagonal]
      refine Fin.cases (by simp [φ]) (fun i => ?_) c
      simp only [Fin.cases_succ, φ]
      by_cases hw0 : w i = 0
      · simp [hw0]
      · simp [hw_supp i hw0]
    have hUinv_φ : Uinv *ᵥ φ = φ := by
      simp only [Uinv, ← Matrix.mulVec_mulVec, hRAφ, hRBφ]
    have hUinv_pow_φ (k : ℕ) : (Uinv ^ k) *ᵥ φ = φ := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hUinv_φ]
    have hdot_term (k : ℕ) : dotProduct φ ((U ^ k) *ᵥ e0) = -√r₀ := by
      have h1 : dotProduct φ ((U ^ k) *ᵥ e0) = dotProduct ((Uinv ^ k) *ᵥ φ) e0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_pow, ← hU_T,
          Matrix.transpose_transpose]
      rw [h1, hUinv_pow_φ k]
      simp only [dotProduct, e0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, φ, Fin.cases_zero]
    have hdot_avg : dotProduct φ avg = -√r₀ := by
      calc dotProduct φ avg
          = (1 / (T : ℝ)) * ∑ k : Fin T, dotProduct φ ((U ^ k.1) *ᵥ e0) := by
            simp only [dotProduct, avg, U]
            conv_lhs =>
              enter [2, idx]
              rw [← mul_assoc, Finset.mul_sum]
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = (1 / (T : ℝ)) * ∑ _k : Fin T, (-√r₀) := by
            congr 1; exact Finset.sum_congr rfl fun k _ => hdot_term k.1
        _ = -√r₀ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [Nat.cast_ne_zero.mpr hT_pos.ne']
    have hcs : r₀ ≤ (∑ idx, φ idx ^ 2) * (∑ idx, avg idx ^ 2) := by
      have h1 : |dotProduct φ avg| ≤ √(∑ idx, φ idx ^ 2) * √(∑ idx, avg idx ^ 2) := by
        calc |∑ idx, φ idx * avg idx| ≤ ∑ idx, |φ idx * avg idx| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ idx, |φ idx| * |avg idx| := Finset.sum_congr rfl fun _ _ => abs_mul _ _
          _ ≤ √(∑ idx, |φ idx| ^ 2) * √(∑ idx, |avg idx| ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt _ _ _
          _ = √(∑ idx, φ idx ^ 2) * √(∑ idx, avg idx ^ 2) := by simp [sq_abs]
      rw [hdot_avg, abs_neg, abs_of_pos (Real.sqrt_pos.mpr hr₀)] at h1
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg r₀) h1
      rw [← sq, ← sq, Real.sq_sqrt hr₀.le, mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
      exact hsq
    have hφ_norm : ∑ idx, φ idx ^ 2 ≤ r₀ + √(n : ℝ) := by
      rw [Fin.sum_univ_succ]
      simp only [φ, Fin.cases_zero, Fin.cases_succ, neg_sq, Real.sq_sqrt hr₀.le]
      linarith
    have hdiv : r₀ / (r₀ + √(n : ℝ)) ≤ ∑ idx, avg idx ^ 2 := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      calc r₀ ≤ (∑ idx, φ idx ^ 2) * (∑ idx, avg idx ^ 2) := hcs
        _ ≤ (r₀ + √(n : ℝ)) * (∑ idx, avg idx ^ 2) :=
            mul_le_mul_of_nonneg_right hφ_norm (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hratio : (9 / 10 : ℝ) ≤ r₀ / (r₀ + √(n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      simp only [r₀]; linarith
    exact hratio.trans hdiv
  · -- Negative case (`F.evalBool x = false`): telescoping `2 e₀ = (I - U⁻¹) ψ`!
    intro hfalse
    obtain ⟨u, hu0, hu_zero, hu_norm⟩ := hneg_sp x hfalse
    let ψ : Fin (n + 1) → ℝ := fun c => √r₀ * (Aᵀ *ᵥ u) c
    have hψ_orth : (WithLp.toLp 2 ψ : EuclideanSpace ℝ (Fin (n + 1))) ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      have hAz : A *ᵥ z.ofLp = 0 := by
        ext r
        have h0 := congrFun (congrArg WithLp.ofLp hz) r
        simpa [Alin] using h0
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      calc dotProduct (star ψ) z.ofLp
          = √r₀ * dotProduct (Aᵀ *ᵥ u) z.ofLp := by
            simp only [dotProduct, star_trivial, ψ, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = √r₀ * dotProduct u (A *ᵥ z.ofLp) := by
            congr 1
            simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hAz]; simp
    have hRAψ : RA *ᵥ ψ = -ψ := by
      rw [isometryMat_mulVec, Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hψ_orth]
      rfl
    have hψ0 : ψ 0 = 1 := by
      simp only [ψ, Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply,
        Fin.cases_zero]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp only [↓reduceIte, hu0, mul_one]
        field_simp [(Real.sqrt_pos.mpr hr₀).ne']
      · intro r _ hr
        have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h)
        simp [hr0]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hψ_succ (i : Fin n) : ψ i.succ = √r₀ * (matᵀ *ᵥ u) i := by
      simp [ψ, Matrix.mulVec, dotProduct, Matrix.transpose_apply, A]
    have htele : ψ - Uinv *ᵥ ψ = (2 : ℝ) • e0 := by
      have h1 : Uinv *ᵥ ψ = -(RB *ᵥ ψ) := by
        simp only [Uinv, ← Matrix.mulVec_mulVec, hRAψ, Matrix.mulVec_neg]
      rw [h1, sub_neg_eq_add]
      funext c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RB, Matrix.mulVec_diagonal, e0]
      refine Fin.cases ?_ (fun i => ?_) c
      · simp [hψ0]; norm_num
      · simp only [Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte]
        by_cases htrue : xor (x i) (pol i) = true
        · simp only [htrue, ↓reduceIte, hψ_succ i, hu_zero i htrue, mul_zero, add_zero]
        · simp only [htrue, Bool.false_eq_true, ↓reduceIte]; ring
    -- Telescope `∑_{k < T} U^k (2 e₀) = U^{T-1} ψ - U⁻¹ ψ`!
    have hsum_tele : (fun idx => (2 : ℝ) * ∑ k : Fin T, ((U ^ k.1) *ᵥ e0) idx) =
        ((U ^ (T - 1)) *ᵥ ψ) - (Uinv *ᵥ ψ) := by
      have hterm (k : ℕ) : (2 : ℝ) • ((U ^ k) *ᵥ e0) =
          (U ^ k) *ᵥ ψ - (if k = 0 then Uinv *ᵥ ψ else (U ^ (k - 1)) *ᵥ ψ) := by
        rw [← Matrix.mulVec_smul, ← htele, Matrix.mulVec_sub]
        congr 1
        rcases k with _ | k
        · simp
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, pow_succ, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU_mul_inv,
            Matrix.mul_one]
      have hfin_sum : ∀ m : ℕ, 0 < m →
          (∑ k : Fin m, (2 : ℝ) • ((U ^ k.1) *ᵥ e0)) = (U ^ (m - 1)) *ᵥ ψ - Uinv *ᵥ ψ := by
        intro m
        induction m with
        | zero => intro h; exact (lt_irrefl 0 h).elim
        | succ m ih =>
          intro _
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · rw [Fin.sum_univ_one]
            simpa using hterm 0
          · rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
            rw [ih hmpos]
            have hlast := hterm m
            simp only [hmpos.ne', ↓reduceIte] at hlast
            rw [hlast]
            funext idx; simp
      funext idx
      have := congrFun (hfin_sum T hT_pos) idx
      simpa [Finset.mul_sum] using this
    have hψ_norm : ∑ idx, ψ idx ^ 2 ≤ 1 + r₀ * √(n : ℝ) := by
      rw [Fin.sum_univ_succ, hψ0, one_pow]
      simp_rw [hψ_succ, mul_pow, Real.sq_sqrt hr₀.le, ← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left hu_norm hr₀.le]
    have havg_sq : 4 * (T : ℝ) ^ 2 * ∑ idx, avg idx ^ 2 ≤ 4 * ∑ idx, ψ idx ^ 2 := by
      have h2 : ∀ idx, (2 * (T : ℝ)) * avg idx =
          ((U ^ (T - 1)) *ᵥ ψ) idx - (Uinv *ᵥ ψ) idx := fun idx => by
        have := congrFun hsum_tele idx
        simp only [avg, Pi.sub_apply] at this ⊢
        have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT_pos.ne'
        calc 2 * (T : ℝ) * (1 / (T : ℝ) * ∑ k : Fin T, ((U ^ k.1) *ᵥ e0) idx)
            = 2 * ∑ k : Fin T, ((U ^ k.1) *ᵥ e0) idx := by field_simp [hTne]
          _ = _ := this
      calc 4 * (T : ℝ) ^ 2 * ∑ idx, avg idx ^ 2
          = ∑ idx, ((2 * (T : ℝ)) * avg idx) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun idx _ => by ring
        _ = ∑ idx, (((U ^ (T - 1)) *ᵥ ψ) idx - (Uinv *ᵥ ψ) idx) ^ 2 :=
            Finset.sum_congr rfl fun idx _ => by rw [h2 idx]
        _ ≤ ∑ idx, (2 * ((U ^ (T - 1)) *ᵥ ψ) idx ^ 2 + 2 * (Uinv *ᵥ ψ) idx ^ 2) :=
            Finset.sum_le_sum fun idx _ => by
              nlinarith [sq_nonneg (((U ^ (T - 1)) *ᵥ ψ) idx + (Uinv *ᵥ ψ) idx)]
        _ = 2 * (∑ idx, ((U ^ (T - 1)) *ᵥ ψ) idx ^ 2) + 2 * (∑ idx, (Uinv *ᵥ ψ) idx ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 4 * ∑ idx, ψ idx ^ 2 := by rw [hU_pow_norm, hUinv_norm]; ring
    have hTsq : 225 * (n : ℝ) ≤ (T : ℝ) ^ 2 := by
      have hsq := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 15 * √(n : ℝ)) hT_ge
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
    have hψ_le : ∑ idx, ψ idx ^ 2 ≤ 16 * (n : ℝ) := by
      have hrW : r₀ * √(n : ℝ) = 15 * (n : ℝ) := by
        simp only [r₀, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
      linarith
    have hT2pos : (0 : ℝ) < (T : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hT_pos)
    have hfin : (T : ℝ) ^ 2 * ∑ idx, avg idx ^ 2 ≤ 16 * (n : ℝ) := by linarith
    have hsum_nn : 0 ≤ ∑ idx, avg idx ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith


end Papers.arxiv_2511_17227
