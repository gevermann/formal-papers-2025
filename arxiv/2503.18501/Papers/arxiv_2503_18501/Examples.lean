module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andy Wathen, "On complex eigenvalues of a
   real nonsymmetric matrix", arXiv:2503.18501, https://arxiv.org/abs/2503.18501. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HermitianPerturbation.InertiaHomotopy
public import PaperLib.LinearAlgebra.Matrix.SymmetricFactorization.JordanFactors
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2503_18501.Factorization

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Signature

/-!
# Illustrative Examples and Counterexample for Symmetric Factorizations

This module formalizes Examples 1, 2, and 3 of Section 2 (*Factorisation*) of Andy Wathen,
"On complex eigenvalues of a real nonsymmetric matrix" (`arXiv:2503.18501`), together with the
refutation of the converse of Corollary `maincor`.

## Main declarations

- **Example 1 (`complexeigs.tex`, lines 431–468)**:
  - `real_diagonalizable_posDef_factorization`: for `B = S * diagonal lam * S⁻¹` with `S` real
    invertible, `T = S * Sᵀ` is positive definite with `T.inertia = (m, 0, 0)`,
    `W = S⁻¹ᵀ * diagonal lam * S⁻¹` satisfies `W.inertia = (diagonal lam).inertia` and
    `B = T * W`, `T` admits a symmetric positive definite square root `Tsqrt` with
    `Tsqrt * Tsqrt = T` and `Tsqrt⁻¹ * B * Tsqrt = Tsqrt * W * Tsqrt` real symmetric, every
    complex eigenvalue of `B` is real, and `B` is self-adjoint in the `T⁻¹`-inner product.
  - `real_diagonalizable_factorization_of_mul`: any splitting `lam = lam₁ * lam₂` produces
    symmetric factors `T = S * diagonal lam₁ * Sᵀ` and `W = S⁻¹ᵀ * diagonal lam₂ * S⁻¹` with
    `B = T * W`, `T.inertia = (diagonal lam₁).inertia`, and `W.inertia = (diagonal lam₂).inertia`.
  - `real_diagonalizable_exists_factorization_with_pos_inertia`: when `B` is invertible, every
    inertia `(p, m - p, 0)` (`p ≤ m`) is attained by a real symmetric factorization `B = T * W`.
- **Example 2 (`complexeigs.tex`, lines 470–479)**:
  - `single_jordanBlock_even_inertia_eq_half`: a single real Jordan block of even dimension
    `2 * k` (`k > 0`, `lam ≠ 0`) factors as `B = T * W` with
    `T.inertia = (k, k, 0) = W.inertia` while all `2 * k` eigenvalues of `B` equal `lam` and are
    real.
  - `not_converse_all_nonreal_of_half_inertia`: explicit proof that the converse of Corollary
    `maincor` fails.
- **Example 3 (`complexeigs.tex`, lines 481–521)**:
  - `exampleThreeJordan`, `exampleThreeLeftFactor`, `exampleThreeRightFactor`: the explicit `6 × 6`
    matrices of Example 3.
  - `exampleThree_factorization_and_inertia`: symmetry of `Y₆` and `symJ₆`, the factorization
    `Y₆ * symJ₆ = J₆`, the congruence factorization `B = T * W` with
    `T.inertia = (3, 3, 0) = W.inertia` whenever `a ^ 2 + b ^ 2 ≠ 0` and `c ^ 2 + d ^ 2 ≠ 0`, and
    the exact complex characteristic polynomial showing all 6 eigenvalues are non-real when
    `b ≠ 0` and `d ≠ 0`.

## Source correspondence

- Andy Wathen, "On complex eigenvalues of a real nonsymmetric matrix", `arXiv:2503.18501`,
  Section 2, Examples 1–3 (`complexeigs.tex`, lines 431–521).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_18501

open Complex Finset Matrix PaperLib.Matrix Polynomial

/-! ### 1. Example 1: Real Diagonalizable Matrices and Non-Uniqueness of Inertia -/

private lemma det_unit_triple {m : ℕ} (S : (Matrix (Fin m) (Fin m) ℝ)ˣ) :
    IsUnit S.val.det ∧ IsUnit S.inv.det ∧ IsUnit (S.invᵀ).det :=
  let hS := (Matrix.isUnit_iff_isUnit_det S.val).mp S.isUnit
  let hSinv := (Matrix.isUnit_iff_isUnit_det S.inv).mp S⁻¹.isUnit
  ⟨hS, hSinv, by simpa using hSinv⟩

private lemma isSymm_conj_left {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    {Y : Matrix (Fin m) (Fin m) ℝ} (hY : Y.IsSymm) :
    (P * Y * Pᵀ).IsSymm := by
  have h1 : (P * Y * Pᵀ)ᵀ = Pᵀᵀ * (P * Y)ᵀ := Matrix.transpose_mul (P * Y) Pᵀ
  have h2 : (P * Y)ᵀ = Yᵀ * Pᵀ := Matrix.transpose_mul P Y
  rw [Matrix.IsSymm, h1, h2, Matrix.transpose_transpose, hY.eq, ← mul_assoc]

private lemma isSymm_conj_right {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.IsSymm) :
    (Pᵀ * W * P).IsSymm := by
  have h1 : (Pᵀ * W * P)ᵀ = Pᵀ * (Pᵀ * W)ᵀ := Matrix.transpose_mul (Pᵀ * W) P
  have h2 : (Pᵀ * W)ᵀ = Wᵀ * Pᵀᵀ := Matrix.transpose_mul Pᵀ W
  rw [Matrix.IsSymm, h1, h2, Matrix.transpose_transpose, hW.eq, ← mul_assoc]

private lemma posDef_diagonal_of_pos {n : Type*} [Finite n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isSymm_diagonal d) fun x hx ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hmul : (Matrix.diagonal d *ᵥ x) = fun i ↦ d i * x i := funext (Matrix.mulVec_diagonal d x)
  rw [hmul, dotProduct]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · change 0 ≤ x i * (d i * x i)
    rw [mul_left_comm]
    exact mul_nonneg (hd i).le (mul_self_nonneg (x i))
  · change 0 < x i₀ * (d i₀ * x i₀)
    rw [mul_left_comm]
    exact mul_pos (hd i₀) (mul_self_pos.mpr hi₀)

private lemma all_real_eigenvalues_of_isSymm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsSymm) (μ : ℂ)
    (hμ : Module.End.HasEigenvalue (A.map (algebraMap ℝ ℂ)).mulVecLin μ) :
    μ.im = 0 := by
  have hH : (A.map (algebraMap ℝ ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.ext_iff]
    intro i j
    simp [Matrix.conjTranspose_apply, Matrix.map_apply, hA.apply i j]
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hne : v ≠ 0 := hv.2
  have hmul : star v ⬝ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ v) = μ * (star v ⬝ᵥ v) := by
    have hv' : (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v := by
      simpa [Matrix.mulVecLin_apply] using hv.apply_eq_smul
    rw [hv', dotProduct_smul, smul_eq_mul]
  have hreal : star (star v ⬝ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ v)) =
      star v ⬝ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ v) := by
    calc
      star (star v ⬝ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ v))
          = star ((A.map (algebraMap ℝ ℂ)) *ᵥ v) ⬝ᵥ v :=
            (star_dotProduct ((A.map (algebraMap ℝ ℂ)) *ᵥ v) v).symm
      _ = (star v ᵥ* (A.map (algebraMap ℝ ℂ))ᴴ) ⬝ᵥ v := by
            rw [star_mulVec]
      _ = (star v ᵥ* A.map (algebraMap ℝ ℂ)) ⬝ᵥ v := by
            rw [hH.eq]
      _ = star v ⬝ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ v) := by
            rw [← dotProduct_mulVec]
  have hvv_real : star (star v ⬝ᵥ v) = star v ⬝ᵥ v :=
    (star_dotProduct v v).symm
  have hreal' : star v ⬝ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ v) =
      star (star v ⬝ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ v)) := hreal.symm
  rw [hmul, star_mul, hvv_real, mul_comm (star v ⬝ᵥ v) (star μ)] at hreal'
  have hvv : star v ⬝ᵥ v ≠ 0 := by
    intro h0
    apply hne
    ext i
    have hsum : ∑ j : Fin m, Complex.normSq (v j) = 0 := by
      have h0' := congrArg Complex.re h0
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum,
        ← Complex.normSq_eq_conj_mul_self] at h0'
      exact_mod_cast h0'
    have hi : Complex.normSq (v i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Complex.normSq_nonneg (v j)).mp
        hsum i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hi
  have hstar : star μ = μ := (mul_right_cancel₀ hvv hreal').symm
  simpa [Complex.conj_eq_iff_im] using hstar

/-- **Example 1 (Positive definite factorization and `T⁻¹`-self-adjointness)**:
For a real diagonalizable matrix `B = S.val * diagonal lam * S.inv` (`S` real invertible):
1. `T = S.val * S.valᵀ` is real symmetric and positive definite with `T.inertia = (m, 0, 0)`.
2. `W = S.invᵀ * diagonal lam * S.inv` is real symmetric with `W.inertia = (diagonal lam).inertia`
   and `B = T * W`.
3. `T` admits an invertible real symmetric positive definite square root `Tsqrt` satisfying
   `Tsqrt * Tsqrt = T`, so `Tsqrt⁻¹ * B * Tsqrt = Tsqrt * W * Tsqrt` is real symmetric and all
   complex eigenvalues of `B` are real.
4. `B` is self-adjoint in the weighted inner product `⟨x, y⟩_{T⁻¹} = y ⬝ᵥ (T⁻¹ *ᵥ x)`. -/
theorem real_diagonalizable_posDef_factorization {m : ℕ} (lam : Fin m → ℝ)
    {B : Matrix (Fin m) (Fin m) ℝ} (S : (Matrix (Fin m) (Fin m) ℝ)ˣ)
    (hB : B = S.val * Matrix.diagonal lam * S.inv) :
    let T := S.val * S.valᵀ
    let W := S.invᵀ * Matrix.diagonal lam * S.inv
    T.IsSymm ∧ T.PosDef ∧ T.inertia = (m, 0, 0) ∧
    W.IsSymm ∧ W.inertia = (Matrix.diagonal lam).inertia ∧
    B = T * W ∧
    (∃ Tsqrt : Matrix (Fin m) (Fin m) ℝ,
      Tsqrt.IsSymm ∧ Tsqrt.PosDef ∧ IsUnit Tsqrt ∧
      Tsqrt * Tsqrt = T ∧
      Tsqrt⁻¹ * B * Tsqrt = Tsqrt * W * Tsqrt ∧
      (Tsqrt⁻¹ * B * Tsqrt).IsSymm) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue (B.map (algebraMap ℝ ℂ)).toLin' μ → μ.im = 0) ∧
    (∀ x y : Fin m → ℝ,
      y ⬝ᵥ (T⁻¹ *ᵥ (B *ᵥ x)) = (B *ᵥ y) ⬝ᵥ (T⁻¹ *ᵥ x)) := by
  intro T W
  obtain ⟨hS_det, _, hSinvT_det⟩ := det_unit_triple S
  have hT_sym : T.IsSymm := by
    dsimp only [T]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hT_pos : T.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hT_sym fun x hx ↦ ?_
    have hmul : T *ᵥ x = S.val *ᵥ (S.valᵀ *ᵥ x) := by
      dsimp only [T]
      rw [Matrix.mulVec_mulVec]
    have hy : S.valᵀ *ᵥ x ≠ 0 := by
      intro hy0
      apply hx
      have hSt : IsUnit S.valᵀ := (Matrix.isUnit_iff_isUnit_det S.valᵀ).mpr (by simpa using hS_det)
      exact (Matrix.mulVec_injective_iff_isUnit.mpr hSt) (by simpa using hy0)
    have hpos : 0 < (S.valᵀ *ᵥ x) ⬝ᵥ (S.valᵀ *ᵥ x) := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
      rw [dotProduct]
      refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · exact mul_self_nonneg ((S.valᵀ *ᵥ x) i)
      · exact mul_self_pos.mpr hi₀
    have heq : x ⬝ᵥ (T *ᵥ x) = (S.valᵀ *ᵥ x) ⬝ᵥ (S.valᵀ *ᵥ x) := by
      rw [hmul, dotProduct_mulVec]
      change (x ᵥ* S.val) ⬝ᵥ (S.valᵀ *ᵥ x) = (S.valᵀ *ᵥ x) ⬝ᵥ (S.valᵀ *ᵥ x)
      rw [← mulVec_transpose]
    exact heq ▸ hpos
  have hT_in : T.inertia = (m, 0, 0) := by
    have hin := Matrix.inertia_congr hS_det (1 : Matrix (Fin m) (Fin m) ℝ)
    simp only [Matrix.mul_one] at hin
    change T.inertia = (1 : Matrix (Fin m) (Fin m) ℝ).inertia at hin
    have hneg_empty : {i : Fin m | (1 : ℝ) < 0} = ∅ := by
      ext i
      simp
    have h1_in : (1 : Matrix (Fin m) (Fin m) ℝ).inertia = (m, 0, 0) := by
      rw [((Matrix.isSymm_one : (1 : Matrix (Fin m) (Fin m) ℝ).IsSymm).inertia_eq_of_isUnit
        isUnit_one).1, ← Matrix.diagonal_one, Matrix.toQuadraticForm'_diagonal,
        QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares,
        hneg_empty, Set.ncard_empty]
      simp [Set.ncard_univ]
    exact hin.trans h1_in
  have hW_sym : W.IsSymm := isSymm_conj_right S.inv (Matrix.isSymm_diagonal lam)
  have hW_in : W.inertia = (Matrix.diagonal lam).inertia := by
    have hW_eq : S.invᵀ * Matrix.diagonal lam * (S.invᵀ)ᵀ = W := by simp [W]
    rw [← hW_eq]
    exact Matrix.inertia_congr hSinvT_det (Matrix.diagonal lam)
  have hBTW : B = T * W := by
    calc
      B = S.val * Matrix.diagonal lam * S.inv := hB
      _ = S.val * (S.inv * S.val)ᵀ * Matrix.diagonal lam * S.inv := by simp
      _ = S.val * (S.valᵀ * S.invᵀ) * Matrix.diagonal lam * S.inv := by rw [Matrix.transpose_mul]
      _ = T * W := by simp [T, W, mul_assoc]
  have hT_herm : T.IsHermitian := hT_sym
  let Q : Matrix (Fin m) (Fin m) ℝ := hT_herm.eigenvectorUnitary
  let eigT : Fin m → ℝ := hT_herm.eigenvalues
  have heig_pos : ∀ i, 0 < eigT i := fun i ↦ hT_pos.eigenvalues_pos i
  let Tsqrt : Matrix (Fin m) (Fin m) ℝ :=
    Q * Matrix.diagonal (fun i ↦ Real.sqrt (eigT i)) * Qᵀ
  have hQQ : Q * Qᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self hT_herm.eigenvectorUnitary
  have hQtQ : Qᵀ * Q = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self hT_herm.eigenvectorUnitary
  have hT_spec : T = Q * Matrix.diagonal eigT * Qᵀ := by
    have hs := hT_herm.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
      at hs
    change T = Q * Matrix.diagonal eigT * Qᴴ at hs
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hs
  have hTsqrt_sym : Tsqrt.IsSymm := by
    dsimp only [Tsqrt]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, ← mul_assoc]
  have hTsqrt_pos : Tsqrt.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hTsqrt_sym fun x hx ↦ ?_
    have hy : Qᵀ *ᵥ x ≠ 0 := by
      intro hy0
      apply hx
      have hQt_unit : IsUnit Qᵀ := ⟨⟨Qᵀ, Q, hQtQ, hQQ⟩, rfl⟩
      exact (Matrix.mulVec_injective_iff_isUnit.mpr hQt_unit) (by simpa using hy0)
    have hdiag : (Matrix.diagonal (fun i ↦ Real.sqrt (eigT i))).PosDef :=
      posDef_diagonal_of_pos fun i ↦ Real.sqrt_pos.mpr (heig_pos i)
    calc
      x ⬝ᵥ (Tsqrt *ᵥ x)
          = x ⬝ᵥ (Q *ᵥ (Matrix.diagonal (fun i ↦ Real.sqrt (eigT i)) *ᵥ (Qᵀ *ᵥ x))) := by
            simp [Tsqrt, mul_assoc, Matrix.mulVec_mulVec]
      _ = (Qᵀ *ᵥ x) ⬝ᵥ (Matrix.diagonal (fun i ↦ Real.sqrt (eigT i)) *ᵥ (Qᵀ *ᵥ x)) := by
            rw [dotProduct_mulVec]
            change (x ᵥ* Q) ⬝ᵥ _ = _
            rw [← mulVec_transpose]
      _ > 0 := hdiag.dotProduct_mulVec_pos hy
  have hTsqrt_unit : IsUnit Tsqrt :=
    (Matrix.isUnit_iff_isUnit_det Tsqrt).mpr hTsqrt_pos.det_pos.ne'.isUnit
  have hTsqrt_sq : Tsqrt * Tsqrt = T := by
    have hsq : (fun i ↦ Real.sqrt (eigT i) * Real.sqrt (eigT i)) = eigT :=
      funext fun i ↦ Real.mul_self_sqrt (heig_pos i).le
    calc
      Tsqrt * Tsqrt
          = Q * Matrix.diagonal (fun i ↦ Real.sqrt (eigT i)) * (Qᵀ * Q) *
              Matrix.diagonal (fun i ↦ Real.sqrt (eigT i)) * Qᵀ := by
            simp only [Tsqrt, mul_assoc]
      _ = Q * (Matrix.diagonal (fun i ↦ Real.sqrt (eigT i)) *
              Matrix.diagonal (fun i ↦ Real.sqrt (eigT i))) * Qᵀ := by
            rw [hQtQ, Matrix.mul_one]
            simp only [mul_assoc]
      _ = Q * Matrix.diagonal (fun i ↦ Real.sqrt (eigT i) * Real.sqrt (eigT i)) * Qᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
      _ = Q * Matrix.diagonal eigT * Qᵀ := by rw [hsq]
      _ = T := hT_spec.symm
  have hTsqrt_det : IsUnit Tsqrt.det := (Matrix.isUnit_iff_isUnit_det Tsqrt).mp hTsqrt_unit
  have hsim : Tsqrt⁻¹ * B * Tsqrt = Tsqrt * W * Tsqrt := by
    calc
      Tsqrt⁻¹ * B * Tsqrt
          = Tsqrt⁻¹ * (Tsqrt * Tsqrt * W) * Tsqrt := by rw [hBTW, hTsqrt_sq]
      _ = (Tsqrt⁻¹ * Tsqrt) * (Tsqrt * W * Tsqrt) := by simp only [mul_assoc]
      _ = Tsqrt * W * Tsqrt := by rw [Matrix.nonsing_inv_mul Tsqrt hTsqrt_det, Matrix.one_mul]
  have hsim_sym : (Tsqrt⁻¹ * B * Tsqrt).IsSymm := by
    have h1 : (Tsqrt * W * Tsqrt)ᵀ = Tsqrtᵀ * (Tsqrt * W)ᵀ :=
      Matrix.transpose_mul (Tsqrt * W) Tsqrt
    have h2 : (Tsqrt * W)ᵀ = Wᵀ * Tsqrtᵀ := Matrix.transpose_mul Tsqrt W
    rw [hsim, Matrix.IsSymm, h1, h2, hTsqrt_sym.eq, hW_sym.eq, ← mul_assoc]
  have hreal_eig :
      ∀ μ : ℂ, Module.End.HasEigenvalue (B.map (algebraMap ℝ ℂ)).toLin' μ → μ.im = 0 := by
    intro μ hμ
    let SC : (Matrix (Fin m) (Fin m) ℂ)ˣ :=
      { val := Tsqrt⁻¹.map (algebraMap ℝ ℂ)
        inv := Tsqrt.map (algebraMap ℝ ℂ)
        val_inv := by
          rw [← Matrix.map_mul, Matrix.nonsing_inv_mul Tsqrt hTsqrt_det]
          exact Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)
        inv_val := by
          rw [← Matrix.map_mul, Matrix.mul_nonsing_inv Tsqrt hTsqrt_det]
          exact Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _) }
    have hconjC : SC.val * B.map (algebraMap ℝ ℂ) * SC.inv =
        (Tsqrt⁻¹ * B * Tsqrt).map (algebraMap ℝ ℂ) := by
      simp only [SC, ← Matrix.map_mul]
    have hsimC : Matrix.IsSimilar (B.map (algebraMap ℝ ℂ))
        ((Tsqrt⁻¹ * B * Tsqrt).map (algebraMap ℝ ℂ)) := ⟨SC, hconjC⟩
    change Module.End.HasEigenvalue (B.map (algebraMap ℝ ℂ)).mulVecLin μ at hμ
    have hμ' : Module.End.HasEigenvalue
        ((Tsqrt⁻¹ * B * Tsqrt).map (algebraMap ℝ ℂ)).mulVecLin μ :=
      (hsimC.hasEigenvalue_iff μ).mp hμ
    exact all_real_eigenvalues_of_isSymm hsim_sym μ hμ'
  have hsa : ∀ x y : Fin m → ℝ, y ⬝ᵥ (T⁻¹ *ᵥ (B *ᵥ x)) = (B *ᵥ y) ⬝ᵥ (T⁻¹ *ᵥ x) := by
    intro x y
    have hT_det : IsUnit T.det := hT_pos.det_pos.ne'.isUnit
    have hTB : T⁻¹ * B = W := by
      rw [hBTW, ← mul_assoc, Matrix.nonsing_inv_mul T hT_det, Matrix.one_mul]
    calc
      y ⬝ᵥ (T⁻¹ *ᵥ (B *ᵥ x))
          = y ⬝ᵥ ((T⁻¹ * B) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = y ⬝ᵥ (W *ᵥ x) := by rw [hTB]
      _ = (W *ᵥ y) ⬝ᵥ x := by
            rw [dotProduct_mulVec, ← mulVec_transpose, hW_sym.eq]
      _ = ((T⁻¹ * B) *ᵥ y) ⬝ᵥ x := by rw [← hTB]
      _ = (T⁻¹ *ᵥ (B *ᵥ y)) ⬝ᵥ x := by rw [← Matrix.mulVec_mulVec]
      _ = (B *ᵥ y) ⬝ᵥ (T⁻¹ *ᵥ x) := by
            rw [dotProduct_mulVec, ← mulVec_transpose, hT_sym.inv.eq]
  refine ⟨hT_sym, hT_pos, hT_in, hW_sym, hW_in, hBTW,
    ⟨Tsqrt, hTsqrt_sym, hTsqrt_pos, hTsqrt_unit, hTsqrt_sq, hsim, hsim_sym⟩, hreal_eig, hsa⟩

/-- **Example 1 (Non-uniqueness via diagonal splittings)**:
If `B = S.val * diagonal lam * S.inv` and `∀ i, lam i = lam₁ i * lam₂ i`, then
`T = S.val * diagonal lam₁ * S.valᵀ` and `W = S.invᵀ * diagonal lam₂ * S.inv` are real symmetric
with `B = T * W`, `T.inertia = (diagonal lam₁).inertia`, and `W.inertia = (diagonal lam₂).inertia`.
In particular, this applies to Wathen's explicit square-root splitting with entries
`-lam 0, Real.sqrt |lam i|, ..., 2`. -/
theorem real_diagonalizable_factorization_of_mul {m : ℕ} (lam lam₁ lam₂ : Fin m → ℝ)
    (hmul : ∀ i, lam i = lam₁ i * lam₂ i)
    {B : Matrix (Fin m) (Fin m) ℝ} (S : (Matrix (Fin m) (Fin m) ℝ)ˣ)
    (hB : B = S.val * Matrix.diagonal lam * S.inv) :
    let T := S.val * Matrix.diagonal lam₁ * S.valᵀ
    let W := S.invᵀ * Matrix.diagonal lam₂ * S.inv
    T.IsSymm ∧ W.IsSymm ∧ B = T * W ∧
    T.inertia = (Matrix.diagonal lam₁).inertia ∧
    W.inertia = (Matrix.diagonal lam₂).inertia := by
  intro T W
  obtain ⟨hS_det, _, hSinvT_det⟩ := det_unit_triple S
  have hT_sym : T.IsSymm := isSymm_conj_left S.val (Matrix.isSymm_diagonal lam₁)
  have hW_sym : W.IsSymm := isSymm_conj_right S.inv (Matrix.isSymm_diagonal lam₂)
  have hdiag : Matrix.diagonal lam = Matrix.diagonal lam₁ * Matrix.diagonal lam₂ := by
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext hmul)
  have hBTW : B = T * W := by
    calc
      B = S.val * Matrix.diagonal lam * S.inv := hB
      _ = S.val * Matrix.diagonal lam₁ * (S.inv * S.val)ᵀ * Matrix.diagonal lam₂ * S.inv := by
            rw [hdiag]
            simp [mul_assoc]
      _ = S.val * Matrix.diagonal lam₁ * (S.valᵀ * S.invᵀ) * Matrix.diagonal lam₂ * S.inv := by
            rw [Matrix.transpose_mul]
      _ = T * W := by simp [T, W, mul_assoc]
  have hT_in : T.inertia = (Matrix.diagonal lam₁).inertia :=
    Matrix.inertia_congr hS_det (Matrix.diagonal lam₁)
  have hW_in : W.inertia = (Matrix.diagonal lam₂).inertia := by
    have hW_eq : S.invᵀ * Matrix.diagonal lam₂ * (S.invᵀ)ᵀ = W := by simp [W]
    rw [← hW_eq]
    exact Matrix.inertia_congr hSinvT_det (Matrix.diagonal lam₂)
  exact ⟨hT_sym, hW_sym, hBTW, hT_in, hW_in⟩

/-- **Example 1 (Arbitrary inertia attainment for invertible real diagonalizable matrices)**:
If `B = S.val * diagonal lam * S.inv` is invertible (`∀ i, lam i ≠ 0`), then for every `p ≤ m`
there exist real symmetric matrices `T` and `W` with `B = T * W` and `T.inertia = (p, m - p, 0)`. -/
theorem real_diagonalizable_exists_factorization_with_pos_inertia {m p : ℕ} (hp : p ≤ m)
    (lam : Fin m → ℝ) {B : Matrix (Fin m) (Fin m) ℝ}
    (S : (Matrix (Fin m) (Fin m) ℝ)ˣ) (hB : B = S.val * Matrix.diagonal lam * S.inv) :
    ∃ T W : Matrix (Fin m) (Fin m) ℝ,
      T.IsSymm ∧ W.IsSymm ∧ B = T * W ∧ T.inertia = (p, m - p, 0) := by
  let lam₁ : Fin m → ℝ := fun i ↦ if (i : ℕ) < p then 1 else -1
  let lam₂ : Fin m → ℝ := fun i ↦ if (i : ℕ) < p then lam i else -lam i
  have hmul : ∀ i, lam i = lam₁ i * lam₂ i := by
    intro i
    dsimp only [lam₁, lam₂]
    split_ifs <;> ring
  obtain ⟨hT, hW, hBTW, hTin, _⟩ :=
    real_diagonalizable_factorization_of_mul lam lam₁ lam₂ hmul S hB
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal lam₁
  have hD_sym : D.IsSymm := Matrix.isSymm_diagonal lam₁
  have hD_det : D.det = (-1 : ℝ) ^ #{i : Fin m | ¬ ((i : ℕ) < p)} := by
    dsimp only [D, lam₁]
    rw [Matrix.det_diagonal, Finset.prod_ite]
    simp
  have hD_unit : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, hD_det]
    exact (IsUnit.neg isUnit_one).pow _
  have hD_herm : D.IsHermitian := hD_sym
  obtain ⟨hDin, _⟩ := hD_sym.inertia_eq_of_isUnit hD_unit
  have heq : (D.toQuadraticForm').Equivalent (Matrix.diagonal lam₁).toQuadraticForm' :=
    QuadraticMap.Equivalent.refl _
  have hpos_card : #{i : Fin m | 0 < lam₁ i} = p := by
    have hpred : ∀ i : Fin m, (0 < lam₁ i) ↔ ((i : ℕ) < p) := by
      intro i
      dsimp only [lam₁]
      split_ifs <;> norm_num <;> omega
    simp_rw [hpred]
    let f : Fin p → Fin m := fun j ↦ ⟨(j : ℕ), lt_of_lt_of_le j.isLt hp⟩
    have hbij : Finset.univ.image f = Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < p) := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.isLt, fun hi ↦ ⟨⟨(i : ℕ), hi⟩, Fin.ext rfl⟩⟩
    have hcard : (Finset.univ.image f).card = p := by
      have hinj : Function.Injective f := by
        intro j₁ j₂ h
        dsimp only [f] at h
        exact Fin.ext (Fin.mk.inj h)
      rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
    rw [← hbij, hcard]
  have hneg_card : (Finset.univ.filter fun i : Fin m ↦ lam₁ i < 0).card = m - p := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin m ↦ 0 < lam₁ i)
        (Finset.univ.filter fun i : Fin m ↦ lam₁ i < 0) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      linarith
    have hunion : (Finset.univ.filter fun i : Fin m ↦ 0 < lam₁ i) ∪
        (Finset.univ.filter fun i : Fin m ↦ lam₁ i < 0) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      dsimp only [lam₁]
      split_ifs <;> norm_num
    have hsum := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_fin, hpos_card] at hsum
    omega
  have hDin : D.inertia = (p, m - p, 0) := by
    rw [(hD_sym.inertia_eq_of_isUnit hD_unit).1, Matrix.toQuadraticForm'_diagonal,
      QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares,
      Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Set.ncard_eq_toFinset_card',
      Set.toFinset_ofPred, hpos_card, hneg_card]
  exact ⟨_, _, hT, hW, hBTW, by simpa [D] using hTin.trans hDin⟩

/-! ### 2. Example 2: Single Even-Dimensional Real Jordan Block (Converse Counterexample) -/

/-- **Example 2 (Single even-dimensional real Jordan block)**:
Let `m = 2 * k` (`k > 0`) and suppose `B = S.val * upperJordanBlock (2 * k) lam * S.inv` for a
real invertible matrix `S` and `lam ≠ 0`. Setting `T = S.val * reversal (2 * k) ℝ * S.valᵀ`
and `W = S.invᵀ * symJordanFactor (2 * k) lam * S.inv`:
1. `T` and `W` are real symmetric with `B = T * W`.
2. Both `T` and `W` have balanced inertia `(k, k, 0)`.
3. Yet every complex eigenvalue `μ` of `B` equals `lam` and is therefore real (`μ.im = 0`). -/
theorem single_jordanBlock_even_inertia_eq_half {k : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {B : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ} (S : (Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)ˣ)
    (hB : B = S.val * upperJordanBlock (2 * k) lam * S.inv) :
    let T := S.val * reversal (2 * k) ℝ * S.valᵀ
    let W := S.invᵀ * symJordanFactor (2 * k) lam * S.inv
    T.IsSymm ∧ W.IsSymm ∧ B = T * W ∧
    T.inertia = (k, k, 0) ∧ W.inertia = (k, k, 0) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue (B.map (algebraMap ℝ ℂ)).toLin' μ →
      μ = (lam : ℂ) ∧ μ.im = 0) := by
  intro T W
  obtain ⟨hS_det, _, hSinvT_det⟩ := det_unit_triple S
  have hT_sym : T.IsSymm := isSymm_conj_left S.val (isSymm_reversal (2 * k) ℝ)
  have hW_sym : W.IsSymm := isSymm_conj_right S.inv (isSymm_symJordanFactor (2 * k) lam)
  have hBTW : B = T * W := by
    calc
      B = S.val * upperJordanBlock (2 * k) lam * S.inv := hB
      _ = S.val * (reversal (2 * k) ℝ * symJordanFactor (2 * k) lam) * S.inv := by
            rw [reversal_mul_symJordanFactor]
      _ = S.val * reversal (2 * k) ℝ * (S.inv * S.val)ᵀ *
            symJordanFactor (2 * k) lam * S.inv := by simp [mul_assoc]
      _ = S.val * reversal (2 * k) ℝ * (S.valᵀ * S.invᵀ) *
            symJordanFactor (2 * k) lam * S.inv := by rw [Matrix.transpose_mul]
      _ = T * W := by simp [T, W, mul_assoc]
  have hk1 : (2 * k + 1) / 2 = k := by omega
  have hk2 : (2 * k) / 2 = k := by omega
  have hT_in : T.inertia = (k, k, 0) := by
    dsimp only [T]
    rw [Matrix.inertia_congr hS_det (reversal (2 * k) ℝ), inertia_reversal_eq,
      hk1, hk2]
  have hW_in : W.inertia = (k, k, 0) := by
    have hW_eq : S.invᵀ * symJordanFactor (2 * k) lam * (S.invᵀ)ᵀ = W := by simp [W]
    rw [← hW_eq, Matrix.inertia_congr hSinvT_det (symJordanFactor (2 * k) lam)]
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · rw [inertia_symJordanFactor_of_neg hneg, hk1, hk2]
    · rw [inertia_symJordanFactor_of_pos hpos, hk1, hk2]
  have heig : ∀ μ : ℂ, Module.End.HasEigenvalue (B.map (algebraMap ℝ ℂ)).toLin' μ →
      μ = (lam : ℂ) ∧ μ.im = 0 := by
    intro μ hμ
    let SC : (Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ)ˣ :=
      { val := S⁻¹.val.map (algebraMap ℝ ℂ)
        inv := S.val.map (algebraMap ℝ ℂ)
        val_inv := by
          rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
          exact Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)
        inv_val := by
          rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
          exact Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _) }
    have hconjC : SC.val * B.map (algebraMap ℝ ℂ) * SC.inv =
        upperJordanBlock (2 * k) (lam : ℂ) := by
      have hmapJ : (upperJordanBlock (2 * k) lam).map (algebraMap ℝ ℂ) =
          upperJordanBlock (2 * k) (lam : ℂ) := by
        ext i j
        rw [Matrix.map_apply, upperJordanBlock_apply, upperJordanBlock_apply]
        split_ifs <;> simp
      rw [← hmapJ, hB]
      simp only [SC, ← Matrix.map_mul]
      congr 1
      calc S⁻¹.val * (S.val * upperJordanBlock (2 * k) lam * S.inv) * S.val
          = (S⁻¹.val * S.val) * upperJordanBlock (2 * k) lam * (S.inv * S.val) := by
              simp only [mul_assoc]
        _ = upperJordanBlock (2 * k) lam := by simp
    have hsimC : Matrix.IsSimilar (B.map (algebraMap ℝ ℂ))
        (upperJordanBlock (2 * k) (lam : ℂ)) := ⟨SC, hconjC⟩
    change Module.End.HasEigenvalue (B.map (algebraMap ℝ ℂ)).mulVecLin μ at hμ
    have hμJ : Module.End.HasEigenvalue (upperJordanBlock (2 * k) (lam : ℂ)).mulVecLin μ :=
      (hsimC.hasEigenvalue_iff μ).mp hμ
    have hmem : μ = (lam : ℂ) := by
      by_contra hne
      have hunit : IsUnit (upperJordanBlock (2 * k) (lam : ℂ) - μ • 1) := by
        simpa [Algebra.algebraMap_eq_smul_one] using
          isUnit_upperJordanBlock_sub_of_ne (2 * k) (Ne.symm hne)
      have hinj : Function.Injective (upperJordanBlock (2 * k) (lam : ℂ) - μ • 1).mulVec :=
        Matrix.mulVec_injective_iff_isUnit.mpr hunit
      rw [Module.End.hasEigenvalue_iff, ne_eq] at hμJ
      apply hμJ
      rw [eq_bot_iff]
      intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx
      rw [Submodule.mem_bot]
      apply hinj
      ext i
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero]
      exact sub_eq_zero.mpr (by simpa [Matrix.mulVecLin_apply] using congr_fun hx i)
    refine ⟨hmem, ?_⟩
    rw [hmem]
    simp
  exact ⟨hT_sym, hW_sym, hBTW, hT_in, hW_in, heig⟩

/-- **Counterexample to the converse of Corollary `maincor`**:
There exist real symmetric `2 × 2` matrices `T` and `W` both having inertia `(1, 1, 0)` such that
`B = T * W` has only real eigenvalues (specifically `1`), refuting the converse of Corollary
`maincor`. -/
theorem not_converse_all_nonreal_of_half_inertia :
    ¬ (∀ {k : ℕ} (T W : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ),
      T.IsSymm → W.IsSymm → T.inertia = (k, k, 0) → W.inertia = (k, k, 0) →
      ∀ μ : ℂ, Module.End.HasEigenvalue ((T * W).map (algebraMap ℝ ℂ)).toLin' μ → μ.im ≠ 0) := by
  intro hconv
  let B : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := upperJordanBlock (2 * 1) 1
  have hB : B = (1 : (Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ)ˣ).val *
      upperJordanBlock (2 * 1) 1 * (1 : (Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ)ˣ).inv := by
    simp [B]
  obtain ⟨hT, hW, hBTW, hTin, hWin, _⟩ :=
    single_jordanBlock_even_inertia_eq_half (one_ne_zero : (1 : ℝ) ≠ 0) 1 hB
  let T := (1 : (Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ)ˣ).val *
    reversal (2 * 1) ℝ * (1 : (Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ)ˣ).valᵀ
  let W := (1 : (Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ)ˣ).invᵀ *
    symJordanFactor (2 * 1) 1 * (1 : (Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ)ˣ).inv
  have hmul : T * W = B := hBTW.symm
  let v : Fin (2 * 1) → ℂ := ![1, 0]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hv00 := congr_fun hv0 0
    simp [v] at hv00
  have hv_eig : ((B.map (algebraMap ℝ ℂ)).toLin') v = (1 : ℂ) • v := by
    ext i
    fin_cases i <;>
      simp [B, v, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        upperJordanBlock_apply]
  have heig1 : Module.End.HasEigenvalue (B.map (algebraMap ℝ ℂ)).toLin' (1 : ℂ) := by
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    have hmem : v ∈ (⊥ : Submodule ℂ (Fin (2 * 1) → ℂ)) :=
      hbot ▸ Module.End.mem_eigenspace_iff.mpr hv_eig
    exact hv_ne (by simpa using hmem)
  rw [← hmul] at heig1
  exact (hconv T W hT hW hTin hWin (1 : ℂ) heig1) (by simp)

/-! ### 3. Example 3: Explicit `6 × 6` Complex-Conjugate Jordan Factorization -/

/-- Explicit `6 × 6` real Jordan normal matrix `J` of Example 3 (`complexeigs.tex`, lines 488–496),
with simple complex-conjugate eigenvalues `c ± d * I` and double non-semisimple complex-conjugate
eigenvalues `a ± b * I`. -/
def exampleThreeJordan (c d a b : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![c, -d, 0,  0, 0,  0;
     d,  c, 0,  0, 0,  0;
     0,  0, a, -b, 1,  0;
     0,  0, b,  a, 0,  1;
     0,  0, 0,  0, a, -b;
     0,  0, 0,  0, b,  a]

/-- Explicit `6 × 6` symmetric reversal factor `Y` of Example 3 (`complexeigs.tex`,
lines 497–504). -/
def exampleThreeLeftFactor : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0]

/-- Explicit `6 × 6` right symmetric Hankel factor `symJ` of Example 3 (`complexeigs.tex`,
lines 506–513). -/
def exampleThreeRightFactor (c d a b : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![d,  c, 0,  0, 0,  0;
     c, -d, 0,  0, 0,  0;
     0,  0, 0,  0, b,  a;
     0,  0, 0,  0, a, -b;
     0,  0, b,  a, 0,  1;
     0,  0, a, -b, 1,  0]

private def finSixSplitEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6 where
  toFun
    | Sum.inl i => ⟨(i : ℕ), by omega⟩
    | Sum.inr j => ⟨(j : ℕ) + 2, by omega⟩
  invFun k :=
    if h : (k : ℕ) < 2 then Sum.inl ⟨(k : ℕ), h⟩ else Sum.inr ⟨(k : ℕ) - 2, by omega⟩
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

private def finSixTripleEquiv : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 6 where
  toFun
    | Sum.inl i => ⟨(i : ℕ), by omega⟩
    | Sum.inr (Sum.inl j) => ⟨(j : ℕ) + 2, by omega⟩
    | Sum.inr (Sum.inr k) => ⟨(k : ℕ) + 4, by omega⟩
  invFun k :=
    if h1 : (k : ℕ) < 2 then Sum.inl ⟨(k : ℕ), h1⟩
    else if h2 : (k : ℕ) < 4 then Sum.inr (Sum.inl ⟨(k : ℕ) - 2, by omega⟩)
    else Sum.inr (Sum.inr ⟨(k : ℕ) - 4, by omega⟩)
  left_inv x := by
    rcases x with i | (j | k)
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
    · fin_cases k <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

private lemma charpoly_realComplexBlock (x y : ℝ) :
    (realComplexBlock x y).charpoly.map (algebraMap ℝ ℂ) =
      (X - C (x + y * Complex.I)) * (X - C (x - y * Complex.I)) := by
  have h00 : (realComplexBlock x y).charmatrix 0 0 = X - C x := by
    simp [realComplexBlock_apply]
  have h01 : (realComplexBlock x y).charmatrix 0 1 = C y := by
    simp [realComplexBlock_apply]
  have h10 : (realComplexBlock x y).charmatrix 1 0 = -C y := by
    simp [realComplexBlock_apply]
  have h11 : (realComplexBlock x y).charmatrix 1 1 = X - C x := by
    simp [realComplexBlock_apply]
  rw [Matrix.charpoly, Matrix.det_fin_two, h00, h01, h10, h11]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.map_C]
  have hI : C ((x : ℂ) + y * Complex.I) * C ((x : ℂ) - y * Complex.I) =
      C ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
    rw [← map_mul]
    congr 1
    calc ((x : ℂ) + y * Complex.I) * ((x : ℂ) - y * Complex.I)
        = (x : ℂ) ^ 2 - (y : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  calc (X - C ((x : ℂ))) * (X - C ((x : ℂ))) - C ((y : ℂ)) * (-C ((y : ℂ)))
      = X ^ 2 - C (2 * (x : ℂ)) * X + C ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
          simp only [map_mul, map_add, map_pow, map_ofNat]
          ring
    _ = X ^ 2 - C (2 * (x : ℂ)) * X +
          C ((x : ℂ) + y * Complex.I) * C ((x : ℂ) - y * Complex.I) := by rw [hI]
    _ = (X - C ((x : ℂ) + y * Complex.I)) * (X - C ((x : ℂ) - y * Complex.I)) := by
          simp only [map_add, map_sub, map_mul, map_ofNat]
          ring

/-- **Example 3 (`6 × 6` complex-conjugate Jordan factorization, inertia `(3, 3, 0)`, and complex
eigenvalue structure)**:
For any `a, b, c, d : ℝ` with `a ^ 2 + b ^ 2 ≠ 0` and `c ^ 2 + d ^ 2 ≠ 0`, and any real
invertible `6 × 6` matrix `S` with `B = S.val * exampleThreeJordan c d a b * S.inv`:
1. `exampleThreeLeftFactor` and `exampleThreeRightFactor c d a b` are real symmetric and satisfy
   `exampleThreeLeftFactor * exampleThreeRightFactor c d a b = exampleThreeJordan c d a b`.
2. `T = S.val * exampleThreeLeftFactor * S.valᵀ` and
   `W = S.invᵀ * exampleThreeRightFactor c d a b * S.inv` are real symmetric with `B = T * W` and
   `T.inertia = (3, 3, 0) = W.inertia`.
3. `B.charpoly` over `ℂ` factors as
   `(X - C (c + d * I)) * (X - C (c - d * I)) * (X - C (a + b * I)) ^ 2 * (X - C (a - b * I)) ^ 2`,
   so whenever `b ≠ 0` and `d ≠ 0` all `6` complex eigenvalues of `B` are non-real. -/
theorem exampleThree_factorization_and_inertia {c d a b : ℝ}
    (hcd : c ^ 2 + d ^ 2 ≠ 0) (hab : a ^ 2 + b ^ 2 ≠ 0)
    {B : Matrix (Fin 6) (Fin 6) ℝ} (S : (Matrix (Fin 6) (Fin 6) ℝ)ˣ)
    (hB : B = S.val * exampleThreeJordan c d a b * S.inv) :
    let Y := exampleThreeLeftFactor
    let symJ := exampleThreeRightFactor c d a b
    let T := S.val * Y * S.valᵀ
    let W := S.invᵀ * symJ * S.inv
    Y.IsSymm ∧ symJ.IsSymm ∧ Y * symJ = exampleThreeJordan c d a b ∧
    T.IsSymm ∧ W.IsSymm ∧ B = T * W ∧
    T.inertia = (3, 3, 0) ∧ W.inertia = (3, 3, 0) ∧
    (B.map (algebraMap ℝ ℂ)).charpoly =
      (X - C ((c : ℂ) + d * Complex.I)) * (X - C ((c : ℂ) - d * Complex.I)) *
      (X - C ((a : ℂ) + b * Complex.I)) ^ 2 * (X - C ((a : ℂ) - b * Complex.I)) ^ 2 := by
  intro Y symJ T W
  have hY_sym : Y.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hsymJ_sym : symJ.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hmul : Y * symJ = exampleThreeJordan c d a b := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y, symJ, exampleThreeLeftFactor, exampleThreeRightFactor, exampleThreeJordan,
        Matrix.mul_apply, Fin.sum_univ_six]
  obtain ⟨hS_det, _, hSinvT_det⟩ := det_unit_triple S
  have hT_sym : T.IsSymm := isSymm_conj_left S.val hY_sym
  have hW_sym : W.IsSymm := isSymm_conj_right S.inv hsymJ_sym
  have hBTW : B = T * W := by
    calc
      B = S.val * exampleThreeJordan c d a b * S.inv := hB
      _ = S.val * (Y * symJ) * S.inv := by rw [hmul]
      _ = S.val * Y * (S.inv * S.val)ᵀ * symJ * S.inv := by simp [mul_assoc]
      _ = S.val * Y * (S.valᵀ * S.invᵀ) * symJ * S.inv := by rw [Matrix.transpose_mul]
      _ = T * W := by simp [T, W, mul_assoc]
  have hY_blk :
      Y.reindex finSixSplitEquiv.symm finSixSplitEquiv.symm =
        Matrix.fromBlocks (reversal 2 ℝ) 0 0 (reversal 4 ℝ) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j <;>
      fin_cases i <;> fin_cases j <;> simp [Y, exampleThreeLeftFactor, finSixSplitEquiv]
  have hY_in : Y.inertia = (3, 3, 0) := by
    have hre := Matrix.inertia_eq_of_equivalent
      ⟨Matrix.isometryEquivReindex finSixSplitEquiv.symm Y⟩
    rw [hY_blk, Matrix.inertia_fromBlocks_zero, inertia_reversal_eq 2,
      inertia_reversal_eq 4] at hre
    rw [← hre]
    norm_num
  have hsymJ_blk :
      symJ.reindex finSixSplitEquiv.symm finSixSplitEquiv.symm =
        Matrix.fromBlocks (symComplexBlock c d) 0 0 (symComplexJordanFactor 2 a b) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [symJ, exampleThreeRightFactor, symComplexBlock_apply, symComplexJordanFactor_apply,
        finSixSplitEquiv]
  have hsymJ_in : symJ.inertia = (3, 3, 0) := by
    obtain ⟨_, hblk1⟩ := inertia_symComplexBlock_eq hcd
    have hblk1' : (symComplexBlock c d).inertia = (1, 1, 0) := by
      simpa [symComplexBlock_eq_of] using hblk1
    have hre := Matrix.inertia_eq_of_equivalent
      ⟨Matrix.isometryEquivReindex finSixSplitEquiv.symm symJ⟩
    rw [hsymJ_blk, Matrix.inertia_fromBlocks_zero, hblk1',
      inertia_symComplexJordanFactor_eq 2 hab] at hre
    rw [← hre]
    norm_num
  have hT_in : T.inertia = (3, 3, 0) := by
    dsimp only [T]
    rw [Matrix.inertia_congr hS_det Y, hY_in]
  have hW_in : W.inertia = (3, 3, 0) := by
    have hW_eq : S.invᵀ * symJ * (S.invᵀ)ᵀ = W := by simp [W]
    rw [← hW_eq, Matrix.inertia_congr hSinvT_det symJ, hsymJ_in]
  have hchar : (B.map (algebraMap ℝ ℂ)).charpoly =
      (X - C ((c : ℂ) + d * Complex.I)) * (X - C ((c : ℂ) - d * Complex.I)) *
      (X - C ((a : ℂ) + b * Complex.I)) ^ 2 * (X - C ((a : ℂ) - b * Complex.I)) ^ 2 := by
    let SC : (Matrix (Fin 6) (Fin 6) ℂ)ˣ :=
      { val := S⁻¹.val.map (algebraMap ℝ ℂ)
        inv := S.val.map (algebraMap ℝ ℂ)
        val_inv := by
          rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
          exact Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)
        inv_val := by
          rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
          exact Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _) }
    have hconjC : SC.val * B.map (algebraMap ℝ ℂ) * SC.inv =
        (exampleThreeJordan c d a b).map (algebraMap ℝ ℂ) := by
      rw [hB]
      simp only [SC, ← Matrix.map_mul]
      congr 1
      calc S⁻¹.val * (S.val * exampleThreeJordan c d a b * S.inv) * S.val
          = (S⁻¹.val * S.val) * exampleThreeJordan c d a b * (S.inv * S.val) := by
              simp only [mul_assoc]
        _ = exampleThreeJordan c d a b := by simp
    have hsimC : Matrix.IsSimilar (B.map (algebraMap ℝ ℂ))
        ((exampleThreeJordan c d a b).map (algebraMap ℝ ℂ)) := ⟨SC, hconjC⟩
    rw [hsimC.charpoly_eq]
    have hJ_blk :
        (exampleThreeJordan c d a b).reindex finSixTripleEquiv.symm finSixTripleEquiv.symm =
          Matrix.fromBlocks (realComplexBlock c d) 0 0
            (Matrix.fromBlocks (realComplexBlock a b) 1 0 (realComplexBlock a b)) := by
      ext x y
      rcases x with i | (j | k) <;> rcases y with i' | (j' | k')
      · fin_cases i <;> fin_cases i' <;> simp [exampleThreeJordan, finSixTripleEquiv]
      · fin_cases i <;> fin_cases j' <;> simp [exampleThreeJordan, finSixTripleEquiv]
      · fin_cases i <;> fin_cases k' <;> simp [exampleThreeJordan, finSixTripleEquiv]
      · fin_cases j <;> fin_cases i' <;> simp [exampleThreeJordan, finSixTripleEquiv]
      · fin_cases j <;> fin_cases j' <;> simp [exampleThreeJordan, finSixTripleEquiv]
      · fin_cases j <;> fin_cases k' <;> simp [exampleThreeJordan, finSixTripleEquiv]
      · fin_cases k <;> fin_cases i' <;> simp [exampleThreeJordan, finSixTripleEquiv]
      · fin_cases k <;> fin_cases j' <;> simp [exampleThreeJordan, finSixTripleEquiv]
      · fin_cases k <;> fin_cases k' <;> simp [exampleThreeJordan, finSixTripleEquiv]
    have heqJ : (exampleThreeJordan c d a b).charpoly =
        (Matrix.fromBlocks (realComplexBlock c d) 0 0
          (Matrix.fromBlocks (realComplexBlock a b) 1 0 (realComplexBlock a b))).charpoly := by
      rw [← hJ_blk, Matrix.charpoly_reindex]
    have hJ_det : (Matrix.fromBlocks (realComplexBlock c d) 0 0
        (Matrix.fromBlocks (realComplexBlock a b) 1 0 (realComplexBlock a b))).charpoly =
        (realComplexBlock c d).charpoly *
          ((realComplexBlock a b).charpoly * (realComplexBlock a b).charpoly) := by
      rw [Matrix.charpoly, Matrix.charmatrix_fromBlocks, Matrix.charmatrix_fromBlocks]
      simp only [Matrix.map_zero, map_zero, neg_zero]
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
      rfl
    rw [Matrix.charpoly_map, heqJ, hJ_det, Polynomial.map_mul, Polynomial.map_mul,
      charpoly_realComplexBlock c d, charpoly_realComplexBlock a b]
    ring
  exact ⟨hY_sym, hsymJ_sym, hmul, hT_sym, hW_sym, hBTW, hT_in, hW_in, hchar⟩

/-- When `b ≠ 0` and `d ≠ 0` in Example 3, `B` is invertible and all six complex eigenvalues of
`B` are non-real, placing `T.inertia = (3, 3, 0) = W.inertia` in exact accordance with Corollary
`maincor` (`inertia_eq_half_dim_of_all_nonreal_eigenvalues`). -/
theorem exampleThree_all_nonreal_eigenvalues {c d a b : ℝ}
    (hd : d ≠ 0) (hb : b ≠ 0) {B : Matrix (Fin 6) (Fin 6) ℝ}
    (S : (Matrix (Fin 6) (Fin 6) ℝ)ˣ)
    (hB : B = S.val * exampleThreeJordan c d a b * S.inv) :
    ∀ μ : ℂ, (B.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.im ≠ 0 := by
  have hcd : c ^ 2 + d ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg c) (sq_pos_iff.mpr hd)).ne'
  have hab : a ^ 2 + b ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_iff.mpr hb)).ne'
  obtain ⟨_, _, _, _, _, _, _, _, hchar⟩ :=
    exampleThree_factorization_and_inertia hcd hab S hB
  intro μ hμ
  rw [Polynomial.IsRoot, hchar] at hμ
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0),
    sub_eq_zero] at hμ
  rcases hμ with ((rfl | rfl) | rfl) | rfl <;> simp [hd, hb]

end Papers.arxiv_2503_18501
