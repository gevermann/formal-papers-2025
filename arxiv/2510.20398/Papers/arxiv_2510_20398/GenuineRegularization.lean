module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix

/-!
# Regularized Determinant Ratio for `|det J|`

This module formalizes Section 8.1 (`eq:detabs`) of Delporte, La Scala, Sasakura, and Toriumi
(`arXiv:2510.20398v1`) under the standard Lean axioms:

* the complex regularized numerator `regDetNum J epsTilde = det(J + i √epsTilde I) *
  det(J - i √epsTilde I)` and its factorization `det(J^2 + epsTilde I)` for `0 ≤ epsTilde`;
* the strictly positive regularized denominator `regDetDen J eps = √det(Jᵀ J + eps I)` for
  `eps > 0`;
* joint convergence `regDetNum J epsTilde / regDetDen J eps → |det J|` as
  `(epsTilde, eps) → (0⁺, 0⁺)` for all invertible `J`, and diagonal convergence along
  `epsTilde = eps → 0⁺` for all real `n × n` matrices `J` (including singular `J` via kernel
  dimension vs. zero-root algebraic multiplicity and the spectral theorem for `Jᵀ J`).

## Main declarations

* `Papers.arxiv_2510_20398.regDetNum`: complex regularized determinant numerator.
* `Papers.arxiv_2510_20398.regDetDen`: real regularized determinant denominator.
* `Papers.arxiv_2510_20398.regDetNum_eq_ofReal_det_sq_add`: factorization
  `det(J^2 + epsTilde I)`.
* `Papers.arxiv_2510_20398.det_transpose_mul_add_pos`: strict positivity of
  `det(Jᵀ J + eps I)` for `eps > 0`.
* `Papers.arxiv_2510_20398.tendsto_regDetNum_div_regDetDen`: joint limit for invertible `J`.
* `Papers.arxiv_2510_20398.tendsto_regDetNum_div_regDetDen_diag`: diagonal limit for all `J`.

## Source correspondence

* `arXiv:2510.20398v1`, Section 8.1 (`eq:detabs`, `main.tex:1343–1361`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20398

open Filter Topology Matrix Unitary

/-- Complex regularized numerator `det(J + i √epsTilde I) * det(J - i √epsTilde I)` of
`eq:detabs`. -/
def regDetNum {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (epsTilde : ℝ) : ℂ :=
  (J.map (algebraMap ℝ ℂ) +
      (Complex.I * (Real.sqrt epsTilde : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)).det *
    (J.map (algebraMap ℝ ℂ) -
      (Complex.I * (Real.sqrt epsTilde : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)).det

theorem regDetNum_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (epsTilde : ℝ) :
    regDetNum J epsTilde =
      (J.map (algebraMap ℝ ℂ) +
        (Complex.I * (Real.sqrt epsTilde : ℂ)) •
          (1 : Matrix (Fin n) (Fin n) ℂ)).det *
      (J.map (algebraMap ℝ ℂ) -
        (Complex.I * (Real.sqrt epsTilde : ℂ)) •
          (1 : Matrix (Fin n) (Fin n) ℂ)).det := by
  rfl

/-- Real regularized denominator `√det(Jᵀ J + eps I)` of `eq:detabs`. -/
def regDetDen {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (eps : ℝ) : ℝ :=
  Real.sqrt (Jᵀ * J + eps • (1 : Matrix (Fin n) (Fin n) ℝ)).det

theorem regDetDen_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (eps : ℝ) :
    regDetDen J eps = Real.sqrt (Jᵀ * J + eps • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
  rfl

/-- Factorization `regDetNum J epsTilde = det(J^2 + epsTilde I)` for `0 ≤ epsTilde`. -/
theorem regDetNum_eq_ofReal_det_sq_add {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    {epsTilde : ℝ} (heps : 0 ≤ epsTilde) :
    regDetNum J epsTilde =
      (((J ^ 2 + epsTilde • (1 : Matrix (Fin n) (Fin n) ℝ)).det : ℝ) : ℂ) := by
  rw [regDetNum_def, ← Matrix.det_mul]
  have hsq : (Real.sqrt epsTilde : ℂ) ^ 2 = (epsTilde : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt heps]
  have hmul :
      (J.map (algebraMap ℝ ℂ) +
          (Complex.I * (Real.sqrt epsTilde : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (J.map (algebraMap ℝ ℂ) -
          (Complex.I * (Real.sqrt epsTilde : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
        (J ^ 2 + epsTilde • (1 : Matrix (Fin n) (Fin n) ℝ)).map (algebraMap ℝ ℂ) := by
    have hsm :
        ((Complex.I * (Real.sqrt epsTilde : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
          ((Complex.I * (Real.sqrt epsTilde : ℂ)) •
            (1 : Matrix (Fin n) (Fin n) ℂ)) =
          (-(epsTilde : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      have hI : (Complex.I * (Real.sqrt epsTilde : ℂ)) *
          (Complex.I * (Real.sqrt epsTilde : ℂ)) = -(epsTilde : ℂ) := by
        calc (Complex.I * (Real.sqrt epsTilde : ℂ)) *
              (Complex.I * (Real.sqrt epsTilde : ℂ))
            = Complex.I ^ 2 * (Real.sqrt epsTilde : ℂ) ^ 2 := by ring
          _ = -1 * (epsTilde : ℂ) := by rw [Complex.I_sq, hsq]
          _ = -(epsTilde : ℂ) := by ring
      rw [hI]
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hsm]
    have hJc : J.map (algebraMap ℝ ℂ) * J.map (algebraMap ℝ ℂ) =
        (J ^ 2).map (algebraMap ℝ ℂ) := by
      rw [pow_two, ← Matrix.map_mul]
    have hmap : (J ^ 2 + epsTilde • (1 : Matrix (Fin n) (Fin n) ℝ)).map (algebraMap ℝ ℂ) =
        (J ^ 2).map (algebraMap ℝ ℂ) +
          (epsTilde : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hmap, ← hJc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hmul]
  exact ((algebraMap ℝ ℂ).map_det
    (J ^ 2 + epsTilde • (1 : Matrix (Fin n) (Fin n) ℝ))).symm

/-- Strict positivity of `det(Jᵀ J + eps I)` for every `eps > 0`. -/
theorem det_transpose_mul_add_pos {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    {eps : ℝ} (heps : 0 < eps) :
    0 < (Jᵀ * J + eps • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
  have hpd : (Jᵀ * J + eps • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · exact (Matrix.isHermitian_conjTranspose_mul_self J).add
        (Matrix.isHermitian_one.smul (IsSelfAdjoint.all eps))
    · simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
      have hquad : v ⬝ᵥ (Jᵀ *ᵥ (J *ᵥ v)) = (J *ᵥ v) ⬝ᵥ (J *ᵥ v) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      have hv_pos : 0 < v ⬝ᵥ v :=
        Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
          ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
      have hJv_nn : 0 ≤ (J *ᵥ v) ⬝ᵥ (J *ᵥ v) :=
        Finset.sum_nonneg fun j _ ↦ mul_self_nonneg ((J *ᵥ v) j)
      have heps_v : 0 < eps * (v ⬝ᵥ v) := mul_pos heps hv_pos
      linarith
  exact hpd.det_pos

/-- Joint limit `regDetNum J epsTilde / regDetDen J eps → |J.det|` as
`(epsTilde, eps) → (0⁺, 0⁺)` when `J` is invertible (`J.det ≠ 0`). -/
theorem tendsto_regDetNum_div_regDetDen {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : J.det ≠ 0) :
    Tendsto (fun p : ℝ × ℝ ↦ regDetNum J p.1 / (regDetDen J p.2 : ℂ))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 ((|J.det| : ℝ) : ℂ)) := by
  have hmat : Continuous (fun t : ℝ ↦ J ^ 2 + t • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h1 : Tendsto (fun t : ℝ ↦ regDetNum J t) (𝓝[>] 0) (𝓝 (((J.det ^ 2 : ℝ) : ℂ))) := by
    have hcont : Continuous
        (fun t : ℝ ↦ (((J ^ 2 + t • (1 : Matrix (Fin n) (Fin n) ℝ)).det : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp hmat.matrix_det
    have ht : Tendsto
        (fun t : ℝ ↦ (((J ^ 2 + t • (1 : Matrix (Fin n) (Fin n) ℝ)).det : ℝ) : ℂ))
        (𝓝[>] 0)
        (𝓝 (((J ^ 2 + (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det : ℝ) : ℂ)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hval : (J ^ 2 + (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det = J.det ^ 2 := by
      rw [zero_smul, add_zero, Matrix.det_pow]
    rw [hval] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht_pos
    exact (regDetNum_eq_ofReal_det_sq_add J (le_of_lt ht_pos)).symm
  have hgram : Continuous (fun s : ℝ ↦ Jᵀ * J + s • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h2 :
      Tendsto (fun s : ℝ ↦ (regDetDen J s : ℂ)) (𝓝[>] 0) (𝓝 ((|J.det| : ℝ) : ℂ)) := by
    have hcont : Continuous
        (fun s : ℝ ↦
          (Real.sqrt (Jᵀ * J + s • (1 : Matrix (Fin n) (Fin n) ℝ)).det : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hgram.matrix_det)
    have hs : Tendsto
        (fun s : ℝ ↦ (Real.sqrt (Jᵀ * J + s • (1 : Matrix (Fin n) (Fin n) ℝ)).det : ℂ))
        (𝓝[>] 0)
        (𝓝 (Real.sqrt (Jᵀ * J + (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det : ℂ)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hval :
        Real.sqrt (Jᵀ * J + (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det = |J.det| := by
      rw [zero_smul, add_zero, Matrix.det_mul, Matrix.det_transpose, ← sq,
        Real.sqrt_sq_eq_abs]
    rw [hval] at hs
    exact hs
  have hne : ((|J.det| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hJ)
  have hdiv := (h1.comp tendsto_fst).div (h2.comp tendsto_snd) hne
  have hsq : (((J.det ^ 2 : ℝ) : ℂ) / ((|J.det| : ℝ) : ℂ)) = ((|J.det| : ℝ) : ℂ) := by
    rw [← sq_abs J.det]
    push_cast
    field_simp [hne]
  rwa [hsq] at hdiv

private lemma norm_det_sq_add_smul_le {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : J.det = 0) :
    let m := (J.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity 0
    1 ≤ m ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖regDetNum J t‖ ≤ C * t ^ m := by
  intro m
  let A : Matrix (Fin n) (Fin n) ℂ := J.map (algebraMap ℝ ℂ)
  have hA_det : A.det = 0 := by
    change ((algebraMap ℝ ℂ).mapMatrix J).det = 0
    rw [← (algebraMap ℝ ℂ).map_det J, hJ, map_zero]
  have hm_pos : 1 ≤ m := by
    have hroot : A.charpoly.IsRoot 0 := by
      rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg,
        hA_det, mul_zero]
    exact (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic A).ne_zero).mpr hroot
  obtain ⟨q, hq_eq, _⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd A.charpoly
      (Matrix.charpoly_monic A).ne_zero 0
  have hchar_fac : A.charpoly = Polynomial.X ^ m * q := by
    simpa [m, A, Polynomial.C_0, sub_zero] using hq_eq
  have hfac_eval : ∀ z : ℂ, (Matrix.scalar (Fin n) z - A).det = z ^ m * q.eval z := by
    intro z
    rw [← Matrix.eval_charpoly, hchar_fac, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X]
  let C1 : ℝ := (∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖) ^ 2
  refine ⟨hm_pos, C1, sq_nonneg _, fun t ht0 ht1 ↦ ?_⟩
  have hnorm_q : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖q.eval z‖ ≤ ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖ := by
    intro z hz
    rw [Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  have hnorm_st : ‖-Complex.I * (Real.sqrt t : ℂ)‖ = Real.sqrt t := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg t)]
  have hnorm_st2 : ‖Complex.I * (Real.sqrt t : ℂ)‖ = Real.sqrt t := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg t)]
  have hst_le1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
  have h1 : ‖(A + (Complex.I * (Real.sqrt t : ℂ)) •
      (1 : Matrix (Fin n) (Fin n) ℂ)).det‖ ≤
      (Real.sqrt t) ^ m * ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖ := by
    have hev : (Matrix.scalar (Fin n) (-Complex.I * (Real.sqrt t : ℂ)) - A).det =
        (-Complex.I * (Real.sqrt t : ℂ)) ^ m * q.eval (-Complex.I * (Real.sqrt t : ℂ)) :=
      hfac_eval _
    have hneg_eq : A + (Complex.I * (Real.sqrt t : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        -(Matrix.scalar (Fin n) (-Complex.I * (Real.sqrt t : ℂ)) - A) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    rw [hneg_eq, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      hev, norm_mul, norm_pow, hnorm_st]
    exact mul_le_mul_of_nonneg_left (hnorm_q _ (by rw [hnorm_st]; exact hst_le1))
      (pow_nonneg (Real.sqrt_nonneg t) m)
  have h2 : ‖(A - (Complex.I * (Real.sqrt t : ℂ)) •
      (1 : Matrix (Fin n) (Fin n) ℂ)).det‖ ≤
      (Real.sqrt t) ^ m * ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖ := by
    have hneg_eq : A - (Complex.I * (Real.sqrt t : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        -(Matrix.scalar (Fin n) (Complex.I * (Real.sqrt t : ℂ)) - A) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    have hev : (Matrix.scalar (Fin n) (Complex.I * (Real.sqrt t : ℂ)) - A).det =
        (Complex.I * (Real.sqrt t : ℂ)) ^ m * q.eval (Complex.I * (Real.sqrt t : ℂ)) :=
      hfac_eval _
    rw [hneg_eq, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      hev, norm_mul, norm_pow, hnorm_st2]
    exact mul_le_mul_of_nonneg_left (hnorm_q _ (by rw [hnorm_st2]; exact hst_le1))
      (pow_nonneg (Real.sqrt_nonneg t) m)
  rw [regDetNum_def, norm_mul]
  have hprod := mul_le_mul h1 h2 (norm_nonneg _)
    (mul_nonneg (pow_nonneg (Real.sqrt_nonneg t) m)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hpow : (Real.sqrt t) ^ m * (Real.sqrt t) ^ m = t ^ m := by
    rw [← mul_pow, Real.mul_self_sqrt ht0]
  refine hprod.trans_eq ?_
  dsimp [C1]
  rw [← hpow]
  ring

private lemma ker_finrank_real_le_complex {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    Module.finrank ℝ (LinearMap.ker J.mulVecLin) ≤
      Module.finrank ℂ (LinearMap.ker (J.map (algebraMap ℝ ℂ)).mulVecLin) := by
  let b := Module.finBasis ℝ (LinearMap.ker J.mulVecLin)
  let liftVec : (Fin n → ℝ) → (Fin n → ℂ) := fun v i ↦ (v i : ℂ)
  have hmem : ∀ j, liftVec (b j).1 ∈ LinearMap.ker (J.map (algebraMap ℝ ℂ)).mulVecLin := by
    intro j
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    have hj := congrFun (LinearMap.mem_ker.mp (b j).2) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hj ⊢
    calc ∑ k : Fin n, ((J.map (algebraMap ℝ ℂ)) i k) * liftVec (b j).1 k
        = ∑ k : Fin n, ((J i k * (b j).1 k : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [liftVec]
      _ = ((∑ k : Fin n, J i k * (b j).1 k : ℝ) : ℂ) := by push_cast; rfl
      _ = 0 := by rw [hj, Complex.ofReal_zero]
  let w : Fin (Module.finrank ℝ (LinearMap.ker J.mulVecLin)) →
      LinearMap.ker (J.map (algebraMap ℝ ℂ)).mulVecLin :=
    fun j ↦ ⟨liftVec (b j).1, hmem j⟩
  have hli : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hk_vec : (∑ i, c i • (w i).1) = 0 := by
      have h0 :=
        congrArg (fun x : LinearMap.ker (J.map (algebraMap ℝ ℂ)).mulVecLin ↦ x.1) hc
      simpa [SetLike.val_smul] using h0
    have hre : ∑ i, (c i).re • b i = 0 := by
      refine Subtype.ext (funext fun r ↦ ?_)
      have hr := congrArg (fun v : Fin n → ℂ ↦ (v r).re) hk_vec
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Complex.zero_re,
        w, liftVec, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero] at hr
      simpa [SetLike.val_smul] using hr
    have him : ∑ i, (c i).im • b i = 0 := by
      refine Subtype.ext (funext fun r ↦ ?_)
      have hr := congrArg (fun v : Fin n → ℂ ↦ (v r).im) hk_vec
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Complex.zero_im,
        w, liftVec, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add] at hr
      simpa [SetLike.val_smul] using hr
    have hre_c :=
      Fintype.linearIndependent_iff.mp b.linearIndependent (fun i ↦ (c i).re) hre j
    have him_c :=
      Fintype.linearIndependent_iff.mp b.linearIndependent (fun i ↦ (c i).im) him j
    exact Complex.ext hre_c him_c
  simpa using hli.fintype_card_le_finrank

private lemma gram_posSemidef {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    (Jᵀ * J).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_conjTranspose_mul_self J) fun x ↦ ?_
  simp only [star_trivial, ← Matrix.mulVec_mulVec]
  have hquad : x ⬝ᵥ (Jᵀ *ᵥ (J *ᵥ x)) = (J *ᵥ x) ⬝ᵥ (J *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hquad]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((J *ᵥ x) i)

private lemma det_gram_add_smul_ge_pow_ker {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    let k := Module.finrank ℝ (LinearMap.ker J.mulVecLin)
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      C * t ^ k ≤ (Jᵀ * J + t • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
  intro k
  let H : Matrix (Fin n) (Fin n) ℝ := Jᵀ * J
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self J
  let e := hH.eigenvalues
  have hH_psd : H.PosSemidef := gram_posSemidef J
  have he_nn : ∀ i, 0 ≤ e i := fun i ↦ hH_psd.eigenvalues_nonneg i
  have hrk : H.rank = Fintype.card {i // e i ≠ 0} := hH.rank_eq_card_non_zero_eigs
  have hker_card : Fintype.card {i // e i = 0} = k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    rw [Matrix.ker_mulVecLin_transpose_mul_self] at h1
    change H.rank + k = Module.finrank ℝ (Fin n → ℝ) at h1
    rw [Module.finrank_pi, Fintype.card_fin, hrk] at h1
    have hcompl := Fintype.card_subtype_compl (α := Fin n) (fun i ↦ e i ≠ 0)
    have hcompl_eq : Fintype.card {i // ¬(e i ≠ 0)} = Fintype.card {i // e i = 0} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_ne_iff)
    rw [Fintype.card_fin, hcompl_eq] at hcompl
    have hle : Fintype.card {i // e i ≠ 0} ≤ n :=
      (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
    omega
  let U := hH.eigenvectorUnitary
  have hdiag : H = conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U (Matrix.diagonal e) :=
    hH.spectral_theorem
  let S0 : Finset (Fin n) := Finset.univ.filter (fun i ↦ e i = 0)
  let S1 : Finset (Fin n) := Finset.univ.filter (fun i ↦ e i ≠ 0)
  have hS0_card : S0.card = k := by
    simpa [S0, Fintype.card_subtype] using hker_card
  let C2 : ℝ := ∏ i ∈ S1, e i
  have hC2_pos : 0 < C2 := by
    refine Finset.prod_pos fun i hi ↦ ?_
    have hne : e i ≠ 0 := (Finset.mem_filter.mp hi).2
    exact lt_of_le_of_ne (he_nn i) hne.symm
  refine ⟨C2, hC2_pos, fun t ht ↦ ?_⟩
  have hU : (U : Matrix (Fin n) (Fin n) ℝ) * (star U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  have hconj :
      H + t • (1 : Matrix (Fin n) (Fin n) ℝ) =
        ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i ↦ e i + t)) *
          (star U : Matrix (Fin n) (Fin n) ℝ) := by
    have hU1 : (U : Matrix (Fin n) (Fin n) ℝ) * (t • (1 : Matrix (Fin n) (Fin n) ℝ)) *
        (star U : Matrix (Fin n) (Fin n) ℝ) = t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
    have hH_eq : H = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal e *
        (star U : Matrix (Fin n) (Fin n) ℝ) := by
      simpa [conjStarAlgAut_apply, Unitary.coe_star] using hdiag
    calc H + t • (1 : Matrix (Fin n) (Fin n) ℝ)
        = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal e *
              (star U : Matrix (Fin n) (Fin n) ℝ) +
            (U : Matrix (Fin n) (Fin n) ℝ) * (t • (1 : Matrix (Fin n) (Fin n) ℝ)) *
              (star U : Matrix (Fin n) (Fin n) ℝ) := by
          rw [hH_eq, hU1]
      _ = ((U : Matrix (Fin n) (Fin n) ℝ) *
            (Matrix.diagonal e + t • (1 : Matrix (Fin n) (Fin n) ℝ))) *
            (star U : Matrix (Fin n) (Fin n) ℝ) := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i ↦ e i + t)) *
            (star U : Matrix (Fin n) (Fin n) ℝ) := by
          congr 2
          ext i j
          by_cases hij : i = j <;> simp [hij]
  have hdet_eq :
      (H + t • (1 : Matrix (Fin n) (Fin n) ℝ)).det = ∏ i : Fin n, (e i + t) := by
    rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      hU, Matrix.det_one, one_mul, Matrix.det_diagonal]
  have hprod_split :
      (∏ i : Fin n, (e i + t)) =
        (∏ i ∈ S0, (e i + t)) * (∏ i ∈ S1, (e i + t)) := by
    simpa [S0, S1] using (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin n ↦ e i = 0) (fun i : Fin n ↦ e i + t)).symm
  have hS0_prod : ∏ i ∈ S0, (e i + t) = t ^ k := by
    calc ∏ i ∈ S0, (e i + t) = ∏ _i ∈ S0, t := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2, zero_add]
      _ = t ^ S0.card := Finset.prod_const t
      _ = t ^ k := by rw [hS0_card]
  have hS1_ge : C2 ≤ ∏ i ∈ S1, (e i + t) :=
    Finset.prod_le_prod₀ (fun i _ ↦ he_nn i) fun i _ ↦ by linarith
  rw [hdet_eq, hprod_split, hS0_prod]
  have hpow_nn : 0 ≤ t ^ k := pow_nonneg (le_of_lt ht) k
  calc C2 * t ^ k = t ^ k * C2 := mul_comm C2 _
    _ ≤ t ^ k * ∏ i ∈ S1, (e i + t) := mul_le_mul_of_nonneg_left hS1_ge hpow_nn

/-- Diagonal limit `regDetNum J t / regDetDen J t → |J.det|` as `t → 0⁺` for ALL real `n × n`
matrices `J`, including singular matrices `J.det = 0`. -/
theorem tendsto_regDetNum_div_regDetDen_diag {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun t : ℝ ↦ regDetNum J t / (regDetDen J t : ℂ))
      (𝓝[>] 0) (𝓝 ((|J.det| : ℝ) : ℂ)) := by
  by_cases hJ : J.det ≠ 0
  · have hdiag : Tendsto (fun t : ℝ ↦ (t, t)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝[>] 0) :=
      tendsto_id.prodMk tendsto_id
    simpa [Function.comp_def] using (tendsto_regDetNum_div_regDetDen J hJ).comp hdiag
  · have hJ0 : J.det = 0 := not_ne_iff.mp hJ
    rw [hJ0, abs_zero, Complex.ofReal_zero]
    set m : ℕ := (J.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity 0
    obtain ⟨hm_pos, C1, hC1_nn, hnum_le⟩ := norm_det_sq_add_smul_le J hJ0
    set k : ℕ := Module.finrank ℝ (LinearMap.ker J.mulVecLin)
    obtain ⟨C2, hC2_pos, hden_ge⟩ := det_gram_add_smul_ge_pow_ker J
    have hkm : k ≤ m := by
      have h1 := ker_finrank_real_le_complex J
      have h2 := LinearMap.finrank_eigenspace_le (J.map (algebraMap ℝ ℂ)).mulVecLin 0
      rw [Module.End.eigenspace_zero, Matrix.charpoly_mulVecLin] at h2
      exact h1.trans h2
    have hk_pos : 1 ≤ k := by
      obtain ⟨v, hv0, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hJ0
      have hv_mem : v ∈ LinearMap.ker J.mulVecLin := LinearMap.mem_ker.mpr hv_mul
      have hli : LinearIndependent ℝ (fun _ : Fin 1 ↦
          (⟨v, hv_mem⟩ : LinearMap.ker J.mulVecLin)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        fin_cases i
        have hval := congrArg Subtype.val hc
        simp only [Fin.sum_univ_one, SetLike.val_smul, ZeroMemClass.coe_zero] at hval
        exact (smul_eq_zero.mp hval).resolve_right hv0
      have hcard := hli.fintype_card_le_finrank
      rwa [Fintype.card_fin] at hcard
    have hexp : 1 ≤ 2 * m - k := by omega
    have hlim : Tendsto (fun t : ℝ ↦ (C1 / Real.sqrt C2) * Real.sqrt (t ^ (2 * m - k)))
        (𝓝[>] 0) (𝓝 0) := by
      have hpow0 : Tendsto (fun t : ℝ ↦ t ^ (2 * m - k)) (𝓝[>] 0) (𝓝 0) := by
        have ht :
            Tendsto (fun t : ℝ ↦ t ^ (2 * m - k)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (2 * m - k))) :=
          (continuous_pow _).continuousAt.tendsto
        rw [zero_pow (by omega)] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      have hsq : Tendsto (fun t : ℝ ↦ Real.sqrt (t ^ (2 * m - k))) (𝓝[>] 0) (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp hpow0
      simpa using tendsto_const_nhds.mul hsq
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht1 : t ≤ 1 := le_of_lt ht.2
    have hnum_t := hnum_le t ht0 ht1
    have hden_t := hden_ge t ht.1
    have hC2tk_pos : 0 < C2 * t ^ k := mul_pos hC2_pos (pow_pos ht.1 k)
    have hsqrt_den : Real.sqrt (C2 * t ^ k) ≤ regDetDen J t :=
      Real.sqrt_le_sqrt hden_t
    have hsqrt_den_pos : 0 < Real.sqrt (C2 * t ^ k) := Real.sqrt_pos.mpr hC2tk_pos
    have hnorm_div : ‖regDetNum J t / (regDetDen J t : ℂ)‖ =
        ‖regDetNum J t‖ / regDetDen J t := by
      rw [norm_div, Complex.norm_real, regDetDen_def,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [hnorm_div]
    calc ‖regDetNum J t‖ / regDetDen J t
        ≤ (C1 * t ^ m) / Real.sqrt (C2 * t ^ k) :=
          div_le_div₀ (mul_nonneg hC1_nn (pow_nonneg ht0 m)) hnum_t hsqrt_den_pos hsqrt_den
      _ = (C1 / Real.sqrt C2) * Real.sqrt (t ^ (2 * m - k)) := by
          have hsplit_C2 : Real.sqrt (C2 * t ^ k) = Real.sqrt C2 * Real.sqrt (t ^ k) :=
            Real.sqrt_mul (le_of_lt hC2_pos) _
          have htm_sqrt : t ^ m = Real.sqrt (t ^ (2 * m)) := by
            rw [mul_comm 2 m, pow_mul, Real.sqrt_sq (pow_nonneg ht0 m)]
          have htk_pos : 0 < t ^ k := pow_pos ht.1 k
          have hpow_split : t ^ (2 * m) = t ^ (2 * m - k) * t ^ k := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have hsqrt_2m : Real.sqrt (t ^ (2 * m)) =
              Real.sqrt (t ^ (2 * m - k)) * Real.sqrt (t ^ k) := by
            rw [hpow_split, Real.sqrt_mul (pow_nonneg ht0 _)]
          rw [hsplit_C2, htm_sqrt, hsqrt_2m]
          have hsC2 : Real.sqrt C2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hC2_pos)
          have hstk : Real.sqrt (t ^ k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr htk_pos)
          field_simp [hsC2, hstk]

end Papers.arxiv_2510_20398
