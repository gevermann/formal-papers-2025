module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik J. Gustafson, Henry Lamm, Diyi Liu,
   Edison M. Murairi, Shuchen Zhu, "Synthesis of Single Qutrit Circuits from Clifford+R",
   arXiv:2503.20203, https://arxiv.org/abs/2503.20203, DOI: https://doi.org/10.1103/98q1-3yv8.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20203.ExhaustiveSearch
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Householder Reflection Search and 4D Hyperspherical Cap Volume (`arXiv:2503.20203`, Section 4)

This module formalizes Section 4 of E. J. Gustafson, H. Lamm, D. Liu, E. M. Murairi, and S. Zhu,
*Synthesis of Single Qutrit Circuits from Clifford+R* (`arXiv:2503.20203`, `main.tex:425-566`):

- Householder reflection properties (`R_uᴴ = R_u`, `R_u² = I`, `det R_u = -1`) and the exact
  factorization `R^Z_{(0,1)}(θ) = X_{(0,1)} R_{u(θ)}` (`eq:houseuvec`, `main.tex:429-439`).
- Exact Frobenius distance `‖R_u - R_v‖_F² = 8 (1 - |uᴴ v|²)`, Euclidean distance identity
  `‖u - v‖² = 2 (1 - Re(uᴴ v))`, and the sharp Householder error bound
  `‖R_u - R_v‖_F ≤ 2 √2 ‖u - v‖ δ(u, v)` (`eq:householder-error-bound`, `main.tex:444-462`).
- The 4D Eisenstein lattice `ℒ₂ = { B₂ x | x ∈ ℤ⁴ }` (`covolume = 3/4`), the 4D hyperspherical
  cap formulation `𝒟(u, f, ε)`, and soundness of Algorithm 2 (`alg:approximation-algorithm`,
  `main.tex:465-544`), including `V ∈ (C + R)₃` and `sde(V) ≤ 2f`.
- Exact 4D Lebesgue volume of `searchCap4D u f ε` for every unit vector `u ∈ ℝ⁴` via Fubini
  slicing and orthogonal reflection invariance, proving Eqs. (`eq:vol-4dim-cap1`,
  `eq:vol-4dim-cap2`, `main.tex:550-555`), the exact small-`ε` expansion `(4π/15) r₂⁴ ε⁵ +
  O(r₂⁴ ε⁷)` with refutation of the `16√2 π / 15` leading coefficient in `main.tex:556`, and the
  complexity sum and `c₂ ≥ 5/2` lower bound (`eq:house-complexity`, `main.tex:563-565`).
-/

public section

namespace Papers.arxiv_2503_20203

open scoped Matrix QuadraticAlgebra

/-! ### 1. Householder Reflections and Factorization of `R^Z_{(0,1)}(θ)` (`main.tex:428-439`) -/

/-- Every Householder matrix `R_u = I - 2 u uᴴ` is Hermitian (`main.tex:429`). -/
theorem householderMatrix_isHermitian (u : Fin 3 → ℂ) :
    (householderMatrix u)ᴴ = householderMatrix u := by
  ext i j
  simp [Matrix.conjTranspose_apply, householderMatrix_apply, mul_comm, mul_assoc, eq_comm]

/-- For any unit vector `u ∈ ℂ³`, `R_u` is involutive: `R_u * R_u = 1` (`main.tex:429`). -/
theorem householderMatrix_sq_eq_one {u : Fin 3 → ℂ} (hu : ∑ i : Fin 3, star (u i) * u i = 1) :
    householderMatrix u * householderMatrix u = 1 := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp (householderMatrix_mem_unitaryGroup hu)
  rwa [Matrix.star_eq_conjTranspose, householderMatrix_isHermitian] at hU

/-- For any unit vector `u ∈ ℂ³`, `det (R_u) = -1` (`main.tex:429`). -/
theorem householderMatrix_det {u : Fin 3 → ℂ} (hu : ∑ i : Fin 3, star (u i) * u i = 1) :
    (householderMatrix u).det = -1 := by
  have hpoly : (householderMatrix u).det = 1 - 2 * ∑ i : Fin 3, star (u i) * u i := by
    rw [Matrix.det_fin_three, Fin.sum_univ_three]
    simp only [householderMatrix_apply, ↓reduceIte, Fin.reduceEq]
    ring
  rw [hpoly, hu]
  norm_num

/-- `householderTargetVec θ = (1/√2)(e^{iθ/2}, -1, 0)^T` is a unit vector (`eq:houseuvec`,
`main.tex:438`). -/
theorem householderTargetVec_unit (θ : ℝ) :
    ∑ i : Fin 3, star (householderTargetVec θ i) * householderTargetVec θ i = 1 := by
  rw [Fin.sum_univ_three]
  simp only [householderTargetVec_zero, householderTargetVec_one, householderTargetVec_two,
    star_zero, mul_zero, add_zero]
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hexp_unit : star (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hstar_s2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  simp only [star_div₀, star_neg, star_one, hstar_s2, div_mul_div_comm, hexp_unit]
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by rw [← sq, hsqrt2_sq]
  rw [h2]
  norm_num

/-- Exact factorization `R^Z_{(0,1)}(θ) = X_{(0,1)} R_{u(θ)}` (`eq:houseuvec`,
`main.tex:435-439`). -/
theorem qutritRZ01_eq_X01_mul_householder (θ : ℝ) :
    qutritRZ01 θ = qutritX01 * householderMatrix (householderTargetVec θ) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [qutritRZ01_apply, qutritX01_apply, householderMatrix_apply,
    householderTargetVec_zero, householderTargetVec_one, householderTargetVec_two]
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hstar_s2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hstar_exp : star (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; ring
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      householderTargetVec_zero, householderTargetVec_one, householderTargetVec_two,
      and_self, and_false, false_and, or_false, or_true, zero_mul, one_mul, add_zero,
      zero_add, mul_zero, sub_zero, star_zero, star_div₀, star_neg, star_one, hstar_s2,
      hstar_exp] <;>
    field_simp [hsqrt2_ne] <;>
    rw [hsqrt2_sq] <;>
    ring_nf;
    rw [← Complex.exp_add]; simp

/-! ### 2. Frobenius Distance Between Householder Reflections (`main.tex:442-463`) -/

/-- Exact squared Frobenius distance between two Householder reflections
`‖R_u - R_v‖_F² = 8 (1 - |uᴴ v|²)` (`main.tex:444`). -/
theorem frobeniusNorm_householder_sub_sq {u v : Fin 3 → ℂ}
    (hu : ∑ i : Fin 3, star (u i) * u i = 1) (hv : ∑ i : Fin 3, star (v i) * v i = 1) :
    frobeniusNorm (householderMatrix u - householderMatrix v) ^ 2 =
      8 * (1 - ‖∑ i : Fin 3, star (u i) * v i‖ ^ 2) := by
  rw [frobeniusNorm_sq_eq_trace_re]
  have hH_sub : (householderMatrix u - householderMatrix v)ᴴ =
      householderMatrix u - householderMatrix v := by
    rw [Matrix.conjTranspose_sub, householderMatrix_isHermitian, householderMatrix_isHermitian]
  rw [hH_sub, sub_mul, mul_sub, mul_sub, householderMatrix_sq_eq_one hu,
    householderMatrix_sq_eq_one hv]
  have htr_prod : ∀ a b : Fin 3 → ℂ,
      (∑ i : Fin 3, star (a i) * a i = 1) →
      (∑ i : Fin 3, star (b i) * b i = 1) →
      (householderMatrix a * householderMatrix b).trace =
        -1 + 4 * (∑ i : Fin 3, star (a i) * b i) * (∑ j : Fin 3, star (b j) * a j) := by
    intro a b ha hb
    simp only [Matrix.trace, Matrix.diag_apply]
    have hdiag : ∀ i : Fin 3, (householderMatrix a * householderMatrix b) i i =
        1 - 2 * (star (a i) * a i) - 2 * (star (b i) * b i) +
          4 * (star (b i) * a i) * (∑ k : Fin 3, star (a k) * b k) := by
      intro i
      rw [Matrix.mul_apply]
      simp only [householderMatrix_apply]
      have hexp : ∀ k : Fin 3,
          ((if i = k then (1 : ℂ) else 0) - 2 * a i * star (a k)) *
          ((if k = i then (1 : ℂ) else 0) - 2 * b k * star (b i)) =
          (if i = k then (1 : ℂ) else 0) -
          (if k = i then 2 * (star (a i) * a i) else 0) -
          (if i = k then 2 * (star (b i) * b i) else 0) +
          4 * (star (b i) * a i) * (star (a k) * b k) := by
        intro k
        by_cases hik : i = k
        · subst hik; simp; ring
        · have hki : k ≠ i := Ne.symm hik
          simp [hik, hki]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have s1 : ∑ k : Fin 3, (if i = k then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      have s2 : ∑ k : Fin 3, (if k = i then 2 * (star (a i) * a i) else 0) =
          2 * (star (a i) * a i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      have s3 : ∑ k : Fin 3, (if i = k then 2 * (star (b i) * b i) else 0) =
          2 * (star (b i) * b i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [s1, s2, s3]
    calc ∑ i : Fin 3, (householderMatrix a * householderMatrix b) i i
        = ∑ i : Fin 3, (1 - 2 * (star (a i) * a i) - 2 * (star (b i) * b i) +
            4 * (star (b i) * a i) * (∑ k : Fin 3, star (a k) * b k)) :=
          Finset.sum_congr rfl fun i _ ↦ hdiag i
      _ = (∑ _i : Fin 3, (1 : ℂ)) - 2 * (∑ i : Fin 3, star (a i) * a i) -
          2 * (∑ i : Fin 3, star (b i) * b i) +
          4 * (∑ k : Fin 3, star (a k) * b k) * (∑ i : Fin 3, star (b i) * a i) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = -1 + 4 * (∑ k : Fin 3, star (a k) * b k) * (∑ i : Fin 3, star (b i) * a i) := by
          rw [ha, hb]; simp; ring
  have htr_one : (1 : Matrix (Fin 3) (Fin 3) ℂ).trace = 3 := by
    rw [Matrix.trace_one]; norm_num
  have hlin : ((1 : Matrix (Fin 3) (Fin 3) ℂ) - householderMatrix u * householderMatrix v -
      (householderMatrix v * householderMatrix u - 1)).trace =
      (1 : Matrix (Fin 3) (Fin 3) ℂ).trace - (householderMatrix u * householderMatrix v).trace -
      ((householderMatrix v * householderMatrix u).trace -
        (1 : Matrix (Fin 3) (Fin 3) ℂ).trace) := by
    simp only [Matrix.trace_sub]
  rw [hlin, htr_one, htr_prod u v hu hv, htr_prod v u hv hu]
  set ip : ℂ := ∑ i : Fin 3, star (u i) * v i
  have hstar_ip : (∑ i : Fin 3, star (v i) * u i) = star ip := by
    simp only [ip, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hstar_ip]
  have hmul : ip * star ip = ((‖ip‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm]
  have hval : (3 : ℂ) - (-1 + 4 * ip * star ip) - (-1 + 4 * star ip * ip - 3) =
      8 * (1 - ip * star ip) := by ring
  rw [hval, hmul]
  norm_cast

/-- Exact squared Euclidean distance identity for unit vectors in `ℂ³`:
`‖u - v‖² = 2 (1 - Re(uᴴ v))` (`main.tex:448`). -/
theorem unit_vec_sub_norm_sq {u v : Fin 3 → ℂ}
    (hu : ∑ i : Fin 3, star (u i) * u i = 1) (hv : ∑ i : Fin 3, star (v i) * v i = 1) :
    ∑ i : Fin 3, ‖u i - v i‖ ^ 2 = 2 * (1 - (∑ i : Fin 3, star (u i) * v i).re) := by
  have hu_norm : ∑ i : Fin 3, ‖u i‖ ^ 2 = 1 := by
    have := congrArg Complex.re hu
    rw [Complex.re_sum, Complex.one_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hv_norm : ∑ i : Fin 3, ‖v i‖ ^ 2 = 1 := by
    have := congrArg Complex.re hv
    rw [Complex.re_sum, Complex.one_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hterm : ∀ i : Fin 3,
      ‖u i - v i‖ ^ 2 = ‖u i‖ ^ 2 + ‖v i‖ ^ 2 - 2 * (star (u i) * v i).re := by
    intro i
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm]
    have hre : (u i * starRingEnd ℂ (v i)).re = (star (u i) * v i).re := by
      have := Complex.conj_re (u i * starRingEnd ℂ (v i))
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at this
      rw [Complex.star_def]
      exact this.symm
    rw [hre]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hu_norm, hv_norm, Complex.re_sum]
  ring

/-- The Householder contraction factor `δ(u, v) = √(1 - ‖u - v‖² / 4)` (`main.tex:457`). -/
noncomputable def householderDelta (u v : Fin 3 → ℂ) : ℝ :=
  Real.sqrt (1 - (∑ i : Fin 3, ‖u i - v i‖ ^ 2) / 4)

/-- Definitional expansion of `householderDelta`. -/
theorem householderDelta_eq (u v : Fin 3 → ℂ) :
    householderDelta u v = Real.sqrt (1 - (∑ i : Fin 3, ‖u i - v i‖ ^ 2) / 4) := by rfl

/-- `δ(u, v) ≤ 1` for all `u, v ∈ ℂ³` (`main.tex:457`). -/
theorem householderDelta_le_one (u v : Fin 3 → ℂ) : householderDelta u v ≤ 1 := by
  rw [householderDelta_eq]
  have hnonneg : 0 ≤ ∑ i : Fin 3, ‖u i - v i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  calc Real.sqrt (1 - (∑ i : Fin 3, ‖u i - v i‖ ^ 2) / 4)
      ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
    _ = 1 := Real.sqrt_one

/-- **Sharp Householder Error Bound (`eq:householder-error-bound`, `main.tex:453-458`)**:
for any unit vectors `u, v ∈ ℂ³`,
`‖R_u - R_v‖_F ≤ 2 √2 ‖u - v‖ δ(u, v) ≤ 2 √2 ‖u - v‖`. -/
theorem frobeniusNorm_householder_sub_le {u v : Fin 3 → ℂ}
    (hu : ∑ i : Fin 3, star (u i) * u i = 1) (hv : ∑ i : Fin 3, star (v i) * v i = 1) :
    frobeniusNorm (householderMatrix u - householderMatrix v) ≤
      2 * Real.sqrt 2 * Real.sqrt (∑ i : Fin 3, ‖u i - v i‖ ^ 2) * householderDelta u v := by
  set d2 : ℝ := ∑ i : Fin 3, ‖u i - v i‖ ^ 2
  set ip : ℂ := ∑ i : Fin 3, star (u i) * v i
  have hd2_nn : 0 ≤ d2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hd2_eq : d2 = 2 * (1 - ip.re) := unit_vec_sub_norm_sq hu hv
  have hre_sq_le : ip.re ^ 2 ≤ ‖ip‖ ^ 2 := by
    have := Complex.abs_re_le_norm ip
    nlinarith [abs_nonneg ip.re, sq_abs ip.re, norm_nonneg ip]
  have hnorm_sq : frobeniusNorm (householderMatrix u - householderMatrix v) ^ 2 =
      8 * (1 - ‖ip‖ ^ 2) := frobeniusNorm_householder_sub_sq hu hv
  have h1_sub_d2 : 0 ≤ 1 - d2 / 4 := by
    have hip_le : ‖ip‖ ^ 2 ≤ 1 := by
      have hnn := sq_nonneg (frobeniusNorm (householderMatrix u - householderMatrix v))
      linarith
    have : ip.re ^ 2 ≤ 1 := le_trans hre_sq_le hip_le
    nlinarith
  have hrhs_nn : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt d2 * householderDelta u v := by
    rw [householderDelta_eq]; positivity
  have hsq_le : frobeniusNorm (householderMatrix u - householderMatrix v) ^ 2 ≤
      (2 * Real.sqrt 2 * Real.sqrt d2 * householderDelta u v) ^ 2 := by
    rw [hnorm_sq, householderDelta_eq]
    have hsq : (2 * Real.sqrt 2 * Real.sqrt d2 * Real.sqrt (1 - d2 / 4)) ^ 2 =
        8 * d2 * (1 - d2 / 4) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hd2_nn,
        Real.sq_sqrt h1_sub_d2]
      ring
    rw [hsq]
    have hident : 8 * d2 * (1 - d2 / 4) = 8 * (1 - ip.re ^ 2) := by
      rw [hd2_eq]; ring
    rw [hident]
    linarith
  nlinarith [frobeniusNorm_nonneg (householderMatrix u - householderMatrix v), hrhs_nn]

/-- Sufficient vector-accuracy threshold for approximating `R^Z_{(0,1)}(θ)` by `X_{(0,1)} R_v`
(`main.tex:461`): if `‖u(θ) - v‖ ≤ ε / (2 √2)`, then
`‖R^Z_{(0,1)}(θ) - X_{(0,1)} R_v‖_F ≤ ε`. -/
theorem frobeniusNorm_qutritRZ01_sub_X01_mul_householder_le {θ ε : ℝ} {v : Fin 3 → ℂ}
    (hv : ∑ i : Fin 3, star (v i) * v i = 1)
    (hdist : Real.sqrt (∑ i : Fin 3, ‖householderTargetVec θ i - v i‖ ^ 2) ≤
      ε / (2 * Real.sqrt 2)) :
    frobeniusNorm (qutritRZ01 θ - qutritX01 * householderMatrix v) ≤ ε := by
  rw [qutritRZ01_eq_X01_mul_householder θ, ← mul_sub,
    frobeniusNorm_mul_left_unitary qutritX01_mem_unitaryGroup]
  have h1 := frobeniusNorm_householder_sub_le (householderTargetVec_unit θ) hv
  have h2 := householderDelta_le_one (householderTargetVec θ) v
  have h3 : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt (∑ i : Fin 3, ‖householderTargetVec θ i - v i‖ ^ 2) :=
    by positivity
  have h4 : 2 * Real.sqrt 2 * Real.sqrt (∑ i : Fin 3, ‖householderTargetVec θ i - v i‖ ^ 2) *
      householderDelta (householderTargetVec θ) v ≤
      2 * Real.sqrt 2 * Real.sqrt (∑ i : Fin 3, ‖householderTargetVec θ i - v i‖ ^ 2) := by
    nlinarith
  have h5 : 2 * Real.sqrt 2 *
      Real.sqrt (∑ i : Fin 3, ‖householderTargetVec θ i - v i‖ ^ 2) ≤ ε := by
    have hpos : 0 < 2 * Real.sqrt 2 := by positivity
    have := mul_le_mul_of_nonneg_left hdist (le_of_lt hpos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hpos)] at this
  linarith

/-! ### 3. 4D Eisenstein Lattice `ℒ₂`, Cap `𝒟(u, f, ε)`, and Algorithm 2 (`main.tex:465-544`) -/

/-- `householderTargetVecR4 θ = (1/√2)(cos(θ/2), sin(θ/2), -1, 0)^T` is a unit vector in `ℝ⁴`
(`main.tex:510`). -/
theorem householderTargetVecR4_unit (θ : ℝ) :
    ∑ i : Fin 4, (householderTargetVecR4 θ i) ^ 2 = 1 := by
  rw [Fin.sum_univ_four]
  simp only [householderTargetVecR4_zero, householderTargetVecR4_one, householderTargetVecR4_two,
    householderTargetVecR4_three, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
  linarith

/-- Conditional entry formula for `B₂` that simplifies directly on `Fin 4` numerals. -/
private lemma eisBasisB2_eq_if (i j : Fin 4) :
    eisBasisB2 i j =
      if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 1
      else if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then -(1 / 2)
      else if (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 3) then Real.sqrt 3 / 2
      else 0 := by
  fin_cases i <;> fin_cases j <;> (rw [eisBasisB2_apply]; rfl)

/-- `eisPairToR4 v₁ v₂` equals `B₂ · (v₁.re, v₁.im, v₂.re, v₂.im)^T` (`main.tex:481-486`). -/
theorem eisPairToR4_eq_mulVec (v₁ v₂ : EisensteinInt) (i : Fin 4) :
    eisPairToR4 v₁ v₂ i =
      (eisBasisB2 *ᵥ ![((v₁.re : ℤ) : ℝ), ((v₁.im : ℤ) : ℝ),
        ((v₂.re : ℤ) : ℝ), ((v₂.im : ℤ) : ℝ)]) i := by
  fin_cases i <;>
    simp [-eisBasisB2_apply, eisBasisB2_eq_if, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

/-- The 4D lattice `ℒ₂ = { B₂ x | x ∈ ℤ⁴ }` equals the image of `eisPairToR4`
(`eq:lattice-vector`, `main.tex:484`). -/
theorem mem_eisLatticeL2_iff (y : EuclideanSpace ℝ (Fin 4)) :
    y ∈ eisLatticeL2 ↔ ∃ v₁ v₂ : EisensteinInt, y = eisPairToR4 v₁ v₂ := by
  constructor
  · intro hy
    rw [eisLatticeL2_eq] at hy
    induction hy using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨j, rfl⟩
      fin_cases j
      · refine ⟨1, 0, ?_⟩; ext i; fin_cases i <;> simp [-eisBasisB2_apply, eisBasisB2_eq_if]
      · refine ⟨omegaEis, 0, ?_⟩; ext i; fin_cases i <;> simp [-eisBasisB2_apply, eisBasisB2_eq_if]
      · refine ⟨0, 1, ?_⟩; ext i; fin_cases i <;> simp [-eisBasisB2_apply, eisBasisB2_eq_if]
      · refine ⟨0, omegaEis, ?_⟩; ext i; fin_cases i <;> simp [-eisBasisB2_apply, eisBasisB2_eq_if]
    | zero =>
      refine ⟨0, 0, ?_⟩; ext i; fin_cases i <;> simp
    | add u v _ _ hu hv =>
      rcases hu with ⟨a₁, a₂, rfl⟩; rcases hv with ⟨b₁, b₂, rfl⟩
      refine ⟨a₁ + b₁, a₂ + b₂, ?_⟩; ext i; fin_cases i <;> simp <;> ring
    | smul c v _ hv =>
      rcases hv with ⟨a₁, a₂, rfl⟩
      refine ⟨c • a₁, c • a₂, ?_⟩; ext i; fin_cases i <;> simp <;> ring
  · rintro ⟨v₁, v₂, rfl⟩
    let b : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun j ↦
      WithLp.toLp 2 (fun i : Fin 4 ↦ eisBasisB2 i j)
    have hb : ∀ j : Fin 4, b j ∈ eisLatticeL2 := fun j ↦ by
      rw [eisLatticeL2_eq]; exact Submodule.subset_span ⟨j, rfl⟩
    have heq : eisPairToR4 v₁ v₂ =
        v₁.re • b 0 + v₁.im • b 1 + v₂.re • b 2 + v₂.im • b 3 := by
      ext i; fin_cases i <;> simp [b, -eisBasisB2_apply, eisBasisB2_eq_if] <;> ring
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (hb 0)) (Submodule.smul_mem _ _ (hb 1)))
        (Submodule.smul_mem _ _ (hb 2)))
      (Submodule.smul_mem _ _ (hb 3))

/-- Fundamental domain covolume of `ℒ₂`: `det(B₂) = √det(B₂ᵀ B₂) = 3 / 4` (`main.tex:486`). -/
theorem eisBasisB2_covolume :
    eisBasisB2.det = 3 / 4 ∧ Real.sqrt (eisBasisB2ᵀ * eisBasisB2).det = 3 / 4 := by
  have hdet : eisBasisB2.det = 3 / 4 := by
    rw [← Matrix.det_transpose, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.transpose_apply, eisBasisB2_eq_if, Fin.val_zero, Fin.reduceEq,
      and_self, and_false, false_and, or_false, ↓reduceIte, one_mul, pow_zero, Fin.succAbove_zero]
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, eisBasisB2_eq_if,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have hsucc2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
    simp only [hsucc2, Fin.reduceEq, and_self, and_false, false_and, or_false, or_true,
      ↓reduceIte, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    ring_nf
    linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  refine ⟨hdet, ?_⟩
  rw [Matrix.det_mul, Matrix.det_transpose, hdet, ← sq, Real.sqrt_sq (by norm_num)]

/-- Squared Euclidean norm in `ℝ⁴` equals the sum of squared complex moduli:
`‖eisPairToR4 v₁ v₂‖² = ‖v₁‖² + ‖v₂‖²` (`main.tex:491, 753`). -/
theorem eisPairToR4_norm_sq (v₁ v₂ : EisensteinInt) :
    ∑ i : Fin 4, (eisPairToR4 v₁ v₂ i) ^ 2 =
      ‖eisToComplex v₁‖ ^ 2 + ‖eisToComplex v₂‖ ^ 2 := by
  rw [Fin.sum_univ_four]
  simp only [eisPairToR4_zero, eisPairToR4_one, eisPairToR4_two, eisPairToR4_three]
  rw [norm_eisToComplex_sq, norm_eisToComplex_sq, eisenstein_norm_eq, eisenstein_norm_eq]
  push_cast
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination ((v₁.im : ℝ) ^ 2 / 4 + (v₂.im : ℝ) ^ 2 / 4) * hsq3

/-- Real inner product in `ℝ⁴` equals the real part of the complex inner product of the first two
components (`main.tex:469, 491`):
`⟨u(θ), eisPairToR4 v₁ v₂⟩_{ℝ⁴} = Re(u(θ)₀* v₁ + u(θ)₁* v₂)`. -/
theorem eisPairToR4_inner_householderTargetVecR4 (θ : ℝ) (v₁ v₂ : EisensteinInt) :
    ∑ i : Fin 4, householderTargetVecR4 θ i * eisPairToR4 v₁ v₂ i =
      (star (householderTargetVec θ 0) * eisToComplex v₁ +
        star (householderTargetVec θ 1) * eisToComplex v₂).re := by
  rw [Fin.sum_univ_four]
  simp only [householderTargetVecR4_zero, householderTargetVecR4_one, householderTargetVecR4_two,
    householderTargetVecR4_three, eisPairToR4_zero, eisPairToR4_one, eisPairToR4_two,
    eisPairToR4_three, zero_mul, add_zero, householderTargetVec_zero, householderTargetVec_one]
  have hstar_s2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hstar_exp : star (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; ring
  have harg : -((θ / 2 : ℝ) : ℂ) * Complex.I = ((-(θ / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [star_div₀, star_div₀, star_neg, star_one, hstar_s2, hstar_exp, harg,
    Complex.exp_ofReal_mul_I]
  simp only [div_mul_eq_mul_div, Complex.add_re, Complex.div_ofReal_re,
    Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    Real.cos_neg, Real.sin_neg, eisToComplex_re, eisToComplex_im, mul_zero, mul_one,
    add_zero, zero_add, sub_zero]
  ring

/-- Equivalence between the 4D hyperspherical cap membership
`eisPairToR4 (Γ(f) v₁) (Γ(f) v₂) ∈ 𝒟(u(θ), f, ε)` and the complex Householder approximation
and unitarity constraints (`main.tex:469-495`). -/
theorem mem_searchCap4D_iff_householder_approx (θ ε : ℝ) (f : ℕ) (v₁ v₂ : EisensteinInt) :
    eisPairToR4 (gammaFactor f * v₁) (gammaFactor f * v₂) ∈
        searchCap4D (householderTargetVecR4 θ) f ε ↔
      (star (householderTargetVec θ 0) * (eisToComplex v₁ / chiC ^ f) +
        star (householderTargetVec θ 1) * (eisToComplex v₂ / chiC ^ f)).re ≥ eta ε ∧
      ‖eisToComplex v₁ / chiC ^ f‖ ^ 2 + ‖eisToComplex v₂ / chiC ^ f‖ ^ 2 ≤ 1 := by
  rw [mem_searchCap4D_iff, eisPairToR4_inner_householderTargetVecR4, eisPairToR4_norm_sq]
  have hr2_pos : 0 < radiusR2 f := radiusR2_pos f
  have hcast3 : ((3 : ℂ) ^ ceilHalf f) = ((radiusR2 f : ℝ) : ℂ) := by
    rw [radiusR2_eq]; norm_cast
  have hinner : (star (householderTargetVec θ 0) * (eisToComplex v₁ / chiC ^ f) +
      star (householderTargetVec θ 1) * (eisToComplex v₂ / chiC ^ f)).re =
      (star (householderTargetVec θ 0) * eisToComplex (gammaFactor f * v₁) +
        star (householderTargetVec θ 1) * eisToComplex (gammaFactor f * v₂)).re /
        radiusR2 f := by
    rw [eisToComplex_div_chiC_pow_eq_gammaFactor, eisToComplex_div_chiC_pow_eq_gammaFactor,
      hcast3, ← mul_div_assoc, ← mul_div_assoc, ← add_div, Complex.div_ofReal_re]
  have hnorm : ‖eisToComplex v₁ / chiC ^ f‖ ^ 2 + ‖eisToComplex v₂ / chiC ^ f‖ ^ 2 =
      (‖eisToComplex (gammaFactor f * v₁)‖ ^ 2 + ‖eisToComplex (gammaFactor f * v₂)‖ ^ 2) /
        radiusR2 f ^ 2 := by
    rw [eisToComplex_div_chiC_pow_eq_gammaFactor, eisToComplex_div_chiC_pow_eq_gammaFactor,
      norm_div, norm_div, hcast3, Complex.norm_of_nonneg (le_of_lt hr2_pos), div_pow, div_pow,
      add_div]
  rw [hinner, hnorm, radiusR1_eq, ← radiusR2_eq, ge_iff_le, ge_iff_le, le_div_iff₀ hr2_pos,
    div_le_one (sq_pos_of_pos hr2_pos), mul_comm (eta ε)]

/-- Remark on Eq. (`eq:house_norm`, `main.tex:474`): for every Eisenstein integer `x ∈ ℛ₃`,
`‖x‖ ≤ ‖x‖²`, so the quadratic bound `‖v'₁‖² + ‖v'₂‖² ≤ r₂²` implies the printed inequality
`‖v'₁‖ + ‖v'₂‖² ≤ r₂²`. -/
theorem eisenstein_norm_le_norm_sq (x : EisensteinInt) :
    ‖eisToComplex x‖ ≤ ‖eisToComplex x‖ ^ 2 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : (1 : ℤ) ≤ x.norm := by
      have hge := eisenstein_norm_nonneg x
      have hne : x.norm ≠ 0 := fun h0 ↦ hx ((eisenstein_norm_eq_zero_iff x).mp h0)
      omega
    have hsq_ge : (1 : ℝ) ≤ ‖eisToComplex x‖ ^ 2 := by
      rw [norm_eisToComplex_sq]; exact_mod_cast hpos
    have hge1 : (1 : ℝ) ≤ ‖eisToComplex x‖ := by
      nlinarith [norm_nonneg (eisToComplex x)]
    nlinarith [norm_nonneg (eisToComplex x)]

/-- **Soundness of Algorithm 2 (`alg:approximation-algorithm`, `main.tex:504-544`)**:
any lattice candidate `y' ∈ ℒ₂ ∩ 𝒟(u(θ), f, ε')` divisible by `Γ(f)` whose norm equation
`|v₃|² = 3^f - |v₁|² - |v₂|²` has an Eisenstein solution `v₃` yields a Householder gate
`V = X_{(0,1)} R_v ∈ (C + R)₃` with `sde(V) ≤ 2f` and vector error `‖u(θ) - v‖ ≤ ε'`; in
particular, for `c = 1` (`ε' = ε / (2 √2)`), `‖R^Z_{(0,1)}(θ) - V‖_F ≤ ε` automatically. -/
theorem householder_search_sound {θ ε ε' : ℝ} {f : ℕ} {v₁ v₂ v₃ : EisensteinInt}
    (hε' : 0 ≤ ε')
    (hcap : eisPairToR4 (gammaFactor f * v₁) (gammaFactor f * v₂) ∈
      searchCap4D (householderTargetVecR4 θ) f ε')
    (hv3 : IsUnitEisensteinVec f v₁ v₂ v₃) :
    let v := eisensteinVecToComplex f v₁ v₂ v₃
    let V : Matrix.unitaryGroup (Fin 3) ℂ :=
      qutritX01Unitary * ⟨householderMatrix v,
        householderMatrix_mem_unitaryGroup (eisensteinVecToComplex_unit hv3)⟩
    V ∈ cliffordRGroup ∧
    V ∈ unitaryEisensteinLoc ∧
    matSde V.1 ≤ 2 * f ∧
    Real.sqrt (∑ i : Fin 3, ‖householderTargetVec θ i - v i‖ ^ 2) ≤ ε' ∧
    (0 ≤ ε → ε' ≤ ε / (2 * Real.sqrt 2) → frobeniusNorm (qutritRZ01 θ - V.1) ≤ ε) := by
  intro v V
  have hmem := householder_mem_unitaryEisensteinLoc_and_sde_le hv3
  have hv_unit := eisensteinVecToComplex_unit hv3
  have happrox := (mem_searchCap4D_iff_householder_approx θ ε' f v₁ v₂).mp hcap
  have hip : (∑ i : Fin 3, star (householderTargetVec θ i) * v i).re ≥ eta ε' := by
    rw [Fin.sum_univ_three]
    simp only [v, eisensteinVecToComplex_zero, eisensteinVecToComplex_one,
      eisensteinVecToComplex_two, householderTargetVec_two, star_zero, zero_mul, add_zero]
    exact happrox.1
  have hdist_sq : ∑ i : Fin 3, ‖householderTargetVec θ i - v i‖ ^ 2 ≤ ε' ^ 2 := by
    rw [unit_vec_sub_norm_sq (householderTargetVec_unit θ) hv_unit]
    rw [eta_eq] at hip
    linarith
  have hdist : Real.sqrt (∑ i : Fin 3, ‖householderTargetVec θ i - v i‖ ^ 2) ≤ ε' := by
    calc Real.sqrt (∑ i : Fin 3, ‖householderTargetVec θ i - v i‖ ^ 2)
        ≤ Real.sqrt (ε' ^ 2) := Real.sqrt_le_sqrt hdist_sq
      _ = ε' := Real.sqrt_sq hε'
  refine ⟨hmem.2.1, hmem.1, hmem.2.2, hdist, fun _ hε'_le ↦ ?_⟩
  simpa [V, v] using
    frobeniusNorm_qutritRZ01_sub_X01_mul_householder_le hv_unit (le_trans hdist hε'_le)

/-! ### 4. Exact 4D Hyperspherical Cap Volume and Asymptotics (`main.tex:546-565`) -/

/-- Exact value `Γ(5 / 2) = 3 √π / 4` (`main.tex:550`). -/
theorem gamma_five_halves : Real.Gamma (5 / 2 : ℝ) = 3 * Real.sqrt Real.pi / 4 := by
  have h52 : (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 := by norm_num
  have h32 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
  rw [h52, Real.Gamma_add_one (by norm_num), h32, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

/-- Constant simplification `π^(3/2) / Γ(5/2) = 4 π / 3` (`main.tex:550-555`). -/
theorem pi_rpow_three_halves_div_gamma_five_halves :
    Real.pi ^ (3 / 2 : ℝ) / Real.Gamma (5 / 2 : ℝ) = 4 * Real.pi / 3 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpow : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hpow, gamma_five_halves]
  have hsq_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi_pos)
  field_simp [hsq_ne]

/-- The 4D hyperspherical cap volume formula (`eq:vol-4dim-cap1`, `main.tex:550`):
`(π^(3/2) / Γ(5/2)) r₂⁴ ∫_0^φ sin⁴ θ dθ`, where `φ = arccos(1 - ε²/2)`. -/
noncomputable def hypersphericalCap4DVol (r₂ ε : ℝ) : ℝ :=
  let φ := Real.arccos (eta ε)
  (Real.pi ^ (3 / 2 : ℝ) / Real.Gamma (5 / 2 : ℝ)) * r₂ ^ 4 *
    ∫ θ in (0 : ℝ)..φ, Real.sin θ ^ 4

/-- Definitional expansion of `hypersphericalCap4DVol`. -/
theorem hypersphericalCap4DVol_eq (r₂ ε : ℝ) :
    hypersphericalCap4DVol r₂ ε =
      (Real.pi ^ (3 / 2 : ℝ) / Real.Gamma (5 / 2 : ℝ)) * r₂ ^ 4 *
        ∫ θ in (0 : ℝ)..(Real.arccos (eta ε)), Real.sin θ ^ 4 := by rfl

/-- Exact slice-integral equality: integrating the 3D ball cross-sectional volume
`(4/3) π (√(r₂² - t²))³` over `t ∈ [r₂ η(ε), r₂]` equals `hypersphericalCap4DVol r₂ ε`
(`eq:vol-4dim-cap1`, `main.tex:546-550`). -/
theorem integral_slice_4D_eq_hypersphericalCap4DVol {r₂ ε : ℝ} (hr₂ : 0 < r₂)
    (hε0 : 0 ≤ ε) (hε2 : ε ≤ Real.sqrt 2) :
    ∫ t in (r₂ * eta ε)..r₂, (4 / 3 : ℝ) * Real.pi * (Real.sqrt (r₂ ^ 2 - t ^ 2)) ^ 3 =
      hypersphericalCap4DVol r₂ ε := by
  set φ := Real.arccos (eta ε)
  have heta_lo : 0 ≤ eta ε := by
    rw [eta_eq]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have heta_hi : eta ε ≤ 1 := by rw [eta_eq]; nlinarith [sq_nonneg ε]
  have hcos_φ : Real.cos φ = eta ε := Real.cos_arccos (by linarith) heta_hi
  have hφ_nn : 0 ≤ φ := Real.arccos_nonneg _
  have hφ_le_pi : φ ≤ Real.pi := Real.arccos_le_pi _
  have hderiv : ∀ u ∈ Set.uIcc 0 φ,
      HasDerivAt (fun u ↦ r₂ * Real.cos u) (-r₂ * Real.sin u) u := fun u _ ↦ by
    simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos u).const_mul r₂
  have hcont : ContinuousOn (fun u ↦ -r₂ * Real.sin u) (Set.uIcc 0 φ) :=
    (Real.continuous_sin.const_mul (-r₂)).continuousOn
  have hfcont : ContinuousOn (fun t ↦ (4 / 3 : ℝ) * Real.pi * (Real.sqrt (r₂ ^ 2 - t ^ 2)) ^ 3)
      ((fun u ↦ r₂ * Real.cos u) '' Set.uIcc 0 φ) :=
    ((((continuous_const.sub (continuous_pow 2)).sqrt).pow 3).const_mul
      ((4 / 3 : ℝ) * Real.pi)).continuousOn
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := φ) hderiv hcont hfcont
  rw [Real.cos_zero, mul_one, hcos_φ] at hsub
  have hflip : ∫ t in (r₂ * eta ε)..r₂,
      (4 / 3 : ℝ) * Real.pi * (Real.sqrt (r₂ ^ 2 - t ^ 2)) ^ 3 =
      -(∫ t in r₂..(r₂ * eta ε),
        (4 / 3 : ℝ) * Real.pi * (Real.sqrt (r₂ ^ 2 - t ^ 2)) ^ 3) :=
    intervalIntegral.integral_symm _ _
  rw [hflip, ← hsub]
  dsimp only [Function.comp_apply]
  have hsimp : ∫ u in (0 : ℝ)..φ,
      ((4 / 3 : ℝ) * Real.pi * (Real.sqrt (r₂ ^ 2 - (r₂ * Real.cos u) ^ 2)) ^ 3) *
        (-r₂ * Real.sin u) =
      -((4 * Real.pi / 3) * r₂ ^ 4) * ∫ u in (0 : ℝ)..φ, Real.sin u ^ 4 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hφ_nn] at hu
    have hsin_nn : 0 ≤ Real.sin u :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (le_trans hu.2 hφ_le_pi)
    have hrad : r₂ ^ 2 - (r₂ * Real.cos u) ^ 2 = (r₂ * Real.sin u) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq u
      nlinarith
    rw [hrad, Real.sqrt_sq (mul_nonneg (le_of_lt hr₂) hsin_nn)]
    ring
  rw [hsimp, neg_mul, neg_neg, hypersphericalCap4DVol_eq,
    pi_rpow_three_halves_div_gamma_five_halves]

/-- Householder linear isometry in `ℝ⁴` reflecting along `u - e`. -/
private noncomputable def householderIsoR4 (e u : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := by
  classical
  by_cases h : u = e
  · exact LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4))
  · let w : EuclideanSpace ℝ (Fin 4) := u - e
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr h
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let f : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      LinearMap.id - (2 / ‖w‖ ^ 2) • ((innerSL ℝ w).smulRight w).toLinearMap
    have hf_app : ∀ x, f x = x - (2 * inner ℝ w x / ‖w‖ ^ 2) • w := by
      intro x
      simp only [f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      rw [smul_smul]
      congr 2; ring
    have hnorm : ∀ x, ‖f x‖ = ‖x‖ := by
      intro x
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hf_app, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm x w]
        have hw_ne0 : ‖w‖ ^ 2 ≠ 0 := ne_of_gt hw_sq_pos
        field_simp [hw_ne0]
        ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    have hinv : ∀ x, f (f x) = x := by
      intro x
      rw [hf_app, hf_app, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hw_ne0 : ‖w‖ ^ 2 ≠ 0 := ne_of_gt hw_sq_pos
      have hcoef : 2 * (inner ℝ w x - 2 * inner ℝ w x / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * inner ℝ w x / ‖w‖ ^ 2) := by
        field_simp [hw_ne0]; ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    exact { LinearEquiv.ofInvolutive f hinv with norm_map' := hnorm }

/-- The orthogonal reflection `householderIsoR4` maps unit vector `e` to unit vector `u`. -/
private lemma householderIsoR4_apply_e {e u : EuclideanSpace ℝ (Fin 4)}
    (he : ‖e‖ = 1) (hu : ‖u‖ = 1) : householderIsoR4 e u e = u := by
  classical
  unfold householderIsoR4
  split_ifs with h
  · simp [h]
  · change e - (2 / ‖u - e‖ ^ 2) • (inner ℝ (u - e) e • (u - e)) = u
    have hw_ne : u - e ≠ 0 := sub_ne_zero.mpr h
    have hw_sq_ne : ‖u - e‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))
    have hnorm_sq : ‖u - e‖ ^ 2 = 2 - 2 * inner ℝ u e := by
      rw [norm_sub_sq_real, hu, he]; ring
    have hinner : inner ℝ (u - e) e = -(‖u - e‖ ^ 2 / 2) := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, he, hnorm_sq]; ring
    rw [smul_smul, hinner]
    have hcoef : 2 / ‖u - e‖ ^ 2 * -(‖u - e‖ ^ 2 / 2) = -1 := by
      field_simp [hw_sq_ne]
    rw [hcoef, neg_one_smul, sub_neg_eq_add, add_sub_cancel]

/-- **Exact 4D Lebesgue Volume of the Hyperspherical Cap `𝒟(u, f, ε)` (`eq:vol-4dim-cap1`,
`main.tex:546-552`)**: for every unit vector `u ∈ ℝ⁴`, every `f : ℕ`, and `0 ≤ ε ≤ √2`, the
4-dimensional Lebesgue measure of `searchCap4D u f ε` equals
`ENNReal.ofReal (hypersphericalCap4DVol (radiusR2 f) ε)`. -/
theorem volume_searchCap4D_eq {u : EuclideanSpace ℝ (Fin 4)}
    (hu : ∑ i : Fin 4, (u i) ^ 2 = 1) (f : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε ≤ Real.sqrt 2) :
    MeasureTheory.volume (searchCap4D u f ε) =
      ENNReal.ofReal (hypersphericalCap4DVol (radiusR2 f) ε) := by
  let e₃ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun i : Fin 4 ↦ if i = 3 then 1 else 0)
  have he₃_norm : ‖e₃‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₃]
  have hu_norm : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have h : ∑ i : Fin 4, ‖u i‖ ^ 2 = 1 := by
      simpa only [Real.norm_eq_abs, sq_abs] using hu
    rw [h, Real.sqrt_one]
  -- Reduce arbitrary unit vector `u` to coordinate axis `e₃` by orthogonal isometry invariance.
  have hrot : MeasureTheory.volume (searchCap4D u f ε) =
      MeasureTheory.volume (searchCap4D e₃ f ε) := by
    let T := householderIsoR4 e₃ u
    have hTe : T e₃ = u := householderIsoR4_apply_e he₃_norm hu_norm
    have hpre : T ⁻¹' searchCap4D u f ε = searchCap4D e₃ f ε := by
      ext x
      simp only [Set.mem_preimage, mem_searchCap4D_iff]
      have hdot : ∀ a b : EuclideanSpace ℝ (Fin 4),
          ∑ i : Fin 4, a i * b i = inner ℝ a b := fun a b ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      have hsq : ∀ a : EuclideanSpace ℝ (Fin 4), ∑ i : Fin 4, (a i) ^ 2 = ‖a‖ ^ 2 := fun a ↦ by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hdot, hdot, hsq, hsq, ← hTe, T.inner_map_map, T.norm_map]
    rw [← hpre]
    exact (T.measurePreserving.measure_preimage_emb
      T.toHomeomorph.measurableEmbedding (searchCap4D u f ε)).symm
  rw [hrot]
  -- Compute the Lebesgue measure of `searchCap4D e₃ f ε` by Fubini/Tonelli slicing along `x 3`.
  set r₁ := radiusR1 f ε
  set r₂ := radiusR2 f
  have hr₂ : 0 < r₂ := radiusR2_pos f
  have hr1_eq : r₁ = r₂ * eta ε := by
    rw [show r₁ = radiusR1 f ε from rfl, show r₂ = radiusR2 f from rfl, radiusR1_eq, radiusR2_eq]
  have hr₁_nn : 0 ≤ r₁ := by
    rw [hr1_eq]
    have heta : 0 ≤ eta ε := by
      rw [eta_eq]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    exact mul_nonneg (le_of_lt hr₂) heta
  have hr₁_le : r₁ ≤ r₂ := by
    rw [hr1_eq]
    have heta : eta ε ≤ 1 := by rw [eta_eq]; nlinarith [sq_nonneg ε]
    nlinarith
  let eSplit : EuclideanSpace ℝ (Fin 4) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 3) :=
    ((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 3)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))
  have hmp : MeasureTheory.MeasurePreserving eSplit MeasureTheory.volume MeasureTheory.volume := by
    have mp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 4)
    have mp2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 3
    have mp3 : MeasureTheory.MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
        MeasureTheory.volume MeasureTheory.volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)).symm
    exact ((mp1.trans mp2).trans ((MeasureTheory.MeasurePreserving.id _).prod mp3))
  let S : Set (ℝ × EuclideanSpace ℝ (Fin 3)) :=
    {p | p.1 ≥ r₁ ∧ (p.1) ^ 2 + ‖p.2‖ ^ 2 ≤ r₂ ^ 2}
  have hS_meas : MeasurableSet S := by
    have m1 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin 3) | r₁ ≤ p.1} :=
      measurableSet_le measurable_const measurable_fst
    have m2 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin 3) | (p.1) ^ 2 + ‖p.2‖ ^ 2 ≤ r₂ ^ 2} :=
      measurableSet_le ((measurable_fst.pow_const 2).add (measurable_snd.norm.pow_const 2))
        measurable_const
    exact m1.inter m2
  have hpreS : eSplit ⁻¹' S = searchCap4D e₃ f ε := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, mem_searchCap4D_iff]
    have hdot : ∑ i : Fin 4, e₃ i * x i = x 3 := by
      rw [Fin.sum_univ_four]; simp [e₃]
    have hfst : (eSplit x).1 = x 3 := rfl
    have hc0 : (eSplit x).2 0 = x 0 := rfl
    have hc1 : (eSplit x).2 1 = x 1 := rfl
    have hc2 : (eSplit x).2 2 = x 2 := rfl
    have hsnd : ‖(eSplit x).2‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
        Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, hc0, hc1, hc2]
    rw [hdot, hfst, hsnd, Fin.sum_univ_four]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [← hpreS, hmp.measure_preimage_equiv S, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_apply hS_meas]
  have hfiber : ∀ t : ℝ, MeasureTheory.volume (Prod.mk t ⁻¹' S) =
      if t ∈ Set.Icc r₁ r₂ then
        ENNReal.ofReal ((4 / 3 : ℝ) * Real.pi * (Real.sqrt (r₂ ^ 2 - t ^ 2)) ^ 3)
      else 0 := by
    intro t
    split_ifs with ht
    · have hset : Prod.mk t ⁻¹' S =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (r₂ ^ 2 - t ^ 2)) := by
        ext v
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Metric.mem_closedBall, dist_zero_right]
        have hrad_nn : 0 ≤ r₂ ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
        constructor
        · rintro ⟨_, h2⟩
          have hv2 : ‖v‖ ^ 2 ≤ r₂ ^ 2 - t ^ 2 := by linarith
          calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
            _ ≤ Real.sqrt (r₂ ^ 2 - t ^ 2) := Real.sqrt_le_sqrt hv2
        · intro hv
          refine ⟨ht.1, ?_⟩
          have hv2 : ‖v‖ ^ 2 ≤ Real.sqrt (r₂ ^ 2 - t ^ 2) ^ 2 := by
            nlinarith [norm_nonneg v, Real.sqrt_nonneg (r₂ ^ 2 - t ^ 2)]
          rw [Real.sq_sqrt hrad_nn] at hv2
          linarith
      rw [hset, EuclideanSpace.volume_closedBall_fin_three]
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · have hempty : Prod.mk t ⁻¹' S = ∅ := by
        ext v
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        apply ht
        refine ⟨h1, ?_⟩
        nlinarith [sq_nonneg ‖v‖]
      rw [hempty, MeasureTheory.measure_empty]
  simp_rw [hfiber]
  have hind : (fun t : ℝ ↦ if t ∈ Set.Icc r₁ r₂ then
        ENNReal.ofReal ((4 / 3 : ℝ) * Real.pi * (Real.sqrt (r₂ ^ 2 - t ^ 2)) ^ 3) else 0) =
      Set.indicator (Set.Icc r₁ r₂)
        (fun t ↦ ENNReal.ofReal ((4 / 3 : ℝ) * Real.pi * (Real.sqrt (r₂ ^ 2 - t ^ 2)) ^ 3)) := by
    ext t; simp [Set.indicator]
  rw [hind, MeasureTheory.lintegral_indicator measurableSet_Icc,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
  · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr₁_le,
      hr1_eq]
    congr 1
    exact integral_slice_4D_eq_hypersphericalCap4DVol hr₂ hε0 hε2
  · have hcont : ContinuousOn
        (fun t : ℝ ↦ (4 / 3 : ℝ) * Real.pi * (Real.sqrt (r₂ ^ 2 - t ^ 2)) ^ 3) (Set.Icc r₁ r₂) :=
      ((((continuous_const.sub (continuous_pow 2)).sqrt).pow 3).const_mul
        ((4 / 3 : ℝ) * Real.pi)).continuousOn
    exact hcont.integrableOn_Icc
  · exact Filter.Eventually.of_forall fun t ↦ by positivity

/-- **Exact Closed Form for the 4D Hyperspherical Cap Volume (`eq:vol-4dim-cap2`, `main.tex:555`)**:
`vol(𝒟(u, f, ε)) = (π r₂⁴ / 24) (12 φ - 8 sin(2φ) + sin(4φ))`, where `φ = arccos(1 - ε²/2)`. -/
theorem hypersphericalCap4DVol_closed_form (r₂ ε : ℝ) :
    let φ := Real.arccos (eta ε)
    hypersphericalCap4DVol r₂ ε =
      (Real.pi * r₂ ^ 4 / 24) * (12 * φ - 8 * Real.sin (2 * φ) + Real.sin (4 * φ)) := by
  intro φ
  rw [hypersphericalCap4DVol_eq, pi_rpow_three_halves_div_gamma_five_halves]
  have hint2 : ∫ θ in (0 : ℝ)..φ, Real.sin θ ^ 2 = (φ - Real.sin φ * Real.cos φ) / 2 := by
    have h := integral_sin_pow (a := 0) (b := φ) (n := 0)
    simp only [Nat.zero_add, pow_zero, pow_one, Real.sin_zero, Real.cos_zero, zero_sub,
      Nat.cast_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
    linarith
  have hint4 : ∫ θ in (0 : ℝ)..φ, Real.sin θ ^ 4 =
      (12 * φ - 8 * Real.sin (2 * φ) + Real.sin (4 * φ)) / 32 := by
    have h := integral_sin_pow (a := 0) (b := φ) (n := 2)
    have h4 : (2 : ℕ) + 2 = 4 := rfl
    have h3 : (2 : ℕ) + 1 = 3 := rfl
    rw [h4, h3] at h
    simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_mul, zero_sub,
      Nat.cast_ofNat] at h
    rw [hint2] at h
    have hsin2 : Real.sin (2 * φ) = 2 * Real.sin φ * Real.cos φ := Real.sin_two_mul φ
    have hsin4 : Real.sin (4 * φ) =
        4 * Real.sin φ * Real.cos φ * (1 - 2 * Real.sin φ ^ 2) := by
      rw [show 4 * φ = 2 * (2 * φ) by ring, Real.sin_two_mul, hsin2, Real.cos_two_mul']
      linear_combination 4 * Real.sin φ * Real.cos φ * Real.sin_sq_add_cos_sq φ
    rw [hsin2, hsin4]
    linarith
  rw [hint4]
  ring

/-- Elementary lower bound `x - x³ / 6 ≤ sin x` for all `x ≥ 0`. -/
private lemma sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t ↦ Real.sin t - (t - t ^ 3 / 6))
      (Real.cos t - (1 - t ^ 2 / 2)) t := fun t ↦ by
    have d3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (t ^ 2 / 2) t := by
      simpa [show (3 : ℝ) * t ^ (3 - 1) / 6 = t ^ 2 / 2 by ring] using
        (hasDerivAt_pow 3 t).div_const (6 : ℝ)
    exact (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub d3)
  have hmono : MonotoneOn (fun t ↦ Real.sin t - (t - t ^ 3 / 6)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by rw [(hderiv t).deriv]; linarith [Real.one_sub_sq_div_two_le_cos (x := t)])
  have h0 := hmono (le_refl (0 : ℝ)) hx hx
  simp at h0
  linarith

/-- **Sharp Asymmetric Small-`ε` Expansion of the 4D Hyperspherical Cap Volume (`main.tex:556`,
repaired coefficient)**: for all `r₂ : ℝ` and `0 ≤ ε ≤ 1`,
`(4π/15) r₂⁴ ε⁵ - (8π/63) r₂⁴ ε⁷ ≤ vol(𝒟) ≤ (4π/15) r₂⁴ ε⁵ + (4π/15) r₂⁴ ε⁷`. -/
theorem hypersphericalCap4DVol_asymptotic_bounds {r₂ ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (4 * Real.pi / 15) * r₂ ^ 4 * ε ^ 5 - (8 * Real.pi / 63) * r₂ ^ 4 * ε ^ 7 ≤
      hypersphericalCap4DVol r₂ ε ∧
    hypersphericalCap4DVol r₂ ε ≤
      (4 * Real.pi / 15) * r₂ ^ 4 * ε ^ 5 + (4 * Real.pi / 15) * r₂ ^ 4 * ε ^ 7 := by
  set φ := Real.arccos (eta ε)
  have heta_lo : 1 / 2 ≤ eta ε := by rw [eta_eq]; nlinarith
  have heta_hi : eta ε ≤ 1 := by rw [eta_eq]; nlinarith [sq_nonneg ε]
  have hcos : Real.cos φ = eta ε := Real.cos_arccos (by linarith) heta_hi
  have hφ_nn : 0 ≤ φ := Real.arccos_nonneg _
  have hφ_le_pi3 : φ ≤ Real.pi / 3 := by
    rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 3) (by linarith [Real.pi_pos])]
    rw [Real.cos_pi_div_three]
    exact Real.arccos_le_arccos heta_lo
  have hhalf : Real.sin (φ / 2) = ε / 2 := by
    have hsin_sq : Real.sin (φ / 2) ^ 2 = (1 - Real.cos φ) / 2 := by
      have h2 := Real.cos_two_mul' (φ / 2)
      have hsc := Real.sin_sq_add_cos_sq (φ / 2)
      have h2f : 2 * (φ / 2) = φ := by ring
      rw [h2f] at h2
      linarith
    rw [hcos, eta_eq] at hsin_sq
    have hnn : 0 ≤ Real.sin (φ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    nlinarith
  have hφ_ge_ε : ε ≤ φ := by
    have := Real.sin_le (by linarith : (0 : ℝ) ≤ φ / 2)
    rw [hhalf] at this; linarith
  have hφ_le_eps : φ ≤ (7 / 6 : ℝ) * ε := by
    have hlb := sin_ge_sub_cube_div_six (by linarith : (0 : ℝ) ≤ φ / 2)
    rw [hhalf] at hlb
    have hφ2_lt : φ / 2 < 2 / 3 := by linarith [Real.pi_lt_four]
    have hsq_le : (φ / 2) ^ 2 ≤ 4 / 9 := by nlinarith
    have hcube : (φ / 2) ^ 3 / 6 ≤ (φ / 2) / 10 := by
      rw [show (φ / 2) ^ 3 = (φ / 2) * (φ / 2) ^ 2 by ring]; nlinarith
    nlinarith
  have hφ_tight : φ ≤ ε + ε ^ 3 / 10 := by
    have hlb := sin_ge_sub_cube_div_six (by linarith : (0 : ℝ) ≤ φ / 2)
    rw [hhalf] at hlb
    have hcube : (φ / 2) ^ 3 ≤ ((7 / 12 : ℝ) * ε) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hnum : ((7 / 12 : ℝ) * ε) ^ 3 / 6 ≤ ε ^ 3 / 20 := by
      have h1 : (7 / 12 : ℝ) ^ 3 / 6 ≤ 1 / 20 := by norm_num
      have hpow : ((7 / 12 : ℝ) * ε) ^ 3 = (7 / 12 : ℝ) ^ 3 * ε ^ 3 := by ring
      rw [hpow]; nlinarith [pow_nonneg hε0 3]
    linarith
  have hcont_sin4 : Continuous (fun t : ℝ ↦ Real.sin t ^ 4) := Real.continuous_sin.pow 4
  have hupper_int : ∫ t in (0 : ℝ)..φ, Real.sin t ^ 4 ≤ ε ^ 5 / 5 + ε ^ 7 / 5 := by
    have hle : ∫ t in (0 : ℝ)..φ, Real.sin t ^ 4 ≤ ∫ t in (0 : ℝ)..φ, t ^ 4 := by
      refine intervalIntegral.integral_mono_on hφ_nn
        (hcont_sin4.intervalIntegrable 0 φ) ((continuous_pow 4).intervalIntegrable 0 φ)
        fun t ht ↦ ?_
      have hsn : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
      exact pow_le_pow_left₀ hsn (Real.sin_le ht.1) 4
    have hint : ∫ t in (0 : ℝ)..φ, t ^ 4 = φ ^ 5 / 5 := by rw [integral_pow]; norm_num
    have hpow5 : φ ^ 5 ≤ (ε + ε ^ 3 / 10) ^ 5 := pow_le_pow_left₀ hφ_nn hφ_tight 5
    have hbin : (ε + ε ^ 3 / 10) ^ 5 ≤ ε ^ 5 + ε ^ 7 := by
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hε2_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
      have hpoly : (1 + ε ^ 2 / 10) ^ 5 ≤ 1 + ε ^ 2 := by
        have h1 : (1 + ε ^ 2 / 10) ^ 5 - (1 + ε ^ 2) =
            -(ε ^ 2 / 100000) * (50000 - 10000 * ε ^ 2 - 1000 * ε ^ 4 - 50 * ε ^ 6 - ε ^ 8) := by
          ring
        have h4 : ε ^ 4 ≤ 1 := by nlinarith
        have h6 : ε ^ 6 ≤ 1 := by
          rw [show ε ^ 6 = ε ^ 4 * ε ^ 2 by ring]; nlinarith
        have h8 : ε ^ 8 ≤ 1 := by
          rw [show ε ^ 8 = ε ^ 6 * ε ^ 2 by ring]; nlinarith
        nlinarith
      have hmul : (ε + ε ^ 3 / 10) ^ 5 = ε ^ 5 * (1 + ε ^ 2 / 10) ^ 5 := by ring
      rw [hmul]
      nlinarith [pow_nonneg hε0 5]
    linarith
  have hlower_int : ε ^ 5 / 5 - (2 / 21 : ℝ) * ε ^ 7 ≤ ∫ t in (0 : ℝ)..φ, Real.sin t ^ 4 := by
    have hsplit : ∫ t in (0 : ℝ)..ε, Real.sin t ^ 4 ≤ ∫ t in (0 : ℝ)..φ, Real.sin t ^ 4 := by
      have := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hcont_sin4.intervalIntegrable 0 ε) (hcont_sin4.intervalIntegrable ε φ)
      have hnn : 0 ≤ ∫ t in ε..φ, Real.sin t ^ 4 :=
        intervalIntegral.integral_nonneg hφ_ge_ε fun t _ ↦ by positivity
      linarith
    have hcont_poly : Continuous (fun t : ℝ ↦ t ^ 4 - (2 / 3 : ℝ) * t ^ 6) :=
      (continuous_pow 4).sub ((continuous_pow 6).const_mul (2 / 3))
    have hpoly : ∫ t in (0 : ℝ)..ε, (t ^ 4 - (2 / 3 : ℝ) * t ^ 6) ≤
        ∫ t in (0 : ℝ)..ε, Real.sin t ^ 4 := by
      refine intervalIntegral.integral_mono_on hε0
        (hcont_poly.intervalIntegrable 0 ε) (hcont_sin4.intervalIntegrable 0 ε) fun t ht ↦ ?_
      have h1 := sin_ge_sub_cube_div_six ht.1
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have h2 : 0 ≤ t - t ^ 3 / 6 := by
        rw [show t ^ 3 = t * t ^ 2 by ring]; nlinarith [ht.1]
      have h4 : (t - t ^ 3 / 6) ^ 4 ≤ Real.sin t ^ 4 := pow_le_pow_left₀ h2 h1 4
      have halg : t ^ 4 - (2 / 3 : ℝ) * t ^ 6 ≤ (t - t ^ 3 / 6) ^ 4 := by
        have hdiff : (t - t ^ 3 / 6) ^ 4 - (t ^ 4 - (2 / 3 : ℝ) * t ^ 6) =
            t ^ 4 * (t ^ 2 / 6) ^ 2 * ((t ^ 2 / 6 - 2) ^ 2 + 2) := by ring
        have hnn : 0 ≤ t ^ 4 * (t ^ 2 / 6) ^ 2 * ((t ^ 2 / 6 - 2) ^ 2 + 2) := by positivity
        linarith
      linarith
    have hint_poly : ∫ t in (0 : ℝ)..ε, (t ^ 4 - (2 / 3 : ℝ) * t ^ 6) =
        ε ^ 5 / 5 - (2 / 21 : ℝ) * ε ^ 7 := by
      rw [intervalIntegral.integral_sub ((continuous_pow 4).intervalIntegrable 0 ε)
        (((continuous_pow 6).const_mul (2 / 3)).intervalIntegrable 0 ε),
        intervalIntegral.integral_const_mul, integral_pow, integral_pow]
      ring
    linarith
  rw [hypersphericalCap4DVol_eq, pi_rpow_three_halves_div_gamma_five_halves]
  have hfac_nn : 0 ≤ (4 * Real.pi / 3) * r₂ ^ 4 := by positivity
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hlower_int hfac_nn
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hupper_int hfac_nn
    linarith

/-- **Exact Small-`ε` Error Bound for the 4D Hyperspherical Cap Volume (`main.tex:556`, repaired
coefficient)**: for all `r₂ : ℝ` and `0 ≤ ε ≤ 1`,
`|vol(𝒟) - (4π/15) r₂⁴ ε⁵| ≤ (4π/15) r₂⁴ ε⁷`. -/
theorem hypersphericalCap4DVol_asymptotic_error {r₂ ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |hypersphericalCap4DVol r₂ ε - (4 * Real.pi / 15) * r₂ ^ 4 * ε ^ 5| ≤
      (4 * Real.pi / 15) * r₂ ^ 4 * ε ^ 7 := by
  obtain ⟨hlo, hhi⟩ := hypersphericalCap4DVol_asymptotic_bounds (r₂ := r₂) hε0 hε1
  rw [abs_le]
  have hpi : 0 ≤ Real.pi * r₂ ^ 4 * ε ^ 7 := by positivity
  exact ⟨by nlinarith, by linarith⟩

/-- Two-sided `Θ(r₂⁴ ε⁵)` bound on the 4D hyperspherical cap volume (`main.tex:558`):
for `0 ≤ ε ≤ 1`,
`(2π/15) r₂⁴ ε⁵ ≤ hypersphericalCap4DVol r₂ ε ≤ (8π/15) r₂⁴ ε⁵`. -/
theorem hypersphericalCap4DVol_bounds {r₂ ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (2 * Real.pi / 15) * r₂ ^ 4 * ε ^ 5 ≤ hypersphericalCap4DVol r₂ ε ∧
      hypersphericalCap4DVol r₂ ε ≤ (8 * Real.pi / 15) * r₂ ^ 4 * ε ^ 5 := by
  obtain ⟨hlo, hhi⟩ := hypersphericalCap4DVol_asymptotic_bounds (r₂ := r₂) hε0 hε1
  have hε7_le : ε ^ 7 ≤ ε ^ 5 := by
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    rw [show ε ^ 7 = ε ^ 5 * ε ^ 2 by ring]
    nlinarith [pow_nonneg hε0 5]
  have hpi4 : 0 ≤ Real.pi * r₂ ^ 4 := by positivity
  have h5_nn : 0 ≤ Real.pi * r₂ ^ 4 * ε ^ 5 := by positivity
  have h7_le : Real.pi * r₂ ^ 4 * ε ^ 7 ≤ Real.pi * r₂ ^ 4 * ε ^ 5 :=
    mul_le_mul_of_nonneg_left hε7_le hpi4
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Refutation of the Leading Coefficient `16√2 π / 15` in Eq. (`eq:vol-4dim-cap2`,
`main.tex:556`)**: there is no constant `C` such that
`|vol(𝒟) - (16√2 π / 15) r₂⁴ ε⁵| ≤ C r₂⁴ ε⁷` for all `ε ∈ (0, 1]`, because the true leading
coefficient is `4π / 15` (differing by a factor of `4√2`). -/
theorem hypersphericalCap4DVol_paper_coeff_counterexample :
    ¬ ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      |hypersphericalCap4DVol (radiusR2 0) ε -
        (16 * Real.sqrt 2 * Real.pi / 15) * (radiusR2 0) ^ 4 * ε ^ 5| ≤
        C * (radiusR2 0) ^ 4 * ε ^ 7 := by
  rintro ⟨C, hC⟩
  have hr2 : radiusR2 0 = 1 := by simp [radiusR2_eq, ceilHalf_eq]
  set gap : ℝ := (16 * Real.sqrt 2 - 4) * Real.pi / 15
  have hgap_pos : 0 < gap := by
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
      have : (1 : ℝ) ^ 2 < 2 := by norm_num
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hpi : 0 < Real.pi := Real.pi_pos
    have : 0 < 16 * Real.sqrt 2 - 4 := by linarith
    positivity
  let M : ℝ := max C 0 + 4 * Real.pi / 15
  have hM_def : M = max C 0 + 4 * Real.pi / 15 := rfl
  have hM_pos : 0 < M := by
    have : 0 ≤ max C 0 := le_max_right C 0
    have : 0 < 4 * Real.pi / 15 := by positivity
    linarith
  set ε : ℝ := min 1 (Real.sqrt (gap / (2 * M)))
  have hε_pos : 0 < ε := by
    refine lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_sq : ε ^ 2 ≤ gap / (2 * M) := by
    have hle : ε ≤ Real.sqrt (gap / (2 * M)) := min_le_right _ _
    have hsq := pow_le_pow_left₀ (le_of_lt hε_pos) hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have h1 := hC ε hε_pos hε_le1
  have h2 := hypersphericalCap4DVol_asymptotic_error (r₂ := radiusR2 0) (le_of_lt hε_pos) hε_le1
  rw [hr2] at h1 h2
  simp only [one_pow, mul_one] at h1 h2
  have htri : gap * ε ^ 5 ≤ (M) * ε ^ 7 := by
    have hdiff : gap * ε ^ 5 =
        ((16 * Real.sqrt 2 * Real.pi / 15) * ε ^ 5 - hypersphericalCap4DVol 1 ε) +
        (hypersphericalCap4DVol 1 ε - (4 * Real.pi / 15) * ε ^ 5) := by
      simp only [gap]; ring
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    have hC_le : C ≤ max C 0 := le_max_left C 0
    have hε7 : 0 ≤ ε ^ 7 := by positivity
    nlinarith
  have hε5_pos : 0 < ε ^ 5 := pow_pos hε_pos 5
  have hcancel : gap ≤ M * ε ^ 2 := by
    have : gap * ε ^ 5 ≤ (M * ε ^ 2) * ε ^ 5 := by
      calc gap * ε ^ 5 ≤ M * ε ^ 7 := htri
        _ = (M * ε ^ 2) * ε ^ 5 := by ring
    exact le_of_mul_le_mul_right this hε5_pos
  have hcontra : M * ε ^ 2 ≤ gap / 2 := by
    calc M * ε ^ 2 ≤ M * (gap / (2 * M)) := mul_le_mul_of_nonneg_left hε_sq (le_of_lt hM_pos)
      _ = gap / 2 := by field_simp [ne_of_gt hM_pos]
  linarith

/-- Geometric-series bound for the Householder search complexity (`eq:house-complexity`,
`main.tex:563`). -/
theorem householder_complexity_sum_le (fmax : ℕ) (ε : ℝ) :
    ∑ f ∈ Finset.range (fmax + 1), (3 : ℝ) ^ ((5 / 2 : ℝ) * (f : ℝ)) * ε ^ 6 ≤
      ((3 : ℝ) ^ (5 / 2 : ℝ) / ((3 : ℝ) ^ (5 / 2 : ℝ) - 1)) *
        (3 : ℝ) ^ ((5 / 2 : ℝ) * (fmax : ℝ)) * ε ^ 6 := by
  set r : ℝ := (3 : ℝ) ^ (5 / 2 : ℝ)
  have hr_gt1 : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hr_sub_pos : 0 < r - 1 := by linarith
  have hterm : ∀ f : ℕ, (3 : ℝ) ^ ((5 / 2 : ℝ) * (f : ℝ)) = r ^ f := fun f ↦ by
    rw [← Real.rpow_natCast r f, ← Real.rpow_mul (by norm_num)]
  simp_rw [hterm, ← Finset.sum_mul]
  have hgeom : ∑ f ∈ Finset.range (fmax + 1), r ^ f = (r ^ (fmax + 1) - 1) / (r - 1) := by
    rw [geom_sum_eq (ne_of_gt hr_gt1)]
  rw [hgeom, pow_succ]
  have hle : (r ^ fmax * r - 1) / (r - 1) ≤ r / (r - 1) * r ^ fmax := by
    rw [div_mul_eq_mul_div, mul_comm r (r ^ fmax)]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hr_sub_pos)
  have hε6 : 0 ≤ ε ^ 6 := by positivity
  calc (r ^ fmax * r - 1) / (r - 1) * ε ^ 6
      ≤ (r / (r - 1) * r ^ fmax) * ε ^ 6 := mul_le_mul_of_nonneg_right hle hε6
    _ = r / (r - 1) * r ^ fmax * ε ^ 6 := rfl

/-- Exponent identity `3^{(5/2) c₂ log₃(1/ε)} ε⁶ = ε^{6 - (5/2) c₂}` (`eq:house-complexity`,
`main.tex:563`). -/
theorem householder_complexity_exponent_eq {c₂ ε : ℝ} (hε : 0 < ε) :
    (3 : ℝ) ^ ((5 / 2 : ℝ) * (c₂ * Real.logb 3 (1 / ε))) * ε ^ (6 : ℝ) =
      ε ^ (6 - (5 / 2 : ℝ) * c₂) := by
  have hlog : (3 : ℝ) ^ (Real.logb 3 (1 / ε)) = 1 / ε :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have h1 : (3 : ℝ) ^ ((5 / 2 : ℝ) * (c₂ * Real.logb 3 (1 / ε))) =
      ((3 : ℝ) ^ (Real.logb 3 (1 / ε))) ^ ((5 / 2 : ℝ) * c₂) := by
    rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
  rw [h1, hlog, one_div, Real.inv_rpow (le_of_lt hε), ← Real.rpow_neg (le_of_lt hε),
    ← Real.rpow_add hε]
  congr 1; ring

/-- Volume-ratio lower bound on `c₂` (`main.tex:565`): if there exists a constant `C > 0` such
that `1 ≤ C · 3^{2 c₂ log₃(1/ε)} · ε⁵` holds for all `ε ∈ (0, 1)`, then `5 / 2 ≤ c₂`
(corresponding to `N_R ≥ 5 log₃(1/ε) + const`). -/
theorem householder_c2_lower_bound {c₂ C : ℝ} (hC : 0 < C)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 : ℝ) ≤ C * (3 : ℝ) ^ (2 * (c₂ * Real.logb 3 (1 / ε))) * ε ^ 5) :
    5 / 2 ≤ c₂ := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := 5 - 2 * c₂
  have hδ : 0 < δ := by linarith
  -- Choose `ε = 3^(-n)` with `n > (Real.logb 3 (2 * C)) / δ` and `n ≥ 1`.
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((Real.logb 3 (2 * C) + 1) / δ))
  have hn1 : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 : (Real.logb 3 (2 * C) + 1) / δ < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  set ε : ℝ := (3 : ℝ) ^ (-(n : ℝ))
  have hε0 : 0 < ε := Real.rpow_pos_of_pos (by norm_num) _
  have hε1 : ε < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hbound := h ε hε0 hε1
  have hlog : Real.logb 3 (1 / ε) = (n : ℝ) := by
    rw [one_div, show ε⁻¹ = (3 : ℝ) ^ (n : ℝ) by rw [← Real.rpow_neg (by norm_num)]; simp]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  have hε5 : ε ^ 5 = (3 : ℝ) ^ (-(5 * (n : ℝ))) := by
    rw [← Real.rpow_natCast ε 5, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  rw [hlog, hε5, mul_assoc, ← Real.rpow_add (by norm_num)] at hbound
  have hexp : 2 * (c₂ * (n : ℝ)) + -(5 * (n : ℝ)) = -((n : ℝ) * δ) := by
    simp only [δ]; ring
  rw [hexp] at hbound
  have hnδ : Real.logb 3 (2 * C) < (n : ℝ) * δ := by
    have := (div_lt_iff₀ hδ).mp hn2
    linarith
  have hpow_lt : (3 : ℝ) ^ (-((n : ℝ) * δ)) < (3 : ℝ) ^ (-Real.logb 3 (2 * C)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h3log : (3 : ℝ) ^ (-Real.logb 3 (2 * C)) = (2 * C)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  rw [h3log] at hpow_lt
  have hCmul : C * (3 : ℝ) ^ (-((n : ℝ) * δ)) < C * (2 * C)⁻¹ :=
    mul_lt_mul_of_pos_left hpow_lt hC
  have hhalf : C * (2 * C)⁻¹ = 1 / 2 := by field_simp [ne_of_gt hC]
  linarith

end Papers.arxiv_2503_20203
