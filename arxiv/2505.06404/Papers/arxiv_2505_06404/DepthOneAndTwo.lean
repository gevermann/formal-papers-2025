module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Chicano, Zakaria Abdelmoiz Dahi,
   Gabriel Luque, "The Quantum Approximate Optimization Algorithm Can Require Exponential Time
   to Optimize Linear Functions", arXiv:2505.06404, https://arxiv.org/abs/2505.06404, DOI:
   https://doi.org/10.1145/3712255.3734319. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06404.ExponentialRuntime

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-1 and Depth-2 QAOA Lower Bounds (Theorems 2 & 3), Conjecture 1, and Linear Circuit

Formalizes Theorem 2 (`thm:qaoa-p1-linear`, `main.tex:346-378`), the exact cubic characterization
of the maximum depth-1 probability (`main.tex:380-387`), Theorem 3 (`thm:qaoa-p2-linear`,
`main.tex:395-437`), Conjecture 1 (`conjecture`, `main.tex:441-444`), and the `n`-gate quantum
circuit solving linear Ising models (`fig:solving-linear`, `main.tex:507-528`) from Chicano,
Dahi, and Luque (`arXiv:2505.06404`).

## Main definitions

* `Papers.arxiv_2505_06404.consecCoeffs`: the consecutive-integer vector `(m) = (1, 2, …, m)`.
* `Papers.arxiv_2505_06404.QaoaLinearConjecture`: formal statement of Conjecture 1 (`conjecture`,
  `main.tex:441-444`) as a `Prop`.
* `Papers.arxiv_2505_06404.CommensurableQaoaLinearConjecture`: commensurable strengthening of
  Conjecture 1 guaranteeing exponential oracle-optimal runtime via Theorem 1.
* `Papers.arxiv_2505_06404.linearIsingSignCircuit`: the `n`-CNOT quantum circuit of Figure 3
  (`main.tex:510-528`) computing the optimal linear-Ising assignment from the coefficient signs.

## Main results

* `Papers.arxiv_2505_06404.qaoaOptProb_p1_lt_one`: Theorem 2 (`thm:qaoa-p1-linear`),
  `Pr_opt((1, 2), γ, β) < 1` for all `γ, β : Fin 1 → ℝ`.
* `Papers.arxiv_2505_06404.qaoaOptProb_p1_max_cubic`: exact maximum of `Pr_opt((1, 2), γ, β)`
  is the largest real root of `5832 x³ - 6804 x² + 1472 x - 8 = 0`, lying in `(0.882384, 0.882386)`.
* `Papers.arxiv_2505_06404.qaoaOptProb_p2_lt_one`: Theorem 3 (`thm:qaoa-p2-linear`),
  `Pr_opt((1, 2, 3), γ, β) < 1` for all `γ, β : Fin 2 → ℝ`.
* `Papers.arxiv_2505_06404.exponential_runtime_p1`,
  `Papers.arxiv_2505_06404.exponential_runtime_p2`: exponential oracle-optimal runtime for
  `p = 1` and `p = 2`.
* `Papers.arxiv_2505_06404.qaoaLinearConjecture_zero`,
  `Papers.arxiv_2505_06404.qaoaLinearConjecture_one`,
  `Papers.arxiv_2505_06404.qaoaLinearConjecture_two`: verification of Conjecture 1 for
  `p ∈ {0, 1, 2}`.
* `Papers.arxiv_2505_06404.linearIsingSignCircuit_run`: Figure 3's `n`-gate CNOT circuit
  outputs the optimal bitstring with probability `1`.
-/

public section

namespace Papers.arxiv_2505_06404

open Matrix Finset Cslib.Quantum Cslib.Quantum.Gate

/-! ### Consecutive-integer coefficient vectors `(m) = (1, 2, …, m)` -/

/-- The consecutive positive-integer vector `(m) = (1, 2, …, m)` (`main.tex:93, 327`). -/
def consecCoeffs (m : ℕ) : Fin m → ℝ :=
  fun i => (i.val + 1 : ℝ)

/-- Every entry of `consecCoeffs m` is strictly positive. -/
theorem consecCoeffs_pos (m : ℕ) (i : Fin m) : 0 < consecCoeffs m i := by
  unfold consecCoeffs
  positivity

/-- `consecCoeffs m` is injective (all `m` coefficients are distinct). -/
theorem consecCoeffs_injective (m : ℕ) : Function.Injective (consecCoeffs m) := by
  intro i j h
  unfold consecCoeffs at h
  have hval : (i.val : ℝ) = (j.val : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hval)

/-- `consecCoeffs m` is commensurable (integer-valued). -/
theorem isCommensurable_consecCoeffs (m : ℕ) : IsCommensurable (consecCoeffs m) := by
  have heq : consecCoeffs m = fun i : Fin m => (((i.val + 1 : ℕ) : ℝ)) := by
    ext i
    simp [consecCoeffs]
  rw [heq]
  exact isCommensurable_of_nat fun i => i.val + 1

/-- `consecCoeffs 2 = ![1, 2]`. -/
theorem consecCoeffs_two_eq : consecCoeffs 2 = ![1, 2] := by
  ext i
  fin_cases i <;> norm_num [consecCoeffs]

/-- `consecCoeffs 3 = ![1, 2, 3]`. -/
theorem consecCoeffs_three_eq : consecCoeffs 3 = ![1, 2, 3] := by
  ext i
  fin_cases i <;> norm_num [consecCoeffs]

/-! ### Inner-product helpers for single-qubit unit vectors -/

/-- For two unit single-qubit states whose `|0⟩` probabilities are both `1`, their inner product
has modulus `1` (`main.tex:360, 407`). -/
private theorem norm_inner_eq_one_of_ket_false_prob_one {u v : EuclideanSpace ℂ Bool}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hu0 : ‖u.ofLp false‖ ^ 2 = 1) (hv0 : ‖v.ofLp false‖ ^ 2 = 1) :
    ‖inner ℂ u v‖ = 1 := by
  have hu_sq : ‖u.ofLp false‖ ^ 2 + ‖u.ofLp true‖ ^ 2 = 1 := by
    have h := congr_arg (fun x : ℝ => x ^ 2) hu
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fintype.sum_bool, add_comm] at h
    simpa using h
  have hv_sq : ‖v.ofLp false‖ ^ 2 + ‖v.ofLp true‖ ^ 2 = 1 := by
    have h := congr_arg (fun x : ℝ => x ^ 2) hv
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fintype.sum_bool, add_comm] at h
    simpa using h
  have hu1 : u.ofLp true = 0 := by
    have h0 : ‖u.ofLp true‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hv1 : v.ofLp true = 0 := by
    have h0 : ‖v.ofLp true‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hinner : inner ℂ u v = star (u.ofLp false) * v.ofLp false := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
    simp only [Pi.star_apply, hu1, hv1, star_zero, mul_zero, zero_add]
    ring
  rw [hinner, norm_mul, norm_star]
  have hu0' : ‖u.ofLp false‖ = 1 := by
    nlinarith [norm_nonneg (u.ofLp false)]
  have hv0' : ‖v.ofLp false‖ = 1 := by
    nlinarith [norm_nonneg (v.ofLp false)]
  rw [hu0', hv0', mul_one]

/-- Complex Lagrange identity on `ℂ²`:
`‖u‖² ‖w‖² - |⟨u | w⟩|² = |u_0 w_1 - u_1 w_0|²`. -/
private theorem lagrange_identity_bool (u w : EuclideanSpace ℂ Bool) :
    ‖u‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ u w‖ ^ 2 =
      ‖u.ofLp false * w.ofLp true - u.ofLp true * w.ofLp false‖ ^ 2 := by
  have hu : ‖u‖ ^ 2 = ‖u.ofLp false‖ ^ 2 + ‖u.ofLp true‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fintype.sum_bool, add_comm]
  have hw : ‖w‖ ^ 2 = ‖w.ofLp false‖ ^ 2 + ‖w.ofLp true‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fintype.sum_bool, add_comm]
  have hinner : inner ℂ u w =
      star (u.ofLp false) * w.ofLp false + star (u.ofLp true) * w.ofLp true := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
    simp only [Pi.star_apply]
    ring
  rw [hu, hw, hinner]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Cauchy–Schwarz consequence for `RZ(θ)` (`main.tex:413-417`): if `u` and `v` are unit
single-qubit states with `|⟨u | RZ(θ) | v⟩| = 1`, then `|u_0|² = |v_0|²`. -/
private theorem norm_apply_false_sq_eq_of_norm_inner_rz_eq_one {u v : EuclideanSpace ℂ Bool}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (θ : ℝ)
    (hinner : ‖inner ℂ u (WithLp.toLp 2 (rzGate θ *ᵥ v.ofLp))‖ = 1) :
    ‖u.ofLp false‖ ^ 2 = ‖v.ofLp false‖ ^ 2 := by
  let w : EuclideanSpace ℂ Bool := WithLp.toLp 2 (rzGate θ *ᵥ v.ofLp)
  have hw_norm : ‖w‖ = 1 := by
    let U : Matrix.unitaryGroup Bool ℂ := ⟨rzGate θ, rzGate_mem_unitaryGroup θ⟩
    have heq : w = unitaryEquiv U v := by ext b; rfl
    rw [heq, LinearIsometryEquiv.norm_map, hv]
  have hlag := lagrange_identity_bool u w
  rw [hu, hw_norm, hinner] at hlag
  have hdet0 : u.ofLp false * w.ofLp true - u.ofLp true * w.ofLp false = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : ‖_‖ ^ 2 = 0))
  have hdet : u.ofLp false * w.ofLp true = u.ofLp true * w.ofLp false := sub_eq_zero.mp hdet0
  have hnorm_eq :
      ‖u.ofLp false‖ ^ 2 * ‖w.ofLp true‖ ^ 2 = ‖u.ofLp true‖ ^ 2 * ‖w.ofLp false‖ ^ 2 := by
    have h := congr_arg (fun z : ℂ => ‖z‖ ^ 2) hdet
    simpa [norm_mul, mul_pow] using h
  have hu_sq : ‖u.ofLp false‖ ^ 2 + ‖u.ofLp true‖ ^ 2 = 1 := by
    have h := congr_arg (fun x : ℝ => x ^ 2) hu
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fintype.sum_bool, add_comm] at h
    simpa using h
  have hw_sq : ‖w.ofLp false‖ ^ 2 + ‖w.ofLp true‖ ^ 2 = 1 := by
    have h := congr_arg (fun x : ℝ => x ^ 2) hw_norm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fintype.sum_bool, add_comm] at h
    simpa using h
  have hw0 : ‖w.ofLp false‖ = ‖v.ofLp false‖ := by
    change ‖(rzGate θ *ᵥ v.ofLp) false‖ = ‖v.ofLp false‖
    rw [rzGate_mulVec]
    simp only [Bool.false_eq_true, ↓reduceIte, norm_mul]
    rw [show -(Complex.I * ((θ / 2 : ℝ) : ℂ)) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsame : ‖u.ofLp false‖ ^ 2 = ‖w.ofLp false‖ ^ 2 := by nlinarith
  rw [hsame, hw0]

/-- Adjoint movement for matrices inside the inner product on `EuclideanSpace ℂ Bool`:
`⟨A x | B y⟩ = ⟨x | (Aᴴ * B) y⟩`. -/
private theorem inner_mulVec_mulVec (A B : Matrix Bool Bool ℂ) (x y : EuclideanSpace ℂ Bool) :
    inner ℂ (WithLp.toLp 2 (A *ᵥ x.ofLp)) (WithLp.toLp 2 (B *ᵥ y.ofLp)) =
      inner ℂ x (WithLp.toLp 2 ((Aᴴ * B) *ᵥ y.ofLp)) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_bool, Pi.star_apply, star_add, star_mul']
  ring

/-! ### Theorem 2: Depth-1 QAOA (`thm:qaoa-p1-linear`, `main.tex:346-378`) -/

/-- **Theorem 2** (`thm:qaoa-p1-linear`, `main.tex:346-378`): for the linear Ising model with
coefficients `a = (2) = (1, 2)` and QAOA depth `p = 1`, `Pr_opt(a, γ, β) < 1` for all
`γ, β : Fin 1 → ℝ`. -/
theorem qaoaOptProb_p1_lt_one (γ β : Fin 1 → ℝ) :
    qaoaOptProb (consecCoeffs 2) γ β < 1 := by
  by_contra hnot
  have heq : qaoaOptProb (consecCoeffs 2) γ β = 1 :=
    le_antisymm (qaoaOptProb_le_one _ _ _) (not_lt.mp hnot)
  have hprob1 : singleQubitOptProb 1 γ β = 1 := by
    have h := singleQubitOptProb_eq_one_of_qaoaOptProb_eq_one heq 0
    have hc : consecCoeffs 2 0 = 1 := by norm_num [consecCoeffs]
    rwa [hc] at h
  have hprob2 : singleQubitOptProb 2 γ β = 1 := by
    have h := singleQubitOptProb_eq_one_of_qaoaOptProb_eq_one heq 1
    have hc : consecCoeffs 2 1 = 2 := by norm_num [consecCoeffs]
    rwa [hc] at h
  rw [singleQubitOptProb_eq_norm_apply_sq] at hprob1 hprob2
  -- Step 1: |⟨ψ(γ, β) | ψ(2γ, β)⟩| = 1
  have hnorm_inner : ‖inner ℂ (singleQubitState 1 γ β) (singleQubitState 2 γ β)‖ = 1 :=
    norm_inner_eq_one_of_ket_false_prob_one
      (norm_singleQubitState 1 γ β) (norm_singleQubitState 2 γ β) hprob1 hprob2
  -- Step 2: compute ⟨ψ(γ, β) | ψ(2γ, β)⟩ = cos(γ₀)
  have hinner_val :
      inner ℂ (singleQubitState 1 γ β) (singleQubitState 2 γ β) = (Real.cos (γ 0) : ℂ) := by
    have h1 : singleQubitState 1 γ β =
        WithLp.toLp 2 ((rxGate (2 * β 0) * rzGate (2 * γ 0)) *ᵥ ketPlus.ofLp) := by
      rw [singleQubitState_one, mul_one]
    have h2 : singleQubitState 2 γ β =
        WithLp.toLp 2 ((rxGate (2 * β 0) * rzGate (4 * γ 0)) *ᵥ ketPlus.ofLp) := by
      rw [singleQubitState_one, show 2 * γ 0 * 2 = 4 * γ 0 by ring]
    rw [h1, h2, inner_mulVec_mulVec]
    have hmat : (rxGate (2 * β 0) * rzGate (2 * γ 0))ᴴ *
        (rxGate (2 * β 0) * rzGate (4 * γ 0)) = rzGate (2 * γ 0) := by
      rw [Matrix.conjTranspose_mul, rxGate_conjTranspose, rzGate_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (rxGate (-(2 * β 0))), rxGate_mul, neg_add_cancel, rxGate_zero,
        Matrix.one_mul, rzGate_mul]
      congr 1
      ring
    rw [hmat, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
    simp only [rzGate_mulVec, Pi.star_apply, ketPlus_apply, Bool.false_eq_true, ↓reduceIte,
      show 2 * γ 0 / 2 = γ 0 by ring, Complex.star_def, Complex.conj_ofReal]
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]
      simp
    rw [Complex.ofReal_cos, Complex.cos,
      show (γ 0 : ℂ) * Complex.I = Complex.I * (γ 0 : ℂ) by ring,
      show -(γ 0 : ℂ) * Complex.I = -(Complex.I * (γ 0 : ℂ)) by ring]
    linear_combination
      (Complex.exp (Complex.I * (γ 0 : ℂ)) + Complex.exp (-(Complex.I * (γ 0 : ℂ)))) * hsq
  rw [hinner_val, Complex.norm_real, Real.norm_eq_abs] at hnorm_inner
  -- Step 3: |cos(γ₀)| = 1 implies γ₀ = k π for some k : ℤ
  have hsin0 : Real.sin (γ 0) = 0 := by
    have hsq : Real.cos (γ 0) ^ 2 = 1 := by
      have := congr_arg (fun x : ℝ => x ^ 2) hnorm_inner
      simpa [sq_abs] using this
    nlinarith [Real.sin_sq_add_cos_sq (γ 0)]
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
  -- Step 4: for γ₀ = k π, |⟨0 | ψ(k π, β)⟩|² = 1/2 ≠ 1
  have hval_half : ‖(singleQubitState 1 γ β).ofLp false‖ ^ 2 = 1 / 2 := by
    have hrz : rzGate (2 * γ 0 * 1) = ((-1 : ℂ) ^ k) • (1 : Matrix Bool Bool ℂ) := by
      rw [mul_one, ← hk, show 2 * ((k : ℝ) * Real.pi) = 2 * (k : ℝ) * Real.pi by ring,
        rzGate_two_mul_pi_int]
    have hstate : (singleQubitState 1 γ β).ofLp false =
        ((-1 : ℂ) ^ k) * Complex.exp (-(Complex.I * (β 0 : ℂ))) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [singleQubitState_one]
      change ((rxGate (2 * β 0) * rzGate (2 * γ 0 * 1)) *ᵥ ketPlus.ofLp) false = _
      rw [hrz, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, rxGate_mulVec_ketPlus]
      simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hstate, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, _root_.one_zpow, one_mul,
      show -(Complex.I * (β 0 : ℂ)) = ((-β 0 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), one_div]
  linarith

/-- Theorem 2 stated directly on `![1, 2]`. -/
theorem qaoaOptProb_p1_vec_lt_one (γ β : Fin 1 → ℝ) :
    qaoaOptProb (![1, 2] : Fin 2 → ℝ) γ β < 1 := by
  rw [← consecCoeffs_two_eq]
  exact qaoaOptProb_p1_lt_one γ β

/-- Corollary of Theorems 1 and 2: `p = 1` QAOA requires exponential oracle-optimal runtime on the
repeated family `(1, 2)^k`. -/
theorem exponential_runtime_p1 :
    ∃ B : ℝ, 1 < B ∧
      ∀ (k : ℕ) (γ β : Fin 1 → ℝ),
        qaoaOptProb (repeatCoeffs (consecCoeffs 2) k) γ β ≤ (B⁻¹) ^ (k * 2) ∧
        ENNReal.ofReal (B ^ (k * 2)) ≤
          expectedSamplesENNReal (repeatCoeffs (consecCoeffs 2) k) γ β ∧
        (0 < qaoaOptProb (repeatCoeffs (consecCoeffs 2) k) γ β →
          B ^ (k * 2) ≤ (qaoaOptProb (repeatCoeffs (consecCoeffs 2) k) γ β)⁻¹) :=
  exponential_runtime_of_commensurable (by norm_num) (isCommensurable_consecCoeffs 2)
    qaoaOptProb_p1_lt_one

/-! ### Exact maximum of `Pr_opt((1, 2), γ, β)` (`main.tex:380-387`) -/

/-- The 1D profile `f(t) = (1 + sin t)(1 + sin 2t) / 4`. -/
private noncomputable def p1Profile (t : ℝ) : ℝ :=
  (1 + Real.sin t) * (1 + Real.sin (2 * t)) / 4

/-- `p1Profile (π / 4) > 85 / 100`. -/
private theorem p1Profile_pi_div_four_gt : (85 : ℝ) / 100 < p1Profile (Real.pi / 4) := by
  unfold p1Profile
  rw [Real.sin_pi_div_four, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hsq : (141 : ℝ) / 100 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- Derivative of `p1Profile`. -/
private theorem hasDerivAt_p1Profile (t : ℝ) :
    HasDerivAt p1Profile
      ((Real.cos t * (1 + 2 * Real.sin t * Real.cos t) +
        (1 + Real.sin t) * (2 * (Real.cos t ^ 2 - Real.sin t ^ 2))) / 4) t := by
  unfold p1Profile
  have h1 : HasDerivAt (fun x => 1 + Real.sin x) (Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_add 1
  have h2 : HasDerivAt (fun x => 1 + Real.sin (2 * x)) (Real.cos (2 * t) * 2) t := by
    have hmul : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    exact ((Real.hasDerivAt_sin (2 * t)).comp t hmul).const_add 1
  have hprod := (h1.mul h2).div_const 4
  convert hprod using 1
  rw [Real.sin_two_mul, Real.cos_two_mul']
  ring

/-- The cubic `P(x) = 5832 x³ - 6804 x² + 1472 x - 8` is strictly increasing on `[85/100, ∞)`. -/
private theorem p1Cubic_strictMono_on {x y : ℝ} (hx : (85 : ℝ) / 100 ≤ x) (hxy : x < y) :
    5832 * x ^ 3 - 6804 * x ^ 2 + 1472 * x - 8 <
      5832 * y ^ 3 - 6804 * y ^ 2 + 1472 * y - 8 := by
  have hy : (85 : ℝ) / 100 ≤ y := by linarith
  have hfac :
      (5832 * y ^ 3 - 6804 * y ^ 2 + 1472 * y - 8) -
        (5832 * x ^ 3 - 6804 * x ^ 2 + 1472 * x - 8) =
      (y - x) * (5832 * (x ^ 2 + x * y + y ^ 2) - 6804 * (x + y) + 1472) := by ring
  have hpos : 0 < 5832 * (x ^ 2 + x * y + y ^ 2) - 6804 * (x + y) + 1472 := by
    have dx : 0 ≤ x - 85 / 100 := by linarith
    have dy : 0 ≤ y - 85 / 100 := by linarith
    nlinarith [sq_nonneg (x - 85 / 100), sq_nonneg (y - 85 / 100), mul_nonneg dx dy]
  have hdiff : 0 < (y - x) * (5832 * (x ^ 2 + x * y + y ^ 2) - 6804 * (x + y) + 1472) :=
    mul_pos (by linarith) hpos
  linarith

/-- Exact characterization of `max_{γ, β} Pr_opt((1, 2), γ, β)` (`main.tex:380-387`):
the global maximum `x*` is attained, satisfies `5832 (x*)³ - 6804 (x*)² + 1472 x* - 8 = 0`,
is the largest real root of that cubic, and satisfies `0.882384 < x* < 0.882386`. -/
theorem qaoaOptProb_p1_max_cubic :
    ∃ x : ℝ,
      IsGreatest (Set.range fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
        qaoaOptProb (consecCoeffs 2) p.1 p.2) x ∧
      5832 * x ^ 3 - 6804 * x ^ 2 + 1472 * x - 8 = 0 ∧
      (∀ r : ℝ, 5832 * r ^ 3 - 6804 * r ^ 2 + 1472 * r - 8 = 0 → r ≤ x) ∧
      (882384 : ℝ) / 1000000 < x ∧ x < (882386 : ℝ) / 1000000 := by
  -- Step 1: attain the global maximum of `p1Profile` on `[0, 2π]`
  have hcont : Continuous p1Profile := by
    unfold p1Profile
    exact (((continuous_const.add Real.continuous_sin).mul
      (continuous_const.add (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)))).div_const 4)
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨0, ⟨le_rfl, by positivity⟩⟩
  obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  have hmax_all : ∀ t : ℝ, p1Profile t ≤ p1Profile t₀ := by
    intro t
    let k : ℤ := -⌊t / (2 * Real.pi)⌋
    let t' : ℝ := t + (k : ℝ) * (2 * Real.pi)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have ht'_mem : t' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have hfl := (le_div_iff₀ h2pi).mp (Int.floor_le (t / (2 * Real.pi)))
      have hlt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
      simp only [Set.mem_Icc, t', k, Int.cast_neg, neg_mul]
      exact ⟨by linarith, by linarith⟩
    have hper : p1Profile t = p1Profile t' := by
      unfold p1Profile
      have h1 : Real.sin t' = Real.sin t := by
        simp [t', Real.sin_add_int_mul_two_pi]
      have h2 : Real.sin (2 * t') = Real.sin (2 * t) := by
        rw [show 2 * t' = 2 * t + ((2 * k : ℤ) : ℝ) * (2 * Real.pi) by
          simp only [t']; push_cast; ring, Real.sin_add_int_mul_two_pi]
      rw [h1, h2]
    rw [hper]
    exact ht₀_max ht'_mem
  have hx_gt : (85 : ℝ) / 100 < p1Profile t₀ :=
    lt_of_lt_of_le p1Profile_pi_div_four_gt (hmax_all (Real.pi / 4))
  -- Step 2: show `p1Profile t₀` is the global maximum of `qaoaOptProb (consecCoeffs 2)`
  have hgreatest :
      IsGreatest (Set.range fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
        qaoaOptProb (consecCoeffs 2) p.1 p.2) (p1Profile t₀) := by
    refine ⟨⟨⟨fun _ => t₀ / 2, fun _ => Real.pi / 4⟩, ?_⟩, ?_⟩
    · dsimp only
      rw [qaoaOptProb_eq_prod, Fin.prod_univ_two, singleQubitOptProb_one_eq,
        singleQubitOptProb_one_eq]
      simp only [consecCoeffs, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add,
        one_add_one_eq_two, mul_one]
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two,
        show 2 * (t₀ / 2) = t₀ by ring, show t₀ * 2 = 2 * t₀ by ring]
      unfold p1Profile
      ring
    · rintro y ⟨⟨γ, β⟩, rfl⟩
      dsimp only
      rw [qaoaOptProb_eq_prod, Fin.prod_univ_two, singleQubitOptProb_one_eq,
        singleQubitOptProb_one_eq]
      simp only [consecCoeffs, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add,
        one_add_one_eq_two, mul_one]
      set sb := Real.sin (2 * β 0)
      set t := 2 * γ 0
      have hsb_abs : |sb| ≤ 1 := Real.abs_sin_le_one _
      have hsb_ge : -1 ≤ sb := (abs_le.mp hsb_abs).1
      have hsb_le : sb ≤ 1 := (abs_le.mp hsb_abs).2
      have hst_le : |Real.sin t| ≤ 1 := Real.abs_sin_le_one _
      have hs2t_le : |Real.sin (2 * t)| ≤ 1 := Real.abs_sin_le_one _
      have h2t : 2 * γ 0 * 2 = 2 * t := by ring
      rw [h2t]
      by_cases h1 : 0 ≤ sb * Real.sin t ∧ 0 ≤ sb * Real.sin (2 * t)
      · by_cases hsb0 : 0 < sb
        · have hst0 : 0 ≤ Real.sin t := nonneg_of_mul_nonneg_right h1.1 hsb0
          have hs2t0 : 0 ≤ Real.sin (2 * t) := nonneg_of_mul_nonneg_right h1.2 hsb0
          have hle_prof : (1 + sb * Real.sin t) / 2 * ((1 + sb * Real.sin (2 * t)) / 2) ≤
              p1Profile t := by
            unfold p1Profile
            have ha : sb * Real.sin t ≤ Real.sin t := by nlinarith
            have hb : sb * Real.sin (2 * t) ≤ Real.sin (2 * t) := by nlinarith
            nlinarith
          exact le_trans hle_prof (hmax_all t)
        · rcases eq_or_lt_of_le (not_lt.mp hsb0) with h0 | hneg
          · rw [h0]
            linarith
          · have hst0 : Real.sin t ≤ 0 := nonpos_of_mul_nonneg_right h1.1 hneg
            have hs2t0 : Real.sin (2 * t) ≤ 0 := nonpos_of_mul_nonneg_right h1.2 hneg
            have hle_prof : (1 + sb * Real.sin t) / 2 * ((1 + sb * Real.sin (2 * t)) / 2) ≤
                p1Profile (-t) := by
              unfold p1Profile
              rw [Real.sin_neg, show 2 * -t = -(2 * t) by ring, Real.sin_neg]
              have ha : sb * Real.sin t ≤ -Real.sin t := by nlinarith
              have hb : sb * Real.sin (2 * t) ≤ -Real.sin (2 * t) := by nlinarith
              nlinarith
            exact le_trans hle_prof (hmax_all (-t))
      · have hle_half : (1 + sb * Real.sin t) / 2 * ((1 + sb * Real.sin (2 * t)) / 2) ≤ 1 / 2 := by
          have ha_lo : -1 ≤ sb * Real.sin t := by
            nlinarith [(abs_le.mp hst_le).1, (abs_le.mp hst_le).2]
          have ha_hi : sb * Real.sin t ≤ 1 := by
            nlinarith [(abs_le.mp hst_le).1, (abs_le.mp hst_le).2]
          have hb_lo : -1 ≤ sb * Real.sin (2 * t) := by
            nlinarith [(abs_le.mp hs2t_le).1, (abs_le.mp hs2t_le).2]
          have hb_hi : sb * Real.sin (2 * t) ≤ 1 := by
            nlinarith [(abs_le.mp hs2t_le).1, (abs_le.mp hs2t_le).2]
          by_cases ha : sb * Real.sin t ≤ 0
          · nlinarith
          · have hb : sb * Real.sin (2 * t) ≤ 0 := by
              by_contra hpos
              exact h1 ⟨by linarith, by linarith⟩
            nlinarith
        linarith
  -- Step 3: Fermat's theorem at the global maximizer `t₀` gives the cubic equation
  have hderiv0 :
      (Real.cos t₀ * (1 + 2 * Real.sin t₀ * Real.cos t₀) +
        (1 + Real.sin t₀) * (2 * (Real.cos t₀ ^ 2 - Real.sin t₀ ^ 2))) / 4 = 0 := by
    have hloc : IsLocalMax p1Profile t₀ :=
      Filter.Eventually.of_forall hmax_all
    have hd := hloc.deriv_eq_zero
    rw [(hasDerivAt_p1Profile t₀).deriv] at hd
    exact hd
  set s := Real.sin t₀
  set c := Real.cos t₀
  set x := p1Profile t₀
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq t₀
  have hx_eq : 4 * x = (1 + s) * (1 + 2 * s * c) := by
    simp only [x, p1Profile, Real.sin_two_mul, s, c]
    ring
  have hc_eq : c = 6 * s ^ 3 + 4 * s ^ 2 - 4 * s - 2 := by
    have hg : c * (1 + 2 * s * c) + (1 + s) * (2 * (c ^ 2 - s ^ 2)) = 0 := by linarith
    linear_combination hg - (2 * s + 2 * (1 + s)) * hsc
  have hnormG : (18 * s ^ 3 + 6 * s ^ 2 - 13 * s - 3) * ((s + 1) * (2 * s ^ 2 - 1)) = 0 := by
    have hsq : c ^ 2 = 1 - s ^ 2 := by linarith
    linear_combination -(c + (6 * s ^ 3 + 4 * s ^ 2 - 4 * s - 2)) * hc_eq + hsq
  have hnot_zero : (s + 1) * (2 * s ^ 2 - 1) ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with hs1 | hs2
    · have hs_val : s = -1 := by linarith
      rw [hs_val] at hx_eq
      linarith
    · have h12sc : 1 + 2 * s * c = 0 := by
        linear_combination 2 * s * hc_eq + (6 * s ^ 2 + 4 * s - 1) * hs2
      rw [h12sc] at hx_eq
      linarith
  have hcubic_s : 18 * s ^ 3 + 6 * s ^ 2 - 13 * s - 3 = 0 :=
    (mul_eq_zero.mp hnormG).resolve_right hnot_zero
  have hx_red : x = 7 / 18 + 14 / 27 * s + 1 / 9 * s ^ 2 := by
    linear_combination
      (1 / 4 : ℝ) * hx_eq + (1 / 2 : ℝ) * s * (1 + s) * hc_eq +
        (5 / 108 + 2 / 9 * s + 1 / 6 * s ^ 2) * hcubic_s
  have hcubic_x : 5832 * x ^ 3 - 6804 * x ^ 2 + 1472 * x - 8 = 0 := by
    rw [hx_red]
    linear_combination (1094 / 27 + 82 / 3 * s + 164 / 27 * s ^ 2 + 4 / 9 * s ^ 3) * hcubic_s
  -- Step 4: monotonicity of the cubic on `[85/100, ∞)` gives uniqueness and numerical bounds
  have hlo : (882384 : ℝ) / 1000000 < x := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hmono := p1Cubic_strictMono_on (le_of_lt hx_gt) hlt
      rw [hcubic_x] at hmono
      norm_num at hmono
    · rw [heq] at hcubic_x
      norm_num at hcubic_x
  have hhi : x < (882386 : ℝ) / 1000000 := by
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hlt | heq
    · have hmono := p1Cubic_strictMono_on (by norm_num : (85 : ℝ) / 100 ≤ 882386 / 1000000) hlt
      rw [hcubic_x] at hmono
      norm_num at hmono
    · rw [← heq] at hcubic_x
      norm_num at hcubic_x
  have hlargest : ∀ r : ℝ, 5832 * r ^ 3 - 6804 * r ^ 2 + 1472 * r - 8 = 0 → r ≤ x := by
    intro r hr
    by_contra hgt
    push Not at hgt
    have hmono := p1Cubic_strictMono_on (le_of_lt hx_gt) hgt
    linarith
  exact ⟨x, hgreatest, hcubic_x, hlargest, hlo, hhi⟩

/-! ### Theorem 3: Depth-2 QAOA (`thm:qaoa-p2-linear`, `main.tex:395-437`) -/

/-- **Theorem 3** (`thm:qaoa-p2-linear`, `main.tex:395-437`): for the linear Ising model with
coefficients `a = (3) = (1, 2, 3)` and QAOA depth `p = 2`, `Pr_opt(a, γ, β) < 1` for all
`γ, β : Fin 2 → ℝ`. -/
theorem qaoaOptProb_p2_lt_one (γ β : Fin 2 → ℝ) :
    qaoaOptProb (consecCoeffs 3) γ β < 1 := by
  by_contra hnot
  have heq : qaoaOptProb (consecCoeffs 3) γ β = 1 :=
    le_antisymm (qaoaOptProb_le_one _ _ _) (not_lt.mp hnot)
  have hprob1 : singleQubitOptProb 1 γ β = 1 := by
    have h := singleQubitOptProb_eq_one_of_qaoaOptProb_eq_one heq 0
    have hc : consecCoeffs 3 0 = 1 := by norm_num [consecCoeffs]
    rwa [hc] at h
  have hprob2 : singleQubitOptProb 2 γ β = 1 := by
    have h := singleQubitOptProb_eq_one_of_qaoaOptProb_eq_one heq 1
    have hc : consecCoeffs 3 1 = 2 := by norm_num [consecCoeffs]
    rwa [hc] at h
  have hprob3 : singleQubitOptProb 3 γ β = 1 := by
    have h := singleQubitOptProb_eq_one_of_qaoaOptProb_eq_one heq 2
    have hc : consecCoeffs 3 2 = 3 := by norm_num [consecCoeffs]
    rwa [hc] at h
  rw [singleQubitOptProb_eq_norm_apply_sq] at hprob1 hprob2 hprob3
  -- Step 1: derive the inner-product constraint for any pair `(1, ℓ)` (`ℓ ∈ {2, 3}`)
  have hpair : ∀ (ℓ : ℝ), ‖(singleQubitState ℓ γ β).ofLp false‖ ^ 2 = 1 →
      Real.sin (2 * β 0) * Real.sin (2 * γ 0) =
        Real.sin (2 * β 0) * Real.sin (2 * γ 0 * ℓ) := by
    intro ℓ hprobℓ
    have hnorm_in : ‖inner ℂ (singleQubitState 1 γ β) (singleQubitState ℓ γ β)‖ = 1 :=
      norm_inner_eq_one_of_ket_false_prob_one
        (norm_singleQubitState 1 γ β) (norm_singleQubitState ℓ γ β) hprob1 hprobℓ
    let φ₁ := singleQubitState 1 (fun _ : Fin 1 => γ 0) (fun _ : Fin 1 => β 0)
    let φℓ := singleQubitState ℓ (fun _ : Fin 1 => γ 0) (fun _ : Fin 1 => β 0)
    have hcancel : inner ℂ (singleQubitState 1 γ β) (singleQubitState ℓ γ β) =
        inner ℂ φ₁ (WithLp.toLp 2 (rzGate (2 * γ 1 * (ℓ - 1)) *ᵥ φℓ.ofLp)) := by
      rw [singleQubitState_two 1, singleQubitState_two ℓ, inner_mulVec_mulVec]
      have hmat : (rxGate (2 * β 1) * rzGate (2 * γ 1 * 1))ᴴ *
          (rxGate (2 * β 1) * rzGate (2 * γ 1 * ℓ)) = rzGate (2 * γ 1 * (ℓ - 1)) := by
        rw [Matrix.conjTranspose_mul, rxGate_conjTranspose, rzGate_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc (rxGate (-(2 * β 1))), rxGate_mul, neg_add_cancel, rxGate_zero,
          Matrix.one_mul, rzGate_mul]
        congr 1
        ring
      rw [hmat]
    rw [hcancel] at hnorm_in
    have hsq_eq := norm_apply_false_sq_eq_of_norm_inner_rz_eq_one
      (norm_singleQubitState 1 (fun _ : Fin 1 => γ 0) (fun _ : Fin 1 => β 0))
      (norm_singleQubitState ℓ (fun _ : Fin 1 => γ 0) (fun _ : Fin 1 => β 0))
      (2 * γ 1 * (ℓ - 1)) hnorm_in
    have h1_val : ‖φ₁.ofLp false‖ ^ 2 = (1 + Real.sin (2 * β 0) * Real.sin (2 * γ 0)) / 2 := by
      simpa [φ₁, singleQubitOptProb_eq_norm_apply_sq, mul_one] using
        singleQubitOptProb_one_eq 1 (fun _ : Fin 1 => γ 0) (fun _ : Fin 1 => β 0)
    have hℓ_val : ‖φℓ.ofLp false‖ ^ 2 = (1 + Real.sin (2 * β 0) * Real.sin (2 * γ 0 * ℓ)) / 2 := by
      simpa [φℓ, singleQubitOptProb_eq_norm_apply_sq] using
        singleQubitOptProb_one_eq ℓ (fun _ : Fin 1 => γ 0) (fun _ : Fin 1 => β 0)
    linarith
  have h12 : Real.sin (2 * β 0) * Real.sin (2 * γ 0) =
      Real.sin (2 * β 0) * Real.sin (4 * γ 0) := by
    have h := hpair 2 hprob2
    rwa [show 2 * γ 0 * 2 = 4 * γ 0 by ring] at h
  have h13 : Real.sin (2 * β 0) * Real.sin (2 * γ 0) =
      Real.sin (2 * β 0) * Real.sin (6 * γ 0) := by
    have h := hpair 3 hprob3
    rwa [show 2 * γ 0 * 3 = 6 * γ 0 by ring] at h
  -- Step 2: Case 1 — `sin(2 β₀) = 0`, reducing to depth `p = 1` (Theorem 2)
  by_cases hsin_b : Real.sin (2 * β 0) = 0
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_b
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · -- `2 β₀ = 2 m π`, so `RX(2 β₀) = (-1)^m • I`
      have hred : ∀ ℓ : ℝ, ‖(singleQubitState ℓ γ β).ofLp false‖ ^ 2 =
          singleQubitOptProb ℓ (fun _ : Fin 1 => γ 0 + γ 1) (fun _ : Fin 1 => β 1) := by
        intro ℓ
        rw [singleQubitOptProb_eq_norm_apply_sq]
        have hrx : rxGate (2 * β 0) = ((-1 : ℂ) ^ m) • (1 : Matrix Bool Bool ℂ) := by
          rw [← hk, show ((m + m : ℤ) : ℝ) * Real.pi = 2 * (m : ℝ) * Real.pi by push_cast; ring,
            rxGate_two_mul_pi_int]
        have hst : singleQubitState ℓ γ β =
            ((-1 : ℂ) ^ m) •
              singleQubitState ℓ (fun _ : Fin 1 => γ 0 + γ 1) (fun _ : Fin 1 => β 1) := by
          ext b
          rw [singleQubitState_two, singleQubitState_one, singleQubitState_one]
          change ((rxGate (2 * β 1) * rzGate (2 * γ 1 * ℓ)) *ᵥ
            ((rxGate (2 * β 0) * rzGate (2 * γ 0 * ℓ)) *ᵥ ketPlus.ofLp)) b =
            ((-1 : ℂ) ^ m) * ((rxGate (2 * β 1) * rzGate (2 * (γ 0 + γ 1) * ℓ)) *ᵥ ketPlus.ofLp) b
          rw [hrx, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, Matrix.mulVec_smul,
            Matrix.mulVec_mulVec, Matrix.mul_assoc, rzGate_mul]
          simp only [Pi.smul_apply, smul_eq_mul]
          congr 2
          congr 2
          ring
        rw [hst, WithLp.ofLp_smul]
        simp [norm_zpow, _root_.one_zpow]
      have hcontra :
          qaoaOptProb (consecCoeffs 2) (fun _ : Fin 1 => γ 0 + γ 1) (fun _ : Fin 1 => β 1) = 1 := by
        rw [qaoaOptProb_eq_prod, Fin.prod_univ_two]
        simp only [consecCoeffs, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          zero_add, one_add_one_eq_two]
        rw [← hred 1, ← hred 2, hprob1, hprob2, mul_one]
      exact absurd hcontra (ne_of_lt (qaoaOptProb_p1_lt_one _ _))
    · -- `2 β₀ = (2 m + 1) π`, so `RX(2 β₀) = (-i)(-1)^m • X` and `X RZ(θ) |+⟩ = RZ(-θ) |+⟩`
      have hred : ∀ ℓ : ℝ, ‖(singleQubitState ℓ γ β).ofLp false‖ ^ 2 =
          singleQubitOptProb ℓ (fun _ : Fin 1 => γ 1 - γ 0) (fun _ : Fin 1 => β 1) := by
        intro ℓ
        rw [singleQubitOptProb_eq_norm_apply_sq]
        have hrx : rxGate (2 * β 0) = (-Complex.I * (-1 : ℂ) ^ m) • pauliX := by
          rw [← hk, show ((2 * m + 1 : ℤ) : ℝ) * Real.pi =
            (2 * (m : ℝ) + 1) * Real.pi by push_cast; ring, rxGate_odd_pi_int]
        have hst : singleQubitState ℓ γ β =
            (-Complex.I * (-1 : ℂ) ^ m) •
              singleQubitState ℓ (fun _ : Fin 1 => γ 1 - γ 0) (fun _ : Fin 1 => β 1) := by
          ext b
          rw [singleQubitState_two, singleQubitState_one, singleQubitState_one]
          change ((rxGate (2 * β 1) * rzGate (2 * γ 1 * ℓ)) *ᵥ
            ((rxGate (2 * β 0) * rzGate (2 * γ 0 * ℓ)) *ᵥ ketPlus.ofLp)) b =
            (-Complex.I * (-1 : ℂ) ^ m) *
              ((rxGate (2 * β 1) * rzGate (2 * (γ 1 - γ 0) * ℓ)) *ᵥ ketPlus.ofLp) b
          rw [hrx, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_smul, pauliX_mul_rzGate,
            ← Matrix.mulVec_mulVec ketPlus.ofLp _ pauliX, pauliX_mulVec_ketPlus,
            Matrix.mulVec_mulVec, Matrix.mul_assoc, rzGate_mul]
          simp only [Pi.smul_apply, smul_eq_mul]
          congr 2
          congr 2
          ring
        rw [hst, WithLp.ofLp_smul]
        simp [norm_zpow, _root_.one_zpow]
      have hcontra :
          qaoaOptProb (consecCoeffs 2) (fun _ : Fin 1 => γ 1 - γ 0) (fun _ : Fin 1 => β 1) = 1 := by
        rw [qaoaOptProb_eq_prod, Fin.prod_univ_two]
        simp only [consecCoeffs, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          zero_add, one_add_one_eq_two]
        rw [← hred 1, ← hred 2, hprob1, hprob2, mul_one]
      exact absurd hcontra (ne_of_lt (qaoaOptProb_p1_lt_one _ _))
  -- Step 3: Case 2 — `sin(2 γ₀) = 0`
  by_cases hsin_g : Real.sin (2 * γ 0) = 0
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_g
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · -- `2 γ₀ = 2 m π`: `RZ(2 γ₀ ℓ) = (-1)^(m ℓ) • I` and `RX(2 β₀) |+⟩ = e^{-i β₀} |+⟩`
      have hred : ∀ (r : ℕ), ‖(singleQubitState (r : ℝ) γ β).ofLp false‖ ^ 2 =
          singleQubitOptProb (r : ℝ) (fun _ : Fin 1 => γ 1) (fun _ : Fin 1 => β 1) := by
        intro r
        rw [singleQubitOptProb_eq_norm_apply_sq]
        have hrz : rzGate (2 * γ 0 * (r : ℝ)) =
            ((-1 : ℂ) ^ (m * (r : ℤ))) • (1 : Matrix Bool Bool ℂ) := by
          rw [← hk, show ((m + m : ℤ) : ℝ) * Real.pi * (r : ℝ) =
            2 * ((m * (r : ℤ) : ℤ) : ℝ) * Real.pi by push_cast; ring, rzGate_two_mul_pi_int]
        have hst : singleQubitState (r : ℝ) γ β =
            ((-1 : ℂ) ^ (m * (r : ℤ)) * Complex.exp (-(Complex.I * (β 0 : ℂ)))) •
              singleQubitState (r : ℝ) (fun _ : Fin 1 => γ 1) (fun _ : Fin 1 => β 1) := by
          ext b
          rw [singleQubitState_two, singleQubitState_one, singleQubitState_one]
          change ((rxGate (2 * β 1) * rzGate (2 * γ 1 * (r : ℝ))) *ᵥ
            ((rxGate (2 * β 0) * rzGate (2 * γ 0 * (r : ℝ))) *ᵥ ketPlus.ofLp)) b =
            ((-1 : ℂ) ^ (m * (r : ℤ)) * Complex.exp (-(Complex.I * (β 0 : ℂ)))) *
              ((rxGate (2 * β 1) * rzGate (2 * γ 1 * (r : ℝ))) *ᵥ ketPlus.ofLp) b
          rw [hrz, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, rxGate_mulVec_ketPlus,
            Matrix.mulVec_smul, Matrix.mulVec_smul]
          simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [hst, WithLp.ofLp_smul]
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_zpow, norm_neg, norm_one,
          _root_.one_zpow, one_mul,
          show -(Complex.I * (β 0 : ℂ)) = ((-β 0 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hcontra :
          qaoaOptProb (consecCoeffs 2) (fun _ : Fin 1 => γ 1) (fun _ : Fin 1 => β 1) = 1 := by
        rw [qaoaOptProb_eq_prod, Fin.prod_univ_two]
        simp only [consecCoeffs, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          zero_add, one_add_one_eq_two]
        have h1' : singleQubitOptProb 1 (fun _ : Fin 1 => γ 1) (fun _ : Fin 1 => β 1) = 1 := by
          have := hred 1
          norm_num at this
          linarith
        have h2' : singleQubitOptProb 2 (fun _ : Fin 1 => γ 1) (fun _ : Fin 1 => β 1) = 1 := by
          have := hred 2
          norm_num at this
          linarith
        rw [h1', h2', mul_one]
      exact absurd hcontra (ne_of_lt (qaoaOptProb_p1_lt_one _ _))
    · -- `2 γ₀ = (2 m + 1) π`: qubit 1 enters layer 2 as `|-⟩`, qubit 2 enters layer 2 as `|+⟩`
      have hq1 : Real.sin (2 * β 1) * Real.sin (2 * γ 1) = -1 := by
        have hrz1 : rzGate (2 * γ 0 * 1) = (-Complex.I * (-1 : ℂ) ^ m) • pauliZ := by
          rw [mul_one, ← hk, show ((2 * m + 1 : ℤ) : ℝ) * Real.pi =
            (2 * (m : ℝ) + 1) * Real.pi by push_cast; ring, rzGate_odd_pi_int]
        have hrz_pi : pauliZ = Complex.I • rzGate Real.pi := by
          have h := rzGate_odd_pi_int 0
          simp only [Int.cast_zero, mul_zero, zero_add, one_mul, zpow_zero] at h
          rw [h, smul_smul, mul_one]
          have hI2 : Complex.I * -Complex.I = 1 := by
            rw [mul_neg, ← sq, Complex.I_sq, neg_neg]
          rw [hI2, one_smul]
        have hst1 : singleQubitState 1 γ β =
            ((-Complex.I * (-1 : ℂ) ^ m) * Complex.exp (Complex.I * (β 0 : ℂ)) * Complex.I) •
              WithLp.toLp 2
                ((rxGate (2 * β 1) * rzGate (2 * (γ 1 + Real.pi / 2))) *ᵥ ketPlus.ofLp) := by
          ext b
          rw [singleQubitState_two, singleQubitState_one]
          change ((rxGate (2 * β 1) * rzGate (2 * γ 1 * 1)) *ᵥ
            ((rxGate (2 * β 0) * rzGate (2 * γ 0 * 1)) *ᵥ ketPlus.ofLp)) b =
            ((-Complex.I * (-1 : ℂ) ^ m) * Complex.exp (Complex.I * (β 0 : ℂ)) * Complex.I) *
              ((rxGate (2 * β 1) * rzGate (2 * (γ 1 + Real.pi / 2))) *ᵥ ketPlus.ofLp) b
          rw [hrz1, Matrix.mul_smul, Matrix.smul_mulVec,
            ← Matrix.mulVec_mulVec ketPlus.ofLp (rxGate (2 * β 0)) pauliZ, pauliZ_mulVec_ketPlus,
            rxGate_mulVec_ketMinus, Matrix.mulVec_smul, Matrix.mulVec_smul,
            ← pauliZ_mulVec_ketPlus, hrz_pi, Matrix.smul_mulVec, Matrix.mulVec_smul,
            Matrix.mulVec_mulVec, Matrix.mul_assoc, rzGate_mul,
            show 2 * γ 1 * 1 + Real.pi = 2 * (γ 1 + Real.pi / 2) by ring]
          simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
        have hval1 : ‖(singleQubitState 1 γ β).ofLp false‖ ^ 2 =
            (1 - Real.sin (2 * β 1) * Real.sin (2 * γ 1)) / 2 := by
          rw [hst1, WithLp.ofLp_smul]
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_I, norm_zpow,
            norm_one, _root_.one_zpow, one_mul, mul_one,
            mul_comm Complex.I (β 0 : ℂ), Complex.norm_exp_ofReal_mul_I]
          rw [norm_sq_rx_rz_ketPlus,
            show 2 * (γ 1 + Real.pi / 2) = 2 * γ 1 + Real.pi by ring, Real.sin_add_pi]
          ring
        linarith
      have hq2 : Real.sin (2 * β 1) * Real.sin (4 * γ 1) = 1 := by
        have hrz2 : rzGate (2 * γ 0 * 2) = ((-1 : ℂ) ^ (2 * m + 1)) • (1 : Matrix Bool Bool ℂ) := by
          rw [← hk, show ((2 * m + 1 : ℤ) : ℝ) * Real.pi * 2 =
            2 * ((2 * m + 1 : ℤ) : ℝ) * Real.pi by ring, rzGate_two_mul_pi_int]
        have hst2 : singleQubitState 2 γ β =
            ((-1 : ℂ) ^ (2 * m + 1) * Complex.exp (-(Complex.I * (β 0 : ℂ)))) •
              WithLp.toLp 2 ((rxGate (2 * β 1) * rzGate (2 * (2 * γ 1))) *ᵥ ketPlus.ofLp) := by
          ext b
          rw [singleQubitState_two, singleQubitState_one]
          change ((rxGate (2 * β 1) * rzGate (2 * γ 1 * 2)) *ᵥ
            ((rxGate (2 * β 0) * rzGate (2 * γ 0 * 2)) *ᵥ ketPlus.ofLp)) b =
            ((-1 : ℂ) ^ (2 * m + 1) * Complex.exp (-(Complex.I * (β 0 : ℂ)))) *
              ((rxGate (2 * β 1) * rzGate (2 * (2 * γ 1))) *ᵥ ketPlus.ofLp) b
          rw [hrz2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, rxGate_mulVec_ketPlus,
            Matrix.mulVec_smul, Matrix.mulVec_smul, show 2 * γ 1 * 2 = 2 * (2 * γ 1) by ring]
          simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
        have hval2 : ‖(singleQubitState 2 γ β).ofLp false‖ ^ 2 =
            (1 + Real.sin (2 * β 1) * Real.sin (4 * γ 1)) / 2 := by
          rw [hst2, WithLp.ofLp_smul]
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_zpow, norm_neg, norm_one,
            _root_.one_zpow, one_mul,
            show -(Complex.I * (β 0 : ℂ)) = ((-β 0 : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
          rw [norm_sq_rx_rz_ketPlus, show 2 * (2 * γ 1) = 4 * γ 1 by ring]
        linarith
      have hsin_sq : Real.sin (2 * γ 1) ^ 2 = 1 := by
        have h1 : Real.sin (2 * β 1) ^ 2 ≤ 1 := by
          nlinarith [Real.sin_sq_add_cos_sq (2 * β 1), sq_nonneg (Real.cos (2 * β 1))]
        have h2 : Real.sin (2 * γ 1) ^ 2 ≤ 1 := by
          nlinarith [Real.sin_sq_add_cos_sq (2 * γ 1), sq_nonneg (Real.cos (2 * γ 1))]
        have hprod : Real.sin (2 * β 1) ^ 2 * Real.sin (2 * γ 1) ^ 2 = 1 := by
          rw [← mul_pow, hq1]; norm_num
        nlinarith [sq_nonneg (Real.sin (2 * β 1)), sq_nonneg (Real.sin (2 * γ 1))]
      have hcos0 : Real.cos (2 * γ 1) = 0 := by
        have : Real.cos (2 * γ 1) ^ 2 = 0 := by linarith [Real.sin_sq_add_cos_sq (2 * γ 1)]
        exact sq_eq_zero_iff.mp this
      have hsin4 : Real.sin (4 * γ 1) = 0 := by
        rw [show 4 * γ 1 = 2 * (2 * γ 1) by ring, Real.sin_two_mul, hcos0]
        ring
      rw [hsin4, mul_zero] at hq2
      norm_num at hq2
  -- Step 4: Case 3 — `sin(2 β₀) ≠ 0` and `sin(2 γ₀) ≠ 0`
  have hs12 : Real.sin (2 * γ 0) = Real.sin (4 * γ 0) := mul_left_cancel₀ hsin_b h12
  have hs13 : Real.sin (2 * γ 0) = Real.sin (6 * γ 0) := mul_left_cancel₀ hsin_b h13
  have hs12' : Real.sin (2 * γ 0) = 2 * Real.sin (2 * γ 0) * Real.cos (2 * γ 0) := by
    rw [← Real.sin_two_mul, show 2 * (2 * γ 0) = 4 * γ 0 by ring, hs12]
  have hcos_half : Real.cos (2 * γ 0) = 1 / 2 := by
    have hmul : Real.sin (2 * γ 0) * (2 * Real.cos (2 * γ 0) - 1) = 0 := by linarith
    have h0 := (mul_eq_zero.mp hmul).resolve_left hsin_g
    linarith
  have hsin6 : Real.sin (6 * γ 0) = 0 := by
    rw [show 6 * γ 0 = 3 * (2 * γ 0) by ring, Real.sin_three_mul]
    have hsin_sq : Real.sin (2 * γ 0) ^ 2 = 3 / 4 := by
      have := Real.sin_sq_add_cos_sq (2 * γ 0)
      rw [hcos_half] at this
      linarith
    calc 3 * Real.sin (2 * γ 0) - 4 * Real.sin (2 * γ 0) ^ 3
        = Real.sin (2 * γ 0) * (3 - 4 * Real.sin (2 * γ 0) ^ 2) := by ring
      _ = Real.sin (2 * γ 0) * (3 - 4 * (3 / 4)) := by rw [hsin_sq]
      _ = 0 := by ring
  rw [hsin6] at hs13
  exact hsin_g hs13

/-- Theorem 3 stated directly on `![1, 2, 3]`. -/
theorem qaoaOptProb_p2_vec_lt_one (γ β : Fin 2 → ℝ) :
    qaoaOptProb (![1, 2, 3] : Fin 3 → ℝ) γ β < 1 := by
  rw [← consecCoeffs_three_eq]
  exact qaoaOptProb_p2_lt_one γ β

/-- Corollary of Theorems 1 and 3: `p = 2` QAOA requires exponential oracle-optimal runtime on the
repeated family `(1, 2, 3)^k`. -/
theorem exponential_runtime_p2 :
    ∃ B : ℝ, 1 < B ∧
      ∀ (k : ℕ) (γ β : Fin 2 → ℝ),
        qaoaOptProb (repeatCoeffs (consecCoeffs 3) k) γ β ≤ (B⁻¹) ^ (k * 3) ∧
        ENNReal.ofReal (B ^ (k * 3)) ≤
          expectedSamplesENNReal (repeatCoeffs (consecCoeffs 3) k) γ β ∧
        (0 < qaoaOptProb (repeatCoeffs (consecCoeffs 3) k) γ β →
          B ^ (k * 3) ≤ (qaoaOptProb (repeatCoeffs (consecCoeffs 3) k) γ β)⁻¹) :=
  exponential_runtime_of_commensurable (by norm_num) (isCommensurable_consecCoeffs 3)
    qaoaOptProb_p2_lt_one

/-! ### Conjecture 1 (`conjecture`, `main.tex:441-444`) -/

/-- **Conjecture 1** (`conjecture`, `main.tex:441-444`): for `p` QAOA layers, there exists a
positive coefficient vector `a : Fin (p + 1) → ℝ` with `p + 1` distinct entries such that
`Pr_opt(a, γ, β) < 1` for all `γ, β : Fin p → ℝ`. -/
def QaoaLinearConjecture (p : ℕ) : Prop :=
  ∃ a : Fin (p + 1) → ℝ,
    (∀ i, 0 < a i) ∧ Function.Injective a ∧ ∀ γ β : Fin p → ℝ, qaoaOptProb a γ β < 1

/-- Commensurable form of Conjecture 1, guaranteeing exponential oracle-optimal runtime for
`p`-layer QAOA via Theorem 1 (`main.tex:505`). -/
def CommensurableQaoaLinearConjecture (p : ℕ) : Prop :=
  ∃ a : Fin (p + 1) → ℝ,
    (∀ i, 0 < a i) ∧ Function.Injective a ∧ IsCommensurable a ∧
      ∀ γ β : Fin p → ℝ, qaoaOptProb a γ β < 1

/-- Conjecture 1 holds for `p = 0`. -/
theorem qaoaLinearConjecture_zero : QaoaLinearConjecture 0 := by
  refine ⟨consecCoeffs 1, consecCoeffs_pos 1, consecCoeffs_injective 1, fun γ β => ?_⟩
  rw [qaoaOptProb_eq_prod, Fin.prod_univ_one, singleQubitOptProb_eq_norm_apply_sq,
    singleQubitState_zero, ketPlus_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  norm_num

/-- Conjecture 1 (and its commensurable strengthening) holds for `p = 1` (Theorem 2). -/
theorem commensurableQaoaLinearConjecture_one : CommensurableQaoaLinearConjecture 1 :=
  ⟨consecCoeffs 2, consecCoeffs_pos 2, consecCoeffs_injective 2,
    isCommensurable_consecCoeffs 2, qaoaOptProb_p1_lt_one⟩

/-- Conjecture 1 holds for `p = 1` (Theorem 2). -/
theorem qaoaLinearConjecture_one : QaoaLinearConjecture 1 :=
  let ⟨a, hpos, hinj, _, hlt⟩ := commensurableQaoaLinearConjecture_one
  ⟨a, hpos, hinj, hlt⟩

/-- Conjecture 1 (and its commensurable strengthening) holds for `p = 2` (Theorem 3). -/
theorem commensurableQaoaLinearConjecture_two : CommensurableQaoaLinearConjecture 2 :=
  ⟨consecCoeffs 3, consecCoeffs_pos 3, consecCoeffs_injective 3,
    isCommensurable_consecCoeffs 3, qaoaOptProb_p2_lt_one⟩

/-- Conjecture 1 holds for `p = 2` (Theorem 3). -/
theorem qaoaLinearConjecture_two : QaoaLinearConjecture 2 :=
  let ⟨a, hpos, hinj, _, hlt⟩ := commensurableQaoaLinearConjecture_two
  ⟨a, hpos, hinj, hlt⟩

/-- If `CommensurableQaoaLinearConjecture p` holds, then there exists a positive linear Ising
instance `a` of size `p + 1` whose repeated family `a^k` exhibits exponential oracle-optimal
runtime for `p`-layer QAOA (`main.tex:505`). -/
theorem exponential_runtime_of_commensurableConjecture {p : ℕ}
    (hconj : CommensurableQaoaLinearConjecture p) :
    ∃ (a : Fin (p + 1) → ℝ) (B : ℝ),
      (∀ i, 0 < a i) ∧ 1 < B ∧
      ∀ (k : ℕ) (γ β : Fin p → ℝ),
        qaoaOptProb (repeatCoeffs a k) γ β ≤ (B⁻¹) ^ (k * (p + 1)) ∧
        ENNReal.ofReal (B ^ (k * (p + 1))) ≤
          expectedSamplesENNReal (repeatCoeffs a k) γ β := by
  obtain ⟨a, hpos, _, hcomm, hlt⟩ := hconj
  obtain ⟨B, hB, hbound⟩ := exponential_runtime_of_commensurable (Nat.succ_pos p) hcomm hlt
  exact ⟨a, B, hpos, hB, fun k γ β => ⟨(hbound k γ β).1, (hbound k γ β).2.1⟩⟩

/-! ### Linear-time `n`-gate quantum circuit for linear Ising models (Figure 3) -/

/-- Wire placement embedding for the `j`-th CNOT gate in Figure 3 (`main.tex:510-528`), where
wire `j` holds the sign bit of `a_j` and wire `n + j` is the `j`-th output qubit. -/
def signCnotWires (n : ℕ) (j : Fin n) : Fin 2 ↪ Fin (n + n) where
  toFun i := if i = 0 then Fin.castAdd n j else Fin.natAdd n j
  inj' := by
    intro u v h
    match u, v with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ =>
      exfalso
      have hv : (Fin.castAdd n j).val = (Fin.natAdd n j).val := congr_arg Fin.val h
      rw [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    | ⟨1, _⟩, ⟨0, _⟩ =>
      exfalso
      have hv : (Fin.natAdd n j).val = (Fin.castAdd n j).val := congr_arg Fin.val h
      rw [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega

/-- The `n`-gate CNOT quantum circuit computing the optimal assignment of an `n`-variable linear
Ising model from the sign bits of the coefficients (Figure 3, `main.tex:510-528`). -/
noncomputable def linearIsingSignCircuit (n : ℕ) : Cslib.Quantum.Circuit (n + n) :=
  List.ofFn fun j : Fin n => PlacedGate.mk 2 Gate.cnot (signCnotWires n j)

/-- Figure 3's circuit has exactly `n` gates (`main.tex:507`). -/
theorem linearIsingSignCircuit_length (n : ℕ) :
    (linearIsingSignCircuit n).length = n := by
  simp [linearIsingSignCircuit]

/-- Figure 3's circuit uses only `CNOT` gates. -/
theorem linearIsingSignCircuit_isOver_cnot (n : ℕ) :
    Cslib.Quantum.Circuit.IsOver {⟨2, Gate.cnot⟩} (linearIsingSignCircuit n) := by
  intro g hg
  simp only [linearIsingSignCircuit, List.mem_ofFn] at hg
  obtain ⟨j, rfl⟩ := hg
  simp

/-- Action of a single placed CNOT gate from `signCnotWires n j` on a computational basis state. -/
private theorem eval_signCnot_ket (n : ℕ) (j : Fin n) (x : Fin (n + n) → Bool) :
    (PlacedGate.mk 2 Gate.cnot (signCnotWires n j)).eval (ket x) =
      ket (Function.update x (Fin.natAdd n j) (x (Fin.natAdd n j) ^^ x (Fin.castAdd n j))) := by
  unfold Gate.cnot Gate.ofInvolutive
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext q
  have h0 : signCnotWires n j 0 = Fin.castAdd n j := rfl
  have h1 : signCnotWires n j 1 = Fin.natAdd n j := rfl
  by_cases hq0 : q = signCnotWires n j 0
  · subst hq0
    rw [splitEquiv_symm_apply_wire]
    have hne : signCnotWires n j 0 ≠ Fin.natAdd n j := by
      intro h
      have hv := congr_arg Fin.val h
      rw [h0] at hv
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk]
    rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_of_ne hne]
    rfl
  · by_cases hq1 : q = signCnotWires n j 1
    · subst hq1
      rw [splitEquiv_symm_apply_wire]
      dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk]
      rw [Function.update_self, h1, Function.update_self]
      simp only [Function.comp_apply, h0, h1]
    · have hnot : ¬∃ i : Fin 2, signCnotWires n j i = q := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hq0 hi.symm
        · exact hq1 hi.symm
      rw [splitEquiv_symm_apply_of_not _ _ _ _ hnot, splitEquiv_apply_snd,
        Function.update_of_ne (by rwa [← h1])]

/-- Running Figure 3's `n`-gate CNOT circuit on input `Fin.append s (fun _ => false)` (sign bits
`s` in the first `n` qubits and `|0⟩` in the `n` output qubits) produces the exact state
`|s, s⟩`, and in particular copies `optSpinBit a` into the output register with probability `1`
(`main.tex:507-528`). -/
theorem linearIsingSignCircuit_run (n : ℕ) (s : Fin n → Bool) :
    Cslib.Quantum.Circuit.run (linearIsingSignCircuit n) (Fin.append s fun _ => false) =
      ket (Fin.append s s) := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ n),
      Cslib.Quantum.Circuit.eval
          ((List.finRange k).map fun i =>
            PlacedGate.mk 2 Gate.cnot (signCnotWires n ⟨i.val, lt_of_lt_of_le i.isLt hk⟩))
          (ket (Fin.append s fun _ => false)) =
        ket (Fin.append s fun j : Fin n => if j.val < k then s j else false) := by
    intro k hk
    induction k with
    | zero =>
      simp [Cslib.Quantum.Circuit.eval_nil]
    | succ k ih =>
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      have hrange : List.finRange (k + 1) =
          (List.finRange k).map Fin.castSucc ++ [Fin.last k] :=
        List.finRange_succ_last
      rw [hrange, List.map_append, List.map_map, Cslib.Quantum.Circuit.eval_append]
      have hcomp :
          ((fun i : Fin (k + 1) =>
              PlacedGate.mk 2 Gate.cnot (signCnotWires n ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) ∘
            Fin.castSucc) =
          fun i : Fin k =>
            PlacedGate.mk 2 Gate.cnot (signCnotWires n ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩) :=
        rfl
      rw [hcomp, ih hk_le, List.map_singleton, Cslib.Quantum.Circuit.eval_cons,
        Cslib.Quantum.Circuit.eval_nil, eval_signCnot_ket]
      have hlast : (⟨(Fin.last k).val, lt_of_lt_of_le (Fin.last k).isLt hk⟩ : Fin n) = ⟨k, hk⟩ :=
        Fin.ext rfl
      rw [hlast]
      congr 1
      funext q
      refine Fin.addCases (fun i => ?_) (fun j => ?_) q
      · have hne : Fin.castAdd n i ≠ Fin.natAdd n ⟨k, hk⟩ := by
          intro h
          have hv := congr_arg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          omega
        rw [Function.update_of_ne hne, Fin.append_left, Fin.append_left]
      · by_cases hj : j = ⟨k, hk⟩
        · subst hj
          rw [Function.update_self, Fin.append_right, Fin.append_left, Fin.append_right]
          simp
        · have hne : Fin.natAdd n j ≠ Fin.natAdd n ⟨k, hk⟩ := fun h =>
            hj (Fin.ext (by
              have hv := congr_arg Fin.val h
              rw [Fin.val_natAdd, Fin.val_natAdd] at hv
              omega))
          have hval_ne : j.val ≠ k := fun h => hj (Fin.ext h)
          have hiff : j.val < k + 1 ↔ j.val < k := by omega
          rw [Function.update_of_ne hne, Fin.append_right, Fin.append_right]
          simp [hiff]
  have heq_list : linearIsingSignCircuit n =
      (List.finRange n).map fun i =>
        PlacedGate.mk 2 Gate.cnot (signCnotWires n ⟨i.val, lt_of_lt_of_le i.isLt le_rfl⟩) := by
    simp [linearIsingSignCircuit, List.ofFn_eq_map]
  rw [Cslib.Quantum.Circuit.run, heq_list, hprefix n le_rfl]
  congr 1
  funext q
  refine Fin.addCases (fun i => ?_) (fun j => ?_) q
  · rw [Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right]
    simp [j.isLt]

/-- Measuring the final state of Figure 3's circuit on the sign bits `optSpinBit a` yields
`(optSpinBit a, optSpinBit a)` with probability `1`. -/
theorem linearIsingSignCircuit_measure_opt {n : ℕ} (a : Fin n → ℝ) :
    Cslib.Quantum.Circuit.measure (linearIsingSignCircuit n)
      (Fin.append (optSpinBit a) fun _ => false)
      (Fin.append (optSpinBit a) (optSpinBit a)) = 1 := by
  rw [Cslib.Quantum.Circuit.measure_apply, linearIsingSignCircuit_run, ket_apply]
  simp

/-! ### Joint non-vacuity witnesses for Theorem 1 hypotheses -/

/-- Unconditional joint-hypothesis non-vacuity witness for Theorem 1 (`p = 1`, `m = 2`,
`a = (1, 2)`): all entries are positive, `a` is commensurable, and `Pr_opt(a, γ, β) < 1` holds
uniformly below `1`. -/
theorem nonvacuity_theorem1_p1 :
    (∀ i : Fin 2, 0 < consecCoeffs 2 i) ∧
      IsCommensurable (consecCoeffs 2) ∧
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ γ β : Fin 1 → ℝ, qaoaOptProb (consecCoeffs 2) γ β ≤ q :=
  ⟨consecCoeffs_pos 2, isCommensurable_consecCoeffs 2,
    exists_uniform_bound_of_commensurable (isCommensurable_consecCoeffs 2) qaoaOptProb_p1_lt_one⟩

/-- Unconditional joint-hypothesis non-vacuity witness for Theorem 1 (`p = 2`, `m = 3`,
`a = (1, 2, 3)`): all entries are positive, `a` is commensurable, and `Pr_opt(a, γ, β) < 1` holds
uniformly below `1`. -/
theorem nonvacuity_theorem1_p2 :
    (∀ i : Fin 3, 0 < consecCoeffs 3 i) ∧
      IsCommensurable (consecCoeffs 3) ∧
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ γ β : Fin 2 → ℝ, qaoaOptProb (consecCoeffs 3) γ β ≤ q :=
  ⟨consecCoeffs_pos 3, isCommensurable_consecCoeffs 3,
    exists_uniform_bound_of_commensurable (isCommensurable_consecCoeffs 3) qaoaOptProb_p2_lt_one⟩

end Papers.arxiv_2505_06404
