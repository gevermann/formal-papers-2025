module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natig Atakishiyev, "On the eigenvectors of
   the 5D discrete Fourier transform number operator in Newtonian basis", arXiv:2501.00148 (v1),
   https://arxiv.org/abs/2501.00148v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00148.Eigenvalues
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ground and First Two Excited Eigenvectors of the 5D Discrete Number Operator
  (`arXiv:2501.00148v1`)

This module establishes the $\Phi_5$-intertwining ladder action on powers of $A_5^{\intercal}$ and
constructs the ground state $f_0$ and first two excited orthonormal eigenvectors $f_1, f_2$ of
the $5 \times 5$ discrete number operator $\mathcal{N}_5 = A_5^{\intercal} A_5$
(Steps $1^\circ$--$3^\circ$ of Section 3). Eigenvalues $\lambda_0, \dots, \lambda_4$ are defined in
`Papers.arxiv_2501_00148.Eigenvalues`, Steps $4^\circ$--$5^\circ$ and Remark 1 are formalized in
`Papers.arxiv_2501_00148.HigherEigenvectors`, and Section 3 errata counterexamples (Step $5^\circ$
and Remark 1) are formalized in `Papers.arxiv_2501_00148.Section3Errata`.

## Main declarations

* `Papers.arxiv_2501_00148.f₀Unnorm`, `Papers.arxiv_2501_00148.f₁`,
  `Papers.arxiv_2501_00148.uVec`, `Papers.arxiv_2501_00148.f₂`: the ground eigenvector family
  and first two normalized excited eigenvectors of $\mathcal{N}_5$.
* `Papers.arxiv_2501_00148.Φ₅_mulVec_A₅_transpose_pow`: $\Phi_5 ((A_5^{\intercal})^k f) =
  i^k (A_5^{\intercal})^k f$ when $\Phi_5 f = f$.
* `Papers.arxiv_2501_00148.N₅_mulVec_f₁`, `Papers.arxiv_2501_00148.N₅_mulVec_f₂`: the
  eigenvalue equations $\mathcal{N}_5 f_1 = \lambda_1 f_1$ and $\mathcal{N}_5 f_2 = \lambda_2 f_2$.

## Source correspondence

* Section 3, Step $1^\circ$ (`\label{f0}`--`\label{evfkPhi}`): `ξ₀`, `ξ₁`, `f₀Unnorm`,
  `f₀Unnorm_def`, `A₅_mulVec_f₀Unnorm`, `A₅_mulVec_eq_zero_iff`, `Φ₅_mulVec_f₀Unnorm`,
  `Φ₅_mulVec_A₅_transpose_mulVec`, `Φ₅_mulVec_A₅_transpose_pow`.
* Section 3, Step $2^\circ$ (`\label{A(int)f0}`--`\label{lambda1}`): `A₅_transpose_mulVec_f₀Unnorm`,
  `f₁`, `inner_f₁_f₁`, `uVec`, `A₅_mulVec_f₁`, `Φ₅_mulVec_uVec`, `N₅_mulVec_f₁`.
* Section 3, Step $3^\circ$ (`\label{A(int)f1}`--`\label{lambda2}`): `f₂`, `inner_f₂_f₂`,
  `A₅_transpose_mulVec_f₁`, `A₅_mulVec_f₂`, `N₅_mulVec_f₂`.

## Formalization Notes

None in Steps $1^\circ$--$3^\circ$; Section 3 errata in Step $5^\circ$ and Remark 1 are repaired in
`Papers.arxiv_2501_00148.HigherEigenvectors` with counterexamples in
`Papers.arxiv_2501_00148.Section3Errata`.
-/

@[expose] public section

namespace Papers.arxiv_2501_00148

open Complex Matrix
open scoped Matrix

/-! ### Step $1^\circ$: Ground eigenvector $f_0$ and $\Phi_5$-intertwining ladder -/

/-- Auxiliary parameter $\xi_0 = s_1 - 2 c_2$. -/
noncomputable def ξ₀ : ℝ := s 1 - 2 * c 2

/-- Auxiliary parameter $\xi_1 = 1 + s_2$. -/
noncomputable def ξ₁ : ℝ := 1 + s 2

lemma ξ₀_def : ξ₀ = s 1 - 2 * c 2 := rfl
lemma ξ₁_def : ξ₁ = 1 + s 2 := rfl

lemma ξ₀_eq : ξ₀ = s 1 + s 1 * s 2 + 1 := by
  rw [ξ₀_def]
  linear_combination -s_one_mul_s_two_eq_c_sub - c_one_add_c_two

/-- Unnormalized lowest eigenvector $f_0 = x_2 (\xi_0, \xi_1, 1, 1, \xi_1)^{\intercal}$. -/
noncomputable def f₀Unnorm (x₂ : ℂ) : Fin 5 → ℂ :=
  x₂ • ![(ξ₀ : ℂ), (ξ₁ : ℂ), 1, 1, (ξ₁ : ℂ)]

lemma f₀Unnorm_def (x₂ : ℂ) :
    f₀Unnorm x₂ = x₂ • ![(ξ₀ : ℂ), (ξ₁ : ℂ), 1, 1, (ξ₁ : ℂ)] :=
  rfl

/-- $f_0$ is $P_d$-symmetric. -/
theorem isPdSymmetric_f₀Unnorm (x₂ : ℂ) : IsPdSymmetric (f₀Unnorm x₂) := by
  rw [isPdSymmetric_iff]
  simp [f₀Unnorm_def]

/-- $f_0$ lies in the kernel of $A_5$: $A_5 f_0 = 0$. -/
theorem A₅_mulVec_f₀Unnorm (x₂ : ℂ) : A₅.mulVec (f₀Unnorm x₂) = 0 := by
  have h1 : (s 1 : ℂ) * (ξ₁ : ℂ) + 1 - (ξ₀ : ℂ) = 0 := by
    exact_mod_cast (by
      rw [ξ₀_eq, ξ₁_def]
      ring : s 1 * ξ₁ + 1 - ξ₀ = 0)
  have h2 : (s 2 : ℂ) * 1 + 1 - (ξ₁ : ℂ) = 0 := by
    exact_mod_cast (by rw [ξ₁_def]; ring : s 2 * 1 + 1 - ξ₁ = 0)
  ext k
  fin_cases k <;>
    (simp only [f₀Unnorm_def, A₅_def, D₅_apply, X₅_apply, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, Matrix.add_apply, Fin.sum_univ_five, Pi.smul_apply,
      Matrix.cons_val_zero, Fin.zero_eta, Fin.mk_one,
      Fin.val_zero, Fin.val_one, Fin.val_two, smul_eq_mul, Pi.zero_apply];
     norm_num;
     (first
     | done
     | (try rw [s_three_eq_neg_s_two];
        try rw [s_four_eq_neg_s_one];
        push_cast;
        (first
        | linear_combination x₂ * ((Real.sqrt 2 : ℂ)⁻¹) * h1
        | linear_combination -x₂ * ((Real.sqrt 2 : ℂ)⁻¹) * h1
        | linear_combination x₂ * ((Real.sqrt 2 : ℂ)⁻¹) * h2
        | linear_combination -x₂ * ((Real.sqrt 2 : ℂ)⁻¹) * h2))))

/-- $\mathcal{N}_5 f_0 = 0 = \lambda_0 f_0$. -/
theorem N₅_mulVec_f₀Unnorm (x₂ : ℂ) :
    N₅.mulVec (f₀Unnorm x₂) = (eigval 0 : ℂ) • f₀Unnorm x₂ := by
  rw [N₅_def, ← Matrix.mulVec_mulVec, A₅_mulVec_f₀Unnorm, Matrix.mulVec_zero, eigval_zero,
    Complex.ofReal_zero, zero_smul]

/-- For a $P_d$-symmetric vector $f = (x_0, x_1, x_2, x_2, x_1)^{\intercal}$, the equation
$A_5 f = 0$ is equivalent to the two linear relations $x_0 = s_1 x_1 + x_2$ and
$x_1 = x_2(1 + s_2)$. -/
theorem A₅_mulVec_eq_zero_iff_of_isPdSymmetric {f : Fin 5 → ℂ} (hsym : IsPdSymmetric f) :
    A₅.mulVec f = 0 ↔ f 0 = (s 1 : ℂ) * f 1 + f 2 ∧ f 1 = f 2 * (1 + (s 2 : ℂ)) := by
  obtain ⟨h32, h41⟩ := (isPdSymmetric_iff f).mp hsym
  have h2ne : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne')
  constructor
  · intro hA
    have hr1 := congrFun hA 1
    have hr2 := congrFun hA 2
    simp only [A₅_def, D₅_apply, X₅_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      Matrix.add_apply, Fin.sum_univ_five, Fin.val_zero, Fin.val_one,
      Fin.val_two, smul_eq_mul, Pi.zero_apply, h32, h41] at hr1 hr2
    norm_num at hr1 hr2
    have hr1' : -(f 0) + ((s 1 : ℂ) * f 1 + f 2) = 0 :=
      (mul_eq_zero.mp (by linear_combination hr1)).resolve_left h2ne
    have hr2' : -(f 1) + ((s 2 : ℂ) * f 2 + f 2) = 0 :=
      (mul_eq_zero.mp (by linear_combination hr2)).resolve_left h2ne
    exact ⟨by linear_combination -hr1', by linear_combination -hr2'⟩
  · rintro ⟨hf0, hf1⟩
    have hfeq : f = f₀Unnorm (f 2) := by
      ext k
      have hξ₀C : (s 1 : ℂ) * (f 2 * (1 + (s 2 : ℂ))) + f 2 = f 2 * (ξ₀ : ℂ) := by
        rw [ξ₀_eq]
        push_cast
        ring
      have hξ₁C : (1 + (s 2 : ℂ)) = (ξ₁ : ℂ) := by rw [ξ₁_def]; push_cast; rfl
      fin_cases k
      · simp only [Fin.zero_eta, f₀Unnorm_def, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
        rw [hf0, hf1, hξ₀C]
      · simp only [Fin.mk_one, f₀Unnorm_def, Pi.smul_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, smul_eq_mul]
        rw [hf1, hξ₁C]
      · simp [f₀Unnorm_def]
      · change f 3 = f₀Unnorm (f 2) 3
        rw [h32]
        simp [f₀Unnorm_def]
      · change f 4 = f₀Unnorm (f 2) 4
        rw [h41, hf1, hξ₁C]
        simp [f₀Unnorm_def]
    rw [hfeq]
    exact A₅_mulVec_f₀Unnorm (f 2)

/-- Complete kernel characterization: $A_5 f = 0$ if and only if $f$ is a scalar multiple of the
$P_d$-symmetric ground state $(\xi_0, \xi_1, 1, 1, \xi_1)^{\intercal}$. -/
theorem A₅_mulVec_eq_zero_iff (f : Fin 5 → ℂ) :
    A₅.mulVec f = 0 ↔ ∃ x₂ : ℂ, f = f₀Unnorm x₂ := by
  constructor
  · intro hA
    have h2ne : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne')
    have hr0 := congrFun hA 0
    have hr1 := congrFun hA 1
    have hr4 := congrFun hA 4
    simp only [A₅_def, D₅_apply, X₅_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      Matrix.add_apply, Fin.sum_univ_five, Fin.val_zero, Fin.val_one,
      smul_eq_mul, Pi.zero_apply] at hr0 hr1 hr4
    norm_num at hr0 hr1 hr4
    rw [s_four_eq_neg_s_one, Complex.ofReal_neg] at hr4
    have h0' : f 1 - f 4 = 0 :=
      (mul_eq_zero.mp (by linear_combination hr0)).resolve_left h2ne
    have h1' : -(f 0) + (s 1 : ℂ) * f 1 + f 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination hr1)).resolve_left h2ne
    have h4' : f 0 - f 3 - (s 1 : ℂ) * f 4 = 0 :=
      (mul_eq_zero.mp (by linear_combination hr4)).resolve_left h2ne
    have hsym : IsPdSymmetric f := by
      rw [isPdSymmetric_iff]
      exact ⟨by linear_combination -h1' - h4' + (s 1 : ℂ) * h0', by linear_combination -h0'⟩
    obtain ⟨hf0, hf1⟩ := (A₅_mulVec_eq_zero_iff_of_isPdSymmetric hsym).mp hA
    obtain ⟨h32, h41⟩ := (isPdSymmetric_iff f).mp hsym
    refine ⟨f 2, ?_⟩
    ext k
    have hξ₀C : (s 1 : ℂ) * (f 2 * (1 + (s 2 : ℂ))) + f 2 = f 2 * (ξ₀ : ℂ) := by
      rw [ξ₀_eq]
      push_cast
      ring
    have hξ₁C : (1 + (s 2 : ℂ)) = (ξ₁ : ℂ) := by rw [ξ₁_def]; push_cast; rfl
    fin_cases k
    · simp only [Fin.zero_eta, f₀Unnorm_def, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
      rw [hf0, hf1, hξ₀C]
    · simp only [Fin.mk_one, f₀Unnorm_def, Pi.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, smul_eq_mul]
      rw [hf1, hξ₁C]
    · simp [f₀Unnorm_def]
    · change f 3 = f₀Unnorm (f 2) 3
      rw [h32]
      simp [f₀Unnorm_def]
    · change f 4 = f₀Unnorm (f 2) 4
      rw [h41, hf1, hξ₁C]
      simp [f₀Unnorm_def]
  · rintro ⟨x₂, rfl⟩
    exact A₅_mulVec_f₀Unnorm x₂

/-- $\Phi_5 f_0 = f_0$. -/
theorem Φ₅_mulVec_f₀Unnorm (x₂ : ℂ) : Φ₅.mulVec (f₀Unnorm x₂) = f₀Unnorm x₂ := by
  have hξ₀ : (ξ₀ : ℂ) = (s 1 : ℂ) - 2 * (q5 ^ 2 + q5 ^ 3) := by
    rw [ξ₀_def]
    push_cast
    rw [ofReal_c_two]
  have hξ₁ : (ξ₁ : ℂ) = 1 + (s 2 : ℂ) := by
    rw [ξ₁_def]
    push_cast
    rfl
  have hsqrt : (Real.sqrt 5 : ℂ) = (s 1 : ℂ) * (s 2 : ℂ) := by
    exact_mod_cast s_one_mul_s_two.symm
  have hs1s2 : (s 1 : ℂ) * (s 2 : ℂ) = q5 + q5 ^ 4 - q5 ^ 2 - q5 ^ 3 := by
    have h : (s 1 : ℂ) * (s 2 : ℂ) = (c 1 : ℂ) - (c 2 : ℂ) := by
      exact_mod_cast s_one_mul_s_two_eq_c_sub
    rw [h, ofReal_c_one, ofReal_c_two]
    ring
  have hs1 : (s 1 : ℂ) = Complex.I * (q5 ^ 4 - q5) := ofReal_s_one
  have hs2 : (s 2 : ℂ) = Complex.I * (q5 ^ 3 - q5 ^ 2) := ofReal_s_two
  have h5ne : (Real.sqrt 5 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 5)).ne'
  have h6 : q5 ^ 6 = q5 := by
    calc
      q5 ^ 6 = q5 ^ 5 * q5 := by ring
      _ = q5 := by rw [q5_pow_five, one_mul]
  have h7 : q5 ^ 7 = q5 ^ 2 := by
    calc
      q5 ^ 7 = q5 ^ 5 * q5 ^ 2 := by ring
      _ = q5 ^ 2 := by rw [q5_pow_five, one_mul]
  have h8 : q5 ^ 8 = q5 ^ 3 := by
    calc
      q5 ^ 8 = q5 ^ 5 * q5 ^ 3 := by ring
      _ = q5 ^ 3 := by rw [q5_pow_five, one_mul]
  have hrow0 : (ξ₀ : ℂ) + 2 * (ξ₁ : ℂ) + 2 = (Real.sqrt 5 : ℂ) * (ξ₀ : ℂ) := by
    rw [hξ₀, hξ₁, hsqrt, hs1s2, hs1, hs2, ← sub_eq_zero]
    ring_nf
    simp [q5_pow_five, h6, h7, h8]
    ring
  have hrow1 : (ξ₀ : ℂ) + (q5 + q5 ^ 4) * (ξ₁ : ℂ) + (q5 ^ 2 + q5 ^ 3) =
      (Real.sqrt 5 : ℂ) * (ξ₁ : ℂ) := by
    rw [hξ₀, hξ₁, hsqrt, hs1s2, hs1, hs2, ← sub_eq_zero]
    ring_nf
    simp [h6]
  have hrow2 : (ξ₀ : ℂ) + (q5 ^ 2 + q5 ^ 3) * (ξ₁ : ℂ) + (q5 + q5 ^ 4) =
      (Real.sqrt 5 : ℂ) := by
    rw [hξ₀, hξ₁, hsqrt, hs1s2, hs1, hs2, ← sub_eq_zero]
    ring_nf
    simp [h6]
  ext k
  fin_cases k <;>
    (simp only [f₀Unnorm_def, Φ₅_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      Pi.smul_apply, Matrix.cons_val_zero, Fin.zero_eta, Fin.mk_one,
      Fin.val_zero, Fin.val_one, Fin.val_two, smul_eq_mul];
     norm_num;
     (first
     | (calc
         ((Real.sqrt 5 : ℂ)⁻¹) * (x₂ * (ξ₀ : ℂ)) + ((Real.sqrt 5 : ℂ)⁻¹) * (x₂ * (ξ₁ : ℂ)) +
             ((Real.sqrt 5 : ℂ)⁻¹) * x₂ + ((Real.sqrt 5 : ℂ)⁻¹) * x₂ +
             ((Real.sqrt 5 : ℂ)⁻¹) * (x₂ * (ξ₁ : ℂ))
             = ((Real.sqrt 5 : ℂ)⁻¹) * (x₂ * ((ξ₀ : ℂ) + 2 * (ξ₁ : ℂ) + 2)) := by ring
         _ = ((Real.sqrt 5 : ℂ)⁻¹) * (x₂ * ((Real.sqrt 5 : ℂ) * (ξ₀ : ℂ))) := by rw [hrow0]
         _ = x₂ * (ξ₀ : ℂ) := by field_simp [h5ne])
     | (calc
         ((Real.sqrt 5 : ℂ)⁻¹) * (x₂ * (ξ₀ : ℂ)) + ((Real.sqrt 5 : ℂ)⁻¹) * q5 * (x₂ * (ξ₁ : ℂ)) +
             ((Real.sqrt 5 : ℂ)⁻¹) * q5 ^ 2 * x₂ + ((Real.sqrt 5 : ℂ)⁻¹) * q5 ^ 3 * x₂ +
             ((Real.sqrt 5 : ℂ)⁻¹) * q5 ^ 4 * (x₂ * (ξ₁ : ℂ))
             = ((Real.sqrt 5 : ℂ)⁻¹) *
                 (x₂ * ((ξ₀ : ℂ) + (q5 + q5 ^ 4) * (ξ₁ : ℂ) + (q5 ^ 2 + q5 ^ 3))) := by ring
         _ = ((Real.sqrt 5 : ℂ)⁻¹) * (x₂ * ((Real.sqrt 5 : ℂ) * (ξ₁ : ℂ))) := by rw [hrow1]
         _ = x₂ * (ξ₁ : ℂ) := by field_simp [h5ne])
     | (calc
         ((Real.sqrt 5 : ℂ)⁻¹) * (x₂ * (ξ₀ : ℂ)) +
             ((Real.sqrt 5 : ℂ)⁻¹) * q5 ^ 2 * (x₂ * (ξ₁ : ℂ)) +
             ((Real.sqrt 5 : ℂ)⁻¹) * q5 ^ 4 * x₂ + ((Real.sqrt 5 : ℂ)⁻¹) * q5 ^ 6 * x₂ +
             ((Real.sqrt 5 : ℂ)⁻¹) * q5 ^ 8 * (x₂ * (ξ₁ : ℂ))
             = ((Real.sqrt 5 : ℂ)⁻¹) *
                 (x₂ * ((ξ₀ : ℂ) + (q5 ^ 2 + q5 ^ 3) * (ξ₁ : ℂ) + (q5 + q5 ^ 4))) := by
               rw [h6, h8]; ring
         _ = ((Real.sqrt 5 : ℂ)⁻¹) * (x₂ * (Real.sqrt 5 : ℂ)) := by rw [hrow2]
         _ = x₂ := by field_simp [h5ne])
     | (calc
         ((Real.sqrt 5 : ℂ)⁻¹) * (x₂ * (ξ₀ : ℂ)) +
             ((Real.sqrt 5 : ℂ)⁻¹) * q5 ^ 3 * (x₂ * (ξ₁ : ℂ)) +
             ((Real.sqrt 5 : ℂ)⁻¹) * q5 ^ 6 * x₂ + ((Real.sqrt 5 : ℂ)⁻¹) * q5 ^ 9 * x₂ +
             ((Real.sqrt 5 : ℂ)⁻¹) * q5 ^ 12 * (x₂ * (ξ₁ : ℂ))
             = ((Real.sqrt 5 : ℂ)⁻¹) *
                 (x₂ * ((ξ₀ : ℂ) + (q5 ^ 2 + q5 ^ 3) * (ξ₁ : ℂ) + (q5 + q5 ^ 4))) := by
               have h9 : q5 ^ 9 = q5 ^ 4 := by
                 calc
                   q5 ^ 9 = q5 ^ 5 * q5 ^ 4 := by ring
                   _ = q5 ^ 4 := by rw [q5_pow_five, one_mul]
               have h12 : q5 ^ 12 = q5 ^ 2 := by
                 calc
                   q5 ^ 12 = q5 ^ 5 * q5 ^ 5 * q5 ^ 2 := by ring
                   _ = q5 ^ 2 := by rw [q5_pow_five, mul_one, one_mul]
               rw [h6, h9, h12]; ring
         _ = ((Real.sqrt 5 : ℂ)⁻¹) * (x₂ * (Real.sqrt 5 : ℂ)) := by rw [hrow2]
         _ = x₂ := by field_simp [h5ne])
     | (calc
         ((Real.sqrt 5 : ℂ)⁻¹) * (x₂ * (ξ₀ : ℂ)) +
             ((Real.sqrt 5 : ℂ)⁻¹) * q5 ^ 4 * (x₂ * (ξ₁ : ℂ)) +
             ((Real.sqrt 5 : ℂ)⁻¹) * q5 ^ 8 * x₂ + ((Real.sqrt 5 : ℂ)⁻¹) * q5 ^ 12 * x₂ +
             ((Real.sqrt 5 : ℂ)⁻¹) * q5 ^ 16 * (x₂ * (ξ₁ : ℂ))
             = ((Real.sqrt 5 : ℂ)⁻¹) *
                 (x₂ * ((ξ₀ : ℂ) + (q5 + q5 ^ 4) * (ξ₁ : ℂ) + (q5 ^ 2 + q5 ^ 3))) := by
               have h12 : q5 ^ 12 = q5 ^ 2 := by
                 calc
                   q5 ^ 12 = q5 ^ 5 * q5 ^ 5 * q5 ^ 2 := by ring
                   _ = q5 ^ 2 := by rw [q5_pow_five, mul_one, one_mul]
               have h16 : q5 ^ 16 = q5 := by
                 calc
                   q5 ^ 16 = q5 ^ 5 * q5 ^ 5 * q5 ^ 5 * q5 := by ring
                   _ = q5 := by rw [q5_pow_five]; ring
               rw [h8, h12, h16]; ring
         _ = ((Real.sqrt 5 : ℂ)⁻¹) * (x₂ * ((Real.sqrt 5 : ℂ) * (ξ₁ : ℂ))) := by rw [hrow1]
         _ = x₂ * (ξ₁ : ℂ) := by field_simp [h5ne])))

/-- Ladder action of $A_5^{\intercal}$ multiplies the $\Phi_5$-eigenvalue by $i$. -/
theorem Φ₅_mulVec_A₅_transpose_mulVec {f : Fin 5 → ℂ} {μ : ℂ} (hf : Φ₅.mulVec f = μ • f) :
    Φ₅.mulVec (A₅ᵀ.mulVec f) = (Complex.I * μ) • A₅ᵀ.mulVec f := by
  have hinter : Φ₅ * A₅ᵀ = Complex.I • (A₅ᵀ * Φ₅) := by
    have h := congrArg (fun M ↦ Complex.I • M) A₅_transpose_intertwines_Φ₅
    ext k l
    have hkl := congrFun (congrFun h k) l
    simp only [Matrix.smul_apply, smul_eq_mul] at hkl ⊢
    linear_combination -hkl + (Φ₅ * A₅ᵀ) k l * Complex.I_sq
  calc
    Φ₅.mulVec (A₅ᵀ.mulVec f) = (Φ₅ * A₅ᵀ).mulVec f := by rw [Matrix.mulVec_mulVec]
    _ = (Complex.I • (A₅ᵀ * Φ₅)).mulVec f := by rw [hinter]
    _ = Complex.I • ((A₅ᵀ * Φ₅).mulVec f) := by rw [Matrix.smul_mulVec]
    _ = Complex.I • (A₅ᵀ.mulVec (Φ₅.mulVec f)) := by rw [← Matrix.mulVec_mulVec]
    _ = Complex.I • (A₅ᵀ.mulVec (μ • f)) := by rw [hf]
    _ = Complex.I • (μ • A₅ᵀ.mulVec f) := by rw [Matrix.mulVec_smul]
    _ = (Complex.I * μ) • A₅ᵀ.mulVec f := by rw [smul_smul]

/-- Powers $(A_5^{\intercal})^k f$ satisfy
$\Phi_5 ((A_5^{\intercal})^k f) = i^k (A_5^{\intercal})^k f$
when $\Phi_5 f = f$. -/
theorem Φ₅_mulVec_A₅_transpose_pow {f : Fin 5 → ℂ} (hf : Φ₅.mulVec f = f) (k : ℕ) :
    Φ₅.mulVec ((A₅ᵀ ^ k).mulVec f) = (Complex.I ^ k) • (A₅ᵀ ^ k).mulVec f := by
  induction k with
  | zero => simp [hf]
  | succ n ih =>
    conv_lhs => rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hstep := Φ₅_mulVec_A₅_transpose_mulVec ih
    rw [hstep]
    congr 1
    · ring
    · rw [pow_succ', ← Matrix.mulVec_mulVec]

/-! ### Helper bridges from Proposition 1 for parity-definite vectors -/

/-- For a $P_d$-symmetric vector $f$,
$A_5^{\intercal} f = \frac{1}{\sqrt{2}}(X_5 + \mathcal{B}^{(s)}) f$
when $\Phi_5 f = f$. -/
theorem A₅_transpose_mulVec_of_isPdSymmetric_of_Φ₅_fix {f : Fin 5 → ℂ}
    (hsym : IsPdSymmetric f) (hΦ : Φ₅.mulVec f = f) :
    A₅ᵀ.mulVec f = ((Real.sqrt 2 : ℂ)⁻¹) • (X₅ + ℬ_sym).mulVec f := by
  have hY : D₅.mulVec f = Complex.I • (Φ₅ * X₅).mulVec f := by
    have hD : D₅ = Complex.I • (Φ₅ * X₅ * Φ₅ᴴ) := by
      rw [← Y₅_eq_Φ₅_mul_X₅_mul_Φ₅_conjTranspose, Y₅_def]
      ext k l
      simp only [Matrix.smul_apply, smul_eq_mul]
      linear_combination (D₅ k l) * Complex.I_sq
    have hΦH : Φ₅ᴴ.mulVec f = f := by
      calc
        Φ₅ᴴ.mulVec f = Φ₅ᴴ.mulVec (Φ₅.mulVec f) := by rw [hΦ]
        _ = (Φ₅ᴴ * Φ₅).mulVec f := by rw [Matrix.mulVec_mulVec]
        _ = f := by rw [Φ₅_conjTranspose_mul, Matrix.one_mulVec]
    rw [hD, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hΦH]
  have hprop : Complex.I • (Φ₅ * X₅).mulVec f = -(ℬ_sym.mulVec f) := by
    rw [proposition_1_symmetric, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      𝒜_sym_mulVec_of_isPdSymmetric hsym, smul_zero, zero_add]
    ext k
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination (ℬ_sym.mulVec f k) * Complex.I_sq
  rw [A₅_transpose_eq, Matrix.smul_mulVec, Matrix.sub_mulVec, hY, hprop, sub_neg_eq_add,
    Matrix.add_mulVec]

/-- For a $P_d$-symmetric vector $f$ with $\Phi_5 f = -f$,
$A_5^{\intercal} f = \frac{1}{\sqrt{2}}(X_5 - \mathcal{B}^{(s)}) f$. -/
theorem A₅_transpose_mulVec_of_isPdSymmetric_of_Φ₅_neg {f : Fin 5 → ℂ}
    (hsym : IsPdSymmetric f) (hΦ : Φ₅.mulVec f = -f) :
    A₅ᵀ.mulVec f = ((Real.sqrt 2 : ℂ)⁻¹) • (X₅ - ℬ_sym).mulVec f := by
  have hY : D₅.mulVec f = -Complex.I • (Φ₅ * X₅).mulVec f := by
    have hD : D₅ = Complex.I • (Φ₅ * X₅ * Φ₅ᴴ) := by
      rw [← Y₅_eq_Φ₅_mul_X₅_mul_Φ₅_conjTranspose, Y₅_def]
      ext k l
      simp only [Matrix.smul_apply, smul_eq_mul]
      linear_combination (D₅ k l) * Complex.I_sq
    have hΦH : Φ₅ᴴ.mulVec f = -f := by
      calc
        Φ₅ᴴ.mulVec f = Φ₅ᴴ.mulVec (-(-f)) := by rw [neg_neg]
        _ = Φ₅ᴴ.mulVec (-(Φ₅.mulVec f)) := by rw [hΦ]
        _ = -(Φ₅ᴴ.mulVec (Φ₅.mulVec f)) := by rw [Matrix.mulVec_neg]
        _ = -((Φ₅ᴴ * Φ₅).mulVec f) := by rw [Matrix.mulVec_mulVec]
        _ = -f := by rw [Φ₅_conjTranspose_mul, Matrix.one_mulVec]
    rw [hD, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hΦH, Matrix.mulVec_neg, smul_neg,
      neg_smul]
  have hprop : -Complex.I • (Φ₅ * X₅).mulVec f = ℬ_sym.mulVec f := by
    rw [proposition_1_symmetric, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      𝒜_sym_mulVec_of_isPdSymmetric hsym, smul_zero, zero_add]
    ext k
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination -(ℬ_sym.mulVec f k) * Complex.I_sq
  rw [A₅_transpose_eq, Matrix.smul_mulVec, Matrix.sub_mulVec, hY, hprop, Matrix.sub_mulVec]

private lemma Φ₅_conjTranspose_mulVec_of_Φ₅_mulVec {f : Fin 5 → ℂ} {c : ℂ}
    (hΦ : Φ₅.mulVec f = c • f) :
    Φ₅ᴴ.mulVec f = star c • f := by
  by_cases hf : f = 0
  · subst hf; simp
  · have h1 : c • Φ₅ᴴ.mulVec f = f := by
      calc
        c • Φ₅ᴴ.mulVec f = Φ₅ᴴ.mulVec (c • f) := by rw [Matrix.mulVec_smul]
        _ = (Φ₅ᴴ * Φ₅).mulVec f := by rw [← hΦ, Matrix.mulVec_mulVec]
        _ = f := by rw [Φ₅_conjTranspose_mul, Matrix.one_mulVec]
    have hnorm : star f ⬝ᵥ f = (star c * c) * (star f ⬝ᵥ f) := by
      calc
        star f ⬝ᵥ f = star f ⬝ᵥ ((Φ₅ᴴ * Φ₅).mulVec f) := by
          rw [Φ₅_conjTranspose_mul, Matrix.one_mulVec]
        _ = star (Φ₅.mulVec f) ⬝ᵥ Φ₅.mulVec f := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          congr 1
          exact (Matrix.star_mulVec Φ₅ f).symm
        _ = star (c • f) ⬝ᵥ (c • f) := by rw [hΦ]
        _ = (star c * c) * (star f ⬝ᵥ f) := by
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hfnz : star f ⬝ᵥ f ≠ 0 := by
      intro hzero
      have hre : (star f ⬝ᵥ f).re = 0 := by rw [hzero, Complex.zero_re]
      have hsum : ∑ i : Fin 5, Complex.normSq (f i) = 0 := by
        simpa [dotProduct, Complex.mul_re, Complex.normSq_apply, sq] using hre
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Complex.normSq_nonneg (f i))] at hsum
      apply hf
      ext i
      exact Complex.normSq_eq_zero.mp (hsum i (Finset.mem_univ i))
    have hunit : star c * c = 1 :=
      mul_right_cancel₀ hfnz (by linear_combination -hnorm)
    calc
      Φ₅ᴴ.mulVec f = (star c * c) • Φ₅ᴴ.mulVec f := by rw [hunit, one_smul]
      _ = star c • (c • Φ₅ᴴ.mulVec f) := by rw [smul_smul]
      _ = star c • f := by rw [h1]

/-- For a $P_d$-antisymmetric vector $f$ with $\Phi_5 f = i f$,
$A_5 f = \frac{1}{\sqrt{2}}(X_5 + s_2^{-1} \mathcal{B}^{(a)}) f$. -/
theorem A₅_mulVec_of_isPdAntisymmetric_of_Φ₅_I {f : Fin 5 → ℂ}
    (hanti : IsPdAntisymmetric f) (hΦ : Φ₅.mulVec f = Complex.I • f) :
    A₅.mulVec f = ((Real.sqrt 2 : ℂ)⁻¹) • (X₅ + ((s 2 : ℂ)⁻¹) • ℬ_anti).mulVec f := by
  have hD : D₅.mulVec f = (Φ₅ * X₅).mulVec f := by
    have hDeq : D₅ = Complex.I • (Φ₅ * X₅ * Φ₅ᴴ) := by
      rw [← Y₅_eq_Φ₅_mul_X₅_mul_Φ₅_conjTranspose, Y₅_def]
      ext k l
      simp only [Matrix.smul_apply, smul_eq_mul]
      linear_combination (D₅ k l) * Complex.I_sq
    have hΦH : Φ₅ᴴ.mulVec f = -Complex.I • f := by
      simpa using Φ₅_conjTranspose_mulVec_of_Φ₅_mulVec hΦ
    rw [hDeq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hΦH, Matrix.mulVec_smul, smul_smul]
    have hII : Complex.I * -Complex.I = 1 := by linear_combination -Complex.I_sq
    rw [hII, one_smul]
  rw [A₅_def, Matrix.smul_mulVec, Matrix.add_mulVec, hD, proposition_1_antisymmetric,
    Matrix.smul_mulVec, Matrix.add_mulVec, 𝒜_anti_mulVec_of_isPdAntisymmetric hanti,
    zero_add, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- For a $P_d$-antisymmetric vector $f$ with $\Phi_5 f = i f$,
$A_5^{\intercal} f = \frac{1}{\sqrt{2}}(X_5 - s_2^{-1} \mathcal{B}^{(a)}) f$. -/
theorem A₅_transpose_mulVec_of_isPdAntisymmetric_of_Φ₅_I {f : Fin 5 → ℂ}
    (hanti : IsPdAntisymmetric f) (hΦ : Φ₅.mulVec f = Complex.I • f) :
    A₅ᵀ.mulVec f = ((Real.sqrt 2 : ℂ)⁻¹) • (X₅ - ((s 2 : ℂ)⁻¹) • ℬ_anti).mulVec f := by
  have hD : D₅.mulVec f = (Φ₅ * X₅).mulVec f := by
    have hDeq : D₅ = Complex.I • (Φ₅ * X₅ * Φ₅ᴴ) := by
      rw [← Y₅_eq_Φ₅_mul_X₅_mul_Φ₅_conjTranspose, Y₅_def]
      ext k l
      simp only [Matrix.smul_apply, smul_eq_mul]
      linear_combination (D₅ k l) * Complex.I_sq
    have hΦH : Φ₅ᴴ.mulVec f = -Complex.I • f := by
      simpa using Φ₅_conjTranspose_mulVec_of_Φ₅_mulVec hΦ
    rw [hDeq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hΦH, Matrix.mulVec_smul, smul_smul]
    have hII : Complex.I * -Complex.I = 1 := by linear_combination -Complex.I_sq
    rw [hII, one_smul]
  rw [A₅_transpose_eq, Matrix.smul_mulVec, Matrix.sub_mulVec, hD, proposition_1_antisymmetric,
    Matrix.smul_mulVec, Matrix.add_mulVec, 𝒜_anti_mulVec_of_isPdAntisymmetric hanti,
    zero_add, Matrix.sub_mulVec, Matrix.smul_mulVec]

/-- For a $P_d$-antisymmetric vector $f$ with $\Phi_5 f = -i f$,
$A_5^{\intercal} f = \frac{1}{\sqrt{2}}(X_5 + s_2^{-1} \mathcal{B}^{(a)}) f$. -/
theorem A₅_transpose_mulVec_of_isPdAntisymmetric_of_Φ₅_neg_I {f : Fin 5 → ℂ}
    (hanti : IsPdAntisymmetric f) (hΦ : Φ₅.mulVec f = -Complex.I • f) :
    A₅ᵀ.mulVec f = ((Real.sqrt 2 : ℂ)⁻¹) • (X₅ + ((s 2 : ℂ)⁻¹) • ℬ_anti).mulVec f := by
  have hD : D₅.mulVec f = -((Φ₅ * X₅).mulVec f) := by
    have hDeq : D₅ = Complex.I • (Φ₅ * X₅ * Φ₅ᴴ) := by
      rw [← Y₅_eq_Φ₅_mul_X₅_mul_Φ₅_conjTranspose, Y₅_def]
      ext k l
      simp only [Matrix.smul_apply, smul_eq_mul]
      linear_combination (D₅ k l) * Complex.I_sq
    have hΦH : Φ₅ᴴ.mulVec f = Complex.I • f := by
      simpa using Φ₅_conjTranspose_mulVec_of_Φ₅_mulVec hΦ
    rw [hDeq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hΦH, Matrix.mulVec_smul, smul_smul]
    have hII : Complex.I * Complex.I = -1 := by linear_combination Complex.I_sq
    rw [hII, neg_one_smul]
  rw [A₅_transpose_eq, Matrix.smul_mulVec, Matrix.sub_mulVec, hD, sub_neg_eq_add,
    proposition_1_antisymmetric, Matrix.smul_mulVec, Matrix.add_mulVec,
    𝒜_anti_mulVec_of_isPdAntisymmetric hanti, zero_add, Matrix.add_mulVec, Matrix.smul_mulVec]

/-! ### Step $2^\circ$: First excited eigenvector $f_1$ and eigenvalue $\lambda_1$ -/

/-- Action of $A_5^{\intercal}$ on $f_0$ via sparsealization. -/
theorem A₅_transpose_mulVec_f₀Unnorm (x₂ : ℂ) :
    A₅ᵀ.mulVec (f₀Unnorm x₂) =
      ((Real.sqrt 2 : ℂ) * x₂ * (s 1 : ℂ)) •
        ![0, (ξ₁ : ℂ), (c 1 : ℂ), -(c 1 : ℂ), -(ξ₁ : ℂ)] := by
  rw [A₅_transpose_mulVec_of_isPdSymmetric_of_Φ₅_fix (isPdSymmetric_f₀Unnorm x₂)
    (Φ₅_mulVec_f₀Unnorm x₂)]
  have h1 : -(c 2 : ℂ) * (ξ₁ : ℂ) ^ 2 + (c 1 : ℂ) = 2 * (s 1 : ℂ) * (ξ₁ : ℂ) := by
    exact_mod_cast (by
      rw [ξ₁_def]
      linear_combination -c_one_add_c_two + c_one_mul_c_two - c 2 * s_two_sq -
        2 * s_two_mul_c_two - 2 * s_one_mul_s_two_eq_c_sub : -c 2 * ξ₁ ^ 2 + c 1 = 2 * s 1 * ξ₁)
  have h2 : (ξ₁ : ℂ) - 1 = (s 1 : ℂ) * (c 1 : ℂ) := by
    exact_mod_cast (by
      rw [ξ₁_def, s_two_eq_s_one_mul_c_one]
      ring : ξ₁ - 1 = s 1 * c 1)
  have hsqrt : ((Real.sqrt 2 : ℂ)⁻¹) * 2 = (Real.sqrt 2 : ℂ) := by
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne'
    calc
      ((Real.sqrt 2 : ℂ)⁻¹) * 2
          = ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by rw [hsq]
      _ = (Real.sqrt 2 : ℂ) := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  ext k
  fin_cases k <;>
    (simp only [f₀Unnorm_def, X₅_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
       Pi.smul_apply, Fin.sum_univ_five, Matrix.cons_val_zero,
       Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, smul_eq_mul];
     rw [ℬ_sym_def];
     norm_num;
     (first
     | done
     | (try rw [s_three_eq_neg_s_two];
        try rw [s_four_eq_neg_s_one];
        push_cast;
        have hs1 : (s 1 : ℂ) - (c 2 : ℂ) = -(c 2 : ℂ) * (ξ₁ : ℂ) := by
          rw [ξ₁_def]; push_cast
          have hsc : (s 2 : ℂ) * (c 2 : ℂ) = -(s 1 : ℂ) := by exact_mod_cast s_two_mul_c_two
          linear_combination hsc
        have hs2 : (s 2 : ℂ) - 1 = (ξ₁ : ℂ) - 2 := by rw [ξ₁_def]; push_cast; ring
        (first
        | (calc
            ((Real.sqrt 2 : ℂ)⁻¹) * (((s 1 : ℂ) - (c 2 : ℂ)) * (x₂ * (ξ₁ : ℂ)) + (c 1 : ℂ) * x₂)
                = ((Real.sqrt 2 : ℂ)⁻¹) * x₂ * (-(c 2 : ℂ) * (ξ₁ : ℂ) ^ 2 + (c 1 : ℂ)) := by
                  rw [hs1]; ring
            _ = (((Real.sqrt 2 : ℂ)⁻¹) * 2) * x₂ * (s 1 : ℂ) * (ξ₁ : ℂ) := by rw [h1]; ring
            _ = (Real.sqrt 2 : ℂ) * x₂ * (s 1 : ℂ) * (ξ₁ : ℂ) := by rw [hsqrt])
        | (calc
            ((Real.sqrt 2 : ℂ)⁻¹) * (x₂ * (ξ₁ : ℂ) + ((s 2 : ℂ) - 1) * x₂)
                = (((Real.sqrt 2 : ℂ)⁻¹) * 2) * x₂ * ((ξ₁ : ℂ) - 1) := by rw [hs2]; ring
            _ = (Real.sqrt 2 : ℂ) * x₂ * (s 1 : ℂ) * (c 1 : ℂ) := by rw [hsqrt, h2]; ring)
        | (calc
            ((Real.sqrt 2 : ℂ)⁻¹) * ((-(s 2 : ℂ) + 1) * x₂ + -(x₂ * (ξ₁ : ℂ)))
                = -((((Real.sqrt 2 : ℂ)⁻¹) * 2) * x₂ * ((ξ₁ : ℂ) - 1)) := by
                  have hsub : (-(s 2 : ℂ) + 1) * x₂ + -(x₂ * (ξ₁ : ℂ)) =
                      -2 * x₂ * ((ξ₁ : ℂ) - 1) := by linear_combination -x₂ * hs2
                  rw [hsub]; ring
            _ = -((Real.sqrt 2 : ℂ) * x₂ * (s 1 : ℂ) * (c 1 : ℂ)) := by rw [hsqrt, h2]; ring)
        | (calc
            ((Real.sqrt 2 : ℂ)⁻¹) * (-((c 1 : ℂ) * x₂) + (-(s 1 : ℂ) + (c 2 : ℂ)) * (x₂ * (ξ₁ : ℂ)))
                = -(((Real.sqrt 2 : ℂ)⁻¹) * x₂ * (-(c 2 : ℂ) * (ξ₁ : ℂ) ^ 2 + (c 1 : ℂ))) := by
                  have hs1' : -(s 1 : ℂ) + (c 2 : ℂ) = (c 2 : ℂ) * (ξ₁ : ℂ) := by
                    linear_combination -hs1
                  rw [hs1']; ring
            _ = -((((Real.sqrt 2 : ℂ)⁻¹) * 2) * x₂ * (s 1 : ℂ) * (ξ₁ : ℂ)) := by rw [h1]; ring
            _ = -((Real.sqrt 2 : ℂ) * x₂ * (s 1 : ℂ) * (ξ₁ : ℂ)) := by rw [hsqrt])))))

/-- Unit-length $P_d$-antisymmetric first excited eigenvector $f_1$. -/
noncomputable def f₁ : Fin 5 → ℂ :=
  ((2 * Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) •
    ![0, (ξ₁ : ℂ), (c 1 : ℂ), -(c 1 : ℂ), -(ξ₁ : ℂ)]

lemma f₁_def :
    f₁ = ((2 * Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) •
      ![0, (ξ₁ : ℂ), (c 1 : ℂ), -(c 1 : ℂ), -(ξ₁ : ℂ)] :=
  rfl

/-- $P_d$-antisymmetry of the first excited eigenvector $f_1$. -/
theorem isPdAntisymmetric_f₁ : IsPdAntisymmetric f₁ := by
  rw [isPdAntisymmetric_iff]
  simp [f₁_def]

lemma norm_sq_f₁_raw : 2 * (ξ₁ ^ 2 + c 1 ^ 2) = 4 * (s 2 * ξ₁) := by
  rw [ξ₁_def]
  linear_combination -2 * s_two_sq + 2 * c_one_sq

/-- Unit Euclidean norm $(f_1, f_1) = 1$. -/
theorem inner_f₁_f₁ : star f₁ ⬝ᵥ f₁ = 1 := by
  have hpos : 0 < s 2 * ξ₁ := by
    have hξ : 0 < ξ₁ := by rw [ξ₁_def]; linarith [s_two_pos]
    exact mul_pos s_two_pos hξ
  have hsq : (Real.sqrt (s 2 * ξ₁) : ℂ) * (Real.sqrt (s 2 * ξ₁) : ℂ) = (s 2 * ξ₁ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hpos.le
  have hne : (4 * (s 2 * ξ₁ : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < 4 * (s 2 * ξ₁)).ne'
  have hraw : (2 * ((ξ₁ : ℂ) ^ 2 + (c 1 : ℂ) ^ 2)) = 4 * (s 2 * ξ₁ : ℂ) := by
    exact_mod_cast norm_sq_f₁_raw
  simp only [f₁_def, dotProduct, Pi.star_apply, Pi.smul_apply, Fin.sum_univ_five,
    Matrix.cons_val_zero, smul_eq_mul, star_mul, star_inv₀, RCLike.star_def,
    Complex.conj_ofReal, star_ofNat]
  norm_num
  have hsq' : ((Real.sqrt (s 2 * ξ₁) : ℂ) ^ 2)⁻¹ = (s 2 * ξ₁ : ℂ)⁻¹ := by
    rw [sq, hsq]
  calc
    (ξ₁ : ℂ) * ((1 / 2 : ℂ) * ((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹)) *
        (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * (1 / 2 : ℂ) * (ξ₁ : ℂ)) +
      (c 1 : ℂ) * ((1 / 2 : ℂ) * ((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹)) *
        (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * (1 / 2 : ℂ) * (c 1 : ℂ)) +
      (c 1 : ℂ) * ((1 / 2 : ℂ) * ((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹)) *
        (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * (1 / 2 : ℂ) * (c 1 : ℂ)) +
      (ξ₁ : ℂ) * ((1 / 2 : ℂ) * ((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹)) *
        (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * (1 / 2 : ℂ) * (ξ₁ : ℂ))
        = ((Real.sqrt (s 2 * ξ₁) : ℂ) ^ 2)⁻¹ * (2 * ((ξ₁ : ℂ) ^ 2 + (c 1 : ℂ) ^ 2)) / 4 := by ring
    _ = (s 2 * ξ₁ : ℂ)⁻¹ * (4 * (s 2 * ξ₁ : ℂ)) / 4 := by rw [hsq', hraw]
    _ = 1 := by
          field_simp [hne]
          exact div_self (by exact_mod_cast hpos.ne')

/-- $\Phi_5 f_1 = i f_1$. -/
theorem Φ₅_mulVec_f₁ : Φ₅.mulVec f₁ = Complex.I • f₁ := by
  have hpos : 0 < s 2 * ξ₁ := by
    have hξ : 0 < ξ₁ := by rw [ξ₁_def]; linarith [s_two_pos]
    exact mul_pos s_two_pos hξ
  have hrel : A₅ᵀ.mulVec (f₀Unnorm 1) =
      ((Real.sqrt 2 : ℂ) * (s 1 : ℂ) * (2 * Real.sqrt (s 2 * ξ₁) : ℂ)) • f₁ := by
    rw [A₅_transpose_mulVec_f₀Unnorm, f₁_def, smul_smul, mul_one]
    congr 1
    have hne : (Real.sqrt (s 2 * ξ₁) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]
  have hΦ0 : Φ₅.mulVec (A₅ᵀ.mulVec (f₀Unnorm 1)) = Complex.I • A₅ᵀ.mulVec (f₀Unnorm 1) := by
    have h1 := Φ₅_mulVec_A₅_transpose_mulVec
      (by rw [Φ₅_mulVec_f₀Unnorm 1, one_smul] : Φ₅.mulVec (f₀Unnorm 1) = (1 : ℂ) • f₀Unnorm 1)
    rwa [mul_one] at h1
  rw [hrel, Matrix.mulVec_smul, smul_smul] at hΦ0
  set α : ℂ := (Real.sqrt 2 : ℂ) * (s 1 : ℂ) * (2 * Real.sqrt (s 2 * ξ₁) : ℂ)
  have hα : α ≠ 0 := by
    dsimp [α]
    have := s_one_pos
    exact_mod_cast (by positivity : 0 < Real.sqrt 2 * s 1 * (2 * Real.sqrt (s 2 * ξ₁))).ne'
  ext k
  have hk := congrFun hΦ0 k
  simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
  exact mul_left_cancel₀ hα (by linear_combination hk)

/-- Intermediate $P_d$-symmetric vector $u = A_5 f_1$. -/
noncomputable def uVec : Fin 5 → ℂ :=
  ((2 * Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) •
    ![(2 * ξ₁ : ℂ), (s 1 * ξ₁ + c 1 : ℂ), (c 2 - c 1 ^ 2 * s 2 : ℂ),
      (c 2 - c 1 ^ 2 * s 2 : ℂ), (s 1 * ξ₁ + c 1 : ℂ)]

lemma uVec_def :
    uVec = ((2 * Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) •
      ![(2 * ξ₁ : ℂ), (s 1 * ξ₁ + c 1 : ℂ), (c 2 - c 1 ^ 2 * s 2 : ℂ),
        (c 2 - c 1 ^ 2 * s 2 : ℂ), (s 1 * ξ₁ + c 1 : ℂ)] :=
  rfl

/-- $P_d$-symmetry of the intermediate vector $u = A_5 f_1$. -/
theorem isPdSymmetric_uVec : IsPdSymmetric uVec := by
  rw [isPdSymmetric_iff]
  simp [uVec_def]

/-- Evaluation $A_5 f_1 = \frac{1}{\sqrt{2}}(X_5 + s_2^{-1} \mathcal{B}^{(a)}) f_1 = u$. -/
theorem A₅_mulVec_f₁ : A₅.mulVec f₁ = uVec := by
  rw [A₅_mulVec_of_isPdAntisymmetric_of_Φ₅_I isPdAntisymmetric_f₁ Φ₅_mulVec_f₁]
  have hs2ne : (s 2 : ℂ) ≠ 0 := by exact_mod_cast s_two_pos.ne'
  have hsqrt : (Real.sqrt 2 : ℂ) * (Real.sqrt (s 2 * ξ₁) : ℂ) =
      (Real.sqrt (2 * s 2 * ξ₁) : ℂ) := by
    have hpos : 0 ≤ s 2 * ξ₁ := by
      have hξ : 0 ≤ ξ₁ := by rw [ξ₁_def]; linarith [s_two_pos]
      exact mul_nonneg s_two_pos.le hξ
    exact_mod_cast (by
      rw [mul_assoc (2 : ℝ), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2) (s 2 * ξ₁)])
  have hpre : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) =
      ((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) := by
    rw [← hsqrt, mul_inv]
  have h2 : ((s 2 : ℂ)⁻¹) * (2 * (ξ₁ : ℂ) + 2 * (c 1 : ℂ) ^ 2) = 2 * (ξ₁ : ℂ) := by
    have hnum : (2 : ℂ) * ((ξ₁ : ℂ) + (c 1 : ℂ) ^ 2) = 2 * (s 2 : ℂ) * (ξ₁ : ℂ) := by
      exact_mod_cast (by
        rw [ξ₁_def]
        linear_combination -2 * s_two_sq + 2 * c_one_sq : 2 * (ξ₁ + c 1 ^ 2) = 2 * s 2 * ξ₁)
    calc
      ((s 2 : ℂ)⁻¹) * (2 * (ξ₁ : ℂ) + 2 * (c 1 : ℂ) ^ 2)
          = ((s 2 : ℂ)⁻¹) * (2 * ((ξ₁ : ℂ) + (c 1 : ℂ) ^ 2)) := by ring
      _ = ((s 2 : ℂ)⁻¹) * (2 * (s 2 : ℂ) * (ξ₁ : ℂ)) := by rw [hnum]
      _ = 2 * (ξ₁ : ℂ) := by field_simp [hs2ne]
  have h3 : ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) * (ξ₁ : ℂ) - (c 1 : ℂ)) = (c 1 : ℂ) := by
    have hξ : (ξ₁ : ℂ) - 1 = (s 2 : ℂ) := by rw [ξ₁_def]; push_cast; ring
    calc
      ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) * (ξ₁ : ℂ) - (c 1 : ℂ))
          = ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) * ((ξ₁ : ℂ) - 1)) := by ring
      _ = ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) * (s 2 : ℂ)) := by rw [hξ]
      _ = (c 1 : ℂ) := by field_simp [hs2ne]
  have h4 : (s 2 : ℂ) * (c 1 : ℂ) + ((s 2 : ℂ)⁻¹) * ((c 2 : ℂ) * (ξ₁ : ℂ) + (c 1 : ℂ) ^ 3) =
      (c 2 : ℂ) - (c 1 : ℂ) ^ 2 * (s 2 : ℂ) := by
    have hnum : (c 2 : ℂ) * (ξ₁ : ℂ) + (c 1 : ℂ) ^ 3 =
        (s 2 : ℂ) * ((c 2 : ℂ) - (c 1 : ℂ) ^ 2 * (s 2 : ℂ) - (s 2 : ℂ) * (c 1 : ℂ)) := by
      exact_mod_cast (by
        rw [ξ₁_def]
        calc
          c 2 * (1 + s 2) + c 1 ^ 3
              = c 2 + s 2 * c 2 + c 1 * c 1 ^ 2 := by ring
          _ = c 2 + (-s 1) + c 1 * (1 - c 1) := by rw [s_two_mul_c_two, c_one_sq]
          _ = c 2 - s 1 + c 1 - c 1 ^ 2 := by ring
          _ = c 2 - s 1 + c 1 - (1 - c 1) := by rw [c_one_sq]
          _ = -2 + c 1 - s 1 := by linear_combination c_one_add_c_two
          _ = -s 1 - (2 - c 1) := by ring
          _ = s 2 * c 2 - s 2 ^ 2 := by rw [s_two_mul_c_two, s_two_sq]
          _ = s 2 * (c 2 - (1 - c 1) * s 2 - s 2 * c 1) := by ring
          _ = s 2 * (c 2 - c 1 ^ 2 * s 2 - s 2 * c 1) := by rw [c_one_sq])
    rw [hnum]
    field_simp [hs2ne]
    ring
  ext k
  fin_cases k
  · simp only [f₁_def, uVec_def, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Pi.smul_apply, Matrix.smul_apply, Fin.sum_univ_five, smul_eq_mul,
      X₅_apply, Matrix.cons_val_zero, Fin.zero_eta, Fin.val_zero]
    rw [ℬ_anti_def]
    norm_num
    simp only [one_div]
    calc
      ((Real.sqrt 2 : ℂ)⁻¹) *
          (((s 2 : ℂ)⁻¹) * 2 * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹ * (ξ₁ : ℂ)) +
           ((s 2 : ℂ)⁻¹) * (2 * (c 1 : ℂ)) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹ * (c 1 : ℂ)))
          = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹)) * 2⁻¹ *
              (((s 2 : ℂ)⁻¹) * (2 * (ξ₁ : ℂ) + 2 * (c 1 : ℂ) ^ 2)) := by ring
      _ = (((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (2 * (ξ₁ : ℂ)) := by rw [hpre, h2]
  · simp only [f₁_def, uVec_def, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Pi.smul_apply, Matrix.smul_apply, Fin.sum_univ_five, smul_eq_mul,
      X₅_apply, Matrix.cons_val_zero, Fin.mk_one, Fin.val_one]
    rw [ℬ_anti_def]
    norm_num
    simp only [one_div]
    calc
      ((Real.sqrt 2 : ℂ)⁻¹) *
          (((s 1 : ℂ) + ((s 2 : ℂ)⁻¹) * (c 1 : ℂ)) *
            (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹ * (ξ₁ : ℂ)) +
           -(((s 2 : ℂ)⁻¹) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹ * (c 1 : ℂ))))
          = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹)) * 2⁻¹ *
              ((s 1 : ℂ) * (ξ₁ : ℂ) + ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) * (ξ₁ : ℂ) - (c 1 : ℂ))) := by
            ring
      _ = (((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * ((s 1 : ℂ) * (ξ₁ : ℂ) + (c 1 : ℂ)) := by
            rw [hpre, h3]
  · simp only [f₁_def, uVec_def, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Pi.smul_apply, Matrix.smul_apply, Fin.sum_univ_five, smul_eq_mul,
      X₅_apply, Matrix.cons_val_zero]
    rw [ℬ_anti_def]
    norm_num
    simp only [one_div]
    calc
      ((Real.sqrt 2 : ℂ)⁻¹) *
          (((s 2 : ℂ)⁻¹) * (c 2 : ℂ) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹ * (ξ₁ : ℂ)) +
           ((s 2 : ℂ) + ((s 2 : ℂ)⁻¹) * (c 1 : ℂ) ^ 2) *
             (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹ * (c 1 : ℂ)))
          = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹)) * 2⁻¹ *
              ((s 2 : ℂ) * (c 1 : ℂ) +
                ((s 2 : ℂ)⁻¹) * ((c 2 : ℂ) * (ξ₁ : ℂ) + (c 1 : ℂ) ^ 3)) := by ring
      _ = (((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) *
            ((c 2 : ℂ) - (c 1 : ℂ) ^ 2 * (s 2 : ℂ)) := by rw [hpre, h4]
  · simp only [f₁_def, uVec_def, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Pi.smul_apply, Matrix.smul_apply, Fin.sum_univ_five, smul_eq_mul,
      X₅_apply, Matrix.cons_val_zero]
    rw [ℬ_anti_def]
    norm_num
    rw [s_three_eq_neg_s_two]
    push_cast
    simp only [one_div]
    calc
      ((Real.sqrt 2 : ℂ)⁻¹) *
          (-((-(s 2 : ℂ) + -(((s 2 : ℂ)⁻¹) * (c 1 : ℂ) ^ 2)) *
            (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹ * (c 1 : ℂ))) +
           ((s 2 : ℂ)⁻¹) * (c 2 : ℂ) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹ * (ξ₁ : ℂ)))
          = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹)) * 2⁻¹ *
              ((s 2 : ℂ) * (c 1 : ℂ) +
                ((s 2 : ℂ)⁻¹) * ((c 2 : ℂ) * (ξ₁ : ℂ) + (c 1 : ℂ) ^ 3)) := by ring
      _ = (((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) *
            ((c 2 : ℂ) - (c 1 : ℂ) ^ 2 * (s 2 : ℂ)) := by rw [hpre, h4]
  · simp only [f₁_def, uVec_def, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Pi.smul_apply, Matrix.smul_apply, Fin.sum_univ_five, smul_eq_mul,
      X₅_apply, Matrix.cons_val_zero]
    rw [ℬ_anti_def]
    norm_num
    rw [s_four_eq_neg_s_one]
    push_cast
    simp only [one_div]
    calc
      ((Real.sqrt 2 : ℂ)⁻¹) *
          (-(((s 2 : ℂ)⁻¹) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹ * (c 1 : ℂ))) +
           -((-(s 1 : ℂ) + -(((s 2 : ℂ)⁻¹) * (c 1 : ℂ))) *
             (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹ * (ξ₁ : ℂ))))
          = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹)) * 2⁻¹ *
              ((s 1 : ℂ) * (ξ₁ : ℂ) + ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) * (ξ₁ : ℂ) - (c 1 : ℂ))) := by
            ring
      _ = (((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * ((s 1 : ℂ) * (ξ₁ : ℂ) + (c 1 : ℂ)) := by
            rw [hpre, h3]

/-- $\Phi_5 u = u$. -/
theorem Φ₅_mulVec_uVec : Φ₅.mulVec uVec = uVec := by
  have hinter : Φ₅ * A₅ = -Complex.I • (A₅ * Φ₅) := by
    have h := congrArg (fun M ↦ -Complex.I • M) A₅_intertwines_Φ₅
    ext k l
    have hkl := congrFun (congrFun h k) l
    simp only [Matrix.smul_apply, smul_eq_mul] at hkl ⊢
    linear_combination -hkl + (Φ₅ * A₅) k l * Complex.I_sq
  calc
    Φ₅.mulVec uVec = Φ₅.mulVec (A₅.mulVec f₁) := by rw [A₅_mulVec_f₁]
    _ = (Φ₅ * A₅).mulVec f₁ := by rw [Matrix.mulVec_mulVec]
    _ = (-Complex.I • (A₅ * Φ₅)).mulVec f₁ := by rw [hinter]
    _ = -Complex.I • (A₅.mulVec (Φ₅.mulVec f₁)) := by
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    _ = -Complex.I • (A₅.mulVec (Complex.I • f₁)) := by rw [Φ₅_mulVec_f₁]
    _ = (-Complex.I * Complex.I) • A₅.mulVec f₁ := by rw [Matrix.mulVec_smul, smul_smul]
    _ = uVec := by
      have hII : -Complex.I * Complex.I = 1 := by linear_combination -Complex.I_sq
      rw [hII, one_smul, A₅_mulVec_f₁]

/-- Eigenvalue equation $\mathcal{N}_5 f_1 = \lambda_1 f_1$. -/
theorem N₅_mulVec_f₁ : N₅.mulVec f₁ = (eigval 1 : ℂ) • f₁ := by
  rw [N₅_def, ← Matrix.mulVec_mulVec, A₅_mulVec_f₁,
    A₅_transpose_mulVec_of_isPdSymmetric_of_Φ₅_fix isPdSymmetric_uVec Φ₅_mulVec_uVec]
  have hsqrt : (Real.sqrt 2 : ℂ) * (Real.sqrt (2 * s 2 * ξ₁) : ℂ) =
      2 * (Real.sqrt (s 2 * ξ₁) : ℂ) := by
    have hpos : 0 ≤ s 2 * ξ₁ := by
      have hξ : 0 ≤ ξ₁ := by rw [ξ₁_def]; linarith [s_two_pos]
      exact mul_nonneg s_two_pos.le hξ
    exact_mod_cast (by
      rw [mul_assoc (2 : ℝ), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2) (s 2 * ξ₁),
        ← mul_assoc, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)])
  have hid1 : ((s 1 : ℂ) - (c 2 : ℂ)) * ((s 1 : ℂ) * (ξ₁ : ℂ) + (c 1 : ℂ)) +
      (c 1 : ℂ) * ((c 2 : ℂ) - (c 1 : ℂ) ^ 2 * (s 2 : ℂ)) =
      2 * (eigval 1 : ℂ) * (ξ₁ : ℂ) := by
    exact_mod_cast (by
      rw [eigval_one, ξ₁_def]
      have hR : 2 * ((c 1 * (s 2 - 1) + 7) / 2) * (1 + s 2) = 6 + 2 * c 1 + 7 * s 2 := by
        calc
          2 * ((c 1 * (s 2 - 1) + 7) / 2) * (1 + s 2)
              = (s 2 * c 1 - c 1 + 7) * (1 + s 2) := by ring
          _ = ((s 1 - s 2) - c 1 + 7) * (1 + s 2) := by rw [s_two_mul_c_one]
          _ = s 1 + s 1 * s 2 - s 2 - s 2 ^ 2 - c 1 - s 2 * c 1 + 7 + 7 * s 2 := by ring
          _ = s 1 + (c 1 - c 2) - s 2 - (2 - c 1) - c 1 - (s 1 - s 2) + 7 + 7 * s 2 := by
                rw [s_one_mul_s_two_eq_c_sub, s_two_sq, s_two_mul_c_one]
          _ = 5 + c 1 - c 2 + 7 * s 2 := by ring
          _ = 6 + 2 * c 1 + 7 * s 2 := by linear_combination -c_one_add_c_two
      calc
        (s 1 - c 2) * (s 1 * (1 + s 2) + c 1) + c 1 * (c 2 - c 1 ^ 2 * s 2)
            = s 1 ^ 2 + s 1 * (s 1 * s 2) + s 1 * c 1 - s 1 * c 2 - s 1 * (s 2 * c 2) -
                c 1 * c 2 + c 1 * c 2 - c 1 * c 1 ^ 2 * s 2 := by ring
        _ = (2 - c 2) + s 1 * (c 1 - c 2) + s 2 - (-(s 1 + s 2)) - s 1 * (-s 1) -
              c 1 * (1 - c 1) * s 2 := by
              rw [s_one_sq, s_one_mul_s_two_eq_c_sub, ← s_two_eq_s_one_mul_c_one,
                s_one_mul_c_two, s_two_mul_c_two, c_one_sq]; ring
        _ = 2 - c 2 + s 1 + 2 * s 2 + s 1 * c 1 - s 1 * c 2 + s 1 ^ 2 - s 2 * c 1 +
              (s 2 * c 1) * c 1 := by ring
        _ = 2 - c 2 + s 1 + 2 * s 2 + s 2 - (-(s 1 + s 2)) + (2 - c 2) - (s 1 - s 2) +
              (s 1 - s 2) * c 1 := by
              rw [← s_two_eq_s_one_mul_c_one, s_one_mul_c_two, s_one_sq, s_two_mul_c_one]
        _ = 4 - 2 * c 2 + s 1 + 5 * s 2 + s 1 * c 1 - s 2 * c 1 := by ring
        _ = 4 - 2 * c 2 + s 1 + 5 * s 2 + s 2 - (s 1 - s 2) := by
              rw [← s_two_eq_s_one_mul_c_one, s_two_mul_c_one]
        _ = 4 - 2 * c 2 + 7 * s 2 := by ring
        _ = 6 + 2 * c 1 + 7 * s 2 := by linear_combination -2 * c_one_add_c_two
        _ = 2 * ((c 1 * (s 2 - 1) + 7) / 2) * (1 + s 2) := hR.symm)
  have hid2 : ((s 1 : ℂ) * (ξ₁ : ℂ) + (c 1 : ℂ)) +
      ((s 2 : ℂ) - 1) * ((c 2 : ℂ) - (c 1 : ℂ) ^ 2 * (s 2 : ℂ)) =
      2 * (eigval 1 : ℂ) * (c 1 : ℂ) := by
    exact_mod_cast (by
      rw [eigval_one, ξ₁_def]
      have hR : 2 * ((c 1 * (s 2 - 1) + 7) / 2) * c 1 = -1 + 8 * c 1 - s 1 + 2 * s 2 := by
        calc
          2 * ((c 1 * (s 2 - 1) + 7) / 2) * c 1
              = c 1 ^ 2 * s 2 - c 1 ^ 2 + 7 * c 1 := by ring
          _ = (1 - c 1) * s 2 - (1 - c 1) + 7 * c 1 := by rw [c_one_sq]
          _ = s 2 - s 2 * c 1 - 1 + 8 * c 1 := by ring
          _ = s 2 - (s 1 - s 2) - 1 + 8 * c 1 := by rw [s_two_mul_c_one]
          _ = -1 + 8 * c 1 - s 1 + 2 * s 2 := by ring
      calc
        (s 1 * (1 + s 2) + c 1) + (s 2 - 1) * (c 2 - c 1 ^ 2 * s 2)
            = s 1 + s 1 * s 2 + c 1 + s 2 * c 2 - c 2 - c 1 ^ 2 * s 2 ^ 2 + c 1 ^ 2 * s 2 := by
              ring
        _ = s 1 + (c 1 - c 2) + c 1 + (-s 1) - c 2 - (1 - c 1) * (2 - c 1) + (1 - c 1) * s 2 := by
              rw [s_one_mul_s_two_eq_c_sub, s_two_mul_c_two, c_one_sq, s_two_sq]
        _ = 2 * c 1 - 2 * c 2 - 2 + 3 * c 1 - c 1 ^ 2 + s 2 - s 2 * c 1 := by ring
        _ = 6 * c 1 - 2 * c 2 - 3 - s 1 + 2 * s 2 := by
              rw [c_one_sq, s_two_mul_c_one]; ring
        _ = -1 + 8 * c 1 - s 1 + 2 * s 2 := by linear_combination -2 * c_one_add_c_two
        _ = 2 * ((c 1 * (s 2 - 1) + 7) / 2) * c 1 := hR.symm)
  have hev1 : ((c 1 : ℂ) * ((s 2 : ℂ) - 1) + 7) / 2 = (eigval 1 : ℂ) := by
    rw [eigval_one]; push_cast; ring
  have hpre : ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) =
      (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (2⁻¹ : ℂ) := by
    have hinv : ((Real.sqrt 2 : ℂ) * (Real.sqrt (2 * s 2 * ξ₁) : ℂ))⁻¹ =
        (2 * (Real.sqrt (s 2 * ξ₁) : ℂ))⁻¹ := congrArg Inv.inv hsqrt
    calc
      ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹)
          = ((Real.sqrt 2 : ℂ) * (Real.sqrt (2 * s 2 * ξ₁) : ℂ))⁻¹ * 2⁻¹ := by
            rw [mul_inv]; ring
      _ = (2 * (Real.sqrt (s 2 * ξ₁) : ℂ))⁻¹ * 2⁻¹ := by rw [hinv]
      _ = (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (2⁻¹ : ℂ) := by rw [mul_inv]; ring
  ext k
  fin_cases k <;>
    (simp only [uVec_def, f₁_def, X₅_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
       Pi.smul_apply, Fin.sum_univ_five, Matrix.cons_val_zero,
       Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, smul_eq_mul];
     rw [ℬ_sym_def];
     norm_num;
     (first
     | done
     | (try rw [s_three_eq_neg_s_two];
        try rw [s_four_eq_neg_s_one];
        push_cast;
        simp only [one_div];
        rw [hev1];
        (first
        | (calc
            ((Real.sqrt 2 : ℂ)⁻¹) *
                (((s 1 : ℂ) - (c 2 : ℂ)) * ((((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) *
                  ((s 1 : ℂ) * (ξ₁ : ℂ) + (c 1 : ℂ))) +
                 (c 1 : ℂ) * ((((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) *
                  ((c 2 : ℂ) - (c 1 : ℂ) ^ 2 * (s 2 : ℂ))))
                = (((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹)) *
                    (((s 1 : ℂ) - (c 2 : ℂ)) * ((s 1 : ℂ) * (ξ₁ : ℂ) + (c 1 : ℂ)) +
                      (c 1 : ℂ) * ((c 2 : ℂ) - (c 1 : ℂ) ^ 2 * (s 2 : ℂ))) := by ring
            _ = (eigval 1 : ℂ) * ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (ξ₁ : ℂ)) := by
                  rw [hpre, hid1]; ring)
        | (calc
            ((Real.sqrt 2 : ℂ)⁻¹) *
                ((((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * ((s 1 : ℂ) * (ξ₁ : ℂ) + (c 1 : ℂ)) +
                 ((s 2 : ℂ) - 1) * ((((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) *
                  ((c 2 : ℂ) - (c 1 : ℂ) ^ 2 * (s 2 : ℂ))))
                = (((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹)) *
                    (((s 1 : ℂ) * (ξ₁ : ℂ) + (c 1 : ℂ)) +
                      ((s 2 : ℂ) - 1) * ((c 2 : ℂ) - (c 1 : ℂ) ^ 2 * (s 2 : ℂ))) := by ring
            _ = (eigval 1 : ℂ) * ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (c 1 : ℂ)) := by
                  rw [hpre, hid2]; ring)
        | (calc
            ((Real.sqrt 2 : ℂ)⁻¹) *
                ((-(s 2 : ℂ) + 1) * ((((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) *
                  ((c 2 : ℂ) - (c 1 : ℂ) ^ 2 * (s 2 : ℂ))) +
                 -((((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) *
                  ((s 1 : ℂ) * (ξ₁ : ℂ) + (c 1 : ℂ))))
                = -((((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹)) *
                    (((s 1 : ℂ) * (ξ₁ : ℂ) + (c 1 : ℂ)) +
                      ((s 2 : ℂ) - 1) * ((c 2 : ℂ) - (c 1 : ℂ) ^ 2 * (s 2 : ℂ)))) := by ring
            _ = -((eigval 1 : ℂ) * ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (c 1 : ℂ))) := by
                  rw [hpre, hid2]; ring)
        | (calc
            ((Real.sqrt 2 : ℂ)⁻¹) *
                (-((c 1 : ℂ) * ((((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) *
                  ((c 2 : ℂ) - (c 1 : ℂ) ^ 2 * (s 2 : ℂ)))) +
                 (-(s 1 : ℂ) + (c 2 : ℂ)) * ((((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) *
                  ((s 1 : ℂ) * (ξ₁ : ℂ) + (c 1 : ℂ))))
                = -((((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (2 * s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹)) *
                    (((s 1 : ℂ) - (c 2 : ℂ)) * ((s 1 : ℂ) * (ξ₁ : ℂ) + (c 1 : ℂ)) +
                      (c 1 : ℂ) * ((c 2 : ℂ) - (c 1 : ℂ) ^ 2 * (s 2 : ℂ)))) := by ring
            _ = -((eigval 1 : ℂ) * ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (ξ₁ : ℂ))) := by
                  rw [hpre, hid1]; ring)))))

/-! ### Additional parity-definite Proposition 1 bridges -/

/-- For a $P_d$-symmetric vector $f$ with $\Phi_5 f = -f$,
$A_5 f = \frac{1}{\sqrt{2}}(X_5 + \mathcal{B}^{(s)}) f$. -/
theorem A₅_mulVec_of_isPdSymmetric_of_Φ₅_neg {f : Fin 5 → ℂ}
    (hsym : IsPdSymmetric f) (hΦ : Φ₅.mulVec f = -f) :
    A₅.mulVec f = ((Real.sqrt 2 : ℂ)⁻¹) • (X₅ + ℬ_sym).mulVec f := by
  have hY : D₅.mulVec f = -Complex.I • (Φ₅ * X₅).mulVec f := by
    have hD : D₅ = Complex.I • (Φ₅ * X₅ * Φ₅ᴴ) := by
      rw [← Y₅_eq_Φ₅_mul_X₅_mul_Φ₅_conjTranspose, Y₅_def]
      ext k l
      simp only [Matrix.smul_apply, smul_eq_mul]
      linear_combination (D₅ k l) * Complex.I_sq
    have hΦH : Φ₅ᴴ.mulVec f = -f := by
      calc
        Φ₅ᴴ.mulVec f = Φ₅ᴴ.mulVec (-(-f)) := by rw [neg_neg]
        _ = Φ₅ᴴ.mulVec (-(Φ₅.mulVec f)) := by rw [hΦ]
        _ = -(Φ₅ᴴ.mulVec (Φ₅.mulVec f)) := by rw [Matrix.mulVec_neg]
        _ = -((Φ₅ᴴ * Φ₅).mulVec f) := by rw [Matrix.mulVec_mulVec]
        _ = -f := by rw [Φ₅_conjTranspose_mul, Matrix.one_mulVec]
    rw [hD, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hΦH, Matrix.mulVec_neg, smul_neg,
      neg_smul]
  have hprop : -Complex.I • (Φ₅ * X₅).mulVec f = ℬ_sym.mulVec f := by
    rw [proposition_1_symmetric, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      𝒜_sym_mulVec_of_isPdSymmetric hsym, smul_zero, zero_add]
    ext k
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination -(ℬ_sym.mulVec f k) * Complex.I_sq
  rw [A₅_def, Matrix.smul_mulVec, Matrix.add_mulVec, hY, hprop, Matrix.add_mulVec]

/-- For a $P_d$-symmetric vector $f$ with $\Phi_5 f = f$,
$A_5 f = \frac{1}{\sqrt{2}}(X_5 - \mathcal{B}^{(s)}) f$. -/
theorem A₅_mulVec_of_isPdSymmetric_of_Φ₅_fix {f : Fin 5 → ℂ}
    (hsym : IsPdSymmetric f) (hΦ : Φ₅.mulVec f = f) :
    A₅.mulVec f = ((Real.sqrt 2 : ℂ)⁻¹) • (X₅ - ℬ_sym).mulVec f := by
  have hY : D₅.mulVec f = Complex.I • (Φ₅ * X₅).mulVec f := by
    have hD : D₅ = Complex.I • (Φ₅ * X₅ * Φ₅ᴴ) := by
      rw [← Y₅_eq_Φ₅_mul_X₅_mul_Φ₅_conjTranspose, Y₅_def]
      ext k l
      simp only [Matrix.smul_apply, smul_eq_mul]
      linear_combination (D₅ k l) * Complex.I_sq
    have hΦH : Φ₅ᴴ.mulVec f = f := by
      calc
        Φ₅ᴴ.mulVec f = Φ₅ᴴ.mulVec (Φ₅.mulVec f) := by rw [hΦ]
        _ = (Φ₅ᴴ * Φ₅).mulVec f := by rw [Matrix.mulVec_mulVec]
        _ = f := by rw [Φ₅_conjTranspose_mul, Matrix.one_mulVec]
    rw [hD, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hΦH]
  have hprop : Complex.I • (Φ₅ * X₅).mulVec f = -(ℬ_sym.mulVec f) := by
    rw [proposition_1_symmetric, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      𝒜_sym_mulVec_of_isPdSymmetric hsym, smul_zero, zero_add]
    ext k
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination (ℬ_sym.mulVec f k) * Complex.I_sq
  rw [A₅_def, Matrix.smul_mulVec, Matrix.add_mulVec, hY, hprop, ← sub_eq_add_neg,
    Matrix.sub_mulVec]

/-- For a $P_d$-antisymmetric vector $f$ with $\Phi_5 f = -i f$,
$A_5 f = \frac{1}{\sqrt{2}}(X_5 - s_2^{-1} \mathcal{B}^{(a)}) f$. -/
theorem A₅_mulVec_of_isPdAntisymmetric_of_Φ₅_neg_I {f : Fin 5 → ℂ}
    (hanti : IsPdAntisymmetric f) (hΦ : Φ₅.mulVec f = -Complex.I • f) :
    A₅.mulVec f = ((Real.sqrt 2 : ℂ)⁻¹) • (X₅ - ((s 2 : ℂ)⁻¹) • ℬ_anti).mulVec f := by
  have hD : D₅.mulVec f = -((Φ₅ * X₅).mulVec f) := by
    have hDeq : D₅ = Complex.I • (Φ₅ * X₅ * Φ₅ᴴ) := by
      rw [← Y₅_eq_Φ₅_mul_X₅_mul_Φ₅_conjTranspose, Y₅_def]
      ext k l
      simp only [Matrix.smul_apply, smul_eq_mul]
      linear_combination (D₅ k l) * Complex.I_sq
    have hΦH : Φ₅ᴴ.mulVec f = Complex.I • f := by
      simpa using Φ₅_conjTranspose_mulVec_of_Φ₅_mulVec hΦ
    rw [hDeq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hΦH, Matrix.mulVec_smul, smul_smul]
    have hII : Complex.I * Complex.I = -1 := by linear_combination Complex.I_sq
    rw [hII, neg_one_smul]
  rw [A₅_def, Matrix.smul_mulVec, Matrix.add_mulVec, hD, ← sub_eq_add_neg,
    proposition_1_antisymmetric, Matrix.smul_mulVec, Matrix.add_mulVec,
    𝒜_anti_mulVec_of_isPdAntisymmetric hanti, zero_add, Matrix.sub_mulVec, Matrix.smul_mulVec]

/-! ### Step $3^\circ$: Second excited eigenvector $f_2$ and eigenvalue $\lambda_2$ -/

/-- Unit-length $P_d$-symmetric second excited eigenvector
$f_2 = \frac{1}{2 s_2}(-2 c_1, 1, 1, 1, 1)^{\intercal}$. -/
noncomputable def f₂ : Fin 5 → ℂ :=
  ((2 * s 2 : ℂ)⁻¹) • ![(-2 * c 1 : ℂ), 1, 1, 1, 1]

lemma f₂_def : f₂ = ((2 * s 2 : ℂ)⁻¹) • ![(-2 * c 1 : ℂ), 1, 1, 1, 1] := rfl

/-- $P_d$-symmetry of the second excited eigenvector $f_2$. -/
theorem isPdSymmetric_f₂ : IsPdSymmetric f₂ := by
  rw [isPdSymmetric_iff]
  simp [f₂_def]

/-- Unit Euclidean norm $(f_2, f_2) = 1$. -/
theorem inner_f₂_f₂ : star f₂ ⬝ᵥ f₂ = 1 := by
  have := s_two_pos
  have hs2ne : (s 2 : ℂ) ≠ 0 := by exact_mod_cast s_two_pos.ne'
  have hraw : (-2 * (c 1 : ℂ)) ^ 2 + 4 = (2 * (s 2 : ℂ)) ^ 2 := by
    exact_mod_cast (by
      linear_combination 4 * c_one_sq - 4 * s_two_sq :
      (-2 * c 1) ^ 2 + 4 = (2 * s 2) ^ 2)
  simp [f₂_def, dotProduct, Fin.sum_univ_five, map_ofNat]
  norm_num
  field_simp [hs2ne]
  linear_combination hraw

/-- Ladder relation $A_5^{\intercal} f_1 = \sqrt{\lambda_2} f_2$. -/
theorem A₅_transpose_mulVec_f₁ :
    A₅ᵀ.mulVec f₁ = (Real.sqrt (eigval 2) : ℂ) • f₂ := by
  rw [A₅_transpose_mulVec_of_isPdAntisymmetric_of_Φ₅_I isPdAntisymmetric_f₁ Φ₅_mulVec_f₁]
  have := s_two_pos
  have := s_one_pos
  have := c_two_neg
  have hs2ne : (s 2 : ℂ) ≠ 0 := by exact_mod_cast s_two_pos.ne'
  have hc1ne : (c 1 : ℂ) ≠ 0 := by exact_mod_cast c_one_pos.ne'
  have hev2_sqrt : (Real.sqrt (s 1 * (s 1 - c 2)) : ℂ) / (Real.sqrt 2 : ℂ) =
      (Real.sqrt (eigval 2) : ℂ) := by
    exact_mod_cast (by
      have hpos : 0 ≤ s 1 * (s 1 - c 2) := by nlinarith
      rw [eigval_two, Real.sqrt_div hpos] :
      Real.sqrt (s 1 * (s 1 - c 2)) / Real.sqrt 2 = Real.sqrt (eigval 2))
  have hpos1 : 0 < s 2 * ξ₁ := by
    have hξ : 0 < ξ₁ := by rw [ξ₁_def]; linarith [s_two_pos]
    exact mul_pos s_two_pos hξ
  have hscale :
      (Real.sqrt (eigval 2)) * (Real.sqrt 2 * (2 * Real.sqrt (s 2 * ξ₁))) =
        2 * s 1 * ξ₁ := by
    have hsq :
        ((Real.sqrt (eigval 2)) * (Real.sqrt 2 * (2 * Real.sqrt (s 2 * ξ₁)))) ^ 2 =
          (2 * s 1 * ξ₁) ^ 2 := by
      have hsq1 : (Real.sqrt (eigval 2)) ^ 2 = eigval 2 := Real.sq_sqrt eigval_two_pos.le
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
      have hsq3 : (Real.sqrt (s 2 * ξ₁)) ^ 2 = s 2 * ξ₁ := Real.sq_sqrt hpos1.le
      have hrel : 2 * eigval 2 * s 2 = s 1 ^ 2 * ξ₁ := by
        rw [eigval_two, ξ₁_def]
        calc
          2 * (s 1 * (s 1 - c 2) / 2) * s 2
              = s 1 ^ 2 * s 2 - s 1 * (s 2 * c 2) := by ring
          _ = s 1 ^ 2 * s 2 - s 1 * (-s 1) := by rw [s_two_mul_c_two]
          _ = s 1 ^ 2 * (1 + s 2) := by ring
      calc
        ((Real.sqrt (eigval 2)) * (Real.sqrt 2 * (2 * Real.sqrt (s 2 * ξ₁)))) ^ 2
            = (Real.sqrt (eigval 2)) ^ 2 *
                ((Real.sqrt 2) ^ 2 * (4 * (Real.sqrt (s 2 * ξ₁)) ^ 2)) := by
              ring
        _ = 4 * (2 * eigval 2 * s 2) * ξ₁ := by rw [hsq1, hsq2, hsq3]; ring
        _ = 4 * (s 1 ^ 2 * ξ₁) * ξ₁ := by rw [hrel]
        _ = (2 * s 1 * ξ₁) ^ 2 := by ring
    have hrhs_pos : 0 ≤ 2 * s 1 * ξ₁ := by
      have hξ : 0 ≤ ξ₁ := by rw [ξ₁_def]; linarith [s_two_pos]
      positivity
    have hlhs_pos : 0 ≤ Real.sqrt (eigval 2) * (Real.sqrt 2 * (2 * Real.sqrt (s 2 * ξ₁))) := by
      positivity
    nlinarith
  have hscaleC :
      ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) *
        ((ξ₁ : ℂ) / (c 1 : ℂ)) =
        (Real.sqrt (eigval 2) : ℂ) * (((s 2 : ℂ)⁻¹) * 2⁻¹) := by
    have hsC : (Real.sqrt (eigval 2) : ℂ) * ((Real.sqrt 2 : ℂ) * (2 * (Real.sqrt (s 2 * ξ₁) : ℂ))) =
        2 * (s 1 : ℂ) * (ξ₁ : ℂ) := by exact_mod_cast hscale
    have hden1 : (Real.sqrt 2 : ℂ) * (2 * (Real.sqrt (s 2 * ξ₁) : ℂ)) ≠ 0 := by
      exact_mod_cast (by positivity : 0 < Real.sqrt 2 * (2 * Real.sqrt (s 2 * ξ₁))).ne'
    have hden2 : 2 * (s 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 2 * s 2).ne'
    have hs2 : (s 2 : ℂ) = (s 1 : ℂ) * (c 1 : ℂ) := by exact_mod_cast s_two_eq_s_one_mul_c_one
    have hinv1 : ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) =
        ((Real.sqrt 2 : ℂ) * (2 * (Real.sqrt (s 2 * ξ₁) : ℂ)))⁻¹ := by
      rw [mul_inv]; ring
    have hinv2 : ((s 2 : ℂ)⁻¹) * (2⁻¹ : ℂ) = (2 * (s 2 : ℂ))⁻¹ := by rw [mul_inv]; ring
    rw [hinv1, hinv2]
    set D1 : ℂ := (Real.sqrt 2 : ℂ) * (2 * (Real.sqrt (s 2 * ξ₁) : ℂ))
    set D2 : ℂ := 2 * (s 2 : ℂ)
    have h1 : D1 * (D1⁻¹ * ((ξ₁ : ℂ) / (c 1 : ℂ))) * ((c 1 : ℂ) * D2) =
        D1 * ((Real.sqrt (eigval 2) : ℂ) * D2⁻¹) * ((c 1 : ℂ) * D2) := by
      calc
        D1 * (D1⁻¹ * ((ξ₁ : ℂ) / (c 1 : ℂ))) * ((c 1 : ℂ) * D2)
            = (D1 * D1⁻¹) * (((ξ₁ : ℂ) / (c 1 : ℂ)) * (c 1 : ℂ)) * D2 := by ring
        _ = 1 * (ξ₁ : ℂ) * (2 * (s 2 : ℂ)) := by
              rw [mul_inv_cancel₀ hden1, div_mul_cancel₀ _ hc1ne]
        _ = (2 * (s 1 : ℂ) * (ξ₁ : ℂ)) * (c 1 : ℂ) := by rw [hs2]; ring
        _ = ((Real.sqrt (eigval 2) : ℂ) * D1) * (c 1 : ℂ) := by rw [← hsC]
        _ = D1 * ((Real.sqrt (eigval 2) : ℂ) * (D2⁻¹ * D2)) * (c 1 : ℂ) := by
              rw [inv_mul_cancel₀ hden2, mul_one]; ring
        _ = D1 * ((Real.sqrt (eigval 2) : ℂ) * D2⁻¹) * ((c 1 : ℂ) * D2) := by ring
    exact mul_right_cancel₀ (mul_ne_zero hc1ne hden2) (mul_left_cancel₀ hden1 (by
      simpa only [mul_assoc] using h1))
  have hrow0 : ((s 2 : ℂ)⁻¹) * (-2 * (ξ₁ : ℂ) - 2 * (c 1 : ℂ) ^ 2) =
      (-2 * (c 1 : ℂ)) * ((ξ₁ : ℂ) / (c 1 : ℂ)) := by
    have hnum : -2 * (ξ₁ : ℂ) - 2 * (c 1 : ℂ) ^ 2 = -2 * (s 2 : ℂ) * (ξ₁ : ℂ) := by
      exact_mod_cast (by
        rw [ξ₁_def]
        linear_combination 2 * s_two_sq - 2 * c_one_sq : -2 * ξ₁ - 2 * c 1 ^ 2 = -2 * s 2 * ξ₁)
    rw [hnum]
    field_simp [hs2ne, hc1ne]
  have hrow1 : (s 1 : ℂ) * (ξ₁ : ℂ) - ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) * (ξ₁ : ℂ) - (c 1 : ℂ)) =
      (ξ₁ : ℂ) / (c 1 : ℂ) := by
    have hξ : (ξ₁ : ℂ) - 1 = (s 2 : ℂ) := by rw [ξ₁_def]; push_cast; ring
    have hnum : (c 1 : ℂ) * (ξ₁ : ℂ) - (c 1 : ℂ) = (c 1 : ℂ) * (s 2 : ℂ) := by
      linear_combination (c 1 : ℂ) * hξ
    have hid : (c 1 : ℂ) * ((s 1 : ℂ) * (ξ₁ : ℂ) - (c 1 : ℂ)) = (ξ₁ : ℂ) := by
      exact_mod_cast (by
        rw [ξ₁_def]
        calc
          c 1 * (s 1 * (1 + s 2) - c 1)
              = (s 1 * c 1) * (1 + s 2) - c 1 ^ 2 := by ring
          _ = s 2 * (1 + s 2) - (1 - c 1) := by rw [← s_two_eq_s_one_mul_c_one, c_one_sq]
          _ = s 2 + s 2 ^ 2 - 1 + c 1 := by ring
          _ = s 2 + (2 - c 1) - 1 + c 1 := by rw [s_two_sq]
          _ = 1 + s 2 := by ring)
    rw [hnum]
    field_simp [hs2ne, hc1ne]
    exact hid
  have hrow2 : -((s 2 : ℂ)⁻¹) * ((c 2 : ℂ) * (ξ₁ : ℂ)) +
      ((s 2 : ℂ) - ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) ^ 2)) * (c 1 : ℂ) =
      (ξ₁ : ℂ) / (c 1 : ℂ) := by
    have hid : (c 1 : ℂ) * (-((c 2 : ℂ) * (ξ₁ : ℂ)) + (c 1 : ℂ) * ((s 2 : ℂ) ^ 2 - (c 1 : ℂ) ^ 2)) =
        (s 2 : ℂ) * (ξ₁ : ℂ) := by
      exact_mod_cast (by
        rw [ξ₁_def]
        calc
          c 1 * (-(c 2 * (1 + s 2)) + c 1 * (s 2 ^ 2 - c 1 ^ 2))
              = (-c 2 - s 2 * c 2 + ((2 - c 1) - (1 - c 1)) * c 1) * c 1 := by
                rw [s_two_sq, c_one_sq]; ring
          _ = (-c 2 - (-s 1) + c 1) * c 1 := by rw [s_two_mul_c_two]; ring
          _ = (-(-1 - c 1) + s 1 + c 1) * c 1 := by linear_combination -c 1 * c_one_add_c_two
          _ = c 1 + 2 * c 1 ^ 2 + s 1 * c 1 := by ring
          _ = c 1 + 2 * (1 - c 1) + s 2 := by rw [c_one_sq, ← s_two_eq_s_one_mul_c_one]
          _ = (2 - c 1) + s 2 := by ring
          _ = s 2 ^ 2 + s 2 := by rw [s_two_sq]
          _ = s 2 * (1 + s 2) := by ring)
    field_simp [hs2ne, hc1ne]
    exact hid
  ext k
  fin_cases k <;>
    (simp only [f₁_def, f₂_def, X₅_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
       Pi.smul_apply, Matrix.smul_apply, Fin.sum_univ_five, Matrix.cons_val_zero,
       Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, smul_eq_mul];
     rw [ℬ_anti_def];
     norm_num;
     try rw [s_three_eq_neg_s_two];
     try rw [s_four_eq_neg_s_one];
     rw [hev2_sqrt];
     push_cast;
     simp only [one_div];
     (first
     | (calc
         ((Real.sqrt 2 : ℂ)⁻¹) *
             (-(((s 2 : ℂ)⁻¹) * 2 * ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (ξ₁ : ℂ))) +
              -(((s 2 : ℂ)⁻¹) * (2 * (c 1 : ℂ)) *
                ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (c 1 : ℂ))))
             = (((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹)) *
                 (((s 2 : ℂ)⁻¹) * (-2 * (ξ₁ : ℂ) - 2 * (c 1 : ℂ) ^ 2)) := by ring
         _ = (((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) *
               ((ξ₁ : ℂ) / (c 1 : ℂ))) * (-2 * (c 1 : ℂ)) := by rw [hrow0]; ring
         _ = -((Real.sqrt (eigval 2) : ℂ) * ((((s 2 : ℂ)⁻¹) * 2⁻¹) * (2 * (c 1 : ℂ)))) := by
               rw [hscaleC]; ring)
     | (calc
         ((Real.sqrt 2 : ℂ)⁻¹) *
             (((s 1 : ℂ) - ((s 2 : ℂ)⁻¹) * (c 1 : ℂ)) *
               ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (ξ₁ : ℂ)) +
              ((s 2 : ℂ)⁻¹) * ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (c 1 : ℂ)))
             = (((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹)) *
                 ((s 1 : ℂ) * (ξ₁ : ℂ) - ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) * (ξ₁ : ℂ) - (c 1 : ℂ))) := by
               ring
         _ = (((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) *
               ((ξ₁ : ℂ) / (c 1 : ℂ))) := by rw [hrow1]
         _ = (Real.sqrt (eigval 2) : ℂ) * (((s 2 : ℂ)⁻¹) * 2⁻¹) := hscaleC)
     | (calc
         ((Real.sqrt 2 : ℂ)⁻¹) *
             (-(((s 2 : ℂ)⁻¹) * (c 2 : ℂ) * ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (ξ₁ : ℂ))) +
              ((s 2 : ℂ) - ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) ^ 2)) *
                ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (c 1 : ℂ)))
             = (((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹)) *
                 (-((s 2 : ℂ)⁻¹) * ((c 2 : ℂ) * (ξ₁ : ℂ)) +
                   ((s 2 : ℂ) - ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) ^ 2)) * (c 1 : ℂ)) := by ring
         _ = (((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) *
               ((ξ₁ : ℂ) / (c 1 : ℂ))) := by rw [hrow2]
         _ = (Real.sqrt (eigval 2) : ℂ) * (((s 2 : ℂ)⁻¹) * 2⁻¹) := hscaleC)
     | (calc
         ((Real.sqrt 2 : ℂ)⁻¹) *
             (-((-(s 2 : ℂ) + ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) ^ 2)) *
               ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (c 1 : ℂ))) +
              -(((s 2 : ℂ)⁻¹) * (c 2 : ℂ) * ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (ξ₁ : ℂ))))
             = (((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹)) *
                 (-((s 2 : ℂ)⁻¹) * ((c 2 : ℂ) * (ξ₁ : ℂ)) +
                   ((s 2 : ℂ) - ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) ^ 2)) * (c 1 : ℂ)) := by ring
         _ = (((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) *
               ((ξ₁ : ℂ) / (c 1 : ℂ))) := by rw [hrow2]
         _ = (Real.sqrt (eigval 2) : ℂ) * (((s 2 : ℂ)⁻¹) * 2⁻¹) := hscaleC)
     | (calc
         ((Real.sqrt 2 : ℂ)⁻¹) *
             (((s 2 : ℂ)⁻¹) * ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (c 1 : ℂ)) +
              -((-(s 1 : ℂ) + ((s 2 : ℂ)⁻¹) * (c 1 : ℂ)) *
                ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (ξ₁ : ℂ))))
             = (((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹)) *
                 ((s 1 : ℂ) * (ξ₁ : ℂ) - ((s 2 : ℂ)⁻¹) * ((c 1 : ℂ) * (ξ₁ : ℂ) - (c 1 : ℂ))) := by
               ring
         _ = (((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) *
               ((ξ₁ : ℂ) / (c 1 : ℂ))) := by rw [hrow1]
         _ = (Real.sqrt (eigval 2) : ℂ) * (((s 2 : ℂ)⁻¹) * 2⁻¹) := hscaleC)))

/-- $\Phi_5 f_2 = -f_2$. -/
theorem Φ₅_mulVec_f₂ : Φ₅.mulVec f₂ = -f₂ := by
  have hΦ1 := Φ₅_mulVec_A₅_transpose_mulVec Φ₅_mulVec_f₁
  rw [A₅_transpose_mulVec_f₁, Matrix.mulVec_smul, smul_smul] at hΦ1
  have hne : (Real.sqrt (eigval 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr eigval_two_pos).ne'
  have hII : Complex.I * Complex.I = -1 := by linear_combination Complex.I_sq
  rw [hII, neg_one_mul] at hΦ1
  ext k
  have hk := congrFun hΦ1 k
  simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hk ⊢
  exact mul_left_cancel₀ hne (by linear_combination hk)

/-- Lowering relation $A_5 f_2 = \sqrt{\lambda_2} f_1$. -/
theorem A₅_mulVec_f₂ : A₅.mulVec f₂ = (Real.sqrt (eigval 2) : ℂ) • f₁ := by
  rw [A₅_mulVec_of_isPdSymmetric_of_Φ₅_neg isPdSymmetric_f₂ Φ₅_mulVec_f₂]
  have := c_one_pos
  have := s_one_pos
  have := c_two_neg
  have hc1ne : (c 1 : ℂ) ≠ 0 := by exact_mod_cast c_one_pos.ne'
  have hs2ne : (s 2 : ℂ) ≠ 0 := by exact_mod_cast s_two_pos.ne'
  have hev2_sqrt : (Real.sqrt (s 1 * (s 1 - c 2)) : ℂ) / (Real.sqrt 2 : ℂ) =
      (Real.sqrt (eigval 2) : ℂ) := by
    exact_mod_cast (by
      have hpos : 0 ≤ s 1 * (s 1 - c 2) := by nlinarith
      rw [eigval_two, Real.sqrt_div hpos] :
      Real.sqrt (s 1 * (s 1 - c 2)) / Real.sqrt 2 = Real.sqrt (eigval 2))
  have hpos1 : 0 < s 2 * ξ₁ := by
    have hξ : 0 < ξ₁ := by rw [ξ₁_def]; linarith [s_two_pos]
    exact mul_pos s_two_pos hξ
  have hscale :
      (Real.sqrt (eigval 2)) * (2 * c 1) = Real.sqrt 2 * Real.sqrt (s 2 * ξ₁) := by
    have hsq :
        ((Real.sqrt (eigval 2)) * (2 * c 1)) ^ 2 = (Real.sqrt 2 * Real.sqrt (s 2 * ξ₁)) ^ 2 := by
      have hsq1 : (Real.sqrt (eigval 2)) ^ 2 = eigval 2 := Real.sq_sqrt eigval_two_pos.le
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
      have hsq3 : (Real.sqrt (s 2 * ξ₁)) ^ 2 = s 2 * ξ₁ := Real.sq_sqrt hpos1.le
      calc
        ((Real.sqrt (eigval 2)) * (2 * c 1)) ^ 2
            = 4 * c 1 ^ 2 * (Real.sqrt (eigval 2)) ^ 2 := by ring
        _ = 4 * c 1 ^ 2 * eigval 2 := by rw [hsq1]
        _ = 2 * (s 1 * c 1) * (s 1 * c 1 - c 1 * c 2) := by rw [eigval_two]; ring
        _ = 2 * s 2 * (s 2 + 1) := by rw [← s_two_eq_s_one_mul_c_one, c_one_mul_c_two]; ring
        _ = 2 * (s 2 * ξ₁) := by rw [ξ₁_def]; ring
        _ = (Real.sqrt 2 * Real.sqrt (s 2 * ξ₁)) ^ 2 := by rw [mul_pow, hsq2, hsq3]
    have hlhs_pos : 0 ≤ Real.sqrt (eigval 2) * (2 * c 1) := by positivity
    have hrhs_pos : 0 ≤ Real.sqrt 2 * Real.sqrt (s 2 * ξ₁) := by positivity
    nlinarith
  have hscaleC :
      ((Real.sqrt 2 : ℂ)⁻¹) * (((c 1 : ℂ)⁻¹) * 2⁻¹) =
        (Real.sqrt (eigval 2) : ℂ) * (((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) := by
    have hsC : (Real.sqrt (eigval 2) : ℂ) * (2 * (c 1 : ℂ)) =
        (Real.sqrt 2 : ℂ) * (Real.sqrt (s 2 * ξ₁) : ℂ) := by exact_mod_cast hscale
    have hden1 : (Real.sqrt 2 : ℂ) * (2 * (c 1 : ℂ)) ≠ 0 := by
      exact_mod_cast (by positivity : 0 < Real.sqrt 2 * (2 * c 1)).ne'
    have hden2 : 2 * (Real.sqrt (s 2 * ξ₁) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : 0 < 2 * Real.sqrt (s 2 * ξ₁)).ne'
    have hinv1 : ((Real.sqrt 2 : ℂ)⁻¹) * (((c 1 : ℂ)⁻¹) * 2⁻¹) =
        ((Real.sqrt 2 : ℂ) * (2 * (c 1 : ℂ)))⁻¹ := by rw [mul_inv]; ring
    have hinv2 : ((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * (2⁻¹ : ℂ) =
        (2 * (Real.sqrt (s 2 * ξ₁) : ℂ))⁻¹ := by rw [mul_inv]; ring
    rw [hinv1, hinv2]
    have hsqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)
    set D1 : ℂ := (Real.sqrt 2 : ℂ) * (2 * (c 1 : ℂ))
    set D2 : ℂ := 2 * (Real.sqrt (s 2 * ξ₁) : ℂ)
    have h1 : D1 * D1⁻¹ * D2 = D1 * ((Real.sqrt (eigval 2) : ℂ) * D2⁻¹) * D2 := by
      calc
        D1 * D1⁻¹ * D2 = 1 * D2 := by rw [mul_inv_cancel₀ hden1]
        _ = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * (Real.sqrt (s 2 * ξ₁) : ℂ) := by
              dsimp [D2]; rw [hsqrt2]; ring
        _ = (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (Real.sqrt (s 2 * ξ₁) : ℂ)) := by ring
        _ = (Real.sqrt 2 : ℂ) * ((Real.sqrt (eigval 2) : ℂ) * (2 * (c 1 : ℂ))) := by rw [← hsC]
        _ = D1 * ((Real.sqrt (eigval 2) : ℂ) * (D2⁻¹ * D2)) := by
              rw [inv_mul_cancel₀ hden2, mul_one]; dsimp [D1]; ring
        _ = D1 * ((Real.sqrt (eigval 2) : ℂ) * D2⁻¹) * D2 := by ring
    exact mul_right_cancel₀ hden2 (mul_left_cancel₀ hden1 (by simpa only [mul_assoc] using h1))
  have hrow1 : (s 1 : ℂ) - (c 2 : ℂ) + (c 1 : ℂ) = ((s 2 : ℂ) / (c 1 : ℂ)) * (ξ₁ : ℂ) := by
    have hid : (c 1 : ℂ) * ((s 1 : ℂ) - (c 2 : ℂ) + (c 1 : ℂ)) = (s 2 : ℂ) * (ξ₁ : ℂ) := by
      exact_mod_cast (by
        rw [ξ₁_def]
        calc
          c 1 * (s 1 - c 2 + c 1)
              = s 1 * c 1 - c 1 * c 2 + c 1 ^ 2 := by ring
          _ = s 2 - (-1) + (1 - c 1) := by
                rw [← s_two_eq_s_one_mul_c_one, c_one_mul_c_two, c_one_sq]
          _ = s 2 + (2 - c 1) := by ring
          _ = s 2 + s 2 ^ 2 := by rw [s_two_sq]
          _ = s 2 * (1 + s 2) := by ring)
    field_simp [hc1ne]
    exact hid
  ext k
  fin_cases k <;>
    (simp only [f₂_def, f₁_def, X₅_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
       Pi.smul_apply, Fin.sum_univ_five, Matrix.cons_val_zero,
       Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, smul_eq_mul];
     rw [ℬ_sym_def];
     norm_num;
     (first
     | done
     | (try rw [s_three_eq_neg_s_two];
        try rw [s_four_eq_neg_s_one];
        rw [hev2_sqrt];
        push_cast;
        simp only [one_div];
        (first
        | (calc
            ((Real.sqrt 2 : ℂ)⁻¹) *
                (((s 1 : ℂ) - (c 2 : ℂ)) * (((s 2 : ℂ)⁻¹) * 2⁻¹) +
                 (c 1 : ℂ) * (((s 2 : ℂ)⁻¹) * 2⁻¹))
                = ((Real.sqrt 2 : ℂ)⁻¹) * (((s 2 : ℂ)⁻¹) * 2⁻¹) *
                    ((s 1 : ℂ) - (c 2 : ℂ) + (c 1 : ℂ)) := by ring
            _ = ((Real.sqrt 2 : ℂ)⁻¹) * (((s 2 : ℂ)⁻¹) * 2⁻¹) *
                  (((s 2 : ℂ) / (c 1 : ℂ)) * (ξ₁ : ℂ)) := by rw [hrow1]
            _ = (((Real.sqrt 2 : ℂ)⁻¹) * (((c 1 : ℂ)⁻¹) * 2⁻¹)) * (ξ₁ : ℂ) := by
                  field_simp [hs2ne, hc1ne]
            _ = (Real.sqrt (eigval 2) : ℂ) *
                  ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (ξ₁ : ℂ)) := by
                  rw [hscaleC]; ring)
        | (calc
            ((Real.sqrt 2 : ℂ)⁻¹) *
                (((s 2 : ℂ)⁻¹) * 2⁻¹ + ((s 2 : ℂ) - 1) * (((s 2 : ℂ)⁻¹) * 2⁻¹))
                = (((Real.sqrt 2 : ℂ)⁻¹) * (((c 1 : ℂ)⁻¹) * 2⁻¹)) * (c 1 : ℂ) := by
                  field_simp [hs2ne, hc1ne]; ring
            _ = (Real.sqrt (eigval 2) : ℂ) *
                  ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (c 1 : ℂ)) := by
                  rw [hscaleC]; ring)
        | (calc
            ((Real.sqrt 2 : ℂ)⁻¹) *
                ((-(s 2 : ℂ) + 1) * (((s 2 : ℂ)⁻¹) * 2⁻¹) + -(((s 2 : ℂ)⁻¹) * 2⁻¹))
                = -((((Real.sqrt 2 : ℂ)⁻¹) * (((c 1 : ℂ)⁻¹) * 2⁻¹)) * (c 1 : ℂ)) := by
                  field_simp [hs2ne, hc1ne]; ring
            _ = -((Real.sqrt (eigval 2) : ℂ) *
                  ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (c 1 : ℂ))) := by
                  rw [hscaleC]; ring)
        | (calc
            ((Real.sqrt 2 : ℂ)⁻¹) *
                (-((c 1 : ℂ) * (((s 2 : ℂ)⁻¹) * 2⁻¹)) +
                 (-(s 1 : ℂ) + (c 2 : ℂ)) * (((s 2 : ℂ)⁻¹) * 2⁻¹))
                = -(((Real.sqrt 2 : ℂ)⁻¹) * (((s 2 : ℂ)⁻¹) * 2⁻¹) *
                    ((s 1 : ℂ) - (c 2 : ℂ) + (c 1 : ℂ))) := by ring
            _ = -(((Real.sqrt 2 : ℂ)⁻¹) * (((s 2 : ℂ)⁻¹) * 2⁻¹) *
                  (((s 2 : ℂ) / (c 1 : ℂ)) * (ξ₁ : ℂ))) := by rw [hrow1]
            _ = -((((Real.sqrt 2 : ℂ)⁻¹) * (((c 1 : ℂ)⁻¹) * 2⁻¹)) * (ξ₁ : ℂ)) := by
                  field_simp [hs2ne, hc1ne]
            _ = -((Real.sqrt (eigval 2) : ℂ) *
                  ((((Real.sqrt (s 2 * ξ₁) : ℂ)⁻¹) * 2⁻¹) * (ξ₁ : ℂ))) := by
                  rw [hscaleC]; ring)))))

/-- Eigenvalue equation $\mathcal{N}_5 f_2 = \lambda_2 f_2$. -/
theorem N₅_mulVec_f₂ : N₅.mulVec f₂ = (eigval 2 : ℂ) • f₂ := by
  rw [N₅_def, ← Matrix.mulVec_mulVec, A₅_mulVec_f₂, Matrix.mulVec_smul,
    A₅_transpose_mulVec_f₁, smul_smul]
  congr 1
  exact_mod_cast Real.mul_self_sqrt eigval_two_pos.le

end Papers.arxiv_2501_00148
