module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, Avi Mukhopadhyay,
   "Transformation of Third Order Mock Theta Functions and New $q$-Series Identities",
   arXiv:2510.21157, https://arxiv.org/abs/2510.21157. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2510_21157.PeriodIntegralsAux

/-!
# Transformation Matrices, $T$-Transformations, and Lemma 1.2

Formalization of the modular transformation matrices, $T$-transformation laws, and Zwegers'
$S$-transformation of $G(\tau)$ (Section 1, Lemma 1.2, and `eq:T-transformation` of Theorem 1.3)
from Frank Garvan and Avi Mukhopadhyay, *Transformation of third order mock theta functions and
new $q$-series identities* (`arXiv:2510.21157`):

- Modular transformation matrices $M_T$ and $M_S$ for Zwegers' vector-valued mock modular form
  $H(\tau) = F(\tau) - G(\tau)$.
- $T$-transformation laws $F(\tau + 1) = M_T F(\tau)$, $G(\tau + 1) = M_T G(\tau)$, and
  $H(\tau + 1) = M_T H(\tau)$ (`eq:T-transformation`).
- Zwegers' $S$-transformation formula
  $\frac{1}{\sqrt{-i\tau}} G(-1/\tau) = M_S G(\tau) + R(\tau)$ (Lemma 1.2).

## Main declarations

* `Papers.arxiv_2510_21157.matT`, `Papers.arxiv_2510_21157.matS`.
* `Papers.arxiv_2510_21157.F0_add_one`, `Papers.arxiv_2510_21157.F1_add_one`,
  `Papers.arxiv_2510_21157.F2_add_one`, `Papers.arxiv_2510_21157.FVec_add_one`.
* `Papers.arxiv_2510_21157.GVec_add_one`, `Papers.arxiv_2510_21157.HVec_add_one`.
* `Papers.arxiv_2510_21157.GVec_neg_one_div`: Lemma 1.2 ($S$-transformation of $G$).

## Source correspondence

Corresponds to Section 1 (Lemma 1.1 $T$-transformation, Lemma 1.2, and `eq:T-transformation`
of Theorem 1.3 / `thm:Zwthm`, lines 143–220) of
`MockThetaWWatson.tex` (`arXiv:2510.21157`).

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory
open scoped Real

namespace Papers.arxiv_2510_21157

/-! ### 1. Transformation Matrices $M_T$ and $M_S$ -/

/-- The $T$-transformation matrix
$M_T = \begin{pmatrix} \zeta_{24}^{-1} & 0 & 0 \\ 0 & 0 & \zeta_3 \\ 0 & \zeta_3 & 0 \end{pmatrix}$
acting on $F(\tau)$, $G(\tau)$, and $H(\tau)$. -/
noncomputable def matT : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (rootOfUnity 24)⁻¹
    | 1, 2 => rootOfUnity 3
    | 2, 1 => rootOfUnity 3
    | _, _ => 0

lemma matT_def :
    matT = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => (rootOfUnity 24)⁻¹
      | 1, 2 => rootOfUnity 3
      | 2, 1 => rootOfUnity 3
      | _, _ => 0 := by rfl

@[simp] lemma matT_apply_zero_zero : matT 0 0 = (rootOfUnity 24)⁻¹ := by rfl
@[simp] lemma matT_apply_zero_one : matT 0 1 = 0 := by rfl
@[simp] lemma matT_apply_zero_two : matT 0 2 = 0 := by rfl
@[simp] lemma matT_apply_one_zero : matT 1 0 = 0 := by rfl
@[simp] lemma matT_apply_one_one : matT 1 1 = 0 := by rfl
@[simp] lemma matT_apply_one_two : matT 1 2 = rootOfUnity 3 := by rfl
@[simp] lemma matT_apply_two_zero : matT 2 0 = 0 := by rfl
@[simp] lemma matT_apply_two_one : matT 2 1 = rootOfUnity 3 := by rfl
@[simp] lemma matT_apply_two_two : matT 2 2 = 0 := by rfl

/-- Action of $M_T$ on a $3$-vector. -/
@[simp] lemma matT_mulVec (v : Fin 3 → ℂ) :
    matT.mulVec v = ![(rootOfUnity 24)⁻¹ * v 0, rootOfUnity 3 * v 2, rootOfUnity 3 * v 1] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The $S$-transformation matrix
$M_S = \begin{pmatrix} 0 & 1 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & -1 \end{pmatrix}$
acting on $F(\tau)$, $G(\tau)$, and $H(\tau)$. -/
def matS : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 0 => 1
    | 2, 2 => -1
    | _, _ => 0

lemma matS_def :
    matS = Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => 1
      | 1, 0 => 1
      | 2, 2 => -1
      | _, _ => 0 := by rfl

@[simp] lemma matS_apply_zero_zero : matS 0 0 = 0 := by rfl
@[simp] lemma matS_apply_zero_one : matS 0 1 = 1 := by rfl
@[simp] lemma matS_apply_zero_two : matS 0 2 = 0 := by rfl
@[simp] lemma matS_apply_one_zero : matS 1 0 = 1 := by rfl
@[simp] lemma matS_apply_one_one : matS 1 1 = 0 := by rfl
@[simp] lemma matS_apply_one_two : matS 1 2 = 0 := by rfl
@[simp] lemma matS_apply_two_zero : matS 2 0 = 0 := by rfl
@[simp] lemma matS_apply_two_one : matS 2 1 = 0 := by rfl
@[simp] lemma matS_apply_two_two : matS 2 2 = -1 := by rfl

/-- Action of $M_S$ on a $3$-vector. -/
@[simp] lemma matS_mulVec (v : Fin 3 → ℂ) :
    matS.mulVec v = ![v 1, v 0, -v 2] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ### 2. $T$-Transformations of $F(\tau)$, $G(\tau)$, and $H(\tau)$ -/

private lemma exp_int_mul_two_pi_I (n : ℤ) : Complex.exp ((n : ℂ) * (2 * π * I)) = 1 := by
  rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private lemma exp_int_mul_pi_I (n : ℤ) : Complex.exp ((n : ℂ) * (π * I)) = (-1 : ℂ) ^ n := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma rootOfUnity_24_inv :
    (rootOfUnity 24)⁻¹ = Complex.exp (-2 * π * I / 24) := by
  rw [rootOfUnity_def, ← Complex.exp_neg]; congr 1; norm_num; ring

private lemma neg_rootOfUnity_3 :
    -rootOfUnity 3 = Complex.exp (-π * I / 3) := by
  rw [rootOfUnity_def]
  have h : (-π * I / 3 : ℂ) = 2 * π * I / 3 + -(π * I) := by ring
  rw [h, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

/-- Component $f_0(\tau + 1) = \zeta_{24}^{-1} f_0(\tau)$. -/
theorem F0_add_one (τ : ℂ) : F0 (τ + 1) = (rootOfUnity 24)⁻¹ * F0 τ := by
  rw [F0_def, F0_def, rootOfUnity_24_inv,
    show 2 * π * I * (τ + 1) = 2 * π * I * τ + 2 * π * I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
    show -2 * π * I * (τ + 1) / 24 = -2 * π * I / 24 + -2 * π * I * τ / 24 by ring,
    Complex.exp_add, mul_assoc]

/-- Component $f_1(\tau + 1) = \zeta_3 f_2(\tau)$. -/
theorem F1_add_one (τ : ℂ) : F1 (τ + 1) = rootOfUnity 3 * F2 τ := by
  rw [F1_def, F2_def, rootOfUnity_def,
    show π * I * (τ + 1) = π * I * τ + π * I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one,
    show 2 * π * I * (τ + 1) / 3 = 2 * π * I / 3 + 2 * π * I * τ / 3 by ring,
    Complex.exp_add]
  norm_num; ring

/-- Component $f_2(\tau + 1) = \zeta_3 f_1(\tau)$. -/
theorem F2_add_one (τ : ℂ) : F2 (τ + 1) = rootOfUnity 3 * F1 τ := by
  rw [F2_def, F1_def, rootOfUnity_def,
    show π * I * (τ + 1) = π * I * τ + π * I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, neg_neg,
    show 2 * π * I * (τ + 1) / 3 = 2 * π * I / 3 + 2 * π * I * τ / 3 by ring,
    Complex.exp_add]
  norm_num; ring

/-- Lemma 1.1 ($T$-transformation): $F(\tau + 1) = M_T F(\tau)$. -/
theorem FVec_add_one (τ : ℂ) :
    FVec (τ + 1) = matT.mulVec (FVec τ) := by
  rw [matT_mulVec]
  ext i
  fin_cases i
  · simpa using F0_add_one τ
  · simpa using F1_add_one τ
  · simpa using F2_add_one τ

/-- Shift law $g_1(z - 1) = \zeta_{24}^{-1} g_1(z)$. -/
theorem g1_sub_one (z : ℂ) : g1 (z - 1) = (rootOfUnity 24)⁻¹ * g1 z := by
  rw [g1_def, g1_def, rootOfUnity_24_inv, mul_neg, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have heven : Even (3 * n ^ 2 + n) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨6 * k ^ 2 + k, by ring⟩
    · refine ⟨6 * k ^ 2 + 7 * k + 2, by ring⟩
  obtain ⟨k, hk⟩ := heven.two_dvd
  have hk' : (3 * (n : ℂ) ^ 2 + (n : ℂ)) = 2 * (k : ℂ) := by exact_mod_cast hk
  have hexp : 3 * π * I * ((n : ℂ) + 1 / 6) ^ 2 * (z - 1) =
      (-2 * π * I / 24) + 3 * π * I * ((n : ℂ) + 1 / 6) ^ 2 * z +
        ((-k : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; linear_combination -π * I * hk'
  rw [hexp, Complex.exp_add, Complex.exp_add, exp_int_mul_two_pi_I]; ring

/-- Shift law $g_0(z - 1) = -\zeta_3 g_2(z)$. -/
theorem g0_sub_one (z : ℂ) : g0 (z - 1) = -rootOfUnity 3 * g2 z := by
  rw [g0_def, g2_def, neg_rootOfUnity_3, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hexp : 3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * (z - 1) =
      (-π * I / 3) + 3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * z +
        ((-3 * n ^ 2 : ℤ) : ℂ) * (π * I) + ((-n : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  have hpow : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (-3 * n ^ 2 : ℤ) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have heven : Even (n + -3 * n ^ 2) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k - 6 * k ^ 2, by ring⟩
      · exact ⟨-6 * k ^ 2 - 5 * k - 1, by ring⟩
    obtain ⟨m, hm⟩ := heven.two_dvd
    rw [hm, zpow_mul]; norm_num
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    exp_int_mul_two_pi_I, exp_int_mul_pi_I]
  calc (-1 : ℂ) ^ n * ((n : ℂ) + 1 / 3) *
        (Complex.exp (-π * I / 3) * Complex.exp (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * z) *
          (-1 : ℂ) ^ (-3 * n ^ 2 : ℤ) * 1)
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ (-3 * n ^ 2 : ℤ)) *
          (Complex.exp (-π * I / 3) *
            (((n : ℂ) + 1 / 3) * Complex.exp (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * z))) := by ring
    _ = _ := by rw [hpow, one_mul]

/-- Shift law $g_2(z - 1) = -\zeta_3 g_0(z)$. -/
theorem g2_sub_one (z : ℂ) : g2 (z - 1) = -rootOfUnity 3 * g0 z := by
  rw [g2_def, g0_def, neg_rootOfUnity_3, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hexp : 3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * (z - 1) =
      (-π * I / 3) + 3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * z +
        ((-3 * n ^ 2 : ℤ) : ℂ) * (π * I) + ((-n : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  have hpow : (-1 : ℂ) ^ (-3 * n ^ 2 : ℤ) = (-1 : ℂ) ^ n := by
    have heven : Even (-3 * n ^ 2 - n) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨-6 * k ^ 2 - k, by ring⟩
      · exact ⟨-6 * k ^ 2 - 7 * k - 2, by ring⟩
    obtain ⟨m, hm⟩ := heven.two_dvd
    have heq : (-3 * n ^ 2 : ℤ) = n + 2 * m := by omega
    rw [heq, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    exp_int_mul_two_pi_I, exp_int_mul_pi_I, hpow]
  ring

private lemma eichlerIntegral_add_one (g : ℂ → ℂ) (τ : ℂ) :
    eichlerIntegral g (τ + 1) = eichlerIntegral (fun z ↦ g (z - 1)) τ := by
  rw [eichlerIntegral_def, eichlerIntegral_def]
  simp only [add_im, one_im, add_zero]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  congr 2; ring

private lemma eichlerIntegral_const_mul (c : ℂ) (g : ℂ → ℂ) (τ : ℂ) :
    eichlerIntegral (fun z ↦ c * g z) τ = c * eichlerIntegral g τ := by
  rw [eichlerIntegral_def, eichlerIntegral_def]
  simp_rw [mul_div_assoc]
  rw [MeasureTheory.integral_const_mul]; ring

/-- Lemma 1.2 ($T$-transformation): $G(\tau + 1) = M_T G(\tau)$. -/
theorem GVec_add_one (τ : ℂ) :
    GVec (τ + 1) = matT.mulVec (GVec τ) := by
  rw [matT_mulVec]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, GVec_zero, Matrix.cons_val_zero]
    rw [G0_def, G0_def, eichlerIntegral_add_one]
    simp_rw [g1_sub_one]
    rw [eichlerIntegral_const_mul]; ring
  · simp only [Fin.mk_one, Fin.isValue, GVec_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      GVec_two]
    rw [G1_def, G2_def, eichlerIntegral_add_one]
    simp_rw [g0_sub_one]
    rw [eichlerIntegral_const_mul]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, GVec_two, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, GVec_one]
    rw [G2_def, G1_def, eichlerIntegral_add_one]
    simp_rw [g2_sub_one]
    rw [eichlerIntegral_const_mul]; ring

/-- Theorem 1.3 (`eq:T-transformation`): $H(\tau + 1) = M_T H(\tau)$. -/
theorem HVec_add_one (τ : ℂ) :
    HVec (τ + 1) = matT.mulVec (HVec τ) := by
  rw [HVec_eq_FVec_sub_GVec, HVec_eq_FVec_sub_GVec, Matrix.mulVec_sub,
    FVec_add_one τ, GVec_add_one τ]

/-! ### 3. Lemma 1.2: Modular $S$-Transformation of $G(\tau)$ -/

/-- Lemma 1.2 ($S$-transformation):
$\frac{1}{\sqrt{-i\tau}} G(-1/\tau) = M_S G(\tau) + R(\tau)$ for $\tau \in \mathbb{H}$. -/
theorem GVec_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    (1 / Complex.sqrt (-I * τ)) • GVec (-1 / τ) = matS.mulVec (GVec τ) + periodRVec τ := by
  have hα : (0 : ℝ) < π / 24 := by positivity
  have h01 := eichlerIntegral_S_pair (ε := -1) hα differentiableOn_g1 differentiableOn_g0
    (fun hz ↦ by simpa using g1_neg_inv hz) (fun hz ↦ by simpa using g0_neg_inv hz)
    g1_decay g0_decay hτ
  have h10 := eichlerIntegral_S_pair (ε := -1) hα differentiableOn_g0 differentiableOn_g1
    (fun hz ↦ by simpa using g0_neg_inv hz) (fun hz ↦ by simpa using g1_neg_inv hz)
    g0_decay g1_decay hτ
  have h22 := eichlerIntegral_S_pair (ε := 1) hα differentiableOn_g2 differentiableOn_g2
    (fun hz ↦ by simpa using g2_neg_inv hz) (fun hz ↦ by simpa using g2_neg_inv hz)
    g2_decay g2_decay hτ
  rw [matS_mulVec]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, GVec_zero, Pi.add_apply,
      Matrix.cons_val_zero, GVec_one, periodRVec_zero]
    rw [G0_def, G1_def]
    linear_combination (2 * I * (Real.sqrt 3 : ℂ)) * h01
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, GVec_one, Pi.add_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, GVec_zero, periodRVec_one]
    rw [G1_def, G0_def]
    linear_combination (2 * I * (Real.sqrt 3 : ℂ)) * h10
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul, GVec_two, Pi.add_apply,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, periodRVec_two]
    rw [G2_def, G2_def]
    linear_combination (-2 * I * (Real.sqrt 3 : ℂ)) * h22

end Papers.arxiv_2510_21157
