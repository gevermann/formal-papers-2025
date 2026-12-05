module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Golovaty, Rostyslav Hryniv, Stanislav
   Lavrynenko, "Transmission resonances in scattering by $\delta'$-like combs", arXiv:2503.23837
   (v1), https://arxiv.org/abs/2503.23837, DOI: https://doi.org/10.1088/1751-8121/ade7da.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23837.Symmetries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small-$\theta$ Asymptotics of the Transfer Matrix and Transmission Probability

Formalization of the small-$\theta$ asymptotic expansion and Theorem 2 in Section 3
(`\label{sec:transfer-matrix}`, lines 397–455) of `arXiv:2503.23837` under standard Lean axioms:
- Small-$\theta$ expansion $(2\theta)^n M_n(\theta, k) = A_n(k) + \theta^2 B_n(\theta, k)$ with
  uniformly bounded remainder $B_n(\theta, k)$ on $(0, 1) \times \mathbb{R}$, yielding
  $|2\theta^n |t_n(\theta, k)|^{-1} - |\cos k|^{n-1}| \le c_2 \theta^2$ and
  $\lim_{\theta \to 0^+} T_n(\theta, k) = 0$ for $n \ge 2$ and
  $k \in (0, \pi] \setminus \{\pi / 2\}$ (`Theorem 2`, `main.tex:397-452`).

## Main declarations

- `asympLimitMatrix`, `asympLimitMatrix_def`: leading-order matrix $A_n(k)$ in
  $(2\theta)^n M_n(\theta, k) = A_n(k) + \theta^2 B_n(\theta, k)$.
- `combTransferMatrix_smallTheta_expansion`: uniform $\theta^2$-remainder bound for
  $(2\theta)^n M_n(\theta, k)$ on $\theta \in (0, 1)$, $k \in \mathbb{R}$.
- `invTransmissionAmp_smallTheta_bound`: quantitative small-$\theta$ estimate
  $|2\theta^n |t_n(\theta, k)|^{-1} - |\cos k|^{n-1}| \le c_2 \theta^2$ for $n \ge 2$.
- `theorem2_tendsto_zero_as_theta_zero`: Theorem 2 (`main.tex:397-399`), showing
  $\lim_{\theta \to 0^+} T_n(\theta, k) = 0$ for $n \ge 2$ and
  $k \in (0, \pi] \setminus \{\pi / 2\}$.

## Source correspondence

- `main.tex`, Section 3 (`\label{sec:transfer-matrix}`,
  lines 397–455, eq. `(3.6)` / `\label{MnAsymptotics}`).
-/

public section

namespace Papers.arxiv_2503_23837

open Complex Filter Topology

/-! ### Small-$\theta$ asymptotics of $M_n(\theta, k)$ and $T_n(\theta, k)$ (Theorem 2) -/

/-- Leading-order matrix $A_n(k)$ in $(2\theta)^n M_n(\theta, k) = A_n(k) + \theta^2 B_n(\theta, k)$
(`main.tex:414-441`): $A_0(k) = I$, $A_1(k) = \begin{bmatrix} 1 & -1 \\ -1 & 1 \end{bmatrix}$, and
for $n \ge 1$,
$$A_n(k) = \begin{bmatrix} (e^{-2ik}+1)^{n-1} & -(e^{-2ik}+1)^{n-1} \\
-(e^{2ik}+1)^{n-1} & (e^{2ik}+1)^{n-1} \end{bmatrix}.$$ -/
@[expose] noncomputable def asympLimitMatrix (k : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n + 1 =>
    Matrix.of fun i j =>
      match i, j with
      | 0, 0 => (Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ n
      | 0, 1 => -((Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ n)
      | 1, 0 => -((Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ n)
      | 1, 1 => (Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ n

theorem asympLimitMatrix_def (k : ℝ) :
    asympLimitMatrix k = fun
      | 0 => 1
      | n + 1 =>
        Matrix.of fun i j =>
          match i, j with
          | 0, 0 => (Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ n
          | 0, 1 => -((Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ n)
          | 1, 0 => -((Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ n)
          | 1, 1 => (Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ n :=
  rfl

@[simp]
theorem asympLimitMatrix_zero (k : ℝ) :
    asympLimitMatrix k 0 = 1 :=
  rfl

@[simp]
theorem asympLimitMatrix_succ_apply_00 (k : ℝ) (n : ℕ) :
    asympLimitMatrix k (n + 1) 0 0 =
      (Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ n :=
  rfl

@[simp]
theorem asympLimitMatrix_succ_apply_01 (k : ℝ) (n : ℕ) :
    asympLimitMatrix k (n + 1) 0 1 =
      -((Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ n) :=
  rfl

@[simp]
theorem asympLimitMatrix_succ_apply_10 (k : ℝ) (n : ℕ) :
    asympLimitMatrix k (n + 1) 1 0 =
      -((Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ n) :=
  rfl

@[simp]
theorem asympLimitMatrix_succ_apply_11 (k : ℝ) (n : ℕ) :
    asympLimitMatrix k (n + 1) 1 1 =
      (Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ n :=
  rfl

@[simp]
theorem asympLimitMatrix_one (k : ℝ) :
    asympLimitMatrix k 1 = !![1, -1; -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private noncomputable def leadStepMatrix (z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 0, 1 => -Complex.exp (-2 * Complex.I * (z : ℂ))
    | 1, 0 => -Complex.exp (2 * Complex.I * (z : ℂ))
    | 1, 1 => 1

private noncomputable def remStepMatrix (z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 0, 1 => Complex.exp (-2 * Complex.I * (z : ℂ))
    | 1, 0 => Complex.exp (2 * Complex.I * (z : ℂ))
    | 1, 1 => 1

private lemma two_theta_mul_singleTransferMatrix {θ : ℝ} (hθ : θ ≠ 0) (z : ℝ) :
    (2 * (θ : ℂ)) • singleTransferMatrix θ z =
      leadStepMatrix z + ((θ : ℂ) ^ 2) • remStepMatrix z := by
  have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      leadStepMatrix, remStepMatrix, Matrix.of_apply, singleTransferMatrix_apply_00,
      singleTransferMatrix_apply_01, singleTransferMatrix_apply_10,
      singleTransferMatrix_apply_11, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow] <;>
    field_simp [hθC] <;>
    ring

private lemma leadStepMatrix_mul_asympLimitMatrix (k : ℝ) (m : ℕ) :
    leadStepMatrix (((m + 1 : ℕ) : ℝ) * k) * asympLimitMatrix k (m + 1) =
      asympLimitMatrix k (m + 2) := by
  have hneg :
      Complex.exp (-2 * Complex.I * (((m + 1 : ℕ) : ℝ) : ℂ) * (k : ℂ)) *
          (Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ m =
        Complex.exp (-2 * Complex.I * (k : ℂ)) *
          (Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ m := by
    have h1 :
        Complex.exp (-2 * Complex.I * (((m + 1 : ℕ) : ℝ) : ℂ) * (k : ℂ)) =
          Complex.exp (-2 * Complex.I * (k : ℂ)) *
            (Complex.exp (-2 * Complex.I * (k : ℂ))) ^ m := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 :
        Complex.exp (-2 * Complex.I * (k : ℂ)) * (Complex.exp (2 * Complex.I * (k : ℂ)) + 1) =
          Complex.exp (-2 * Complex.I * (k : ℂ)) + 1 := by
      rw [mul_add, mul_one, ← Complex.exp_add]
      have h0 : -2 * Complex.I * (k : ℂ) + 2 * Complex.I * (k : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero, add_comm]
    rw [h1, mul_assoc, ← mul_pow, h2]
  have hpos :
      Complex.exp (2 * Complex.I * (((m + 1 : ℕ) : ℝ) : ℂ) * (k : ℂ)) *
          (Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ m =
        Complex.exp (2 * Complex.I * (k : ℂ)) *
          (Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ m := by
    have h1 :
        Complex.exp (2 * Complex.I * (((m + 1 : ℕ) : ℝ) : ℂ) * (k : ℂ)) =
          Complex.exp (2 * Complex.I * (k : ℂ)) *
            (Complex.exp (2 * Complex.I * (k : ℂ))) ^ m := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 :
        Complex.exp (2 * Complex.I * (k : ℂ)) * (Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) =
          Complex.exp (2 * Complex.I * (k : ℂ)) + 1 := by
      rw [mul_add, mul_one, ← Complex.exp_add]
      have h0 : 2 * Complex.I * (k : ℂ) + -2 * Complex.I * (k : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero, add_comm]
    rw [h1, mul_assoc, ← mul_pow, h2]
  rw [mul_assoc (-2 * Complex.I)] at hneg
  rw [mul_assoc (2 * Complex.I)] at hpos
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, leadStepMatrix,
      Matrix.of_apply, asympLimitMatrix_succ_apply_00, asympLimitMatrix_succ_apply_01,
      asympLimitMatrix_succ_apply_10, asympLimitMatrix_succ_apply_11, Complex.ofReal_mul]
  · calc
      1 * (Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ m +
          -Complex.exp (-2 * Complex.I * (((m + 1 : ℕ) : ℝ) * (k : ℂ))) *
            -((Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ m)
        = (Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ m +
            Complex.exp (-2 * Complex.I * ((((m + 1 : ℕ) : ℝ) : ℂ) * (k : ℂ))) *
              (Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ m := by ring
      _ = (Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ (m + 1) := by
            rw [hneg, pow_succ']
            ring
  · calc
      1 * -((Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ m) +
          -Complex.exp (-2 * Complex.I * (((m + 1 : ℕ) : ℝ) * (k : ℂ))) *
            (Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ m
        = -((Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ m +
            Complex.exp (-2 * Complex.I * ((((m + 1 : ℕ) : ℝ) : ℂ) * (k : ℂ))) *
              (Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ m) := by ring
      _ = -((Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ (m + 1)) := by
            rw [hneg, pow_succ']
            ring
  · calc
      -Complex.exp (2 * Complex.I * (((m + 1 : ℕ) : ℝ) * (k : ℂ))) *
            (Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ m +
          1 * -((Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ m)
        = -(Complex.exp (2 * Complex.I * ((((m + 1 : ℕ) : ℝ) : ℂ) * (k : ℂ))) *
              (Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ m +
            (Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ m) := by ring
      _ = -((Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ (m + 1)) := by
            rw [hpos, pow_succ']
            ring
  · calc
      -Complex.exp (2 * Complex.I * (((m + 1 : ℕ) : ℝ) * (k : ℂ))) *
            -((Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ m) +
          1 * (Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ m
        = Complex.exp (2 * Complex.I * ((((m + 1 : ℕ) : ℝ) : ℂ) * (k : ℂ))) *
              (Complex.exp (-2 * Complex.I * (k : ℂ)) + 1) ^ m +
            (Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ m := by ring
      _ = (Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ (m + 1) := by
            rw [hpos, pow_succ']
            ring

private lemma norm_exp_two_I_real (z : ℝ) :
    ‖Complex.exp (2 * Complex.I * (z : ℂ))‖ = 1 := by
  have : 2 * Complex.I * (z : ℂ) = ((2 * z : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_two_I_real (z : ℝ) :
    ‖Complex.exp (-2 * Complex.I * (z : ℂ))‖ = 1 := by
  have : -2 * Complex.I * (z : ℂ) = ((-2 * z : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma leadStepMatrix_entry_norm_le_one (z : ℝ) (i j : Fin 2) :
    ‖leadStepMatrix z i j‖ ≤ 1 := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, leadStepMatrix, Matrix.of_apply, norm_one, norm_neg,
      norm_exp_two_I_real, norm_exp_neg_two_I_real, le_refl]

private lemma remStepMatrix_entry_norm_le_one (z : ℝ) (i j : Fin 2) :
    ‖remStepMatrix z i j‖ ≤ 1 := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, remStepMatrix, Matrix.of_apply, norm_one,
      norm_exp_two_I_real, norm_exp_neg_two_I_real, le_refl]

private lemma asympLimitMatrix_entry_norm_le (k : ℝ) (m : ℕ) (i j : Fin 2) :
    ‖asympLimitMatrix k (m + 1) i j‖ ≤ (2 : ℝ) ^ m := by
  have hneg : ‖Complex.exp (-2 * Complex.I * (k : ℂ)) + 1‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [norm_exp_neg_two_I_real, norm_one]; norm_num)
  have hpos : ‖Complex.exp (2 * Complex.I * (k : ℂ)) + 1‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [norm_exp_two_I_real, norm_one]; norm_num)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, asympLimitMatrix_succ_apply_00,
      asympLimitMatrix_succ_apply_01, asympLimitMatrix_succ_apply_10,
      asympLimitMatrix_succ_apply_11, norm_neg, norm_pow]
  · exact pow_le_pow_left₀ (norm_nonneg _) hneg m
  · exact pow_le_pow_left₀ (norm_nonneg _) hneg m
  · exact pow_le_pow_left₀ (norm_nonneg _) hpos m
  · exact pow_le_pow_left₀ (norm_nonneg _) hpos m

private lemma matrix_mul_entry_norm_le {A B : Matrix (Fin 2) (Fin 2) ℂ} {MA MB : ℝ}
    (hMA : 0 ≤ MA)
    (hA : ∀ i j, ‖A i j‖ ≤ MA) (hB : ∀ i j, ‖B i j‖ ≤ MB) (i j : Fin 2) :
    ‖(A * B) i j‖ ≤ 2 * MA * MB := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : ‖A i 0 * B 0 j‖ ≤ MA * MB := by
    rw [norm_mul]
    exact mul_le_mul (hA i 0) (hB 0 j) (norm_nonneg _) hMA
  have h1 : ‖A i 1 * B 1 j‖ ≤ MA * MB := by
    rw [norm_mul]
    exact mul_le_mul (hA i 1) (hB 1 j) (norm_nonneg _) hMA
  linarith [norm_add_le (A i 0 * B 0 j) (A i 1 * B 1 j)]

/-- Uniform small-$\theta$ asymptotic expansion of the $n$-site transfer matrix
(`main.tex`, eq. `(3.6)` / `\label{MnAsymptotics}`): for every $n \ge 1$, there exists a constant
$C_n \ge 0$ independent of $\theta \in (0, 1)$ and $k \in \mathbb{R}$ such that
$$(2\theta)^n M_n(\theta, k) = A_n(k) + \theta^2 B_n(\theta, k)$$
with every entry of $B_n(\theta, k)$ bounded in norm by $C_n$. -/
theorem combTransferMatrix_smallTheta_expansion {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {θ : ℝ}, θ ∈ Set.Ioo 0 1 → ∀ k : ℝ,
        ∃ B : Matrix (Fin 2) (Fin 2) ℂ,
          ((2 * (θ : ℂ)) ^ n) • combTransferMatrix θ k n =
            asympLimitMatrix k n + ((θ : ℂ) ^ 2) • B ∧
          ∀ i j : Fin 2, ‖B i j‖ ≤ C := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨1, zero_le_one, fun {θ} hθ k => ?_⟩
    refine ⟨remStepMatrix 0, ?_, remStepMatrix_entry_norm_le_one 0⟩
    rw [pow_one, combTransferMatrix_one, two_theta_mul_singleTransferMatrix (ne_of_gt hθ.1) 0]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [leadStepMatrix]
  | succ m hm ih =>
    obtain ⟨Cm, _, hCm⟩ := ih
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine ⟨2 * Cm + 2 * (2 : ℝ) ^ m' + 2 * Cm, by positivity, fun {θ} hθ k => ?_⟩
    obtain ⟨Bm, hBm_eq, hBm_norm⟩ := hCm hθ k
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ.1
    have hθ_sq_le : ‖(θ : ℂ) ^ 2‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hθ.1)]
      nlinarith [hθ.1, hθ.2]
    let z : ℝ := ((m' + 1 : ℕ) : ℝ) * k
    let B' : Matrix (Fin 2) (Fin 2) ℂ :=
      leadStepMatrix z * Bm + remStepMatrix z * asympLimitMatrix k (m' + 1) +
        ((θ : ℂ) ^ 2) • (remStepMatrix z * Bm)
    refine ⟨B', ?_, ?_⟩
    · calc
        ((2 * (θ : ℂ)) ^ (m' + 2)) • combTransferMatrix θ k (m' + 2)
            = ((2 * (θ : ℂ)) * (2 * (θ : ℂ)) ^ (m' + 1)) •
                (singleTransferMatrix θ z * combTransferMatrix θ k (m' + 1)) := by
              rw [pow_succ', combTransferMatrix_succ]
          _ = ((2 * (θ : ℂ)) • singleTransferMatrix θ z) *
                (((2 * (θ : ℂ)) ^ (m' + 1)) • combTransferMatrix θ k (m' + 1)) := by
              rw [smul_mul_smul_comm]
          _ = (leadStepMatrix z + ((θ : ℂ) ^ 2) • remStepMatrix z) *
                (asympLimitMatrix k (m' + 1) + ((θ : ℂ) ^ 2) • Bm) := by
              rw [two_theta_mul_singleTransferMatrix hθ_ne z, hBm_eq]
          _ = leadStepMatrix z * asympLimitMatrix k (m' + 1) +
                ((θ : ℂ) ^ 2) • B' := by
              simp only [B', add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
                smul_smul]
              abel
          _ = asympLimitMatrix k (m' + 2) + ((θ : ℂ) ^ 2) • B' := by
              rw [leadStepMatrix_mul_asympLimitMatrix k m']
    · intro i j
      have h1 : ‖(leadStepMatrix z * Bm) i j‖ ≤ 2 * 1 * Cm :=
        matrix_mul_entry_norm_le zero_le_one
          (leadStepMatrix_entry_norm_le_one z) hBm_norm i j
      have h2 : ‖(remStepMatrix z * asympLimitMatrix k (m' + 1)) i j‖ ≤ 2 * 1 * (2 : ℝ) ^ m' :=
        matrix_mul_entry_norm_le zero_le_one
          (remStepMatrix_entry_norm_le_one z) (asympLimitMatrix_entry_norm_le k m') i j
      have h3_raw : ‖(remStepMatrix z * Bm) i j‖ ≤ 2 * 1 * Cm :=
        matrix_mul_entry_norm_le zero_le_one
          (remStepMatrix_entry_norm_le_one z) hBm_norm i j
      have h3 : ‖(((θ : ℂ) ^ 2) • (remStepMatrix z * Bm)) i j‖ ≤ 2 * Cm := by
        rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
        calc
          ‖(θ : ℂ) ^ 2‖ * ‖(remStepMatrix z * Bm) i j‖
              ≤ 1 * (2 * 1 * Cm) :=
                mul_le_mul hθ_sq_le h3_raw (norm_nonneg _) zero_le_one
          _ = 2 * Cm := by ring
      have hsum :
          ‖B' i j‖ ≤
            ‖(leadStepMatrix z * Bm) i j‖ +
              ‖(remStepMatrix z * asympLimitMatrix k (m' + 1)) i j‖ +
              ‖(((θ : ℂ) ^ 2) • (remStepMatrix z * Bm)) i j‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      linarith

private lemma norm_exp_two_I_add_one (k : ℝ) :
    ‖Complex.exp (2 * Complex.I * (k : ℂ)) + 1‖ = 2 * |Real.cos k| := by
  have hid :
      Complex.exp (2 * Complex.I * (k : ℂ)) + 1 =
        Complex.exp ((k : ℂ) * Complex.I) * (2 * (Real.cos k : ℂ)) := by
    rw [Complex.ofReal_cos, Complex.cos, mul_div_cancel₀ _ (two_ne_zero' ℂ), mul_add,
      ← Complex.exp_add, ← Complex.exp_add]
    have h1 : (k : ℂ) * Complex.I + (k : ℂ) * Complex.I = 2 * Complex.I * (k : ℂ) := by ring
    have h2 : (k : ℂ) * Complex.I + -(k : ℂ) * Complex.I = 0 := by ring
    rw [h1, h2, Complex.exp_zero]
  rw [hid, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]

/-- Quantitative small-$\theta$ asymptotic bound (`main.tex:447-449`):
for every $n \ge 2$, there exists $c_2 \ge 0$ such that for all $\theta \in (0, 1)$ and
$k \in \mathbb{R}$,
$$\big|2 \theta^n |t_n(\theta, k)|^{-1} - |\cos k|^{n-1}\big| \le c_2 \theta^2.$$ -/
theorem invTransmissionAmp_smallTheta_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ c₂ : ℝ, 0 ≤ c₂ ∧
      ∀ {θ : ℝ}, θ ∈ Set.Ioo 0 1 → ∀ k : ℝ,
        |2 * θ ^ n * ‖transmissionAmp θ k n‖⁻¹ - |Real.cos k| ^ (n - 1)| ≤ c₂ * θ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := combTransferMatrix_smallTheta_expansion (by omega : 1 ≤ n)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨C / (2 : ℝ) ^ m, div_nonneg hC0 (by positivity), fun {θ} hθ k => ?_⟩
  obtain ⟨B, hB_eq, hB_norm⟩ := hC hθ k
  have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hB_eq
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    asympLimitMatrix_succ_apply_11] at h11
  have hnorm_lhs :
      ‖((2 * (θ : ℂ)) ^ (m + 1)) * combTransferMatrix θ k (m + 1) 1 1‖ =
        (2 : ℝ) ^ m * (2 * θ ^ (m + 1) * ‖transmissionAmp θ k (m + 1)‖⁻¹) := by
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hθ.1), ← invTransmissionAmp_def,
      ← inv_transmissionAmp_eq, norm_inv, pow_succ']
    ring
  have hnorm_lead :
      ‖(Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ m‖ =
        (2 : ℝ) ^ m * |Real.cos k| ^ m := by
    rw [norm_pow, norm_exp_two_I_add_one, mul_pow]
  have hdiff :
      (2 : ℝ) ^ m *
          |2 * θ ^ (m + 1) * ‖transmissionAmp θ k (m + 1)‖⁻¹ - |Real.cos k| ^ m| ≤
        C * θ ^ 2 := by
    have hpos2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    calc
      (2 : ℝ) ^ m *
          |2 * θ ^ (m + 1) * ‖transmissionAmp θ k (m + 1)‖⁻¹ - |Real.cos k| ^ m|
        = |(2 : ℝ) ^ m * (2 * θ ^ (m + 1) * ‖transmissionAmp θ k (m + 1)‖⁻¹) -
            (2 : ℝ) ^ m * |Real.cos k| ^ m| := by
          rw [← mul_sub, abs_mul, abs_of_pos hpos2m]
      _ = |‖((2 * (θ : ℂ)) ^ (m + 1)) * combTransferMatrix θ k (m + 1) 1 1‖ -
            ‖(Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ m‖| := by
          rw [hnorm_lhs, hnorm_lead]
      _ ≤ ‖((2 * (θ : ℂ)) ^ (m + 1)) * combTransferMatrix θ k (m + 1) 1 1 -
            (Complex.exp (2 * Complex.I * (k : ℂ)) + 1) ^ m‖ :=
          abs_norm_sub_norm_le _ _
      _ = ‖((θ : ℂ) ^ 2) * B 1 1‖ := by
          rw [h11, add_sub_cancel_left]
      _ = θ ^ 2 * ‖B 1 1‖ := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hθ.1)]
      _ ≤ θ ^ 2 * C := mul_le_mul_of_nonneg_left (hB_norm 1 1) (sq_nonneg θ)
      _ = C * θ ^ 2 := mul_comm _ _
  have hpos2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [Nat.add_sub_cancel, div_mul_eq_mul_div, le_div_iff₀ hpos2m]
  linarith [mul_comm ((2 : ℝ) ^ m)
    |2 * θ ^ (m + 1) * ‖transmissionAmp θ k (m + 1)‖⁻¹ - |Real.cos k| ^ m|]

private lemma cos_ne_zero_of_Ioc_pi {k : ℝ} (hk : k ∈ Set.Ioc 0 Real.pi)
    (hk_ne : k ≠ Real.pi / 2) :
    Real.cos k ≠ 0 := by
  rcases lt_trichotomy k (Real.pi / 2) with hlt | rfl | hgt
  · have hpos : 0 < Real.cos k :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hk.1, Real.pi_pos], hlt⟩
    exact ne_of_gt hpos
  · exact (hk_ne rfl).elim
  · rcases eq_or_lt_of_le hk.2 with rfl | hlt_pi
    · rw [Real.cos_pi]
      norm_num
    · have hpos : 0 < Real.cos (Real.pi - k) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hk.1, Real.pi_pos], by linarith⟩
      rw [Real.cos_pi_sub] at hpos
      linarith

/-- Theorem 2 (`main.tex:397-399`): for $n \ge 2$ and any $k \in (0, \pi]$ other than
$\pi / 2$, the transmission probability $T_n(\theta, k)$ tends to $0$ as $\theta \to 0^+$. -/
theorem theorem2_tendsto_zero_as_theta_zero {n : ℕ} (hn : 2 ≤ n)
    {k : ℝ} (hk : k ∈ Set.Ioc 0 Real.pi) (hk_ne : k ≠ Real.pi / 2) :
    Tendsto (fun θ => transmissionProb θ k n) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
  obtain ⟨c₂, _, hc₂⟩ := invTransmissionAmp_smallTheta_bound hn
  have hcos : Real.cos k ≠ 0 := cos_ne_zero_of_Ioc_pi hk hk_ne
  set L : ℝ := |Real.cos k| ^ (n - 1)
  have hL : 0 < L := pow_pos (abs_pos.mpr hcos) _
  have hquad_tendsto :
      Tendsto (fun θ : ℝ => c₂ * θ ^ 2) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
    have hcont : Continuous (fun θ : ℝ => c₂ * θ ^ 2) := by fun_prop
    have h0 : Tendsto (fun θ : ℝ => c₂ * θ ^ 2) (nhds 0) (nhds 0) := by
      simpa using hcont.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  have hev_small : ∀ᶠ θ : ℝ in nhdsWithin 0 (Set.Ioo 0 1), c₂ * θ ^ 2 < L / 2 :=
    (tendsto_order.mp hquad_tendsto).2 (L / 2) (half_pos hL)
  have hev_mem : ∀ᶠ θ : ℝ in nhdsWithin 0 (Set.Ioo 0 1), θ ∈ Set.Ioo 0 1 :=
    eventually_mem_nhdsWithin
  have hupper_tendsto :
      Tendsto (fun θ : ℝ => (4 / L) ^ 2 * θ ^ (2 * n)) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
    have hcont : Continuous (fun θ : ℝ => (4 / L) ^ 2 * θ ^ (2 * n)) := by fun_prop
    have h0 : Tendsto (fun θ : ℝ => (4 / L) ^ 2 * θ ^ (2 * n)) (nhds 0) (nhds 0) := by
      have h2n : 2 * n ≠ 0 := by omega
      simpa [zero_pow h2n] using hcont.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [hev_mem] with θ hθ
    exact le_of_lt (transmissionProb_pos (ne_of_gt hθ.1) k n)
  · filter_upwards [hev_mem, hev_small] with θ hθ hsmall
    have hbound := hc₂ hθ k
    have hlow : L / 2 ≤ 2 * θ ^ n * ‖transmissionAmp θ k n‖⁻¹ := by
      linarith [(abs_le.mp hbound).1]
    have ht_ne : transmissionAmp θ k n ≠ 0 := transmissionAmp_ne_zero (ne_of_gt hθ.1) k n
    have ht_norm_pos : 0 < ‖transmissionAmp θ k n‖ := norm_pos_iff.mpr ht_ne
    have hnorm_le : ‖transmissionAmp θ k n‖ ≤ (4 / L) * θ ^ n := by
      have hmul : L / 2 * ‖transmissionAmp θ k n‖ ≤ 2 * θ ^ n := by
        calc
          L / 2 * ‖transmissionAmp θ k n‖
              ≤ (2 * θ ^ n * ‖transmissionAmp θ k n‖⁻¹) * ‖transmissionAmp θ k n‖ :=
                mul_le_mul_of_nonneg_right hlow (le_of_lt ht_norm_pos)
          _ = 2 * θ ^ n := by
                rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt ht_norm_pos), mul_one]
      have hL_ne : L ≠ 0 := ne_of_gt hL
      calc
        ‖transmissionAmp θ k n‖ = (L / 2 * ‖transmissionAmp θ k n‖) * (2 / L) := by
              field_simp [hL_ne]
        _ ≤ (2 * θ ^ n) * (2 / L) :=
              mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (4 / L) * θ ^ n := by ring
    rw [transmissionProb_def, Complex.normSq_eq_norm_sq]
    calc
      ‖transmissionAmp θ k n‖ ^ 2 ≤ ((4 / L) * θ ^ n) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt ht_norm_pos) hnorm_le 2
      _ = (4 / L) ^ 2 * θ ^ (2 * n) := by
        rw [mul_pow, ← pow_mul, mul_comm n 2]

end Papers.arxiv_2503_23837
