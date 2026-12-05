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

public import Papers.arxiv_2501_00148.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 5D Intertwining Operators, Eigenbases, and Reflection Sparsealization (`arXiv:2501.00148v1`)

This module defines the $5 \times 5$ coordinate operator $X_5$, momentum operator $Y_5 = -i D_5$,
intertwining ladder operators $A_5$ and $A_5^{\intercal}$, and discrete number operator
$\mathcal{N}_5 = A_5^{\intercal} A_5$. It establishes their Hermitian, unitary-equivalence,
tridiagonal-eigenbasis, $P_d$-antisymmetry, and $\Phi_5$-intertwining properties, and proves
Proposition 1 decomposing $\Phi_5 X_5$ into $P_d$-symmetric and $P_d$-antisymmetric annihilators
$\mathcal{A}^{(s)}, \mathcal{A}^{(a)}$ plus sparse matrices $\mathcal{B}^{(s)}, \mathcal{B}^{(a)}$.

## Main declarations

* `Papers.arxiv_2501_00148.X₅`, `Papers.arxiv_2501_00148.D₅`, `Papers.arxiv_2501_00148.Y₅`:
  the $5 \times 5$ coordinate, finite-difference, and momentum matrices.
* `Papers.arxiv_2501_00148.A₅`, `Papers.arxiv_2501_00148.N₅`: the lowering operator $A_5$ and
  discrete number operator $\mathcal{N}_5 = A_5^{\intercal} A_5$.
* `Papers.arxiv_2501_00148.IsPdSymmetric`, `Papers.arxiv_2501_00148.IsPdAntisymmetric`:
  $P_d$-parity predicates on $\mathbb{C}^5$.
* `Papers.arxiv_2501_00148.𝒜_sym`, `Papers.arxiv_2501_00148.ℬ_sym`,
  `Papers.arxiv_2501_00148.𝒜_anti`, `Papers.arxiv_2501_00148.ℬ_anti`: the annihilator and
  sparse decomposition matrices of Proposition 1.
* `Papers.arxiv_2501_00148.proposition_1_symmetric`,
  `Papers.arxiv_2501_00148.proposition_1_antisymmetric`: the two sparsealization identities for
  $\Phi_5 X_5$.

## Source correspondence

* Section 1: `isPdSymmetric_or_isPdAntisymmetric_of_Φ₅_eigenvector`,
  `A₅_intertwines_Φ₅`, `A₅_transpose_intertwines_Φ₅`, `commute_N₅_Φ₅`.
* Section 2 (`\label{intop}`--`\label{X5D5}`): `X₅`, `D₅`, `D₅_def`, `D₅_apply`, `Y₅`, `Y₅_def`,
  `A₅`, `A₅_def`, `N₅`, `N₅_def`, `ofReal_s_eq`, `X₅_mulVec_single`, `s_fin5_injective`,
  `Y₅_eq_Φ₅_mul_X₅_mul_Φ₅_conjTranspose`, `Y₅_mulVec_discreteTrigVec`,
  `X₅_mulVec_discreteTrigVec`, `Y₅_mulVec_single`, `Pd_anticomm_X₅`, `Pd_anticomm_D₅`,
  `Pd_anticomm_A₅`, `Pd_anticomm_A₅_transpose`.
* Section 2, Proposition 1 (`\label{Ipart}`--`\label{macABa}`): `IsPdSymmetric`,
  `IsPdAntisymmetric`, `Φ₅_mul_X₅_eq`, `trace_Φ₅_mul_X₅`, `𝒜_sym`, `ℬ_sym`, `ℬ_sym_def`,
  `card_support_ℬ_sym`, `𝒜_anti`, `ℬ_anti`, `ℬ_anti_def`, `card_support_ℬ_anti`,
  `𝒜_sym_mulVec_of_isPdSymmetric`, `𝒜_anti_mulVec_of_isPdAntisymmetric`,
  `proposition_1_symmetric`, `proposition_1_antisymmetric`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00148

open Complex Matrix
open scoped Matrix

/-- Explicit entry formula $(P_d)_{kl} = \delta_{(k+l) \bmod 5, 0}$. -/
theorem Pd_apply (k l : Fin 5) : Pd k l = if (k.val + l.val) % 5 = 0 then 1 else 0 := by
  fin_cases k <;> fin_cases l <;>
    simp [Pd_def, Matrix.mul_apply, Fin.sum_univ_five, C₅_apply, J₅_apply]

/-- The $5 \times 5$ diagonal coordinate operator $X_5 = \mathrm{diag}(s_0, s_1, s_2, s_3, s_4)$. -/
noncomputable def X₅ : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal fun k : Fin 5 ↦ (s k.val : ℂ)

lemma X₅_apply (k l : Fin 5) : X₅ k l = if k = l then (s k.val : ℂ) else 0 := by
  simp [X₅, Matrix.diagonal_apply]

/-- $X_5$ is symmetric: $X_5^{\intercal} = X_5$. -/
theorem X₅_transpose : X₅ᵀ = X₅ := by
  ext k l
  simp only [Matrix.transpose_apply, X₅_apply]
  split_ifs with h1 h2 h2
  · rw [h1]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- $X_5$ is Hermitian: $X_5^{\dagger} = X_5$. -/
theorem X₅_hermitian : X₅.IsHermitian := by
  ext k l
  simp only [Matrix.conjTranspose_apply, X₅_apply]
  split_ifs with h1 h2 h2
  · rw [h1]
    simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- The $5 \times 5$ skew-symmetric difference operator $D_5 = C_5 - C_5^{\intercal}$. -/
def D₅ : Matrix (Fin 5) (Fin 5) ℂ :=
  C₅ - C₅ᵀ

lemma D₅_def : D₅ = C₅ - C₅ᵀ := rfl

lemma D₅_apply (k l : Fin 5) :
    D₅ k l = (if (k.val + 1) % 5 = l.val then 1 else 0) -
      (if (l.val + 1) % 5 = k.val then 1 else 0) := by
  simp [D₅_def, C₅_apply]

/-- $D_5^{\intercal} = -D_5$. -/
theorem D₅_transpose : D₅ᵀ = -D₅ := by
  ext k l
  simp [D₅_def, sub_eq_add_neg, add_comm]

/-- $D_5^{\dagger} = -D_5$. -/
theorem D₅_conjTranspose : D₅ᴴ = -D₅ := by
  ext k l
  simp only [Matrix.conjTranspose_apply, D₅_apply, Matrix.neg_apply]
  split_ifs <;> simp

/-- The $5 \times 5$ momentum operator $Y_5 = -i D_5 = i(C_5^{\intercal} - C_5)$. -/
noncomputable def Y₅ : Matrix (Fin 5) (Fin 5) ℂ :=
  -Complex.I • D₅

lemma Y₅_def : Y₅ = -Complex.I • D₅ := rfl

/-- $Y_5 = i(C_5^{\intercal} - C_5)$. -/
theorem Y₅_eq_I_smul : Y₅ = Complex.I • (C₅ᵀ - C₅) := by
  rw [Y₅_def, D₅_def]
  ext k l
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- $Y_5$ is Hermitian: $Y_5^{\dagger} = Y_5$. -/
theorem Y₅_hermitian : Y₅.IsHermitian := by
  ext k l
  have hD := congrFun (congrFun D₅_conjTranspose k) l
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at hD
  simp only [Matrix.conjTranspose_apply, Y₅_def, Matrix.smul_apply, smul_eq_mul, star_mul,
    star_neg, Complex.star_def, Complex.conj_I, hD]
  ring

/-- The $5 \times 5$ lowering intertwining operator $A_5 = \frac{1}{\sqrt{2}}(X_5 + D_5)$. -/
noncomputable def A₅ : Matrix (Fin 5) (Fin 5) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (X₅ + D₅)

lemma A₅_def : A₅ = ((Real.sqrt 2 : ℂ)⁻¹) • (X₅ + D₅) := rfl

/-- $A_5 = \frac{1}{\sqrt{2}}(X_5 + i Y_5)$. -/
theorem A₅_eq_X₅_add_I_Y₅ : A₅ = ((Real.sqrt 2 : ℂ)⁻¹) • (X₅ + Complex.I • Y₅) := by
  rw [A₅_def, Y₅_def]
  congr 1
  ext k l
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (D₅ k l) * Complex.I_sq

/-- $A_5^{\intercal} = \frac{1}{\sqrt{2}}(X_5 - D_5)$. -/
theorem A₅_transpose_eq : A₅ᵀ = ((Real.sqrt 2 : ℂ)⁻¹) • (X₅ - D₅) := by
  rw [A₅_def, Matrix.transpose_smul, Matrix.transpose_add, X₅_transpose, D₅_transpose,
    sub_eq_add_neg]

/-- $A_5^{\intercal} = \frac{1}{\sqrt{2}}(X_5 - i Y_5)$. -/
theorem A₅_transpose_eq_X₅_sub_I_Y₅ : A₅ᵀ = ((Real.sqrt 2 : ℂ)⁻¹) • (X₅ - Complex.I • Y₅) := by
  rw [A₅_transpose_eq, Y₅_def]
  congr 1
  ext k l
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination -(D₅ k l) * Complex.I_sq

/-- Since $A_5$ has real entries, $A_5^{\dagger} = A_5^{\intercal}$. -/
theorem A₅_conjTranspose_eq : A₅ᴴ = A₅ᵀ := by
  ext k l
  have hX : star (X₅ l k) = X₅ l k := by
    simp only [X₅_apply]
    split_ifs <;> simp
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, A₅_def, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, star_mul, star_add, RCLike.star_def, Complex.conj_inv,
    Complex.conj_ofReal, hX, D₅_apply]
  split_ifs <;> simp <;> ring

/-- $A_5 + A_5^{\intercal} = \sqrt{2} X_5$. -/
theorem A₅_add_A₅_transpose : A₅ + A₅ᵀ = (Real.sqrt 2 : ℂ) • X₅ := by
  have hAt : A₅ᵀ = ((Real.sqrt 2 : ℂ)⁻¹) • (X₅ - D₅) := A₅_transpose_eq
  rw [hAt, A₅_def]
  ext k l
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * 2 = (Real.sqrt 2 : ℂ) := by
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne'
    calc
      ((Real.sqrt 2 : ℂ)⁻¹) * 2
          = ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by rw [hsq]
      _ = (((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)) * (Real.sqrt 2 : ℂ) := by ring
      _ = (Real.sqrt 2 : ℂ) := by rw [inv_mul_cancel₀ hne, one_mul]
  calc
    ((Real.sqrt 2 : ℂ)⁻¹) * (X₅ k l + D₅ k l) + ((Real.sqrt 2 : ℂ)⁻¹) * (X₅ k l - D₅ k l)
        = (((Real.sqrt 2 : ℂ)⁻¹) * 2) * X₅ k l := by ring
    _ = (Real.sqrt 2 : ℂ) * X₅ k l := by rw [h2]

/-- The $5 \times 5$ discrete number operator $\mathcal{N}_5 = A_5^{\intercal} A_5$. -/
noncomputable def N₅ : Matrix (Fin 5) (Fin 5) ℂ :=
  A₅ᵀ * A₅

lemma N₅_def : N₅ = A₅ᵀ * A₅ := rfl

/-- $\mathcal{N}_5$ is Hermitian. -/
theorem N₅_hermitian : N₅.IsHermitian := by
  have hA : ∀ a b : Fin 5, star (A₅ a b) = A₅ a b := fun a b ↦ by
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congrFun (congrFun A₅_conjTranspose_eq b) a
  change N₅ᴴ = N₅
  rw [N₅_def, Matrix.conjTranspose_mul, A₅_conjTranspose_eq]
  ext k l
  simp [Matrix.mul_apply, hA]

/-- Cyclotomic expression $s_n = i(q^{-n} - q^n)$ for $n \in \mathbb{Z}_5$. -/
theorem ofReal_s_eq (n : Fin 5) :
    (s n.val : ℂ) = Complex.I * ((q5 ^ n.val)⁻¹ - q5 ^ n.val) := by
  have hinv : (q5 ^ n.val)⁻¹ = q5 ^ (5 - n.val) := by
    have hne : q5 ^ n.val ≠ 0 := pow_ne_zero _ (isPrimitiveRoot_q5.ne_zero (by decide))
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt n.isLt), q5_pow_five]
  rw [hinv]
  fin_cases n
  · simp [q5_pow_five]
  · change (s 1 : ℂ) = Complex.I * (q5 ^ 4 - q5 ^ 1)
    rw [pow_one]
    exact ofReal_s_one
  · change (s 2 : ℂ) = Complex.I * (q5 ^ 3 - q5 ^ 2)
    exact ofReal_s_two
  · change (s 3 : ℂ) = Complex.I * (q5 ^ 2 - q5 ^ 3)
    rw [s_three_eq_neg_s_two, Complex.ofReal_neg, ofReal_s_two]
    ring
  · change (s 4 : ℂ) = Complex.I * (q5 ^ 1 - q5 ^ 4)
    rw [pow_one, s_four_eq_neg_s_one, Complex.ofReal_neg, ofReal_s_one]
    ring

/-- The standard basis vectors $e_k$ are eigenvectors of $X_5$ with eigenvalues $s_k$. -/
theorem X₅_mulVec_single (k : Fin 5) :
    X₅.mulVec (Pi.single k 1) = (s k.val : ℂ) • Pi.single k 1 := by
  ext l
  simp only [Matrix.mulVec, dotProduct, X₅_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · by_cases hlk : l = k
    · subst hlk; simp
    · simp [hlk]
  · intro j _ hjk
    simp [hjk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Unitary equivalence $Y_5 = -i D_5 = \Phi_5 X_5 \Phi_5^{\dagger}$. -/
theorem Y₅_eq_Φ₅_mul_X₅_mul_Φ₅_conjTranspose : Y₅ = Φ₅ * X₅ * Φ₅ᴴ := by
  have hsqrt : ((Real.sqrt 5 : ℂ)⁻¹) ^ 2 = (5 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv]
    congr 1
    exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 5)
  have hcyc : 1 + q5 + q5 ^ 2 + q5 ^ 3 + q5 ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using one_add_q5_cyclotomic
  have hneg :
      Complex.I * (-1 / 5) + Complex.I * q5 * (-1 / 5) + Complex.I * q5 ^ 2 * (-1 / 5) +
        Complex.I * q5 ^ 3 * (-1 / 5) + Complex.I * q5 ^ 4 * (-1 / 5) = 0 := by
    calc
      _ = -(1 / 5 : ℂ) * Complex.I * (1 + q5 + q5 ^ 2 + q5 ^ 3 + q5 ^ 4) := by ring
      _ = 0 := by rw [hcyc, mul_zero]
  have hpos :
      Complex.I * (1 / 5) + Complex.I * q5 * (1 / 5) + Complex.I * q5 ^ 2 * (1 / 5) +
        Complex.I * q5 ^ 3 * (1 / 5) + Complex.I * q5 ^ 4 * (1 / 5) = 0 := by
    calc
      _ = (1 / 5 : ℂ) * Complex.I * (1 + q5 + q5 ^ 2 + q5 ^ 3 + q5 ^ 4) := by ring
      _ = 0 := by rw [hcyc, mul_zero]
  ring_nf at hneg hpos
  ext k l
  fin_cases k <;> fin_cases l <;>
    (simp only [Y₅_def, D₅_apply, Φ₅_apply, X₅_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Fin.sum_univ_five, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
      Fin.val_two, smul_eq_mul];
     norm_num)
  all_goals
    (rw [s_three_eq_neg_s_two, s_four_eq_neg_s_one];
     push_cast;
     rw [ofReal_s_one, ofReal_s_two];
     ring_nf)
  all_goals (simp (discharger := decide) only [hsqrt, q5_pow_of_five_le])
  all_goals norm_num
  all_goals (rw [← sub_eq_zero]; ring_nf)
  all_goals
    (first
    | exact hneg
    | exact hpos)

/-- The discrete trigonometric vectors $\epsilon_k = \Phi_5 e_k$ are eigenvectors of $Y_5$ with
eigenvalues $s_k$. -/
theorem Y₅_mulVec_discreteTrigVec (k : Fin 5) :
    Y₅.mulVec (discreteTrigVec 5 k) = (s k.val : ℂ) • discreteTrigVec 5 k := by
  have hε : discreteTrigVec 5 k = Φ₅.mulVec (Pi.single k 1) := rfl
  rw [hε, Y₅_eq_Φ₅_mul_X₅_mul_Φ₅_conjTranspose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 : Φ₅ᴴ.mulVec (Φ₅.mulVec (Pi.single k 1)) = Pi.single k 1 := by
    rw [Matrix.mulVec_mulVec, Φ₅_conjTranspose_mul, Matrix.one_mulVec]
  rw [h1, X₅_mulVec_single, Matrix.mulVec_smul]

/-- $Y_5$ is two-diagonal in the standard basis: $Y_5 e_n = i(e_{n+1} - e_{n-1})$. -/
theorem Y₅_mulVec_single (n : Fin 5) :
    Y₅.mulVec (Pi.single n 1) = Complex.I • (Pi.single (n + 1) 1 - Pi.single (n - 1) 1) := by
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  ext k
  fin_cases n <;> fin_cases k <;>
    (simp only [Matrix.col_apply, Y₅_def, D₅_apply, Matrix.smul_apply, Pi.smul_apply,
       Pi.sub_apply, Pi.single_apply, smul_eq_mul];
     norm_num)
  all_goals decide

/-- $X_5$ is $P_d$-antisymmetric: $P_d X_5 + X_5 P_d = 0$. -/
theorem Pd_anticomm_X₅ : Pd * X₅ + X₅ * Pd = 0 := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [Pd_apply, X₅_apply, Matrix.mul_apply, Fin.sum_univ_five,
      s_three_eq_neg_s_two, s_four_eq_neg_s_one]

/-- $D_5$ is $P_d$-antisymmetric: $P_d D_5 + D_5 P_d = 0$. -/
theorem Pd_anticomm_D₅ : Pd * D₅ + D₅ * Pd = 0 := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [Pd_apply, D₅_apply, Matrix.mul_apply, Fin.sum_univ_five]

/-- $A_5$ is $P_d$-antisymmetric: $P_d A_5 + A_5 P_d = 0$. -/
theorem Pd_anticomm_A₅ : Pd * A₅ + A₅ * Pd = 0 := by
  rw [A₅_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_add, Matrix.add_mul]
  have h : Pd * X₅ + Pd * D₅ + (X₅ * Pd + D₅ * Pd) =
      (Pd * X₅ + X₅ * Pd) + (Pd * D₅ + D₅ * Pd) := by abel
  rw [h, Pd_anticomm_X₅, Pd_anticomm_D₅, add_zero, smul_zero]

/-- $A_5^{\intercal}$ is $P_d$-antisymmetric: $P_d A_5^{\intercal} + A_5^{\intercal} P_d = 0$. -/
theorem Pd_anticomm_A₅_transpose : Pd * A₅ᵀ + A₅ᵀ * Pd = 0 := by
  rw [A₅_transpose_eq, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_sub,
    Matrix.sub_mul]
  have h : Pd * X₅ - Pd * D₅ + (X₅ * Pd - D₅ * Pd) =
      (Pd * X₅ + X₅ * Pd) - (Pd * D₅ + D₅ * Pd) := by abel
  rw [h, Pd_anticomm_X₅, Pd_anticomm_D₅, sub_zero, smul_zero]

private lemma Φ₅_mul_X₅_eq_Y₅_mul_Φ₅ : Φ₅ * X₅ = Y₅ * Φ₅ := by
  calc
    Φ₅ * X₅ = (Φ₅ * X₅) * (Φ₅ᴴ * Φ₅) := by rw [Φ₅_conjTranspose_mul, Matrix.mul_one]
    _ = (Φ₅ * X₅ * Φ₅ᴴ) * Φ₅ := by simp only [Matrix.mul_assoc]
    _ = Y₅ * Φ₅ := by rw [Y₅_eq_Φ₅_mul_X₅_mul_Φ₅_conjTranspose]

private lemma D₅_mul_Φ₅_eq : D₅ * Φ₅ = Complex.I • (Φ₅ * X₅) := by
  rw [Φ₅_mul_X₅_eq_Y₅_mul_Φ₅, Y₅_def]
  ext k l
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  linear_combination (D₅ k j * Φ₅ j l) * Complex.I_sq

private lemma X₅_mul_Φ₅_eq_neg_Φ₅_mul_Y₅ : X₅ * Φ₅ = -Φ₅ * Y₅ := by
  have hPd : Φ₅ = Pd * Φ₅ᴴ := by
    calc
      Φ₅ = (Φ₅ * Φ₅) * Φ₅ᴴ := by
        rw [Matrix.mul_assoc, Φ₅_mul_conjTranspose, Matrix.mul_one]
      _ = Pd * Φ₅ᴴ := by rw [Φ₅_sq_eq_Pd]
  have h1 : X₅ * Φ₅ᴴ = Φ₅ᴴ * Y₅ := by
    calc
      X₅ * Φ₅ᴴ = (Φ₅ᴴ * Φ₅) * (X₅ * Φ₅ᴴ) := by rw [Φ₅_conjTranspose_mul, Matrix.one_mul]
      _ = Φ₅ᴴ * (Φ₅ * X₅ * Φ₅ᴴ) := by simp only [Matrix.mul_assoc]
      _ = Φ₅ᴴ * Y₅ := by rw [Y₅_eq_Φ₅_mul_X₅_mul_Φ₅_conjTranspose]
  have hPdX : X₅ * Pd = -Pd * X₅ := by
    have := eq_neg_of_add_eq_zero_right Pd_anticomm_X₅
    simpa using this
  calc
    X₅ * Φ₅ = X₅ * (Pd * Φ₅ᴴ) := by conv_lhs => rw [hPd]
    _ = (X₅ * Pd) * Φ₅ᴴ := by rw [Matrix.mul_assoc]
    _ = (-Pd * X₅) * Φ₅ᴴ := by rw [hPdX]
    _ = -Pd * (X₅ * Φ₅ᴴ) := by rw [Matrix.mul_assoc]
    _ = -Pd * (Φ₅ᴴ * Y₅) := by rw [h1]
    _ = -(Pd * Φ₅ᴴ) * Y₅ := by rw [← Matrix.mul_assoc, Matrix.neg_mul]
    _ = -Φ₅ * Y₅ := by rw [← hPd]

private lemma X₅_mul_Φ₅_eq : X₅ * Φ₅ = Complex.I • (Φ₅ * D₅) := by
  rw [X₅_mul_Φ₅_eq_neg_Φ₅_mul_Y₅, Y₅_def]
  ext k l
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- $X_5$ is two-diagonal in the discrete trigonometric eigenbasis:
$X_5 \epsilon_n = i(\epsilon_{n-1} - \epsilon_{n+1})$. -/
theorem X₅_mulVec_discreteTrigVec (n : Fin 5) :
    X₅.mulVec (discreteTrigVec 5 n) =
      Complex.I • (discreteTrigVec 5 (n - 1) - discreteTrigVec 5 (n + 1)) := by
  have hε : ∀ m : Fin 5, discreteTrigVec 5 m = Φ₅.mulVec (Pi.single m 1) := fun _ ↦ rfl
  calc
    X₅.mulVec (discreteTrigVec 5 n)
        = (X₅ * Φ₅).mulVec (Pi.single n 1) := by rw [hε n, Matrix.mulVec_mulVec]
    _ = (-Φ₅ * Y₅).mulVec (Pi.single n 1) := by rw [X₅_mul_Φ₅_eq_neg_Φ₅_mul_Y₅]
    _ = -Φ₅.mulVec (Y₅.mulVec (Pi.single n 1)) := by
          rw [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    _ = -Φ₅.mulVec (Complex.I • (Pi.single (n + 1) 1 - Pi.single (n - 1) 1)) := by
          rw [Y₅_mulVec_single]
    _ = Complex.I • (discreteTrigVec 5 (n - 1) - discreteTrigVec 5 (n + 1)) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_sub, ← hε (n + 1), ← hε (n - 1), ← smul_neg,
            ← neg_sub, neg_neg]

/-- Intertwining relation $A_5 \Phi_5 = i \Phi_5 A_5$. -/
theorem A₅_intertwines_Φ₅ : A₅ * Φ₅ = Complex.I • (Φ₅ * A₅) := by
  rw [A₅_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm Complex.I, ← smul_smul,
    Matrix.add_mul, Matrix.mul_add, X₅_mul_Φ₅_eq, D₅_mul_Φ₅_eq, ← smul_add,
    add_comm (Φ₅ * D₅) (Φ₅ * X₅)]

/-- Intertwining relation $A_5^{\intercal} \Phi_5 = -i \Phi_5 A_5^{\intercal}$. -/
theorem A₅_transpose_intertwines_Φ₅ : A₅ᵀ * Φ₅ = -Complex.I • (Φ₅ * A₅ᵀ) := by
  rw [A₅_transpose_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    X₅_mul_Φ₅_eq, D₅_mul_Φ₅_eq, ← smul_sub, ← neg_sub]
  ext k l
  simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- The discrete number operator $\mathcal{N}_5 = A_5^{\intercal} A_5$ commutes with $\Phi_5$:
$[\mathcal{N}_5, \Phi_5] = 0$. -/
theorem commute_N₅_Φ₅ : N₅ * Φ₅ - Φ₅ * N₅ = 0 := by
  rw [N₅_def]
  have h1 : (A₅ᵀ * A₅) * Φ₅ = Φ₅ * (A₅ᵀ * A₅) := by
    calc
      (A₅ᵀ * A₅) * Φ₅ = A₅ᵀ * (A₅ * Φ₅) := by rw [Matrix.mul_assoc]
      _ = A₅ᵀ * (Complex.I • (Φ₅ * A₅)) := by rw [A₅_intertwines_Φ₅]
      _ = Complex.I • ((A₅ᵀ * Φ₅) * A₅) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = Complex.I • ((-Complex.I • (Φ₅ * A₅ᵀ)) * A₅) := by rw [A₅_transpose_intertwines_Φ₅]
      _ = (Complex.I * -Complex.I) • (Φ₅ * (A₅ᵀ * A₅)) := by
            rw [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      _ = Φ₅ * (A₅ᵀ * A₅) := by
            have hII : Complex.I * -Complex.I = 1 := by linear_combination -Complex.I_sq
            rw [hII, one_smul]
  rw [h1, sub_self]

/-- A vector $f \in \mathbb{C}^5$ is $P_d$-symmetric if $P_d f = f$. -/
def IsPdSymmetric (f : Fin 5 → ℂ) : Prop :=
  Pd.mulVec f = f

/-- A vector $f \in \mathbb{C}^5$ is $P_d$-antisymmetric if $P_d f = -f$. -/
def IsPdAntisymmetric (f : Fin 5 → ℂ) : Prop :=
  Pd.mulVec f = -f

/-- Coordinate characterization of $P_d$-symmetric vectors $f = (a, b, c, c, b)^{\intercal}$. -/
theorem isPdSymmetric_iff (f : Fin 5 → ℂ) :
    IsPdSymmetric f ↔ f 3 = f 2 ∧ f 4 = f 1 := by
  unfold IsPdSymmetric
  constructor
  · intro h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Pd_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at h1 h2
    norm_num at h1 h2
    exact ⟨h2, h1⟩
  · rintro ⟨h32, h41⟩
    ext k
    fin_cases k <;>
      (simp only [Pd_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five];
       norm_num [h32, h41])

/-- Coordinate characterization of $P_d$-antisymmetric vectors $f = (0, b, c, -c,
-b)^{\intercal}$. -/
theorem isPdAntisymmetric_iff (f : Fin 5 → ℂ) :
    IsPdAntisymmetric f ↔ f 0 = 0 ∧ f 3 = -f 2 ∧ f 4 = -f 1 := by
  unfold IsPdAntisymmetric
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Pd_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Pi.neg_apply] at h0 h1 h2
    norm_num at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h0 / 2
    · linear_combination h2
    · linear_combination h1
  · rintro ⟨h0, h32, h41⟩
    ext k
    fin_cases k <;>
      (simp only [Pd_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Pi.neg_apply];
       norm_num [h0, h32, h41])

/-- Trigonometric product identity $s_2 = s_1 c_1$. -/
theorem s_two_eq_s_one_mul_c_one : s 2 = s 1 * c 1 := by
  have hsq : (s 1 * c 1) ^ 2 = s 2 ^ 2 := by
    have hc1sq : c 1 ^ 2 = 1 - c 1 := by
      have hadd := c_one_add_c_two
      have hmul := c_one_mul_c_two
      linear_combination (c 1) * hadd - hmul
    calc
      (s 1 * c 1) ^ 2 = s 1 ^ 2 * c 1 ^ 2 := by ring
      _ = (2 - c 2) * (1 - c 1) := by rw [s_one_sq, hc1sq]
      _ = 2 - 2 * c 1 - c 2 + c 1 * c 2 := by ring
      _ = 2 - c 1 := by
            have hadd := c_one_add_c_two
            have hmul := c_one_mul_c_two
            linarith
      _ = s 2 ^ 2 := s_two_sq.symm
  have hpos1 : 0 ≤ s 2 := s_two_pos.le
  have hpos2 : 0 ≤ s 1 * c 1 := mul_nonneg s_one_pos.le c_one_pos.le
  nlinarith

private lemma q5_pow_six : q5 ^ 6 = q5 := by
  calc q5 ^ 6 = q5 ^ 5 * q5 := by ring
  _ = q5 := by rw [q5_pow_five, one_mul]

private lemma q5_pow_seven : q5 ^ 7 = q5 ^ 2 := by
  calc q5 ^ 7 = q5 ^ 5 * q5 ^ 2 := by ring
  _ = q5 ^ 2 := by rw [q5_pow_five, one_mul]

private lemma q5_pow_eight : q5 ^ 8 = q5 ^ 3 := by
  calc q5 ^ 8 = q5 ^ 5 * q5 ^ 3 := by ring
  _ = q5 ^ 3 := by rw [q5_pow_five, one_mul]

private lemma q5_pow_nine : q5 ^ 9 = q5 ^ 4 := by
  calc q5 ^ 9 = q5 ^ 5 * q5 ^ 4 := by ring
  _ = q5 ^ 4 := by rw [q5_pow_five, one_mul]

private lemma q5_pow_twelve : q5 ^ 12 = q5 ^ 2 := by
  calc q5 ^ 12 = (q5 ^ 5) ^ 2 * q5 ^ 2 := by ring
  _ = q5 ^ 2 := by rw [q5_pow_five]; ring

private lemma q5_pow_sixteen : q5 ^ 16 = q5 := by
  calc q5 ^ 16 = (q5 ^ 5) ^ 3 * q5 := by ring
  _ = q5 := by rw [q5_pow_five]; ring

/-- Explicit matrix representation of $\Phi_5 X_5$. -/
theorem Φ₅_mul_X₅_eq :
    Φ₅ * X₅ = ((s 2 : ℂ)⁻¹) • ![
      ![0, 1, (c 1 : ℂ), -(c 1 : ℂ), -1],
      ![0, q5, (c 1 : ℂ) * q5 ^ 2, -(c 1 : ℂ) * q5 ^ 3, -q5 ^ 4],
      ![0, q5 ^ 2, (c 1 : ℂ) * q5 ^ 4, -(c 1 : ℂ) * q5, -q5 ^ 3],
      ![0, q5 ^ 3, (c 1 : ℂ) * q5, -(c 1 : ℂ) * q5 ^ 4, -q5 ^ 2],
      ![0, q5 ^ 4, (c 1 : ℂ) * q5 ^ 3, -(c 1 : ℂ) * q5 ^ 2, -q5]] := by
  have hs1ne : (s 1 : ℂ) ≠ 0 := by exact_mod_cast s_one_pos.ne'
  have hs2ne : (s 2 : ℂ) ≠ 0 := by exact_mod_cast s_two_pos.ne'
  have hs2 : (s 2 : ℂ) = (s 1 : ℂ) * (c 1 : ℂ) := by exact_mod_cast s_two_eq_s_one_mul_c_one
  have hsqrt5 : ((Real.sqrt 5 : ℂ)⁻¹) = (s 1 : ℂ)⁻¹ * (s 2 : ℂ)⁻¹ := by
    have hprod : (s 1 : ℂ) * (s 2 : ℂ) = (Real.sqrt 5 : ℂ) := by
      exact_mod_cast s_one_mul_s_two
    rw [← hprod, mul_inv]
  ext k l
  simp only [Matrix.mul_apply, Pi.smul_apply, Fin.sum_univ_five, Φ₅_apply, X₅_apply, smul_eq_mul]
  fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
  all_goals
    (try rw [s_three_eq_neg_s_two];
     try rw [s_four_eq_neg_s_one];
     push_cast;
     rw [hsqrt5];
     field_simp [hs1ne, hs2ne])
  all_goals
    (try rw [hs2];
     try rw [q5_pow_six];
     try rw [q5_pow_eight];
     try rw [q5_pow_nine];
     try rw [q5_pow_twelve];
     try rw [q5_pow_sixteen])
  all_goals ring

/-- Symmetric annihilator matrix $\mathcal{A}^{(s)}$. -/
noncomputable def 𝒜_sym : Matrix (Fin 5) (Fin 5) ℂ := ![
  ![0, 1, (c 1 : ℂ), -(c 1 : ℂ), -1],
  ![0, q5 ^ 4, (c 1 : ℂ) * q5 ^ 3, -(c 1 : ℂ) * q5 ^ 3, -q5 ^ 4],
  ![0, q5 ^ 3, (c 1 : ℂ) * q5, -(c 1 : ℂ) * q5, -q5 ^ 3],
  ![0, q5 ^ 3, (c 1 : ℂ) * q5, -(c 1 : ℂ) * q5, -q5 ^ 3],
  ![0, q5 ^ 4, (c 1 : ℂ) * q5 ^ 3, -(c 1 : ℂ) * q5 ^ 3, -q5 ^ 4]]

/-- Sparse matrix $\mathcal{B}^{(s)}$. -/
noncomputable def ℬ_sym : Matrix (Fin 5) (Fin 5) ℂ := ![
  ![0, 0, 0, 0, 0],
  ![0, -(c 2 : ℂ), (c 1 : ℂ), 0, 0],
  ![0, 1, -1, 0, 0],
  ![0, 0, 0, 1, -1],
  ![0, 0, 0, -(c 1 : ℂ), (c 2 : ℂ)]]

lemma ℬ_sym_def :
    ℬ_sym = ![
      ![0, 0, 0, 0, 0],
      ![0, -(c 2 : ℂ), (c 1 : ℂ), 0, 0],
      ![0, 1, -1, 0, 0],
      ![0, 0, 0, 1, -1],
      ![0, 0, 0, -(c 1 : ℂ), (c 2 : ℂ)]] :=
  rfl

/-- Antisymmetric annihilator matrix $\mathcal{A}^{(a)}$. -/
noncomputable def 𝒜_anti : Matrix (Fin 5) (Fin 5) ℂ := ![
  ![0, -1, -(c 1 : ℂ), -(c 1 : ℂ), -1],
  ![0, -q5 ^ 4, -(c 1 : ℂ) * q5 ^ 3, -(c 1 : ℂ) * q5 ^ 3, -q5 ^ 4],
  ![0, -q5 ^ 3, -(c 1 : ℂ) * q5, -(c 1 : ℂ) * q5, -q5 ^ 3],
  ![0, q5 ^ 3, (c 1 : ℂ) * q5, (c 1 : ℂ) * q5, q5 ^ 3],
  ![0, q5 ^ 4, (c 1 : ℂ) * q5 ^ 3, (c 1 : ℂ) * q5 ^ 3, q5 ^ 4]]

/-- Sparse matrix $\mathcal{B}^{(a)}$. -/
noncomputable def ℬ_anti : Matrix (Fin 5) (Fin 5) ℂ := ![
  ![0, 2, 2 * (c 1 : ℂ), 0, 0],
  ![0, (c 1 : ℂ), -1, 0, 0],
  ![0, (c 2 : ℂ), (c 1 : ℂ) ^ 2, 0, 0],
  ![0, 0, 0, -(c 1 : ℂ) ^ 2, -(c 2 : ℂ)],
  ![0, 0, 0, 1, -(c 1 : ℂ)]]

lemma ℬ_anti_def :
    ℬ_anti = ![
      ![0, 2, 2 * (c 1 : ℂ), 0, 0],
      ![0, (c 1 : ℂ), -1, 0, 0],
      ![0, (c 2 : ℂ), (c 1 : ℂ) ^ 2, 0, 0],
      ![0, 0, 0, -(c 1 : ℂ) ^ 2, -(c 2 : ℂ)],
      ![0, 0, 0, 1, -(c 1 : ℂ)]] :=
  rfl

/-- $\mathcal{A}^{(s)}$ annihilates every $P_d$-symmetric vector. -/
theorem 𝒜_sym_mulVec_of_isPdSymmetric {f : Fin 5 → ℂ} (hf : IsPdSymmetric f) :
    𝒜_sym.mulVec f = 0 := by
  obtain ⟨h32, h41⟩ := (isPdSymmetric_iff f).mp hf
  ext k
  fin_cases k <;>
    (simp only [𝒜_sym, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Pi.zero_apply, h32, h41];
     norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ])

/-- $\mathcal{A}^{(a)}$ annihilates every $P_d$-antisymmetric vector. -/
theorem 𝒜_anti_mulVec_of_isPdAntisymmetric {f : Fin 5 → ℂ} (hf : IsPdAntisymmetric f) :
    𝒜_anti.mulVec f = 0 := by
  obtain ⟨_, h32, h41⟩ := (isPdAntisymmetric_iff f).mp hf
  ext k
  fin_cases k <;>
    (simp only [𝒜_anti, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Pi.zero_apply, h32, h41];
     norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ])

/-- Proposition 1 (symmetric part): $\Phi_5 X_5 = s_2^{-1} \mathcal{A}^{(s)} + i
\mathcal{B}^{(s)}$. -/
theorem proposition_1_symmetric :
    Φ₅ * X₅ = ((s 2 : ℂ)⁻¹) • 𝒜_sym + Complex.I • ℬ_sym := by
  have hs2ne : (s 2 : ℂ) ≠ 0 := by exact_mod_cast s_two_pos.ne'
  have h1 : (s 2 : ℂ) * Complex.I = q5 ^ 2 - q5 ^ 3 := by
    rw [ofReal_s_two]
    linear_combination (q5 ^ 3 - q5 ^ 2) * Complex.I_sq
  have h2 : Complex.I = ((s 2 : ℂ)⁻¹) * (q5 ^ 2 - q5 ^ 3) := by
    rw [← h1, ← mul_assoc, inv_mul_cancel₀ hs2ne, one_mul]
  rw [Φ₅_mul_X₅_eq]
  ext k l
  simp only [Matrix.add_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases k <;> fin_cases l <;>
    (simp only [𝒜_sym, ℬ_sym, h2, ofReal_c_one, ofReal_c_two];
     norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ])
  all_goals
    (ring_nf;
     try rw [q5_pow_five];
     try rw [q5_pow_six])
  all_goals (rw [q5_pow_eight]; ring)

/-- Proposition 1 (antisymmetric part):
$\Phi_5 X_5 = s_2^{-1}(\mathcal{A}^{(a)} + \mathcal{B}^{(a)})$. -/
theorem proposition_1_antisymmetric :
    Φ₅ * X₅ = ((s 2 : ℂ)⁻¹) • (𝒜_anti + ℬ_anti) := by
  have hcyc : 1 + q5 + q5 ^ 2 + q5 ^ 3 + q5 ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using one_add_q5_cyclotomic
  rw [Φ₅_mul_X₅_eq]
  ext k l
  simp only [Matrix.add_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases k <;> fin_cases l <;>
    (simp only [𝒜_anti, ℬ_anti, ofReal_c_one, ofReal_c_two];
     norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ])
  all_goals
    (left;
     rw [← sub_eq_zero];
     ring_nf)
  all_goals
    (rw [q5_pow_six, q5_pow_seven];
      first
      | linear_combination hcyc
      | linear_combination -1 * hcyc)

/-- Every nonzero eigenvector of $\Phi_5$ is either $P_d$-symmetric or $P_d$-antisymmetric. -/
theorem isPdSymmetric_or_isPdAntisymmetric_of_Φ₅_eigenvector {f : Fin 5 → ℂ} {μ : ℂ}
    (hf : f ≠ 0) (hΦ : Φ₅.mulVec f = μ • f) :
    IsPdSymmetric f ∨ IsPdAntisymmetric f := by
  have hPd : Pd.mulVec f = (μ * μ) • f := by
    rw [← Φ₅_sq_eq_Pd, ← Matrix.mulVec_mulVec, hΦ, Matrix.mulVec_smul, hΦ, smul_smul]
  rcases Φ₅_eigenvalue_mem hf hΦ with rfl | rfl | rfl | rfl
  · left
    change Pd.mulVec f = f
    rw [hPd, mul_one, one_smul]
  · left
    change Pd.mulVec f = f
    have h1 : (-1 : ℂ) * (-1 : ℂ) = 1 := by ring
    rw [hPd, h1, one_smul]
  · right
    change Pd.mulVec f = -f
    have hI : Complex.I * Complex.I = -1 := by linear_combination Complex.I_sq
    rw [hPd, hI, neg_one_smul]
  · right
    change Pd.mulVec f = -f
    have hI : (-Complex.I) * (-Complex.I) = -1 := by linear_combination Complex.I_sq
    rw [hPd, hI, neg_one_smul]

/-- The five eigenvalues $s_0, s_1, s_2, s_3, s_4$ of $X_5$ are pairwise distinct. -/
theorem s_fin5_injective : Function.Injective (fun k : Fin 5 ↦ s k.val) := by
  intro i j hij
  have hc1_sq : c 1 ^ 2 = 1 - c 1 := by
    linear_combination (c 1) * c_one_add_c_two - c_one_mul_c_two
  have hc1_lt : c 1 < 1 := by linarith [sq_pos_of_pos c_one_pos, hc1_sq]
  have hs21 : s 2 < s 1 := by
    rw [s_two_eq_s_one_mul_c_one]
    nlinarith [s_one_pos, hc1_lt]
  have hs02 : s 0 < s 2 := by rw [s_zero]; exact s_two_pos
  have hs30 : s 3 < s 0 := by rw [s_three_eq_neg_s_two, s_zero]; linarith [s_two_pos]
  have hs43 : s 4 < s 3 := by
    rw [s_four_eq_neg_s_one, s_three_eq_neg_s_two]
    linarith [hs21]
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; dsimp at hij; linarith [hs43, hs30, hs02, hs21])

/-- The product $\Phi_5 X_5$ is a traceless matrix. -/
theorem trace_Φ₅_mul_X₅ : Matrix.trace (Φ₅ * X₅) = 0 := by
  rw [Φ₅_mul_X₅_eq]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The sparse matrix $\mathcal{B}^{(s)}$ has exactly $8$ nonzero entries. -/
theorem card_support_ℬ_sym :
    (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ ℬ_sym p.1 p.2 ≠ 0).card = 8 := by
  classical
  have hc1 : (c 1 : ℂ) ≠ 0 := by exact_mod_cast c_one_pos.ne'
  have hc2 : (c 2 : ℂ) ≠ 0 := by exact_mod_cast c_two_neg.ne
  have hnc1 : -(c 1 : ℂ) ≠ 0 := neg_ne_zero.mpr hc1
  have hnc2 : -(c 2 : ℂ) ≠ 0 := neg_ne_zero.mpr hc2
  have hone : (1 : ℂ) ≠ 0 := one_ne_zero
  have hnone : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [Finset.card_filter]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_five, ℬ_sym_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, ne_eq, not_true_eq_false, ↓reduceIte, hc1, hc2, hnc1, hnc2, hone, hnone,
    not_false_eq_true]
  norm_num

/-- The sparse matrix $\mathcal{B}^{(a)}$ has exactly $10$ nonzero entries. -/
theorem card_support_ℬ_anti :
    (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ ℬ_anti p.1 p.2 ≠ 0).card = 10 := by
  classical
  have hc1 : (c 1 : ℂ) ≠ 0 := by exact_mod_cast c_one_pos.ne'
  have hc2 : (c 2 : ℂ) ≠ 0 := by exact_mod_cast c_two_neg.ne
  have hnc1 : -(c 1 : ℂ) ≠ 0 := neg_ne_zero.mpr hc1
  have hnc2 : -(c 2 : ℂ) ≠ 0 := neg_ne_zero.mpr hc2
  have h2c1 : 2 * (c 1 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hc1
  have hc1sq : (c 1 : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hc1
  have hnc1sq : -(c 1 : ℂ) ^ 2 ≠ 0 := neg_ne_zero.mpr hc1sq
  have hone : (1 : ℂ) ≠ 0 := one_ne_zero
  have hnone : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have htwo : (2 : ℂ) ≠ 0 := two_ne_zero
  rw [Finset.card_filter]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_five, ℬ_anti_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, ne_eq, not_true_eq_false, ↓reduceIte, hc1, hc2, hnc1, hnc2, h2c1, hc1sq,
    hnc1sq, hone, hnone, htwo, not_false_eq_true]
  norm_num

end Papers.arxiv_2501_00148
