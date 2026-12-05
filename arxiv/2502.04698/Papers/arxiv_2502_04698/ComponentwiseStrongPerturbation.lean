module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aamir Farooq, Rewayat Khan, Uzma Rani, M. Tariq Rahim, "Rigorous Perturbation Bounds for the QX
Decomposition for Centrosymmetric Matrices", arXiv:2502.04698 (v1),
https://arxiv.org/abs/2502.04698 (DOI: 10.1080/03081087.2025.2464652). Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2502_04698.ComponentwisePerturbation

/-!
# Strong Component-wise Perturbation Bounds (Theorem 2.4) and Section 2.3 Errata

This module formalizes the second half of Section 2.3 (`arXiv:2502.04698v1`, equations
`(2.50)`–`(2.59)`): Theorem 2.4 via the modified matrix-vector equation and
Lyapunov majorant method, Remarks `(2.56)`–`(2.59)`, and formal counterexamples to the four
typographical/rectangular errors in Section 2.3 under standard Lean axioms.

## Main declarations

- **Theorem 2.4 (`(2.50)`–`(2.55)`) and Remarks `(2.56)`–`(2.59)`**:
  - `compMajorantA`, `compMajorantB`, `compMajorantC`: component-wise Lyapunov majorant
    coefficients `â`, `b̂`, `ĉ`.
  - `frobNorm_qxPsi_le_of_isComponentwisePerturbation`: quadratic operator bound `(2.50)`.
  - `existsUnique_qx_perturbation_componentwise_modified`: **Theorem 2.4** establishing existence,
    global uniqueness, and chained Frobenius bounds `(2.52)`–`(2.54)` for `ΔX`.
  - `componentwise_modified_cond_of_simplified_cond`: **Remark `(2.56)`** simplified condition.
  - `frobNorm_deltaX_le_first_order_of_componentwise_modified`: **Remark `(2.57)`** first-order
    perturbation bound with explicit `O(ε ^ 2)` remainder.
  - `existsUnique_qx_perturbation_componentwise_refined`: **Remark `(2.58)`–`(2.59)`**.
- **Source discrepancy counterexamples**:
  - `erratum_thm23_cond239_counterexample`: `(2.39)` is a sufficient smallness condition rather
    than a consequence of Theorem 2.1 (`‖ΔA A†‖_2 < 1`) and `(2.38)`.
  - `erratum_thm23_bound240_counterexample`: `(2.40)` omits `‖D_n⁻¹ X‖_2` inside the infimum over
    `D_n ∈ 𝔻_n`, making its infimum collapse to `0` as `D_n = c I_n` with `c → 0⁺`.
  - `erratum_thm23_rect_bound241_242_counterexample`: for rectangular `m > n`, `(2.41)`–`(2.42)`
    require `‖K |Q|‖_F` rather than `‖|Qᵀ| K |Q|‖_F` (which can vanish while `ΔQ, ΔX ≠ 0`).
  - `erratum_remark256_unabs_counterexample`: `(2.56)` requires entrywise absolute values on `H_X`
    and `Xᵀ ⊗ I_m` (as in `(2.51)`) to imply `ĉ (â ε + b̂ ε ^ 2) < 1 / 4`.
-/

public section

namespace Papers.arxiv_2502_04698

open Matrix
open scoped Kronecker

/-! ### 3. Theorem 2.4 (`(2.50)`–`(2.55)`) and Remarks `(2.56)`–`(2.59)` -/

section Theorem24AndRemarks

/-- Component-wise linear Lyapunov majorant coefficient
`â = ‖|G_X| (|Xᵀ| ⊗ I_m)‖_2 * ‖K |Q|‖_F` in `(2.50)`. -/
noncomputable def compMajorantA {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  spectralNorm ((qxGX Q X).entryAbs * (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))) *
    frobNorm (K * Q.entryAbs)

/-- Definitional unfolding of `compMajorantA`. -/
theorem compMajorantA_def {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin m) ℝ) :
    compMajorantA Q X K =
      spectralNorm ((qxGX Q X).entryAbs * (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))) *
        frobNorm (K * Q.entryAbs) := by
  unfold compMajorantA; rfl

theorem compMajorantA_nonneg {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ compMajorantA Q X K :=
  mul_nonneg (spectralNorm_nonneg _) (frobNorm_nonneg _)

/-- Component-wise quadratic-in-`ε` Lyapunov majorant coefficient
`b̂ = ‖|H_X| (|Xᵀ| ⊗ |Xᵀ|)‖_2 * ‖|Qᵀ| Kᵀ K |Q|‖_F` in `(2.50)`. -/
noncomputable def compMajorantB {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  spectralNorm ((qxHX X).entryAbs * (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs)) *
    frobNorm (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs)

/-- Definitional unfolding of `compMajorantB`. -/
theorem compMajorantB_def {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin m) ℝ) :
    compMajorantB Q X K =
      spectralNorm ((qxHX X).entryAbs * (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs)) *
        frobNorm (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs) := by
  unfold compMajorantB; rfl

theorem compMajorantB_nonneg {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ compMajorantB Q X K :=
  mul_nonneg (spectralNorm_nonneg _) (frobNorm_nonneg _)

/-- Component-wise quadratic-in-`Z` Lyapunov majorant coefficient `ĉ = ‖|H_X|‖_2` in `(2.50)`. -/
noncomputable def compMajorantC {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  spectralNorm (qxHX X).entryAbs

/-- Definitional unfolding of `compMajorantC`. -/
theorem compMajorantC_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    compMajorantC X = spectralNorm (qxHX X).entryAbs := by
  unfold compMajorantC; rfl

theorem compMajorantC_nonneg {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ compMajorantC X :=
  spectralNorm_nonneg _

private lemma mul_entry_le_mul_of_nonneg_left {I J L : Type*} [Fintype J]
    {A : Matrix I J ℝ} {B C : Matrix J L ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hBC : ∀ j l, B j l ≤ C j l) (i : I) (l : L) :
    (A * B) i l ≤ (A * C) i l := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hBC j l) (hA i j)

private lemma mul_entry_le_mul_of_nonneg_right {I J L : Type*} [Fintype J]
    {A B : Matrix I J ℝ} {C : Matrix J L ℝ}
    (hAB : ∀ i j, A i j ≤ B i j) (hC : ∀ j l, 0 ≤ C j l) (i : I) (l : L) :
    (A * C) i l ≤ (B * C) i l := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (hC j l)

private lemma mul_entry_nonneg {I J L : Type*} [Fintype J]
    {A : Matrix I J ℝ} {B : Matrix J L ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ j l, 0 ≤ B j l) (i : I) (l : L) :
    0 ≤ (A * B) i l := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hB j l)

private lemma entryAbs_le_mul_of_qx {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} {ΔA : Matrix (Fin m) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ} (hQX : IsQXFactorization A Q X)
    (hcomp : IsComponentwisePerturbation A ΔA K ε) (i : Fin m) (j : Fin n) :
    ΔA.entryAbs i j ≤ (ε • ((K * Q.entryAbs) * X.entryAbs)) i j := by
  obtain ⟨_, _, _, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  have h1 : ΔA.entryAbs i j ≤ ε * (K * A.entryAbs) i j := hcomp.entryAbs_le i j
  have h2 : (K * A.entryAbs) i j ≤ (K * (Q.entryAbs * X.entryAbs)) i j :=
    mul_entry_le_mul_of_nonneg_left hcomp.entry_nonneg
      (fun r c ↦ by rw [hAX]; exact entryAbs_mul_le Q X r c) i j
  rw [← Matrix.mul_assoc] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hcomp.nonneg_eps)

private lemma norm_toLp_le_add_three_of_abs_le {ι : Type*} [Fintype ι]
    {y u₁ u₂ u₃ : ι → ℝ} (hu₁ : ∀ i, 0 ≤ u₁ i) (hu₂ : ∀ i, 0 ≤ u₂ i) (hu₃ : ∀ i, 0 ≤ u₃ i)
    (hy : ∀ i, |y i| ≤ u₁ i + u₂ i + u₃ i) :
    ‖WithLp.toLp 2 y‖ ≤ ‖WithLp.toLp 2 u₁‖ + ‖WithLp.toLp 2 u₂‖ + ‖WithLp.toLp 2 u₃‖ := by
  have hy_u : ‖WithLp.toLp 2 y‖ ≤ ‖WithLp.toLp 2 (u₁ + u₂ + u₃)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, Pi.add_apply]
    have hnn : 0 ≤ u₁ i + u₂ i + u₃ i := by linarith [hu₁ i, hu₂ i, hu₃ i]
    rw [abs_of_nonneg hnn]
    exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
  have htri1 : ‖WithLp.toLp 2 (u₁ + u₂ + u₃)‖ ≤
      ‖WithLp.toLp 2 (u₁ + u₂)‖ + ‖WithLp.toLp 2 u₃‖ := by
    simpa only [WithLp.toLp_add] using norm_add_le (WithLp.toLp 2 (u₁ + u₂)) (WithLp.toLp 2 u₃)
  have htri2 : ‖WithLp.toLp 2 (u₁ + u₂)‖ ≤ ‖WithLp.toLp 2 u₁‖ + ‖WithLp.toLp 2 u₂‖ := by
    simpa only [WithLp.toLp_add] using norm_add_le (WithLp.toLp 2 u₁) (WithLp.toLp 2 u₂)
  linarith

/-- Equation `(2.50)`: quadratic component-wise Lyapunov majorant bound on `qxPsi Q X ΔA Z`. -/
theorem frobNorm_qxPsi_le_of_isComponentwisePerturbation {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hQX : IsQXFactorization A Q X) (hcomp : IsComponentwisePerturbation A ΔA K ε)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (qxPsi Q X ΔA Z) ≤
      (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) +
        compMajorantC X * frobNorm Z ^ 2 := by
  rw [qxPsi_def, frobNorm_xvecRightInv]
  let u₁ : DoubleConeIdx n → ℝ :=
    (ε • ((qxGX Q X).entryAbs * (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)))) *ᵥ
      (K * Q.entryAbs).vec
  let u₂ : DoubleConeIdx n → ℝ :=
    (ε ^ 2 • ((qxHX X).entryAbs * (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs))) *ᵥ
      (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs).vec
  let u₃ : DoubleConeIdx n → ℝ := (qxHX X).entryAbs *ᵥ (Zᵀ * Z).entryAbs.vec
  have hu₁_nn : ∀ ij, 0 ≤ u₁ ij := by
    intro ij
    dsimp [u₁]
    simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun c _ ↦ mul_nonneg ?_ ?_
    · refine mul_nonneg hcomp.nonneg_eps (mul_entry_nonneg (entryAbs_nonneg _) ?_ _ _)
      intro r s
      rw [kronecker_apply]
      exact mul_nonneg (entryAbs_nonneg Xᵀ r.1 s.1)
        (by simp only [Matrix.one_apply]; split_ifs <;> norm_num)
    · exact mul_entry_nonneg hcomp.entry_nonneg (entryAbs_nonneg Q) _ _
  have hu₂_nn : ∀ ij, 0 ≤ u₂ ij := by
    intro ij
    dsimp [u₂]
    simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun c _ ↦ mul_nonneg ?_ ?_
    · refine mul_nonneg (sq_nonneg _) (mul_entry_nonneg (entryAbs_nonneg _) ?_ _ _)
      intro r s
      rw [kronecker_apply]
      exact mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _)
    · refine mul_entry_nonneg (mul_entry_nonneg (mul_entry_nonneg (entryAbs_nonneg Qᵀ)
        (fun r s ↦ hcomp.entry_nonneg s r)) hcomp.entry_nonneg) (entryAbs_nonneg Q) _ _
  have hu₃_nn : ∀ ij, 0 ≤ u₃ ij := by
    intro ij
    dsimp [u₃]
    simp only [mulVec, dotProduct]
    exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (entryAbs_nonneg _ _ _) (entryAbs_nonneg _ _ _)
  have hvec1 : (ε • ((K * Q.entryAbs) * X.entryAbs)).vec =
      (ε • (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))) *ᵥ (K * Q.entryAbs).vec := by
    have h1 : (ε • ((K * Q.entryAbs) * X.entryAbs)).vec =
        ε • ((1 : Matrix (Fin m) (Fin m) ℝ) * (K * Q.entryAbs) * X.entryAbs).vec := by
      rw [Matrix.one_mul, vec_smul]
    rw [h1, vec_mul_mul_eq_kronecker, entryAbs_transpose, Matrix.smul_mulVec]
  have hsq_entry : ∀ r c, (ΔAᵀ * ΔA).entryAbs r c ≤
      (ε ^ 2 • (Xᵀ.entryAbs * (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs) * X.entryAbs)) r c := by
    intro r c
    have h1 : (ΔAᵀ * ΔA).entryAbs r c ≤ (ΔAᵀ.entryAbs * ΔA.entryAbs) r c :=
      entryAbs_mul_le ΔAᵀ ΔA r c
    rw [entryAbs_transpose] at h1
    have hleft : ∀ u v, ΔA.entryAbsᵀ u v ≤
        (ε • (Xᵀ.entryAbs * Qᵀ.entryAbs * Kᵀ)) u v := by
      intro u v
      have hl1 : ΔA.entryAbs v u ≤ (ε • ((K * Q.entryAbs) * X.entryAbs)) v u :=
        entryAbs_le_mul_of_qx hQX hcomp v u
      have hl2 : (ε • ((K * Q.entryAbs) * X.entryAbs)) v u =
          (ε • (Xᵀ.entryAbs * Qᵀ.entryAbs * Kᵀ)) u v := by
        simp only [Matrix.smul_apply, smul_eq_mul]
        congr 1
        calc ((K * Q.entryAbs) * X.entryAbs) v u
            = ((K * Q.entryAbs) * X.entryAbs)ᵀ u v := rfl
          _ = (X.entryAbsᵀ * (Q.entryAbsᵀ * Kᵀ)) u v := by rw [transpose_mul, transpose_mul]
          _ = (Xᵀ.entryAbs * Qᵀ.entryAbs * Kᵀ) u v := by
              rw [entryAbs_transpose, entryAbs_transpose, Matrix.mul_assoc]
      exact hl1.trans_eq hl2
    have h2 : (ΔA.entryAbsᵀ * ΔA.entryAbs) r c ≤
        ((ε • (Xᵀ.entryAbs * Qᵀ.entryAbs * Kᵀ)) *
          (ε • ((K * Q.entryAbs) * X.entryAbs))) r c := by
      have hnn : ∀ u v, 0 ≤ (ε • ((K * Q.entryAbs) * X.entryAbs)) u v := fun u v ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul]
        exact mul_nonneg hcomp.nonneg_eps
          (mul_entry_nonneg (mul_entry_nonneg hcomp.entry_nonneg (entryAbs_nonneg Q))
            (entryAbs_nonneg X) u v)
      exact (mul_entry_le_mul_of_nonneg_left (fun u v ↦ entryAbs_nonneg ΔA v u)
        (entryAbs_le_mul_of_qx hQX hcomp) r c).trans
        (mul_entry_le_mul_of_nonneg_right hleft hnn r c)
    have h3 : ((ε • (Xᵀ.entryAbs * Qᵀ.entryAbs * Kᵀ)) *
        (ε • ((K * Q.entryAbs) * X.entryAbs))) r c =
        (ε ^ 2 • (Xᵀ.entryAbs * (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs) * X.entryAbs)) r c := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
      simp only [Matrix.mul_assoc]
    exact h1.trans (h2.trans_eq h3)
  have hvec2 : (ε ^ 2 • (Xᵀ.entryAbs * (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs) * X.entryAbs)).vec =
      (ε ^ 2 • (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs)) *ᵥ (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs).vec := by
    rw [vec_smul, vec_mul_mul_eq_kronecker, entryAbs_transpose, Matrix.smul_mulVec]
  have hy_le : ∀ ij,
      |(qxGX Q X *ᵥ ΔA.vec + qxHX X *ᵥ (ΔAᵀ * ΔA - Zᵀ * Z).vec) ij| ≤
        u₁ ij + u₂ ij + u₃ ij := by
    intro ij
    have hsplit : (qxGX Q X *ᵥ ΔA.vec + qxHX X *ᵥ (ΔAᵀ * ΔA - Zᵀ * Z).vec) ij =
        (qxGX Q X *ᵥ ΔA.vec) ij + (qxHX X *ᵥ (ΔAᵀ * ΔA).vec) ij -
          (qxHX X *ᵥ (Zᵀ * Z).vec) ij := by
      rw [vec_sub, mulVec_sub]; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have ha : |(qxGX Q X *ᵥ ΔA.vec) ij| ≤ u₁ ij := by
      have ha1 : |(qxGX Q X *ᵥ ΔA.vec) ij| ≤ ((qxGX Q X).entryAbs *ᵥ ΔA.entryAbs.vec) ij := by
        simp only [mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
        rw [abs_mul, entryAbs_apply, Matrix.vec, Matrix.vec, entryAbs_apply]
      have ha2 : ((qxGX Q X).entryAbs *ᵥ ΔA.entryAbs.vec) ij ≤ u₁ ij := by
        dsimp [u₁]
        rw [← Matrix.mul_smul, ← mulVec_mulVec, ← hvec1]
        simp only [mulVec, dotProduct]
        refine Finset.sum_le_sum fun c _ ↦
          mul_le_mul_of_nonneg_left ?_ (entryAbs_nonneg _ _ _)
        simpa only [Matrix.vec] using entryAbs_le_mul_of_qx hQX hcomp c.2 c.1
      exact ha1.trans ha2
    have hb : |(qxHX X *ᵥ (ΔAᵀ * ΔA).vec) ij| ≤ u₂ ij := by
      have hb1 : |(qxHX X *ᵥ (ΔAᵀ * ΔA).vec) ij| ≤
          ((qxHX X).entryAbs *ᵥ (ΔAᵀ * ΔA).entryAbs.vec) ij := by
        simp only [mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
        rw [abs_mul, entryAbs_apply, Matrix.vec, Matrix.vec, entryAbs_apply]
      have hb2 : ((qxHX X).entryAbs *ᵥ (ΔAᵀ * ΔA).entryAbs.vec) ij ≤ u₂ ij := by
        dsimp [u₂]
        rw [← Matrix.mul_smul, ← mulVec_mulVec, ← hvec2]
        simp only [mulVec, dotProduct]
        refine Finset.sum_le_sum fun c _ ↦
          mul_le_mul_of_nonneg_left ?_ (entryAbs_nonneg _ _ _)
        simpa only [Matrix.vec] using hsq_entry c.2 c.1
      exact hb1.trans hb2
    have hc : |(qxHX X *ᵥ (Zᵀ * Z).vec) ij| ≤ u₃ ij := by
      dsimp [u₃]
      simp only [mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [abs_mul, entryAbs_apply, Matrix.vec, Matrix.vec, entryAbs_apply]
    rw [hsplit]
    have htri := abs_sub ((qxGX Q X *ᵥ ΔA.vec) ij + (qxHX X *ᵥ (ΔAᵀ * ΔA).vec) ij)
      ((qxHX X *ᵥ (Zᵀ * Z).vec) ij)
    have htri2 := abs_add_le ((qxGX Q X *ᵥ ΔA.vec) ij) ((qxHX X *ᵥ (ΔAᵀ * ΔA).vec) ij)
    linarith
  have hn1 : ‖WithLp.toLp 2 u₁‖ ≤ compMajorantA Q X K * ε := by
    dsimp [u₁]
    have hsp := (spectralNorm_mulVec_le
      (ε • ((qxGX Q X).entryAbs * (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))))
      (K * Q.entryAbs).vec).trans_eq (by rw [frobNorm_vec_eq])
    rw [spectralNorm_smul, abs_of_nonneg hcomp.nonneg_eps] at hsp
    exact hsp.trans_eq (by dsimp [compMajorantA]; ring)
  have hn2 : ‖WithLp.toLp 2 u₂‖ ≤ compMajorantB Q X K * ε ^ 2 := by
    dsimp [u₂]
    have hsp := (spectralNorm_mulVec_le
      (ε ^ 2 • ((qxHX X).entryAbs * (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs)))
      (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs).vec).trans_eq (by rw [frobNorm_vec_eq])
    rw [spectralNorm_smul, abs_of_nonneg (sq_nonneg _)] at hsp
    exact hsp.trans_eq (by dsimp [compMajorantB]; ring)
  have hn3 : ‖WithLp.toLp 2 u₃‖ ≤ compMajorantC X * frobNorm Z ^ 2 := by
    dsimp [u₃, compMajorantC]
    have hsp := (spectralNorm_mulVec_le (qxHX X).entryAbs (Zᵀ * Z).entryAbs.vec).trans_eq
      (by rw [frobNorm_vec_eq, frobNorm_entryAbs])
    have hzz : frobNorm (Zᵀ * Z) ≤ frobNorm Z ^ 2 := by
      calc frobNorm (Zᵀ * Z) ≤ frobNorm Zᵀ * frobNorm Z := frobNorm_mul_le _ _
        _ = frobNorm Z ^ 2 := by rw [frobNorm_transpose, sq]
    exact hsp.trans (mul_le_mul_of_nonneg_left hzz (spectralNorm_nonneg _))
  exact (norm_toLp_le_add_three_of_abs_le hu₁_nn hu₂_nn hu₃_nn hy_le).trans (by linarith)

/-- Upper bound `compMajorantB Q X K ≤ compMajorantC X *
(spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs)) ^ 2` used in `(2.55)` and Remark `(2.56)`. -/
private lemma compMajorantB_le_compMajorantC_mul_sq {m n : ℕ}
    (Q : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : ∀ i j, 0 ≤ K i j) :
    compMajorantB Q X K ≤
      compMajorantC X * (spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs)) ^ 2 := by
  have h1 : spectralNorm ((qxHX X).entryAbs * (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs)) ≤
      compMajorantC X * spectralNorm X.entryAbs ^ 2 := by
    calc spectralNorm ((qxHX X).entryAbs * (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs))
        ≤ spectralNorm (qxHX X).entryAbs *
            spectralNorm (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs) := spectralNorm_mul_le _ _
      _ = compMajorantC X * (spectralNorm Xᵀ.entryAbs * spectralNorm Xᵀ.entryAbs) := by
          rw [compMajorantC_def, spectralNorm_kronecker]
      _ = compMajorantC X * spectralNorm X.entryAbs ^ 2 := by
          rw [entryAbs_transpose, spectralNorm_transpose, sq]
  have h2 : frobNorm (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs) ≤
      frobNorm (K * Q.entryAbs) ^ 2 := by
    have hprod : Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs =
        (K * Q.entryAbs)ᵀ * (K * Q.entryAbs) := by
      rw [transpose_mul, ← entryAbs_transpose]
      simp only [Matrix.mul_assoc]
    rw [hprod]
    calc frobNorm ((K * Q.entryAbs)ᵀ * (K * Q.entryAbs))
        ≤ frobNorm (K * Q.entryAbs)ᵀ * frobNorm (K * Q.entryAbs) := frobNorm_mul_le _ _
      _ = frobNorm (K * Q.entryAbs) ^ 2 := by rw [frobNorm_transpose, sq]
  have _ := hK
  calc compMajorantB Q X K
      = spectralNorm ((qxHX X).entryAbs * (Xᵀ.entryAbs ⊗ₖ Xᵀ.entryAbs)) *
          frobNorm (Qᵀ.entryAbs * Kᵀ * K * Q.entryAbs) := compMajorantB_def Q X K
    _ ≤ (compMajorantC X * spectralNorm X.entryAbs ^ 2) * frobNorm (K * Q.entryAbs) ^ 2 :=
        mul_le_mul h1 h2 (frobNorm_nonneg _) (mul_nonneg (compMajorantC_nonneg X) (sq_nonneg _))
    _ = compMajorantC X * (spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs)) ^ 2 := by ring

/-- Equation `(2.55)`: under
`compMajorantC X * (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) < 1 / 4`
with `0 ≤ ε` and `0 ≤ K i j`, we have `0 ≤ 2 * compMajorantB Q X K * ε` and
`2 * compMajorantB Q X K * ε ≤ spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs)`. -/
theorem two_mul_compMajorantB_mul_eps_le {m n : ℕ}
    (Q : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hK : ∀ i j, 0 ≤ K i j)
    (hcond : compMajorantC X *
      (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) < 1 / 4) :
    0 ≤ 2 * compMajorantB Q X K * ε ∧
      2 * compMajorantB Q X K * ε ≤
        spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs) := by
  let a := compMajorantA Q X K
  let b := compMajorantB Q X K
  let c := compMajorantC X
  let s := spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs)
  have ha : 0 ≤ a := compMajorantA_nonneg Q X K
  have hb : 0 ≤ b := compMajorantB_nonneg Q X K
  have hc : 0 ≤ c := compMajorantC_nonneg X
  have hs : 0 ≤ s := mul_nonneg (spectralNorm_nonneg _) (frobNorm_nonneg _)
  refine ⟨by positivity, ?_⟩
  have hb_le : b ≤ c * s ^ 2 := compMajorantB_le_compMajorantC_mul_sq Q X hK
  have hsq : (2 * b * ε) ^ 2 ≤ s ^ 2 := by
    have h4 : 4 * c * (a * ε + b * ε ^ 2) < 1 := by
      have : c * (a * ε + b * ε ^ 2) < 1 / 4 := hcond
      linarith
    have h1 : 4 * c * b * ε ^ 2 ≤ 1 := by
      have : 0 ≤ 4 * c * a * ε := by positivity
      linarith
    calc (2 * b * ε) ^ 2 = 4 * b * (b * ε ^ 2) := by ring
      _ ≤ 4 * (c * s ^ 2) * (b * ε ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_le zero_le_four)
            (mul_nonneg hb (sq_nonneg _))
      _ = (4 * c * b * ε ^ 2) * s ^ 2 := by ring
      _ ≤ 1 * s ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = s ^ 2 := one_mul _
  exact (sq_le_sq₀ (by positivity) hs).mp hsq

private lemma frobNorm_qxPsi_sub_le_comp {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (ΔA : Matrix (Fin m) (Fin n) ℝ)
    (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (qxPsi Q X ΔA Z₁ - qxPsi Q X ΔA Z₂) ≤
      spectralNorm (qxHX X) * (frobNorm Z₁ + frobNorm Z₂) * frobNorm (Z₁ - Z₂) := by
  rw [qxPsi_def, qxPsi_def, ← xvecRightInv_sub, frobNorm_xvecRightInv]
  have hvec_eq :
      (qxGX Q X *ᵥ ΔA.vec + qxHX X *ᵥ (ΔAᵀ * ΔA - Z₁ᵀ * Z₁).vec) -
        (qxGX Q X *ᵥ ΔA.vec + qxHX X *ᵥ (ΔAᵀ * ΔA - Z₂ᵀ * Z₂).vec) =
        qxHX X *ᵥ (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁).vec := by
    rw [add_sub_add_left_eq_sub, ← mulVec_sub, ← vec_sub]
    congr 2; abel
  rw [hvec_eq]
  have hsp : ‖WithLp.toLp 2 (qxHX X *ᵥ (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁).vec)‖ ≤
      spectralNorm (qxHX X) * frobNorm (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁) := by
    simpa only [frobNorm_vec_eq] using spectralNorm_mulVec_le (qxHX X) (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁).vec
  have hdiff : frobNorm (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁) ≤
      (frobNorm Z₁ + frobNorm Z₂) * frobNorm (Z₁ - Z₂) := by
    rw [add_comm (frobNorm Z₁) (frobNorm Z₂), frobNorm_sub_comm Z₁ Z₂]
    exact frobNorm_transpose_mul_self_sub_le Z₂ Z₁
  exact hsp.trans ((mul_le_mul_of_nonneg_left hdiff (spectralNorm_nonneg (qxHX X))).trans_eq
    (by ring))

/-- **Theorem 2.4 (`\label{thm2.4}`, equations `(2.51)`–`(2.54)`)**: under
`hQX : IsQXFactorization A Q X`, `hΔA : IsCentrosymmetric ΔA`,
`hcomp : IsComponentwisePerturbation A ΔA K ε`, and
`compMajorantC X * (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) < 1 / 4`, the
perturbed matrix `A + ΔA` admits a unique strict `QX` perturbation `dQX = (ΔQ, ΔX)` satisfying
the chained bounds `(2.52)`, `(2.53)`, and `(2.54)`. -/
theorem existsUnique_qx_perturbation_componentwise_modified {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hcomp : IsComponentwisePerturbation A ΔA K ε)
    (hcond : compMajorantC X *
      (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) < 1 / 4) :
    let b : ℝ := compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2
    let c : ℝ := compMajorantC X
    ∃! dQX : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
        frobNorm dQX.2 ≤ lyapunovRoot b c ∧
        lyapunovRoot b c ≤ 2 * compMajorantA Q X K * ε + 2 * compMajorantB Q X K * ε ^ 2 ∧
        2 * compMajorantA Q X K * ε + 2 * compMajorantB Q X K * ε ^ 2 ≤
          (spectralNorm X.entryAbs +
            2 * spectralNorm ((qxGX Q X).entryAbs *
              (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)))) *
            frobNorm (K * Q.entryAbs) * ε := by
  intro b c
  have hb_nn : 0 ≤ b := add_nonneg
    (mul_nonneg (compMajorantA_nonneg Q X K) hcomp.nonneg_eps)
    (mul_nonneg (compMajorantB_nonneg Q X K) (sq_nonneg _))
  have hc_ge : spectralNorm (qxHX X) ≤ c := spectralNorm_le_spectralNorm_entryAbs (qxHX X)
  obtain ⟨dQX, ⟨hdQX, h252, hlyap2⟩, huniq⟩ :=
    existsUnique_qxPsi_fixedPoint_of_majorant hQX hΔA hb_nn hc_ge hcond
      (fun Z _ ↦ frobNorm_qxPsi_le_of_isComponentwisePerturbation hQX hcomp Z)
      (fun Z₁ Z₂ _ _ ↦ (frobNorm_qxPsi_sub_le_comp Q X ΔA Z₁ Z₂).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc_ge
            (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)))
          (frobNorm_nonneg _)))
  have h253 : lyapunovRoot b c ≤ 2 * compMajorantA Q X K * ε + 2 * compMajorantB Q X K * ε ^ 2 := by
    calc lyapunovRoot b c ≤ 2 * b := hlyap2
      _ = 2 * compMajorantA Q X K * ε + 2 * compMajorantB Q X K * ε ^ 2 := by dsimp [b]; ring
  obtain ⟨_, h255⟩ := two_mul_compMajorantB_mul_eps_le Q X hcomp.nonneg_eps hcomp.entry_nonneg hcond
  have h254 : 2 * compMajorantA Q X K * ε + 2 * compMajorantB Q X K * ε ^ 2 ≤
      (spectralNorm X.entryAbs +
        2 * spectralNorm ((qxGX Q X).entryAbs *
          (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)))) *
        frobNorm (K * Q.entryAbs) * ε := by
    calc 2 * compMajorantA Q X K * ε + 2 * compMajorantB Q X K * ε ^ 2
        = (2 * compMajorantB Q X K * ε + 2 * compMajorantA Q X K) * ε := by ring
      _ ≤ (spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs) +
            2 * compMajorantA Q X K) * ε :=
          mul_le_mul_of_nonneg_right (by linarith) hcomp.nonneg_eps
      _ = (spectralNorm X.entryAbs +
            2 * spectralNorm ((qxGX Q X).entryAbs *
              (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)))) *
            frobNorm (K * Q.entryAbs) * ε := by
          dsimp [compMajorantA]; ring
  refine ⟨dQX, ⟨hdQX, h252, h253, h254⟩, fun dQX' ⟨hdQX', _, _, _⟩ ↦ ?_⟩
  obtain ⟨hQeq, hXeq⟩ := isQXFactorization_unique hdQX' hdQX
  exact Prod.ext (add_left_cancel hQeq) (add_left_cancel hXeq)

/-- **Remark `(2.56)`** (repaired with entrywise absolute values on `H_X` and `Xᵀ ⊗ I_m`):
`‖|H_X|‖_2 * (‖|X|‖_2 ‖K |Q|‖_F + 2 ‖|G_X| (|Xᵀ| ⊗ I_m)‖_2 ‖K |Q|‖_F) * ε < 1 / 2` implies
the quadratic condition `(2.51)` `compMajorantC X * (compMajorantA Q X K * ε +
  compMajorantB Q X K * ε ^ 2) < 1 / 4`. -/
theorem componentwise_modified_cond_of_simplified_cond {m n : ℕ}
    (Q : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hK : ∀ i j, 0 ≤ K i j)
    (hsimp : spectralNorm (qxHX X).entryAbs *
      (spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs) +
        2 * spectralNorm ((qxGX Q X).entryAbs *
          (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))) *
          frobNorm (K * Q.entryAbs)) * ε < 1 / 2) :
    compMajorantC X *
      (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) < 1 / 4 := by
  let a := compMajorantA Q X K
  let b := compMajorantB Q X K
  let c := compMajorantC X
  let s := spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs)
  have ha : 0 ≤ a := compMajorantA_nonneg Q X K
  have hc : 0 ≤ c := compMajorantC_nonneg X
  have hs : 0 ≤ s := mul_nonneg (spectralNorm_nonneg _) (frobNorm_nonneg _)
  have hb_le : b ≤ c * s ^ 2 := compMajorantB_le_compMajorantC_mul_sq Q X hK
  let x : ℝ := 2 * c * a * ε
  let y : ℝ := c * s * ε
  have hx : 0 ≤ x := by positivity
  have hy : 0 ≤ y := by positivity
  have hxy : x + y < 1 / 2 := by
    have heq : x + y = spectralNorm (qxHX X).entryAbs *
        (spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs) +
          2 * spectralNorm ((qxGX Q X).entryAbs *
            (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))) *
            frobNorm (K * Q.entryAbs)) * ε := by
      dsimp [x, y, a, c, s, compMajorantA, compMajorantC]
      ring
    linarith
  have h2y_lt_one : 2 * y < 1 := by linarith
  have h2y_sq_le : (2 * y) ^ 2 ≤ 2 * y := by nlinarith
  have h4 : 4 * (c * (a * ε + b * ε ^ 2)) ≤ 2 * x + (2 * y) ^ 2 := by
    have hb_term : 4 * c * b * ε ^ 2 ≤ 4 * c * (c * s ^ 2) * ε ^ 2 := by gcongr
    calc 4 * (c * (a * ε + b * ε ^ 2))
        = 4 * c * a * ε + 4 * c * b * ε ^ 2 := by ring
      _ ≤ 4 * c * a * ε + 4 * c * (c * s ^ 2) * ε ^ 2 := add_le_add_right hb_term (4 * c * a * ε)
      _ = 2 * x + (2 * y) ^ 2 := by dsimp [x, y]; ring
  linarith

/-- **Remark `(2.57)`**: explicit first-order perturbation bound with quadratic remainder
`frobNorm ΔX ≤ compMajorantA Q X K * ε + C_rem * ε ^ 2` deduced from `(2.52)` under `(2.51)`. -/
theorem frobNorm_deltaX_le_first_order_of_componentwise_modified {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hcomp : IsComponentwisePerturbation A ΔA K ε)
    (hcond : compMajorantC X *
      (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) < 1 / 4) :
    ∃! dQX : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
        frobNorm dQX.2 ≤
          compMajorantA Q X K * ε +
            (compMajorantB Q X K +
              4 * compMajorantC X *
                (compMajorantA Q X K + compMajorantB Q X K * ε) ^ 2) * ε ^ 2 := by
  let a := compMajorantA Q X K
  let b := compMajorantB Q X K
  let c := compMajorantC X
  let v := a * ε + b * ε ^ 2
  have ha : 0 ≤ a := compMajorantA_nonneg Q X K
  have hb : 0 ≤ b := compMajorantB_nonneg Q X K
  have hc : 0 ≤ c := compMajorantC_nonneg X
  have hv : 0 ≤ v := add_nonneg (mul_nonneg ha hcomp.nonneg_eps) (mul_nonneg hb (sq_nonneg _))
  obtain ⟨dQX, ⟨hdQX, h252, h253, h254⟩, huniq⟩ :=
    existsUnique_qx_perturbation_componentwise_modified hQX hΔA hcomp hcond
  have hlyap_first : lyapunovRoot v c ≤ v + 4 * c * v ^ 2 := by
    rw [lyapunovRoot_def]
    have h4cv : 4 * c * v < 1 := by
      have : c * v < 1 / 4 := hcond
      linarith
    let s := Real.sqrt (1 - 4 * c * v)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = 1 - 4 * c * v := Real.sq_sqrt (by linarith)
    have hs_le_one : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    have hden_ge : 1 ≤ 1 + s := by linarith
    have hden_pos : 0 < 1 + s := by linarith
    have h1_sub_s : 1 - s ≤ 4 * c * v := by
      have hprod : (1 - s) * (1 + s) = 4 * c * v := by nlinarith
      nlinarith
    rw [div_le_iff₀ hden_pos]
    calc 2 * v = v + v * (1 - s) + v * s := by ring
      _ ≤ v + v * (4 * c * v) + v * s := by nlinarith
      _ ≤ v + v * (4 * c * v) + (v + 4 * c * v ^ 2) * s := by
          nlinarith [mul_nonneg (mul_nonneg zero_le_four hc) (sq_nonneg v)]
      _ = (v + 4 * c * v ^ 2) * (1 + s) := by ring
  have hv_expand : v + 4 * c * v ^ 2 =
      a * ε + (b + 4 * c * (a + b * ε) ^ 2) * ε ^ 2 := by
    dsimp [v]; ring
  refine ⟨dQX, ⟨hdQX, h252.trans (hlyap_first.trans_eq hv_expand)⟩,
    fun dQX' ⟨hdQX', _⟩ ↦ huniq dQX' ⟨hdQX', by
      obtain ⟨_, hXeq⟩ := isQXFactorization_unique hdQX' hdQX
      rw [add_left_cancel hXeq]; exact h252, h253, h254⟩⟩

/-- **Remark `(2.58)`–`(2.59)`**: for all rectangular and square dimensions `m ≥ n`, under
`skeelCond X * frobNorm (K * Q.entryAbs) * ε ≤ Real.sqrt (3 / 2) - 1` (`(2.59)`), the perturbed
factor `ΔX` satisfies `(2.58)`. -/
theorem existsUnique_qx_perturbation_componentwise_refined {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ}
    (hQX : IsQXFactorization A Q X) (hΔA : IsCentrosymmetric ΔA)
    (hcomp : IsComponentwisePerturbation A ΔA K ε)
    (hcond : skeelCond X * frobNorm (K * Q.entryAbs) * ε ≤ Real.sqrt (3 / 2) - 1) :
    ∃! dQX : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
        frobNorm dQX.2 ≤
          (Real.sqrt 6 + Real.sqrt 3) *
            (⨅ D : CentroPosDiag n,
              Real.sqrt (1 + D.centroDiagSpread ^ 2) *
                spectralNorm (D.toMatrix⁻¹ * X) *
                spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix)) *
            frobNorm (K * Q.entryAbs) * ε := by
  have hcond' : frobNorm (K * Q.entryAbs) * skeelCond X * ε ≤ Real.sqrt (3 / 2) - 1 := by
    linarith [show frobNorm (K * Q.entryAbs) * skeelCond X * ε =
      skeelCond X * frobNorm (K * Q.entryAbs) * ε by ring]
  obtain ⟨dQX, ⟨hdQX, hX_bound, _⟩, huniq⟩ :=
    existsUnique_qx_perturbation_componentwise hQX hΔA hcomp hcond'
  have hinf_eq :
      (⨅ D : CentroPosDiag n,
        Real.sqrt (1 + D.centroDiagSpread ^ 2) *
          spectralNorm (D.toMatrix⁻¹ * X) *
          spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix)) =
      (⨅ D : CentroPosDiag n,
        Real.sqrt (1 + D.centroDiagSpread ^ 2) *
          spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix) *
          spectralNorm (D.toMatrix⁻¹ * X)) := by
    refine iInf_congr fun D ↦ by ring
  have hX_bound' : frobNorm dQX.2 ≤
      (Real.sqrt 6 + Real.sqrt 3) *
        (⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) *
            spectralNorm (D.toMatrix⁻¹ * X) *
            spectralNorm (X.entryAbs * X⁻¹.entryAbs * D.toMatrix)) *
        frobNorm (K * Q.entryAbs) * ε := by
    rw [hinf_eq, add_comm (Real.sqrt 6) (Real.sqrt 3)]
    exact hX_bound
  refine ⟨dQX, ⟨hdQX, hX_bound'⟩, fun dQX' ⟨hdQX', _⟩ ↦ ?_⟩
  obtain ⟨hQeq, hXeq⟩ := isQXFactorization_unique hdQX' hdQX
  exact Prod.ext (add_left_cancel hQeq) (add_left_cancel hXeq)

end Theorem24AndRemarks

/-! ### 4. Genuine source discrepancy counterexamples (`arXiv:2502.04698v1` Section 2.3) -/

section SourceErrata

private lemma isPosConeDiag_smul_one_fin4 {c : ℝ} (hc : 0 < c) :
    HasPosConeDiag (c • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
  rw [hasPosConeDiag_def]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · fin_cases i <;> simp [Fin.rev] at hi
    all_goals simp [hc]
  · fin_cases i <;> simp [Fin.rev] at hi

/-- **Erratum 1 (Theorem 2.3, equation `(2.39)`)**: the hypotheses of Theorem 2.1
(`spectralNorm (ΔA * A.pinv) < 1`) together with `(2.38)` (`IsComponentwisePerturbation A ΔA K ε`)
do **not** imply `(2.39)`
`frobNorm (Qᵀ.entryAbs * K * X⁻¹.entryAbs) * skeelCond X * ε < 1 / (√6 + 2)`.
On `Fin 4` with `A = (1 / 1000 : ℝ) • 1`, `Q = 1`, `X = (1 / 1000 : ℝ) • 1`, `K = 1`,
`ε = 1 / 10`, and `ΔA = ε • A`, Theorem 2.1 and `(2.38)` hold while the LHS of `(2.39)` is
`200 > 1 / (√6 + 2)`. -/
theorem erratum_thm23_cond239_counterexample :
    let Q : Matrix (Fin 4) (Fin 4) ℝ := 1
    let X : Matrix (Fin 4) (Fin 4) ℝ := (1 / 1000 : ℝ) • 1
    let A : Matrix (Fin 4) (Fin 4) ℝ := Q * X
    let K : Matrix (Fin 4) (Fin 4) ℝ := 1
    let ε : ℝ := 1 / 10
    let ΔA : Matrix (Fin 4) (Fin 4) ℝ := ε • A
    IsQXFactorization A Q X ∧
      IsCentrosymmetric ΔA ∧
      spectralNorm (ΔA * A.pinv) < 1 ∧
      IsComponentwisePerturbation A ΔA K ε ∧
      1 / (Real.sqrt 6 + 2) <
        frobNorm (Qᵀ.entryAbs * K * X⁻¹.entryAbs) * skeelCond X * ε := by
  intro Q X A K ε ΔA
  have hQX : IsQXFactorization A Q X :=
    (isQXFactorization_def A Q X).mpr
      ⟨isPerplecticCols_one, isXMatrix_one.smul _, isPosConeDiag_smul_one_fin4 (by norm_num), rfl⟩
  have hΔAC : IsCentrosymmetric ΔA := hQX.isCentrosymmetric.smul ε
  have hXinv : X⁻¹ = (1000 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp [X]; rw [smul_mul_smul, Matrix.one_mul]; norm_num
  have hApinv : A.pinv = (1000 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [hQX.pinv_eq, hXinv]
    dsimp [Q]; rw [transpose_one, Matrix.mul_one]
  have hpert : spectralNorm (ΔA * A.pinv) < 1 := by
    have hprod : ΔA * A.pinv = (1 / 10 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      dsimp [ΔA, A, Q, X, ε]
      rw [hApinv, Matrix.one_mul, smul_smul, smul_mul_smul, Matrix.one_mul]
      norm_num
    rw [hprod, spectralNorm_smul, spectralNorm_one]
    norm_num
  have hcomp : IsComponentwisePerturbation A ΔA K ε := by
    rw [isComponentwisePerturbation_def]
    refine ⟨by norm_num, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · by_cases h : i = j <;> simp [K, h]
    · have hA_abs : A.entryAbs = A := by
        dsimp [A, Q, X]
        rw [Matrix.one_mul]
        ext r c; by_cases h : r = c <;> simp [h]
      have hΔA_abs : ΔA.entryAbs = ΔA := by
        dsimp [ΔA, A, Q, X, ε]
        rw [Matrix.one_mul, smul_smul]
        ext r c; by_cases h : r = c <;> simp [h]
      rw [hΔA_abs, hA_abs]
      dsimp [ΔA, K]; rw [Matrix.one_mul]
  have hviol : 1 / (Real.sqrt 6 + 2) <
      frobNorm (Qᵀ.entryAbs * K * X⁻¹.entryAbs) * skeelCond X * ε := by
    have hX_abs : X.entryAbs = X := by
      dsimp [X]; ext r c; by_cases h : r = c <;> simp [h]
    have hXinv_abs : X⁻¹.entryAbs = (1000 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      rw [hXinv]; ext r c; by_cases h : r = c <;> simp [h]
    have hskeel : skeelCond X = 1 := by
      rw [skeelCond_def, hX_abs, hXinv_abs]
      dsimp [X]; rw [smul_mul_smul, Matrix.one_mul]
      norm_num
    have hfrob : frobNorm (Qᵀ.entryAbs * K * X⁻¹.entryAbs) = 2000 := by
      dsimp [Q, K]
      rw [transpose_one, entryAbs_one, Matrix.one_mul, Matrix.one_mul, hXinv_abs, frobNorm_smul,
        frobNorm_one]
      have h4 : Real.sqrt (Fintype.card (Fin 4) : ℝ) = 2 := by
        simp only [Fintype.card_fin, Nat.cast_ofNat]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [h4]; norm_num
    rw [hfrob, hskeel]
    have hpos : 0 < Real.sqrt 6 + 2 := by positivity
    rw [div_lt_iff₀ hpos]
    have : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg _
    dsimp [ε]; linarith
  exact ⟨hQX, hΔAC, hpert, hcomp, hviol⟩

/-- **Erratum 2 (Theorem 2.3, equation `(2.40)`)**: the stated bound `(2.40)` omits the factor
`‖D_n⁻¹ X‖_2` inside the infimum over `D_n ∈ 𝔻_n`. Taking `A = Q = X = K = 1` on `Fin 4` and
`ΔA = (1 / 100 : ℝ) • 1`, the infimum over `D_n = c • 1` (`c → 0⁺`) in `(2.40)` equals `0`,
whereas the unique perturbed `X`-factor satisfies `frobNorm ΔX = 1 / 50 > 0`. -/
theorem erratum_thm23_bound240_counterexample :
    let Q : Matrix (Fin 4) (Fin 4) ℝ := 1
    let X : Matrix (Fin 4) (Fin 4) ℝ := 1
    let A : Matrix (Fin 4) (Fin 4) ℝ := Q * X
    let K : Matrix (Fin 4) (Fin 4) ℝ := 1
    let ε : ℝ := 1 / 100
    let ΔA : Matrix (Fin 4) (Fin 4) ℝ := ε • 1
    IsQXFactorization A Q X ∧
      IsCentrosymmetric ΔA ∧
      IsComponentwisePerturbation A ΔA K ε ∧
      frobNorm (Qᵀ.entryAbs * K * X⁻¹.entryAbs) * skeelCond X * ε < 1 / (Real.sqrt 6 + 2) ∧
      ∃ dQX : Matrix (Fin 4) (Fin 4) ℝ × Matrix (Fin 4) (Fin 4) ℝ,
        IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
          (⨅ D : CentroPosDiag 4,
            spectralNorm (X.entryAbs * X⁻¹ * D.toMatrix) *
              (Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) *
                  frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) +
                (Real.sqrt 3 - Real.sqrt 2) *
                  frobNorm (Qᵀ.entryAbs * K * Q.entryAbs)) * ε /
              (Real.sqrt 2 - 1)) < frobNorm dQX.2 := by
  intro Q X A K ε ΔA
  have hQX : IsQXFactorization A Q X :=
    (isQXFactorization_def A Q X).mpr
      ⟨isPerplecticCols_one, isXMatrix_one,
       by simpa only [one_smul] using isPosConeDiag_smul_one_fin4 zero_lt_one, rfl⟩
  have hΔAC : IsCentrosymmetric ΔA := isCentrosymmetric_one.smul ε
  have hcomp : IsComponentwisePerturbation A ΔA K ε := by
    rw [isComponentwisePerturbation_def]
    refine ⟨by norm_num, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · by_cases h : i = j <;> simp [K, h]
    · have hA_abs : A.entryAbs = 1 := by
        dsimp [A, Q, X]; rw [Matrix.one_mul, entryAbs_one]
      have hΔA_abs : ΔA.entryAbs = ΔA := by
        dsimp [ΔA, ε]; ext r c; by_cases h : r = c <;> simp [h]
      rw [hΔA_abs, hA_abs]
      dsimp [ΔA, K]; rw [Matrix.one_mul]
  have h4 : Real.sqrt (Fintype.card (Fin 4) : ℝ) = 2 := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hcond239 : frobNorm (Qᵀ.entryAbs * K * X⁻¹.entryAbs) * skeelCond X * ε <
      1 / (Real.sqrt 6 + 2) := by
    have hskeel : skeelCond X = 1 := by
      rw [skeelCond_def]; dsimp [X]; rw [inv_one, entryAbs_one, Matrix.mul_one, spectralNorm_one]
    have hfrob : frobNorm (Qᵀ.entryAbs * K * X⁻¹.entryAbs) = 2 := by
      dsimp [Q, K, X]
      rw [transpose_one, inv_one, entryAbs_one, Matrix.one_mul, Matrix.one_mul, frobNorm_one, h4]
    rw [hfrob, hskeel]
    have hpos : 0 < Real.sqrt 6 + 2 := by positivity
    rw [lt_div_iff₀ hpos]
    have h6 : Real.sqrt 6 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    dsimp [ε]; linarith
  let dQX : Matrix (Fin 4) (Fin 4) ℝ × Matrix (Fin 4) (Fin 4) ℝ := (0, (1 / 100 : ℝ) • 1)
  have hdQX : IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) := by
    have hX_new : X + dQX.2 = (101 / 100 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [X, dQX]
    have hA_new : A + ΔA = (Q + dQX.1) * (X + dQX.2) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, ΔA, Q, X, dQX, ε, Matrix.mul_apply, Fin.sum_univ_four]
    refine (isQXFactorization_def (A + ΔA) (Q + dQX.1) (X + dQX.2)).mpr ?_
    rw [add_zero, hX_new]
    exact ⟨isPerplecticCols_one, isXMatrix_one.smul _,
      isPosConeDiag_smul_one_fin4 (by norm_num), hA_new.trans (by rw [add_zero, hX_new])⟩
  have hdX_norm : frobNorm dQX.2 = 1 / 50 := by
    dsimp [dQX]; rw [frobNorm_smul, frobNorm_one, h4]; norm_num
  have hden_pos : 0 < Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    linarith
  let g : CentroPosDiag 4 → ℝ := fun D ↦
    spectralNorm (X.entryAbs * X⁻¹ * D.toMatrix) *
      (Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) *
          frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) +
        (Real.sqrt 3 - Real.sqrt 2) *
          frobNorm (Qᵀ.entryAbs * K * Q.entryAbs)) * ε /
      (Real.sqrt 2 - 1)
  have h21 : 0 < Real.sqrt 2 - 1 := by
    have : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have h32 : 0 ≤ Real.sqrt 3 - Real.sqrt 2 := by
    have : Real.sqrt 2 ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hg_nn : ∀ D : CentroPosDiag 4, 0 ≤ g D := by
    intro D
    dsimp [g, ε]
    have hsp := spectralNorm_nonneg (X.entryAbs * X⁻¹ * D.toMatrix)
    have hfr := frobNorm_nonneg (Qᵀ.entryAbs * K * Q.entryAbs)
    have hsr := Real.sqrt_nonneg (2 + 2 * D.centroDiagSpread ^ 2)
    have hnum : 0 ≤ Real.sqrt (2 + 2 * D.centroDiagSpread ^ 2) *
        frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) +
        (Real.sqrt 3 - Real.sqrt 2) * frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) := by
      nlinarith
    exact div_nonneg (mul_nonneg (mul_nonneg hsp hnum) (by norm_num)) h21.le
  have hinf_eq_zero : (⨅ D : CentroPosDiag 4, g D) = 0 := by
    refine le_antisymm ?_ (le_ciInf hg_nn)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    let M : ℝ := (2 * 2 + (Real.sqrt 3 - Real.sqrt 2) * 2) * ε / (Real.sqrt 2 - 1)
    have hM_nn : 0 ≤ M := by
      dsimp [M, ε]
      have hnum : 0 ≤ (2 * 2 + (Real.sqrt 3 - Real.sqrt 2) * 2) * (1 / 100 : ℝ) := by linarith
      exact div_nonneg hnum h21.le
    let c : ℝ := δ / (M + 1)
    have hc_pos : 0 < c := div_pos hδ (by linarith)
    let Dc : CentroPosDiag 4 := ⟨fun _ ↦ c, fun _ ↦ hc_pos, fun _ ↦ rfl⟩
    have hDc_mat : Dc.toMatrix = c • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j; by_cases h : i = j <;> simp [Dc, CentroPosDiag.toMatrix_apply, h]
    have hDc_spr : Dc.centroDiagSpread ≤ 1 := by
      rw [CentroPosDiag.centroDiagSpread_def]
      refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
      rintro r (rfl | ⟨i, j, _, rfl⟩)
      · exact zero_le_one
      · dsimp [Dc]; rw [div_self hc_pos.ne']
    have hDc_val : g Dc ≤ M * c := by
      dsimp [g, M]
      have hspec : spectralNorm (X.entryAbs * X⁻¹ * Dc.toMatrix) = c := by
        dsimp [X]
        rw [inv_one, entryAbs_one, Matrix.one_mul, Matrix.one_mul, hDc_mat, spectralNorm_smul,
          spectralNorm_one, abs_of_pos hc_pos, mul_one]
      have hfrob : frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) = 2 := by
        dsimp [Q, K]
        rw [transpose_one, entryAbs_one, Matrix.one_mul, Matrix.one_mul, frobNorm_one, h4]
      have hsqrt_le : Real.sqrt (2 + 2 * Dc.centroDiagSpread ^ 2) ≤ 2 := by
        refine Real.sqrt_le_iff.mpr ⟨zero_le_two, ?_⟩
        nlinarith [Dc.centroDiagSpread_nonneg]
      rw [hspec, hfrob]
      have h32 : 0 ≤ Real.sqrt 3 - Real.sqrt 2 := by
        have : Real.sqrt 2 ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
        linarith
      have hnum : c * (Real.sqrt (2 + 2 * Dc.centroDiagSpread ^ 2) * 2 +
          (Real.sqrt 3 - Real.sqrt 2) * 2) * ε ≤
          ((2 * 2 + (Real.sqrt 3 - Real.sqrt 2) * 2) * ε) * c := by
        have hbr : Real.sqrt (2 + 2 * Dc.centroDiagSpread ^ 2) * 2 +
            (Real.sqrt 3 - Real.sqrt 2) * 2 ≤
            2 * 2 + (Real.sqrt 3 - Real.sqrt 2) * 2 := by linarith
        calc c * (Real.sqrt (2 + 2 * Dc.centroDiagSpread ^ 2) * 2 +
                (Real.sqrt 3 - Real.sqrt 2) * 2) * ε
            = (Real.sqrt (2 + 2 * Dc.centroDiagSpread ^ 2) * 2 +
                (Real.sqrt 3 - Real.sqrt 2) * 2) * (c * ε) := by ring
          _ ≤ (2 * 2 + (Real.sqrt 3 - Real.sqrt 2) * 2) * (c * ε) :=
              mul_le_mul_of_nonneg_right hbr (by positivity)
          _ = ((2 * 2 + (Real.sqrt 3 - Real.sqrt 2) * 2) * ε) * c := by ring
      calc c * (Real.sqrt (2 + 2 * Dc.centroDiagSpread ^ 2) * 2 +
              (Real.sqrt 3 - Real.sqrt 2) * 2) * ε / (Real.sqrt 2 - 1)
          ≤ ((2 * 2 + (Real.sqrt 3 - Real.sqrt 2) * 2) * ε) * c / (Real.sqrt 2 - 1) :=
            (div_le_div_iff_of_pos_right hden_pos).mpr hnum
        _ = (2 * 2 + (Real.sqrt 3 - Real.sqrt 2) * 2) * ε / (Real.sqrt 2 - 1) * c := by ring
    have hMc_le : M * c ≤ δ := by
      dsimp [c]
      have h1 : M * (δ / (M + 1)) = (M / (M + 1)) * δ := by ring
      rw [h1]
      exact mul_le_of_le_one_left hδ.le ((div_le_one (by linarith)).mpr (by linarith))
    exact (ciInf_le ⟨0, fun _ ⟨D, hD⟩ ↦ hD ▸ hg_nn D⟩ Dc).trans (hDc_val.trans hMc_le)
  refine ⟨hQX, hΔAC, hcomp, hcond239, dQX, hdQX, ?_⟩
  change (⨅ D : CentroPosDiag 4, g D) < frobNorm dQX.2
  rw [hinf_eq_zero, hdX_norm]
  norm_num

/-- **Erratum 3 (Theorem 2.3, rectangular `(2.41)`–`(2.42)`)**: when `m > n` (`m = 4, n = 2`),
taking `Q = [e_0, e_3] ∈ ℝ^{4 × 2}`, `X = I_2`, `A = Q * X`, `K` supported in rows `{1, 2}`
(`K 1 0 = 1`, `K 2 3 = 1`), `ε = 1 / 10`, and `ΔA = ε • (K * A)` gives
`Qᵀ.entryAbs * K * Q.entryAbs = 0`, so the stated right-hand sides of `(2.41)` and `(2.42)`
vanish, while the unique perturbed factors satisfy `frobNorm ΔX > 0` and `frobNorm ΔQ > 0`. -/
theorem erratum_thm23_rect_bound241_242_counterexample :
    let Q : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of ![![1, 0], ![0, 0], ![0, 0], ![0, 1]]
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 4) (Fin 2) ℝ := Q * X
    let K : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]]
    let ε : ℝ := 1 / 10
    let ΔA : Matrix (Fin 4) (Fin 2) ℝ := ε • (K * A)
    IsQXFactorization A Q X ∧
      IsCentrosymmetric ΔA ∧
      IsComponentwisePerturbation A ΔA K ε ∧
      frobNorm (K * Q.entryAbs) * skeelCond X * ε < 1 / (Real.sqrt 6 + 2) ∧
      frobNorm (Qᵀ.entryAbs * K * Q.entryAbs) = 0 ∧
      ∃ dQX : Matrix (Fin 4) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ,
        IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
          0 < frobNorm dQX.2 ∧ 0 < frobNorm dQX.1 := by
  intro Q X A K ε ΔA
  have hQC : IsCentrosymmetric Q := by
    rw [isCentrosymmetric_iff_apply]; intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Fin.rev]
  have hQO : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_four]
  have hQX : IsQXFactorization A Q X := by
    refine (isQXFactorization_def A Q X).mpr
      ⟨isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mpr ⟨hQC, hQO⟩,
       isXMatrix_one, (hasPosConeDiag_def X).mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, rfl⟩
    · fin_cases i
      · norm_num [X, Fin.rev]
      · simp [Fin.rev] at hi
    · fin_cases i <;> simp [Fin.rev] at hi
  have hΔAC : IsCentrosymmetric ΔA := by
    rw [isCentrosymmetric_iff_apply]; intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ΔA, A, Q, X, K, ε, Fin.rev, Matrix.mul_apply, Fin.sum_univ_four]
  have hcomp : IsComponentwisePerturbation A ΔA K ε := by
    rw [isComponentwisePerturbation_def]
    refine ⟨by norm_num, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [K]
    · fin_cases i <;> fin_cases j <;>
        norm_num [ΔA, A, Q, X, K, ε, Matrix.mul_apply, Fin.sum_univ_four]
  have hQKtQ : Qᵀ.entryAbs * K * Q.entryAbs = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, K, Matrix.mul_apply, Fin.sum_univ_four]
  have hcond239 : frobNorm (K * Q.entryAbs) * skeelCond X * ε <
      1 / (Real.sqrt 6 + 2) := by
    have hskeel : skeelCond X = 1 := by
      rw [skeelCond_def]; dsimp [X]; rw [inv_one, entryAbs_one, Matrix.mul_one, spectralNorm_one]
    have hKQ_frob : frobNorm (K * Q.entryAbs) = Real.sqrt 2 := by
      refine (sq_eq_sq₀ (frobNorm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [frobNorm_sq_eq_sum, Real.sq_sqrt zero_le_two, Fin.sum_univ_four, Fin.sum_univ_two]
      norm_num [Q, K, Matrix.mul_apply, Fin.sum_univ_four]
    rw [hKQ_frob, hskeel]
    have hpos : 0 < Real.sqrt 6 + 2 := by positivity
    rw [lt_div_iff₀ hpos]
    have h2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h6 : Real.sqrt 6 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    dsimp [ε]; nlinarith
  let s : ℝ := Real.sqrt 101 / 10
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_sq : s ^ 2 = 101 / 100 := by
    dsimp [s]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let Q' : Matrix (Fin 4) (Fin 2) ℝ := s⁻¹ • (A + ΔA)
  let X' : Matrix (Fin 2) (Fin 2) ℝ := s • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hQ'C : IsCentrosymmetric Q' := (hQX.isCentrosymmetric.add hΔAC).smul s⁻¹
  have hQ'O : Q'ᵀ * Q' = 1 := by
    ext i j
    dsimp [Q']
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, inv_pow, hs_sq]
    fin_cases i <;> fin_cases j <;>
      norm_num [A, ΔA, Q, X, K, ε, Matrix.mul_apply, Fin.sum_univ_four]
  have hQX' : IsQXFactorization (A + ΔA) Q' X' := by
    refine (isQXFactorization_def (A + ΔA) Q' X').mpr
      ⟨isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mpr ⟨hQ'C, hQ'O⟩,
       isXMatrix_one.smul s, (hasPosConeDiag_def X').mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
    · fin_cases i
      · simp [X', Fin.rev, hs_pos]
      · simp [Fin.rev] at hi
    · fin_cases i <;> simp [Fin.rev] at hi
    · dsimp [Q', X']
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul,
        Matrix.mul_one]
  let dQX : Matrix (Fin 4) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ := (Q' - Q, X' - X)
  have hdQX : IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) := by
    simpa only [dQX, add_sub_cancel] using hQX'
  have hdX_pos : 0 < frobNorm dQX.2 := by
    refine lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm (frobNorm_eq_zero_iff.not.mpr fun h0 ↦ ?_))
    have h00 : dQX.2 0 0 = 0 := by rw [h0]; rfl
    dsimp [dQX, X', X] at h00
    simp only [Matrix.one_apply, ↓reduceIte, mul_one] at h00
    have hs1 : s = 1 := sub_eq_zero.mp h00
    have hs1_sq : s ^ 2 = 1 := by rw [hs1]; norm_num
    linarith
  have hdQ_pos : 0 < frobNorm dQX.1 := by
    refine lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm (frobNorm_eq_zero_iff.not.mpr fun h0 ↦ ?_))
    have h10 : dQX.1 1 0 = 0 := by rw [h0]; rfl
    dsimp [dQX, Q', A, ΔA, Q, X, K, ε] at h10
    norm_num [Matrix.mul_apply, Fin.sum_univ_four] at h10
    exact hs_pos.ne' h10
  exact ⟨hQX, hΔAC, hcomp, hcond239, by rw [hQKtQ, frobNorm_zero], dQX, hdQX, hdX_pos, hdQ_pos⟩

/-- **Erratum 4 (Remark `(2.56)`)**: omitting the entrywise absolute values on `H_X` and `Xᵀ ⊗ I_m`
in `(2.56)` invalidates the implication `(2.56) → (2.51)`. On `Fin 2` with `Q = 1`,
`X = !![1, -99/100; -99/100, 1]`, `K = 1`, and `ε = 1 / 6000`, the un-absoluted left-hand side of
`(2.56)` is strictly less than `1 / 2`, whereas the left-hand side of `(2.51)` is strictly
greater than `1 / 4`. -/
theorem erratum_remark256_unabs_counterexample :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -(99 / 100)], ![-(99 / 100), 1]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Q * X
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ε : ℝ := 1 / 6000
    IsQXFactorization A Q X ∧
      spectralNorm (qxHX X) *
        (spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs) +
          2 * spectralNorm (qxGX Q X * (Xᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
            frobNorm (K * Q.entryAbs)) * ε < 1 / 2 ∧
      1 / 4 < compMajorantC X *
        (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) := by
  intro Q X A K ε
  have hXC : IsCentrosymmetric X := by
    rw [isCentrosymmetric_iff_apply]; intro i j
    fin_cases i <;> fin_cases j <;> norm_num [X, Fin.rev]
  have hXD : IsDoubleCone X :=
    (isDoubleCone_def X).mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [coneDepth_def, Fin.rev] at hij
  have hXpos : HasPosConeDiag X :=
    (hasPosConeDiag_def X).mpr
      ⟨fun i hi ↦ by
        fin_cases i
        · norm_num [X, Fin.rev]
        · simp [Fin.rev] at hi,
       fun i hi ↦ by fin_cases i <;> simp [Fin.rev] at hi⟩
  have hQX : IsQXFactorization A Q X :=
    (isQXFactorization_def A Q X).mpr
      ⟨isPerplecticCols_one, (isXMatrix_def X).mpr ⟨hXC, hXD⟩, hXpos, rfl⟩
  have hXinv : X⁻¹ =
      Matrix.of ![![(10000 / 199 : ℝ), 9900 / 199], ![9900 / 199, 10000 / 199]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X, Matrix.mul_apply, Fin.sum_univ_two]
  have hKQ_frob : frobNorm (K * Q.entryAbs) = Real.sqrt 2 := by
    dsimp [K, Q]
    rw [entryAbs_one, Matrix.one_mul, frobNorm_one]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hXabs_spec : spectralNorm X.entryAbs ≤ 2 := by
    rw [spectralNorm_le_iff (by norm_num)]
    intro x
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, mulVec, dotProduct, entryAbs_apply, X,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    have hsq : 0 ≤ (99 / 50 : ℝ) * (x 0 - x 1) ^ 2 + (399 / 10000 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
      positivity
    have hid : (2 : ℝ) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) =
        (x 0 + 99 / 100 * x 1) ^ 2 + (99 / 100 * x 0 + x 1) ^ 2 +
          (99 / 50 * (x 0 - x 1) ^ 2 + 399 / 10000 * (x 0 ^ 2 + x 1 ^ 2)) := by
      ring
    linarith
  have hcone2 : ∀ ij : Fin 2 × Fin 2, coneDepth ij.2 ≤ coneDepth ij.1 := by
    intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [coneDepth_def]
  let e : DoubleConeIdx 2 ≃ Fin 2 × Fin 2 := Equiv.subtypeUnivEquiv hcone2
  have hHX_spec : spectralNorm (qxHX X) ≤ 80 := by
    refine (spectralNorm_le_frobNorm _).trans ?_
    refine (sq_le_sq₀ (frobNorm_nonneg _) (by norm_num)).mp ?_
    rw [frobNorm_sq_eq_sum,
      Fintype.sum_equiv e (fun x ↦ ∑ j, qxHX X x j ^ 2)
        (fun c ↦ ∑ j, qxHX X (e.symm c) j ^ 2) (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, Equiv.subtypeUnivEquiv_symm_apply,
      qxHX_def, Matrix.mul_apply, xvecMatrix_apply, upxMatrix_apply, kronecker_apply,
      Matrix.one_apply, transpose_apply, coneDepth_def, Fin.rev]
    rw [hXinv]
    norm_num [X]
  have hGX_unabs_spec :
      spectralNorm (qxGX Q X * (Xᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) ≤ 10 := by
    refine (spectralNorm_le_frobNorm _).trans ?_
    refine (sq_le_sq₀ (frobNorm_nonneg _) (by norm_num)).mp ?_
    rw [frobNorm_sq_eq_sum,
      Fintype.sum_equiv e
        (fun x ↦ ∑ j, (qxGX Q X * (Xᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) x j ^ 2)
        (fun c ↦ ∑ j, (qxGX Q X * (Xᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) (e.symm c) j ^ 2)
        (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, Equiv.subtypeUnivEquiv_symm_apply,
      qxGX_def, Matrix.mul_kroneckerComm, Matrix.mul_apply, xvecMatrix_apply, upxMatrix_apply,
      kronecker_apply, Matrix.one_apply, transpose_apply, coneDepth_def, Fin.rev]
    rw [hXinv]
    norm_num [Q, X]
  have hunabs_lt : spectralNorm (qxHX X) *
      (spectralNorm X.entryAbs * frobNorm (K * Q.entryAbs) +
        2 * spectralNorm (qxGX Q X * (Xᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
          frobNorm (K * Q.entryAbs)) * ε < 1 / 2 := by
    rw [hKQ_frob]
    have h1 : spectralNorm (qxHX X) *
        (spectralNorm X.entryAbs * Real.sqrt 2 +
          2 * spectralNorm (qxGX Q X * (Xᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
            Real.sqrt 2) * ε ≤
        80 * (2 * Real.sqrt 2 + 2 * 10 * Real.sqrt 2) * (1 / 6000) := by
      have hmid_nn : 0 ≤ spectralNorm X.entryAbs * Real.sqrt 2 +
          2 * spectralNorm (qxGX Q X * (Xᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
            Real.sqrt 2 :=
        add_nonneg (mul_nonneg (spectralNorm_nonneg _) (Real.sqrt_nonneg _))
          (mul_nonneg (mul_nonneg zero_le_two (spectralNorm_nonneg _)) (Real.sqrt_nonneg _))
      have hmid : spectralNorm X.entryAbs * Real.sqrt 2 +
          2 * spectralNorm (qxGX Q X * (Xᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
            Real.sqrt 2 ≤ 2 * Real.sqrt 2 + 2 * 10 * Real.sqrt 2 := by
        have hsr := Real.sqrt_nonneg 2
        gcongr
      have hprod : spectralNorm (qxHX X) *
          (spectralNorm X.entryAbs * Real.sqrt 2 +
            2 * spectralNorm (qxGX Q X * (Xᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
              Real.sqrt 2) ≤
          80 * (2 * Real.sqrt 2 + 2 * 10 * Real.sqrt 2) :=
        mul_le_mul hHX_spec hmid hmid_nn (by norm_num)
      dsimp [ε]
      exact mul_le_mul_of_nonneg_right hprod (by norm_num)
    have h2 : 80 * (2 * Real.sqrt 2 + 2 * 10 * Real.sqrt 2) * (1 / 6000) < 1 / 2 := by
      have hlhs_nn : 0 ≤ 80 * (2 * Real.sqrt 2 + 2 * 10 * Real.sqrt 2) * (1 / 6000) := by
        positivity
      refine (sq_lt_sq₀ hlhs_nn (by norm_num)).mp ?_
      have : (80 * (2 * Real.sqrt 2 + 2 * 10 * Real.sqrt 2) * (1 / 6000)) ^ 2 =
          (22 / 75) ^ 2 * Real.sqrt 2 ^ 2 := by ring
      rw [this, Real.sq_sqrt zero_le_two]
      norm_num
    exact lt_of_le_of_lt h1 h2
  have hfrob_le_two_spec : ∀ M : Matrix (DoubleConeIdx 2) (Fin 2 × Fin 2) ℝ,
      frobNorm M ≤ 2 * spectralNorm M := by
    intro M
    refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg zero_le_two (spectralNorm_nonneg _))).mp ?_
    rw [frobNorm_sq_eq_sum, Finset.sum_comm]
    have hcol : ∀ j : Fin 2 × Fin 2, ∑ i : DoubleConeIdx 2, M i j ^ 2 ≤ spectralNorm M ^ 2 := by
      intro j
      let ej : Fin 2 × Fin 2 → ℝ := fun k ↦ if k = j then 1 else 0
      have hsp := spectralNorm_mulVec_le M ej
      have he1 : ‖WithLp.toLp 2 ej‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [PiLp.norm_sq_eq_of_L2]
        simp [ej]
      rw [he1, mul_one] at hsp
      have hsq : ∑ i : DoubleConeIdx 2, M i j ^ 2 =
          ‖WithLp.toLp 2 (M *ᵥ ej)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [ej, mulVec, dotProduct]
      rw [hsq]
      exact (sq_le_sq₀ (norm_nonneg _) (spectralNorm_nonneg _)).mpr hsp
    calc ∑ j : Fin 2 × Fin 2, ∑ i : DoubleConeIdx 2, M i j ^ 2
        ≤ ∑ _j : Fin 2 × Fin 2, spectralNorm M ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
      _ = (2 * spectralNorm M) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
          ring
  have hcompC_ge : 25 ≤ compMajorantC X := by
    rw [compMajorantC_def]
    have hfrob_ge : 50 ≤ frobNorm (qxHX X).entryAbs := by
      refine (sq_le_sq₀ (by norm_num) (frobNorm_nonneg _)).mp ?_
      rw [frobNorm_sq_eq_sum,
        Fintype.sum_equiv e (fun x ↦ ∑ j, (qxHX X).entryAbs x j ^ 2)
          (fun c ↦ ∑ j, (qxHX X).entryAbs (e.symm c) j ^ 2) (fun _ ↦ rfl)]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, Equiv.subtypeUnivEquiv_symm_apply,
        entryAbs_apply, sq_abs, qxHX_def, Matrix.mul_apply, xvecMatrix_apply, upxMatrix_apply,
        kronecker_apply, Matrix.one_apply, transpose_apply, coneDepth_def, Fin.rev]
      rw [hXinv]
      norm_num [X]
    have h2sp := hfrob_le_two_spec (qxHX X).entryAbs
    linarith
  have hcompA_ge : 70 * Real.sqrt 2 ≤ compMajorantA Q X K := by
    rw [compMajorantA_def, hKQ_frob]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    let M := (qxGX Q X).entryAbs * (Xᵀ.entryAbs ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))
    have hfrob_ge : 140 ≤ frobNorm M := by
      refine (sq_le_sq₀ (by norm_num) (frobNorm_nonneg _)).mp ?_
      rw [frobNorm_sq_eq_sum,
        Fintype.sum_equiv e (fun x ↦ ∑ j, M x j ^ 2)
          (fun c ↦ ∑ j, M (e.symm c) j ^ 2) (fun _ ↦ rfl)]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, Equiv.subtypeUnivEquiv_symm_apply, M,
        qxGX_def, Matrix.mul_kroneckerComm, Matrix.mul_apply, entryAbs_apply, xvecMatrix_apply,
        upxMatrix_apply, kronecker_apply, Matrix.one_apply, transpose_apply, coneDepth_def,
        Fin.rev]
      rw [hXinv]
      norm_num [Q, X]
    have h2sp := hfrob_le_two_spec M
    linarith
  have hquad_gt : 1 / 4 < compMajorantC X *
      (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) := by
    have hb_nn : 0 ≤ compMajorantB Q X K * ε ^ 2 :=
      mul_nonneg (compMajorantB_nonneg Q X K) (sq_nonneg _)
    have h1 : 25 * ((70 * Real.sqrt 2) * (1 / 6000)) ≤
        compMajorantC X * (compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2) := by
      have ha_ε : (70 * Real.sqrt 2) * (1 / 6000) ≤
          compMajorantA Q X K * ε + compMajorantB Q X K * ε ^ 2 := by
        dsimp [ε] at hb_nn ⊢; linarith
      exact mul_le_mul hcompC_ge ha_ε (by positivity) (compMajorantC_nonneg X)
    have h2 : 1 / 4 < 25 * ((70 * Real.sqrt 2) * (1 / 6000)) := by
      refine (sq_lt_sq₀ (by norm_num) (by positivity)).mp ?_
      have : (25 * ((70 * Real.sqrt 2) * (1 / 6000))) ^ 2 =
          (7 / 24) ^ 2 * Real.sqrt 2 ^ 2 := by ring
      rw [this, Real.sq_sqrt zero_le_two]
      norm_num
    exact lt_of_lt_of_le h2 h1
  exact ⟨hQX, hunabs_lt, hquad_gt⟩

end SourceErrata

end Papers.arxiv_2502_04698
