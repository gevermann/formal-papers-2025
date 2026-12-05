module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Arnold Bruna, "Schur-Convex
   Curvature on Dihedral Exponential Families and the Golden-Ratio Stationary Point",
   arXiv:2510.20845 (v1), https://arxiv.org/abs/2510.20845. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_20845.FoldedMoments
public import Papers.arxiv_2510_20845.VariationalSchur

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reduced Functional Stationarity, Two-Point Identification, and Witnesses

Formalizes Section 5, Appendices A.4, B.3, and G (`app:AB-constants`), and non-degenerate
witnesses for `arXiv:2510.20845v1`: derivatives and golden-ratio stationarity of `F_red`,
uniqueness via `F''_red > 0`, two-point linear identification and `ℚ`-rationality, and explicit
`N = 12` witnesses (`exists_dihedral_hessian_witness`, `exists_stationary_unique_witness`).
-/

public section

namespace Papers.arxiv_2510_20845

open Matrix
open scoped InnerProductSpace MatrixOrder Real

/-! ### 1. Reduced Functional Derivatives, Stationarity, and Uniqueness (Section 5, App. A.4) -/

private lemma hasDerivAt_foldedMoment_one_sq_exp {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    HasDerivAt (fun t ↦ (foldedMoment N 1 (Real.exp t)) ^ 2)
      (2 * foldedMoment N 1 (Real.exp θ) *
        (foldedMoment N 2 (Real.exp θ) - (foldedMoment N 1 (Real.exp θ)) ^ 2)) θ := by
  have hd1 := hasDerivAt_foldedMoment_exp hN 1 θ
  convert hd1.mul hd1 using 1
  · ext t; simp [sq]
  · ring

/-- Exact derivative of `F_red(θ)` under `κ(θ) = A I_1^2 + B Var`
(`main.tex:545–546`, `691–692`). -/
theorem deriv_reducedFunctional_quadratic
    {N : ℕ} (hN : 2 ≤ N) {mRhoSq : ℝ} (hm : 0 < mRhoSq) (A B θ : ℝ) :
    deriv (reducedFunctional N mRhoSq (fun t ↦ quadraticFoldedLaw N A B (Real.exp t))) θ =
      -(8 / ((N : ℝ) * mRhoSq)) * foldedMoment N 1 (Real.exp θ) *
          deriv (fun t ↦ foldedMoment N 1 (Real.exp t)) θ +
        (1 / (N : ℝ)) *
          (B * deriv (fun t ↦ foldedMoment N 2 (Real.exp t)) θ +
            (2 * A - 2 * B) * foldedMoment N 1 (Real.exp θ) *
              deriv (fun t ↦ foldedMoment N 1 (Real.exp t)) θ) := by
  have hN1 : 1 ≤ N := by omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : mRhoSq ≠ 0 := hm.ne'
  have hd1 := hasDerivAt_foldedMoment_exp hN1 1 θ
  have hd2 := hasDerivAt_foldedMoment_exp hN1 2 θ
  have hd1_sq := hasDerivAt_foldedMoment_one_sq_exp hN1 θ
  have hdVar := hd2.sub hd1_sq
  have hdF : HasDerivAt
      (reducedFunctional N mRhoSq (fun t ↦ quadraticFoldedLaw N A B (Real.exp t)))
      (0 - (4 * (2 * foldedMoment N 1 (Real.exp θ) *
          (foldedMoment N 2 (Real.exp θ) - (foldedMoment N 1 (Real.exp θ)) ^ 2))) /
          ((N : ℝ) * mRhoSq) +
        (A * (2 * foldedMoment N 1 (Real.exp θ) *
            (foldedMoment N 2 (Real.exp θ) - (foldedMoment N 1 (Real.exp θ)) ^ 2)) +
          B * ((foldedMoment N 3 (Real.exp θ) -
              foldedMoment N 1 (Real.exp θ) * foldedMoment N 2 (Real.exp θ)) -
            2 * foldedMoment N 1 (Real.exp θ) *
              (foldedMoment N 2 (Real.exp θ) - (foldedMoment N 1 (Real.exp θ)) ^ 2))) /
          (N : ℝ)) θ :=
    ((hasDerivAt_const θ (N : ℝ)).sub ((hd1_sq.const_mul 4).div_const _)).add
      (((hd1_sq.const_mul A).add (hdVar.const_mul B)).div_const _)
  rw [hdF.deriv, hd1.deriv, hd2.deriv]
  field_simp [hN_ne, hm_ne]
  ring

/-- Exact bracket factorization of `F'_red(θ_⋆)` at `θ_⋆ = ln(φ^(-2))`
(repaired Eq. (11), `eq:Fprime-bracket`). -/
theorem deriv_reducedFunctional_at_thetaStar
    {N : ℕ} (hN : 2 ≤ N) {mRhoSq : ℝ} (hm : 0 < mRhoSq) (A B : ℝ) :
    deriv (reducedFunctional N mRhoSq (fun t ↦ quadraticFoldedLaw N A B (Real.exp t))) thetaStar =
      (1 / (N : ℝ)) *
        (B * threeCycleLambda N + (2 * A - 2 * B - 8 / mRhoSq) * foldedMoment N 1 goldenLockIn) *
        deriv (fun t ↦ foldedMoment N 1 (Real.exp t)) thetaStar := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : mRhoSq ≠ 0 := hm.ne'
  rw [deriv_reducedFunctional_quadratic hN hm A B thetaStar,
    three_cycle_proportionality hN, exp_thetaStar_eq]
  field_simp [hN_ne, hm_ne]
  ring

/-- **Proposition 5.1 & Theorem 3.2 (Golden-ratio stationarity)**: `F'_red(θ_⋆) = 0` under the
bracket relation `B Λ(N) + (2A - 2B - 8 / m_ρ^2) I_1(q_⋆) = 0`. -/
theorem reducedFunctional_stationary_at_thetaStar
    {N : ℕ} (hN : 2 ≤ N) {mRhoSq : ℝ} (hm : 0 < mRhoSq) {A B : ℝ}
    (hAB : B * threeCycleLambda N +
      (2 * A - 2 * B - 8 / mRhoSq) * foldedMoment N 1 goldenLockIn = 0) :
    deriv (reducedFunctional N mRhoSq (fun t ↦ quadraticFoldedLaw N A B (Real.exp t))) thetaStar =
      0 := by
  rw [deriv_reducedFunctional_at_thetaStar hN hm A B, hAB, mul_zero, zero_mul]

/-- **Theorem 5.2 (Uniqueness under strict convexity of `F_red`)**: if `F'_red` is strictly
increasing on `(thetaMin, thetaMax)`, then `F'_red` has at most one zero on `(thetaMin, thetaMax)`.
-/
theorem reducedFunctional_stationary_unique
    {N : ℕ} (_hN : 2 ≤ N) {mRhoSq : ℝ} (_hm : 0 < mRhoSq) (κ : ℝ → ℝ) {thetaMin thetaMax : ℝ}
    (hmono : StrictMonoOn (deriv (reducedFunctional N mRhoSq κ)) (Set.Ioo thetaMin thetaMax))
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo thetaMin thetaMax) (hθ₂ : θ₂ ∈ Set.Ioo thetaMin thetaMax)
    (hz₁ : deriv (reducedFunctional N mRhoSq κ) θ₁ = 0)
    (hz₂ : deriv (reducedFunctional N mRhoSq κ) θ₂ = 0) :
    θ₁ = θ₂ :=
  hmono.injOn hθ₁ hθ₂ (hz₁.trans hz₂.symm)

/-- Positivity of `F''_red > 0` on `(thetaMin, thetaMax)` implies `StrictMonoOn F'_red`. -/
theorem strictMonoOn_deriv_reducedFunctional_of_deriv2_pos
    {N : ℕ} (_hN : 2 ≤ N) {mRhoSq : ℝ} (_hm : 0 < mRhoSq) (κ : ℝ → ℝ) {thetaMin thetaMax : ℝ}
    (f2 : ℝ → ℝ)
    (hf2 : ∀ θ ∈ Set.Ioo thetaMin thetaMax,
      HasDerivAt (deriv (reducedFunctional N mRhoSq κ)) (f2 θ) θ ∧ 0 < f2 θ) :
    StrictMonoOn (deriv (reducedFunctional N mRhoSq κ)) (Set.Ioo thetaMin thetaMax) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo thetaMin thetaMax)
    (fun θ hθ ↦ (hf2 θ hθ).1.continuousAt.continuousWithinAt) fun θ hθ ↦ ?_
  rw [isOpen_Ioo.interior_eq] at hθ
  rw [(hf2 θ hθ).1.deriv]
  exact (hf2 θ hθ).2

/-! ### 2. Two-Point Linear Identification System and Rationality (Section 3, Appendix G) -/

/-- **Appendix G (`app:AB-constants`, Eqs. (3) & (25))**: unique solution of the `2 × 2` linear
system when `Δ = M_a V_b - M_b V_a ≠ 0`. -/
theorem twoPointQuadraticSystem_unique
    {Ma Va Ka Mb Vb Kb A B : ℝ} (hΔ : Ma * Vb - Mb * Va ≠ 0) :
    (Ma * A + Va * B = Ka ∧ Mb * A + Vb * B = Kb) ↔
      (A = twoPointCoeffA Ma Va Ka Mb Vb Kb ∧ B = twoPointCoeffB Ma Va Ka Mb Vb Kb) := by
  rw [twoPointCoeffA_def, twoPointCoeffB_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff hΔ]; linear_combination Vb * h1 - Va * h2
    · rw [eq_div_iff hΔ]; linear_combination -Mb * h1 + Ma * h2
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · calc
        Ma * ((Ka * Vb - Kb * Va) / (Ma * Vb - Mb * Va)) +
            Va * ((Ma * Kb - Mb * Ka) / (Ma * Vb - Mb * Va))
          = (Ka * (Ma * Vb - Mb * Va)) / (Ma * Vb - Mb * Va) := by ring
        _ = Ka := mul_div_cancel_right₀ Ka hΔ
    · calc
        Mb * ((Ka * Vb - Kb * Va) / (Ma * Vb - Mb * Va)) +
            Vb * ((Ma * Kb - Mb * Ka) / (Ma * Vb - Mb * Va))
          = (Kb * (Ma * Vb - Mb * Va)) / (Ma * Vb - Mb * Va) := by ring
        _ = Kb := mul_div_cancel_right₀ Kb hΔ

/-- Exact negative sign of the `N = 12` two-point determinant at `(1/2, 1/3)`. -/
theorem twoPointDeterminant_twelve_neg :
    (foldedMoment 12 1 (1 / 2)) ^ 2 * foldedVariance 12 (1 / 3) -
      (foldedMoment 12 1 (1 / 3)) ^ 2 * foldedVariance 12 (1 / 2) < 0 := by
  rw [foldedMoment_twelve_half_and_third.1.1, foldedMoment_twelve_half_and_third.2.2,
    foldedMoment_twelve_half_and_third.2.1, foldedMoment_twelve_half_and_third.1.2]
  norm_num

/-- Non-vanishing of the `N = 12` two-point determinant at `(1/2, 1/3)`. -/
theorem twoPointDeterminant_twelve_ne_zero :
    (foldedMoment 12 1 (1 / 2)) ^ 2 * foldedVariance 12 (1 / 3) -
      (foldedMoment 12 1 (1 / 3)) ^ 2 * foldedVariance 12 (1 / 2) ≠ 0 :=
  twoPointDeterminant_twelve_neg.ne

/-- Positivity of the `N = 12` two-point determinant for ordered sample points `(1/3, 1/2)`. -/
theorem twoPointDeterminant_twelve_pos :
    0 < (foldedMoment 12 1 (1 / 3)) ^ 2 * foldedVariance 12 (1 / 2) -
      (foldedMoment 12 1 (1 / 2)) ^ 2 * foldedVariance 12 (1 / 3) := by
  linarith [twoPointDeterminant_twelve_neg]

/-- Unique recovery of `(A, B)` from two sample points `(q_a, K_a)` and `(q_b, K_b)` of
`quadraticFoldedLaw N A B` whenever `Δ = I_1(q_a)^2 Var(q_b) - I_1(q_b)^2 Var(q_a) ≠ 0`. -/
theorem quadraticFoldedLaw_twoPoint_unique (N : ℕ) {qa qb Ka Kb A B : ℝ}
    (hΔ : (foldedMoment N 1 qa) ^ 2 * foldedVariance N qb -
      (foldedMoment N 1 qb) ^ 2 * foldedVariance N qa ≠ 0) :
    (quadraticFoldedLaw N A B qa = Ka ∧ quadraticFoldedLaw N A B qb = Kb) ↔
      (A = twoPointCoeffA ((foldedMoment N 1 qa) ^ 2) (foldedVariance N qa) Ka
          ((foldedMoment N 1 qb) ^ 2) (foldedVariance N qb) Kb ∧
        B = twoPointCoeffB ((foldedMoment N 1 qa) ^ 2) (foldedVariance N qa) Ka
          ((foldedMoment N 1 qb) ^ 2) (foldedVariance N qb) Kb) := by
  rw [quadraticFoldedLaw_def, quadraticFoldedLaw_def,
    mul_comm A ((foldedMoment N 1 qa) ^ 2), mul_comm B (foldedVariance N qa),
    mul_comm A ((foldedMoment N 1 qb) ^ 2), mul_comm B (foldedVariance N qb)]
  exact twoPointQuadraticSystem_unique hΔ

/-- Unique recovery of `(A, B)` at `N = 12` from `q_a = 1/2` and `q_b = 1/3`
(Appendix G, `app:AB-constants`). -/
theorem quadraticFoldedLaw_twelve_twoPoint_unique {Ka Kb A B : ℝ} :
    (quadraticFoldedLaw 12 A B (1 / 2) = Ka ∧ quadraticFoldedLaw 12 A B (1 / 3) = Kb) ↔
      (A = twoPointCoeffA ((foldedMoment 12 1 (1 / 2)) ^ 2) (foldedVariance 12 (1 / 2)) Ka
          ((foldedMoment 12 1 (1 / 3)) ^ 2) (foldedVariance 12 (1 / 3)) Kb ∧
        B = twoPointCoeffB ((foldedMoment 12 1 (1 / 2)) ^ 2) (foldedVariance 12 (1 / 2)) Ka
          ((foldedMoment 12 1 (1 / 3)) ^ 2) (foldedVariance 12 (1 / 3)) Kb) :=
  quadraticFoldedLaw_twoPoint_unique 12 twoPointDeterminant_twelve_ne_zero

/-- Rationality of `I_k(q)` when `q ∈ ℚ` (`q > 0`, `N ≥ 1`). -/
theorem foldedMoment_rational_of_rational
    {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {q : ℚ} (hq : 0 < q) :
    ∃ r : ℚ, foldedMoment N k (q : ℝ) = (r : ℝ) := by
  have hden_pos : (0 : ℚ) < ∑ s ∈ Finset.Icc 1 N, q ^ s :=
    Finset.sum_pos (fun s _ ↦ pow_pos hq s) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  have hden_ne : (∑ s ∈ Finset.Icc 1 N, q ^ s) ≠ 0 := hden_pos.ne'
  refine ⟨(∑ s ∈ Finset.Icc 1 N, (s : ℚ) ^ k * q ^ s) / (∑ s ∈ Finset.Icc 1 N, q ^ s), ?_⟩
  rw [foldedMoment_def, foldedSum_def, foldedSum_def, Rat.cast_div]
  congr 1 <;> push_cast <;> simp

private lemma foldedVariance_rational_of_rational
    {N : ℕ} (hN : 1 ≤ N) {q : ℚ} (hq : 0 < q) :
    ∃ r : ℚ, foldedVariance N (q : ℝ) = (r : ℝ) := by
  obtain ⟨r2, hr2⟩ := foldedMoment_rational_of_rational hN 2 hq
  obtain ⟨r1, hr1⟩ := foldedMoment_rational_of_rational hN 1 hq
  refine ⟨r2 - r1 ^ 2, ?_⟩
  rw [foldedVariance_def, hr2, hr1]; push_cast; rfl

/-- Rationality of recovered two-point coefficients `A, B` when `q_a, q_b, K_a, K_b ∈ ℚ`
and the two-point determinant `M_a V_b - M_b V_a ≠ 0` (Appendix G). -/
theorem twoPointCoeff_rational_of_rational
    {N : ℕ} (hN : 1 ≤ N) {qa qb : ℚ} (hqa : 0 < qa) (hqb : 0 < qb) (Ka Kb : ℚ)
    (hΔ : (foldedMoment N 1 (qa : ℝ)) ^ 2 * foldedVariance N (qb : ℝ) -
      (foldedMoment N 1 (qb : ℝ)) ^ 2 * foldedVariance N (qa : ℝ) ≠ 0) :
    (∃ rA : ℚ, twoPointCoeffA
      ((foldedMoment N 1 (qa : ℝ)) ^ 2) (foldedVariance N (qa : ℝ)) (Ka : ℝ)
      ((foldedMoment N 1 (qb : ℝ)) ^ 2) (foldedVariance N (qb : ℝ)) (Kb : ℝ) = (rA : ℝ)) ∧
    (∃ rB : ℚ, twoPointCoeffB
      ((foldedMoment N 1 (qa : ℝ)) ^ 2) (foldedVariance N (qa : ℝ)) (Ka : ℝ)
      ((foldedMoment N 1 (qb : ℝ)) ^ 2) (foldedVariance N (qb : ℝ)) (Kb : ℝ) = (rB : ℝ)) := by
  obtain ⟨ma, hma⟩ := foldedMoment_rational_of_rational hN 1 hqa
  obtain ⟨va, hva⟩ := foldedVariance_rational_of_rational hN hqa
  obtain ⟨mb, hmb⟩ := foldedMoment_rational_of_rational hN 1 hqb
  obtain ⟨vb, hvb⟩ := foldedVariance_rational_of_rational hN hqb
  have hden_ne : ma ^ 2 * vb - mb ^ 2 * va ≠ 0 := by
    intro h0
    apply hΔ
    rw [hma, hva, hmb, hvb]
    exact_mod_cast h0
  refine ⟨⟨(Ka * vb - Kb * va) / (ma ^ 2 * vb - mb ^ 2 * va), ?_⟩,
    ⟨(ma ^ 2 * Kb - mb ^ 2 * Ka) / (ma ^ 2 * vb - mb ^ 2 * va), ?_⟩⟩
  · rw [twoPointCoeffA_def, Rat.cast_div, hma, hva, hmb, hvb]
    push_cast; rfl
  · rw [twoPointCoeffB_def, Rat.cast_div, hma, hva, hmb, hvb]
    push_cast; rfl

/-! ### 3. Unconditional Non-Degenerate Witnesses (`N = 12`) -/

private noncomputable def witnessAdj : ZMod 12 → ℝ :=
  fun i ↦ if i = 1 ∨ i = -1 then 1 else 0

private noncomputable def witnessC1 : Matrix (ZMod 12) (ZMod 12) ℝ :=
  (4 : ℝ) • 1 + Matrix.circulant witnessAdj

private lemma witnessC1_equivariant : IsDihedralEquivariantMatrix 12 witnessC1 := by
  refine isDihedralEquivariantMatrix_add
    (isDihedralEquivariantMatrix_smul 4 (isDihedralEquivariantMatrix_one 12)) ?_
  rw [isDihedralEquivariantMatrix_iff_isSymm_circulant]
  refine ⟨?_, ⟨witnessAdj, rfl⟩⟩
  ext i j
  simp only [Matrix.transpose_apply, Matrix.circulant_apply, witnessAdj]
  have h1 : j - i = 1 ↔ i - j = -1 := by
    constructor <;> intro h <;> linear_combination -h
  have h2 : j - i = -1 ↔ i - j = 1 := by
    constructor <;> intro h <;> linear_combination -h
  simp only [h1, h2, or_comm]

private lemma witnessC1_posDef : witnessC1.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isDihedralEquivariantMatrix_isSymm witnessC1_equivariant))
    fun v hv ↦ ?_
  have hne : (1 : ZMod 12) ≠ -1 := by decide
  have hcirc : ∀ i : ZMod 12, (Matrix.circulant witnessAdj *ᵥ v) i = v (i - 1) + v (i + 1) := by
    intro i
    simp only [mulVec, dotProduct, Matrix.circulant_apply, witnessAdj]
    have h1 : ∀ j : ZMod 12, (i - j = 1 ↔ j = i - 1) := fun j ↦ by
      constructor <;> intro h <;> linear_combination -h
    have h2 : ∀ j : ZMod 12, (i - j = -1 ↔ j = i + 1) := fun j ↦ by
      constructor <;> intro h <;> linear_combination -h
    have hterm : ∀ j : ZMod 12,
        (if i - j = 1 ∨ i - j = -1 then (1 : ℝ) else 0) * v j =
          (if j = i - 1 then v j else 0) + (if j = i + 1 then v j else 0) := by
      intro j
      simp only [h1 j, h2 j]
      by_cases hj1 : j = i - 1
      · subst hj1
        have hne' : i - 1 ≠ i + 1 := fun h ↦ hne
          (calc (1 : ZMod 12) = i - (i - 1) := by ring
            _ = i - (i + 1) := by rw [h]
            _ = -1 := by ring)
        simp [hne']
      · by_cases hj2 : j = i + 1
        · subst hj2
          simp [hj1]
        · simp [hj1, hj2]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ,
      ↓reduceIte]
  have hmul : ∀ i : ZMod 12, (witnessC1 *ᵥ v) i = 4 * v i + v (i - 1) + v (i + 1) := by
    intro i
    have hadd : (witnessC1 *ᵥ v) i =
        (((4 : ℝ) • (1 : Matrix (ZMod 12) (ZMod 12) ℝ)) *ᵥ v) i +
          (Matrix.circulant witnessAdj *ᵥ v) i := by
      simp only [witnessC1, Matrix.add_mulVec, Pi.add_apply]
    rw [hadd, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, hcirc i]
    ring
  have hs1 : ∑ i : ZMod 12, (v (i - 1)) ^ 2 = ∑ i : ZMod 12, (v i) ^ 2 :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod 12)) (fun x ↦ (v x) ^ 2)
  have hs2 : ∑ i : ZMod 12, v i * v (i + 1) = ∑ i : ZMod 12, v i * v (i - 1) := by
    refine (Equiv.sum_comp (Equiv.subRight (1 : ZMod 12)) (fun x ↦ v x * v (x + 1))).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.subRight_apply, sub_add_cancel, mul_comm]
  have hdot : star v ⬝ᵥ (witnessC1 *ᵥ v) =
      2 * ∑ i : ZMod 12, (v i) ^ 2 + ∑ i : ZMod 12, (v i + v (i - 1)) ^ 2 := by
    simp only [star_trivial, dotProduct, hmul]
    have hexp : ∀ i : ZMod 12, (v i + v (i - 1)) ^ 2 =
        (v i) ^ 2 + (v (i - 1)) ^ 2 + 2 * (v i * v (i - 1)) := fun i ↦ by ring
    have ht : ∀ i : ZMod 12, v i * (4 * v i + v (i - 1) + v (i + 1)) =
        4 * (v i) ^ 2 + v i * v (i - 1) + v i * v (i + 1) := fun i ↦ by ring
    simp_rw [hexp, ht, Finset.sum_add_distrib, ← Finset.mul_sum, hs1, hs2]
    ring
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hsum_pos : 0 < ∑ i : ZMod 12, (v i) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (v i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hnonneg : 0 ≤ ∑ i : ZMod 12, (v i + v (i - 1)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [hdot]
  linarith

/-- Non-degenerate witness for strict convexity of `dihedralSchurCurvature` at `N = 12`. -/
theorem exists_dihedral_hessian_witness :
    ∃ (C₀ C₁ : Matrix (ZMod 12) (ZMod 12) ℝ),
      IsDihedralEquivariantMatrix 12 C₀ ∧ IsDihedralEquivariantMatrix 12 C₁ ∧
      C₀.PosDef ∧ C₁.PosDef ∧
      C₁ ≠ (C₁ 0 0) • (1 : Matrix (ZMod 12) (ZMod 12) ℝ) ∧
      dihedralBlockBB 12 C₁ ≠ 0 ∧
      (∀ θ : ℝ, (dihedralBlockOO 12 (psdExpSum C₀ {1} (fun _ ↦ C₁) θ)).PosDef) ∧
      StrictConvexOn ℝ Set.univ
        (fun θ ↦ dihedralSchurCurvature 12 (psdExpSum C₀ {1} (fun _ ↦ C₁) θ)) := by
  have hBB_ne : dihedralBlockBB 12 witnessC1 ≠ 0 := by
    have hdim : 0 < Module.finrank ℝ (bandSubspace 12) := finrank_bandSubspace_pos (by decide)
    let i₀ : Fin (Module.finrank ℝ (bandSubspace 12)) := ⟨0, hdim⟩
    let b := stdOrthonormalBasis ℝ (bandSubspace 12)
    let v : EuclideanSpace ℝ (ZMod 12) := (b i₀ : EuclideanSpace ℝ (ZMod 12))
    have hv_ne : v.ofLp ≠ 0 := by
      intro h0
      have hv0 : v = 0 := by ext k; exact congr_fun h0 k
      have hnorm : ‖v‖ = 1 := b.orthonormal.norm_eq_one i₀
      rw [hv0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hpos : 0 < (dihedralBlockBB 12 witnessC1) i₀ i₀ := by
      have hquad : (dihedralBlockBB 12 witnessC1) i₀ i₀ =
          star v.ofLp ⬝ᵥ (witnessC1 *ᵥ v.ofLp) := by
        simp only [dihedralBlockBB_apply]
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rfl
      rw [hquad]
      exact witnessC1_posDef.dotProduct_mulVec_pos hv_ne
    intro hBB0
    have hzero : (dihedralBlockBB 12 witnessC1) i₀ i₀ = 0 := congr_fun₂ hBB0 i₀ i₀
    linarith
  have hOO :
      ∀ θ : ℝ, (dihedralBlockOO 12 (psdExpSum 1 {1} (fun _ ↦ witnessC1) θ)).PosDef := by
    intro θ
    refine dihedralBlockOO_posDef_of_posDef ?_
    rw [psdExpSum_def, Finset.sum_singleton, Int.cast_one, one_mul]
    exact Matrix.PosDef.one.add_posSemidef
      (witnessC1_posDef.posSemidef.smul (Real.exp_pos θ).le)
  refine ⟨1, witnessC1, isDihedralEquivariantMatrix_one 12, witnessC1_equivariant,
    Matrix.PosDef.one, witnessC1_posDef, ?_, hBB_ne, hOO, ?_⟩
  · intro hscalar
    have hentry := congr_fun₂ hscalar 0 1
    have hne01 : (0 : ZMod 12) ≠ 1 := by decide
    have h01 : witnessC1 0 1 = 1 := by
      simp [witnessC1, witnessAdj, Matrix.one_apply_ne hne01, Matrix.circulant_apply]
    have hs01 : ((witnessC1 0 0) • (1 : Matrix (ZMod 12) (ZMod 12) ℝ)) 0 1 = 0 := by
      simp [Matrix.one_apply_ne hne01]
    linarith
  · exact dihedralSchurCurvature_strictConvexOn 12 (by decide) 1 {1} (fun _ ↦ witnessC1)
      ⟨Matrix.PosSemidef.one, isDihedralEquivariantMatrix_one 12⟩
      (fun _ _ ↦ ⟨witnessC1_posDef.posSemidef, witnessC1_equivariant⟩) hOO
      ⟨1, Finset.mem_singleton_self 1, one_ne_zero, hBB_ne⟩

private lemma foldedMoment_twelve_four_at_goldenLockIn :
    foldedMoment 12 4 goldenLockIn = 26273 / 3 - 11687 / 3 * Real.sqrt 5 := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := goldenLockIn_pow_table_twelve
  have hIcc : Finset.Icc 1 12 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  have hS4 : foldedSum 12 4 goldenLockIn = 1465264320 - 655286112 * Real.sqrt 5 := by
    simp only [foldedSum_def, hIcc, Finset.mem_insert, Finset.mem_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, goldenLockIn_eq_sub_sqrt_five]
    norm_num; ring
  have hS0 := foldedSum_twelve_at_goldenLockIn.1.1
  have hS0_ne : foldedSum 12 0 goldenLockIn ≠ 0 :=
    foldedSum_zero_ne_zero (by decide) goldenLockIn_pos
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [foldedMoment_def, div_eq_iff hS0_ne, hS4, hS0]
  nlinarith [hsq5]

private lemma hasDerivAt_deriv_reducedFunctional_twelve (A B θ : ℝ) :
    let I : ℕ → ℝ → ℝ := fun k t ↦ foldedMoment 12 k (Real.exp t)
    let dI : ℕ → ℝ → ℝ := fun k t ↦ I (k + 1) t - I 1 t * I k t
    let dd1 : ℝ → ℝ := fun t ↦ dI 2 t - 2 * I 1 t * dI 1 t
    let dd2 : ℝ → ℝ := fun t ↦ dI 3 t - (dI 1 t * I 2 t + I 1 t * dI 2 t)
    let f2 : ℝ → ℝ := fun t ↦ -(8 / 24) * (dI 1 t * dI 1 t + I 1 t * dd1 t) +
      (1 / 12) * (B * dd2 t + (2 * A - 2 * B) * (dI 1 t * dI 1 t + I 1 t * dd1 t))
    HasDerivAt
      (deriv (reducedFunctional 12 2 (fun t ↦ quadraticFoldedLaw 12 A B (Real.exp t))))
      (f2 θ) θ := by
  intro I dI dd1 dd2 f2
  have h12 : (1 : ℕ) ≤ 12 := by decide
  have heq : deriv (reducedFunctional 12 2 (fun t ↦ quadraticFoldedLaw 12 A B (Real.exp t))) =
      fun t ↦ -(8 / 24) * I 1 t * dI 1 t +
        (1 / 12) * (B * dI 2 t + (2 * A - 2 * B) * I 1 t * dI 1 t) := by
    ext t
    rw [deriv_reducedFunctional_quadratic (by decide : 2 ≤ 12) (by norm_num : (0 : ℝ) < 2) A B t,
      deriv_foldedMoment_one_exp h12 t, deriv_foldedMoment_two_exp h12 t, foldedVariance_def]
    norm_num [I, dI, sq]
  rw [heq]
  have hd1 := hasDerivAt_foldedMoment_exp h12 1 θ
  have hd2 := hasDerivAt_foldedMoment_exp h12 2 θ
  have hd3 := hasDerivAt_foldedMoment_exp h12 3 θ
  have hd_d1 : HasDerivAt (dI 1) (dd1 θ) θ := by
    have hsq : HasDerivAt (fun t ↦ I 1 t * I 1 t) (2 * I 1 θ * dI 1 θ) θ := by
      convert hd1.mul hd1 using 1; ring
    exact hd2.sub hsq
  have hd_d2 : HasDerivAt (dI 2) (dd2 θ) θ := hd3.sub (hd1.mul hd2)
  have hd_prod : HasDerivAt (fun t ↦ I 1 t * dI 1 t) (dI 1 θ * dI 1 θ + I 1 θ * dd1 θ) θ :=
    hd1.mul hd_d1
  convert ((hd_prod.const_mul (-(8 / 24))).add
    (((hd_d2.const_mul B).add (hd_prod.const_mul (2 * A - 2 * B))).const_mul (1 / 12))) using 1
  ext t; dsimp only [Pi.add_apply]; ring

/-- Non-degenerate joint-hypothesis witness for stationarity and uniqueness at `(12, 2)`. -/
theorem exists_stationary_unique_witness :
    ∃ (A B a b : ℝ), B ≠ 0 ∧ A ≠ 0 ∧ a < thetaStar ∧ thetaStar < b ∧
      (B * threeCycleLambda 12 + (2 * A - 2 * B - 4) * foldedMoment 12 1 goldenLockIn = 0) ∧
      deriv (reducedFunctional 12 2 (fun t ↦ quadraticFoldedLaw 12 A B (Real.exp t))) thetaStar =
        0 ∧
      StrictMonoOn
        (deriv (reducedFunctional 12 2 (fun t ↦ quadraticFoldedLaw 12 A B (Real.exp t))))
        (Set.Ioo a b) := by
  let I1star := foldedMoment 12 1 goldenLockIn
  let L12 := threeCycleLambda 12
  let B : ℝ := 1
  let A : ℝ := 3 - L12 / (2 * I1star)
  have hI1_pos : 0 < I1star := foldedMoment_one_pos (by decide) goldenLockIn_pos
  have hI1_ne : I1star ≠ 0 := hI1_pos.ne'
  have hAB : B * L12 + (2 * A - 2 * B - 4) * I1star = 0 := by
    have hcoeff : 2 * A - 2 * B - 4 = -(L12 / I1star) := by
      simp only [A, B]; field_simp [hI1_ne]; ring
    rw [hcoeff, one_mul, neg_mul, div_mul_cancel₀ _ hI1_ne, add_neg_cancel]
  have hA_ne : A ≠ 0 := by
    obtain ⟨hIlo, _⟩ := foldedMoment_twelve_goldenLockIn_bounds
    obtain ⟨_, hLhi⟩ := threeCycleLambda_twelve_bounds
    have hdiv : L12 / (2 * I1star) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    have hA_pos : 0 < A := by dsimp [A]; linarith
    exact hA_pos.ne'
  let I : ℕ → ℝ → ℝ := fun k t ↦ foldedMoment 12 k (Real.exp t)
  let dI : ℕ → ℝ → ℝ := fun k t ↦ I (k + 1) t - I 1 t * I k t
  let dd1 : ℝ → ℝ := fun t ↦ dI 2 t - 2 * I 1 t * dI 1 t
  let dd2 : ℝ → ℝ := fun t ↦ dI 3 t - (dI 1 t * I 2 t + I 1 t * dI 2 t)
  let f2 : ℝ → ℝ := fun t ↦ -(8 / 24) * (dI 1 t * dI 1 t + I 1 t * dd1 t) +
    (1 / 12) * (B * dd2 t + (2 * A - 2 * B) * (dI 1 t * dI 1 t + I 1 t * dd1 t))
  have hf2_pos : 0 < f2 thetaStar := by
    have h1 : I 1 thetaStar = 13 / 2 - 131 / 60 * Real.sqrt 5 := by
      simp only [I, exp_thetaStar_eq]; exact foldedMoment_twelve_at_goldenLockIn.1.1
    have h2 : I 2 thetaStar = 805 / 12 - 1703 / 60 * Real.sqrt 5 := by
      simp only [I, exp_thetaStar_eq]; exact foldedMoment_twelve_at_goldenLockIn.2.1.1
    have h3 : I 3 thetaStar = 6071 / 8 - 13373 / 40 * Real.sqrt 5 := by
      simp only [I, exp_thetaStar_eq]; exact foldedMoment_twelve_at_goldenLockIn.2.2.1
    have h4 : I 4 thetaStar = 26273 / 3 - 11687 / 3 * Real.sqrt 5 := by
      simp only [I, exp_thetaStar_eq]; exact foldedMoment_twelve_four_at_goldenLockIn
    have hL : L12 = 13 - 2425 / 719 * Real.sqrt 5 := threeCycleLambda_twelve_eq.1
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hd1v : dI 1 thetaStar = 719 / 720 := by dsimp only [dI]; rw [h1, h2]; nlinarith [hsq5]
    have hd2v : dI 2 thetaStar = 9347 / 720 - 485 / 144 * Real.sqrt 5 := by
      dsimp only [dI]; rw [h1, h2, h3]; nlinarith [hsq5]
    have hd3v : dI 3 thetaStar = 84127 / 480 - 6305 / 96 * Real.sqrt 5 := by
      dsimp only [dI]; rw [h1, h3, h4]; nlinarith [hsq5]
    have hdd1v : dd1 thetaStar = 21439 / 21600 * Real.sqrt 5 := by
      dsimp only [dd1]; rw [h1, hd1v, hd2v]; ring
    have hdd2v : dd2 thetaStar = -11125 / 864 + 278707 / 21600 * Real.sqrt 5 := by
      dsimp only [dd2]; rw [h1, h2, hd1v, hd2v, hd3v]; nlinarith [hsq5]
    have hmul_eq : I1star * (12 * f2 thetaStar) =
        I1star * (105415610849 / 82367029440 - 200390333 / 572788800 * Real.sqrt 5) := by
      have h2AB : 2 * A - 2 * B - 4 = -(L12 / I1star) := by
        simp only [A, B]; field_simp [hI1_ne]; ring
      have hf2_eq : 12 * f2 thetaStar = dd2 thetaStar -
          (L12 / I1star) * (dI 1 thetaStar * dI 1 thetaStar + I 1 thetaStar * dd1 thetaStar) := by
        dsimp [f2, B]
        linear_combination (dI 1 thetaStar * dI 1 thetaStar + I 1 thetaStar * dd1 thetaStar) * h2AB
      rw [hf2_eq, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hI1_ne]
      have hI1' : I1star = 13 / 2 - 131 / 60 * Real.sqrt 5 :=
        foldedMoment_twelve_at_goldenLockIn.1.1
      rw [h1, hd1v, hdd1v, hdd2v, hL, hI1']
      nlinarith [hsq5]
    have hf2_val : 12 * f2 thetaStar =
        105415610849 / 82367029440 - 200390333 / 572788800 * Real.sqrt 5 :=
      mul_left_cancel₀ hI1_ne hmul_eq
    have hsqrt5_lt : Real.sqrt 5 < 2236068 / 1000000 := by rw [Real.sqrt_lt'] <;> norm_num
    linarith
  have hcont_I : ∀ k : ℕ, Continuous (I k) := fun k ↦
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_foldedMoment_exp (by decide) k t).continuousAt
  have hf2_cont : Continuous f2 := by
    have hdI1 : Continuous (dI 1) := (hcont_I 2).sub ((hcont_I 1).mul (hcont_I 1))
    have hdI2 : Continuous (dI 2) := (hcont_I 3).sub ((hcont_I 1).mul (hcont_I 2))
    have hdI3 : Continuous (dI 3) := (hcont_I 4).sub ((hcont_I 1).mul (hcont_I 3))
    have hdd1 : Continuous dd1 := hdI2.sub (((hcont_I 1).const_mul 2).mul hdI1)
    have hdd2 : Continuous dd2 := hdI3.sub ((hdI1.mul (hcont_I 2)).add ((hcont_I 1).mul hdI2))
    have hprod : Continuous (fun t ↦ dI 1 t * dI 1 t + I 1 t * dd1 t) :=
      (hdI1.mul hdI1).add ((hcont_I 1).mul hdd1)
    exact (hprod.const_mul (-(8 / 24))).add
      (((hdd2.const_mul B).add (hprod.const_mul (2 * A - 2 * B))).const_mul (1 / 12))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp hf2_cont.continuousAt (f2 thetaStar / 2) (half_pos hf2_pos)
  have hAB_goal : B * threeCycleLambda 12 +
      (2 * A - 2 * B - 4) * foldedMoment 12 1 goldenLockIn = 0 := hAB
  have hAB' : B * threeCycleLambda 12 +
      (2 * A - 2 * B - 8 / 2) * foldedMoment 12 1 goldenLockIn = 0 := by
    norm_num at hAB_goal ⊢; exact hAB_goal
  refine ⟨A, B, thetaStar - δ, thetaStar + δ, one_ne_zero, hA_ne, by linarith, by linarith,
    hAB_goal, reducedFunctional_stationary_at_thetaStar (by decide : 2 ≤ 12)
      (by norm_num : (0 : ℝ) < 2) hAB', ?_⟩
  refine strictMonoOn_deriv_reducedFunctional_of_deriv2_pos (by decide : 2 ≤ 12)
      (by norm_num : (0 : ℝ) < 2) _ f2 fun θ hθ ↦
    ⟨hasDerivAt_deriv_reducedFunctional_twelve A B θ, ?_⟩
  have hdist : dist θ thetaStar < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hlt := hδ_ball hdist
  rw [Real.dist_eq, abs_lt] at hlt
  linarith

/-- Non-degenerate joint-hypothesis witness combining golden-ratio lock-in and two-point
coefficient recovery at `N = 12` (`q_a = 1/2`, `q_b = 1/3`). -/
theorem exists_twoPoint_lockin_witness :
    ∃ (A B Ka Kb : ℝ), B ≠ 0 ∧ A ≠ 0 ∧ Ka ≠ 0 ∧ Kb ≠ 0 ∧
      (B * threeCycleLambda 12 + (2 * A - 2 * B - 4) * foldedMoment 12 1 goldenLockIn = 0) ∧
      quadraticFoldedLaw 12 A B (1 / 2) = Ka ∧
      quadraticFoldedLaw 12 A B (1 / 3) = Kb ∧
      A = twoPointCoeffA ((foldedMoment 12 1 (1 / 2)) ^ 2) (foldedVariance 12 (1 / 2)) Ka
        ((foldedMoment 12 1 (1 / 3)) ^ 2) (foldedVariance 12 (1 / 3)) Kb ∧
      B = twoPointCoeffB ((foldedMoment 12 1 (1 / 2)) ^ 2) (foldedVariance 12 (1 / 2)) Ka
        ((foldedMoment 12 1 (1 / 3)) ^ 2) (foldedVariance 12 (1 / 3)) Kb := by
  let I1star := foldedMoment 12 1 goldenLockIn
  let L12 := threeCycleLambda 12
  let B : ℝ := 1
  let A : ℝ := 3 - L12 / (2 * I1star)
  let Ka : ℝ := quadraticFoldedLaw 12 A B (1 / 2)
  let Kb : ℝ := quadraticFoldedLaw 12 A B (1 / 3)
  have hI1_pos : 0 < I1star := foldedMoment_one_pos (by decide) goldenLockIn_pos
  have hI1_ne : I1star ≠ 0 := hI1_pos.ne'
  have hAB : B * L12 + (2 * A - 2 * B - 4) * I1star = 0 := by
    have hcoeff : 2 * A - 2 * B - 4 = -(L12 / I1star) := by
      simp only [A, B]; field_simp [hI1_ne]; ring
    rw [hcoeff, one_mul, neg_mul, div_mul_cancel₀ _ hI1_ne, add_neg_cancel]
  have hA_pos : 0 < A := by
    obtain ⟨hIlo, _⟩ := foldedMoment_twelve_goldenLockIn_bounds
    obtain ⟨_, hLhi⟩ := threeCycleLambda_twelve_bounds
    have hdiv : L12 / (2 * I1star) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    dsimp [A]; linarith
  have hVa_pos : 0 < foldedVariance 12 (1 / 2) := foldedVariance_pos (by decide) (by norm_num)
  have hVb_pos : 0 < foldedVariance 12 (1 / 3) := foldedVariance_pos (by decide) (by norm_num)
  have hKa_pos : 0 < Ka := by
    dsimp [Ka, B]
    rw [quadraticFoldedLaw_def, one_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hA_pos.le (sq_nonneg _)) hVa_pos
  have hKb_pos : 0 < Kb := by
    dsimp [Kb, B]
    rw [quadraticFoldedLaw_def, one_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hA_pos.le (sq_nonneg _)) hVb_pos
  obtain ⟨hA_rec, hB_rec⟩ := quadraticFoldedLaw_twelve_twoPoint_unique.mp ⟨rfl, rfl⟩
  exact ⟨A, B, Ka, Kb, one_ne_zero, hA_pos.ne', hKa_pos.ne', hKb_pos.ne', hAB, rfl, rfl,
    hA_rec, hB_rec⟩

end Papers.arxiv_2510_20845
