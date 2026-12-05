module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Anand, Dinesh Valluri, Jack Davis,
   Shohini Ghose, "Quantum recurrences and the arithmetic of Floquet dynamics", arXiv:2508.09933
   (v3), https://arxiv.org/abs/2508.09933, DOI: https://doi.org/10.22331/q-2026-04-20-2074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09933.Defs
public import Papers.arxiv_2508_09933.Method
public import Papers.arxiv_2508_09933.CandidateSets
public import Papers.arxiv_2508_09933.Appendix
public import Papers.arxiv_2508_09933.EntanglementCriterion
public import Papers.arxiv_2508_09933.SpinThreeHalf

import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Tactic.FinCases

/-!
# Spin-3/2 QKT Dynamics: General Algebraicity, Exact Period 12, and Non-Recurrence at 3π / 4

Formalization of the rational-angle dynamical conclusions of Section 3 (`main.tex:274-303`) from
*Quantum recurrences and the arithmetic of Floquet dynamics* (`arXiv:2508.09933v3`):

* **General spin-`j` QKT algebraicity** (`main.tex:274-276`): `qktGeneralKappa`,
  `qktGeneralKappa_eq_diagonal_zpow`, `qktGeneralKappa_mem_unitaryGroup`, `qktGeneralUnitary`,
  `qktGeneralUnitary_three_pi_div_two`, and `qktGeneralUnitary_isAlgebraic_of_rat_mul_pi`.
* **Positive case `κ = 3π / 2` (`m = 16`, `main.tex:300`)**:
  `qktUnitary_qktMu16_period_mem_totientDivisorSet`, `qktUnitary_qktMu16_pow_twelve`,
  `hasQuasiPeriod_qktUnitary_qktMu16`, `quasiPeriod_qktUnitary_qktMu16`.
* **Negative case `κ = 3π / 4` (`m = 32`, `main.tex:302-303`)**:
  `qktUnitary_qktMu32_period_mem_totientDivisorSet`,
  `singleQubitReducedDensity_qktUnitary_qktMu32_one`,
  `not_isQuasiPeriodicWith_qktUnitary_qktMu32_one`,
  `not_isQuasiPeriodic_qktUnitary_qktMu32`,
  `qktUnitary_star_isQuasiPeriodic_iff`,
  `not_isQuasiPeriodic_qktUnitary_exp_two_pi_div_32` (covering the positive-sign convention
  `e^{2πi/32}` printed in `main.tex:302` alongside `e^{-iκ/12} = e^{-2πi/32}` from Eq. (11) and
  the definition following Eq. (19)), and `exists_rat_mul_pi_not_quasiPeriodic`.

## Source correspondence

* `main.tex` lines 272–276 and 298–303 (Section 3 and Subsection 3.1; see
  `README.md#formalization-notes` for details of recorded manuscript discrepancies).
-/

public section

noncomputable section

open scoped Matrix Polynomial

namespace Papers.arxiv_2508_09933

/-! ### General Spin-`j` Quantum Kicked Top Algebraicity (`main.tex:274-276`) -/

section GeneralQKT

/-- Diagonal `z`-twist operator `U_κ` of a spin-`j` QKT (`twoJ = 2 * j`) in the Dicke basis,
with diagonal entries `exp(-i * κ / (4 * twoJ) * (twoJ - 2 * i) ^ 2)`. -/
def qktGeneralKappa (twoJ : ℕ) (κ : ℝ) : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ :=
  Matrix.diagonal fun i ↦
    Complex.exp
      (-((κ : ℂ) / (4 * (twoJ : ℂ))) * (((twoJ : ℂ) - 2 * (i.val : ℂ)) ^ 2) * Complex.I)

theorem qktGeneralKappa_def (twoJ : ℕ) (κ : ℝ) :
    qktGeneralKappa twoJ κ = Matrix.diagonal fun i ↦
      Complex.exp
        (-((κ : ℂ) / (4 * (twoJ : ℂ))) * (((twoJ : ℂ) - 2 * (i.val : ℂ)) ^ 2) * Complex.I) := by
  rfl

/-- `U_κ` has diagonal entries `μ ^ ((2j - 2i)^2)` for `μ = exp(-i * κ / (8j))` (`main.tex:276`).
-/
theorem qktGeneralKappa_eq_diagonal_zpow (twoJ : ℕ) (κ : ℝ) :
    qktGeneralKappa twoJ κ =
      Matrix.diagonal fun i : Fin (twoJ + 1) ↦
        (Complex.exp (-((κ : ℂ) / (4 * (twoJ : ℂ))) * Complex.I)) ^
          (((twoJ : ℤ) - 2 * (i.val : ℤ)) ^ 2) := by
  rw [qktGeneralKappa_def]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  · simp [hij]

/-- General spin-`j` `z`-twist operator `qktGeneralKappa twoJ κ` is unitary. -/
theorem qktGeneralKappa_mem_unitaryGroup (twoJ : ℕ) (κ : ℝ) :
    qktGeneralKappa twoJ κ ∈ Matrix.unitaryGroup (Fin (twoJ + 1)) ℂ := by
  rw [qktGeneralKappa_def, Matrix.mem_unitaryGroup_iff]
  have hstar :
      star (Matrix.diagonal fun i : Fin (twoJ + 1) ↦
        Complex.exp
          (-((κ : ℂ) / (4 * (twoJ : ℂ))) * (((twoJ : ℂ) - 2 * (i.val : ℂ)) ^ 2) * Complex.I)) =
      Matrix.diagonal fun i : Fin (twoJ + 1) ↦
        starRingEnd ℂ (Complex.exp
          (-((κ : ℂ) / (4 * (twoJ : ℂ))) *
            (((twoJ : ℂ) - 2 * (i.val : ℂ)) ^ 2) * Complex.I)) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [Matrix.star_apply]
    · simp [Matrix.star_apply, hab, eq_comm]
  rw [hstar, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    let θ : ℝ := -(κ / (4 * (twoJ : ℝ))) * ((twoJ : ℝ) - 2 * (i.val : ℝ)) ^ 2
    have harg : -((κ : ℂ) / (4 * (twoJ : ℂ))) * (((twoJ : ℂ) - 2 * (i.val : ℂ)) ^ 2) * Complex.I =
        (θ : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    rw [harg, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  · simp [hij]

/-- General spin-`j` QKT Floquet operator `U = U_κ * d^j(α)` (`Eq. (11)`). -/
def qktGeneralUnitary (twoJ : ℕ) (κ α : ℝ) : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ :=
  qktGeneralKappa twoJ κ * (wignerSmallDMatrix twoJ α).map Complex.ofReal

theorem qktGeneralUnitary_def (twoJ : ℕ) (κ α : ℝ) :
    qktGeneralUnitary twoJ κ α =
      qktGeneralKappa twoJ κ * (wignerSmallDMatrix twoJ α).map Complex.ofReal := by
  rfl

/-- At `twoJ = 3` (`j = 3/2`) and `α = π / 2`, `qktGeneralUnitary` coincides with `qktUnitary`. -/
theorem qktGeneralUnitary_three_pi_div_two (κ : ℝ) :
    qktGeneralUnitary 3 κ (Real.pi / 2) =
      qktUnitary (Complex.exp (-((κ : ℂ) / 12) * Complex.I)) := by
  rw [qktGeneralUnitary_def, qktGeneralKappa_def, qktUnitary_def, ← qktAlpha_eq_wignerSmallD]
  congr 1
  rw [qktKappa_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [← Complex.exp_nat_mul] <;> ring_nf

/-- When `κ` and `α` are rational multiples of `π` (`twoJ > 0`), every entry of
`qktGeneralUnitary twoJ κ α` is algebraic over `ℚ` (`main.tex:276`). -/
theorem qktGeneralUnitary_isAlgebraic_of_rat_mul_pi {twoJ : ℕ} (htwoJ : 0 < twoJ) (qκ qα : ℚ) :
    ∀ i j, IsAlgebraic ℚ
      (qktGeneralUnitary twoJ ((qκ : ℝ) * Real.pi) ((qα : ℝ) * Real.pi) i j) := by
  intro i j
  rw [qktGeneralUnitary_def, qktGeneralKappa_def, Matrix.mul_apply]
  refine (Subalgebra.algebraicClosure ℚ ℂ).sum_mem fun k _ ↦ ?_
  change IsAlgebraic ℚ _
  have hdiag : IsAlgebraic ℚ
      ((Matrix.diagonal fun r : Fin (twoJ + 1) ↦
        Complex.exp (-((((qκ : ℝ) * Real.pi : ℝ) : ℂ) / (4 * (twoJ : ℂ))) *
          (((twoJ : ℂ) - 2 * (r.val : ℂ)) ^ 2) * Complex.I)) i k) := by
    by_cases hik : i = k
    · subst hik
      rw [Matrix.diagonal_apply_eq]
      let q' : ℚ := -(qκ / (4 * (twoJ : ℚ))) * ((twoJ : ℚ) - 2 * (i.val : ℚ)) ^ 2
      have htwoJ : (twoJ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htwoJ.ne'
      have heq : -((((qκ : ℝ) * Real.pi : ℝ) : ℂ) / (4 * (twoJ : ℂ))) *
          (((twoJ : ℂ) - 2 * (i.val : ℂ)) ^ 2) * Complex.I =
          (q' : ℂ) * Real.pi * Complex.I := by
        simp only [q']
        push_cast
        ring
      rw [heq]
      exact isAlgebraic_exp_rat_mul_pi_mul_I q'
    · rw [Matrix.diagonal_apply_ne _ hik]
      exact isAlgebraic_zero
  exact hdiag.mul (wignerSmallDMatrix_isAlgebraic_of_rat_mul_pi twoJ qα k j)

end GeneralQKT

/-! ### Positive Case `κ = 3π / 2` (`μ = qktMu16`, Period `12`) -/

section PositiveCaseMu16

private lemma qktA_sq : qktA ^ 2 = (1 / 8 : ℂ) := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [qktA_def]; push_cast; field_simp; rw [hsq2]; norm_num

private lemma qktB_sq : qktB ^ 2 = (3 / 8 : ℂ) := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [qktB_def]; push_cast; field_simp; rw [hsq2, hsq3]; norm_num

private lemma qktA_mul_qktB : qktA * qktB = ((Real.sqrt 3 / 8 : ℝ) : ℂ) := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [qktA_def, qktB_def]; push_cast; field_simp; rw [hsq2]; ring

/-- For `κ = 3π / 2` (`μ = qktMu16`), any minimal quasi-period `n` belongs to
`totientDivisorSet 384` (cardinality `140`, max `1680`). -/
theorem qktUnitary_qktMu16_period_mem_totientDivisorSet {n : ℕ}
    (hn : HasQuasiPeriod (qktUnitary qktMu16) n) :
    n ∈ totientDivisorSet 384 := by
  have hU_u : qktUnitary qktMu16 ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
    qktUnitary_mem_unitaryGroup
      (mem_unitary_complex_iff_exists_exp.mpr ⟨-(Real.pi / 8), by rw [qktMu16_def]; push_cast; rfl⟩)
  have hfin : FiniteDimensional ℚ (qktField qktMu16) :=
    Module.finite_of_finrank_pos (by rw [finrank_qktField_qktMu16]; decide)
  have hdvd := totient_period_dvd_factorial_mul_finrank (qktField qktMu16) hU_u
    (qktUnitary_hasEntriesIn qktMu16) hn
  rw [finrank_qktField_qktMu16] at hdvd
  norm_num [Nat.factorial] at hdvd
  exact (mem_totientDivisorSet_iff (by decide)).mpr ⟨hn.pos, hdvd⟩

private lemma qktMu16_pow_eight : qktMu16 ^ 8 = -1 := by
  rw [qktMu16_def, ← Complex.exp_nat_mul]
  rw [show (8 : ℕ) * (-(Real.pi / 8) * Complex.I) = -(Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private lemma qktMu16_pow_twelve : qktMu16 ^ 12 = Complex.I := by
  rw [qktMu16_def, ← Complex.exp_nat_mul]
  have harg : (12 : ℕ) * (-(Real.pi / 8) * Complex.I) =
      ((-(3 * Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : Real.cos (-(3 * Real.pi / 2)) = 0 := by
    rw [Real.cos_neg, show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]
  have hsin : Real.sin (-(3 * Real.pi / 2)) = 1 := by
    rw [Real.sin_neg, show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_pi, neg_neg]
  rw [hcos, hsin]
  norm_num

private def qktV16 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![-1, 1, 1, -1] * qktAlpha

private lemma qktUnitary_qktMu16_eq_smul : qktUnitary qktMu16 = qktMu16 • qktV16 := by
  have h9 : qktMu16 ^ 9 = -qktMu16 := by
    calc qktMu16 ^ 9 = qktMu16 ^ 8 * qktMu16 := by ring
      _ = -qktMu16 := by rw [qktMu16_pow_eight, neg_one_mul]
  rw [qktUnitary_def, qktKappa_def, qktV16]
  have hdiag : Matrix.diagonal ![qktMu16 ^ 9, qktMu16, qktMu16, qktMu16 ^ 9] =
      qktMu16 • Matrix.diagonal ![-1, (1 : ℂ), 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h9]
  rw [hdiag, Matrix.smul_mul]

private lemma qktV16_sq :
    qktV16 ^ 2 = Matrix.of
      ![![0, -((Real.sqrt 3 / 2 : ℝ) : ℂ), 0, (1 / 2 : ℂ)],
        ![-((Real.sqrt 3 / 2 : ℝ) : ℂ), 0, -(1 / 2 : ℂ), 0],
        ![0, (1 / 2 : ℂ), 0, ((Real.sqrt 3 / 2 : ℝ) : ℂ)],
        ![-(1 / 2 : ℂ), 0, ((Real.sqrt 3 / 2 : ℝ) : ℂ), 0]] := by
  have hBA : qktB * qktA = ((Real.sqrt 3 / 8 : ℝ) : ℂ) := by rw [mul_comm, qktA_mul_qktB]
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qktV16, qktAlpha_def, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;>
    (try rw [qktA_sq, qktB_sq]) <;>
    (try rw [qktA_mul_qktB]) <;>
    (try rw [hBA]) <;>
    push_cast <;>
    ring1

private lemma qktV16_pow_four :
    qktV16 ^ 4 = Matrix.of
      ![![(1 / 2 : ℂ), 0, ((Real.sqrt 3 / 2 : ℝ) : ℂ), 0],
        ![0, (1 / 2 : ℂ), 0, -((Real.sqrt 3 / 2 : ℝ) : ℂ)],
        ![-((Real.sqrt 3 / 2 : ℝ) : ℂ), 0, (1 / 2 : ℂ), 0],
        ![0, ((Real.sqrt 3 / 2 : ℝ) : ℂ), 0, (1 / 2 : ℂ)]] := by
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  rw [show qktV16 ^ 4 = qktV16 ^ 2 * qktV16 ^ 2 by rw [← pow_add], qktV16_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;>
    simp only [hsq3] <;>
    norm_num

private lemma qktV16_pow_six :
    qktV16 ^ 6 = Matrix.of
      ![![0, 0, 0, (1 : ℂ)],
        ![0, 0, -(1 : ℂ), 0],
        ![0, (1 : ℂ), 0, 0],
        ![-(1 : ℂ), 0, 0, 0]] := by
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  rw [show qktV16 ^ 6 = qktV16 ^ 4 * qktV16 ^ 2 by rw [← pow_add], qktV16_pow_four, qktV16_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;>
    simp only [hsq3] <;>
    norm_num

private lemma qktV16_pow_twelve : qktV16 ^ 12 = -(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [show qktV16 ^ 12 = qktV16 ^ 6 * qktV16 ^ 6 by rw [← pow_add], qktV16_pow_six]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Exact period identity for `κ = 3π / 2`: `(qktUnitary qktMu16) ^ 12 = (-Complex.I) • 1`. -/
theorem qktUnitary_qktMu16_pow_twelve :
    (qktUnitary qktMu16) ^ 12 = (-Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [qktUnitary_qktMu16_eq_smul, smul_pow, qktMu16_pow_twelve, qktV16_pow_twelve,
    smul_neg, ← neg_smul]

/-- For `κ = 3π / 2` (`α = π / 2`), the spin-`3/2` QKT Floquet operator has exact minimal
quasi-period `n = 12` (`main.tex:300`). -/
theorem hasQuasiPeriod_qktUnitary_qktMu16 : HasQuasiPeriod (qktUnitary qktMu16) 12 := by
  let U := qktUnitary qktMu16
  have hmu_ne : qktMu16 ≠ 0 := by rw [qktMu16_def]; exact Complex.exp_ne_zero _
  rw [hasQuasiPeriod_iff]
  refine ⟨⟨-Complex.I, isQuasiPeriodicWith_iff.mpr ⟨by decide, ?_,
    qktUnitary_qktMu16_pow_twelve⟩⟩, ?_⟩
  · rw [mem_unitary_complex_iff_norm, norm_neg, Complex.norm_I]
  · intro m hm0 hm12 ⟨τ, hqp⟩
    have hpow := (isQuasiPeriodicWith_iff.mp hqp).2.2
    have h12 : U ^ 12 = (-Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
      qktUnitary_qktMu16_pow_twelve
    have hne4 : ¬ ∃ c : ℂ, U ^ 4 = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      rintro ⟨c, hc⟩
      have h02 := congr_fun₂ hc 0 2
      have hl : U ^ 4 = qktMu16 ^ 4 • qktV16 ^ 4 := by
        dsimp [U]; rw [qktUnitary_qktMu16_eq_smul, smul_pow]
      rw [hl, qktV16_pow_four] at h02
      have hval : (qktMu16 ^ 4 • Matrix.of
          ![![(1 / 2 : ℂ), 0, ((Real.sqrt 3 / 2 : ℝ) : ℂ), 0],
            ![0, (1 / 2 : ℂ), 0, -((Real.sqrt 3 / 2 : ℝ) : ℂ)],
            ![-((Real.sqrt 3 / 2 : ℝ) : ℂ), 0, (1 / 2 : ℂ), 0],
            ![0, ((Real.sqrt 3 / 2 : ℝ) : ℂ), 0, (1 / 2 : ℂ)]]) 0 2 =
          qktMu16 ^ 4 * ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
        simp [Matrix.smul_apply]
      have hr : (c • (1 : Matrix (Fin 4) (Fin 4) ℂ)) 0 2 = 0 := by simp
      rw [hval, hr] at h02
      rcases mul_eq_zero.mp h02 with h0 | h0
      · exact pow_ne_zero 4 hmu_ne h0
      · have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos
        exact hpos.ne' (Complex.ofReal_eq_zero.mp h0)
    have hne6 : ¬ ∃ c : ℂ, U ^ 6 = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      rintro ⟨c, hc⟩
      have h03 := congr_fun₂ hc 0 3
      have hl : U ^ 6 = qktMu16 ^ 6 • qktV16 ^ 6 := by
        dsimp [U]; rw [qktUnitary_qktMu16_eq_smul, smul_pow]
      rw [hl, qktV16_pow_six] at h03
      have hval : (qktMu16 ^ 6 • Matrix.of
          ![![0, 0, 0, (1 : ℂ)],
            ![0, 0, -(1 : ℂ), 0],
            ![0, (1 : ℂ), 0, 0],
            ![-(1 : ℂ), 0, 0, 0]]) 0 3 = qktMu16 ^ 6 := by
        simp [Matrix.smul_apply]
      have hr : (c • (1 : Matrix (Fin 4) (Fin 4) ℂ)) 0 3 = 0 := by simp
      rw [hval, hr] at h03
      exact pow_ne_zero 6 hmu_ne h03
    have hτ_ne : τ ≠ 0 := by
      intro h0
      have hnorm := mem_unitary_complex_iff_norm.mp (isQuasiPeriodicWith_iff.mp hqp).2.1
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hcancel : ∀ {k : ℕ} {c : ℂ}, U ^ (12 - k) * U ^ k = (-Complex.I) • 1 →
        U ^ (12 - k) = c • 1 → U ^ k = ((-Complex.I) / c) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      intro k c hmul hfront
      have hc_ne : c ≠ 0 := by
        intro hc0
        rw [hfront, hc0, zero_smul, Matrix.zero_mul] at hmul
        have h00 := congr_fun₂ hmul 0 0
        simp at h00
      rw [hfront, Matrix.smul_mul, one_mul] at hmul
      calc U ^ k = c⁻¹ • (c • U ^ k) := by rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
        _ = ((-Complex.I) / c) • 1 := by rw [hmul, smul_smul, div_eq_inv_mul]
    rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
        m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne4 ⟨τ ^ 4, by
        rw [show U ^ 4 = (U ^ 1) ^ 4 by rw [← pow_mul], hpow, smul_pow, one_pow]⟩
    · exact hne4 ⟨τ ^ 2, by
        rw [show U ^ 4 = (U ^ 2) ^ 2 by rw [← pow_mul], hpow, smul_pow, one_pow]⟩
    · exact hne6 ⟨τ ^ 2, by
        rw [show U ^ 6 = (U ^ 3) ^ 2 by rw [← pow_mul], hpow, smul_pow, one_pow]⟩
    · exact hne4 ⟨τ, hpow⟩
    · have h15 : U ^ 12 * U ^ 3 = (U ^ 5) ^ 3 := by rw [← pow_add, ← pow_mul]
      rw [h12, hpow, Matrix.smul_mul, one_mul, smul_pow, one_pow] at h15
      have h3 : U ^ 3 = (Complex.I * τ ^ 3) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        calc U ^ 3 = Complex.I • ((-Complex.I) • U ^ 3) := by rw [smul_smul]; simp
          _ = Complex.I • (τ ^ 3 • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by rw [h15]
          _ = (Complex.I * τ ^ 3) • 1 := by rw [smul_smul]
      exact hne6 ⟨(Complex.I * τ ^ 3) ^ 2, by
        rw [show U ^ 6 = (U ^ 3) ^ 2 by rw [← pow_mul], h3, smul_pow, one_pow]⟩
    · exact hne6 ⟨τ, hpow⟩
    · have h5 := hcancel (k := 5) (c := τ) (by rw [← pow_add]; exact h12) hpow
      have h15 : U ^ 12 * U ^ 3 = (U ^ 5) ^ 3 := by rw [← pow_add, ← pow_mul]
      rw [h12, h5, Matrix.smul_mul, one_mul, smul_pow, one_pow] at h15
      have h3 : U ^ 3 = (Complex.I * ((-Complex.I) / τ) ^ 3) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        calc U ^ 3 = Complex.I • ((-Complex.I) • U ^ 3) := by rw [smul_smul]; simp
          _ = Complex.I • (((-Complex.I) / τ) ^ 3 • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by rw [h15]
          _ = (Complex.I * ((-Complex.I) / τ) ^ 3) • 1 := by rw [smul_smul]
      exact hne6 ⟨(Complex.I * ((-Complex.I) / τ) ^ 3) ^ 2, by
        rw [show U ^ 6 = (U ^ 3) ^ 2 by rw [← pow_mul], h3, smul_pow, one_pow]⟩
    · exact hne4 ⟨(-Complex.I) / τ, hcancel (k := 4) (c := τ) (by rw [← pow_add]; exact h12) hpow⟩
    · have h3 := hcancel (k := 3) (c := τ) (by rw [← pow_add]; exact h12) hpow
      exact hne6 ⟨((-Complex.I) / τ) ^ 2, by
        rw [show U ^ 6 = (U ^ 3) ^ 2 by rw [← pow_mul], h3, smul_pow, one_pow]⟩
    · have h2 := hcancel (k := 2) (c := τ) (by rw [← pow_add]; exact h12) hpow
      exact hne4 ⟨((-Complex.I) / τ) ^ 2, by
        rw [show U ^ 4 = (U ^ 2) ^ 2 by rw [← pow_mul], h2, smul_pow, one_pow]⟩
    · have h1 := hcancel (k := 1) (c := τ) (by rw [← pow_add]; exact h12) hpow
      exact hne4 ⟨((-Complex.I) / τ) ^ 4, by
        rw [show U ^ 4 = (U ^ 1) ^ 4 by rw [← pow_mul], h1, smul_pow, one_pow]⟩

/-- The canonical minimal quasi-period of `qktUnitary qktMu16` is `12`. -/
theorem quasiPeriod_qktUnitary_qktMu16 : quasiPeriod (qktUnitary qktMu16) = 12 :=
  hasQuasiPeriod_qktUnitary_qktMu16.eq_quasiPeriod.symm

end PositiveCaseMu16

/-! ### Negative Case `κ = 3π / 4` (`μ = qktMu32`, Non-Periodicity for All `n ≥ 1`) -/

section NegativeCaseMu32

private lemma units_conj_pow {d : ℕ} (u : GL (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) :
    (((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A *
        (u : Matrix (Fin d) (Fin d) ℂ)) ^ m =
      ((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A ^ m *
        (u : Matrix (Fin d) (Fin d) ℂ) := by
  induction m with
  | zero => simp [Matrix.mul_assoc]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih]
    simp only [Matrix.mul_assoc]
    have hmul : (u : Matrix (Fin d) (Fin d) ℂ) *
        (((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * (A * (u : Matrix (Fin d) (Fin d) ℂ))) =
        A * (u : Matrix (Fin d) (Fin d) ℂ) := by
      simp [← Matrix.mul_assoc]
    rw [hmul]

/-- For `κ = 3π / 4` (`μ = qktMu32`), any candidate minimal quasi-period `n` belongs to
`totientDivisorSet 768` (cardinality `182`, max `3570`). -/
theorem qktUnitary_qktMu32_period_mem_totientDivisorSet {n : ℕ}
    (hn : HasQuasiPeriod (qktUnitary qktMu32) n) :
    n ∈ totientDivisorSet 768 := by
  have hU_u : qktUnitary qktMu32 ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
    qktUnitary_mem_unitaryGroup (mem_unitary_complex_iff_exists_exp.mpr
      ⟨-(Real.pi / 16), by rw [qktMu32_def]; push_cast; rfl⟩)
  have hfin : FiniteDimensional ℚ (qktField qktMu32) :=
    Module.finite_of_finrank_pos (by rw [finrank_qktField_qktMu32]; decide)
  have hdvd := totient_period_dvd_factorial_mul_finrank (qktField qktMu32) hU_u
    (qktUnitary_hasEntriesIn qktMu32) hn
  rw [finrank_qktField_qktMu32] at hdvd
  norm_num [Nat.factorial] at hdvd
  exact (mem_totientDivisorSet_iff (by decide)).mpr ⟨hn.pos, hdvd⟩

private lemma qktMu32_pow_eight : qktMu32 ^ 8 = -Complex.I := by
  rw [qktMu32_def, ← Complex.exp_nat_mul]
  have harg : (8 : ℕ) * (-(Real.pi / 16) * Complex.I) =
      ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

/-- Concrete `n = 1` entanglement-entropy witness: evolving the symmetric product state
`|3/2, 3/2⟩ = symmetricProductDicke 1 0` by one step of `qktUnitary qktMu32` produces the
single-qubit reduced density matrix `![![1/2, 1/4], ![1/4, 1/2]]` of purity `5/8 < 1`. -/
theorem singleQubitReducedDensity_qktUnitary_qktMu32_one :
    singleQubitReducedDensity ((qktUnitary qktMu32) ^ 1 *ᵥ symmetricProductDicke 1 0) =
      Matrix.of ![![(1 / 2 : ℂ), (1 / 4 : ℂ)], ![(1 / 4 : ℂ), (1 / 2 : ℂ)]] := by
  have h8 : qktMu32 ^ 8 = -Complex.I := qktMu32_pow_eight
  have h9 : qktMu32 ^ 9 = -Complex.I * qktMu32 := by
    calc qktMu32 ^ 9 = qktMu32 ^ 8 * qktMu32 := by ring
      _ = -Complex.I * qktMu32 := by rw [h8]
  have hconj : starRingEnd ℂ qktMu32 = qktMu32⁻¹ := by
    rw [qktMu32_def, ← Complex.exp_conj, map_mul, Complex.conj_I, map_neg,
      map_div₀, map_ofNat, Complex.conj_ofReal, ← Complex.exp_neg]
    congr 1; ring
  have hstarA : starRingEnd ℂ qktA = qktA := by
    rw [qktA_def]
    exact Complex.conj_ofReal _
  have hne : qktMu32 ≠ 0 := by rw [qktMu32_def]; exact Complex.exp_ne_zero _
  have hne3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hinvB : (Real.sqrt 3 : ℂ)⁻¹ * qktB = qktA := by
    rw [qktB_def, qktA_def]; push_cast; field_simp [hne3]
  have hpsi1 : qktUnitary qktMu32 *ᵥ symmetricProductDicke 1 0 =
      ![qktA * qktMu32 ^ 9, qktB * qktMu32, qktB * qktMu32, qktA * qktMu32 ^ 9] := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, qktUnitary_def, qktKappa_def,
        qktAlpha_def, symmetricProductDicke_apply] <;>
      ring
  have hdicke : dickeIsometry *ᵥ (qktUnitary qktMu32 *ᵥ symmetricProductDicke 1 0) =
      fun p : Fin 2 × (Fin 2 × Fin 2) ↦
        if p = (0, (0, 0)) ∨ p = (1, (1, 1)) then qktA * qktMu32 ^ 9 else qktA * qktMu32 := by
    rw [hpsi1]
    ext ⟨i, j, k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, dickeIsometry_apply, ← mul_assoc, hinvB]
  rw [pow_one, singleQubitReducedDensity_def, hdicke]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.partialTraceRight_apply, Matrix.pureVecDensity_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, h9, hconj, hstarA] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp only [qktA_sq] <;>
    norm_num

/-- Entanglement-criterion sanity check (`main.tex:302`): `n = 1` is ruled out for
`qktUnitary qktMu32` because `singleQubitReducedDensity` has purity `5 / 8 < 1`. -/
theorem not_isQuasiPeriodicWith_qktUnitary_qktMu32_one :
    ¬ ∃ τ, IsQuasiPeriodicWith (qktUnitary qktMu32) 1 τ := by
  have hU : qktUnitary qktMu32 ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
    qktUnitary_mem_unitaryGroup (mem_unitary_complex_iff_exists_exp.mpr
      ⟨-(Real.pi / 16), by rw [qktMu32_def]; push_cast; rfl⟩)
  have hab : ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by norm_num
  refine not_isQuasiPeriodicWith_of_purity_lt_one hU hab ?_
  rw [singleQubitReducedDensity_qktUnitary_qktMu32_one, Matrix.purity_apply]
  have hmul :
      Matrix.of ![![(1 / 2 : ℂ), (1 / 4 : ℂ)], ![(1 / 4 : ℂ), (1 / 2 : ℂ)]] *
        Matrix.of ![![(1 / 2 : ℂ), (1 / 4 : ℂ)], ![(1 / 4 : ℂ), (1 / 2 : ℂ)]] =
        Matrix.of ![![(5 / 16 : ℂ), (1 / 4 : ℂ)], ![(1 / 4 : ℂ), (5 / 16 : ℂ)]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hmul, Matrix.trace_fin_two]
  norm_num

private lemma not_isIntegral_root_w_eq {w : ℂ} (hint : IsIntegral ℤ w)
    (hw : w ^ 2 + w = (3 / 2 : ℂ)) : False := by
  let P : ℚ[X] := Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (3 / 2 : ℚ)
  have haev : Polynomial.aeval w P = 0 := by
    simp only [P, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [hw]
    norm_num
  have hlin_deg :
      (Polynomial.X - Polynomial.C (3 / 2 : ℚ) : ℚ[X]).degree < ((2 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_sub_le _ _).trans_lt
      (max_lt (Polynomial.degree_X_le.trans_lt (by decide))
        (Polynomial.degree_C_le.trans_lt (by decide)))
  have hP_eq : P = Polynomial.X ^ 2 + (Polynomial.X - Polynomial.C (3 / 2 : ℚ)) := by
    simp only [P]; ring
  have hP_monic : P.Monic := by
    rw [hP_eq]
    exact Polynomial.monic_X_pow_add hlin_deg
  have hP_deg : P.natDegree = 2 := by
    have h1 : (Polynomial.X - Polynomial.C (3 / 2 : ℚ) : ℚ[X]).natDegree <
        (Polynomial.X ^ 2 : ℚ[X]).natDegree := by
      have h1' : (Polynomial.X - Polynomial.C (3 / 2 : ℚ) : ℚ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
      omega
    rw [hP_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_pow,
      Polynomial.natDegree_X, mul_one]
  have hintQ : IsIntegral ℚ w := hint.tower_top
  have hdvd : minpoly ℚ w ∣ P := minpoly.dvd ℚ w haev
  have hmin_pos : 0 < (minpoly ℚ w).natDegree := (minpoly.irreducible hintQ).natDegree_pos
  have hmin_le : (minpoly ℚ w).natDegree ≤ 2 :=
    hP_deg ▸ Polynomial.natDegree_le_of_dvd hdvd hP_monic.ne_zero
  have hfrac : minpoly ℚ w = (minpoly ℤ w).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (K := ℚ) (S := ℂ) hint
  rcases (by omega : (minpoly ℚ w).natDegree = 1 ∨ (minpoly ℚ w).natDegree = 2) with h1 | h2
  · have hdegZ : (minpoly ℤ w).natDegree = 1 := by
      rwa [hfrac, Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at h1
    have hm_eq := Polynomial.eq_X_add_C_of_natDegree_le_one hdegZ.le
    have hm_c1 : (minpoly ℤ w).coeff 1 = 1 := by
      simpa [← hdegZ] using (minpoly.monic hint).leadingCoeff
    rw [hm_c1, Polynomial.C_1, one_mul] at hm_eq
    have hw_int : w = -(((minpoly ℤ w).coeff 0 : ℤ) : ℂ) := by
      have haevZ : Polynomial.aeval w (minpoly ℤ w) = 0 := minpoly.aeval ℤ w
      rw [hm_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haevZ
      simpa using eq_neg_of_add_eq_zero_left haevZ
    rw [hw_int] at hw
    let m : ℤ := (minpoly ℤ w).coeff 0
    have hZ : 2 * ((-m) ^ 2 + (-m)) = 3 := by
      have hC : ((2 * ((-m) ^ 2 + (-m)) : ℤ) : ℂ) = ((3 : ℤ) : ℂ) := by
        push_cast; linear_combination 2 * hw
      exact Int.cast_injective hC
    omega
  · have hmin_eq : minpoly ℚ w = P :=
      (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hintQ) hP_monic hdvd
        (h2 ▸ hP_deg.le)).symm
    have hcoeff := congrArg (fun q : ℚ[X] ↦ q.coeff 0) (hmin_eq.symm.trans hfrac)
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, Polynomial.coeff_map,
      eq_intCast] at hcoeff
    norm_num at hcoeff
    have hZ : 2 * ((minpoly ℤ w).coeff 0) = -3 := by
      have hQ : ((2 * (minpoly ℤ w).coeff 0 : ℤ) : ℚ) = ((-3 : ℤ) : ℚ) := by
        push_cast; linear_combination -2 * hcoeff
      exact Int.cast_injective hQ
    omega

/-- **Exact non-periodicity for `κ = 3π / 4`** (`main.tex:302`): there is no `n ≥ 1` and
unit-modulus phase `τ` with `(qktUnitary qktMu32) ^ n = τ • 1`. -/
theorem not_isQuasiPeriodic_qktUnitary_qktMu32 : ¬ IsQuasiPeriodic (qktUnitary qktMu32) := by
  intro hqp
  rw [isQuasiPeriodic_iff] at hqp
  rcases hqp with ⟨n, τ, hqp⟩
  rw [isQuasiPeriodicWith_iff] at hqp
  rcases hqp with ⟨hn, _, hpow⟩
  let μ : ℂ := qktMu32
  let Utilde : Matrix (Fin 4) (Fin 4) ℂ := (μ⁻¹ ^ 5) • qktUnitary μ
  have hμ_ne : μ ≠ 0 := by dsimp [μ]; rw [qktMu32_def]; exact Complex.exp_ne_zero _
  have h4_sub : μ ^ 4 - μ⁻¹ ^ 4 = -Complex.I * Real.sqrt 2 := by
    have hm4 : μ ^ 4 = Complex.exp (-(Real.pi / 4) * Complex.I) := by
      dsimp [μ]; rw [qktMu32_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hi4 : μ⁻¹ ^ 4 = Complex.exp ((Real.pi / 4) * Complex.I) := by
      rw [inv_pow, hm4, ← Complex.exp_neg]; congr 1; ring
    have hneg : -(Real.pi / 4 : ℂ) * Complex.I = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hpos : (Real.pi / 4 : ℂ) * Complex.I = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hm4, hi4, hneg, hpos, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hdet : τ ^ 4 = μ ^ (20 * n) := by
    have h1 := congrArg Matrix.det hpow
    rw [Matrix.det_pow, det_qktUnitary, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
      mul_one, ← pow_mul] at h1
    exact h1.symm
  have hUtilde_pow : Utilde ^ (4 * n) = 1 := by
    dsimp [Utilde]
    rw [smul_pow, mul_comm 4 n, pow_mul, pow_mul (qktUnitary μ), hpow, smul_pow, one_pow,
      smul_smul, hdet, ← pow_mul, ← pow_mul, inv_pow,
      show 5 * (n * 4) = 20 * n by ring, inv_mul_cancel₀ (pow_ne_zero _ hμ_ne), one_smul]
  have h4n_pos : 0 < 4 * n := by omega
  have hdiag_ex : Utilde.IsDiagonalizable :=
    isDiagonalizable_of_pow_eq_smul h4n_pos one_ne_zero (by simpa using hUtilde_pow)
  rw [Matrix.isDiagonalizable_iff] at hdiag_ex
  obtain ⟨u, lam, hdiag⟩ := hdiag_ex
  let s : ℂ := lam 0
  have hs_pow : s ^ (4 * n) = 1 := by
    have hdiag_pow : (Matrix.diagonal lam) ^ (4 * n) = 1 := by
      rw [← hdiag, units_conj_pow, hUtilde_pow, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel,
        Units.val_one]
    simpa [Matrix.diagonal_pow, s] using congr_fun₂ hdiag_pow 0 0
  have hs_ne : s ≠ 0 :=
    fun h0 ↦ by rw [h0, zero_pow h4n_pos.ne'] at hs_pow; exact zero_ne_one hs_pow
  have hs_aev_U : Polynomial.eval (μ ^ 5 * s) (qktUnitary μ).charpoly = 0 := by
    have hdiag_U : ((u⁻¹ : GL (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) * qktUnitary μ *
        (u : Matrix (Fin 4) (Fin 4) ℂ) = Matrix.diagonal (fun i ↦ μ ^ 5 * lam i) := by
      calc ((u⁻¹ : GL (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) * qktUnitary μ *
            (u : Matrix (Fin 4) (Fin 4) ℂ)
          = μ ^ 5 • (((u⁻¹ : GL (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) * Utilde *
              (u : Matrix (Fin 4) (Fin 4) ℂ)) := by
            dsimp [Utilde]
            rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← mul_pow,
              mul_inv_cancel₀ hμ_ne, one_pow, one_smul]
        _ = μ ^ 5 • Matrix.diagonal lam := by rw [hdiag]
        _ = Matrix.diagonal (fun i ↦ μ ^ 5 * lam i) := by
            ext i j; by_cases hij : i = j <;> simp [hij]
    have hchar : (Matrix.diagonal (fun i ↦ μ ^ 5 * lam i)).charpoly = (qktUnitary μ).charpoly := by
      rw [← hdiag_U, Matrix.coe_units_inv u]
      exact Matrix.charpoly_units_conj' u (qktUnitary μ)
    rw [← hchar, Matrix.charpoly_diagonal, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [s])
  have hs_quartic : s ^ 4 + Complex.I * s ^ 3 - (1 / 2 : ℂ) * s ^ 2 - Complex.I * s + 1 = 0 := by
    rw [charpoly_qktUnitary_eq_292 μ] at hs_aev_U
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hs_aev_U
    have hM : 2 * qktA * (μ ^ 8 - 1) * μ = -Complex.I * μ ^ 5 := by
      have h2a : 2 * qktA = ((Real.sqrt 2 : ℂ))⁻¹ := by rw [qktA_def]; push_cast; ring
      have hfactor : (μ ^ 8 - 1) * μ = (μ ^ 4 - μ⁻¹ ^ 4) * μ ^ 5 := by field_simp [hμ_ne]
      have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
      rw [mul_assoc (2 * qktA) (μ ^ 8 - 1) μ, hfactor, h4_sub, ← mul_assoc, h2a]
      field_simp [hne2]
    have hM2 : 2 * qktA ^ 2 * (μ ^ 8 - 1) ^ 2 * μ ^ 2 = -(1 / 2 : ℂ) * μ ^ 10 := by
      have h1 : 4 * qktA ^ 2 * (μ ^ 8 - 1) ^ 2 * μ ^ 2 = -μ ^ 10 := by
        calc 4 * qktA ^ 2 * (μ ^ 8 - 1) ^ 2 * μ ^ 2 = (2 * qktA * (μ ^ 8 - 1) * μ) ^ 2 := by ring
          _ = (-Complex.I * μ ^ 5) ^ 2 := by rw [hM]
          _ = -μ ^ 10 := by rw [mul_pow, neg_sq, Complex.I_sq]; ring
      linear_combination (1 / 2 : ℂ) * h1
    have hprod : μ ^ 20 * (s ^ 4 + Complex.I * s ^ 3 - (1 / 2 : ℂ) * s ^ 2 - Complex.I * s + 1) =
        0 := by
      calc μ ^ 20 * (s ^ 4 + Complex.I * s ^ 3 - (1 / 2 : ℂ) * s ^ 2 - Complex.I * s + 1)
          = μ ^ 20 + (-Complex.I * μ ^ 5) * μ ^ 10 * (μ ^ 5 * s) +
              (-(1 / 2 : ℂ) * μ ^ 10) * (μ ^ 5 * s) ^ 2 -
              (-Complex.I * μ ^ 5) * (μ ^ 5 * s) ^ 3 + (μ ^ 5 * s) ^ 4 := by ring
        _ = μ ^ 20 + 2 * qktA * (μ ^ 8 - 1) * μ ^ 11 * (μ ^ 5 * s) +
              2 * qktA ^ 2 * (μ ^ 8 - 1) ^ 2 * μ ^ 2 * (μ ^ 5 * s) ^ 2 -
              2 * qktA * (μ ^ 8 - 1) * μ * (μ ^ 5 * s) ^ 3 + (μ ^ 5 * s) ^ 4 := by
            rw [← hM, ← hM2]; ring
        _ = 0 := hs_aev_U
    exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 20 hμ_ne)
  let w : ℂ := -Complex.I * (s - s⁻¹)
  have hs_int : IsIntegral ℤ s :=
    ⟨Polynomial.X ^ (4 * n) - 1, Polynomial.monic_X_pow_sub_C 1 h4n_pos.ne', by simp [hs_pow]⟩
  have hsi_int : IsIntegral ℤ s⁻¹ := by
    have hsi_eq : s⁻¹ = s ^ (4 * n - 1) := by
      have hk : 4 * n - 1 + 1 = 4 * n := by omega
      exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hk, hs_pow])
    rw [hsi_eq]
    exact hs_int.pow _
  have hI_int : IsIntegral ℤ Complex.I :=
    ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by decide), by simp⟩
  have hw_int : IsIntegral ℤ w := (hI_int.neg).mul (hs_int.sub hsi_int)
  have hw_eq : w ^ 2 + w = (3 / 2 : ℂ) := by
    have hdiv : (s ^ 4 + Complex.I * s ^ 3 - (1 / 2 : ℂ) * s ^ 2 - Complex.I * s + 1) *
        (s⁻¹) ^ 2 = 0 := by
      rw [hs_quartic, zero_mul]
    dsimp [w]
    calc (-Complex.I * (s - s⁻¹)) ^ 2 + -Complex.I * (s - s⁻¹)
        = (3 / 2 : ℂ) - (s ^ 4 + Complex.I * s ^ 3 - (1 / 2 : ℂ) * s ^ 2 - Complex.I * s + 1) *
            (s⁻¹) ^ 2 := by
          field_simp [hs_ne]; ring_nf; simp only [Complex.I_sq]; ring
      _ = 3 / 2 := by rw [hdiv, sub_zero]
  exact not_isIntegral_root_w_eq hw_int hw_eq

/-- Entrywise complex conjugation shows `qktUnitary (star μ)` is quasi-periodic iff
`qktUnitary μ` is quasi-periodic. -/
theorem qktUnitary_star_isQuasiPeriodic_iff (μ : ℂ) :
    IsQuasiPeriodic (qktUnitary (star μ)) ↔ IsQuasiPeriodic (qktUnitary μ) := by
  have hconj : ∀ ν : ℂ, (qktUnitary ν).map (starRingEnd ℂ) = qktUnitary (star ν) := by
    intro ν
    have hstarA : starRingEnd ℂ qktA = qktA := by rw [qktA_def]; exact Complex.conj_ofReal _
    have hstarB : starRingEnd ℂ qktB = qktB := by rw [qktB_def]; exact Complex.conj_ofReal _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qktUnitary_def, qktKappa_def, qktAlpha_def, Matrix.mul_apply, Fin.sum_univ_four,
        hstarA, hstarB]
  have hstep : ∀ ν : ℂ, IsQuasiPeriodic (qktUnitary ν) → IsQuasiPeriodic (qktUnitary (star ν)) := by
    intro ν h
    rw [isQuasiPeriodic_iff] at h
    rcases h with ⟨n, τ, hqp⟩
    rw [isQuasiPeriodicWith_iff] at hqp
    rcases hqp with ⟨hn, hτ, hpow⟩
    refine isQuasiPeriodic_iff.mpr
      ⟨n, star τ, isQuasiPeriodicWith_iff.mpr ⟨hn, Unitary.star_mem hτ, ?_⟩⟩
    have hm := congrArg (Matrix.map · (starRingEnd ℂ)) hpow
    rw [Matrix.map_pow, hconj ν] at hm
    rw [hm]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  exact ⟨fun h ↦ by simpa [star_star] using hstep (star μ) h, hstep μ⟩

/-- Non-periodicity also holds at `exp (2 * π * I / 32)` (the positive-sign convention printed in
`main.tex:302`). -/
theorem not_isQuasiPeriodic_qktUnitary_exp_two_pi_div_32 :
    ¬ IsQuasiPeriodic (qktUnitary (Complex.exp (2 * Real.pi * Complex.I / 32))) := by
  have hstar : star qktMu32 = Complex.exp (2 * Real.pi * Complex.I / 32) := by
    rw [qktMu32_def, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, map_neg,
      map_div₀, map_ofNat, Complex.conj_ofReal]
    congr 1; ring
  rw [← hstar, qktUnitary_star_isQuasiPeriodic_iff]
  exact not_isQuasiPeriodic_qktUnitary_qktMu32

/-- **Rational multiples of `π` do not guarantee exact recurrence** (`main.tex:303`): witnessed by
`q = 3 / 4` (`κ = 3π / 4`). -/
theorem exists_rat_mul_pi_not_quasiPeriodic :
    ∃ q : ℚ, ¬ IsQuasiPeriodic
      (qktUnitary (Complex.exp (-(((q : ℝ) * Real.pi) / 12) * Complex.I))) := by
  refine ⟨3 / 4, ?_⟩
  have hμ : Complex.exp (-((((3 / 4 : ℚ) : ℝ) * Real.pi) / 12) * Complex.I) = qktMu32 := by
    rw [qktMu32_def]; congr 1; push_cast; ring
  rw [hμ]
  exact not_isQuasiPeriodic_qktUnitary_qktMu32

end NegativeCaseMu32

end Papers.arxiv_2508_09933

end
