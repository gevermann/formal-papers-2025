module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narayan S Iyer, Shraddha Sharma,
   "Quantum-Kaniadakis entropy as a measure of quantum correlations through implicit bounds",
   arXiv:2510.07241 (v1), https://arxiv.org/abs/2510.07241v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07241.Defs
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Section 4 & Appendices A.3–A.4: Two-Qudit Isotropic and Werner States

This module formalizes Section 4 (`sn-article.tex:503-586`) and Appendices A.3–A.4
(`sn-article.tex:774-817`) of Narayan S Iyer and Shraddha Sharma,
*Quantum-Kaniadakis entropy as a measure of quantum correlations through implicit bounds*,
`arXiv:2510.07241v1` (`sn-article.tex`).

## Main definitions and results

1. **Section 4.1 & Appendix A.3 (`sn-article.tex:505-542`, `774-793`)**:
   - `isotropicState`: the $d \otimes d$ isotropic state $\rho_d^{\mathrm{iso}}(F)$ (eq. 38),
     with Hermitianness, unit trace, density-matrix characterization on $F \in [0,1]$, and
     maximally mixed marginals $d^{-1} I_d$.
   - `vonNeumannEntropy_isotropicState`, `condVonNeumannEntropy_isotropicState`,
     `kaniadakisEntropy_isotropicState` (Appendix A.3), and `condKaniadakisEntropy_isotropicState`
     (eq. 39 / Appendix A.3).
   - `fullyEntangledFraction_isotropicState` and `fullyEntangledFraction_isotropicState_of_ge`:
     exact variational formula $FEF(\rho_d^{\mathrm{iso}}) = \max(F, (1-F)/(d^2-1))$, paired with
     `counterexample_isotropicState_fef_lt_inv_sq` ($d = 3, F = 0$) for `sn-article.tex:511`.
   - `inv_lt_of_condKaniadakisEntropy_isotropicState_neg` and `theorem5_isotropicState_fef_bound`
     (Theorem 5, eq. 40), plus the full-rank $d = 4$ witness
     `exists_isotropicState_condKaniadakisEntropy_neg`.
2. **Section 4.2 & Appendix A.4 (`sn-article.tex:544-586`, `795-817`)**:
   - `swapMatrix` and `quditWerner` (eq. 41), with density-matrix characterization on
     $x \in [-1,1]$, marginals, and closed-form Kaniadakis entropies (eq. 44 / Appendix A.4).
   - `fullyEntangledFraction_quditWerner_of_ge`,
     `fullyEntangledFraction_quditWerner_of_even_of_le`, and
     `fullyEntangledFraction_quditWerner_of_odd_of_le` (eqs. 42–43), plus
     `counterexample_quditWerner_odd_denominator_typo` ($d = 3, x = -1$) for eq. (43).
   - `condKaniadakisEntropy_quditWerner_extreme` and `theorem6_quditWerner_fef_bound` (Theorem 6,
     eq. 45), paired with `condKaniadakisEntropy_quditWerner_two_neg_one_neg` ($d = 2, x = -1$)
     and `condKaniadakisEntropy_quditWerner_pos_of_three_le` ($d \ge 3$).

All results in this module depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07241

open scoped BigOperators ComplexOrder Kronecker Matrix

/-! ### 0. Functional Calculus on Orthogonal Hermitian Projectors -/

private lemma isHermitian_real_smul_complex {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (c : ℝ) : ((c : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

private lemma posSemidef_of_isHermitian_idempotent {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hP2 : P * P = P) : P.PosSemidef := by
  have hsq : Pᴴ * P = P := by rw [hP.eq, hP2]
  exact hsq ▸ Matrix.posSemidef_conjTranspose_mul_self P

private lemma isHermitian_idempotent_combo {ι : Type*} [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (a b : ℝ) :
    ((a : ℂ) • P + (b : ℂ) • ((1 : Matrix ι ι ℂ) - P)).IsHermitian :=
  (isHermitian_real_smul_complex hP a).add
    (isHermitian_real_smul_complex (Matrix.isHermitian_one.sub hP) b)

private lemma posSemidef_idempotent_combo {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hP2 : P * P = P) (a b : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    ((a : ℂ) • P + (b : ℂ) • ((1 : Matrix ι ι ℂ) - P)).PosSemidef := by
  have h1P_idem : ((1 : Matrix ι ι ℂ) - P) * ((1 : Matrix ι ι ℂ) - P) = 1 - P := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hP2, sub_self, sub_zero]
  have hP_psd := posSemidef_of_isHermitian_idempotent hP hP2
  have h1P_psd := posSemidef_of_isHermitian_idempotent (Matrix.isHermitian_one.sub hP) h1P_idem
  have hsmul (c : ℝ) (X : Matrix ι ι ℂ) : (c : ℂ) • X = c • X := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul, hsmul]
  exact (hP_psd.smul ha).add (h1P_psd.smul hb)

private lemma cfc_hermitian_idempotent_combo {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hP2 : P * P = P) (a b : ℝ) (f : ℝ → ℝ) :
    cfc f ((a : ℂ) • P + (b : ℂ) • ((1 : Matrix ι ι ℂ) - P)) =
      (f a : ℂ) • P + (f b : ℂ) • ((1 : Matrix ι ι ℂ) - P) := by
  let M : Matrix ι ι ℂ := (a : ℂ) • P + (b : ℂ) • ((1 : Matrix ι ι ℂ) - P)
  let N : Matrix ι ι ℂ := (f a : ℂ) • P + (f b : ℂ) • ((1 : Matrix ι ι ℂ) - P)
  have hM : M.IsHermitian := isHermitian_idempotent_combo hP a b
  have hmul_app (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
      (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
    ext k; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hcombo (c₁ c₂ : ℝ) (v : EuclideanSpace ℂ ι) :
      ((c₁ : ℂ) • P + (c₂ : ℂ) • ((1 : Matrix ι ι ℂ) - P)).toEuclideanLin v =
        (c₁ : ℂ) • P.toEuclideanLin v + (c₂ : ℂ) • (v - P.toEuclideanLin v) := by
    ext k; simp [Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.sub_mulVec, Complex.real_smul]
  have hbasis (j : ι) :
      (cfc f M).toEuclideanLin (hP.eigenvectorBasis j) =
        N.toEuclideanLin (hP.eigenvectorBasis j) := by
    let v := hP.eigenvectorBasis j
    let μ := hP.eigenvalues j
    have hv : P.toEuclideanLin v = (μ : ℂ) • v := hP.toEuclideanLin_eigenvectorBasis j
    have hv_ne : v ≠ 0 := hP.eigenvectorBasis.orthonormal.ne_zero j
    have hv2 : P.toEuclideanLin (P.toEuclideanLin v) = P.toEuclideanLin v := by
      rw [← hmul_app, hP2]
    rw [hv, map_smul, hv, smul_smul] at hv2
    have hμ_sq : μ * μ = μ := by exact_mod_cast smul_left_injective ℂ hv_ne hv2
    rcases (mul_eq_zero.mp (show μ * (μ - 1) = 0 by linarith)).imp id sub_eq_zero.mp with h0 | h1
    · have hv0 : P.toEuclideanLin v = 0 := by simp [hv, h0]
      have hMv : M.toEuclideanLin v = (b : ℂ) • v := by rw [hcombo, hv0]; simp
      have hNv : N.toEuclideanLin v = (f b : ℂ) • v := by rw [hcombo, hv0]; simp
      rw [hNv]
      exact hM.toEuclideanLin_cfc_apply_of_apply_eq_smul f hMv
    · have hv1 : P.toEuclideanLin v = v := by simp [hv, h1]
      have hMv : M.toEuclideanLin v = (a : ℂ) • v := by rw [hcombo, hv1]; simp
      have hNv : N.toEuclideanLin v = (f a : ℂ) • v := by rw [hcombo, hv1]; simp
      rw [hNv]
      exact hM.toEuclideanLin_cfc_apply_of_apply_eq_smul f hMv
  have hlin_eq : (cfc f M).toEuclideanLin = N.toEuclideanLin :=
    hP.eigenvectorBasis.toBasis.ext hbasis
  ext r s
  have hes := congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp r)
    (LinearMap.congr_fun hlin_eq (WithLp.toLp 2 (Pi.single s 1)))
  simpa [M, N, Matrix.toLpLin_apply, Matrix.mulVec_single_one] using hes

private lemma re_trace_cfc_posSemidef_idempotent_combo {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hP2 : P * P = P) (a b : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (f : ℝ → ℝ) :
    ((a : ℂ) • P + (b : ℂ) • ((1 : Matrix ι ι ℂ) - P)).PosSemidef ∧
      RCLike.re (cfc f ((a : ℂ) • P + (b : ℂ) • ((1 : Matrix ι ι ℂ) - P))).trace =
        RCLike.re P.trace * f a + ((Fintype.card ι : ℝ) - RCLike.re P.trace) * f b := by
  refine ⟨posSemidef_idempotent_combo hP hP2 a b ha hb, ?_⟩
  rw [cfc_hermitian_idempotent_combo hP hP2 a b f, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one]
  simp only [smul_eq_mul, RCLike.re_eq_complex_re, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.natCast_re]
  ring

private lemma qudit_dim_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < (d : ℝ) ∧ 0 < (d : ℝ) - 1 ∧ 0 < (d : ℝ) + 1 ∧ 0 < (d : ℝ) ^ 2 - 1 ∧
      0 < (d : ℝ) ^ 3 - (d : ℝ) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hd2_pos : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hd3_pos : 0 < (d : ℝ) ^ 3 - (d : ℝ) := by
    rw [show (d : ℝ) ^ 3 - (d : ℝ) = (d : ℝ) * ((d : ℝ) ^ 2 - 1) by ring]
    exact mul_pos hd_pos hd2_pos
  exact ⟨hd_pos, by linarith, by linarith, hd2_pos, hd3_pos⟩

/-! ### 1. Section 4.1 & Appendix A.3: Two-Qudit Isotropic State and Theorem 5 -/

/-- The $d \otimes d$ isotropic operator
$\rho_d^{\mathrm{iso}}(F) = F\,|\psi_d^+\rangle\langle\psi_d^+| +
\frac{1 - F}{d^2 - 1}\bigl(I_{d^2} - |\psi_d^+\rangle\langle\psi_d^+|\bigr)$. -/
def isotropicState (d : ℕ) (F : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (F : ℂ) • Matrix.maxEntangledProj (Fin d) +
    (((1 - F) / ((d : ℝ) ^ 2 - 1)) : ℂ) •
      ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - Matrix.maxEntangledProj (Fin d))

/-- Definitional expansion of `isotropicState`. -/
theorem isotropicState_def (d : ℕ) (F : ℝ) :
    isotropicState d F =
      (F : ℂ) • Matrix.maxEntangledProj (Fin d) +
        (((1 - F) / ((d : ℝ) ^ 2 - 1)) : ℂ) •
          ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - Matrix.maxEntangledProj (Fin d)) := by
  rfl

/-- Entrywise evaluation of `isotropicState`. -/
@[simp, grind =]
theorem isotropicState_apply (d : ℕ) (F : ℝ) (i j : Fin d × Fin d) :
    isotropicState d F i j =
      (F : ℂ) * Matrix.maxEntangledProj (Fin d) i j +
        (((1 - F) / ((d : ℝ) ^ 2 - 1)) : ℂ) *
          ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) i j -
            Matrix.maxEntangledProj (Fin d) i j) := by rfl

private lemma isotropicState_eq_real_combo (d : ℕ) (F : ℝ) :
    isotropicState d F =
      (F : ℂ) • Matrix.maxEntangledProj (Fin d) +
        (((1 - F) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) •
          ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - Matrix.maxEntangledProj (Fin d)) := by
  rw [isotropicState_def]; push_cast; rfl

/-- For every dimension $d$ and real parameter $F$, `isotropicState d F` is Hermitian. -/
theorem isHermitian_isotropicState (d : ℕ) (F : ℝ) : (isotropicState d F).IsHermitian := by
  rw [isotropicState_eq_real_combo]
  exact isHermitian_idempotent_combo Matrix.isHermitian_maxEntangledProj F _

/-- For $d \ge 2$, `isotropicState d F` has unit trace. -/
theorem trace_isotropicState {d : ℕ} (hd : 2 ≤ d) (F : ℝ) :
    (isotropicState d F).trace = 1 := by
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hd2_ne : ((d : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast (qudit_dim_pos hd).2.2.2.1.ne'
  rw [isotropicState_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_one, Matrix.isDensityMatrix_maxEntangledProj.trace]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, smul_eq_mul]
  push_cast; field_simp [hd2_ne]; ring

/-- For $d \ge 2$ and $F \in [0, 1]$, `isotropicState d F` is a genuine quantum density matrix. -/
theorem isDensityMatrix_isotropicState {d : ℕ} (hd : 2 ≤ d) {F : ℝ}
    (hF : F ∈ Set.Icc (0 : ℝ) 1) : (isotropicState d F).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨?_, trace_isotropicState hd F⟩
  rw [isotropicState_eq_real_combo]
  exact posSemidef_idempotent_combo Matrix.isHermitian_maxEntangledProj
    Matrix.maxEntangledProj_mul_self F ((1 - F) / ((d : ℝ) ^ 2 - 1)) hF.1
    (div_nonneg (sub_nonneg.mpr hF.2) (qudit_dim_pos hd).2.2.2.1.le)

/-- Left partial trace $\mathrm{Tr}_A(\rho_d^{\mathrm{iso}}) = d^{-1} I_d$ for $d \ge 2$. -/
theorem partialTraceLeft_isotropicState {d : ℕ} (hd : 2 ≤ d) (F : ℝ) :
    (isotropicState d F).partialTraceLeft = (d : ℂ)⁻¹ • 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (qudit_dim_pos hd).1.ne'
  have hd2_ne : ((d : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast (qudit_dim_pos hd).2.2.2.1.ne'
  have hsub :
      ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - Matrix.maxEntangledProj (Fin d)) =
        1 + (-1 : ℂ) • Matrix.maxEntangledProj (Fin d) := by
    rw [sub_eq_add_neg, neg_one_smul]
  rw [isotropicState_def, hsub, Matrix.partialTraceLeft_add, Matrix.partialTraceLeft_smul,
    Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_add, Matrix.partialTraceLeft_smul,
    Matrix.partialTraceLeft_one, Matrix.partialTraceLeft_maxEntangledProj]
  ext r s
  simp only [Fintype.card_fin, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    smul_eq_mul]
  by_cases hrs : r = s
  · subst hrs; simp only [Matrix.one_apply_eq]; push_cast; field_simp [hd_ne, hd2_ne]; ring
  · simp [Matrix.one_apply_ne hrs]

/-- Right partial trace $\mathrm{Tr}_B(\rho_d^{\mathrm{iso}}) = d^{-1} I_d$ for $d \ge 2$. -/
theorem partialTraceRight_isotropicState {d : ℕ} (hd : 2 ≤ d) (F : ℝ) :
    (isotropicState d F).partialTraceRight = (d : ℂ)⁻¹ • 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (qudit_dim_pos hd).1.ne'
  have hd2_ne : ((d : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast (qudit_dim_pos hd).2.2.2.1.ne'
  have hsub :
      ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - Matrix.maxEntangledProj (Fin d)) =
        1 + (-1 : ℂ) • Matrix.maxEntangledProj (Fin d) := by
    rw [sub_eq_add_neg, neg_one_smul]
  rw [isotropicState_def, hsub, Matrix.partialTraceRight_add, Matrix.partialTraceRight_smul,
    Matrix.partialTraceRight_smul, Matrix.partialTraceRight_add, Matrix.partialTraceRight_smul,
    Matrix.partialTraceRight_one, Matrix.partialTraceRight_maxEntangledProj]
  ext r s
  simp only [Fintype.card_fin, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    smul_eq_mul]
  by_cases hrs : r = s
  · subst hrs; simp only [Matrix.one_apply_eq]; push_cast; field_simp [hd_ne, hd2_ne]; ring
  · simp [Matrix.one_apply_ne hrs]

/-- Von Neumann entropy of the $d \otimes d$ isotropic density matrix for $d \ge 2$ and
$F \in [0, 1]$. -/
theorem vonNeumannEntropy_isotropicState {d : ℕ} (hd : 2 ≤ d) {F : ℝ}
    (hF : F ∈ Set.Icc (0 : ℝ) 1) :
    (isotropicState d F).vonNeumannEntropy =
      Real.negMulLog F + ((d : ℝ) ^ 2 - 1) * Real.negMulLog ((1 - F) / ((d : ℝ) ^ 2 - 1)) := by
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨_, htr⟩ := re_trace_cfc_posSemidef_idempotent_combo
    (Matrix.isHermitian_maxEntangledProj (m := Fin d)) Matrix.maxEntangledProj_mul_self
    F ((1 - F) / ((d : ℝ) ^ 2 - 1)) hF.1
    (div_nonneg (sub_nonneg.mpr hF.2) (qudit_dim_pos hd).2.2.2.1.le) Real.negMulLog
  rw [Matrix.vonNeumannEntropy_def, isotropicState_eq_real_combo, htr,
    (Matrix.isDensityMatrix_maxEntangledProj (m := Fin d)).re_trace]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, one_mul]; ring

/-- Conditional von Neumann entropy $S(A \mid B)_{\rho_d^{\mathrm{iso}}}$ for $d \ge 2$ and
$F \in [0, 1]$. -/
theorem condVonNeumannEntropy_isotropicState {d : ℕ} (hd : 2 ≤ d) {F : ℝ}
    (hF : F ∈ Set.Icc (0 : ℝ) 1) :
    Matrix.condKaniadakisEntropy 0 (isotropicState d F) =
      Real.negMulLog F +
        ((d : ℝ) ^ 2 - 1) * Real.negMulLog ((1 - F) / ((d : ℝ) ^ 2 - 1)) - Real.log d := by
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [Matrix.condKaniadakisEntropy_zero_param, vonNeumannEntropy_isotropicState hd hF,
    partialTraceLeft_isotropicState hd F]
  have hsmul : ((d : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      (Fintype.card (Fin d) : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext r s; simp [Complex.real_smul]
  rw [hsmul, Matrix.vonNeumannEntropy_inv_card_smul_one, Fintype.card_fin]

/-- Quantum Kaniadakis $\alpha$-entropy of the $d \otimes d$ isotropic density matrix for
$d \ge 2$, $F \in [0, 1]$, and $\alpha \neq 0$. -/
theorem kaniadakisEntropy_isotropicState {d : ℕ} (hd : 2 ≤ d) {F : ℝ}
    (hF : F ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : α ≠ 0) :
    (isotropicState d F).kaniadakisEntropy α =
      (2 * α)⁻¹ *
        (InformationTheory.kaniadakisKernel α F +
          ((d : ℝ) ^ 2 - 1) *
            InformationTheory.kaniadakisKernel α ((1 - F) / ((d : ℝ) ^ 2 - 1))) := by
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨_, htr⟩ := re_trace_cfc_posSemidef_idempotent_combo
    (Matrix.isHermitian_maxEntangledProj (m := Fin d)) Matrix.maxEntangledProj_mul_self
    F ((1 - F) / ((d : ℝ) ^ 2 - 1)) hF.1
    (div_nonneg (sub_nonneg.mpr hF.2) (qudit_dim_pos hd).2.2.2.1.le)
    (InformationTheory.kaniadakisKernel α)
  rw [Matrix.kaniadakisEntropy_of_ne_zero hα, isotropicState_eq_real_combo, htr,
    (Matrix.isDensityMatrix_maxEntangledProj (m := Fin d)).re_trace]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, one_mul]; ring

/-- Conditional quantum Kaniadakis $\alpha$-entropy $S_\alpha^{\mathcal{K}}(A \mid B)$ of the
$d \otimes d$ isotropic density matrix for $d \ge 2$, $F \in [0, 1]$, and $\alpha \neq 0$. -/
theorem condKaniadakisEntropy_isotropicState {d : ℕ} (hd : 2 ≤ d) {F : ℝ}
    (hF : F ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : α ≠ 0) :
    Matrix.condKaniadakisEntropy α (isotropicState d F) =
      (2 * α)⁻¹ *
        (InformationTheory.kaniadakisKernel α F +
          ((d : ℝ) ^ 2 - 1) *
            InformationTheory.kaniadakisKernel α ((1 - F) / ((d : ℝ) ^ 2 - 1)) -
          (d : ℝ) * InformationTheory.kaniadakisKernel α ((d : ℝ)⁻¹)) := by
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [Matrix.condKaniadakisEntropy_def, kaniadakisEntropy_isotropicState hd hF hα,
    partialTraceLeft_isotropicState hd F]
  have hsmul : ((d : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      (Fintype.card (Fin d) : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by simp
  rw [hsmul, Matrix.kaniadakisEntropy_inv_card_smul_one hα, Fintype.card_fin]; ring

/-- Explicit power-difference expansion of the conditional quantum Kaniadakis $\alpha$-entropy of
`isotropicState d F` on the strictly positive-eigenvalue interior $F \in (0, 1)$. -/
theorem condKaniadakisEntropy_isotropicState_of_mem_Ioo {d : ℕ} (hd : 2 ≤ d) {F : ℝ}
    (hF : F ∈ Set.Ioo (0 : ℝ) 1) {α : ℝ} (hα : α ≠ 0) :
    Matrix.condKaniadakisEntropy α (isotropicState d F) =
      (2 * α)⁻¹ *
        ((F ^ (1 - α) - F ^ (1 + α)) +
          ((d : ℝ) ^ 2 - 1) *
            (((1 - F) / ((d : ℝ) ^ 2 - 1)) ^ (1 - α) -
              ((1 - F) / ((d : ℝ) ^ 2 - 1)) ^ (1 + α)) -
          (d : ℝ) * (((d : ℝ)⁻¹) ^ (1 - α) - ((d : ℝ)⁻¹) ^ (1 + α))) := by
  rw [condKaniadakisEntropy_isotropicState hd ⟨hF.1.le, hF.2.le⟩ hα,
    InformationTheory.kaniadakisKernel_of_pos α hF.1,
    InformationTheory.kaniadakisKernel_of_pos α
      (div_pos (sub_pos.mpr hF.2) (qudit_dim_pos hd).2.2.2.1),
    InformationTheory.kaniadakisKernel_of_pos α (inv_pos.mpr (qudit_dim_pos hd).1)]

private lemma trace_localUnitaryBellProj_fin {d : ℕ} (hd : 1 ≤ d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (Matrix.localUnitaryBellProj U).trace = 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hUU : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hsum : (∑ p : Fin d × Fin d, U.1 p.1 p.2 * star (U.1 p.1 p.2)) = (U.1 * U.1ᴴ).trace := by
    rw [Fintype.sum_prod_type, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mul_apply]
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.localUnitaryBellProj_apply, Fintype.card_fin, mul_assoc]
  rw [← Finset.mul_sum, hsum, hUU, Matrix.trace_one, Fintype.card_fin, inv_mul_cancel₀ hd_ne]

private lemma re_trace_localUnitaryBellProj_mul_maxEntangledProj {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    RCLike.re ((Matrix.localUnitaryBellProj U * Matrix.maxEntangledProj (Fin d)).trace) =
      ‖U.1.trace‖ ^ 2 / (d : ℝ) ^ 2 := by
  have htr : (Matrix.localUnitaryBellProj U * Matrix.maxEntangledProj (Fin d)).trace =
      ((d : ℂ) ^ 2)⁻¹ * (U.1.trace * star U.1.trace) := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.localUnitaryBellProj_apply, Matrix.maxEntangledProj_apply, Fintype.card_fin]
    have hinner (i₁ i₂ : Fin d) :
        (∑ j₁ : Fin d, ∑ j₂ : Fin d, (d : ℂ)⁻¹ * U.1 i₁ i₂ * star (U.1 j₁ j₂) *
            (if j₁ = j₂ ∧ i₁ = i₂ then (d : ℂ)⁻¹ else 0)) =
          if i₁ = i₂ then ((d : ℂ) ^ 2)⁻¹ * U.1 i₁ i₁ * ∑ j : Fin d, star (U.1 j j) else 0 := by
      by_cases hi : i₁ = i₂
      · subst hi; simp only [and_true, ↓reduceIte]
        have hrow (j₁ : Fin d) :
            (∑ j₂ : Fin d, (d : ℂ)⁻¹ * U.1 i₁ i₁ * star (U.1 j₁ j₂) *
              if j₁ = j₂ then (d : ℂ)⁻¹ else 0) =
              ((d : ℂ) ^ 2)⁻¹ * U.1 i₁ i₁ * star (U.1 j₁ j₁) := by
          rw [Finset.sum_eq_single j₁]
          · simp; ring
          · intro j₂ _ hj₂; simp [hj₂.symm]
          · simp
        simp_rw [hrow, ← Finset.mul_sum]
      · simp [hi]
    have hout (i₁ : Fin d) :
        (∑ i₂ : Fin d, if i₁ = i₂ then ((d : ℂ) ^ 2)⁻¹ * U.1 i₁ i₁ *
            ∑ j : Fin d, star (U.1 j j) else 0) =
          ((d : ℂ) ^ 2)⁻¹ * U.1 i₁ i₁ * ∑ j : Fin d, star (U.1 j j) := by
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro i₂ _ hi₂; simp [hi₂.symm]
      · simp
    simp_rw [hinner, hout, ← Finset.sum_mul, ← Finset.mul_sum]
    simp [Matrix.trace, Matrix.diag, mul_assoc]
  rw [htr, Complex.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]
  have hcast : (((d : ℂ) ^ 2)⁻¹ * (RCLike.ofReal (‖U.1.trace‖ ^ 2) : ℂ)) =
      ((‖U.1.trace‖ ^ 2 / (d : ℝ) ^ 2 : ℝ) : ℂ) := by
    simp only [RCLike.ofReal_eq_complex_ofReal]; push_cast; ring
  rw [hcast, RCLike.re_eq_complex_re, Complex.ofReal_re]

/-- Exact local-unitary Bell overlap of `isotropicState d F` for $d \ge 2$. -/
theorem re_trace_localUnitaryBellProj_mul_isotropicState {d : ℕ} (hd : 2 ≤ d) (F : ℝ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    RCLike.re ((Matrix.localUnitaryBellProj U * isotropicState d F).trace) =
      (1 - F) / ((d : ℝ) ^ 2 - 1) +
        ((d : ℝ) ^ 2 * F - 1) / ((d : ℝ) ^ 2 - 1) * (‖U.1.trace‖ ^ 2 / (d : ℝ) ^ 2) := by
  have hd2_ne : (d : ℝ) ^ 2 - 1 ≠ 0 := (qudit_dim_pos hd).2.2.2.1.ne'
  have hre_mul (r : ℝ) (z : ℂ) : RCLike.re ((r : ℂ) * z) = r * RCLike.re z := by simp
  rw [isotropicState_eq_real_combo, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_sub, trace_localUnitaryBellProj_fin (by omega) U]
  simp only [smul_eq_mul, map_add, map_sub, hre_mul, RCLike.one_re,
    re_trace_localUnitaryBellProj_mul_maxEntangledProj]
  field_simp [hd2_ne]; ring

private lemma norm_trace_unitary_sq_div_sq_le_one {d : ℕ} (hd : 1 ≤ d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    ‖U.1.trace‖ ^ 2 / (d : ℝ) ^ 2 ≤ 1 := by
  have hd_pos : 0 < (d : ℝ) := by positivity [show 0 < d by omega]
  have hUU : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hdiag_le (i : Fin d) : ‖U.1 i i‖ ≤ 1 := by
    have hre := congrArg RCLike.re (congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i i) hUU)
    have hrow : ∑ j : Fin d, ‖U.1 i j‖ ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Complex.star_def, RCLike.mul_conj, ← Complex.ofReal_pow] using hre
    have hsq : ‖U.1 i i‖ ^ 2 ≤ 1 :=
      hrow ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖U.1 i j‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (U.1 i i)]
  have htr_norm : ‖U.1.trace‖ ≤ (d : ℝ) :=
    (norm_sum_le Finset.univ fun i ↦ U.1 i i).trans
      (by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hdiag_le i)
  exact (div_le_one (sq_pos_of_pos hd_pos)).mpr (by nlinarith [norm_nonneg U.1.trace])

private def cyclicShiftMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ if i.1 = (j.1 + 1) % d then 1 else 0

private lemma cyclicShiftMatrix_mem_unitaryGroup_and_trace {d : ℕ} (hd : 2 ≤ d) :
    cyclicShiftMatrix d ∈ Matrix.unitaryGroup (Fin d) ℂ ∧ (cyclicShiftMatrix d).trace = 0 := by
  have hprev (i : Fin d) : ((i.1 + d - 1) % d + 1) % d = i.1 := by
    rw [Nat.mod_add_mod, show i.1 + d - 1 + 1 = i.1 + d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]
  have hinj (j₁ j₂ : Fin d) (h : (j₁.1 + 1) % d = (j₂.1 + 1) % d) : j₁ = j₂ := by
    ext
    by_cases h1 : j₁.1 + 1 < d <;> by_cases h2 : j₂.1 + 1 < d
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
    · rw [Nat.mod_eq_of_lt h1, show j₂.1 + 1 = d by omega, Nat.mod_self] at h; omega
    · rw [show j₁.1 + 1 = d by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
    · omega
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, Finset.sum_eq_zero fun i _ ↦ ?_⟩
  · ext i k
    let p : Fin d := ⟨(i.1 + d - 1) % d, Nat.mod_lt _ (by omega)⟩
    have hp : (p.1 + 1) % d = i.1 := hprev i
    rw [Matrix.mul_apply, Finset.sum_eq_single p]
    · by_cases hik : i = k
      · subst hik; simp [cyclicShiftMatrix, hp]
      · have hne : k.1 ≠ i.1 := fun h ↦ hik (Fin.ext h.symm)
        simp [cyclicShiftMatrix, hp, hne, Matrix.one_apply_ne hik]
    · intro j _ hj
      have hij : i.1 ≠ (j.1 + 1) % d := fun heq ↦ hj (hinj j p (by rw [hp, heq]))
      simp [cyclicShiftMatrix, hij]
    · simp
  · have hne : i.1 ≠ (i.1 + 1) % d := by
      by_cases hi : i.1 + 1 < d
      · rw [Nat.mod_eq_of_lt hi]; omega
      · rw [show i.1 + 1 = d by omega, Nat.mod_self]; omega
    simp [Matrix.diag, cyclicShiftMatrix, hne]

/-- **Exact Variational FEF of the Two-Qudit Isotropic State**: for all $d \ge 2$ and
$F \in \mathbb{R}$, $FEF(\rho_d^{\mathrm{iso}}(F)) = \max\bigl(F, \frac{1 - F}{d^2 - 1}\bigr)$. -/
theorem fullyEntangledFraction_isotropicState {d : ℕ} (hd : 2 ≤ d) (F : ℝ) :
    (isotropicState d F).fullyEntangledFraction = max F ((1 - F) / ((d : ℝ) ^ 2 - 1)) := by
  have hd_pos := (qudit_dim_pos hd).1
  have hd2_ne := (qudit_dim_pos hd).2.2.2.1.ne'
  refine Matrix.fullyEntangledFraction_eq_of_le_of_exists (fun U ↦ ?_) ?_
  · rw [re_trace_localUnitaryBellProj_mul_isotropicState hd F U]
    let t : ℝ := ‖U.1.trace‖ ^ 2 / (d : ℝ) ^ 2
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := norm_trace_unitary_sq_div_sq_le_one (by omega) U
    rw [show (1 - F) / ((d : ℝ) ^ 2 - 1) + ((d : ℝ) ^ 2 * F - 1) / ((d : ℝ) ^ 2 - 1) * t =
      F * t + ((1 - F) / ((d : ℝ) ^ 2 - 1)) * (1 - t) by field_simp [hd2_ne]; ring]
    nlinarith [le_max_left F ((1 - F) / ((d : ℝ) ^ 2 - 1)),
      le_max_right F ((1 - F) / ((d : ℝ) ^ 2 - 1))]
  · rcases le_total ((1 - F) / ((d : ℝ) ^ 2 - 1)) F with hge | hle
    · refine ⟨1, ?_⟩
      rw [max_eq_left hge, re_trace_localUnitaryBellProj_mul_isotropicState hd F 1]
      simp only [OneMemClass.coe_one, Matrix.trace_one, Fintype.card_fin, Complex.norm_natCast,
        div_self (sq_pos_of_pos hd_pos).ne']
      field_simp [hd2_ne]; ring
    · obtain ⟨hC_u, hC_tr⟩ := cyclicShiftMatrix_mem_unitaryGroup_and_trace hd
      refine ⟨⟨cyclicShiftMatrix d, hC_u⟩, ?_⟩
      rw [max_eq_right hle, re_trace_localUnitaryBellProj_mul_isotropicState hd F]
      simp [hC_tr]

/-- On the regime $F \ge d^{-2}$, the fully entangled fraction of `isotropicState d F` equals $F$.
-/
theorem fullyEntangledFraction_isotropicState_of_ge {d : ℕ} (hd : 2 ≤ d) {F : ℝ}
    (hF : ((d : ℝ) ^ 2)⁻¹ ≤ F) :
    (isotropicState d F).fullyEntangledFraction = F := by
  rw [fullyEntangledFraction_isotropicState hd F, max_eq_left_iff]
  have hd_sq_pos : 0 < (d : ℝ) ^ 2 := sq_pos_of_pos (qudit_dim_pos hd).1
  have h1 : 1 ≤ (d : ℝ) ^ 2 * F := by
    have := mul_le_mul_of_nonneg_left hF hd_sq_pos.le
    rwa [mul_inv_cancel₀ hd_sq_pos.ne'] at this
  exact (div_le_iff₀ (qudit_dim_pos hd).2.2.2.1).mpr (by nlinarith)

/-- **Discrepancy Witness for Isotropic FEF Below $d^{-2}$**: at $d = 3$ and $F = 0$,
`isotropicState 3 0` is a genuine two-qutrit density matrix whose fully entangled fraction is
$\frac{1}{8} \neq 0 = F$. -/
theorem counterexample_isotropicState_fef_lt_inv_sq :
    (isotropicState 3 0).IsDensityMatrix ∧
      (isotropicState 3 0).fullyEntangledFraction = 8⁻¹ ∧
      (isotropicState 3 0).fullyEntangledFraction ≠ 0 := by
  have hfef : (isotropicState 3 0).fullyEntangledFraction = 8⁻¹ := by
    rw [fullyEntangledFraction_isotropicState (by decide) 0]; norm_num
  exact ⟨isDensityMatrix_isotropicState (by decide) ⟨le_rfl, zero_le_one⟩, hfef,
    by rw [hfef]; norm_num⟩

/-- Negativity of the conditional quantum Kaniadakis $\alpha$-entropy of `isotropicState d F`
($d \ge 2$, $F \in [0, 1]$, $\alpha > 0$) forces $F > d^{-1}$. -/
theorem inv_lt_of_condKaniadakisEntropy_isotropicState_neg {d : ℕ} (hd : 2 ≤ d) {F : ℝ}
    (hF : F ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α)
    (hneg : Matrix.condKaniadakisEntropy α (isotropicState d F) < 0) :
    (d : ℝ)⁻¹ < F := by
  by_contra hle
  push Not at hle
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  obtain ⟨hd_pos, _, _, hd2_pos, _⟩ := qudit_dim_pos hd
  have hc_pos : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd_pos
  let μ : ℝ := (1 - F) / ((d : ℝ) ^ 2 - 1)
  have hμ_mem : μ ∈ Set.Icc 0 (d : ℝ)⁻¹ :=
    ⟨div_nonneg (sub_nonneg.mpr hF.2) hd2_pos.le,
      (div_le_div_of_nonneg_right (by linarith [hF.1]) hd2_pos.le).trans
        (one_div ((d : ℝ) ^ 2 - 1) ▸ inv_anti₀ hd_pos (by nlinarith))⟩
  have hK_F := InformationTheory.kaniadakisKernel_ge_mul_of_mem_Icc hα.le hc_pos ⟨hF.1, hle⟩
  have hK_μ := mul_le_mul_of_nonneg_left
    (InformationTheory.kaniadakisKernel_ge_mul_of_mem_Icc hα.le hc_pos hμ_mem) hd2_pos.le
  have hFμ : F + ((d : ℝ) ^ 2 - 1) * μ = 1 := by simp only [μ]; field_simp [hd2_pos.ne']; ring
  have hsum_ge :
      (d : ℝ) * InformationTheory.kaniadakisKernel α (d : ℝ)⁻¹ ≤
        InformationTheory.kaniadakisKernel α F +
          ((d : ℝ) ^ 2 - 1) * InformationTheory.kaniadakisKernel α μ := by
    have hcomb :
        (InformationTheory.kaniadakisKernel α (d : ℝ)⁻¹ / (d : ℝ)⁻¹) *
            (F + ((d : ℝ) ^ 2 - 1) * μ) ≤
          InformationTheory.kaniadakisKernel α F +
            ((d : ℝ) ^ 2 - 1) * InformationTheory.kaniadakisKernel α μ := by linarith
    rwa [hFμ, mul_one, div_inv_eq_mul, mul_comm] at hcomb
  rw [condKaniadakisEntropy_isotropicState hd hF hα.ne'] at hneg
  have h2α : 0 ≤ (2 * α)⁻¹ := inv_nonneg.mpr (by positivity)
  linarith [mul_nonneg h2α (sub_nonneg.mpr hsum_ge)]

/-- Negativity of $S_\alpha^{\mathcal{K}}(A \mid B)$ on `isotropicState d F` ($d \ge 2$,
$F \in [0, 1]$, $\alpha > 0$) implies teleportation usefulness. -/
theorem isTeleportationUseful_of_condKaniadakisEntropy_isotropicState_neg {d : ℕ} (hd : 2 ≤ d)
    {F : ℝ} (hF : F ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α)
    (hneg : Matrix.condKaniadakisEntropy α (isotropicState d F) < 0) :
    IsTeleportationUseful (isotropicState d F) := by
  have hF_gt := inv_lt_of_condKaniadakisEntropy_isotropicState_neg hd hF hα hneg
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hinv_sq_le : ((d : ℝ) ^ 2)⁻¹ ≤ F :=
    (inv_anti₀ (qudit_dim_pos hd).1 (by nlinarith)).trans hF_gt.le
  rwa [isTeleportationUseful_iff, Fintype.card_fin,
    fullyEntangledFraction_isotropicState_of_ge hd hinv_sq_le]

/-- **Implicit FEF Bound for Negative Conditional Kaniadakis Entropy of Isotropic States**: if
$S_\alpha^{\mathcal{K}}(A \mid B)_{\rho_d^{\mathrm{iso}}(F)} < 0$ for $d \ge 2$, $F \in [0, 1]$,
and $\alpha > 0$, then $F > d^{-1} > d^{-2}$, $FEF(\rho_d^{\mathrm{iso}}(F)) = F$, and
$\hat{K}_\alpha(FEF(\rho_d^{\mathrm{iso}}(F))) +
(d^2 - 1)\hat{K}_\alpha(\min(F, \frac{1-F}{d^2-1})) < d\,\hat{K}_\alpha(d^{-1})$. -/
theorem theorem5_isotropicState_fef_bound {d : ℕ} (hd : 2 ≤ d) {F : ℝ}
    (hF : F ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α)
    (hneg : Matrix.condKaniadakisEntropy α (isotropicState d F) < 0) :
    InformationTheory.kaniadakisKernel α (isotropicState d F).fullyEntangledFraction +
        ((d : ℝ) ^ 2 - 1) *
          InformationTheory.kaniadakisKernel α (min F ((1 - F) / ((d : ℝ) ^ 2 - 1))) <
      (d : ℝ) * InformationTheory.kaniadakisKernel α ((d : ℝ)⁻¹) := by
  have hF_gt := inv_lt_of_condKaniadakisEntropy_isotropicState_neg hd hF hα hneg
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  obtain ⟨hd_pos, _, _, hd2_pos, _⟩ := qudit_dim_pos hd
  have hinv_sq_lt : ((d : ℝ) ^ 2)⁻¹ < F :=
    (inv_strictAnti₀ hd_pos (by nlinarith)).trans hF_gt
  have hmin : min F ((1 - F) / ((d : ℝ) ^ 2 - 1)) = (1 - F) / ((d : ℝ) ^ 2 - 1) := by
    refine min_eq_right ((div_le_iff₀ hd2_pos).mpr ?_)
    have h1 := mul_lt_mul_of_pos_left hinv_sq_lt (sq_pos_of_pos hd_pos)
    rw [mul_inv_cancel₀ (sq_pos_of_pos hd_pos).ne'] at h1
    nlinarith
  rw [fullyEntangledFraction_isotropicState_of_ge hd hinv_sq_lt.le, hmin]
  rw [condKaniadakisEntropy_isotropicState hd hF hα.ne'] at hneg
  have h2α : 0 < (2 * α)⁻¹ := inv_pos.mpr (by positivity)
  by_contra hge
  push Not at hge
  linarith [mul_nonneg h2α.le (sub_nonneg.mpr hge)]

/-- Piecewise formulation of the isotropic implicit FEF bound matching the two-branch eigenvalue
choice $\delta$: since negativity of $S_\alpha^{\mathcal{K}}(A \mid B)$ forces $F > d^{-2}$, the
branch $F < d^{-2}$ is vacuous and the piecewise bound holds unconditionally. -/
theorem theorem5_isotropicState_piecewise_fef_bound {d : ℕ} (hd : 2 ≤ d) {F : ℝ}
    (hF : F ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α)
    (hneg : Matrix.condKaniadakisEntropy α (isotropicState d F) < 0) :
    let δ :=
      if ((d : ℝ) ^ 2)⁻¹ ≤ F then min F ((1 - F) / ((d : ℝ) ^ 2 - 1))
      else max F ((1 - F) / ((d : ℝ) ^ 2 - 1))
    InformationTheory.kaniadakisKernel α (isotropicState d F).fullyEntangledFraction +
        ((d : ℝ) ^ 2 - 1) * InformationTheory.kaniadakisKernel α δ <
      (d : ℝ) * InformationTheory.kaniadakisKernel α ((d : ℝ)⁻¹) := by
  have hF_gt := inv_lt_of_condKaniadakisEntropy_isotropicState_neg hd hF hα hneg
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hinv_sq_le : ((d : ℝ) ^ 2)⁻¹ ≤ F :=
    (inv_anti₀ (qudit_dim_pos hd).1 (by nlinarith)).trans hF_gt.le
  dsimp only
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hinv_sq_le hnot]
  exact theorem5_isotropicState_fef_bound hd hF hα hneg

/-- **Full-Rank Intended-Domain Witness ($d = 4 > 2, \alpha \in (0, 1)$)**: at $d = 4$,
$F = (59/61)^2 \in (0, 1)$, and $\alpha = \frac{1}{2} \in (0, 1)$, `isotropicState 4 F` is a
strictly positive-eigenvalue density matrix with negative conditional Kaniadakis entropy. -/
theorem exists_isotropicState_condKaniadakisEntropy_neg :
    ∃ (d : ℕ) (F α : ℝ),
      2 < d ∧ F ∈ Set.Ioo (0 : ℝ) 1 ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (isotropicState d F).IsDensityMatrix ∧
      Matrix.condKaniadakisEntropy α (isotropicState d F) < 0 := by
  refine ⟨4, (59 / 61 : ℝ) ^ 2, 2⁻¹, by decide, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, isDensityMatrix_isotropicState (by decide) ⟨by norm_num,
      by norm_num⟩, ?_⟩
  have hsq_half (t : ℝ) (ht : 0 < t) :
      (t ^ 2) ^ (1 - (2⁻¹ : ℝ)) - (t ^ 2) ^ (1 + (2⁻¹ : ℝ)) = t - t ^ 3 := by
    have h1 : (t ^ 2) ^ (1 - (2⁻¹ : ℝ)) = t := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; norm_num
    have h2 : (t ^ 2) ^ (1 + (2⁻¹ : ℝ)) = t ^ 3 := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; norm_num
    rw [h1, h2]
  rw [condKaniadakisEntropy_isotropicState_of_mem_Ioo (by decide) ⟨by norm_num, by norm_num⟩
    (by norm_num)]
  push_cast
  rw [show (1 - (59 / 61 : ℝ) ^ 2) / ((4 : ℝ) ^ 2 - 1) = (4 / 61 : ℝ) ^ 2 by norm_num,
    show ((4 : ℝ)⁻¹) = (2⁻¹ : ℝ) ^ 2 by norm_num,
    hsq_half (59 / 61) (by norm_num), hsq_half (4 / 61) (by norm_num), hsq_half 2⁻¹ (by norm_num)]
  norm_num

/-! ### 2. Section 4.2 & Appendix A.4: Two-Qudit Werner State and Theorem 6 -/

/-- The bipartite swap (flip) operator $V$ on $\mathbb{C}^d \otimes \mathbb{C}^d$ satisfying
$V(|i, j\rangle) = |j, i\rangle$. -/
def swapMatrix (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun i j ↦ if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0

/-- Definitional expansion of `swapMatrix`. -/
theorem swapMatrix_def (d : ℕ) :
    swapMatrix d = Matrix.of fun i j ↦ if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `swapMatrix`. -/
@[simp, grind =]
theorem swapMatrix_apply (d : ℕ) (i j : Fin d × Fin d) :
    swapMatrix d i j = if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0 := by rfl

/-- The swap operator `swapMatrix d` is Hermitian. -/
theorem isHermitian_swapMatrix (d : ℕ) : (swapMatrix d).IsHermitian := by
  ext i j; simp [swapMatrix_apply, and_comm, eq_comm]

/-- The swap operator is an involution: $V^2 = I_{d^2}$. -/
@[simp, grind =]
theorem swapMatrix_mul_self (d : ℕ) : swapMatrix d * swapMatrix d = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (i₂, i₁)]
  · simp [swapMatrix_apply, Matrix.one_apply, Prod.ext_iff, and_comm]
  · rintro ⟨k₁, k₂⟩ _ hk
    simp [swapMatrix_apply, show ¬(i₁ = k₂ ∧ i₂ = k₁) from fun ⟨h1, h2⟩ ↦
      hk (Prod.ext h2.symm h1.symm)]
  · simp

/-- Trace of the swap operator: $\mathrm{Tr}(V) = d$. -/
@[simp, grind =]
theorem trace_swapMatrix (d : ℕ) : (swapMatrix d).trace = d := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  have hrow (i : Fin d) : (∑ j : Fin d, swapMatrix d (i, j) (i, j)) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [swapMatrix_apply]
    · intro j _ hj; simp [swapMatrix_apply, hj.symm]
    · simp
  simp_rw [Matrix.diag, hrow]; simp

/-- Left partial trace of the swap operator: $\mathrm{Tr}_A(V) = I_d$. -/
@[simp, grind =]
theorem partialTraceLeft_swapMatrix (d : ℕ) : (swapMatrix d).partialTraceLeft = 1 := by
  ext r s
  rw [Matrix.partialTraceLeft_apply, Finset.sum_eq_single s]
  · by_cases hrs : r = s
    · subst hrs; simp [swapMatrix_apply]
    · simp [swapMatrix_apply, hrs, Matrix.one_apply_ne hrs]
  · intro k _ hk; simp [swapMatrix_apply, hk]
  · simp

/-- Right partial trace of the swap operator: $\mathrm{Tr}_B(V) = I_d$. -/
@[simp, grind =]
theorem partialTraceRight_swapMatrix (d : ℕ) : (swapMatrix d).partialTraceRight = 1 := by
  ext r s
  rw [Matrix.partialTraceRight_apply, Finset.sum_eq_single s]
  · by_cases hrs : r = s
    · subst hrs; simp [swapMatrix_apply]
    · simp [swapMatrix_apply, hrs, Matrix.one_apply_ne hrs]
  · intro k _ hk; simp [swapMatrix_apply, hk]
  · simp

/-- The $d \otimes d$ two-qudit Werner operator
$\rho_d^{\mathrm{wer}}(x) = \frac{d - x}{d^3 - d} I_{d^2} + \frac{d x - 1}{d^3 - d} V$. -/
def quditWerner (d : ℕ) (x : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (((d : ℝ) - x) / ((d : ℝ) ^ 3 - (d : ℝ)) : ℂ) •
      (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
    (((d : ℝ) * x - 1) / ((d : ℝ) ^ 3 - (d : ℝ)) : ℂ) • swapMatrix d

/-- Definitional expansion of `quditWerner`. -/
theorem quditWerner_def (d : ℕ) (x : ℝ) :
    quditWerner d x =
      (((d : ℝ) - x) / ((d : ℝ) ^ 3 - (d : ℝ)) : ℂ) •
          (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
        (((d : ℝ) * x - 1) / ((d : ℝ) ^ 3 - (d : ℝ)) : ℂ) • swapMatrix d := by rfl

/-- Entrywise evaluation of `quditWerner`. -/
@[simp, grind =]
theorem quditWerner_apply (d : ℕ) (x : ℝ) (i j : Fin d × Fin d) :
    quditWerner d x i j =
      (((d : ℝ) - x) / ((d : ℝ) ^ 3 - (d : ℝ)) : ℂ) *
          (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) i j +
        (((d : ℝ) * x - 1) / ((d : ℝ) ^ 3 - (d : ℝ)) : ℂ) * swapMatrix d i j := by rfl

private lemma quditWerner_eq_real_smul (d : ℕ) (x : ℝ) :
    quditWerner d x =
      ((((d : ℝ) - x) / ((d : ℝ) ^ 3 - (d : ℝ)) : ℝ) : ℂ) •
          (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
        ((((d : ℝ) * x - 1) / ((d : ℝ) ^ 3 - (d : ℝ)) : ℝ) : ℂ) • swapMatrix d := by
  rw [quditWerner_def]; push_cast; rfl

private def symProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (2 : ℂ)⁻¹ • ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + swapMatrix d)

private lemma isHermitian_symProj (d : ℕ) : (symProj d).IsHermitian := by
  rw [symProj, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num]
  exact isHermitian_real_smul_complex (Matrix.isHermitian_one.add (isHermitian_swapMatrix d)) _

private lemma symProj_mul_self (d : ℕ) : symProj d * symProj d = symProj d := by
  simp only [symProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, swapMatrix_mul_self]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma re_trace_symProj (d : ℕ) :
    RCLike.re (symProj d).trace = ((d : ℝ) ^ 2 + (d : ℝ)) / 2 := by
  rw [symProj, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, trace_swapMatrix]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, smul_eq_mul]
  rw [show (2 : ℂ)⁻¹ * (((d : ℂ) * (d : ℂ)) + (d : ℂ)) =
    ((((d : ℝ) ^ 2 + (d : ℝ)) / 2 : ℝ) : ℂ) by push_cast; ring, RCLike.re_eq_complex_re,
    Complex.ofReal_re]

private lemma quditWerner_eq_symProj_combo {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    quditWerner d x =
      (((1 + x) / ((d : ℝ) ^ 2 + (d : ℝ)) : ℝ) : ℂ) • symProj d +
        (((1 - x) / ((d : ℝ) ^ 2 - (d : ℝ)) : ℝ) : ℂ) •
          ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - symProj d) := by
  obtain ⟨hd_pos, hd_sub, hd_add, _, _⟩ := qudit_dim_pos hd
  have hc1 :
      (1 + x) / ((d : ℝ) ^ 2 + (d : ℝ)) * 2⁻¹ + (1 - x) / ((d : ℝ) ^ 2 - (d : ℝ)) * 2⁻¹ =
        ((d : ℝ) - x) / ((d : ℝ) ^ 3 - (d : ℝ)) := by
    rw [show (d : ℝ) ^ 2 + (d : ℝ) = (d : ℝ) * ((d : ℝ) + 1) by ring,
      show (d : ℝ) ^ 2 - (d : ℝ) = (d : ℝ) * ((d : ℝ) - 1) by ring,
      show (d : ℝ) ^ 3 - (d : ℝ) = (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) + 1) by ring]
    field_simp [hd_pos.ne', hd_sub.ne', hd_add.ne']; ring
  have hc2 :
      (1 + x) / ((d : ℝ) ^ 2 + (d : ℝ)) * 2⁻¹ - (1 - x) / ((d : ℝ) ^ 2 - (d : ℝ)) * 2⁻¹ =
        ((d : ℝ) * x - 1) / ((d : ℝ) ^ 3 - (d : ℝ)) := by
    rw [show (d : ℝ) ^ 2 + (d : ℝ) = (d : ℝ) * ((d : ℝ) + 1) by ring,
      show (d : ℝ) ^ 2 - (d : ℝ) = (d : ℝ) * ((d : ℝ) - 1) by ring,
      show (d : ℝ) ^ 3 - (d : ℝ) = (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) + 1) by ring]
    field_simp [hd_pos.ne', hd_sub.ne', hd_add.ne']; ring
  have hc1_c :
      (((1 + x) / ((d : ℝ) ^ 2 + (d : ℝ)) : ℝ) : ℂ) * (2 : ℂ)⁻¹ +
          (((1 - x) / ((d : ℝ) ^ 2 - (d : ℝ)) : ℝ) : ℂ) * (2 : ℂ)⁻¹ =
        ((((d : ℝ) - x) / ((d : ℝ) ^ 3 - (d : ℝ)) : ℝ) : ℂ) := by
    rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num]; exact_mod_cast hc1
  have hc2_c :
      (((1 + x) / ((d : ℝ) ^ 2 + (d : ℝ)) : ℝ) : ℂ) * (2 : ℂ)⁻¹ -
          (((1 - x) / ((d : ℝ) ^ 2 - (d : ℝ)) : ℝ) : ℂ) * (2 : ℂ)⁻¹ =
        ((((d : ℝ) * x - 1) / ((d : ℝ) ^ 3 - (d : ℝ)) : ℝ) : ℂ) := by
    rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num]; exact_mod_cast hc2
  rw [quditWerner_eq_real_smul]
  ext i j
  simp only [symProj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination
    -((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) i j) * hc1_c - swapMatrix d i j * hc2_c

/-- For every dimension $d$ and real parameter $x$, `quditWerner d x` is Hermitian. -/
theorem isHermitian_quditWerner (d : ℕ) (x : ℝ) : (quditWerner d x).IsHermitian := by
  rw [quditWerner_eq_real_smul]
  exact (isHermitian_real_smul_complex Matrix.isHermitian_one _).add
    (isHermitian_real_smul_complex (isHermitian_swapMatrix d) _)

/-- For $d \ge 2$, `quditWerner d x` has unit trace. -/
theorem trace_quditWerner {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    (quditWerner d x).trace = 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (qudit_dim_pos hd).1.ne'
  have hd2_ne : ((d : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast (qudit_dim_pos hd).2.2.2.1.ne'
  rw [quditWerner_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    trace_swapMatrix]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, smul_eq_mul]
  push_cast
  rw [show (d : ℂ) ^ 3 - (d : ℂ) = (d : ℂ) * ((d : ℂ) ^ 2 - 1) by ring]
  field_simp [hd_ne, hd2_ne]; ring

/-- For $d \ge 2$ and $x \in [-1, 1]$, `quditWerner d x` is a genuine quantum density matrix. -/
theorem isDensityMatrix_quditWerner {d : ℕ} (hd : 2 ≤ d) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : (quditWerner d x).IsDensityMatrix := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2_add_pos : 0 < (d : ℝ) ^ 2 + (d : ℝ) := by nlinarith
  have hd2_sub_pos : 0 < (d : ℝ) ^ 2 - (d : ℝ) := by nlinarith
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨?_, trace_quditWerner hd x⟩
  rw [quditWerner_eq_symProj_combo hd x]
  exact posSemidef_idempotent_combo (isHermitian_symProj d) (symProj_mul_self d)
    ((1 + x) / ((d : ℝ) ^ 2 + (d : ℝ))) ((1 - x) / ((d : ℝ) ^ 2 - (d : ℝ)))
    (div_nonneg (by linarith [hx.1]) hd2_add_pos.le)
    (div_nonneg (by linarith [hx.2]) hd2_sub_pos.le)

/-- Left partial trace $\mathrm{Tr}_A(\rho_d^{\mathrm{wer}}) = d^{-1} I_d$ for $d \ge 2$. -/
theorem partialTraceLeft_quditWerner {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    (quditWerner d x).partialTraceLeft = (d : ℂ)⁻¹ • 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (qudit_dim_pos hd).1.ne'
  have hd2_ne : ((d : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast (qudit_dim_pos hd).2.2.2.1.ne'
  rw [quditWerner_def, Matrix.partialTraceLeft_add, Matrix.partialTraceLeft_smul,
    Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_one, partialTraceLeft_swapMatrix]
  ext r s
  simp only [Fintype.card_fin, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hrs : r = s
  · subst hrs; simp only [Matrix.one_apply_eq]; push_cast
    rw [show (d : ℂ) ^ 3 - (d : ℂ) = (d : ℂ) * ((d : ℂ) ^ 2 - 1) by ring]
    field_simp [hd_ne, hd2_ne]; ring
  · simp [Matrix.one_apply_ne hrs]

/-- Right partial trace $\mathrm{Tr}_B(\rho_d^{\mathrm{wer}}) = d^{-1} I_d$ for $d \ge 2$. -/
theorem partialTraceRight_quditWerner {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    (quditWerner d x).partialTraceRight = (d : ℂ)⁻¹ • 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (qudit_dim_pos hd).1.ne'
  have hd2_ne : ((d : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast (qudit_dim_pos hd).2.2.2.1.ne'
  rw [quditWerner_def, Matrix.partialTraceRight_add, Matrix.partialTraceRight_smul,
    Matrix.partialTraceRight_smul, Matrix.partialTraceRight_one, partialTraceRight_swapMatrix]
  ext r s
  simp only [Fintype.card_fin, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hrs : r = s
  · subst hrs; simp only [Matrix.one_apply_eq]; push_cast
    rw [show (d : ℂ) ^ 3 - (d : ℂ) = (d : ℂ) * ((d : ℂ) ^ 2 - 1) by ring]
    field_simp [hd_ne, hd2_ne]; ring
  · simp [Matrix.one_apply_ne hrs]

/-- Quantum Kaniadakis $\alpha$-entropy of the $d \otimes d$ Werner density matrix for $d \ge 2$,
$x \in [-1, 1]$, and $\alpha \neq 0$. -/
theorem kaniadakisEntropy_quditWerner {d : ℕ} (hd : 2 ≤ d) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) {α : ℝ} (hα : α ≠ 0) :
    (quditWerner d x).kaniadakisEntropy α =
      (2 * α)⁻¹ *
        ((((d : ℝ) ^ 2 + (d : ℝ)) / 2) *
            InformationTheory.kaniadakisKernel α ((1 + x) / ((d : ℝ) ^ 2 + (d : ℝ))) +
          (((d : ℝ) ^ 2 - (d : ℝ)) / 2) *
            InformationTheory.kaniadakisKernel α ((1 - x) / ((d : ℝ) ^ 2 - (d : ℝ)))) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2_add_pos : 0 < (d : ℝ) ^ 2 + (d : ℝ) := by nlinarith
  have hd2_sub_pos : 0 < (d : ℝ) ^ 2 - (d : ℝ) := by nlinarith
  obtain ⟨_, htr⟩ := re_trace_cfc_posSemidef_idempotent_combo
    (isHermitian_symProj d) (symProj_mul_self d)
    ((1 + x) / ((d : ℝ) ^ 2 + (d : ℝ))) ((1 - x) / ((d : ℝ) ^ 2 - (d : ℝ)))
    (div_nonneg (by linarith [hx.1]) hd2_add_pos.le)
    (div_nonneg (by linarith [hx.2]) hd2_sub_pos.le)
    (InformationTheory.kaniadakisKernel α)
  rw [Matrix.kaniadakisEntropy_of_ne_zero hα, quditWerner_eq_symProj_combo hd x, htr,
    re_trace_symProj]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring

/-- Conditional quantum Kaniadakis $\alpha$-entropy $S_\alpha^{\mathcal{K}}(A \mid B)$ of the
$d \otimes d$ Werner density matrix for $d \ge 2$, $x \in [-1, 1]$, and $\alpha \neq 0$. -/
theorem condKaniadakisEntropy_quditWerner {d : ℕ} (hd : 2 ≤ d) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) {α : ℝ} (hα : α ≠ 0) :
    Matrix.condKaniadakisEntropy α (quditWerner d x) =
      (2 * α)⁻¹ *
        ((((d : ℝ) ^ 2 + (d : ℝ)) / 2) *
            InformationTheory.kaniadakisKernel α ((1 + x) / ((d : ℝ) ^ 2 + (d : ℝ))) +
          (((d : ℝ) ^ 2 - (d : ℝ)) / 2) *
            InformationTheory.kaniadakisKernel α ((1 - x) / ((d : ℝ) ^ 2 - (d : ℝ))) -
          (d : ℝ) * InformationTheory.kaniadakisKernel α ((d : ℝ)⁻¹)) := by
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [Matrix.condKaniadakisEntropy_def, kaniadakisEntropy_quditWerner hd hx hα,
    partialTraceLeft_quditWerner hd x]
  have hsmul : ((d : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      (Fintype.card (Fin d) : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by simp
  rw [hsmul, Matrix.kaniadakisEntropy_inv_card_smul_one hα, Fintype.card_fin]; ring

private lemma trace_localUnitaryBellProj_mul_swapMatrix {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (Matrix.localUnitaryBellProj U * swapMatrix d).trace =
      (d : ℂ)⁻¹ * (U.1ᴴ * U.1ᵀ).trace := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  have hcell (i j : Fin d) :
      (Matrix.localUnitaryBellProj U * swapMatrix d) (i, j) (i, j) =
        (d : ℂ)⁻¹ * U.1 i j * star (U.1 j i) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (j, i)]
    · simp [Matrix.localUnitaryBellProj_apply, swapMatrix_apply]
    · rintro ⟨k₁, k₂⟩ _ hk
      simp [swapMatrix_apply, show ¬(k₁ = j ∧ k₂ = i) from fun ⟨h1, h2⟩ ↦ hk (Prod.ext h1 h2)]
    · simp
  simp_rw [Matrix.diag, hcell]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact local-unitary Bell overlap of `quditWerner d x` for $d \ge 2$. -/
theorem re_trace_localUnitaryBellProj_mul_quditWerner {d : ℕ} (hd : 2 ≤ d) (x : ℝ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    RCLike.re ((Matrix.localUnitaryBellProj U * quditWerner d x).trace) =
      ((d : ℝ) - x + ((d : ℝ) * x - 1) * ((d : ℝ)⁻¹ * RCLike.re (U.1ᴴ * U.1ᵀ).trace)) /
        ((d : ℝ) ^ 3 - (d : ℝ)) := by
  have hd3_ne : (d : ℝ) ^ 3 - (d : ℝ) ≠ 0 := (qudit_dim_pos hd).2.2.2.2.ne'
  have hre_mul (r : ℝ) (z : ℂ) : RCLike.re ((r : ℂ) * z) = r * RCLike.re z := by simp
  have hd_re (z : ℂ) : RCLike.re ((d : ℂ)⁻¹ * z) = (d : ℝ)⁻¹ * RCLike.re z := by
    rw [show (d : ℂ)⁻¹ = (((d : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]; simp
  rw [quditWerner_eq_real_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_localUnitaryBellProj_fin (by omega) U, trace_localUnitaryBellProj_mul_swapMatrix U]
  simp only [smul_eq_mul, map_add, hre_mul, RCLike.one_re, hd_re]
  field_simp [hd3_ne]

private lemma sum_norm_sq_unitary {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (∑ i : Fin d, ∑ j : Fin d, ‖U.1 i j‖ ^ 2) = (d : ℝ) := by
  have htr := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ RCLike.re M.trace)
    (Matrix.mem_unitaryGroup_iff.mp U.2)
  simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.star_def, RCLike.mul_conj,
    ← Complex.ofReal_pow] using htr

private lemma re_trace_conjTranspose_mul_transpose_eq_sum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    RCLike.re (Mᴴ * Mᵀ).trace =
      ∑ i : Fin d, ∑ j : Fin d, RCLike.re (star (M i j) * M j i) := by
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    map_sum]
  exact Finset.sum_comm

private lemma norm_add_sub_sq_complex (a b : ℂ) :
    (‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * RCLike.re (star a * b)) ∧
      (‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * RCLike.re (star a * b)) := by
  refine ⟨?_, ?_⟩ <;>
    (simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring)

private lemma re_trace_conjTranspose_mul_transpose_bounds {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    -(d : ℝ) ≤ RCLike.re (U.1ᴴ * U.1ᵀ).trace ∧ RCLike.re (U.1ᴴ * U.1ᵀ).trace ≤ (d : ℝ) := by
  have hswap : (∑ x : Fin d, ∑ y : Fin d, ‖U.1 y x‖ ^ 2) =
      ∑ x : Fin d, ∑ y : Fin d, ‖U.1 x y‖ ^ 2 := Finset.sum_comm
  have h_add : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖U.1 i j + U.1 j i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h_sub : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖U.1 i j - U.1 j i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp_rw [(norm_add_sub_sq_complex _ _).2, Finset.sum_add_distrib, ← Finset.mul_sum] at h_add
  simp_rw [(norm_add_sub_sq_complex _ _).1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at h_sub
  rw [hswap, sum_norm_sq_unitary U, ← re_trace_conjTranspose_mul_transpose_eq_sum] at h_add h_sub
  exact ⟨by linarith, by linarith⟩

private def signedInvolutionMatrix {d : ℕ} (σ : Fin d → Fin d) (s : Fin d → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ if j = σ i then s i else 0

private lemma signedInvolutionMatrix_mem_unitaryGroup_and_trace {d : ℕ}
    {σ : Fin d → Fin d} (hσ : Function.Involutive σ) {s : Fin d → ℂ}
    (hs : ∀ i, s i * star (s i) = 1) :
    signedInvolutionMatrix σ s ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      ((signedInvolutionMatrix σ s)ᴴ * (signedInvolutionMatrix σ s)ᵀ).trace =
        ∑ i : Fin d, star (s i) * s (σ i) := by
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i k
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · by_cases hik : i = k
      · subst hik
        simpa [signedInvolutionMatrix, Complex.star_def] using hs i
      · have hne : σ i ≠ σ k := fun h ↦ hik (by simpa [hσ i, hσ k] using congrArg σ h)
        simp [signedInvolutionMatrix, hne, Matrix.one_apply_ne hik]
    · intro j _ hj; simp [signedInvolutionMatrix, hj]
    · simp
  · rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (σ i)]
    · simp [signedInvolutionMatrix, hσ i]
    · intro j _ hj; simp [signedInvolutionMatrix, hj]
    · simp

/-- **Two-Qudit Werner FEF on $[d^{-1}, \infty)$**: for all $d \ge 2$ and $x \ge d^{-1}$,
$FEF(\rho_d^{\mathrm{wer}}(x)) = \frac{1 + x}{d(d + 1)}$. -/
theorem fullyEntangledFraction_quditWerner_of_ge {d : ℕ} (hd : 2 ≤ d) {x : ℝ}
    (hx : (d : ℝ)⁻¹ ≤ x) :
    (quditWerner d x).fullyEntangledFraction = (1 + x) / ((d : ℝ) * ((d : ℝ) + 1)) := by
  obtain ⟨hd_pos, hd_sub, hd_add, _, hd3_pos⟩ := qudit_dim_pos hd
  have hdx_nonneg : 0 ≤ (d : ℝ) * x - 1 := by
    have := mul_le_mul_of_nonneg_left hx hd_pos.le
    rw [mul_inv_cancel₀ hd_pos.ne'] at this; linarith
  have hsimp_alg :
      ((d : ℝ) - x + ((d : ℝ) * x - 1) * 1) / ((d : ℝ) ^ 3 - (d : ℝ)) =
        (1 + x) / ((d : ℝ) * ((d : ℝ) + 1)) := by
    rw [show (d : ℝ) ^ 3 - (d : ℝ) = (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) + 1) by ring]
    field_simp [hd_pos.ne', hd_sub.ne', hd_add.ne']; ring
  refine Matrix.fullyEntangledFraction_eq_of_le_of_exists (fun U ↦ ?_) ⟨1, ?_⟩
  · rw [re_trace_localUnitaryBellProj_mul_quditWerner hd x U, ← hsimp_alg]
    have hτ_le : (d : ℝ)⁻¹ * RCLike.re (U.1ᴴ * U.1ᵀ).trace ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (re_trace_conjTranspose_mul_transpose_bounds U).2
        (inv_nonneg.mpr hd_pos.le)
      rwa [inv_mul_cancel₀ hd_pos.ne'] at this
    exact div_le_div_of_nonneg_right (by nlinarith) hd3_pos.le
  · rw [re_trace_localUnitaryBellProj_mul_quditWerner hd x 1]
    simp only [OneMemClass.coe_one, Matrix.conjTranspose_one, Matrix.transpose_one,
      Matrix.mul_one, Matrix.trace_one, Fintype.card_fin, RCLike.natCast_re,
      inv_mul_cancel₀ hd_pos.ne']
    exact hsimp_alg

/-- **Two-Qudit Werner FEF on $(-\infty, d^{-1}]$ for Even $d$**: for all even $d \ge 2$ and
$x \le d^{-1}$, $FEF(\rho_d^{\mathrm{wer}}(x)) = \frac{1 - x}{d(d - 1)}$. -/
theorem fullyEntangledFraction_quditWerner_of_even_of_le {d : ℕ} (hd : 2 ≤ d)
    (heven : Even d) {x : ℝ} (hx : x ≤ (d : ℝ)⁻¹) :
    (quditWerner d x).fullyEntangledFraction = (1 - x) / ((d : ℝ) * ((d : ℝ) - 1)) := by
  obtain ⟨hd_pos, hd_sub, hd_add, _, hd3_pos⟩ := qudit_dim_pos hd
  have hdx_nonpos : (d : ℝ) * x - 1 ≤ 0 := by
    have := mul_le_mul_of_nonneg_left hx hd_pos.le
    rw [mul_inv_cancel₀ hd_pos.ne'] at this; linarith
  have hsimp_alg :
      ((d : ℝ) - x + ((d : ℝ) * x - 1) * (-1)) / ((d : ℝ) ^ 3 - (d : ℝ)) =
        (1 - x) / ((d : ℝ) * ((d : ℝ) - 1)) := by
    rw [show (d : ℝ) ^ 3 - (d : ℝ) = (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) + 1) by ring]
    field_simp [hd_pos.ne', hd_sub.ne', hd_add.ne']; ring
  have hd_mod : d % 2 = 0 := by obtain ⟨k, rfl⟩ := heven; omega
  let σ : Fin d → Fin d := fun i ↦ ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by
    split_ifs <;> omega⟩
  let s : Fin d → ℂ := fun i ↦ if i.1 % 2 = 0 then 1 else -1
  have hσ : Function.Involutive σ := fun i ↦ by ext; simp only [σ]; split_ifs <;> omega
  have hs (i : Fin d) : s i * star (s i) = 1 := by simp only [s]; split_ifs <;> simp
  obtain ⟨hW_unit, hW_tr⟩ := signedInvolutionMatrix_mem_unitaryGroup_and_trace hσ hs
  refine Matrix.fullyEntangledFraction_eq_of_le_of_exists (fun U ↦ ?_)
    ⟨⟨signedInvolutionMatrix σ s, hW_unit⟩, ?_⟩
  · rw [re_trace_localUnitaryBellProj_mul_quditWerner hd x U, ← hsimp_alg]
    have hτ_ge : -1 ≤ (d : ℝ)⁻¹ * RCLike.re (U.1ᴴ * U.1ᵀ).trace := by
      have := mul_le_mul_of_nonneg_left (re_trace_conjTranspose_mul_transpose_bounds U).1
        (inv_nonneg.mpr hd_pos.le)
      rwa [mul_neg, inv_mul_cancel₀ hd_pos.ne'] at this
    exact div_le_div_of_nonneg_right (by nlinarith) hd3_pos.le
  · rw [re_trace_localUnitaryBellProj_mul_quditWerner hd x]
    have hterm (i : Fin d) : star (s i) * s (σ i) = -1 := by
      simp only [s, σ]; split_ifs <;> (try omega) <;> simp
    have hre_W :
        RCLike.re ((signedInvolutionMatrix σ s)ᴴ * (signedInvolutionMatrix σ s)ᵀ).trace =
          -(d : ℝ) := by
      rw [hW_tr]; simp_rw [hterm]; simp
    rw [hre_W, mul_neg, inv_mul_cancel₀ hd_pos.ne']; exact hsimp_alg

private lemma odd_skew_re_trace_lower_bound {d : ℕ} (hodd : Odd d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    -(d : ℝ) + 2 ≤ RCLike.re (U.1ᴴ * U.1ᵀ).trace := by
  let S : Matrix (Fin d) (Fin d) ℂ := (2 : ℂ)⁻¹ • (U.1 + U.1ᵀ)
  let A : Matrix (Fin d) (Fin d) ℂ := (2 : ℂ)⁻¹ • (U.1 - U.1ᵀ)
  have hAdet : A.det = 0 := by
    have h1 : A.det = (-A).det := by
      rw [← A.det_transpose, show Aᵀ = -A by ext i j; simp [A]; ring]
    rw [Matrix.det_neg, Fintype.card_fin, hodd.neg_one_pow] at h1
    linear_combination h1 / 2
  obtain ⟨w, hw0, hAw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hAdet
  have hSw : S *ᵥ w = U.1 *ᵥ w := by
    rw [show U.1 = S + A by ext i j; simp [S, A]; ring, Matrix.add_mulVec, hAw, add_zero]
  have hUU : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hnorm_Uw : (∑ i : Fin d, ‖(U.1 *ᵥ w) i‖ ^ 2) = ∑ j : Fin d, ‖w j‖ ^ 2 := by
    have hdot : star (U.1 *ᵥ w) ⬝ᵥ (U.1 *ᵥ w) = star w ⬝ᵥ w := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU,
        Matrix.vecMul_one]
    have hl (v : Fin d → ℂ) : RCLike.re (star v ⬝ᵥ v) = ∑ j : Fin d, ‖v j‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm, Complex.star_def, RCLike.mul_conj]
      simp [← Complex.ofReal_pow]
    simpa [hl] using congrArg RCLike.re hdot
  have hcs_row (i : Fin d) :
      ‖(S *ᵥ w) i‖ ^ 2 ≤ (∑ j : Fin d, ‖S i j‖ ^ 2) * (∑ j : Fin d, ‖w j‖ ^ 2) := by
    have h1 : ‖(S *ᵥ w) i‖ ≤ ∑ j : Fin d, ‖S i j‖ * ‖w j‖ := by
      simp only [Matrix.mulVec, dotProduct]
      simpa only [norm_mul] using (norm_sum_le Finset.univ fun j ↦ S i j * w j)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖S i j‖) (fun j ↦ ‖w j‖))
  have hw_pos : 0 < ∑ j : Fin d, ‖w j‖ ^ 2 := by
    by_contra hle; push Not at hle
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖w j‖)).mp
      (le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    exact hw0 (funext fun j ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hall j (Finset.mem_univ j))))
  have hsum_le :
      ∑ j : Fin d, ‖w j‖ ^ 2 ≤
        (∑ i : Fin d, ∑ j : Fin d, ‖S i j‖ ^ 2) * (∑ j : Fin d, ‖w j‖ ^ 2) := by
    calc
      ∑ j : Fin d, ‖w j‖ ^ 2 = ∑ i : Fin d, ‖(S *ᵥ w) i‖ ^ 2 := by rw [hSw, hnorm_Uw]
      _ ≤ ∑ i : Fin d, (∑ j : Fin d, ‖S i j‖ ^ 2) * (∑ j : Fin d, ‖w j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hcs_row i
      _ = (∑ i : Fin d, ∑ j : Fin d, ‖S i j‖ ^ 2) * (∑ j : Fin d, ‖w j‖ ^ 2) := by
          rw [Finset.sum_mul]
  have hS_ge_one : 1 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖S i j‖ ^ 2 :=
    le_of_mul_le_mul_right (by simpa using hsum_le) hw_pos
  have hS_entry (i j : Fin d) :
      ‖S i j‖ ^ 2 =
        4⁻¹ * (‖U.1 i j‖ ^ 2 + ‖U.1 j i‖ ^ 2 + 2 * RCLike.re (star (U.1 i j) * U.1 j i)) := by
    rw [show ‖S i j‖ ^ 2 = 4⁻¹ * ‖U.1 i j + U.1 j i‖ ^ 2 by
      simp only [S, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, norm_smul,
        mul_pow]; norm_num, (norm_add_sub_sq_complex _ _).2]
  simp_rw [hS_entry, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hS_ge_one
  have hswap : (∑ x : Fin d, ∑ y : Fin d, ‖U.1 y x‖ ^ 2) =
      ∑ x : Fin d, ∑ y : Fin d, ‖U.1 x y‖ ^ 2 := Finset.sum_comm
  rw [hswap, sum_norm_sq_unitary U, ← re_trace_conjTranspose_mul_transpose_eq_sum] at hS_ge_one
  linarith

/-- **Two-Qudit Werner FEF on $(-\infty, d^{-1}]$ for Odd $d$**: for all odd $d \ge 2$ and
$x \le d^{-1}$, $FEF(\rho_d^{\mathrm{wer}}(x)) = \frac{d^2 - d^2 x + d x + d - 2}{d^2(d^2 - 1)}$.
-/
theorem fullyEntangledFraction_quditWerner_of_odd_of_le {d : ℕ} (hd : 2 ≤ d)
    (hodd : Odd d) {x : ℝ} (hx : x ≤ (d : ℝ)⁻¹) :
    (quditWerner d x).fullyEntangledFraction =
      ((d : ℝ) ^ 2 - (d : ℝ) ^ 2 * x + (d : ℝ) * x + (d : ℝ) - 2) /
        ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1)) := by
  obtain ⟨hd_pos, _, _, hd2_sub, hd3_pos⟩ := qudit_dim_pos hd
  have hdx_nonpos : (d : ℝ) * x - 1 ≤ 0 := by
    have := mul_le_mul_of_nonneg_left hx hd_pos.le
    rw [mul_inv_cancel₀ hd_pos.ne'] at this; linarith
  have hsimp_alg :
      ((d : ℝ) - x + ((d : ℝ) * x - 1) * ((d : ℝ)⁻¹ * (-(d : ℝ) + 2))) /
          ((d : ℝ) ^ 3 - (d : ℝ)) =
        ((d : ℝ) ^ 2 - (d : ℝ) ^ 2 * x + (d : ℝ) * x + (d : ℝ) - 2) /
          ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1)) := by
    rw [show (d : ℝ) ^ 3 - (d : ℝ) = (d : ℝ) * ((d : ℝ) ^ 2 - 1) by ring]
    field_simp [hd_pos.ne', hd2_sub.ne']; ring
  have hd_mod : d % 2 = 1 := by obtain ⟨k, rfl⟩ := hodd; omega
  let last : Fin d := ⟨d - 1, by omega⟩
  let σ : Fin d → Fin d := fun i ↦
    ⟨if i.1 = d - 1 then d - 1 else if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by
      split_ifs <;> omega⟩
  let s : Fin d → ℂ := fun i ↦ if i.1 = d - 1 then 1 else if i.1 % 2 = 0 then 1 else -1
  have hσ : Function.Involutive σ := fun i ↦ by ext; simp only [σ]; split_ifs <;> omega
  have hs (i : Fin d) : s i * star (s i) = 1 := by simp only [s]; split_ifs <;> simp
  obtain ⟨hW_unit, hW_tr⟩ := signedInvolutionMatrix_mem_unitaryGroup_and_trace hσ hs
  refine Matrix.fullyEntangledFraction_eq_of_le_of_exists (fun U ↦ ?_)
    ⟨⟨signedInvolutionMatrix σ s, hW_unit⟩, ?_⟩
  · rw [re_trace_localUnitaryBellProj_mul_quditWerner hd x U, ← hsimp_alg]
    have hmul_ge := mul_le_mul_of_nonneg_left (odd_skew_re_trace_lower_bound hodd U)
      (inv_nonneg.mpr hd_pos.le)
    exact div_le_div_of_nonneg_right (by nlinarith) hd3_pos.le
  · rw [re_trace_localUnitaryBellProj_mul_quditWerner hd x]
    have hterm_other (i : Fin d) (hi : i ≠ last) : star (s i) * s (σ i) = -1 := by
      have hi_val : i.1 ≠ d - 1 := fun h ↦ hi (Fin.ext h)
      simp only [s, σ, hi_val, ↓reduceIte]; split_ifs <;> (try omega) <;> simp
    have hsum_c : (∑ i : Fin d, star (s i) * s (σ i)) = (-(d : ℂ) + 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last),
        show star (s last) * s (σ last) = 1 by simp [s, σ, last],
        Finset.sum_congr rfl (fun i hi ↦ hterm_other i (Finset.ne_of_mem_erase hi))]
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ last),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d),
        Nat.cast_one]
      ring
    have hre_W :
        RCLike.re ((signedInvolutionMatrix σ s)ᴴ * (signedInvolutionMatrix σ s)ᵀ).trace =
          -(d : ℝ) + 2 := by rw [hW_tr, hsum_c]; simp
    rw [hre_W]; exact hsimp_alg

/-- **Discrepancy Witness for the Odd-Dimension Werner FEF Denominator**: at $d = 3$ and
$x = -1$, the antisymmetric two-qutrit Werner density matrix `quditWerner 3 (-1)` has exact fully
entangled fraction $\frac{2}{9} \le 1$, whereas the denominator $d(d-1)$ instead of $d^2(d^2-1)$
yields $\frac{8}{3} > 1$. -/
theorem counterexample_quditWerner_odd_denominator_typo :
    (quditWerner 3 (-1)).IsDensityMatrix ∧
      (quditWerner 3 (-1)).fullyEntangledFraction = 2 / 9 ∧
      ((3 : ℝ) ^ 2 - (3 : ℝ) ^ 2 * (-1) + (3 : ℝ) * (-1) + (3 : ℝ) - 2) /
          ((3 : ℝ) * ((3 : ℝ) - 1)) = 8 / 3 ∧
      (quditWerner 3 (-1)).fullyEntangledFraction ≠
        ((3 : ℝ) ^ 2 - (3 : ℝ) ^ 2 * (-1) + (3 : ℝ) * (-1) + (3 : ℝ) - 2) /
          ((3 : ℝ) * ((3 : ℝ) - 1)) := by
  have hfef : (quditWerner 3 (-1)).fullyEntangledFraction = 2 / 9 := by
    rw [fullyEntangledFraction_quditWerner_of_odd_of_le (by decide) (by decide) (by norm_num)]
    norm_num
  exact ⟨isDensityMatrix_quditWerner (by decide) ⟨le_rfl, by norm_num⟩, hfef, by norm_num,
    by rw [hfef]; norm_num⟩

/-- Closed-form expression for the conditional quantum Kaniadakis $\alpha$-entropy of
`quditWerner d x` in terms of $FEF(\rho_d^{\mathrm{wer}})$ at the extreme projector points
$x = 1$ (any $d \ge 2$) and $x = -1$ (even $d \ge 2$). -/
theorem condKaniadakisEntropy_quditWerner_extreme {d : ℕ} (hd : 2 ≤ d) {x α : ℝ}
    (hx : x = 1 ∨ (x = -1 ∧ Even d)) (hα : α ≠ 0) :
    Matrix.condKaniadakisEntropy α (quditWerner d x) =
      (2 * α)⁻¹ *
        (InformationTheory.kaniadakisKernel α (quditWerner d x).fullyEntangledFraction /
            (quditWerner d x).fullyEntangledFraction -
          InformationTheory.kaniadakisKernel α ((d : ℝ)⁻¹) / ((d : ℝ)⁻¹)) := by
  obtain ⟨hd_pos, hd_sub, hd_add, _, _⟩ := qudit_dim_pos hd
  rcases hx with rfl | ⟨rfl, heven⟩
  · have h1_ge : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hfef : (quditWerner d 1).fullyEntangledFraction = 2 / ((d : ℝ) * ((d : ℝ) + 1)) := by
      rw [fullyEntangledFraction_quditWerner_of_ge hd h1_ge]; ring
    rw [condKaniadakisEntropy_quditWerner hd ⟨by norm_num, le_rfl⟩ hα, hfef]
    simp only [sub_self, zero_div, InformationTheory.kaniadakisKernel_zero, mul_zero, add_zero]
    rw [show (1 + (1 : ℝ)) / ((d : ℝ) ^ 2 + (d : ℝ)) = 2 / ((d : ℝ) * ((d : ℝ) + 1)) by
      congr 1 <;> ring, div_inv_eq_mul]
    congr 1; field_simp [hd_pos.ne', hd_add.ne']
  · have hneg1_le : (-1 : ℝ) ≤ (d : ℝ)⁻¹ := by linarith [inv_nonneg.mpr hd_pos.le]
    have hfef : (quditWerner d (-1)).fullyEntangledFraction = 2 / ((d : ℝ) * ((d : ℝ) - 1)) := by
      rw [fullyEntangledFraction_quditWerner_of_even_of_le hd heven hneg1_le]; ring
    rw [condKaniadakisEntropy_quditWerner hd ⟨le_rfl, by norm_num⟩ hα, hfef,
      show (1 + (-1 : ℝ)) / ((d : ℝ) ^ 2 + (d : ℝ)) = 0 by ring,
      InformationTheory.kaniadakisKernel_zero, mul_zero, zero_add,
      show (1 - (-1 : ℝ)) / ((d : ℝ) ^ 2 - (d : ℝ)) = 2 / ((d : ℝ) * ((d : ℝ) - 1)) by
        congr 1 <;> ring, div_inv_eq_mul]
    congr 1; field_simp [hd_pos.ne', hd_sub.ne']

/-- Equivalence form of the extreme-point Werner implicit FEF bound for $d \ge 2$, $\alpha > 0$,
and $x = 1$ or $(x = -1 \wedge \mathrm{Even}\ d)$. -/
theorem theorem6_quditWerner_fef_bound_iff {d : ℕ} (hd : 2 ≤ d) {x α : ℝ}
    (hx : x = 1 ∨ (x = -1 ∧ Even d)) (hα : 0 < α) :
    Matrix.condKaniadakisEntropy α (quditWerner d x) < 0 ↔
      InformationTheory.kaniadakisKernel α (quditWerner d x).fullyEntangledFraction /
          (quditWerner d x).fullyEntangledFraction <
        InformationTheory.kaniadakisKernel α ((d : ℝ)⁻¹) / ((d : ℝ)⁻¹) := by
  rw [condKaniadakisEntropy_quditWerner_extreme hd hx hα.ne']
  have h2α : 0 < (2 * α)⁻¹ := inv_pos.mpr (by positivity)
  refine ⟨fun hneg ↦ ?_, fun hlt ↦ mul_neg_of_pos_of_neg h2α (sub_neg.mpr hlt)⟩
  by_contra hge; push Not at hge
  linarith [mul_nonneg h2α.le (sub_nonneg.mpr hge)]

/-- **Implicit FEF Bound for Extreme Two-Qudit Werner States**: for $d \ge 2$, $\alpha > 0$, and
either $x = 1$ or $(x = -1 \wedge \mathrm{Even}\ d)$, if
$S_\alpha^{\mathcal{K}}(A \mid B)_{\rho_d^{\mathrm{wer}}(x)} < 0$, then
$\frac{\hat{K}_\alpha(FEF(\rho_d^{\mathrm{wer}}))}{FEF(\rho_d^{\mathrm{wer}})} <
\frac{\hat{K}_\alpha(d^{-1})}{d^{-1}}$. -/
theorem theorem6_quditWerner_fef_bound {d : ℕ} (hd : 2 ≤ d) {x α : ℝ}
    (hx : x = 1 ∨ (x = -1 ∧ Even d)) (hα : 0 < α)
    (hneg : Matrix.condKaniadakisEntropy α (quditWerner d x) < 0) :
    InformationTheory.kaniadakisKernel α (quditWerner d x).fullyEntangledFraction /
        (quditWerner d x).fullyEntangledFraction <
      InformationTheory.kaniadakisKernel α ((d : ℝ)⁻¹) / ((d : ℝ)⁻¹) :=
  (theorem6_quditWerner_fef_bound_iff hd hx hα).mp hneg

/-- **Inhabitation Witness at $d = 2, x = -1$**: the two-qubit singlet state `quditWerner 2 (-1)`
has strictly negative conditional Kaniadakis entropy for every $\alpha > 0$ (in particular at
$\alpha = \frac{1}{2}$). -/
theorem condKaniadakisEntropy_quditWerner_two_neg_one_neg {α : ℝ} (hα : 0 < α) :
    Matrix.condKaniadakisEntropy α (quditWerner 2 (-1)) < 0 := by
  rw [theorem6_quditWerner_fef_bound_iff (by decide) (Or.inr ⟨rfl, by decide⟩) hα]
  have hfef : (quditWerner 2 (-1)).fullyEntangledFraction = 1 := by
    rw [fullyEntangledFraction_quditWerner_of_even_of_le (by decide) (by decide) (by norm_num)]
    norm_num
  rw [hfef, InformationTheory.kaniadakisKernel_one, zero_div]
  exact div_pos (InformationTheory.kaniadakisKernel_pos_of_Ioo hα (by norm_num) (by norm_num))
    (by norm_num)

/-- **Strict Positivity for $d \ge 3$ at Extreme Werner Points**: whenever $d \ge 3$,
$\alpha > 0$, and $x = 1 \vee (x = -1 \wedge \mathrm{Even}\ d)$, the fully entangled fraction
satisfies $0 < FEF(\rho_d^{\mathrm{wer}}(x)) < d^{-1}$ and hence
$S_\alpha^{\mathcal{K}}(A \mid B)_{\rho_d^{\mathrm{wer}}(x)} > 0$. -/
theorem condKaniadakisEntropy_quditWerner_pos_of_three_le {d : ℕ} (hd : 3 ≤ d) {x α : ℝ}
    (hx : x = 1 ∨ (x = -1 ∧ Even d)) (hα : 0 < α) :
    0 < Matrix.condKaniadakisEntropy α (quditWerner d x) := by
  have hd2 : 2 ≤ d := by omega
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hbounds :
      0 < (quditWerner d x).fullyEntangledFraction ∧
        (quditWerner d x).fullyEntangledFraction < (d : ℝ)⁻¹ := by
    rcases hx with rfl | ⟨rfl, heven⟩
    · have h1_ge : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      rw [fullyEntangledFraction_quditWerner_of_ge hd2 h1_ge]
      refine ⟨div_pos (by norm_num) (by nlinarith), ?_⟩
      rw [div_lt_iff₀ (by nlinarith), ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
      linarith
    · have hd4 : 4 ≤ d := by obtain ⟨k, rfl⟩ := heven; omega
      have hd4_real : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
      have hneg1_le : (-1 : ℝ) ≤ (d : ℝ)⁻¹ := by linarith [inv_nonneg.mpr hd_pos.le]
      rw [fullyEntangledFraction_quditWerner_of_even_of_le hd2 heven hneg1_le]
      refine ⟨div_pos (by norm_num) (by nlinarith), ?_⟩
      rw [div_lt_iff₀ (by nlinarith), ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
      linarith
  have hanti :=
    InformationTheory.kaniadakisKernel_div_self_strictAntiOn hα hbounds.1
      (inv_pos.mpr hd_pos) hbounds.2
  rw [condKaniadakisEntropy_quditWerner_extreme hd2 hx hα.ne']
  exact mul_pos (inv_pos.mpr (by positivity)) (sub_pos.mpr hanti)

end Papers.arxiv_2510_07241

end

end
