module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián P. Bustamante, Alessandra Celletti,
   Christoph Lhotka, "The dynamics of the spin-spin problem in Celestial Mechanics",
   arXiv:2510.21953, https://arxiv.org/abs/2510.21953, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108548. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21953.PotentialExpansion
public import Papers.arxiv_2510_21953.ResonantCoupling
public import Papers.arxiv_2510_21953.SpectralCriteria

/-!
# Equilibria and Linear Stability for the `(3:2, 3:2)` and `(1:1, 3:2)` Spin-Spin Resonances

Formalization of Section 6 (`\label{sec:res32}`, lines 669–761) of Adrián P. Bustamante,
Alessandra Celletti, and Christoph Lhotka, *The dynamics of the spin-spin problem in Celestial
Mechanics* (`CNSNS_2024.tex`, `arXiv:2510.21953`):

1. **`(3:2, 3:2)` resonance (`\eqref{diss32}`, `\eqref{eqnew}`, Proposition 4, lines 671–719)**:
   the averaged dissipative and conservative vector fields `res32Field` and `res32ConsField` on
   `Fin 2 ⊕ Fin 2 → ℝ`, connection to `avg_deriv_theta₁_coupling32` /
   `avg_deriv_theta₂_coupling32`, the four equilibria `(0, 0)`, `(0, π)`, `(π, 0)`, `(π, π)`,
   exact `HasFDerivAt` / `fderiv` identification with `conservativeSpinSpinMatrix` and
   `dissipativeSpinSpinMatrix`, and Proposition 4 (`res32_eigenvalues_re_zero` for `0 ≤ e`,
   `res32_eigenvalues_purelyImag` for `0 < e` and strictly triaxial bodies).
2. **Erratum counterexample for printed `\eqref{diss32}` / `\eqref{eqnew}` (lines 678, 695)**:
   `res32PrintedField` and `res32PrintedConsField` encode the literal printed `L₂ * sin φ₁`
   body-2 term, its `HasFDerivAt` linearization at `(0, 0, 0, 0)`, and
   `res32_printed_erratum_counterexample` on `asymmetricErratumBinary` ($a = 2$, $e = 1/50$,
   $\chi = 1$) proving $\alpha^2 - 4\beta < 0$ and existence of an eigenvalue $\mu$ with
   $\mathrm{Re}(\mu) > 0$.
3. **`(1:1, 3:2)` resonance (Propositions 5 and 6, lines 722–760)**:
   `res1132Field` and `res1132ConsField`, period-averaging correspondence, equilibria,
   `HasFDerivAt` / `fderiv` linearization (`\eqref{eq2}`), Proposition 5 spin-orbit stability
   (`res1132_spinOrbit_eigenvalues_re_zero`, `res1132_spinOrbit_eigenvalues_purelyImag`) and
   sharpness for $\sqrt{2/5} < e$ (`res1132_spinOrbit_instability_witness`,
   `res1132_spinOrbit_instability_physical_witness`), Proposition 6 spin-spin stability
   (`res1132_spinSpin_eigenvalues_re_zero`, `res1132_spinSpin_eigenvalues_purelyImag` with
   strict negativity of $a_1, a_2, b_1, b_2$), and `patroclusMenoetius_res32_and_res1132_witness`.

## Main declarations

- `(3:2, 3:2)` system: `Papers.arxiv_2510_21953.res32Field`,
  `Papers.arxiv_2510_21953.res32ConsField`,
  `Papers.arxiv_2510_21953.res32ConsField_equilibria`,
  `Papers.arxiv_2510_21953.res32ConsField_hasFDerivAt_zero`,
  `Papers.arxiv_2510_21953.res32_eigenvalues_re_zero`,
  `Papers.arxiv_2510_21953.res32_eigenvalues_purelyImag`.
- Printed `\eqref{diss32}` / `\eqref{eqnew}` erratum: `Papers.arxiv_2510_21953.res32PrintedField`,
  `Papers.arxiv_2510_21953.res32PrintedConsField`,
  `Papers.arxiv_2510_21953.res32PrintedConsField_hasFDerivAt_zero`,
  `Papers.arxiv_2510_21953.res32_printed_erratum_counterexample`.
- `(1:1, 3:2)` system: `Papers.arxiv_2510_21953.res1132Field`,
  `Papers.arxiv_2510_21953.res1132ConsField`,
  `Papers.arxiv_2510_21953.res1132ConsField_equilibria`,
  `Papers.arxiv_2510_21953.res1132ConsField_hasFDerivAt_zero`,
  `Papers.arxiv_2510_21953.res1132_spinOrbit_eigenvalues_re_zero`,
  `Papers.arxiv_2510_21953.res1132_spinOrbit_eigenvalues_purelyImag`,
  `Papers.arxiv_2510_21953.res1132_spinOrbit_instability_witness`,
  `Papers.arxiv_2510_21953.res1132_spinSpin_eigenvalues_re_zero`,
  `Papers.arxiv_2510_21953.res1132_spinSpin_eigenvalues_purelyImag`,
  `Papers.arxiv_2510_21953.patroclusMenoetius_res32_and_res1132_witness`.

## Source correspondence

Corresponds to `CNSNS_2024.tex` (`arXiv:2510.21953`), Section 6
(`\label{sec:res32}`, lines 669–761):
- Lines 671–708 (`\eqref{diss32}`, `\eqref{kappaelle}`, `\eqref{eqnew}`, Proposition 4):
  `res32Field`, `res32ConsField`, `res32ConsField_equilibria`, `res32ConsField_hasFDerivAt_zero`,
  `res32_eigenvalues_re_zero`, `res32_eigenvalues_purelyImag`.
- Lines 722–760 (`\eqref{eq2}`, Propositions 5 and 6): `res1132Field`, `res1132ConsField`,
  `res1132ConsField_equilibria`, `res1132ConsField_hasFDerivAt_zero`,
  `res1132_spinOrbit_eigenvalues_re_zero`, `res1132_spinOrbit_eigenvalues_purelyImag`,
  `res1132_spinOrbit_instability_witness`, `res1132_spinSpin_eigenvalues_re_zero`,
  `res1132_spinSpin_eigenvalues_purelyImag`, `patroclusMenoetius_res32_and_res1132_witness`.

## Formalization Notes

- In `\eqref{diss32}` and `\eqref{eqnew}` (`CNSNS_2024.tex` lines 678 and 695), the second
  `(3:2, 3:2)` equation prints $L_2 \sin(\varphi_1)$ where period averaging
  $\partial_{\theta_2} V_4$ (`avg_deriv_theta₂_coupling32`) produces $L_2 \sin(\varphi_2)$. This
  breaks symmetry $a_2 = b_1$ in the linearization at `(0, 0, 0, 0)`, so Proposition 4 fails for
  `\eqref{eqnew}` as printed: `res32_printed_erratum_counterexample` constructs
  `asymmetricErratumBinary` ($a = 2$, $e = 1/50$, $\chi = 1$) with $\alpha^2 - 4\beta < 0$ and a
  Krein-collision eigenvalue $\mathrm{Re}(\mu) > 0$, while Proposition 4 holds for the corrected
  system `res32ConsField`.
- Formalization note: at $e = 0$, the $O(e)$ and $O(e^2)$ coefficients in `\eqref{kappaelle}`
  (line 688) and the `(1:1, 3:2)` system (line 737) vanish, giving zero eigenvalues; hence
  `μ.re = 0` holds for `0 ≤ e`, whereas strict nonvanishing `μ.im ≠ 0` holds for `0 < e` and
  strictly triaxial bodies.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial

namespace Papers.arxiv_2510_21953

/-! ### 1. Shared Equilibria, Fréchet Linearization, and Spectral Helpers -/

private def spinSpinFieldCore
    (C₁ C₂ χ γ₁ γ₂ c₁ c₂ K₁ K₂ K₃ K₄ K₅ L₁ L₂s L₂c L₃ L₄ L₅ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) : Fin 2 ⊕ Fin 2 → ℝ
  | Sum.inl 0 => 2 / C₁ * x (Sum.inr 0)
  | Sum.inl 1 => 2 / C₂ * x (Sum.inr 1)
  | Sum.inr 0 =>
      -(K₁ * Real.sin (x (Sum.inl 0)) + χ * (K₂ * Real.sin (x (Sum.inl 0)) +
        K₃ * Real.sin (2 * x (Sum.inl 0)) + K₄ * Real.sin (x (Sum.inl 0) + x (Sum.inl 1)) +
        K₅ * Real.sin (x (Sum.inl 0) - x (Sum.inl 1)))) -
        γ₁ * (x (Sum.inr 0) / C₁ + c₁)
  | Sum.inr 1 =>
      -(L₁ * Real.sin (x (Sum.inl 1)) + χ * (L₂s * Real.sin (x (Sum.inl 1)) +
        L₂c * Real.sin (x (Sum.inl 0)) + L₃ * Real.sin (2 * x (Sum.inl 1)) +
        L₄ * Real.sin (x (Sum.inl 0) + x (Sum.inl 1)) -
        L₅ * Real.sin (x (Sum.inl 0) - x (Sum.inl 1)))) -
        γ₂ * (x (Sum.inr 1) / C₂ + c₂)

private lemma spinSpinFieldCore_eq_zero_of_sin_eq_zero
    {C₁ C₂ χ c₁ c₂ K₁ K₂ K₃ K₄ K₅ L₁ L₂s L₂c L₃ L₄ L₅ φ₁ φ₂ : ℝ}
    (hφ₁ : Real.sin φ₁ = 0) (hφ₂ : Real.sin φ₂ = 0) :
    spinSpinFieldCore C₁ C₂ χ 0 0 c₁ c₂ K₁ K₂ K₃ K₄ K₅ L₁ L₂s L₂c L₃ L₄ L₅
      (Sum.elim ![φ₁, φ₂] 0) = 0 := by
  have h21 : Real.sin (2 * φ₁) = 0 := by rw [Real.sin_two_mul, hφ₁]; ring
  have h22 : Real.sin (2 * φ₂) = 0 := by rw [Real.sin_two_mul, hφ₂]; ring
  have hadd : Real.sin (φ₁ + φ₂) = 0 := by rw [Real.sin_add, hφ₁, hφ₂]; ring
  have hsub : Real.sin (φ₁ - φ₂) = 0 := by rw [Real.sin_sub, hφ₁, hφ₂]; ring
  ext (i | i) <;> fin_cases i <;>
    simp [spinSpinFieldCore, hφ₁, hφ₂, h21, h22, hadd, hsub]

private lemma hasFDerivAt_sin_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) :
    HasFDerivAt (fun x : E ↦ Real.sin (L x)) L 0 := by
  have hsin : HasDerivAt Real.sin 1 (L 0) := by
    simpa [map_zero, Real.cos_zero] using Real.hasDerivAt_sin 0
  simpa [Function.comp_def, one_smul] using hsin.comp_hasFDerivAt 0 L.hasFDerivAt

private lemma proj_comp_toLin'_dissipative (C₁ C₂ γ₁ γ₂ a₁ b₁ a₂ b₂ : ℝ) :
    let L : (Fin 2 ⊕ Fin 2 → ℝ) →L[ℝ] (Fin 2 ⊕ Fin 2 → ℝ) :=
      (Matrix.toLin' (dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ b₁ a₂ b₂)).toContinuousLinearMap
    (ContinuousLinearMap.proj (Sum.inl 0)).comp L =
      (2 / C₁) • ContinuousLinearMap.proj (Sum.inr 0) ∧
    (ContinuousLinearMap.proj (Sum.inl 1)).comp L =
      (2 / C₂) • ContinuousLinearMap.proj (Sum.inr 1) ∧
    (ContinuousLinearMap.proj (Sum.inr 0)).comp L =
      a₁ • ContinuousLinearMap.proj (Sum.inl 0) + b₁ • ContinuousLinearMap.proj (Sum.inl 1) +
        (-γ₁ / C₁) • ContinuousLinearMap.proj (Sum.inr 0) ∧
    (ContinuousLinearMap.proj (Sum.inr 1)).comp L =
      a₂ • ContinuousLinearMap.proj (Sum.inl 0) + b₂ • ContinuousLinearMap.proj (Sum.inl 1) +
        (-γ₂ / C₂) • ContinuousLinearMap.proj (Sum.inr 1) := by
  intro L; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext v <;>
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul,
      dissipativeSpinSpinMatrix_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, zero_ne_one, one_ne_zero, ite_true, ite_false, zero_mul, add_zero, zero_add]

private lemma hasFDerivAt_spinSpinFieldCore_zero
    (C₁ C₂ χ γ₁ γ₂ c₁ c₂ K₁ K₂ K₃ K₄ K₅ L₁ L₂s L₂c L₃ L₄ L₅ : ℝ) :
    HasFDerivAt (spinSpinFieldCore C₁ C₂ χ γ₁ γ₂ c₁ c₂ K₁ K₂ K₃ K₄ K₅ L₁ L₂s L₂c L₃ L₄ L₅)
      (Matrix.toLin' (dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂
        (-(K₁ + χ * (K₂ + 2 * K₃ + K₄ + K₅))) (-χ * (K₄ - K₅))
        (-χ * (L₂c + L₄ - L₅)) (-(L₁ + χ * (L₂s + 2 * L₃ + L₄ + L₅))))).toContinuousLinearMap
      0 := by
  rw [hasFDerivAt_pi']
  obtain ⟨hp0, hp1, hq0, hq1⟩ := proj_comp_toLin'_dissipative C₁ C₂ γ₁ γ₂
    (-(K₁ + χ * (K₂ + 2 * K₃ + K₄ + K₅))) (-χ * (K₄ - K₅))
    (-χ * (L₂c + L₄ - L₅)) (-(L₁ + χ * (L₂s + 2 * L₃ + L₄ + L₅)))
  have hj0 : HasFDerivAt (fun x : Fin 2 ⊕ Fin 2 → ℝ ↦ x (Sum.inr 0))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr 0)) 0 := hasFDerivAt_apply _ _
  have hj1 : HasFDerivAt (fun x : Fin 2 ⊕ Fin 2 → ℝ ↦ x (Sum.inr 1))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr 1)) 0 := hasFDerivAt_apply _ _
  let p0 : (Fin 2 ⊕ Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Sum.inl 0)
  let p1 : (Fin 2 ⊕ Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Sum.inl 1)
  have hmk0 : ∀ h : 0 < 2, (⟨0, h⟩ : Fin 2) = 0 := fun _ ↦ rfl
  have hmk1 : ∀ h : 1 < 2, (⟨1, h⟩ : Fin 2) = 1 := fun _ ↦ rfl
  intro i; rcases i with i | i <;> fin_cases i
  · rw [hmk0, hp0]; simpa [spinSpinFieldCore] using hj0.const_mul (2 / C₁)
  · rw [hmk1, hp1]; simpa [spinSpinFieldCore] using hj1.const_mul (2 / C₂)
  · rw [hmk0, hq0]
    have hs1 := (hasFDerivAt_sin_clm p0).const_mul K₁
    have hs2 := (hasFDerivAt_sin_clm p0).const_mul K₂
    have hs3 := (hasFDerivAt_sin_clm ((2 : ℝ) • p0)).const_mul K₃
    have hs4 := (hasFDerivAt_sin_clm (p0 + p1)).const_mul K₄
    have hs5 := (hasFDerivAt_sin_clm (p0 - p1)).const_mul K₅
    have hsum := (hs1.add ((((hs2.add hs3).add hs4).add hs5).const_mul χ)).neg
    have hdamp := ((hj0.const_mul (1 / C₁)).add (hasFDerivAt_const c₁ 0)).const_mul γ₁
    convert hsum.sub hdamp using 1
    · ext x; simp [spinSpinFieldCore, p0, p1, div_eq_inv_mul]
    · ext v; simp [p0, p1, smul_eq_mul]; ring
  · rw [hmk1, hq1]
    have hs1 := (hasFDerivAt_sin_clm p1).const_mul L₁
    have hs2s := (hasFDerivAt_sin_clm p1).const_mul L₂s
    have hs2c := (hasFDerivAt_sin_clm p0).const_mul L₂c
    have hs3 := (hasFDerivAt_sin_clm ((2 : ℝ) • p1)).const_mul L₃
    have hs4 := (hasFDerivAt_sin_clm (p0 + p1)).const_mul L₄
    have hs5 := (hasFDerivAt_sin_clm (p0 - p1)).const_mul L₅
    have hsum := (hs1.add (((((hs2s.add hs2c).add hs3).add hs4).sub hs5).const_mul χ)).neg
    have hdamp := ((hj1.const_mul (1 / C₂)).add (hasFDerivAt_const c₂ 0)).const_mul γ₂
    convert hsum.sub hdamp using 1
    · ext x; simp [spinSpinFieldCore, p0, p1, div_eq_inv_mul]
    · ext v; simp [p0, p1, smul_eq_mul]; ring

private lemma toMatrix'_fderiv_of_hasFDerivAt
    {F : (Fin 2 ⊕ Fin 2 → ℝ) → (Fin 2 ⊕ Fin 2 → ℝ)}
    {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ}
    (hF : HasFDerivAt F (Matrix.toLin' M).toContinuousLinearMap 0) :
    LinearMap.toMatrix' (fderiv ℝ F 0).toLinearMap = M := by
  rw [hF.fderiv, LinearMap.coe_toContinuousLinearMap, LinearMap.toMatrix'_toLin']

private lemma coupled_re_zero_of_nonneg {C₁ C₂ K₁ K₂ K₃ L₁ L₂ L₃ p q : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃) {μ : ℂ}
    (hμ : ((conservativeSpinSpinMatrix C₁ C₂
      (-(K₁ + 1 * (K₂ + 2 * K₃ + p + q))) (-1 * (p - q))
      (-1 * (p - q)) (-(L₁ + 1 * (L₂ + 2 * L₃ + p + q)))).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot μ) : μ.re = 0 := by
  have hid : -(K₁ + 1 * (K₂ + 2 * K₃ + p + q)) * -(L₁ + 1 * (L₂ + 2 * L₃ + p + q)) -
      -1 * (p - q) * (-1 * (p - q)) =
      (K₁ + K₂ + 2 * K₃) * (L₁ + L₂ + 2 * L₃) +
        (K₁ + K₂ + 2 * K₃ + (L₁ + L₂ + 2 * L₃)) * (p + q) + 4 * p * q := by ring
  refine re_eq_zero_of_isRoot_conservativeSpinSpinMatrix_of_nonpos hC₁ hC₂
    (by linarith) (by linarith) ?_ (by nlinarith [sq_nonneg (p - q)]) hμ
  rw [hid]; positivity

private lemma coupled_purelyImag_of_pos {C₁ C₂ K₁ K₂ K₃ L₁ L₂ L₃ p q : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (hp : 0 < p) (hq : 0 < q)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hL₃ : 0 < L₃) {μ : ℂ}
    (hμ : ((conservativeSpinSpinMatrix C₁ C₂
      (-(K₁ + 1 * (K₂ + 2 * K₃ + p + q))) (-1 * (p - q))
      (-1 * (p - q)) (-(L₁ + 1 * (L₂ + 2 * L₃ + p + q)))).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot μ) : μ.re = 0 ∧ μ.im ≠ 0 := by
  have hid : -(K₁ + 1 * (K₂ + 2 * K₃ + p + q)) * -(L₁ + 1 * (L₂ + 2 * L₃ + p + q)) -
      -1 * (p - q) * (-1 * (p - q)) =
      (K₁ + K₂ + 2 * K₃) * (L₁ + L₂ + 2 * L₃) +
        (K₁ + K₂ + 2 * K₃ + (L₁ + L₂ + 2 * L₃)) * (p + q) + 4 * p * q := by ring
  refine re_eq_zero_and_im_ne_zero_of_isRoot_conservativeSpinSpinMatrix_of_neg hC₁ hC₂
    (by linarith) (by linarith) ?_ (by nlinarith [sq_nonneg (p - q)]) hμ
  rw [hid]; positivity

private lemma sq_lt_of_nonneg_of_lt_sqrt {e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r)
    (hlt : e < Real.sqrt r) : e ^ 2 < r := by
  calc e ^ 2 < Real.sqrt r ^ 2 := by nlinarith [Real.sqrt_nonneg r]
    _ = r := Real.sq_sqrt hr

private lemma sq_gt_of_sqrt_lt {e r : ℝ} (hr : 0 ≤ r) (hgt : Real.sqrt r < e) : r < e ^ 2 := by
  calc r = Real.sqrt r ^ 2 := (Real.sq_sqrt hr).symm
    _ < e ^ 2 := by nlinarith [Real.sqrt_nonneg r]

private lemma sq_lt_inv_eleven {e : ℝ} (he : 0 ≤ e) (hlt : e < 1 / Real.sqrt 11) :
    e ^ 2 < 1 / 11 := by
  have h11 : Real.sqrt (1 / 11 : ℝ) = 1 / Real.sqrt 11 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  exact sq_lt_of_nonneg_of_lt_sqrt he (by norm_num) (h11.symm ▸ hlt)


private lemma coupling32_L45 (P : BinaryEllipsoids) (G a e : ℝ) :
    (coupling32 P G a e).L₄ = (coupling32 P G a e).K₄ ∧
      (coupling32 P G a e).L₅ = (coupling32 P G a e).K₅ := by
  simp [coupling32_L₄, coupling32_K₄, coupling32_L₅, coupling32_K₅]
private lemma coupling1132_L45 (P : BinaryEllipsoids) (G a e : ℝ) :
    (coupling1132 P G a e).L₄ = (coupling1132 P G a e).K₄ ∧
      (coupling1132 P G a e).L₅ = (coupling1132 P G a e).K₅ := by
  simp [coupling1132_L₄, coupling1132_K₄, coupling1132_L₅, coupling1132_K₅]

private lemma coupling1132_nonneg_of_lt_inv_eleven (P : BinaryEllipsoids) {G a e : ℝ}
    (hG : 0 < G) (ha : 0 < a) (he0 : 0 ≤ e) (he : e < 1 / Real.sqrt 11) :
    0 ≤ (coupling1132 P G a e).K₁ ∧ 0 ≤ (coupling1132 P G a e).K₂ ∧
      0 ≤ (coupling1132 P G a e).K₃ ∧ 0 ≤ (coupling1132 P G a e).K₄ ∧
      0 ≤ (coupling1132 P G a e).K₅ ∧ 0 ≤ (coupling1132 P G a e).L₁ ∧
      0 ≤ (coupling1132 P G a e).L₂ ∧ 0 ≤ (coupling1132 P G a e).L₃ := by
  have hM₁ := P.M₁_pos; have hM₂ := P.M₂_pos
  have hd₁ := P.d₁_nonneg; have hd₂ := P.d₂_nonneg
  have hq₁ := le_trans hd₁ P.d₁_le_q₁; have hq₂ := le_trans hd₂ P.d₂_le_q₂
  have he2 : e ^ 2 < 1 / 11 := sq_lt_inv_eleven he0 he
  simp only [coupling1132_K₁, coupling1132_K₂, coupling1132_K₃, coupling1132_K₄,
    coupling1132_K₅, coupling1132_L₁, coupling1132_L₂, coupling1132_L₃]
  exact ⟨mul_nonneg (by positivity) (by linarith), by positivity,
    mul_nonneg (by positivity) (by linarith), by positivity, by positivity,
    by positivity, by positivity, by positivity⟩

/-! ### 2. `(3:2, 3:2)` Resonance Vector Field, Equilibria, and Linearization -/

/-- Averaged dissipative/conservative vector field for the `(3:2, 3:2)` Keplerian spin-spin
resonance on `(φ₁, φ₂, J₁, J₂) : Fin 2 ⊕ Fin 2 → ℝ`, using the period-averaged body-2 torque
(`L₂ * sin φ₂`, matching `avg_deriv_theta₂_coupling32`). -/
def res32Field (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim ![2 / P.C₁ * x (Sum.inr 0), 2 / P.C₂ * x (Sum.inr 1)]
    ![-(coupling32 P G a e).torque₁ χ (x (Sum.inl 0)) (x (Sum.inl 1)) -
        γ₁ * (x (Sum.inr 0) / P.C₁ + 3 / 2 - μ₁),
      -(coupling32 P G a e).torque₂ χ (x (Sum.inl 0)) (x (Sum.inl 1)) -
        γ₂ * (x (Sum.inr 1) / P.C₂ + 3 / 2 - μ₂)]

/-- Definitional expansion of `res32Field`. -/
theorem res32Field_def (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) :
    res32Field P G a e χ γ₁ γ₂ μ₁ μ₂ x =
      Sum.elim ![2 / P.C₁ * x (Sum.inr 0), 2 / P.C₂ * x (Sum.inr 1)]
        ![-(coupling32 P G a e).torque₁ χ (x (Sum.inl 0)) (x (Sum.inl 1)) -
            γ₁ * (x (Sum.inr 0) / P.C₁ + 3 / 2 - μ₁),
          -(coupling32 P G a e).torque₂ χ (x (Sum.inl 0)) (x (Sum.inl 1)) -
            γ₂ * (x (Sum.inr 1) / P.C₂ + 3 / 2 - μ₂)] := rfl

/-- Conservative averaged vector field for the `(3:2, 3:2)` Keplerian spin-spin resonance on
`(φ₁, φ₂, J₁, J₂) : Fin 2 ⊕ Fin 2 → ℝ` with `L₂ * sin φ₂`. -/
def res32ConsField (P : BinaryEllipsoids) (G a e χ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim ![2 / P.C₁ * x (Sum.inr 0), 2 / P.C₂ * x (Sum.inr 1)]
    ![-(coupling32 P G a e).torque₁ χ (x (Sum.inl 0)) (x (Sum.inl 1)),
      -(coupling32 P G a e).torque₂ χ (x (Sum.inl 0)) (x (Sum.inl 1))]

/-- Definitional expansion of `res32ConsField`. -/
theorem res32ConsField_def (P : BinaryEllipsoids) (G a e χ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) :
    res32ConsField P G a e χ x =
      Sum.elim ![2 / P.C₁ * x (Sum.inr 0), 2 / P.C₂ * x (Sum.inr 1)]
        ![-(coupling32 P G a e).torque₁ χ (x (Sum.inl 0)) (x (Sum.inl 1)),
          -(coupling32 P G a e).torque₂ χ (x (Sum.inl 0)) (x (Sum.inl 1))] := rfl

/-- At zero damping (`γ₁ = 0`, `γ₂ = 0`), `res32Field` reduces to `res32ConsField`. -/
@[simp]
theorem res32Field_zero_damping (P : BinaryEllipsoids) (G a e χ μ₁ μ₂ : ℝ) :
    res32Field P G a e χ 0 0 μ₁ μ₂ = res32ConsField P G a e χ := by
  ext x (i | i) <;> fin_cases i <;> simp [res32Field_def, res32ConsField_def]

/-- Connection between `res32ConsField` and the period-averaged derivatives of
`potentialChiOrderTwo` (`avg_deriv_theta₁_coupling32`, `avg_deriv_theta₂_coupling32`). -/
theorem res32ConsField_eq_avg_integral (P : BinaryEllipsoids) (G a e χ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) :
    res32ConsField P G a e χ x (Sum.inr 0) =
      -((1 / (4 * Real.pi)) * ∫ t in (0 : ℝ)..(4 * Real.pi),
        deriv (fun u ↦ potentialChiOrderTwo P G a e χ u
          (x (Sum.inl 1) / 2 + (3 / 2 : ℝ) * t) t)
          (x (Sum.inl 0) / 2 + (3 / 2 : ℝ) * t)) ∧
    res32ConsField P G a e χ x (Sum.inr 1) =
      -((1 / (4 * Real.pi)) * ∫ t in (0 : ℝ)..(4 * Real.pi),
        deriv (fun v ↦ potentialChiOrderTwo P G a e χ
          (x (Sum.inl 0) / 2 + (3 / 2 : ℝ) * t) v t)
          (x (Sum.inl 1) / 2 + (3 / 2 : ℝ) * t)) := by
  simp only [res32ConsField_def, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    ResonantCoupling.torque₁_def, ResonantCoupling.torque₂_def]
  exact ⟨congrArg Neg.neg (avg_deriv_theta₁_coupling32 P G a e χ _ _).symm,
    congrArg Neg.neg (avg_deriv_theta₂_coupling32 P G a e χ _ _).symm⟩

private lemma res32Field_eq_core (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ) :
    res32Field P G a e χ γ₁ γ₂ μ₁ μ₂ =
      let C := coupling32 P G a e
      spinSpinFieldCore P.C₁ P.C₂ χ γ₁ γ₂ (3 / 2 - μ₁) (3 / 2 - μ₂)
        C.K₁ C.K₂ C.K₃ C.K₄ C.K₅ C.L₁ C.L₂ 0 C.L₃ C.L₄ C.L₅ := by
  ext x (i | i) <;> fin_cases i <;>
    simp [res32Field_def, spinSpinFieldCore, ResonantCoupling.torque₁_def,
      ResonantCoupling.torque₂_def, add_sub_assoc]

/-- Any pair `(φ₁, φ₂)` with `sin φ₁ = 0` and `sin φ₂ = 0` (and `J₁ = J₂ = 0`) is an equilibrium
of `res32ConsField`. -/
theorem res32ConsField_equilibrium_of_sin_eq_zero (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ)
    (hφ₁ : Real.sin φ₁ = 0) (hφ₂ : Real.sin φ₂ = 0) :
    res32ConsField P G a e χ (Sum.elim ![φ₁, φ₂] 0) = 0 := by
  rw [← res32Field_zero_damping P G a e χ 0 0, res32Field_eq_core]
  exact spinSpinFieldCore_eq_zero_of_sin_eq_zero hφ₁ hφ₂

/-- The four fundamental equilibria `(0, 0)`, `(0, π)`, `(π, 0)`, and `(π, π)` (`J₁ = J₂ = 0`) of
the conservative `(3:2, 3:2)` system. -/
theorem res32ConsField_equilibria (P : BinaryEllipsoids) (G a e χ : ℝ) :
    res32ConsField P G a e χ 0 = 0 ∧
      res32ConsField P G a e χ (Sum.elim ![0, Real.pi] 0) = 0 ∧
      res32ConsField P G a e χ (Sum.elim ![Real.pi, 0] 0) = 0 ∧
      res32ConsField P G a e χ (Sum.elim ![Real.pi, Real.pi] 0) = 0 := by
  have h00 : (0 : Fin 2 ⊕ Fin 2 → ℝ) = Sum.elim ![0, 0] 0 := by
    ext (i | i) <;> fin_cases i <;> simp
  exact ⟨h00 ▸ res32ConsField_equilibrium_of_sin_eq_zero P G a e χ 0 0 Real.sin_zero Real.sin_zero,
    res32ConsField_equilibrium_of_sin_eq_zero P G a e χ 0 Real.pi Real.sin_zero Real.sin_pi,
    res32ConsField_equilibrium_of_sin_eq_zero P G a e χ Real.pi 0 Real.sin_pi Real.sin_zero,
    res32ConsField_equilibrium_of_sin_eq_zero P G a e χ Real.pi Real.pi Real.sin_pi Real.sin_pi⟩

/-- Restoring coefficient $a_1$ at `(0, 0, 0, 0)` for the `(3:2, 3:2)` resonance. -/
def res32CoeffA₁ (P : BinaryEllipsoids) (G a e χ : ℝ) : ℝ :=
  -((coupling32 P G a e).K₁ + χ * ((coupling32 P G a e).K₂ + 2 * (coupling32 P G a e).K₃ +
    (coupling32 P G a e).K₄ + (coupling32 P G a e).K₅))
/-- Restoring coupling coefficient $b_1$ at `(0, 0, 0, 0)` for the `(3:2, 3:2)` resonance. -/
def res32CoeffB₁ (P : BinaryEllipsoids) (G a e χ : ℝ) : ℝ :=
  -χ * ((coupling32 P G a e).K₄ - (coupling32 P G a e).K₅)
/-- Restoring coupling coefficient $a_2$ at `(0, 0, 0, 0)` for the `(3:2, 3:2)` resonance. -/
def res32CoeffA₂ (P : BinaryEllipsoids) (G a e χ : ℝ) : ℝ :=
  -χ * ((coupling32 P G a e).L₄ - (coupling32 P G a e).L₅)
/-- Restoring coefficient $b_2$ at `(0, 0, 0, 0)` for the `(3:2, 3:2)` resonance. -/
def res32CoeffB₂ (P : BinaryEllipsoids) (G a e χ : ℝ) : ℝ :=
  -((coupling32 P G a e).L₁ + χ * ((coupling32 P G a e).L₂ + 2 * (coupling32 P G a e).L₃ +
    (coupling32 P G a e).L₄ + (coupling32 P G a e).L₅))
/-- Definitional expansion of `res32CoeffA₁`. -/
theorem res32CoeffA₁_def (P : BinaryEllipsoids) (G a e χ : ℝ) :
    res32CoeffA₁ P G a e χ = -((coupling32 P G a e).K₁ + χ * ((coupling32 P G a e).K₂ +
      2 * (coupling32 P G a e).K₃ + (coupling32 P G a e).K₄ + (coupling32 P G a e).K₅)) := rfl
/-- Definitional expansion of `res32CoeffB₁`. -/
theorem res32CoeffB₁_def (P : BinaryEllipsoids) (G a e χ : ℝ) :
    res32CoeffB₁ P G a e χ = -χ * ((coupling32 P G a e).K₄ - (coupling32 P G a e).K₅) := rfl
/-- Definitional expansion of `res32CoeffA₂`. -/
theorem res32CoeffA₂_def (P : BinaryEllipsoids) (G a e χ : ℝ) :
    res32CoeffA₂ P G a e χ = -χ * ((coupling32 P G a e).L₄ - (coupling32 P G a e).L₅) := rfl
/-- Definitional expansion of `res32CoeffB₂`. -/
theorem res32CoeffB₂_def (P : BinaryEllipsoids) (G a e χ : ℝ) :
    res32CoeffB₂ P G a e χ = -((coupling32 P G a e).L₁ + χ * ((coupling32 P G a e).L₂ +
      2 * (coupling32 P G a e).L₃ + (coupling32 P G a e).L₄ + (coupling32 P G a e).L₅)) := rfl

/-- Exact Fréchet derivative of the dissipative `(3:2, 3:2)` vector field `res32Field` at
`(0, 0, 0, 0)`. -/
theorem res32Field_hasFDerivAt_zero (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ) :
    HasFDerivAt (res32Field P G a e χ γ₁ γ₂ μ₁ μ₂)
      (Matrix.toLin' (dissipativeSpinSpinMatrix P.C₁ P.C₂ γ₁ γ₂ (res32CoeffA₁ P G a e χ)
        (res32CoeffB₁ P G a e χ) (res32CoeffA₂ P G a e χ)
        (res32CoeffB₂ P G a e χ))).toContinuousLinearMap 0 := by
  rw [res32Field_eq_core]
  simpa [res32CoeffA₁_def, res32CoeffB₁_def, res32CoeffA₂_def, res32CoeffB₂_def] using
    hasFDerivAt_spinSpinFieldCore_zero P.C₁ P.C₂ χ γ₁ γ₂ (3 / 2 - μ₁) (3 / 2 - μ₂)
      (coupling32 P G a e).K₁ (coupling32 P G a e).K₂ (coupling32 P G a e).K₃
      (coupling32 P G a e).K₄ (coupling32 P G a e).K₅ (coupling32 P G a e).L₁
      (coupling32 P G a e).L₂ 0 (coupling32 P G a e).L₃ (coupling32 P G a e).L₄
      (coupling32 P G a e).L₅

/-- Exact Fréchet derivative of the conservative `(3:2, 3:2)` vector field `res32ConsField` at
`(0, 0, 0, 0)` with `coupling32`. -/
theorem res32ConsField_hasFDerivAt_zero (P : BinaryEllipsoids) (G a e χ : ℝ) :
    HasFDerivAt (res32ConsField P G a e χ)
      (Matrix.toLin' (conservativeSpinSpinMatrix P.C₁ P.C₂ (res32CoeffA₁ P G a e χ)
        (res32CoeffB₁ P G a e χ) (res32CoeffA₂ P G a e χ)
        (res32CoeffB₂ P G a e χ))).toContinuousLinearMap 0 := by
  rw [← res32Field_zero_damping P G a e χ 0 0, ← dissipativeSpinSpinMatrix_zero_damping]
  exact res32Field_hasFDerivAt_zero P G a e χ 0 0 0 0

/-- Equality between `fderiv` of `res32ConsField` at `(0, 0, 0, 0)` and
`Matrix.toLin' (conservativeSpinSpinMatrix ...)`. -/
theorem res32ConsField_fderiv_zero (P : BinaryEllipsoids) (G a e χ : ℝ) :
    fderiv ℝ (res32ConsField P G a e χ) 0 =
      (Matrix.toLin' (conservativeSpinSpinMatrix P.C₁ P.C₂ (res32CoeffA₁ P G a e χ)
        (res32CoeffB₁ P G a e χ) (res32CoeffA₂ P G a e χ)
        (res32CoeffB₂ P G a e χ))).toContinuousLinearMap :=
  (res32ConsField_hasFDerivAt_zero P G a e χ).fderiv

/-- Matrix of `fderiv ℝ (res32ConsField P G a e χ) 0` in the standard basis equals
`conservativeSpinSpinMatrix`. -/
theorem res32ConsField_fderiv_matrix_zero (P : BinaryEllipsoids) (G a e χ : ℝ) :
    LinearMap.toMatrix' (fderiv ℝ (res32ConsField P G a e χ) 0).toLinearMap =
      conservativeSpinSpinMatrix P.C₁ P.C₂ (res32CoeffA₁ P G a e χ) (res32CoeffB₁ P G a e χ)
        (res32CoeffA₂ P G a e χ) (res32CoeffB₂ P G a e χ) :=
  toMatrix'_fderiv_of_hasFDerivAt (res32ConsField_hasFDerivAt_zero P G a e χ)

/-! ### 3. Proposition 4 (`(3:2, 3:2)` Stability) and Printed-Equation Erratum Counterexample -/

/-- **Zero-real-part `(3:2, 3:2)` linear stability**: for every binary ellipsoid pair `P`,
`0 < G`, `0 < a`, any `0 ≤ e`, and `χ = 0` or `χ = 1`, every complex eigenvalue `μ` of the
`fderiv` matrix of `res32ConsField` at `(0, 0, 0, 0)` satisfies `μ.re = 0`. -/
theorem res32_eigenvalues_re_zero (P : BinaryEllipsoids) {G a e χ : ℝ}
    (hG : 0 < G) (ha : 0 < a) (he : 0 ≤ e) (hχ : χ = 0 ∨ χ = 1) {μ : ℂ}
    (hμ : ((LinearMap.toMatrix' (fderiv ℝ (res32ConsField P G a e χ) 0).toLinearMap).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ.re = 0 := by
  rw [res32ConsField_fderiv_matrix_zero] at hμ
  obtain ⟨hK₁, hK₂, hK₃, hK₄, hK₅, hL₁, hL₂, hL₃, -, -⟩ := coupling32_nonneg (P := P) hG ha he
  obtain ⟨hK4L4, hK5L5⟩ := coupling32_L45 P G a e
  rcases hχ with rfl | rfl
  · rw [res32CoeffA₁_def, res32CoeffB₁_def, res32CoeffA₂_def, res32CoeffB₂_def] at hμ
    simp only [zero_mul, add_zero, neg_zero] at hμ
    exact re_eq_zero_of_isRoot_conservativeSpinSpinMatrix_uncoupled P.C₁_pos P.C₂_pos
      (by linarith) (by linarith) hμ
  · rw [res32CoeffA₁_def, res32CoeffB₁_def, res32CoeffA₂_def, res32CoeffB₂_def,
      hK4L4, hK5L5] at hμ
    exact coupled_re_zero_of_nonneg P.C₁_pos P.C₂_pos hK₁ hK₂ hK₃ hK₄ hK₅ hL₁ hL₂ hL₃ hμ

/-- **Purely imaginary `(3:2, 3:2)` linear stability**: for strictly triaxial bodies, `0 < G`,
`0 < a`, any `0 < e`, and both `χ = 0` and `χ = 1`, every complex eigenvalue `μ` of the `fderiv`
matrix of `res32ConsField` at `(0, 0, 0, 0)` is purely imaginary and nonzero
(`μ.re = 0 ∧ μ.im ≠ 0`). -/
theorem res32_eigenvalues_purelyImag (P : BinaryEllipsoids) {G a e χ : ℝ}
    (ht₁ : P.primary.IsStrictlyTriaxial) (ht₂ : P.secondary.IsStrictlyTriaxial)
    (hG : 0 < G) (ha : 0 < a) (he : 0 < e) (hχ : χ = 0 ∨ χ = 1) {μ : ℂ}
    (hμ : ((LinearMap.toMatrix' (fderiv ℝ (res32ConsField P G a e χ) 0).toLinearMap).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ.re = 0 ∧ μ.im ≠ 0 := by
  rw [res32ConsField_fderiv_matrix_zero] at hμ
  have hd₁ : 0 < P.d₁ := (TriaxialEllipsoid.isStrictlyTriaxial_iff_oblatenessD_pos _).mp ht₁
  have hd₂ : 0 < P.d₂ := (TriaxialEllipsoid.isStrictlyTriaxial_iff_oblatenessD_pos _).mp ht₂
  obtain ⟨hK₁, hK₂, hK₃, hK₄, hK₅, hL₁, hL₂, hL₃, -, -⟩ :=
    coupling32_pos (P := P) hd₁ hd₂ hG ha he
  obtain ⟨hK4L4, hK5L5⟩ := coupling32_L45 P G a e
  rcases hχ with rfl | rfl
  · rw [res32CoeffA₁_def, res32CoeffB₁_def, res32CoeffA₂_def, res32CoeffB₂_def] at hμ
    simp only [zero_mul, add_zero, neg_zero] at hμ
    exact re_eq_zero_and_im_ne_zero_of_isRoot_conservativeSpinSpinMatrix_uncoupled
      P.C₁_pos P.C₂_pos (by linarith) (by linarith) hμ
  · rw [res32CoeffA₁_def, res32CoeffB₁_def, res32CoeffA₂_def, res32CoeffB₂_def,
      hK4L4, hK5L5] at hμ
    exact coupled_purelyImag_of_pos P.C₁_pos P.C₂_pos hK₁ hK₂ hK₃ hK₄ hK₅ hL₁ hL₂ hL₃ hμ

/-- Literal printed dissipative `(3:2, 3:2)` vector field retaining the printed `L₂ * sin φ₁` term
in the `J₂'` equation. -/
def res32PrintedField (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim ![2 / P.C₁ * x (Sum.inr 0), 2 / P.C₂ * x (Sum.inr 1)]
    ![-(coupling32 P G a e).torque₁ χ (x (Sum.inl 0)) (x (Sum.inl 1)) -
        γ₁ * (x (Sum.inr 0) / P.C₁ + 3 / 2 - μ₁),
      -((coupling32 P G a e).L₁ * Real.sin (x (Sum.inl 1)) +
        χ * ((coupling32 P G a e).L₂ * Real.sin (x (Sum.inl 0)) +
          (coupling32 P G a e).L₃ * Real.sin (2 * x (Sum.inl 1)) +
          (coupling32 P G a e).L₄ * Real.sin (x (Sum.inl 0) + x (Sum.inl 1)) -
          (coupling32 P G a e).L₅ * Real.sin (x (Sum.inl 0) - x (Sum.inl 1)))) -
        γ₂ * (x (Sum.inr 1) / P.C₂ + 3 / 2 - μ₂)]

/-- Definitional expansion of `res32PrintedField`. -/
theorem res32PrintedField_def (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) :
    res32PrintedField P G a e χ γ₁ γ₂ μ₁ μ₂ x =
      Sum.elim ![2 / P.C₁ * x (Sum.inr 0), 2 / P.C₂ * x (Sum.inr 1)]
        ![-(coupling32 P G a e).torque₁ χ (x (Sum.inl 0)) (x (Sum.inl 1)) -
            γ₁ * (x (Sum.inr 0) / P.C₁ + 3 / 2 - μ₁),
          -((coupling32 P G a e).L₁ * Real.sin (x (Sum.inl 1)) +
            χ * ((coupling32 P G a e).L₂ * Real.sin (x (Sum.inl 0)) +
              (coupling32 P G a e).L₃ * Real.sin (2 * x (Sum.inl 1)) +
              (coupling32 P G a e).L₄ * Real.sin (x (Sum.inl 0) + x (Sum.inl 1)) -
              (coupling32 P G a e).L₅ * Real.sin (x (Sum.inl 0) - x (Sum.inl 1)))) -
            γ₂ * (x (Sum.inr 1) / P.C₂ + 3 / 2 - μ₂)] := rfl

/-- Literal printed conservative `(3:2, 3:2)` vector field retaining the printed `L₂ * sin φ₁`
term in the `J₂'` equation. -/
def res32PrintedConsField (P : BinaryEllipsoids) (G a e χ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim ![2 / P.C₁ * x (Sum.inr 0), 2 / P.C₂ * x (Sum.inr 1)]
    ![-(coupling32 P G a e).torque₁ χ (x (Sum.inl 0)) (x (Sum.inl 1)),
      -((coupling32 P G a e).L₁ * Real.sin (x (Sum.inl 1)) +
        χ * ((coupling32 P G a e).L₂ * Real.sin (x (Sum.inl 0)) +
          (coupling32 P G a e).L₃ * Real.sin (2 * x (Sum.inl 1)) +
          (coupling32 P G a e).L₄ * Real.sin (x (Sum.inl 0) + x (Sum.inl 1)) -
          (coupling32 P G a e).L₅ * Real.sin (x (Sum.inl 0) - x (Sum.inl 1))))]

/-- Definitional expansion of `res32PrintedConsField`. -/
theorem res32PrintedConsField_def (P : BinaryEllipsoids) (G a e χ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) :
    res32PrintedConsField P G a e χ x =
      Sum.elim ![2 / P.C₁ * x (Sum.inr 0), 2 / P.C₂ * x (Sum.inr 1)]
        ![-(coupling32 P G a e).torque₁ χ (x (Sum.inl 0)) (x (Sum.inl 1)),
          -((coupling32 P G a e).L₁ * Real.sin (x (Sum.inl 1)) +
            χ * ((coupling32 P G a e).L₂ * Real.sin (x (Sum.inl 0)) +
              (coupling32 P G a e).L₃ * Real.sin (2 * x (Sum.inl 1)) +
              (coupling32 P G a e).L₄ * Real.sin (x (Sum.inl 0) + x (Sum.inl 1)) -
              (coupling32 P G a e).L₅ * Real.sin (x (Sum.inl 0) - x (Sum.inl 1))))] := rfl

/-- At zero damping, `res32PrintedField` reduces to `res32PrintedConsField`. -/
@[simp]
theorem res32PrintedField_zero_damping (P : BinaryEllipsoids) (G a e χ μ₁ μ₂ : ℝ) :
    res32PrintedField P G a e χ 0 0 μ₁ μ₂ = res32PrintedConsField P G a e χ := by
  ext x (i | i) <;> fin_cases i <;> simp [res32PrintedField_def, res32PrintedConsField_def]

/-- Discrepancy between `res32PrintedConsField` and the true averaged field `res32ConsField` on
the `J₂'` component. -/
theorem res32PrintedConsField_sub_res32ConsField (P : BinaryEllipsoids) (G a e χ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) :
    res32PrintedConsField P G a e χ x (Sum.inr 1) - res32ConsField P G a e χ x (Sum.inr 1) =
      -(χ * (coupling32 P G a e).L₂ * (Real.sin (x (Sum.inl 0)) - Real.sin (x (Sum.inl 1)))) := by
  simp only [res32PrintedConsField_def, res32ConsField_def, Sum.elim_inr, Matrix.cons_val_one,
    Matrix.cons_val_zero, ResonantCoupling.torque₂_def]
  ring

private lemma res32PrintedField_eq_core (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ) :
    res32PrintedField P G a e χ γ₁ γ₂ μ₁ μ₂ =
      let C := coupling32 P G a e
      spinSpinFieldCore P.C₁ P.C₂ χ γ₁ γ₂ (3 / 2 - μ₁) (3 / 2 - μ₂)
        C.K₁ C.K₂ C.K₃ C.K₄ C.K₅ C.L₁ 0 C.L₂ C.L₃ C.L₄ C.L₅ := by
  ext x (i | i) <;> fin_cases i <;>
    simp [res32PrintedField_def, spinSpinFieldCore, ResonantCoupling.torque₁_def, add_sub_assoc]

/-- Printed linearization coefficient $a_2^{\mathrm{pr}} = -\chi (L_2 + L_4 - L_5)$ at
`(0, 0, 0, 0)` for `res32PrintedConsField`. -/
def res32PrintedCoeffA₂ (P : BinaryEllipsoids) (G a e χ : ℝ) : ℝ :=
  -χ * ((coupling32 P G a e).L₂ + (coupling32 P G a e).L₄ - (coupling32 P G a e).L₅)
/-- Printed linearization coefficient $b_2^{\mathrm{pr}} = -(L_1 + \chi (2 L_3 + L_4 + L_5))$ at
`(0, 0, 0, 0)` for `res32PrintedConsField`. -/
def res32PrintedCoeffB₂ (P : BinaryEllipsoids) (G a e χ : ℝ) : ℝ :=
  -((coupling32 P G a e).L₁ + χ * (2 * (coupling32 P G a e).L₃ + (coupling32 P G a e).L₄ +
    (coupling32 P G a e).L₅))
/-- Definitional expansion of `res32PrintedCoeffA₂`. -/
theorem res32PrintedCoeffA₂_def (P : BinaryEllipsoids) (G a e χ : ℝ) :
    res32PrintedCoeffA₂ P G a e χ =
      -χ * ((coupling32 P G a e).L₂ + (coupling32 P G a e).L₄ - (coupling32 P G a e).L₅) := rfl
/-- Definitional expansion of `res32PrintedCoeffB₂`. -/
theorem res32PrintedCoeffB₂_def (P : BinaryEllipsoids) (G a e χ : ℝ) :
    res32PrintedCoeffB₂ P G a e χ = -((coupling32 P G a e).L₁ + χ * (2 * (coupling32 P G a e).L₃ +
      (coupling32 P G a e).L₄ + (coupling32 P G a e).L₅)) := rfl

/-- Explicit `χ = 1` formulas `a₂_printed = -(L₂ + L₄ - L₅)` and
`b₂_printed = -(L₁ + 2*L₃ + L₄ + L₅)`. -/
theorem res32PrintedCoeff_one (P : BinaryEllipsoids) (G a e : ℝ) :
    res32PrintedCoeffA₂ P G a e 1 =
      -((coupling32 P G a e).L₂ + (coupling32 P G a e).L₄ - (coupling32 P G a e).L₅) ∧
    res32PrintedCoeffB₂ P G a e 1 =
      -((coupling32 P G a e).L₁ + 2 * (coupling32 P G a e).L₃ + (coupling32 P G a e).L₄ +
        (coupling32 P G a e).L₅) := by
  rw [res32PrintedCoeffA₂_def, res32PrintedCoeffB₂_def]; constructor <;> ring

/-- Exact Fréchet derivative of the literal printed `(3:2, 3:2)` vector field
`res32PrintedConsField` at `(0, 0, 0, 0)`. -/
theorem res32PrintedConsField_hasFDerivAt_zero (P : BinaryEllipsoids) (G a e χ : ℝ) :
    HasFDerivAt (res32PrintedConsField P G a e χ)
      (Matrix.toLin' (conservativeSpinSpinMatrix P.C₁ P.C₂ (res32CoeffA₁ P G a e χ)
        (res32CoeffB₁ P G a e χ) (res32PrintedCoeffA₂ P G a e χ)
        (res32PrintedCoeffB₂ P G a e χ))).toContinuousLinearMap 0 := by
  rw [← res32PrintedField_zero_damping P G a e χ 0 0, res32PrintedField_eq_core,
    ← dissipativeSpinSpinMatrix_zero_damping]
  simpa [res32CoeffA₁_def, res32CoeffB₁_def, res32PrintedCoeffA₂_def, res32PrintedCoeffB₂_def] using
    hasFDerivAt_spinSpinFieldCore_zero P.C₁ P.C₂ χ 0 0 (3 / 2 - 0) (3 / 2 - 0)
      (coupling32 P G a e).K₁ (coupling32 P G a e).K₂ (coupling32 P G a e).K₃
      (coupling32 P G a e).K₄ (coupling32 P G a e).K₅ (coupling32 P G a e).L₁
      0 (coupling32 P G a e).L₂ (coupling32 P G a e).L₃ (coupling32 P G a e).L₄
      (coupling32 P G a e).L₅

/-- Matrix of `fderiv ℝ (res32PrintedConsField P G a e χ) 0` in the standard basis. -/
theorem res32PrintedConsField_fderiv_matrix_zero (P : BinaryEllipsoids) (G a e χ : ℝ) :
    LinearMap.toMatrix' (fderiv ℝ (res32PrintedConsField P G a e χ) 0).toLinearMap =
      conservativeSpinSpinMatrix P.C₁ P.C₂ (res32CoeffA₁ P G a e χ) (res32CoeffB₁ P G a e χ)
        (res32PrintedCoeffA₂ P G a e χ) (res32PrintedCoeffB₂ P G a e χ) :=
  toMatrix'_fderiv_of_hasFDerivAt (res32PrintedConsField_hasFDerivAt_zero P G a e χ)

/-- **Counterexample for the literal printed `(3:2, 3:2)` equation**: on the homogeneous strictly
triaxial binary `asymmetricErratumBinary` at $a = 2$, $G = \mathrm{gravConst}(2)$, $e = 1/50$, and
$\chi = 1$, the printed linearization `res32PrintedConsField` satisfies $\alpha^2 - 4\beta < 0$ and
admits a complex Krein-collision eigenvalue $\mu$ with `0 < μ.re` (`μ.re ≠ 0`), whereas the
corrected system `res32ConsField` has purely imaginary nonzero eigenvalues. -/
theorem res32_printed_erratum_counterexample :
    let P := asymmetricErratumBinary
    let a : ℝ := 2; let G : ℝ := P.gravConst a; let e : ℝ := 1 / 50
    let a₁ := res32CoeffA₁ P G a e 1; let b₁ := res32CoeffB₁ P G a e 1
    let a₂_pr := res32PrintedCoeffA₂ P G a e 1; let b₂_pr := res32PrintedCoeffB₂ P G a e 1
    P.primary.IsStrictlyTriaxial ∧ P.secondary.IsStrictlyTriaxial ∧
      0 < G ∧ 0 < a ∧ 0 < e ∧ e < 1 ∧ res32PrintedConsField P G a e 1 0 = 0 ∧
      alphaCoeff P.C₁ P.C₂ a₁ b₂_pr ^ 2 - 4 * betaCoeff P.C₁ P.C₂ a₁ b₁ a₂_pr b₂_pr < 0 ∧
      (∃ μ : ℂ, 0 < μ.re ∧ μ.re ≠ 0 ∧ ((LinearMap.toMatrix'
        (fderiv ℝ (res32PrintedConsField P G a e 1) 0).toLinearMap).map
        (algebraMap ℝ ℂ)).charpoly.IsRoot μ) ∧
      (∀ μ : ℂ, ((LinearMap.toMatrix'
        (fderiv ℝ (res32ConsField P G a e 1) 0).toLinearMap).map
        (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re = 0 ∧ μ.im ≠ 0) := by
  intro P a G e a₁ b₁ a₂_pr b₂_pr
  obtain ⟨hM₁, hM₂, hC₁, hC₂, hd₁, hd₂, hq₁, hq₂, -, -, ht₁, ht₂⟩ := asymmetricErratumBinary_params
  have ha_pos : 0 < a := by norm_num [a]
  have he_pos : 0 < e := by norm_num [e]
  have he_lt : e < 1 := by norm_num [e]
  have hG_eq : G = 8 := by dsimp [G, a]; rw [P.gravConst_eq]; norm_num
  have hG_pos : 0 < G := by rw [hG_eq]; norm_num
  have hzero_pr : res32PrintedConsField P G a e 1 0 = 0 := by
    ext (i | i) <;> fin_cases i <;> simp [res32PrintedConsField_def, ResonantCoupling.torque₁_def]
  have hdisc : alphaCoeff P.C₁ P.C₂ a₁ b₂_pr ^ 2 -
      4 * betaCoeff P.C₁ P.C₂ a₁ b₁ a₂_pr b₂_pr < 0 := by
    dsimp [a₁, b₁, a₂_pr, b₂_pr, a, e]
    rw [alphaCoeff_def, betaCoeff_def, res32CoeffA₁_def, res32CoeffB₁_def,
      res32PrintedCoeffA₂_def, res32PrintedCoeffB₂_def]
    simp only [coupling32_K₁, coupling32_K₂, coupling32_K₃, coupling32_K₄, coupling32_K₅,
      coupling32_L₁, coupling32_L₂, coupling32_L₃, coupling32_L₄, coupling32_L₅]
    rw [hG_eq, hM₁, hM₂, hC₁, hC₂, hd₁, hd₂, hq₁, hq₂]; norm_num
  obtain ⟨μ, hμ_re, hμ_root⟩ := exists_re_pos_of_conservativeSpinSpinMatrix_disc_neg
    P.C₁_pos.ne' P.C₂_pos.ne' hdisc
  exact ⟨ht₁, ht₂, hG_pos, ha_pos, he_pos, he_lt, hzero_pr, hdisc,
    ⟨μ, hμ_re, hμ_re.ne', by rwa [res32PrintedConsField_fderiv_matrix_zero]⟩,
    fun _ hμ ↦ res32_eigenvalues_purelyImag P ht₁ ht₂ hG_pos ha_pos he_pos (Or.inr rfl) hμ⟩

/-! ### 4. `(1:1, 3:2)` Resonance Vector Field, Equilibria, and Linearization -/

/-- Averaged dissipative/conservative vector field for the `(1:1, 3:2)` Keplerian spin-spin
resonance on `(φ₁, φ₂, J₁, J₂) : Fin 2 ⊕ Fin 2 → ℝ`. -/
def res1132Field (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim ![2 / P.C₁ * x (Sum.inr 0), 2 / P.C₂ * x (Sum.inr 1)]
    ![-(coupling1132 P G a e).torque₁ χ (x (Sum.inl 0)) (x (Sum.inl 1)) -
        γ₁ * (x (Sum.inr 0) / P.C₁ + 1 - μ₁),
      -(coupling1132 P G a e).torque₂ χ (x (Sum.inl 0)) (x (Sum.inl 1)) -
        γ₂ * (x (Sum.inr 1) / P.C₂ + 3 / 2 - μ₂)]

/-- Definitional expansion of `res1132Field`. -/
theorem res1132Field_def (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) :
    res1132Field P G a e χ γ₁ γ₂ μ₁ μ₂ x =
      Sum.elim ![2 / P.C₁ * x (Sum.inr 0), 2 / P.C₂ * x (Sum.inr 1)]
        ![-(coupling1132 P G a e).torque₁ χ (x (Sum.inl 0)) (x (Sum.inl 1)) -
            γ₁ * (x (Sum.inr 0) / P.C₁ + 1 - μ₁),
          -(coupling1132 P G a e).torque₂ χ (x (Sum.inl 0)) (x (Sum.inl 1)) -
            γ₂ * (x (Sum.inr 1) / P.C₂ + 3 / 2 - μ₂)] := rfl

/-- Conservative averaged vector field for the `(1:1, 3:2)` Keplerian spin-spin resonance on
`(φ₁, φ₂, J₁, J₂) : Fin 2 ⊕ Fin 2 → ℝ`. -/
def res1132ConsField (P : BinaryEllipsoids) (G a e χ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim ![2 / P.C₁ * x (Sum.inr 0), 2 / P.C₂ * x (Sum.inr 1)]
    ![-(coupling1132 P G a e).torque₁ χ (x (Sum.inl 0)) (x (Sum.inl 1)),
      -(coupling1132 P G a e).torque₂ χ (x (Sum.inl 0)) (x (Sum.inl 1))]

/-- Definitional expansion of `res1132ConsField`. -/
theorem res1132ConsField_def (P : BinaryEllipsoids) (G a e χ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) :
    res1132ConsField P G a e χ x =
      Sum.elim ![2 / P.C₁ * x (Sum.inr 0), 2 / P.C₂ * x (Sum.inr 1)]
        ![-(coupling1132 P G a e).torque₁ χ (x (Sum.inl 0)) (x (Sum.inl 1)),
          -(coupling1132 P G a e).torque₂ χ (x (Sum.inl 0)) (x (Sum.inl 1))] := rfl

/-- At zero damping (`γ₁ = 0`, `γ₂ = 0`), `res1132Field` reduces to `res1132ConsField`. -/
@[simp]
theorem res1132Field_zero_damping (P : BinaryEllipsoids) (G a e χ μ₁ μ₂ : ℝ) :
    res1132Field P G a e χ 0 0 μ₁ μ₂ = res1132ConsField P G a e χ := by
  ext x (i | i) <;> fin_cases i <;> simp [res1132Field_def, res1132ConsField_def]

/-- Connection between `res1132ConsField` and the period-averaged derivatives of
`potentialChiOrderTwo` (`avg_deriv_theta₁_coupling1132`, `avg_deriv_theta₂_coupling1132`). -/
theorem res1132ConsField_eq_avg_integral (P : BinaryEllipsoids) (G a e χ : ℝ)
    (x : Fin 2 ⊕ Fin 2 → ℝ) :
    res1132ConsField P G a e χ x (Sum.inr 0) =
      -((1 / (4 * Real.pi)) * ∫ t in (0 : ℝ)..(4 * Real.pi),
        deriv (fun u ↦ potentialChiOrderTwo P G a e χ u
          (x (Sum.inl 1) / 2 + (3 / 2 : ℝ) * t) t)
          (x (Sum.inl 0) / 2 + t)) ∧
    res1132ConsField P G a e χ x (Sum.inr 1) =
      -((1 / (4 * Real.pi)) * ∫ t in (0 : ℝ)..(4 * Real.pi),
        deriv (fun v ↦ potentialChiOrderTwo P G a e χ
          (x (Sum.inl 0) / 2 + t) v t)
          (x (Sum.inl 1) / 2 + (3 / 2 : ℝ) * t)) := by
  simp only [res1132ConsField_def, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    ResonantCoupling.torque₁_def, ResonantCoupling.torque₂_def]
  exact ⟨congrArg Neg.neg (avg_deriv_theta₁_coupling1132 P G a e χ _ _).symm,
    congrArg Neg.neg (avg_deriv_theta₂_coupling1132 P G a e χ _ _).symm⟩

private lemma res1132Field_eq_core (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ) :
    res1132Field P G a e χ γ₁ γ₂ μ₁ μ₂ =
      let C := coupling1132 P G a e
      spinSpinFieldCore P.C₁ P.C₂ χ γ₁ γ₂ (1 - μ₁) (3 / 2 - μ₂)
        C.K₁ C.K₂ C.K₃ C.K₄ C.K₅ C.L₁ C.L₂ 0 C.L₃ C.L₄ C.L₅ := by
  ext x (i | i) <;> fin_cases i <;>
    simp [res1132Field_def, spinSpinFieldCore, ResonantCoupling.torque₁_def,
      ResonantCoupling.torque₂_def, add_sub_assoc]

/-- Any pair `(φ₁, φ₂)` with `sin φ₁ = 0` and `sin φ₂ = 0` (and `J₁ = J₂ = 0`) is an equilibrium
of `res1132ConsField`. -/
theorem res1132ConsField_equilibrium_of_sin_eq_zero (P : BinaryEllipsoids) (G a e χ φ₁ φ₂ : ℝ)
    (hφ₁ : Real.sin φ₁ = 0) (hφ₂ : Real.sin φ₂ = 0) :
    res1132ConsField P G a e χ (Sum.elim ![φ₁, φ₂] 0) = 0 := by
  rw [← res1132Field_zero_damping P G a e χ 0 0, res1132Field_eq_core]
  exact spinSpinFieldCore_eq_zero_of_sin_eq_zero hφ₁ hφ₂

/-- The four fundamental equilibria `(0, 0)`, `(0, π)`, `(π, 0)`, and `(π, π)` (`J₁ = J₂ = 0`) of
the conservative `(1:1, 3:2)` system. -/
theorem res1132ConsField_equilibria (P : BinaryEllipsoids) (G a e χ : ℝ) :
    res1132ConsField P G a e χ 0 = 0 ∧
      res1132ConsField P G a e χ (Sum.elim ![0, Real.pi] 0) = 0 ∧
      res1132ConsField P G a e χ (Sum.elim ![Real.pi, 0] 0) = 0 ∧
      res1132ConsField P G a e χ (Sum.elim ![Real.pi, Real.pi] 0) = 0 := by
  have h00 : (0 : Fin 2 ⊕ Fin 2 → ℝ) = Sum.elim ![0, 0] 0 := by
    ext (i | i) <;> fin_cases i <;> simp
  exact ⟨h00 ▸ res1132ConsField_equilibrium_of_sin_eq_zero P G a e χ 0 0
      Real.sin_zero Real.sin_zero,
    res1132ConsField_equilibrium_of_sin_eq_zero P G a e χ 0 Real.pi Real.sin_zero Real.sin_pi,
    res1132ConsField_equilibrium_of_sin_eq_zero P G a e χ Real.pi 0 Real.sin_pi Real.sin_zero,
    res1132ConsField_equilibrium_of_sin_eq_zero P G a e χ Real.pi Real.pi Real.sin_pi Real.sin_pi⟩

/-- Restoring coefficient $a_1$ at `(0, 0, 0, 0)` for the `(1:1, 3:2)` resonance. -/
def res1132CoeffA₁ (P : BinaryEllipsoids) (G a e χ : ℝ) : ℝ :=
  -((coupling1132 P G a e).K₁ + χ * ((coupling1132 P G a e).K₂ + 2 * (coupling1132 P G a e).K₃ +
    (coupling1132 P G a e).K₄ + (coupling1132 P G a e).K₅))
/-- Restoring coupling coefficient $b_1$ at `(0, 0, 0, 0)` for the `(1:1, 3:2)` resonance. -/
def res1132CoeffB₁ (P : BinaryEllipsoids) (G a e χ : ℝ) : ℝ :=
  -χ * ((coupling1132 P G a e).K₄ - (coupling1132 P G a e).K₅)
/-- Restoring coupling coefficient $a_2$ at `(0, 0, 0, 0)` for the `(1:1, 3:2)` resonance. -/
def res1132CoeffA₂ (P : BinaryEllipsoids) (G a e χ : ℝ) : ℝ :=
  -χ * ((coupling1132 P G a e).L₄ - (coupling1132 P G a e).L₅)
/-- Restoring coefficient $b_2$ at `(0, 0, 0, 0)` for the `(1:1, 3:2)` resonance. -/
def res1132CoeffB₂ (P : BinaryEllipsoids) (G a e χ : ℝ) : ℝ :=
  -((coupling1132 P G a e).L₁ + χ * ((coupling1132 P G a e).L₂ + 2 * (coupling1132 P G a e).L₃ +
    (coupling1132 P G a e).L₄ + (coupling1132 P G a e).L₅))
/-- Definitional expansion of `res1132CoeffA₁`. -/
theorem res1132CoeffA₁_def (P : BinaryEllipsoids) (G a e χ : ℝ) :
    res1132CoeffA₁ P G a e χ = -((coupling1132 P G a e).K₁ + χ * ((coupling1132 P G a e).K₂ +
      2 * (coupling1132 P G a e).K₃ + (coupling1132 P G a e).K₄ + (coupling1132 P G a e).K₅)) := rfl
/-- Definitional expansion of `res1132CoeffB₁`. -/
theorem res1132CoeffB₁_def (P : BinaryEllipsoids) (G a e χ : ℝ) :
    res1132CoeffB₁ P G a e χ = -χ * ((coupling1132 P G a e).K₄ - (coupling1132 P G a e).K₅) := rfl
/-- Definitional expansion of `res1132CoeffA₂`. -/
theorem res1132CoeffA₂_def (P : BinaryEllipsoids) (G a e χ : ℝ) :
    res1132CoeffA₂ P G a e χ = -χ * ((coupling1132 P G a e).L₄ - (coupling1132 P G a e).L₅) := rfl
/-- Definitional expansion of `res1132CoeffB₂`. -/
theorem res1132CoeffB₂_def (P : BinaryEllipsoids) (G a e χ : ℝ) :
    res1132CoeffB₂ P G a e χ = -((coupling1132 P G a e).L₁ + χ * ((coupling1132 P G a e).L₂ +
      2 * (coupling1132 P G a e).L₃ + (coupling1132 P G a e).L₄ + (coupling1132 P G a e).L₅)) := rfl
/-- Exact Fréchet derivative of the dissipative `(1:1, 3:2)` vector field `res1132Field` at `0`. -/
theorem res1132Field_hasFDerivAt_zero (P : BinaryEllipsoids) (G a e χ γ₁ γ₂ μ₁ μ₂ : ℝ) :
    HasFDerivAt (res1132Field P G a e χ γ₁ γ₂ μ₁ μ₂)
      (Matrix.toLin' (dissipativeSpinSpinMatrix P.C₁ P.C₂ γ₁ γ₂ (res1132CoeffA₁ P G a e χ)
        (res1132CoeffB₁ P G a e χ) (res1132CoeffA₂ P G a e χ)
        (res1132CoeffB₂ P G a e χ))).toContinuousLinearMap 0 := by
  rw [res1132Field_eq_core]
  simpa [res1132CoeffA₁_def, res1132CoeffB₁_def, res1132CoeffA₂_def, res1132CoeffB₂_def] using
    hasFDerivAt_spinSpinFieldCore_zero P.C₁ P.C₂ χ γ₁ γ₂ (1 - μ₁) (3 / 2 - μ₂)
      (coupling1132 P G a e).K₁ (coupling1132 P G a e).K₂ (coupling1132 P G a e).K₃
      (coupling1132 P G a e).K₄ (coupling1132 P G a e).K₅ (coupling1132 P G a e).L₁
      (coupling1132 P G a e).L₂ 0 (coupling1132 P G a e).L₃ (coupling1132 P G a e).L₄
      (coupling1132 P G a e).L₅
/-- Exact Fréchet derivative of `res1132ConsField` at `(0, 0, 0, 0)` with `coupling1132`. -/
theorem res1132ConsField_hasFDerivAt_zero (P : BinaryEllipsoids) (G a e χ : ℝ) :
    HasFDerivAt (res1132ConsField P G a e χ)
      (Matrix.toLin' (conservativeSpinSpinMatrix P.C₁ P.C₂ (res1132CoeffA₁ P G a e χ)
        (res1132CoeffB₁ P G a e χ) (res1132CoeffA₂ P G a e χ)
        (res1132CoeffB₂ P G a e χ))).toContinuousLinearMap 0 := by
  rw [← res1132Field_zero_damping P G a e χ 0 0, ← dissipativeSpinSpinMatrix_zero_damping]
  exact res1132Field_hasFDerivAt_zero P G a e χ 0 0 0 0
/-- Equality between `fderiv` of `res1132ConsField` at `0` and `Matrix.toLin'`. -/
theorem res1132ConsField_fderiv_zero (P : BinaryEllipsoids) (G a e χ : ℝ) :
    fderiv ℝ (res1132ConsField P G a e χ) 0 =
      (Matrix.toLin' (conservativeSpinSpinMatrix P.C₁ P.C₂ (res1132CoeffA₁ P G a e χ)
        (res1132CoeffB₁ P G a e χ) (res1132CoeffA₂ P G a e χ)
        (res1132CoeffB₂ P G a e χ))).toContinuousLinearMap :=
  (res1132ConsField_hasFDerivAt_zero P G a e χ).fderiv
/-- Matrix of `fderiv ℝ (res1132ConsField P G a e χ) 0` in the standard basis. -/
theorem res1132ConsField_fderiv_matrix_zero (P : BinaryEllipsoids) (G a e χ : ℝ) :
    LinearMap.toMatrix' (fderiv ℝ (res1132ConsField P G a e χ) 0).toLinearMap =
      conservativeSpinSpinMatrix P.C₁ P.C₂ (res1132CoeffA₁ P G a e χ)
        (res1132CoeffB₁ P G a e χ) (res1132CoeffA₂ P G a e χ)
        (res1132CoeffB₂ P G a e χ) :=
  toMatrix'_fderiv_of_hasFDerivAt (res1132ConsField_hasFDerivAt_zero P G a e χ)

/-! ### 5. `(1:1, 3:2)` Linear Stability, Sharpness, and Patroclus–Menoetius Witness -/

/-- **Zero-real-part `(1:1, 3:2)` spin-orbit linear stability**: for `0 < G`, `0 < a`,
`0 ≤ e < √(2/5)`, and `χ = 0` (spin-orbit), every complex eigenvalue `μ` of the `fderiv` matrix of
`res1132ConsField` at `(0, 0, 0, 0)` satisfies `μ.re = 0`. -/
theorem res1132_spinOrbit_eigenvalues_re_zero (P : BinaryEllipsoids) {G a e : ℝ}
    (hG : 0 < G) (ha : 0 < a) (he0 : 0 ≤ e) (he : e < Real.sqrt (2 / 5)) {μ : ℂ}
    (hμ : ((LinearMap.toMatrix' (fderiv ℝ (res1132ConsField P G a e 0) 0).toLinearMap).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot μ) : μ.re = 0 := by
  rw [res1132ConsField_fderiv_matrix_zero, res1132CoeffA₁_def, res1132CoeffB₁_def,
    res1132CoeffA₂_def, res1132CoeffB₂_def] at hμ
  simp only [zero_mul, add_zero, neg_zero] at hμ
  have hM₁ := P.M₁_pos; have hM₂ := P.M₂_pos; have hd₁ := P.d₁_nonneg; have hd₂ := P.d₂_nonneg
  have he2 : e ^ 2 < 2 / 5 := sq_lt_of_nonneg_of_lt_sqrt he0 (by norm_num) he
  have hK₁ : 0 ≤ (coupling1132 P G a e).K₁ := by
    simp only [coupling1132_K₁]; exact mul_nonneg (by positivity) (by linarith)
  have hL₁ : 0 ≤ (coupling1132 P G a e).L₁ := by simp only [coupling1132_L₁]; positivity
  exact re_eq_zero_of_isRoot_conservativeSpinSpinMatrix_uncoupled P.C₁_pos P.C₂_pos
    (by linarith) (by linarith) hμ

/-- **Purely imaginary `(1:1, 3:2)` spin-orbit linear stability**: for strictly triaxial bodies,
`0 < G`, `0 < a`, `0 < e < √(2/5)`, and `χ = 0`, every complex eigenvalue `μ` of the `fderiv`
matrix of `res1132ConsField` at `(0, 0, 0, 0)` is purely imaginary and nonzero
(`μ.re = 0 ∧ μ.im ≠ 0`). -/
theorem res1132_spinOrbit_eigenvalues_purelyImag (P : BinaryEllipsoids) {G a e : ℝ}
    (ht₁ : P.primary.IsStrictlyTriaxial) (ht₂ : P.secondary.IsStrictlyTriaxial)
    (hG : 0 < G) (ha : 0 < a) (he0 : 0 < e) (he : e < Real.sqrt (2 / 5)) {μ : ℂ}
    (hμ : ((LinearMap.toMatrix' (fderiv ℝ (res1132ConsField P G a e 0) 0).toLinearMap).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot μ) : μ.re = 0 ∧ μ.im ≠ 0 := by
  rw [res1132ConsField_fderiv_matrix_zero, res1132CoeffA₁_def, res1132CoeffB₁_def,
    res1132CoeffA₂_def, res1132CoeffB₂_def] at hμ
  simp only [zero_mul, add_zero, neg_zero] at hμ
  have hd₁ : 0 < P.d₁ := (TriaxialEllipsoid.isStrictlyTriaxial_iff_oblatenessD_pos _).mp ht₁
  have hd₂ : 0 < P.d₂ := (TriaxialEllipsoid.isStrictlyTriaxial_iff_oblatenessD_pos _).mp ht₂
  have hK₁ := (coupling1132_sqrt_and_zero_ecc (P := P) hd₁ hd₂ hG ha he0.le).1 he
  have hL₁ := ((coupling1132_signs (P := P) hd₁ hd₂ hG ha).2.2.2 he0).1
  exact re_eq_zero_and_im_ne_zero_of_isRoot_conservativeSpinSpinMatrix_uncoupled
    P.C₁_pos P.C₂_pos (by linarith) (by linarith) hμ

/-- **Threshold sharpness for `(1:1, 3:2)` spin-orbit stability**: whenever
`P.primary.IsStrictlyTriaxial`, `0 < G`, `0 < a`, and `√(2/5) < e` (in particular for
`√(2/5) < e < 1`), the linearized `(1:1, 3:2)` spin-orbit matrix (`χ = 0`) at `(0, 0, 0, 0)`
admits an eigenvalue `μ : ℂ` with `0 < μ.re`. -/
theorem res1132_spinOrbit_instability_witness (P : BinaryEllipsoids) {G a e : ℝ}
    (ht₁ : P.primary.IsStrictlyTriaxial) (hG : 0 < G) (ha : 0 < a)
    (he : Real.sqrt (2 / 5) < e) :
    ∃ μ : ℂ, 0 < μ.re ∧
      ((LinearMap.toMatrix' (fderiv ℝ (res1132ConsField P G a e 0) 0).toLinearMap).map
        (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
  have hd₁ : 0 < P.d₁ := (TriaxialEllipsoid.isStrictlyTriaxial_iff_oblatenessD_pos _).mp ht₁
  have hM₂ := P.M₂_pos; have he2 : 2 / 5 < e ^ 2 := sq_gt_of_sqrt_lt (by norm_num) he
  have hK₁_neg : (coupling1132 P G a e).K₁ < 0 := by
    simp only [coupling1132_K₁]; exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have ha₁_pos : 0 < res1132CoeffA₁ P G a e 0 := by rw [res1132CoeffA₁_def]; linarith
  obtain ⟨μ, hre, hroot⟩ := exists_re_pos_of_conservativeSpinSpinMatrix_uncoupled_pos
    P.C₁_pos P.C₂_pos (b₂ := res1132CoeffB₂ P G a e 0) (Or.inl ha₁_pos)
  refine ⟨μ, hre, ?_⟩
  rw [res1132ConsField_fderiv_matrix_zero, res1132CoeffB₁_def, res1132CoeffA₂_def]
  simpa using hroot

/-- Physical eccentricity (`√(2/5) < 3/4 < 1`) instability witness for `(1:1, 3:2)` spin-orbit
motion on `patroclusMenoetius` (`a = 18.2`). -/
theorem res1132_spinOrbit_instability_physical_witness :
    let a : ℝ := 182 / 10
    let G : ℝ := patroclusMenoetius.gravConst a
    let e : ℝ := 3 / 4
    Real.sqrt (2 / 5) < e ∧ e < 1 ∧
      ∃ μ : ℂ, 0 < μ.re ∧ ((LinearMap.toMatrix'
        (fderiv ℝ (res1132ConsField patroclusMenoetius G a e 0) 0).toLinearMap).map
        (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
  intro a G e
  have hlt : Real.sqrt (2 / 5) < e := by
    dsimp [e]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ht₁ := patroclusMenoetius_params.2.1
  have hG : 0 < G := by dsimp [G, a]; rw [patroclusMenoetius.gravConst_eq]; positivity
  exact ⟨hlt, by norm_num [e],
    res1132_spinOrbit_instability_witness patroclusMenoetius ht₁ hG (by norm_num [a]) hlt⟩

/-- **Zero-real-part `(1:1, 3:2)` spin-spin linear stability**: for `0 < G`, `0 < a`,
`0 ≤ e < 1 / √11`, and `χ = 1` (spin-spin), every complex eigenvalue `μ` of the `fderiv` matrix of
`res1132ConsField` at `(0, 0, 0, 0)` satisfies `μ.re = 0`. -/
theorem res1132_spinSpin_eigenvalues_re_zero (P : BinaryEllipsoids) {G a e : ℝ}
    (hG : 0 < G) (ha : 0 < a) (he0 : 0 ≤ e) (he : e < 1 / Real.sqrt 11) {μ : ℂ}
    (hμ : ((LinearMap.toMatrix' (fderiv ℝ (res1132ConsField P G a e 1) 0).toLinearMap).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot μ) : μ.re = 0 := by
  rw [res1132ConsField_fderiv_matrix_zero] at hμ
  obtain ⟨hK₁, hK₂, hK₃, hK₄, hK₅, hL₁, hL₂, hL₃⟩ :=
    coupling1132_nonneg_of_lt_inv_eleven P hG ha he0 he
  obtain ⟨hK4L4, hK5L5⟩ := coupling1132_L45 P G a e
  rw [res1132CoeffA₁_def, res1132CoeffB₁_def, res1132CoeffA₂_def, res1132CoeffB₂_def,
    hK4L4, hK5L5] at hμ
  exact coupled_re_zero_of_nonneg P.C₁_pos P.C₂_pos hK₁ hK₂ hK₃ hK₄ hK₅ hL₁ hL₂ hL₃ hμ

/-- **Purely imaginary `(1:1, 3:2)` spin-spin linear stability and negative restoring
coefficients**: for strictly triaxial bodies, `0 < G`, `0 < a`, `0 < e < 1 / √11`, and `χ = 1`, all
four linearization coefficients $a_1, a_2, b_1, b_2$ are strictly negative (`< 0`) and every
complex eigenvalue `μ` of the `fderiv` matrix of `res1132ConsField` at `(0, 0, 0, 0)` is purely
imaginary and nonzero (`μ.re = 0 ∧ μ.im ≠ 0`). -/
theorem res1132_spinSpin_eigenvalues_purelyImag (P : BinaryEllipsoids) {G a e : ℝ}
    (ht₁ : P.primary.IsStrictlyTriaxial) (ht₂ : P.secondary.IsStrictlyTriaxial)
    (hG : 0 < G) (ha : 0 < a) (he0 : 0 < e) (he : e < 1 / Real.sqrt 11) :
    (res1132CoeffA₁ P G a e 1 < 0 ∧ res1132CoeffA₂ P G a e 1 < 0 ∧
      res1132CoeffB₁ P G a e 1 < 0 ∧ res1132CoeffB₂ P G a e 1 < 0) ∧
    ∀ μ : ℂ, ((LinearMap.toMatrix' (fderiv ℝ (res1132ConsField P G a e 1) 0).toLinearMap).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re = 0 ∧ μ.im ≠ 0 := by
  have hd₁ : 0 < P.d₁ := (TriaxialEllipsoid.isStrictlyTriaxial_iff_oblatenessD_pos _).mp ht₁
  have hd₂ : 0 < P.d₂ := (TriaxialEllipsoid.isStrictlyTriaxial_iff_oblatenessD_pos _).mp ht₂
  have he_lt_25 : e < Real.sqrt (2 / 5) := by
    have hsq11 : Real.sqrt (1 / 11 : ℝ) = 1 / Real.sqrt 11 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    exact he.trans (hsq11 ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hsq := coupling1132_sqrt_and_zero_ecc (P := P) hd₁ hd₂ hG ha he0.le
  have hs := coupling1132_signs (P := P) (e := e) hd₁ hd₂ hG ha
  obtain ⟨hL₁, hL₂, hL₃, hK₄, hL₄, hK₅, hL₅, hKd, hLd⟩ := hs.2.2.2 he0
  have hK₁ := hsq.1 he_lt_25; have hK₂ := hs.1; have hK₃ := hsq.2.1 he
  refine ⟨⟨by rw [res1132CoeffA₁_def]; linarith, by rw [res1132CoeffA₂_def]; linarith,
      by rw [res1132CoeffB₁_def]; linarith, by rw [res1132CoeffB₂_def]; linarith⟩, fun μ hμ ↦ ?_⟩
  rw [res1132ConsField_fderiv_matrix_zero] at hμ
  obtain ⟨hK4L4, hK5L5⟩ := coupling1132_L45 P G a e
  rw [res1132CoeffA₁_def, res1132CoeffB₁_def, res1132CoeffA₂_def, res1132CoeffB₂_def,
    hK4L4, hK5L5] at hμ
  exact coupled_purelyImag_of_pos P.C₁_pos P.C₂_pos hK₁ hK₂ hK₃ hK₄ hK₅ hL₁ hL₂ hL₃ hμ

/-- **Intended-domain witness on Patroclus–Menoetius** at $a = 18.2$,
$G = \mathrm{gravConst}(18.2)$, and $e = 0.02$: simultaneous purely imaginary nonzero eigenvalues
(`μ.re = 0 ∧ μ.im ≠ 0`) for both `(3:2, 3:2)` (`χ = 0` and `χ = 1`) and `(1:1, 3:2)` (`χ = 0`
and `χ = 1`), together with strict negativity of the `(1:1, 3:2)` spin-spin coefficients
$a_1, a_2, b_1, b_2$. -/
theorem patroclusMenoetius_res32_and_res1132_witness :
    let a : ℝ := 182 / 10
    let G : ℝ := patroclusMenoetius.gravConst a
    let e : ℝ := 2 / 100
    (∀ μ : ℂ, ((LinearMap.toMatrix'
      (fderiv ℝ (res32ConsField patroclusMenoetius G a e 0) 0).toLinearMap).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re = 0 ∧ μ.im ≠ 0) ∧
    (∀ μ : ℂ, ((LinearMap.toMatrix'
      (fderiv ℝ (res32ConsField patroclusMenoetius G a e 1) 0).toLinearMap).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re = 0 ∧ μ.im ≠ 0) ∧
    (∀ μ : ℂ, ((LinearMap.toMatrix'
      (fderiv ℝ (res1132ConsField patroclusMenoetius G a e 0) 0).toLinearMap).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re = 0 ∧ μ.im ≠ 0) ∧
    (res1132CoeffA₁ patroclusMenoetius G a e 1 < 0 ∧
      res1132CoeffA₂ patroclusMenoetius G a e 1 < 0 ∧
      res1132CoeffB₁ patroclusMenoetius G a e 1 < 0 ∧
      res1132CoeffB₂ patroclusMenoetius G a e 1 < 0) ∧
    (∀ μ : ℂ, ((LinearMap.toMatrix'
      (fderiv ℝ (res1132ConsField patroclusMenoetius G a e 1) 0).toLinearMap).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re = 0 ∧ μ.im ≠ 0) := by
  intro a G e
  have ha : 0 < a := by norm_num [a]
  have he_pos : 0 < e := by norm_num [e]
  have hG : 0 < G := by dsimp [G, a]; rw [patroclusMenoetius.gravConst_eq]; positivity
  have ht₁ := patroclusMenoetius_params.2.1; have ht₂ := patroclusMenoetius_params.2.2.1
  have he_lt_11 : e < 1 / Real.sqrt 11 := by
    have hsq11 : Real.sqrt (1 / 11 : ℝ) = 1 / Real.sqrt 11 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    dsimp [e]; rw [← hsq11, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have he_lt_25 : e < Real.sqrt (2 / 5) := by
    dsimp [e]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1132 := res1132_spinSpin_eigenvalues_purelyImag
    patroclusMenoetius ht₁ ht₂ hG ha he_pos he_lt_11
  exact ⟨fun _ hμ ↦ res32_eigenvalues_purelyImag patroclusMenoetius ht₁ ht₂ hG ha he_pos
      (Or.inl rfl) hμ,
    fun _ hμ ↦ res32_eigenvalues_purelyImag patroclusMenoetius ht₁ ht₂ hG ha he_pos
      (Or.inr rfl) hμ,
    fun _ hμ ↦ res1132_spinOrbit_eigenvalues_purelyImag patroclusMenoetius ht₁ ht₂ hG ha he_pos
      he_lt_25 hμ,
    h1132.1, h1132.2⟩

end Papers.arxiv_2510_21953

end
