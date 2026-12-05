module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "On incomplete Gamma and Beta
   integrals", arXiv:2505.00470 (v1), https://arxiv.org/abs/2505.00470. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00470.MatrixNormalPDF
public import TauCeti.Probability.Distributions.Wishart.Nonsingular

import TauCeti.Probability.Distributions.Wishart.Congruence

/-!
# Central Isotropic Wishart Density and Counterexamples for Theorems 4.1 and 5.1

Formalization of the central isotropic specialization of Section 4 (Theorem 4.1) of Haoming
Wang, *"On incomplete Gamma and Beta integrals"* (`arXiv:2505.00470`), together with formal
counterexamples documenting the normalizing-constant and hypergeometric discrepancies in
Theorems 4.1 and 5.1:

* `nonsingularWishartPDFReal_inv_diag_eq` — the true Wishart density of $\frac{1}{n} T$ (where
  $T = B^\top X^\top X B \sim W_p(n, \mathrm{diag}(\lambda)^{-1}) = W_p(n, n U^{-1})$) in the
  central ($M = 0$) isotropic regime $A_{jj} = \lambda_j I_n$, $A_{jj'} = 0$ ($j \neq j'$),
  matching `TauCeti.Probability.nonsingularWishartPDFReal n U⁻¹` ($U = n\,\mathrm{diag}(\lambda)$)
  and differing from Eq. (4.1) of Theorem 4.1 by $n^{np/2} = |U|^{n/2}/|\varTheta|^{1/2}$;
* `theorem4_1_claimed_density_integral_eq_half` — explicit counterexample ($n = 2, p = 1,
  \varTheta = I_2, B = I_1, U = (2), M = 0$) satisfying every standing and local hypothesis of
  Theorem 4.1, for which $T \sim W_1(2, I_1)$ has true density
  $\frac{1}{2} \exp(-T_{00}/2)$, while the density claimed in Eq. (4.1) equals
  $\frac{1}{2} \exp(-T_{00})$ and integrates to $\frac{1}{2} \neq 1$;
* `theorem5_1_claimed_density_one_dim_neg` — explicit numerical witness showing that in the
  $p = 1, n_1 = n_2 = 2, \varTheta_1 = \varTheta_2 = \frac{1}{2} I_2, U_1 = U_2 = I_1$
  specialization of Theorem 5.1 (Eq. (5.1)), the claimed density factor
  $c\, s^{(n_1-2)/2} {}_1F_1(2; 1; -\frac{1}{2}(1 + s))$ evaluates to $-\frac{1}{8} e^{-2} < 0$ at
  $s = 3$ (and with $|\varTheta_1|^{1/2} |\varTheta_2|^{1/2} = \frac{1}{4}$ yields
  $-\frac{1}{32} e^{-2} < 0$, proved in `theorem5_1_refutation`).

## Main declarations

* `Papers.arxiv_2505_00470.theorem4_1_claimed_density` — the central density expression written in
  Theorem 4.1, Eq. (4.1).
* `Papers.arxiv_2505_00470.nonsingularWishartPDFReal_inv_diag_eq` — exact central Wishart density
  for $W_p(n, U^{-1})$ when $U = n\,\mathrm{diag}(\lambda)$, exhibiting the factor $n^{np/2}$
  relative to `theorem4_1_claimed_density`.
* `Papers.arxiv_2505_00470.theorem4_1_claimed_density_integral_eq_half` — proof that the claimed
  central density in Eq. (4.1) integrates to $1/2 \neq 1$ at $n = 2, p = 1, \varTheta = I_2$.
* `Papers.arxiv_2505_00470.theorem5_1_claimed_density_one_dim_neg` — proof that the $p = 1,
  n_1 = n_2 = 2$ specialization of Theorem 5.1 (Eq. (5.1)) is negative at $s = 3$.

## Source correspondence

* Section 4, Theorem 4.1, Eq. (4.1):
  `theorem4_1_claimed_density`, `nonsingularWishartPDFReal_inv_diag_eq`,
  `theorem4_1_claimed_density_integral_eq_half`.
* Section 5, Theorem 5.1, Eq. (5.1):
  `theorem5_1_claimed_density_one_dim_neg`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Kronecker Matrix ENNReal

namespace Papers.arxiv_2505_00470

section CentralTheorem41

variable {n p : ℕ}

/-- The central ($M = 0$) density expression written in Theorem 4.1 (Eq. (4.1)):
$$f_{\mathrm{claim}}(T) = \frac{|\varTheta|^{1/2}}{2^{np/2} \Gamma_p(n/2)}
\mathrm{etr}\left(-\frac{1}{2} U T\right) |T|^{(n-p-1)/2}.$$ -/
def theorem4_1_claimed_density (n : ℕ) (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ)
    (U T : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Θ.det ^ ((1 : ℝ) / 2) /
      ((2 : ℝ) ^ ((n : ℝ) * (p : ℝ) / 2) * TauCeti.multivariateGamma p ((n : ℝ) / 2)) *
    etr ((-(1 / 2 : ℝ)) • (U * T)) *
    T.det ^ (((n : ℝ) - (p : ℝ) - 1) / 2)

theorem theorem4_1_claimed_density_def (n : ℕ) (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ)
    (U T : Matrix (Fin p) (Fin p) ℝ) :
    theorem4_1_claimed_density n Θ U T =
      Θ.det ^ ((1 : ℝ) / 2) /
          ((2 : ℝ) ^ ((n : ℝ) * (p : ℝ) / 2) * TauCeti.multivariateGamma p ((n : ℝ) / 2)) *
        etr ((-(1 / 2 : ℝ)) • (U * T)) *
        T.det ^ (((n : ℝ) - (p : ℝ) - 1) / 2) := by rfl

/-- Exact nonsingular Wishart density `TauCeti.Probability.nonsingularWishartPDFReal n U⁻¹` on
the positive-definite cone when $U = n\,\mathrm{diag}(\lambda)$ and
$\varTheta = I_n \otimes (B\,\mathrm{diag}(\lambda)\,B^\top)$ with $\lambda_j > 0$ and
$B$ orthogonal: the $W_p(n, U^{-1})$ Wishart density equals $n^{np/2}$ times
`theorem4_1_claimed_density`. -/
theorem nonsingularWishartPDFReal_inv_diag_eq
    (b : Fin p → Fin p → ℝ) (hb : IsOrthonormalFamily b)
    (lam : Fin p → ℝ) (hlam : ∀ j : Fin p, 0 < lam j)
    {T : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hT : (T : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    let U : Matrix (Fin p) (Fin p) ℝ := (n : ℝ) • Matrix.diagonal lam
    let Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ :=
      (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ
        (colsMatrix b * Matrix.diagonal lam * (colsMatrix b)ᵀ)
    TauCeti.Probability.nonsingularWishartPDFReal (n : ℝ) U⁻¹ T =
      (n : ℝ) ^ ((n : ℝ) * (p : ℝ) / 2) *
        theorem4_1_claimed_density n Θ U (T : Matrix (Fin p) (Fin p) ℝ) := by
  intro U Θ
  rw [TauCeti.Probability.nonsingularWishartPDFReal_of_posDef (n : ℝ) U⁻¹ hT,
    theorem4_1_claimed_density_def]
  have hB_det : (colsMatrix b).det ^ 2 = 1 := by
    have hmul := congrArg Matrix.det (colsMatrix_mul_transpose_eq_one hb)
    simpa [Matrix.det_mul, Matrix.det_transpose, sq] using hmul
  have hΘ_det : Θ.det = (∏ j : Fin p, lam j) ^ n := by
    simp only [Θ, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul,
      Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fintype.card_fin]
    have hcomm : (colsMatrix b).det * (∏ i : Fin p, lam i) * (colsMatrix b).det =
        (colsMatrix b).det ^ 2 * ∏ i : Fin p, lam i := by ring
    rw [hcomm, hB_det, one_mul]
  have hprod_pos : 0 < ∏ j : Fin p, lam j := Finset.prod_pos fun j _ => hlam j
  have hU_det : U.det = (n : ℝ) ^ p * ∏ j : Fin p, lam j := by
    simp [U, Matrix.det_diagonal]
  have hU_inv_det : U⁻¹.det = (U.det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hU_det_nonneg : 0 ≤ U.det := by
    rw [hU_det]
    positivity
  have hU_inv_inv : U⁻¹⁻¹ = U := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [U]
    · have hU_pos : 0 < U.det := by
        rw [hU_det]
        positivity
      exact Matrix.nonsing_inv_nonsing_inv U (IsUnit.mk0 _ hU_pos.ne')
  rw [hU_inv_inv, hU_inv_det, Real.inv_rpow hU_det_nonneg, hU_det,
    Real.mul_rpow (pow_nonneg (Nat.cast_nonneg n) _) hprod_pos.le,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg n), hΘ_det,
    ← Real.rpow_natCast_mul hprod_pos.le,
    etr_def, Matrix.trace_smul, smul_eq_mul]
  have hexp : (-(1 / 2 : ℝ)) * (U * (T : Matrix (Fin p) (Fin p) ℝ)).trace =
      -(U * (T : Matrix (Fin p) (Fin p) ℝ)).trace / 2 := by ring
  have hnp : (p : ℝ) * ((n : ℝ) / 2) = (n : ℝ) * (p : ℝ) / 2 := by ring
  have hnp2 : (n : ℝ) * ((1 : ℝ) / 2) = (n : ℝ) / 2 := by ring
  rw [hexp, hnp, hnp2]
  by_cases hΓ : TauCeti.multivariateGamma p ((n : ℝ) / 2) = 0
  · simp [hΓ]
  · field_simp [hΓ, (Real.rpow_pos_of_pos two_pos _).ne',
      (Real.rpow_pos_of_pos hprod_pos _).ne']

end CentralTheorem41

section ErrataCounterexamples

/-- **Counterexample for Theorem 4.1 (Eq. (4.1))**: for $n = 2, p = 1$,
$b_0 = (1)$, $A_{00} = I_2$, $\varTheta = I_2 \otimes I_1 = I_2$, and
$U = \mathrm{quadFormRateMatrix}\, A = 2 \cdot I_1$:
1. All standing and local hypotheses of Theorem 4.1 hold (`Θ.PosDef`, `IsTypeT1 Θ`,
   `IsOrthonormalFamily b`, `U 0 0 = 2 > 0`, `n = 2 > 0 = p - 1`).
2. Yet `theorem4_1_claimed_density 2 Θ U T` equals
   `(1 / 2) * TauCeti.Probability.nonsingularWishartPDFReal 2 U⁻¹ T` for every positive definite
   $1 \times 1$ symmetric matrix $T$, so its integral over the symmetric matrix space with respect
   to `TauCeti.symmetricLebesgue 1` equals $1 / 2 \neq 1$. -/
theorem theorem4_1_claimed_density_integral_eq_half :
    let b : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
    let A : Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1
    let Θ : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1
    let U : Matrix (Fin 1) (Fin 1) ℝ := quadFormRateMatrix A
    Θ.PosDef ∧ IsTypeT1 Θ ∧ IsOrthonormalFamily b ∧ 0 < U 0 0 ∧
      (∀ T : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ),
        (T : Matrix (Fin 1) (Fin 1) ℝ).PosDef →
          theorem4_1_claimed_density 2 Θ U (T : Matrix (Fin 1) (Fin 1) ℝ) =
            (1 / 2 : ℝ) * TauCeti.Probability.nonsingularWishartPDFReal 2 U⁻¹ T) ∧
      (∫ T : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ),
          Set.indicator {T : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) |
              (T : Matrix (Fin 1) (Fin 1) ℝ).PosDef}
            (fun T => theorem4_1_claimed_density 2 Θ U (T : Matrix (Fin 1) (Fin 1) ℝ)) T
            ∂TauCeti.symmetricLebesgue 1) = 1 / 2 ∧
      (∫ T : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ),
          Set.indicator {T : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) |
              (T : Matrix (Fin 1) (Fin 1) ℝ).PosDef}
            (fun T => theorem4_1_claimed_density 2 Θ U (T : Matrix (Fin 1) (Fin 1) ℝ)) T
            ∂TauCeti.symmetricLebesgue 1) ≠ 1 := by
  intro b A Θ U
  have hb : IsOrthonormalFamily b := by
    intro i j
    fin_cases i; fin_cases j
    simp [b, dotProduct]
  have hΘ_pos : Θ.PosDef := Matrix.PosDef.one
  have hΘ_T1 : IsTypeT1 Θ := by
    refine ⟨hΘ_pos, b, A, hb, ?_, ?_, ?_⟩
    · intro j j' k l
      fin_cases j; fin_cases j'; fin_cases k <;> fin_cases l <;>
        simp [A, b, Θ, blockPrecision_apply, dotProduct, Matrix.mulVec]
    · intro j j' k hjj'
      fin_cases j; fin_cases j'
      exact absurd rfl hjj'
    · ext ⟨k, u⟩ ⟨l, v⟩
      fin_cases k <;> fin_cases l <;> fin_cases u <;> fin_cases v <;>
        simp [Θ, A, b]
  have hU_eq : U = (2 : ℝ) • Matrix.diagonal (fun _ : Fin 1 => (1 : ℝ)) := by
    ext i j
    fin_cases i; fin_cases j
    simp [U, quadFormRateMatrix_apply, A, Matrix.trace]
  have hU00 : 0 < U 0 0 := by
    rw [hU_eq]
    norm_num
  have hΘ_eq :
      Θ = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
        (colsMatrix b * Matrix.diagonal (fun _ : Fin 1 => (1 : ℝ)) * (colsMatrix b)ᵀ) := by
    ext ⟨k, u⟩ ⟨l, v⟩
    fin_cases k <;> fin_cases l <;> fin_cases u <;> fin_cases v <;>
      simp [Θ, b, colsMatrix_apply, Matrix.mul_apply]
  have hpoint :
      ∀ T : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ),
        (T : Matrix (Fin 1) (Fin 1) ℝ).PosDef →
          theorem4_1_claimed_density 2 Θ U (T : Matrix (Fin 1) (Fin 1) ℝ) =
            (1 / 2 : ℝ) * TauCeti.Probability.nonsingularWishartPDFReal 2 U⁻¹ T := by
    intro T hT
    have hwish := nonsingularWishartPDFReal_inv_diag_eq (n := 2) (p := 1)
      b hb (fun _ => 1) (fun _ => zero_lt_one) hT
    dsimp only at hwish
    simp only [Nat.cast_ofNat, Nat.cast_one] at hwish
    rw [← hU_eq, ← hΘ_eq] at hwish
    have h2 : (2 : ℝ) ^ ((2 : ℝ) * 1 / 2) = 2 := by norm_num
    rw [h2] at hwish
    linarith
  have hU_pos : U.PosDef := by
    rw [hU_eq]
    exact (Matrix.PosDef.diagonal fun _ => zero_lt_one).smul (by norm_num)
  have hU_inv_pos : U⁻¹.PosDef := hU_pos.inv
  have hdeg : ((1 : ℕ) : ℝ) - 1 < (2 : ℝ) := by norm_num
  have hprob : IsProbabilityMeasure (TauCeti.Probability.nonsingularWishartMeasure 2 U⁻¹) :=
    TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure hU_inv_pos hdeg
  have hint_wish :
      (∫ T : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ),
          TauCeti.Probability.nonsingularWishartPDFReal 2 U⁻¹ T
            ∂TauCeti.symmetricLebesgue 1) = 1 := by
    have huniv :
        TauCeti.Probability.nonsingularWishartMeasure 2 U⁻¹ Set.univ = 1 := measure_univ
    rw [TauCeti.Probability.nonsingularWishartMeasure_of_posDef hU_inv_pos hdeg,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    have hfin : ∀ᵐ T ∂TauCeti.symmetricLebesgue 1,
        TauCeti.Probability.nonsingularWishartPDF 2 U⁻¹ T < ⊤ :=
      ae_of_all _ fun T =>
        lt_top_iff_ne_top.2 (TauCeti.Probability.nonsingularWishartPDF_ne_top 2 U⁻¹ T)
    have htoReal := integral_toReal
      (TauCeti.Probability.measurable_nonsingularWishartPDF 2 U⁻¹).aemeasurable hfin
    simp only [TauCeti.Probability.toReal_nonsingularWishartPDF hU_inv_pos hdeg] at htoReal
    rw [htoReal, huniv, ENNReal.toReal_one]
  have hint_half :
      (∫ T : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ),
          Set.indicator {T : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) |
              (T : Matrix (Fin 1) (Fin 1) ℝ).PosDef}
            (fun T => theorem4_1_claimed_density 2 Θ U (T : Matrix (Fin 1) (Fin 1) ℝ)) T
            ∂TauCeti.symmetricLebesgue 1) = 1 / 2 := by
    have hae :
        Set.indicator {T : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) |
            (T : Matrix (Fin 1) (Fin 1) ℝ).PosDef}
          (fun T => theorem4_1_claimed_density 2 Θ U (T : Matrix (Fin 1) (Fin 1) ℝ)) =
          fun T => (1 / 2 : ℝ) * TauCeti.Probability.nonsingularWishartPDFReal 2 U⁻¹ T := by
      funext T
      by_cases hT : (T : Matrix (Fin 1) (Fin 1) ℝ).PosDef
      · rw [Set.indicator_of_mem hT, hpoint T hT]
      · rw [Set.indicator_of_notMem hT,
          TauCeti.Probability.nonsingularWishartPDFReal_of_not_posDef 2 U⁻¹ hT, mul_zero]
    rw [hae, integral_const_mul, hint_wish, mul_one]
  refine ⟨hΘ_pos, hΘ_T1, hb, hU00, hpoint, hint_half, by linarith⟩

/-- **Numerical witness for Theorem 5.1 (Eq. (5.1))**: in the $p = 1$,
$n_1 = n_2 = 2$, $\varTheta_1 = \varTheta_2 = \frac{1}{2} I_2$, $U_1 = U_2 = I_1$ specialization,
the hypergeometric density factor
$c\, s^{(n_1-2)/2} {}_1F_1(2; 1; -\frac{1}{2}(1 + s)) = c (1 - \frac{1 + s}{2}) e^{-(1 + s)/2}$
evaluates at $s = 3$ to $-\frac{1}{8} e^{-2} < 0$, violating nonnegativity of a probability density
(see `theorem5_1_refutation` for the full $T_1$ counterexample with distinct precisions
$\varTheta_1 = I_2 \neq \frac{1}{2} I_2 = \varTheta_2$, $U_1 = 2 I_1, U_2 = I_1$, evaluating to
$-\frac{3}{32} e^{-5/2} < 0$ at $s = 3$). -/
theorem theorem5_1_claimed_density_one_dim_neg :
    let s : ℝ := 3
    let c : ℝ := TauCeti.multivariateGamma 1 ((2 + 2 + 1 + 1 : ℝ) / 2) /
      ((2 : ℝ) ^ ((2 + 2 : ℝ) * 1) * multivariateBeta 1 (2 / 2) (2 / 2) *
        TauCeti.multivariateGamma 1 ((1 + 1 : ℝ) / 2))
    let f11_val : ℝ := (1 - (1 + s) / 2) * Real.exp (-(1 + s) / 2)
    c * s ^ (((2 : ℝ) - 1 - 1) / 2) * f11_val < 0 := by
  intro s c f11_val
  have hc_pos : 0 < c := by
    dsimp only [c]
    have h1 : 0 < TauCeti.multivariateGamma 1 ((2 + 2 + 1 + 1 : ℝ) / 2) :=
      TauCeti.multivariateGamma_pos (by norm_num)
    have h2 : 0 < multivariateBeta 1 (2 / 2) (2 / 2) :=
      multivariateBeta_pos (by norm_num) (by norm_num)
    have h3 : 0 < TauCeti.multivariateGamma 1 ((1 + 1 : ℝ) / 2) :=
      TauCeti.multivariateGamma_pos (by norm_num)
    positivity
  have hf_neg : f11_val < 0 := by
    dsimp only [f11_val, s]
    have hexp : 0 < Real.exp (-(1 + (3 : ℝ)) / 2) := Real.exp_pos _
    nlinarith
  have hs_pow : s ^ (((2 : ℝ) - 1 - 1) / 2) = 1 := by
    dsimp only [s]
    norm_num
  rw [hs_pow, mul_one]
  exact mul_neg_of_pos_of_neg hc_pos hf_neg

end ErrataCounterexamples

end Papers.arxiv_2505_00470
