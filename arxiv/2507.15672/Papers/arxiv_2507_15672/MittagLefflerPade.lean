module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Starovoitov, I. V. Kruglikov, T. M.
   Osnach, "Consistent rational approximations of power series, trigonometric series and series
   of Chebyshev polynomials", arXiv:2507.15672v1, https://arxiv.org/abs/2507.15672v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric
public import PaperLib.NumericalAnalysis.Approximation.HermitePade
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary

/-!
# Mittag–Leffler System `E_{k,γ}`, Weight `U_γ`, and Aptekarev Polynomials

Formalization of the foundational definitions and Section 1.3 preliminaries of
Starovoitov–Kruglikov–Osnach (`arXiv:2507.15672`, Eqs. (7) and (10)), proved under standard Lean
axioms.

## Main declarations

* `NonNegIntFree`: parameter condition $\gamma \in \mathbb{R} \setminus \{0, -1, -2, \dots\}$.
* `mittagLefflerSeriesReal`, `mittagLefflerSeries`, `systemEReal`, `systemE`: real and complex
  formal power series $E_\gamma(\lambda z) = {}_1\mathrm{F}_1(1; \gamma; \lambda z)$ and system
  $\mathbf{E}_{k,\gamma}(z) = \{E_\gamma(\lambda_j z)\}_{j=1}^k$, with entire convergence
  (`mittagLefflerSeries_radius_top`, `summable_mittagLefflerSeries`), evaluation identities
  (`mittagLefflerSeries_evalSeries`, `mittagLefflerSeriesReal_tsum`), and
  $E_1(z) = \exp z$ (`mittagLefflerSeries_eq_exp_of_one`).
* `lamPoly`, `aptekarevWeight`: characteristic polynomial $P_\lambda(x)$ and Aptekarev weight
  $U_\gamma(x) = x^{n+\gamma-1} \prod_{p=1}^k (x - \lambda_p)^{m_p}$.
* `aptekarevDenPolyReal`, `aptekarevDenPoly`, `aptekarevNumPolyReal`, `aptekarevNumPoly`: explicit
  Aptekarev Hermite–Padé denominator and numerator polynomials over `ℝ` and `ℂ` with degree and
  coefficient API.
-/

public section

open Filter MeasureTheory Polynomial PowerSeries Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2507_15672

section Helpers

theorem coeff_sum_C_mul_X_pow {K : Type*} [Semiring K] (N : ℕ) (f : ℕ → K) (p : ℕ) :
    (∑ i ∈ Finset.range N, Polynomial.C (f i) * Polynomial.X ^ i).coeff p =
      if p < N then f p else 0 := by
  rw [Polynomial.finsetSum_coeff]
  split_ifs with hp
  · rw [Finset.sum_eq_single p]
    · simp
    · intro i _ hne
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
      intro heq; exact absurd heq.symm hne
    · exact fun h ↦ absurd (Finset.mem_range.mpr hp) h
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
    intro heq; omega

theorem natDegree_sum_C_mul_X_pow_le {K : Type*} [Semiring K] (d : ℕ) (f : ℕ → K) :
    (∑ i ∈ Finset.range (d + 1), Polynomial.C (f i) * Polynomial.X ^ i).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun p hp ↦ ?_
  rw [coeff_sum_C_mul_X_pow, ite_eq_right_iff]; intro hlt; omega

theorem coeff_poly_mul_series_of_le {K : Type*} [CommRing K] {Q : K[X]} {m N : ℕ}
    (hQ : Q.natDegree ≤ m) (hmN : m ≤ N) (f : K⟦X⟧) :
    ((Q : K⟦X⟧) * f).coeff N =
      ∑ s ∈ Finset.range (m + 1), Q.coeff (m - s) * f.coeff (N - m + s) := by
  rw [PowerSeries.coeff_mul, ← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ ↦ p.1 ≤ m)]
  · refine Finset.sum_bij (fun p _ ↦ m - p.1)
      (fun p hp ↦ Finset.mem_range.mpr (by rw [Finset.mem_filter] at hp; omega))
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp₁ hp₂
        ext <;> omega)
      (fun s hs ↦ ⟨(m - s, N - m + s), by
        rw [Finset.mem_range] at hs
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by omega, by omega⟩, by rw [Finset.mem_range] at hs; omega⟩)
      (fun p hp ↦ by
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [Polynomial.coeff_coe, Nat.sub_sub_self hp.2, show p.2 = N - m + (m - p.1) by omega])
  · intro p _ hp; by_contra hle
    exact hp (by
      rw [Polynomial.coeff_coe,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.trans_lt (not_le.mp hle)), zero_mul])

theorem coe_poly_map_ofReal (P : ℝ[X]) :
    ((P.map Complex.ofRealHom : ℂ[X]) : ℂ⟦X⟧) =
      PowerSeries.map Complex.ofRealHom (P : ℝ⟦X⟧) := by
  ext r; simp

theorem ascPochhammer_eval_ofReal (γ : ℝ) (p : ℕ) :
    ((Polynomial.eval γ (ascPochhammer ℝ p) : ℝ) : ℂ) = (ascPochhammer ℂ p).eval (γ : ℂ) := by
  rw [← Complex.ofRealHom_eq_coe,
    ← Polynomial.eval₂_at_apply Complex.ofRealHom γ (p := ascPochhammer ℝ p),
    Complex.ofRealHom_eq_coe, ← ascPochhammer_eval₂ Complex.ofRealHom p (γ : ℂ)]

end Helpers

/-! ### Section 1: Mittag–Leffler Series `E_γ` and System `E_{k,γ}` -/

section SeriesDef

/-- Condition $\gamma \in \mathbb{R} \setminus \{0, -1, -2, \dots\}$. -/
def NonNegIntFree (γ : ℝ) : Prop := ∀ kn : ℕ, (kn : ℝ) ≠ -γ

theorem nonNegIntFree_def (γ : ℝ) : NonNegIntFree γ = ∀ kn : ℕ, (kn : ℝ) ≠ -γ := by rfl

@[simp]
theorem nonNegIntFree_iff (γ : ℝ) : NonNegIntFree γ ↔ ∀ kn : ℕ, (kn : ℝ) ≠ -γ := by rfl

theorem nonNegIntFree_of_pos {γ : ℝ} (hγ : 0 < γ) : NonNegIntFree γ := by
  intro kn h; have h0 : (0 : ℝ) ≤ (kn : ℝ) := Nat.cast_nonneg kn; linarith

theorem nonNegIntFree_complex {γ : ℝ} (hγ : NonNegIntFree γ) :
    ∀ kn : ℕ, (kn : ℂ) ≠ -(γ : ℂ) := fun kn h ↦ hγ kn (by simpa using congrArg Complex.re h)

theorem ascPochhammer_eval_ne_zero_real {γ : ℝ} (hγ : NonNegIntFree γ) (p : ℕ) :
    (ascPochhammer ℝ p).eval γ ≠ 0 :=
  (ascPochhammer_eval_eq_zero_iff p γ).not.2 (by push Not; exact fun kn _ ↦ hγ kn)

theorem ascPochhammer_eval_ne_zero_complex {γ : ℝ} (hγ : NonNegIntFree γ) (p : ℕ) :
    (ascPochhammer ℂ p).eval (γ : ℂ) ≠ 0 :=
  (ascPochhammer_eval_eq_zero_iff p (γ : ℂ)).not.2
    (by push Not; exact fun kn _ ↦ nonNegIntFree_complex hγ kn)

/-- Real formal power series
$E_\gamma(\lambda X) = \sum_{p=0}^\infty \frac{\lambda^p}{(\gamma)_p} X^p$. -/
noncomputable def mittagLefflerSeriesReal (γ lam : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun p : ℕ ↦ lam ^ p / (ascPochhammer ℝ p).eval γ

theorem mittagLefflerSeriesReal_def (γ lam : ℝ) :
    mittagLefflerSeriesReal γ lam =
      PowerSeries.mk fun p : ℕ ↦ lam ^ p / (ascPochhammer ℝ p).eval γ := by rfl

@[simp]
theorem coeff_mittagLefflerSeriesReal (γ lam : ℝ) (p : ℕ) :
    (mittagLefflerSeriesReal γ lam).coeff p = lam ^ p / (ascPochhammer ℝ p).eval γ := by
  simp [mittagLefflerSeriesReal_def]

/-- Complex formal power series
$E_\gamma(\lambda X) = \sum_{p=0}^\infty \frac{\lambda^p}{(\gamma)_p} X^p$. -/
noncomputable def mittagLefflerSeries (γ lam : ℝ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun p : ℕ ↦ (lam : ℂ) ^ p / (ascPochhammer ℂ p).eval (γ : ℂ)

theorem mittagLefflerSeries_def (γ lam : ℝ) :
    mittagLefflerSeries γ lam =
      PowerSeries.mk fun p : ℕ ↦ (lam : ℂ) ^ p / (ascPochhammer ℂ p).eval (γ : ℂ) := by rfl

@[simp]
theorem coeff_mittagLefflerSeries (γ lam : ℝ) (p : ℕ) :
    (mittagLefflerSeries γ lam).coeff p = (lam : ℂ) ^ p / (ascPochhammer ℂ p).eval (γ : ℂ) := by
  simp [mittagLefflerSeries_def]

@[simp]
theorem map_mittagLefflerSeriesReal (γ lam : ℝ) :
    PowerSeries.map Complex.ofRealHom (mittagLefflerSeriesReal γ lam) =
      mittagLefflerSeries γ lam := by
  ext p
  rw [PowerSeries.coeff_map, coeff_mittagLefflerSeriesReal, coeff_mittagLefflerSeries,
    Complex.ofRealHom_eq_coe, Complex.ofReal_div, Complex.ofReal_pow, ascPochhammer_eval_ofReal]

/-- Real system $\mathbf{E}_{k,\gamma} = \{E_\gamma(\lambda_j z)\}_{j=1}^k$. -/
noncomputable def systemEReal {k : ℕ} (γ : ℝ) (lam : Fin k → ℝ) : Fin k → ℝ⟦X⟧ :=
  fun j ↦ mittagLefflerSeriesReal γ (lam j)

theorem systemEReal_def {k : ℕ} (γ : ℝ) (lam : Fin k → ℝ) :
    systemEReal γ lam = fun j ↦ mittagLefflerSeriesReal γ (lam j) := by rfl

@[simp]
theorem systemEReal_apply {k : ℕ} (γ : ℝ) (lam : Fin k → ℝ) (j : Fin k) :
    systemEReal γ lam j = mittagLefflerSeriesReal γ (lam j) := by rfl

/-- Complex system $\mathbf{E}_{k,\gamma} = \{E_\gamma(\lambda_j z)\}_{j=1}^k$. -/
noncomputable def systemE {k : ℕ} (γ : ℝ) (lam : Fin k → ℝ) : Fin k → ℂ⟦X⟧ :=
  fun j ↦ mittagLefflerSeries γ (lam j)

theorem systemE_def {k : ℕ} (γ : ℝ) (lam : Fin k → ℝ) :
    systemE γ lam = fun j ↦ mittagLefflerSeries γ (lam j) := by rfl

@[simp]
theorem systemE_apply {k : ℕ} (γ : ℝ) (lam : Fin k → ℝ) (j : Fin k) :
    systemE γ lam j = mittagLefflerSeries γ (lam j) := by rfl

theorem map_systemEReal {k : ℕ} (γ : ℝ) (lam : Fin k → ℝ) (j : Fin k) :
    PowerSeries.map Complex.ofRealHom (systemEReal γ lam j) = systemE γ lam j :=
  map_mittagLefflerSeriesReal γ (lam j)

private lemma confluentHypergeometricCoefficient_one {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    (b : 𝕂) (p : ℕ) :
    SpecialFunctions.confluentHypergeometricCoefficient (1 : 𝕂) b p =
      ((ascPochhammer 𝕂 p).eval b)⁻¹ := by
  change ((p.factorial : 𝕂)⁻¹) * (ascPochhammer 𝕂 p).eval (1 : 𝕂) *
      ((ascPochhammer 𝕂 p).eval b)⁻¹ =
    ((ascPochhammer 𝕂 p).eval b)⁻¹
  rw [ascPochhammer_eval_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)), one_mul]

private lemma mittagLeffler_term_eq_confluent {γ lam : ℝ} (z : ℂ) (p : ℕ) :
    (mittagLefflerSeries γ lam).coeff p * z ^ p =
      SpecialFunctions.confluentHypergeometricCoefficient (1 : ℂ) (γ : ℂ) p •
        ((lam : ℂ) * z) ^ p := by
  rw [coeff_mittagLefflerSeries, confluentHypergeometricCoefficient_one, smul_eq_mul, mul_pow,
    div_eq_mul_inv]; ring

theorem summable_mittagLefflerSeries {γ : ℝ} (hγ : NonNegIntFree γ) (lam : ℝ) (z : ℂ) :
    Summable fun p : ℕ ↦ (mittagLefflerSeries γ lam).coeff p * z ^ p :=
  (SpecialFunctions.summable_confluentHypergeometric (𝔸 := ℂ) (1 : ℂ) (γ : ℂ)
    (nonNegIntFree_complex hγ) ((lam : ℂ) * z)).congr
    fun p ↦ (mittagLeffler_term_eq_confluent z p).symm

theorem mittagLefflerSeries_radius_top {γ : ℝ} (hγ : NonNegIntFree γ) (lam : ℝ) :
    (mittagLefflerSeries γ lam).radius = ⊤ := by
  by_contra hne
  let r : ℝ := (mittagLefflerSeries γ lam).radius.toReal + 1
  have hr_pos : 0 < r := by positivity
  have hlim :
      Tendsto (fun p : ℕ ↦ ‖(mittagLefflerSeries γ lam).coeff p‖ * r ^ p) atTop (𝓝 0) := by
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using
      (summable_mittagLefflerSeries hγ lam (r : ℂ)).tendsto_atTop_zero.norm
  have hle : ENNReal.ofReal r ≤ (mittagLefflerSeries γ lam).radius := by
    simpa [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      Real.norm_of_nonneg hr_pos.le] using
      le_radius_of_isRestricted ((PowerSeries.isRestricted_iff' _ _).mpr hlim)
  have hrad_lt : (mittagLefflerSeries γ lam).radius < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hne]; exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (lt_add_one _)
  exact hrad_lt.not_ge hle

theorem mittagLefflerSeries_evalSeries (γ lam : ℝ) (z : ℂ) :
    (mittagLefflerSeries γ lam).evalSeries z =
      SpecialFunctions.confluentHypergeometric (1 : ℂ) (γ : ℂ) ((lam : ℂ) * z) := by
  rw [PowerSeries.evalSeries_def, SpecialFunctions.confluentHypergeometric_eq_tsum]
  exact tsum_congr (mittagLeffler_term_eq_confluent z)

theorem mittagLefflerSeriesReal_tsum (γ lam x : ℝ) :
    (∑' p : ℕ, (mittagLefflerSeriesReal γ lam).coeff p * x ^ p) =
      SpecialFunctions.confluentHypergeometric (1 : ℝ) γ (lam * x) := by
  rw [SpecialFunctions.confluentHypergeometric_eq_tsum]
  refine tsum_congr fun p ↦ ?_
  rw [coeff_mittagLefflerSeriesReal, confluentHypergeometricCoefficient_one, smul_eq_mul, mul_pow,
    div_eq_mul_inv]; ring

theorem mittagLefflerSeries_eq_exp_of_one (z : ℂ) :
    (mittagLefflerSeries 1 1).evalSeries z = Complex.exp z := by
  have h1 := nonNegIntFree_of_pos zero_lt_one
  rw [mittagLefflerSeries_evalSeries, Complex.ofReal_one, one_mul,
    SpecialFunctions.confluentHypergeometric_diag_eq_exp (a := (1 : ℂ))
      (by simpa using nonNegIntFree_complex h1), Complex.exp_eq_exp_ℂ]

end SeriesDef

/-! ### Section 2: Weight Function `U_γ` and Aptekarev Polynomials -/

section PolyDef

/-- Characteristic polynomial $P_\lambda(x) = \prod_{p=1}^k (x - \lambda_p)^{m_p}$. -/
noncomputable def lamPoly {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ) : ℝ[X] :=
  ∏ p : Fin k, (Polynomial.X - Polynomial.C (lam p)) ^ (mVec p)

theorem lamPoly_def {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ) :
    lamPoly lam mVec = ∏ p : Fin k, (Polynomial.X - Polynomial.C (lam p)) ^ (mVec p) := by rfl

theorem lamPoly_monic {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ) :
    (lamPoly lam mVec).Monic := by
  rw [lamPoly_def]
  exact Polynomial.monic_prod_of_monic _ _ fun p _ ↦ (Polynomial.monic_X_sub_C (lam p)).pow _

@[simp]
theorem natDegree_lamPoly {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ) :
    (lamPoly lam mVec).natDegree = PowerSeries.multiIndexOrder mVec := by
  rw [lamPoly_def, PowerSeries.multiIndexOrder_def,
    Polynomial.natDegree_prod_of_monic _ _ fun p _ ↦ (Polynomial.monic_X_sub_C (lam p)).pow _]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

@[simp]
theorem coeff_lamPoly_top {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ) :
    (lamPoly lam mVec).coeff (PowerSeries.multiIndexOrder mVec) = 1 := by
  rw [← natDegree_lamPoly lam mVec]; exact (lamPoly_monic lam mVec).leadingCoeff

@[simp]
theorem eval_zero_lamPoly {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ) :
    (lamPoly lam mVec).eval 0 = ∏ p : Fin k, (-lam p) ^ (mVec p) := by
  rw [lamPoly_def, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun p _ ↦ by simp [sub_eq_add_neg]

theorem eval_zero_lamPoly_ne_zero {k : ℕ} {lam : Fin k → ℝ} (hlam : ∀ p, lam p ≠ 0)
    (mVec : Fin k → ℕ) :
    (lamPoly lam mVec).eval 0 ≠ 0 := by
  rw [eval_zero_lamPoly, Finset.prod_ne_zero_iff]
  exact fun p _ ↦ pow_ne_zero _ (neg_ne_zero.mpr (hlam p))

/-- Weight function $U_\gamma(x) = x^{n+\gamma-1} \prod_{p=1}^k (x - \lambda_p)^{m_p}$. -/
noncomputable def aptekarevWeight (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (x : ℝ) : ℝ :=
  x ^ ((n : ℝ) + γ - 1) * (lamPoly lam mVec).eval x

theorem aptekarevWeight_def (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ)
    (x : ℝ) :
    aptekarevWeight γ n lam mVec x = x ^ ((n : ℝ) + γ - 1) * (lamPoly lam mVec).eval x := by rfl

/-- Explicit real Aptekarev denominator polynomial $Q_m(z; \mathbf{E}_{k,\gamma})$ with
$Q_m(0) = 1$. -/
noncomputable def aptekarevDenPolyReal (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) : ℝ[X] :=
  ∑ r ∈ Finset.range (PowerSeries.multiIndexOrder mVec + 1),
    Polynomial.C ((lamPoly lam mVec).coeff (PowerSeries.multiIndexOrder mVec - r) /
      (ascPochhammer ℝ r).eval (((n + PowerSeries.multiIndexOrder mVec - r : ℕ) : ℝ) + γ)) *
      Polynomial.X ^ r

theorem aptekarevDenPolyReal_def (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) :
    aptekarevDenPolyReal γ n lam mVec =
      ∑ r ∈ Finset.range (PowerSeries.multiIndexOrder mVec + 1),
        Polynomial.C ((lamPoly lam mVec).coeff (PowerSeries.multiIndexOrder mVec - r) /
          (ascPochhammer ℝ r).eval
            (((n + PowerSeries.multiIndexOrder mVec - r : ℕ) : ℝ) + γ)) *
          Polynomial.X ^ r := by rfl

theorem coeff_aptekarevDenPolyReal (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (r : ℕ) :
    (aptekarevDenPolyReal γ n lam mVec).coeff r =
      if r ≤ PowerSeries.multiIndexOrder mVec then
        (lamPoly lam mVec).coeff (PowerSeries.multiIndexOrder mVec - r) /
          (ascPochhammer ℝ r).eval (((n + PowerSeries.multiIndexOrder mVec - r : ℕ) : ℝ) + γ)
      else 0 := by
  rw [aptekarevDenPolyReal_def, coeff_sum_C_mul_X_pow]; simp only [Nat.lt_succ_iff]

@[simp]
theorem eval_zero_aptekarevDenPolyReal (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) :
    (aptekarevDenPolyReal γ n lam mVec).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_aptekarevDenPolyReal]
  simp [ascPochhammer_zero]

theorem natDegree_aptekarevDenPolyReal_le (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) :
    (aptekarevDenPolyReal γ n lam mVec).natDegree ≤ PowerSeries.multiIndexOrder mVec := by
  rw [aptekarevDenPolyReal_def]; exact natDegree_sum_C_mul_X_pow_le _ _

theorem ascPochhammer_shift_mul_eq (γ : ℝ) {a b : ℕ} :
    (ascPochhammer ℝ a).eval γ * (ascPochhammer ℝ b).eval (((a : ℕ) : ℝ) + γ) =
      (ascPochhammer ℝ (a + b)).eval γ := by
  simpa [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, add_comm] using
    congrArg (Polynomial.eval γ) (ascPochhammer_mul ℝ a b)

theorem ascPochhammer_shift_ne_zero {γ : ℝ} (hγ : NonNegIntFree γ) (a b : ℕ) :
    (ascPochhammer ℝ b).eval (((a : ℕ) : ℝ) + γ) ≠ 0 := fun hz ↦ by
  have hmul := ascPochhammer_shift_mul_eq γ (a := a) (b := b)
  rw [hz, mul_zero] at hmul
  exact ascPochhammer_eval_ne_zero_real hγ (a + b) hmul.symm

theorem coeff_aptekarevDenPolyReal_sub {γ : ℝ} (hγ : NonNegIntFree γ) (n : ℕ) {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) {s : ℕ} (hs : s ≤ PowerSeries.multiIndexOrder mVec) :
    (aptekarevDenPolyReal γ n lam mVec).coeff (PowerSeries.multiIndexOrder mVec - s) =
      (lamPoly lam mVec).coeff s * (ascPochhammer ℝ (n + s)).eval γ /
        (ascPochhammer ℝ (n + PowerSeries.multiIndexOrder mVec)).eval γ := by
  set m := PowerSeries.multiIndexOrder mVec
  rw [coeff_aptekarevDenPolyReal, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_le _ _) h,
    Nat.sub_sub_self hs, show n + m - (m - s) = n + s by omega]
  have hmul := ascPochhammer_shift_mul_eq γ (a := n + s) (b := m - s)
  rw [show (n + s) + (m - s) = n + m by omega] at hmul
  have h1 := ascPochhammer_eval_ne_zero_real hγ (n + s)
  have h2 := ascPochhammer_shift_ne_zero hγ (n + s) (m - s)
  rw [← hmul]; field_simp [h1, h2]

theorem natDegree_aptekarevDenPolyReal {γ : ℝ} (hγ : NonNegIntFree γ) (n : ℕ) {k : ℕ}
    {lam : Fin k → ℝ} (hlam : ∀ p, lam p ≠ 0) (mVec : Fin k → ℕ) :
    (aptekarevDenPolyReal γ n lam mVec).natDegree = PowerSeries.multiIndexOrder mVec := by
  refine le_antisymm (natDegree_aptekarevDenPolyReal_le γ n lam mVec)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_aptekarevDenPolyReal, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Nat.sub_self,
    Nat.add_sub_cancel, Polynomial.coeff_zero_eq_eval_zero]
  exact div_ne_zero (eval_zero_lamPoly_ne_zero hlam mVec)
    (ascPochhammer_shift_ne_zero hγ n (PowerSeries.multiIndexOrder mVec))

/-- Complex Aptekarev denominator polynomial $Q_m(z; \mathbf{E}_{k,\gamma}) \in \mathbb{C}[X]$. -/
noncomputable def aptekarevDenPoly (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) : ℂ[X] :=
  (aptekarevDenPolyReal γ n lam mVec).map Complex.ofRealHom

theorem aptekarevDenPoly_def (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ) :
    aptekarevDenPoly γ n lam mVec =
      (aptekarevDenPolyReal γ n lam mVec).map Complex.ofRealHom := by rfl

@[simp]
theorem eval_zero_aptekarevDenPoly (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) :
    (aptekarevDenPoly γ n lam mVec).eval 0 = 1 := by
  rw [aptekarevDenPoly_def, Polynomial.eval_map, ← Complex.ofReal_zero,
    ← Complex.ofRealHom_eq_coe, Polynomial.eval₂_at_apply, eval_zero_aptekarevDenPolyReal,
    Complex.ofRealHom_eq_coe, Complex.ofReal_one]

theorem natDegree_aptekarevDenPoly_le (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) :
    (aptekarevDenPoly γ n lam mVec).natDegree ≤ PowerSeries.multiIndexOrder mVec := by
  rw [aptekarevDenPoly_def,
    Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective]
  exact natDegree_aptekarevDenPolyReal_le γ n lam mVec

theorem natDegree_aptekarevDenPoly {γ : ℝ} (hγ : NonNegIntFree γ) (n : ℕ) {k : ℕ}
    {lam : Fin k → ℝ} (hlam : ∀ p, lam p ≠ 0) (mVec : Fin k → ℕ) :
    (aptekarevDenPoly γ n lam mVec).natDegree = PowerSeries.multiIndexOrder mVec := by
  rw [aptekarevDenPoly_def,
    Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective]
  exact natDegree_aptekarevDenPolyReal hγ n hlam mVec

theorem coeff_aptekarevDenPoly_sub {γ : ℝ} (hγ : NonNegIntFree γ) (n : ℕ) {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) {s : ℕ} (hs : s ≤ PowerSeries.multiIndexOrder mVec) :
    (aptekarevDenPoly γ n lam mVec).coeff (PowerSeries.multiIndexOrder mVec - s) =
      ((lamPoly lam mVec).coeff s : ℂ) * (ascPochhammer ℂ (n + s)).eval (γ : ℂ) /
        (ascPochhammer ℂ (n + PowerSeries.multiIndexOrder mVec)).eval (γ : ℂ) := by
  rw [aptekarevDenPoly_def, Polynomial.coeff_map, coeff_aptekarevDenPolyReal_sub hγ n lam mVec hs]
  simp [ascPochhammer_eval_ofReal]

/-- Real Aptekarev numerator polynomial $P^j_{n_j}(z; \mathbf{E}_{k,\gamma})$, defined as the
degree-$n_j$ truncation of $Q_m(z) E_\gamma(\lambda_j z)$. -/
noncomputable def aptekarevNumPolyReal (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (j : Fin k) : ℝ[X] :=
  ∑ p ∈ Finset.range (PowerSeries.hermiteNumDeg n mVec j + 1),
    Polynomial.C (((aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧) *
      systemEReal γ lam j).coeff p) * Polynomial.X ^ p

theorem aptekarevNumPolyReal_def (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (j : Fin k) :
    aptekarevNumPolyReal γ n lam mVec j =
      ∑ p ∈ Finset.range (PowerSeries.hermiteNumDeg n mVec j + 1),
        Polynomial.C (((aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧) *
          systemEReal γ lam j).coeff p) * Polynomial.X ^ p := by rfl

theorem coeff_aptekarevNumPolyReal (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (j : Fin k) (p : ℕ) :
    (aptekarevNumPolyReal γ n lam mVec j).coeff p =
      if p ≤ PowerSeries.hermiteNumDeg n mVec j then
        ((aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧) * systemEReal γ lam j).coeff p
      else 0 := by
  rw [aptekarevNumPolyReal_def, coeff_sum_C_mul_X_pow]; simp only [Nat.lt_succ_iff]

theorem natDegree_aptekarevNumPolyReal_le (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (j : Fin k) :
    (aptekarevNumPolyReal γ n lam mVec j).natDegree ≤ PowerSeries.hermiteNumDeg n mVec j := by
  rw [aptekarevNumPolyReal_def]; exact natDegree_sum_C_mul_X_pow_le _ _

/-- Complex Aptekarev numerator polynomial $P^j_{n_j}(z; \mathbf{E}_{k,\gamma}) \in \mathbb{C}[X]$.
-/
noncomputable def aptekarevNumPoly (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (j : Fin k) : ℂ[X] :=
  (aptekarevNumPolyReal γ n lam mVec j).map Complex.ofRealHom

theorem aptekarevNumPoly_def (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (j : Fin k) :
    aptekarevNumPoly γ n lam mVec j =
      (aptekarevNumPolyReal γ n lam mVec j).map Complex.ofRealHom := by rfl

@[simp]
theorem coeff_aptekarevNumPoly (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (j : Fin k) (p : ℕ) :
    (aptekarevNumPoly γ n lam mVec j).coeff p =
      (((aptekarevNumPolyReal γ n lam mVec j).coeff p : ℝ) : ℂ) := by
  rw [aptekarevNumPoly_def, Polynomial.coeff_map, Complex.ofRealHom_eq_coe]

theorem natDegree_aptekarevNumPoly_le (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (j : Fin k) :
    (aptekarevNumPoly γ n lam mVec j).natDegree ≤ PowerSeries.hermiteNumDeg n mVec j := by
  rw [aptekarevNumPoly_def,
    Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective]
  exact natDegree_aptekarevNumPolyReal_le γ n lam mVec j

end PolyDef

end Papers.arxiv_2507_15672
