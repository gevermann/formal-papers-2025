module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mykhailo Moklyachuk, "Robust
   Forecasting of Sequences with Periodically Stationary Long Memory Multiplicative Seasonal
   Increments Observed with Noise and Cointegrated Sequences", arXiv:2511.04905,
   https://arxiv.org/abs/2511.04905v1, DOI: https://doi.org/10.19139/soic-2310-5070-1408. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.SpectralRepresentation
public import PaperLib.Statistics.TimeSeries.WoldDecomposition
public import Papers.arxiv_2511_04905.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spectral Theory, Wold Decomposition, and Moving-Average Representations of GM Increments

Formalizes Sections 2.1--2.3 of Luz and Moklyachuk (`arXiv:2511.04905`, lines 237--436): Gladyshev
vectorization, Theorem 2.1 (mean-value scaling, structural-function spectral representation,
uniqueness, and orthogonal-increment representation), additive uncorrelated noise spectral density,
Theorem 2.2 (Wold decomposition), Theorem 2.3 (moving-average regularity characterization), and
canonical spectral factorization. Source discrepancies: none.
-/

public section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2511_04905
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r T q : ℕ}

/-! ### Section 1: Gladyshev Vectorization -/
private lemma periodic_add_int_mul {α : Type*} (kT : ℤ) (f : ℤ → α)
    (hf : ∀ m : ℤ, f (m + kT) = f m) (k m : ℤ) : f (m + k * kT) = f m := by
  induction k generalizing m with
  | zero => simp
  | succ n ih => rw [show m + ((n : ℤ) + 1) * kT = m + (n : ℤ) * kT + kT by ring, hf, ih]
  | pred n ih =>
    rw [show m + (-(n : ℤ) - 1) * kT = m + (-(n : ℤ)) * kT - kT by ring,
      show ∀ x, f (x - kT) = f x from fun x ↦ by simpa using (hf (x - kT)).symm, ih]
private lemma periodic₂_gladyshev {α : Type*} (f : ℤ → ℤ → α)
    (hf : ∀ m n : ℤ, f (m + (T : ℤ)) (n + (T : ℤ)) = f m n) (m₀ m : ℤ) (p q : Fin T) :
    f ((m₀ + m) * (T : ℤ) + (p.1 : ℤ)) (m₀ * (T : ℤ) + (q.1 : ℤ)) =
      f (m * (T : ℤ) + (p.1 : ℤ)) (q.1 : ℤ) := by
  simpa [add_mul, add_assoc] using periodic_add_int_mul (T : ℤ)
    (fun t ↦ f (t + m * (T : ℤ) + (p.1 : ℤ)) (t + (q.1 : ℤ))) (fun t ↦ by
      rw [show t + (T : ℤ) + m * (T : ℤ) + (p.1 : ℤ) = t + m * (T : ℤ) + (p.1 : ℤ) + (T : ℤ)
        by ring, show t + (T : ℤ) + (q.1 : ℤ) = t + (q.1 : ℤ) + (T : ℤ) by ring, hf]) m₀ 0
/-- Gladyshev vectorization turns period-$T$ scalar GM increments into stationary vector ones. -/
theorem hasStationaryGMIncrements_gladyshevVec_of_periodic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d s : Fin r → ℕ} {ξ : ℤ → Ω → ℂ} (hξ : HasPeriodicGMIncrements P d s T ξ) :
    HasStationaryGMIncrements P d s (gladyshevVec T ξ) := by
  obtain ⟨_, hLp, hmean, hcov⟩ := hasPeriodicGMIncrements_iff.mp hξ
  refine hasStationaryGMIncrements_iff.mpr ⟨fun μ hμ m p ↦ by
      rw [gmVecIncrement_gladyshevVec]; exact hLp μ hμ _,
    fun μ hμ m₀ p ↦ by
      simp only [gmMean_def, gmVecIncrement_gladyshevVec, zero_mul, zero_add]
      simpa [add_comm] using periodic_add_int_mul (T : ℤ)
        (fun n ↦ ∫ ω, gmIncrement d (fun j ↦ T * s j) μ ξ n ω ∂P) (hmean μ hμ) m₀ (p.1 : ℤ),
    fun μ₁ μ₂ hμ₁ hμ₂ m₀ m p q ↦ by
      simp only [gmStructuralFun_apply, gmVecIncrement_gladyshevVec, zero_mul, zero_add]
      exact periodic₂_gladyshev (fun a b ↦ ∫ ω, gmIncrement d (fun j ↦ T * s j) μ₁ ξ a ω *
        starRingEnd ℂ (gmIncrement d (fun j ↦ T * s j) μ₂ ξ b ω) ∂P)
        (hcov μ₁ μ₂ hμ₁ hμ₂) m₀ m p q⟩
/-- Gladyshev vectorization of a periodically stationary GM increment sequence is stationary. -/
theorem hasStationaryGMIncrements_gladyshevVec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d s : Fin r → ℕ} {ξ : ℤ → Ω → ℂ}
    (hξ : HasPeriodicallyStationaryGMIncrements P d s T ξ) :
    HasStationaryGMIncrements P d s (gladyshevVec T ξ) :=
  hasStationaryGMIncrements_gladyshevVec_of_periodic
    (hasPeriodicallyStationaryGMIncrements_iff.mp hξ).1
/-- Period-$T$ Hilbert-space stationarity of scalar GM increments. -/
def IsPeriodicHilbertGMIncrements (d s : Fin r → ℕ) (T : ℕ) (ξ : ℤ → H) : Prop :=
  0 < T ∧ ∀ μ₁ μ₂, IsUniformSignStep μ₁ → IsUniformSignStep μ₂ → ∀ m k : ℤ,
    ⟪gmIncrement d (fun j ↦ T * s j) μ₂ ξ (k + T), gmIncrement d (fun j ↦ T * s j) μ₁ ξ (m + T)⟫_ℂ =
    ⟪gmIncrement d (fun j ↦ T * s j) μ₂ ξ k, gmIncrement d (fun j ↦ T * s j) μ₁ ξ m⟫_ℂ
@[simp] lemma isPeriodicHilbertGMIncrements_iff {d s : Fin r → ℕ} {T : ℕ} {ξ : ℤ → H} :
    IsPeriodicHilbertGMIncrements d s T ξ ↔
      0 < T ∧ ∀ μ₁ μ₂, IsUniformSignStep μ₁ → IsUniformSignStep μ₂ → ∀ m k : ℤ,
        ⟪gmIncrement d (fun j ↦ T * s j) μ₂ ξ (k + (T : ℤ)),
          gmIncrement d (fun j ↦ T * s j) μ₁ ξ (m + (T : ℤ))⟫_ℂ =
        ⟪gmIncrement d (fun j ↦ T * s j) μ₂ ξ k, gmIncrement d (fun j ↦ T * s j) μ₁ ξ m⟫_ℂ := by rfl
/-- Hilbert-space Gladyshev vectorization turns period-$T$ increments into stationary ones. -/
theorem isHilbertStationaryGMIncrements_gladyshevVec {d s : Fin r → ℕ} {ξ : ℤ → H}
    (hξ : IsPeriodicHilbertGMIncrements d s T ξ) :
    IsHilbertStationaryGMIncrements d s (gladyshevVec T ξ) := by
  obtain ⟨_, hper⟩ := isPeriodicHilbertGMIncrements_iff.mp hξ
  refine isHilbertStationaryGMIncrements_iff.mpr fun μ₁ μ₂ hμ₁ hμ₂ m₀ m p q ↦ by
    simp only [gmVecIncrement_gladyshevVec, zero_mul, zero_add]
    exact periodic₂_gladyshev (fun a b ↦ ⟪gmIncrement d (fun j ↦ T * s j) μ₂ ξ b,
      gmIncrement d (fun j ↦ T * s j) μ₁ ξ a⟫_ℂ) (hper μ₁ μ₂ hμ₁ hμ₂) m₀ m p q

/-! ### Section 2: Step-Quotient Polynomial Factorization and Unit-Step Reduction -/
/-- Step-quotient polynomial $\prod_{j=1}^r (\sum_{a=0}^{\mu_j - 1} z^{s_j a})^{d_j}$. -/
noncomputable def gmStepQuotPoly (d s μ : Fin r → ℕ) : Polynomial ℤ :=
  ∏ j : Fin r, (∑ a ∈ Finset.range (μ j), Polynomial.X ^ (s j * a)) ^ (d j)
lemma gmStepQuotPoly_def (d s μ : Fin r → ℕ) : gmStepQuotPoly d s μ =
    ∏ j : Fin r, (∑ a ∈ Finset.range (μ j), Polynomial.X ^ (s j * a)) ^ (d j) := by rfl
@[simp] theorem gmStepQuotPoly_unitStep (d s : Fin r → ℕ) : gmStepQuotPoly d s (fun _ ↦ 1) = 1 :=
  gmStepQuotPoly_def d s _ ▸ Finset.prod_eq_one fun _ _ ↦ by simp
theorem gmPoly_eq_unitStep_mul_stepQuot (d s μ : Fin r → ℕ) :
    gmPoly d s μ = gmPoly d s (fun _ ↦ 1) * gmStepQuotPoly d s μ := by
  rw [gmPoly_def, gmPoly_def, gmStepQuotPoly_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [← mul_pow]; congr 1
  rw [Finset.sum_congr rfl fun a _ ↦ pow_mul (Polynomial.X : Polynomial ℤ) (s j) a,
    one_mul, mul_comm (μ j) (s j), pow_mul]
  linear_combination geom_sum_mul ((Polynomial.X : Polynomial ℤ) ^ (s j)) (μ j)
theorem gmStepQuotPoly_eval_one (d s μ : Fin r → ℕ) :
    (gmStepQuotPoly d s μ).eval 1 = ∏ j : Fin r, (μ j : ℤ) ^ (d j) := by
  rw [gmStepQuotPoly_def, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [← Polynomial.coe_evalRingHom, map_pow, map_sum]; simp
/-- Evaluation of `gmStepQuotPoly` at $\overline{z}$ on `Circle`. -/
noncomputable def gmStepQuotEval (d s μ : Fin r → ℕ) (z : Circle) : ℂ :=
  Polynomial.eval₂ (Int.castRingHom ℂ) (star (z : ℂ)) (gmStepQuotPoly d s μ)
lemma gmStepQuotEval_def (d s μ : Fin r → ℕ) (z : Circle) : gmStepQuotEval d s μ z =
    Polynomial.eval₂ (Int.castRingHom ℂ) (star (z : ℂ)) (gmStepQuotPoly d s μ) := by rfl
@[simp] theorem gmStepQuotEval_unitStep (d s : Fin r → ℕ) (z : Circle) :
    gmStepQuotEval d s (fun _ ↦ 1) z = 1 := by simp [gmStepQuotEval_def]
theorem gmStepQuotEval_eq_sum (d s μ : Fin r → ℕ) (z : Circle) :
    gmStepQuotEval d s μ z = ∑ k ∈ Finset.range ((gmStepQuotPoly d s μ).natDegree + 1),
      ((gmStepQuotPoly d s μ).coeff k : ℂ) * (z : ℂ) ^ (-(k : ℤ)) := by
  rw [gmStepQuotEval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [eq_intCast, RCLike.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, zpow_neg,
      zpow_natCast, inv_pow]
theorem gmStepQuotEval_exp_eq_sum (d s μ : Fin r → ℕ) (lam : ℝ) :
    gmStepQuotEval d s μ (Circle.exp lam) =
      ∑ k ∈ Finset.range ((gmStepQuotPoly d s μ).natDegree + 1),
        ((gmStepQuotPoly d s μ).coeff k : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) := by
  rw [gmStepQuotEval_eq_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Circle.coe_exp, ← Complex.exp_int_mul]; congr 2; push_cast; ring
theorem continuous_gmStepQuotEval (d s μ : Fin r → ℕ) : Continuous (gmStepQuotEval d s μ) := by
  rw [show gmStepQuotEval d s μ = fun z : Circle ↦ ∑ k ∈ Finset.range
      ((gmStepQuotPoly d s μ).natDegree + 1), ((gmStepQuotPoly d s μ).coeff k : ℂ) *
        (star (z : ℂ)) ^ k by ext z; rw [gmStepQuotEval_def, Polynomial.eval₂_eq_sum_range' _
          (Nat.lt_succ_self _)]; exact Finset.sum_congr rfl fun _ _ ↦ by simp]; fun_prop
/-- Frequency-characteristic and spectral-weight factorizations across step sizes. -/
theorem gmFreqChar_eq_stepQuotEval_mul_unitStep (d s μ : Fin r → ℕ) (lam : ℝ) :
    gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam =
      gmStepQuotEval d s μ (Circle.exp lam) * gmFreqChar d s (fun _ ↦ 1) lam := by
  have hev : ∀ ν : Fin r → ℕ, Polynomial.eval₂ (Int.castRingHom ℂ) (star (Circle.exp lam : ℂ))
      (gmPoly d s ν) = gmFreqChar d s (fun j ↦ (ν j : ℤ)) lam := fun ν ↦ by
    rw [show star (Circle.exp lam : ℂ) = Complex.exp (-Complex.I * (lam : ℂ)) by
        rw [Circle.coe_exp, Complex.star_def, ← Complex.exp_conj]; congr 1
        simp [Complex.conj_I]; ring, ← Polynomial.coe_eval₂RingHom, gmPoly_def, gmFreqChar_def,
      map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [map_pow, map_sub, map_one, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        ← Complex.exp_nat_mul]; congr 3; push_cast; ring
  simpa only [Polynomial.eval₂_mul, hev, ← gmStepQuotEval_def, mul_comm, Nat.cast_one] using
    congrArg (Polynomial.eval₂ (Int.castRingHom ℂ) (star (Circle.exp lam : ℂ)))
      (gmPoly_eq_unitStep_mul_stepQuot d s μ)
theorem gmSpectralWeight_eq_norm_sq_stepQuot_mul_unitStep (d s μ : Fin r → ℕ) (lam : ℝ) :
    gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam =
      ‖gmStepQuotEval d s μ (Circle.exp lam)‖ ^ 2 * gmSpectralWeight d s (fun _ ↦ 1) lam := by
  rw [gmSpectralWeight_def, gmSpectralWeight_def, gmFreqChar_eq_stepQuotEval_mul_unitStep,
    norm_mul, mul_pow, mul_div_assoc]
private def polyShift {E : Type*} [AddCommGroup E] (P : Polynomial ℤ) (ξ : ℤ → E) (m : ℤ) : E :=
  P.sum fun k c ↦ c • ξ (m - (k : ℤ))
private lemma polyShift_add {E : Type*} [AddCommGroup E] (P Q : Polynomial ℤ) (ξ : ℤ → E) (m : ℤ) :
    polyShift (P + Q) ξ m = polyShift P ξ m + polyShift Q ξ m := by
  simpa [polyShift] using Polynomial.sum_add_index (p := P) (q := Q)
    (f := fun k c ↦ c • ξ (m - (k : ℤ))) (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)
private lemma polyShift_mul {E : Type*} [AddCommGroup E] (P Q : Polynomial ℤ) (ξ : ℤ → E) (m : ℤ) :
    polyShift (P * Q) ξ m = polyShift P (polyShift Q ξ) m := by
  have hm : ∀ n a (η : ℤ → E) t, polyShift (Polynomial.monomial n a) η t = a • η (t - n) :=
    fun _ _ _ _ ↦ by simp [polyShift]
  induction P using Polynomial.induction_on' generalizing m with
  | add _ _ ih₁ ih₂ => rw [add_mul, polyShift_add, polyShift_add, ih₁, ih₂]
  | monomial k c =>
    rw [hm]; induction Q using Polynomial.induction_on' with
    | add _ _ ih₁ ih₂ => rw [mul_add, polyShift_add, polyShift_add, smul_add, ih₁, ih₂]
    | monomial _ _ =>
      rw [Polynomial.monomial_mul_monomial, hm, hm, smul_smul]; congr 2; push_cast; ring
private lemma polyShift_gmPoly {E : Type*} [AddCommGroup E] (d s μ : Fin r → ℕ) (ξ : ℤ → E)
    (m : ℤ) : polyShift (gmPoly d s μ) ξ m = gmIncrement d s (fun j ↦ (μ j : ℤ)) ξ m := by
  rw [gmIncrement_eq_sum_gmCoeff, polyShift, Polynomial.sum_def]; simp_rw [gmCoeff_def]
  exact Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
    ((Polynomial.le_natDegree_of_mem_supp k hk).trans (gmPoly_natDegree_le d s μ))))
    fun k _ hk ↦ by rw [Polynomial.notMem_support_iff.mp hk, zero_smul]
/-- Step-$\overline{\mu}$ GM increments as finite linear combinations of unit-step increments. -/
theorem gmIncrement_eq_sum_unitStep {E : Type*} [AddCommGroup E] (d s μ : Fin r → ℕ) (ξ : ℤ → E)
    (m : ℤ) : gmIncrement d s (fun j ↦ (μ j : ℤ)) ξ m =
      ∑ k ∈ Finset.range ((gmStepQuotPoly d s μ).natDegree + 1),
        ((gmStepQuotPoly d s μ).coeff k) • gmIncrement d s (fun _ ↦ 1) ξ (m - (k : ℤ)) := by
  rw [← polyShift_gmPoly, gmPoly_eq_unitStep_mul_stepQuot, mul_comm, polyShift_mul, polyShift,
    Polynomial.sum_def]
  exact (Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Polynomial.le_natDegree_of_mem_supp k hk))) fun k _ hk ↦ by
      rw [Polynomial.notMem_support_iff.mp hk, zero_smul]).trans (Finset.sum_congr rfl fun k _ ↦ by
        simpa using congrArg (((gmStepQuotPoly d s μ).coeff k) • ·)
          (polyShift_gmPoly d s (fun _ ↦ 1) ξ (m - (k : ℤ))))
theorem gmVecIncrement_eq_sum_unitStep {E : Type*} [AddCommGroup E] (d s μ : Fin r → ℕ)
    (ξ : ℤ → Fin T → E) (m : ℤ) (p : Fin T) :
    gmVecIncrement d s (fun j ↦ (μ j : ℤ)) ξ m p =
      ∑ k ∈ Finset.range ((gmStepQuotPoly d s μ).natDegree + 1),
        ((gmStepQuotPoly d s μ).coeff k) • gmVecIncrement d s (fun _ ↦ 1) ξ (m - (k : ℤ)) p := by
  simpa only [gmVecIncrement_apply] using gmIncrement_eq_sum_unitStep d s μ (fun k ↦ ξ k p) m

/-! ### Section 3: Zero Set of $\beta^{(d)}$ and Removable-Singularity Extensions -/
private abbrev betaIdx (s : ℕ) : Finset ℤ := Finset.Icc (-((s / 2 : ℕ) : ℤ)) ((s / 2 : ℕ) : ℤ)
private noncomputable abbrev betaPole (s : ℕ) (k : ℤ) : ℝ := 2 * Real.pi * (k : ℝ) / (s : ℝ)
private noncomputable abbrev betaLin (s : ℕ) (k : ℤ) (lam : ℝ) : ℂ :=
  Complex.I * (lam : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (s : ℂ)
/-- Finite seasonal zero set $\{2\pi k / s_j : |k| \le \lfloor s_j/2 \rfloor\}$ of $\beta^{(d)}$. -/
noncomputable def gmBetaZeroSet (s : Fin r → ℕ) : Set ℝ :=
  ⋃ j : Fin r, ⋃ k ∈ Finset.Icc (-((s j / 2 : ℕ) : ℤ)) ((s j / 2 : ℕ) : ℤ),
    {2 * Real.pi * (k : ℝ) / (s j : ℝ)}
lemma gmBetaZeroSet_def (s : Fin r → ℕ) : gmBetaZeroSet s = ⋃ j : Fin r,
    ⋃ k ∈ Finset.Icc (-((s j / 2 : ℕ) : ℤ)) ((s j / 2 : ℕ) : ℤ),
      {2 * Real.pi * (k : ℝ) / (s j : ℝ)} := by rfl
theorem finite_gmBetaZeroSet (s : Fin r → ℕ) : (gmBetaZeroSet s).Finite :=
  Set.finite_iUnion fun j ↦ (betaIdx (s j)).finite_toSet.biUnion fun _ _ ↦ Set.finite_singleton _
theorem volume_gmBetaZeroSet_eq_zero (s : Fin r → ℕ) : volume (gmBetaZeroSet s) = 0 :=
  (finite_gmBetaZeroSet s).countable.measure_zero volume
private lemma betaLin_eq_zero_iff (s : ℕ) (k : ℤ) (lam : ℝ) :
    betaLin s k lam = 0 ↔ lam = betaPole s k := by
  rw [show betaLin s k lam = Complex.I * ((lam - betaPole s k : ℝ) : ℂ) by push_cast; ring,
    mul_eq_zero, or_iff_right Complex.I_ne_zero, Complex.ofReal_eq_zero, sub_eq_zero]
theorem gmBeta_ne_zero_of_notMem_gmBetaZeroSet (d s : Fin r → ℕ) {lam : ℝ}
    (hlam : lam ∉ gmBetaZeroSet s) : gmBeta d s lam ≠ 0 :=
  gmBeta_def d s lam ▸ Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦
    pow_ne_zero _ fun h0 ↦ hlam (gmBetaZeroSet_def s ▸ Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
      ⟨k, Set.mem_iUnion.mpr ⟨hk, Set.mem_singleton_iff.mpr ((betaLin_eq_zero_iff ..).mp h0)⟩⟩⟩)
theorem gmBeta_ne_zero_ae (d s : Fin r → ℕ) :
    ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), gmBeta d s lam ≠ 0 :=
  ae_restrict_of_ae (Filter.Eventually.mono (compl_mem_ae_iff.mpr (volume_gmBetaZeroSet_eq_zero s))
    fun _ h ↦ gmBeta_ne_zero_of_notMem_gmBetaZeroSet d s h)
theorem gmFreqChar_eq_zero_of_gmBeta_eq_zero {d s : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (μ : Fin r → ℤ) {lam : ℝ} (h0 : gmBeta d s lam = 0) : gmFreqChar d s μ lam = 0 := by
  rw [gmBeta_def, Finset.prod_eq_zero_iff] at h0; obtain ⟨j, -, h0j⟩ := h0
  rw [Finset.prod_eq_zero_iff] at h0j; obtain ⟨k, _, h0jk⟩ := h0j
  have hlin := (betaLin_eq_zero_iff (s j) k lam).mp (eq_zero_of_pow_eq_zero h0jk)
  have hj := (isPosGMOrders_iff.mp hpos) j
  rw [gmFreqChar_def]; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [← zero_pow hj.1.ne']; congr 1
  rw [show -Complex.I * (lam : ℂ) * ((μ j * (s j : ℤ) : ℤ) : ℂ) = ((-(μ j * k) : ℤ) : ℂ) *
      (2 * Real.pi * Complex.I) by rw [hlin]; push_cast; field_simp [Nat.cast_ne_zero.mpr hj.2.ne'],
    Complex.exp_int_mul_two_pi_mul_I, sub_self]
theorem gmSpectralWeight_mul_norm_gmBeta_sq {d s : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (μ : Fin r → ℤ) (lam : ℝ) :
    gmSpectralWeight d s μ lam * ‖gmBeta d s lam‖ ^ 2 = ‖gmFreqChar d s μ lam‖ ^ 2 := by
  by_cases h0 : gmBeta d s lam = 0
  · simp [gmSpectralWeight_def, h0, gmFreqChar_eq_zero_of_gmBeta_eq_zero hpos μ h0]
  · rw [gmSpectralWeight_def, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))]
private noncomputable def expDiffQuot (s : ℕ) (u : ℂ) : ℂ :=
  if u = 0 then (s : ℂ) else (1 - Complex.exp (-(s : ℂ) * u)) / u
private lemma continuous_expDiffQuot (s : ℕ) : Continuous (expDiffQuot s) :=
  continuous_iff_continuousAt.mpr fun u₀ ↦ by
    by_cases hu : u₀ = 0
    · subst hu; rw [continuousAt_iff_punctured_nhds, expDiffQuot, ite_eq_left rfl]
      refine (show Tendsto (fun u : ℂ ↦ (1 - Complex.exp (-(s : ℂ) * u)) / u) (𝓝[≠] 0) (nhds s) by
        simpa [div_eq_inv_mul, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp
          (by simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (-(s : ℂ))).cexp.const_sub 1 :
            HasDerivAt (fun u : ℂ ↦ 1 - Complex.exp (-(s : ℂ) * u)) (s : ℂ) 0)).congr'
        (eventually_nhdsWithin_of_forall fun _ (h : _ ≠ 0) ↦ by simp [expDiffQuot, h])
    · exact (ContinuousAt.div (f := fun u : ℂ ↦ 1 - Complex.exp (-(s : ℂ) * u)) (by fun_prop)
        continuousAt_id hu).congr (Filter.eventually_of_mem
          (isClosed_singleton.isOpen_compl.mem_nhds hu) fun _ (h : _ ≠ 0) ↦ by
            simp [expDiffQuot, h])
private lemma betaPole_inj {s : ℕ} (hs : 0 < s) {k₁ k₂ : ℤ}
    (h : betaPole s k₁ = betaPole s k₂) : k₁ = k₂ :=
  Int.cast_injective (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by
    simpa [betaPole, Nat.cast_ne_zero.mpr hs.ne'] using congrArg (· * (s : ℝ)) h))
private noncomputable def gmSingleRatio (s : ℕ) (lam : ℝ) : ℂ :=
  if h : ∃ k ∈ betaIdx s, lam = betaPole s k then
    (s : ℂ) / ∏ k ∈ (betaIdx s).erase h.choose, betaLin s k lam
  else (1 - Complex.exp (-Complex.I * (lam : ℂ) * (s : ℂ))) / ∏ k ∈ betaIdx s, betaLin s k lam
private lemma gmSingleRatio_at_pole {s : ℕ} (hs : 0 < s) {k₀ : ℤ} (hk₀ : k₀ ∈ betaIdx s) :
    gmSingleRatio s (betaPole s k₀) =
      (s : ℂ) / ∏ k ∈ (betaIdx s).erase k₀, betaLin s k (betaPole s k₀) :=
  have hex : ∃ k ∈ betaIdx s, betaPole s k₀ = betaPole s k := ⟨k₀, hk₀, rfl⟩
  by rw [gmSingleRatio, dite_eq_left hex, (betaPole_inj hs hex.choose_spec.2).symm]
private lemma continuous_gmSingleRatio {s : ℕ} (hs : 0 < s) : Continuous (gmSingleRatio s) := by
  refine continuous_iff_continuousAt.mpr fun lam₀ ↦ ?_
  by_cases hex : ∃ k ∈ betaIdx s, lam₀ = betaPole s k
  · obtain ⟨k₀, hk₀, rfl⟩ := hex; let S : Finset ℝ := ((betaIdx s).erase k₀).image (betaPole s)
    refine (ContinuousAt.div
      ((continuous_expDiffQuot s).comp (by fun_prop : Continuous (betaLin s k₀))).continuousAt
      (by fun_prop : Continuous fun lam ↦ ∏ k ∈ (betaIdx s).erase k₀, betaLin s k lam).continuousAt
      (Finset.prod_ne_zero_iff.mpr fun k hk h0 ↦ Finset.ne_of_mem_erase hk
        (betaPole_inj hs ((betaLin_eq_zero_iff s k _).mp h0)).symm)).congr (Filter.eventually_of_mem
      (S.finite_toSet.isClosed.isOpen_compl.mem_nhds (by
        simpa only [S, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_image, not_exists, not_and]
          using fun k hk h ↦ Finset.ne_of_mem_erase hk (betaPole_inj hs h))) fun lam hlam ↦ ?_)
    dsimp only [Pi.div_apply, Function.comp_def]; by_cases hlam0 : lam = betaPole s k₀
    · subst hlam0
      rw [gmSingleRatio_at_pole hs hk₀, expDiffQuot, ite_eq_left ((betaLin_eq_zero_iff ..).mpr rfl)]
    · have hnot : ¬ ∃ k ∈ betaIdx s, lam = betaPole s k := fun ⟨k, hk, heq⟩ ↦
        if hk0 : k = k₀ then hlam0 (heq.trans (by rw [hk0])) else hlam (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hk0, hk⟩, heq.symm⟩))
      have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
      rw [gmSingleRatio, dite_eq_right hnot, expDiffQuot,
        ite_eq_right (mt (betaLin_eq_zero_iff s k₀ lam).mp hlam0), div_div,
        show -(s : ℂ) * betaLin s k₀ lam = -Complex.I * (lam : ℂ) * (s : ℂ) +
          (k₀ : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hsC]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Finset.mul_prod_erase (betaIdx s) (fun k ↦ betaLin s k lam) hk₀]
  · let S : Finset ℝ := (betaIdx s).image (betaPole s)
    refine (ContinuousAt.div (f := fun lam : ℝ ↦ 1 - Complex.exp (-Complex.I * (lam : ℂ) * (s : ℂ)))
      (by fun_prop) (by fun_prop : Continuous fun lam ↦
        ∏ k ∈ betaIdx s, betaLin s k lam).continuousAt
      (Finset.prod_ne_zero_iff.mpr fun k hk h0 ↦ hex ⟨k, hk, (betaLin_eq_zero_iff s k lam₀).mp h0⟩)
      ).congr (Filter.eventually_of_mem (S.finite_toSet.isClosed.isOpen_compl.mem_nhds
        (by simpa [S, eq_comm] using hex)) fun lam hlam ↦ by
          rw [Pi.div_apply, gmSingleRatio, dite_eq_right fun ⟨k, hk, heq⟩ ↦
            hlam (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, hk, heq.symm⟩))])
private lemma gmSingleRatio_ne_zero {s : ℕ} (hs : 0 < s) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (-Real.pi) Real.pi) : gmSingleRatio s lam ≠ 0 := by
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  by_cases hex : ∃ k ∈ betaIdx s, lam = betaPole s k
  · obtain ⟨k₀, hk₀, rfl⟩ := hex; rw [gmSingleRatio_at_pole hs hk₀]
    exact div_ne_zero (Nat.cast_ne_zero.mpr hs.ne') (Finset.prod_ne_zero_iff.mpr fun k hk h0 ↦
      Finset.ne_of_mem_erase hk (betaPole_inj hs ((betaLin_eq_zero_iff s k _).mp h0)).symm)
  · rw [gmSingleRatio, dite_eq_right hex]
    refine div_ne_zero (fun h0 ↦ ?_) (Finset.prod_ne_zero_iff.mpr fun k hk h0 ↦
      hex ⟨k, hk, (betaLin_eq_zero_iff s k lam).mp h0⟩)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h0).symm
    have him : -(lam * (s : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.im hk
    have heq : lam = betaPole s (-k) := by rw [betaPole]; push_cast; field_simp [hsR.ne']; linarith
    rw [heq] at hlam
    have hlo : -(s : ℤ) ≤ 2 * (-k) := by exact_mod_cast (by
      have := (le_div_iff₀ hsR).mp hlam.1; nlinarith [Real.pi_pos] : -(s : ℝ) ≤ 2 * ((-k : ℤ) : ℝ))
    have hhi : 2 * (-k) ≤ (s : ℤ) := by exact_mod_cast (by
      have := (div_le_iff₀ hsR).mp hlam.2; nlinarith [Real.pi_pos] : 2 * ((-k : ℤ) : ℝ) ≤ (s : ℝ))
    exact hex ⟨-k, Finset.mem_Icc.mpr (by omega), heq⟩
/-- Continuous extensions of $\chi_{\overline{1}}^{(d)}/\beta^{(d)}$,
$\chi_{\overline{\mu}}^{(d)}/\beta^{(d)}$, and $|\beta^{(d)}|^2/|\chi_{\overline{1}}^{(d)}|^2$. -/
noncomputable def gmUnitRatio (d s : Fin r → ℕ) (lam : ℝ) : ℂ :=
  ∏ j : Fin r, (gmSingleRatio (s j) lam) ^ (d j)
theorem continuous_gmUnitRatio {d s : Fin r → ℕ} (hpos : IsPosGMOrders d s) :
    Continuous (gmUnitRatio d s) := continuous_finsetProd _ fun j _ ↦
  (continuous_gmSingleRatio ((isPosGMOrders_iff.mp hpos) j).2).pow (d j)
theorem gmUnitRatio_ne_zero {d s : Fin r → ℕ} (hpos : IsPosGMOrders d s) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (-Real.pi) Real.pi) : gmUnitRatio d s lam ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦
    pow_ne_zero _ (gmSingleRatio_ne_zero ((isPosGMOrders_iff.mp hpos) j).2 hlam)
theorem gmUnitRatio_eq_div {d s : Fin r → ℕ} (hpos : IsPosGMOrders d s) {lam : ℝ}
    (hβ : gmBeta d s lam ≠ 0) :
    gmUnitRatio d s lam = gmFreqChar d s (fun _ ↦ 1) lam / gmBeta d s lam := by
  rw [gmUnitRatio, gmFreqChar_def, gmBeta_def, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hnot : ¬ ∃ k ∈ betaIdx (s j), lam = betaPole (s j) k := fun ⟨k, hk, hlam⟩ ↦ hβ (by
    rw [gmBeta_def]; refine Finset.prod_eq_zero (Finset.mem_univ j) (Finset.prod_eq_zero hk ?_)
    change betaLin (s j) k lam ^ d j = 0
    rw [(betaLin_eq_zero_iff (s j) k lam).mpr hlam, zero_pow ((isPosGMOrders_iff.mp hpos) j).1.ne'])
  rw [gmSingleRatio, dite_eq_right hnot, div_pow, ← Finset.prod_pow]; simp [betaIdx, betaLin]
/-- Continuous extension of the transfer ratio
$\chi_{\overline{\mu}}^{(d)}(e^{-i\lambda}) / \beta^{(d)}(i\lambda)$ across the poles of
$\beta^{(d)}(i\lambda)$. -/
noncomputable def gmRatio (d s μ : Fin r → ℕ) (lam : ℝ) : ℂ :=
  gmStepQuotEval d s μ (Circle.exp lam) * gmUnitRatio d s lam
lemma gmRatio_def (d s μ : Fin r → ℕ) (lam : ℝ) :
    gmRatio d s μ lam = gmStepQuotEval d s μ (Circle.exp lam) * gmUnitRatio d s lam := by rfl
theorem continuous_gmRatio {d s : Fin r → ℕ} (hpos : IsPosGMOrders d s) (μ : Fin r → ℕ) :
    Continuous (gmRatio d s μ) :=
  ((continuous_gmStepQuotEval d s μ).comp Circle.exp.continuous).mul (continuous_gmUnitRatio hpos)
theorem gmRatio_eq_div {d s : Fin r → ℕ} (hpos : IsPosGMOrders d s) (μ : Fin r → ℕ) {lam : ℝ}
    (hβ : gmBeta d s lam ≠ 0) :
    gmRatio d s μ lam = gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam := by
  rw [gmRatio_def, gmUnitRatio_eq_div hpos hβ, mul_div_assoc',
    ← gmFreqChar_eq_stepQuotEval_mul_unitStep]
/-- Continuous extension of the inverse unit-step spectral weight
$|\beta^{(d)}(i\lambda)|^2 / |\chi_{\overline{1}}^{(d)}(e^{-i\lambda})|^2$. -/
noncomputable def gmUnitWeightInv (d s : Fin r → ℕ) (lam : ℝ) : ℝ := (‖gmUnitRatio d s lam‖ ^ 2)⁻¹
lemma gmUnitWeightInv_def (d s : Fin r → ℕ) (lam : ℝ) :
    gmUnitWeightInv d s lam = (‖gmUnitRatio d s lam‖ ^ 2)⁻¹ := by rfl
theorem gmUnitWeightInv_pos {d s : Fin r → ℕ} (hpos : IsPosGMOrders d s) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (-Real.pi) Real.pi) : 0 < gmUnitWeightInv d s lam :=
  inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (gmUnitRatio_ne_zero hpos hlam)))
theorem continuousOn_gmUnitWeightInv {d s : Fin r → ℕ} (hpos : IsPosGMOrders d s) :
    ContinuousOn (gmUnitWeightInv d s) (Set.Icc (-Real.pi) Real.pi) :=
  (((continuous_gmUnitRatio hpos).norm.pow 2).continuousOn).inv₀ fun _ hlam ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (gmUnitRatio_ne_zero hpos hlam))
theorem gmUnitWeightInv_eq_div {d s : Fin r → ℕ} (hpos : IsPosGMOrders d s) {lam : ℝ}
    (hβ : gmBeta d s lam ≠ 0) :
    gmUnitWeightInv d s lam = ‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun _ ↦ 1) lam‖ ^ 2 := by
  rw [gmUnitWeightInv_def, gmUnitRatio_eq_div hpos hβ, norm_div, div_pow, inv_div]
theorem gmUnitWeightInv_mul_spectralWeight {d s : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (-Real.pi) Real.pi) (hβ : gmBeta d s lam ≠ 0) :
    gmUnitWeightInv d s lam * gmSpectralWeight d s (fun _ ↦ 1) lam = 1 := by
  rw [gmUnitWeightInv_def, gmSpectralWeight_def, ← div_pow, ← norm_div,
    ← gmUnitRatio_eq_div hpos hβ, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (gmUnitRatio_ne_zero hpos hlam)))]

/-! ### Section 4: Theorem 2.1 — Mean, Structural Function, and Spectral Representation -/
theorem isUniformSignStep_unitStep : IsUniformSignStep (fun _ : Fin r ↦ (1 : ℤ)) :=
  isUniformSignStep_iff.mpr (Or.inl fun _ ↦ Int.one_pos)
/-- **Theorem 2.1, Part 1a (`serFnaR_vec`)**: mean value scales by $\prod_j \mu_j^{d_j}$. -/
theorem gmMean_eq_mul_prod_pow {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {d s : Fin r → ℕ} {ξ : ℤ → Fin T → Ω → ℂ}
    (hξ : HasStationaryGMIncrements P d s ξ) (μ : Fin r → ℕ) (p : Fin T) :
    gmMean P d s ξ (fun j ↦ (μ j : ℤ)) p =
      (∏ j : Fin r, ((μ j : ℂ) ^ (d j))) * gmMean P d s ξ (fun _ ↦ 1) p := by
  rw [gmMean_def]; simp_rw [show ∀ ω, gmVecIncrement d s (fun j ↦ (μ j : ℤ)) ξ 0 p ω =
      ∑ k ∈ Finset.range ((gmStepQuotPoly d s μ).natDegree + 1), ((gmStepQuotPoly d s μ).coeff k :
        ℂ) * gmVecIncrement d s (fun _ ↦ 1) ξ (0 - (k : ℤ)) p ω from fun ω ↦ by
    have h := congrFun (gmVecIncrement_eq_sum_unitStep d s μ ξ 0 p) ω
    rw [Finset.sum_apply] at h; simpa only [Pi.smul_apply, zsmul_eq_mul] using h]
  rw [integral_finsetSum (Finset.range _) fun k _ ↦
    ((hξ.memLp isUniformSignStep_unitStep (0 - (k : ℤ)) p).integrable one_le_two).const_mul _]
  simp_rw [integral_const_mul, hξ.integral_eq_gmMean isUniformSignStep_unitStep]
  rw [← Finset.sum_mul]; congr 1
  have heval := congrArg (Int.cast (R := ℂ)) (gmStepQuotPoly_eval_one d s μ)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _)] at heval; simpa using heval
/-- Uniqueness of the mean vector $c$ in Theorem 2.1 (`serFnaR_vec`). -/
theorem existsUnique_gmMean_vector {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {d s : Fin r → ℕ} {ξ : ℤ → Fin T → Ω → ℂ}
    (hξ : HasStationaryGMIncrements P d s ξ) :
    ∃! c : Fin T → ℂ, ∀ μ : Fin r → ℕ, (∀ j, 0 < μ j) → ∀ p : Fin T,
      gmMean P d s ξ (fun j ↦ (μ j : ℤ)) p = (∏ j : Fin r, ((μ j : ℂ) ^ (d j))) * c p :=
  ⟨fun p ↦ gmMean P d s ξ (fun _ ↦ 1) p, fun μ _ p ↦ gmMean_eq_mul_prod_pow hξ μ p,
    fun _ hc ↦ funext fun p ↦ by simpa using (hc (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) p).symm⟩
private noncomputable abbrev Iccπ : Set ℝ := Set.Icc (-Real.pi) Real.pi
private noncomputable abbrev cexp (k : ℤ) (lam : ℝ) : ℂ := Complex.exp (Complex.I * (k : ℂ) * lam)
private lemma norm_cexp (n : ℤ) (lam : ℝ) : ‖cexp n lam‖ = 1 := by
  rw [cexp, show Complex.I * (n : ℂ) * (lam : ℂ) = ((((n : ℝ) * lam) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]
private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
private lemma star_cexp_neg_nat (lam : ℝ) (k : ℕ) :
    star (Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ))) =
      Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
private lemma bdd_mul_integrableOn_Icc {g h : ℝ → ℂ} (hg : ContinuousOn g Iccπ)
    (hh : IntegrableOn h Iccπ volume) : IntegrableOn (fun lam ↦ g lam * h lam) Iccπ volume :=
  let ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  hh.bdd_mul (c := C) (hg.aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc hC)
private lemma integrable_cexp_mul_Icc {g : ℝ → ℂ} (hg : IntegrableOn g Iccπ volume) (k : ℤ) :
    IntervalIntegrable (fun lam : ℝ ↦ cexp k lam * g lam) volume (-Real.pi) Real.pi :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).mpr
    (bdd_mul_integrableOn_Icc (show Continuous (cexp k) by unfold cexp; fun_prop).continuousOn hg)
private lemma double_sum_integral_exp (N₁ N₂ : ℕ) (c₁ c₂ : ℕ → ℤ) {g : ℝ → ℂ}
    (hg : IntegrableOn g Iccπ volume) (m : ℤ) :
    ∑ k ∈ Finset.range N₁, ∑ l ∈ Finset.range N₂, (c₁ k : ℂ) * (c₂ l : ℂ) *
        ((2 * Real.pi : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
          cexp (m - (k : ℤ) + (l : ℤ)) lam * g lam) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, cexp m lam *
          (∑ k ∈ Finset.range N₁, (c₁ k : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ))) *
          star (∑ l ∈ Finset.range N₂,
            (c₂ l : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (l : ℂ))) * g lam := by
  let F (k l : ℕ) (lam : ℝ) : ℂ := ((c₁ k : ℂ) * (c₂ l : ℂ)) * (cexp (m - k + l) lam * g lam)
  have hint : ∀ k l, IntervalIntegrable (F k l) volume (-Real.pi) Real.pi := fun _ _ ↦
    (integrable_cexp_mul_Icc hg _).const_mul _
  symm; trans (2 * Real.pi : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      ∑ k ∈ Finset.range N₁, ∑ l ∈ Finset.range N₂, F k l lam
  · congr 1; refine intervalIntegral.integral_congr fun lam _ ↦ ?_
    rw [star_sum]; simp only [Finset.mul_sum, Finset.sum_mul, F]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [star_mul', RCLike.star_def, map_intCast, ← RCLike.star_def, star_cexp_neg_nat,
      show cexp (m - k + l) lam = cexp m lam * Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) *
        Complex.exp (Complex.I * (lam : ℂ) * (l : ℂ)) by
          rw [cexp, cexp, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring]; ring
  · rw [intervalIntegral.integral_finsetSum (f := fun k lam ↦ ∑ l ∈ Finset.range N₂, F k l lam)
      (fun k _ ↦ (IntervalIntegrable.sum _ fun l _ ↦ hint k l).congr_ae
        (Eventually.of_forall fun _ ↦ Finset.sum_apply _ _ _)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [intervalIntegral.integral_finsetSum (f := F k) (fun l _ ↦ hint k l), Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by
        dsimp only [F]; rw [intervalIntegral.integral_const_mul]; ring
private lemma inner_sum_zsmul_eq_double_sum {X : ℤ → Fin T → H} (hX : IsHilbertStationary X)
    (N₁ N₂ : ℕ) (c₁ c₂ : ℕ → ℤ) (m : ℤ) (p q : Fin T) :
    ⟪∑ l ∈ Finset.range N₂, c₂ l • X (0 - (l : ℤ)) q,
      ∑ k ∈ Finset.range N₁, c₁ k • X (m - (k : ℤ)) p⟫_ℂ =
      ∑ k ∈ Finset.range N₁, ∑ l ∈ Finset.range N₂, (c₁ k : ℂ) * (c₂ l : ℂ) *
        hilbertAutocov X (m - (k : ℤ) + (l : ℤ)) p q := by
  rw [sum_inner]
  simp_rw [inner_sum, ← Int.cast_smul_eq_zsmul ℂ, inner_smul_left, inner_smul_right, map_intCast]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [hX.inner_eq_hilbertAutocov (m - k) (0 - l) p q,
      show m - (k : ℤ) - (0 - (l : ℤ)) = m - (k : ℤ) + (l : ℤ) by ring]; ring
/-- Hilbert-space structural matrix $D_{\overline{s}}^{(d)}(m;\mu_1,\mu_2)$. -/
noncomputable def gmStructuralMatrix (d s : Fin r → ℕ) (μ₁ μ₂ : Fin r → ℤ) (ξ : ℤ → Fin T → H)
    (m : ℤ) : Matrix (Fin T) (Fin T) ℂ :=
  Matrix.of fun p q ↦ ⟪gmVecIncrement d s μ₂ ξ 0 q, gmVecIncrement d s μ₁ ξ m p⟫_ℂ
lemma gmStructuralMatrix_def (d s : Fin r → ℕ) (μ₁ μ₂ : Fin r → ℤ) (ξ : ℤ → Fin T → H) (m : ℤ) :
    gmStructuralMatrix d s μ₁ μ₂ ξ m =
      Matrix.of fun p q ↦ ⟪gmVecIncrement d s μ₂ ξ 0 q, gmVecIncrement d s μ₁ ξ m p⟫_ℂ := by rfl
@[simp] lemma gmStructuralMatrix_apply (d s : Fin r → ℕ) (μ₁ μ₂ : Fin r → ℤ) (ξ : ℤ → Fin T → H)
    (m : ℤ) (p q : Fin T) : gmStructuralMatrix d s μ₁ μ₂ ξ m p q =
      ⟪gmVecIncrement d s μ₂ ξ 0 q, gmVecIncrement d s μ₁ ξ m p⟫_ℂ := by rfl
/-- **Theorem 2.1, Part 1b (Herglotz measure form)**: quadratic-form spectral representation of
the GM structural matrix against the unit-step matrix spectral measure on `Circle`. -/
theorem gmStructuralMatrix_quad_eq_integral {d s : Fin r → ℕ} {ξ : ℤ → Fin T → H}
    (hξ : IsHilbertStationaryGMIncrements d s ξ) (μ₁ μ₂ : Fin r → ℕ) (m : ℤ) (u : Fin T → ℂ) :
    star u ⬝ᵥ (gmStructuralMatrix d s (fun j ↦ (μ₁ j : ℤ)) (fun j ↦ (μ₂ j : ℤ)) ξ m *ᵥ u) =
      ∫ z : Circle, (z : ℂ) ^ m * gmStepQuotEval d s μ₁ z * star (gmStepQuotEval d s μ₂ z)
        ∂((matrixSpectralMeasure (hξ.isHilbertStationary isUniformSignStep_unitStep)).quadMeasure
          u) := by
  let hY₁ := hξ.isHilbertStationary isUniformSignStep_unitStep
  let ν := (matrixSpectralMeasure hY₁).quadMeasure u
  let P₁ := gmStepQuotPoly d s μ₁; let P₂ := gmStepQuotPoly d s μ₂
  let R₁ := Finset.range (P₁.natDegree + 1); let R₂ := Finset.range (P₂.natDegree + 1)
  let G (k l : ℕ) (z : Circle) : ℂ := ((P₁.coeff k : ℂ) * (P₂.coeff l : ℂ)) * (z : ℂ) ^ (m - k + l)
  have hint : ∀ k l, Integrable (G k l) ν := fun _ _ ↦
    (((continuous_subtype_val.comp (continuous_zpow (G := Circle) _)).congr
      (Circle.coe_zpow · _)).const_mul _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  trans ∑ k ∈ R₁, ∑ l ∈ R₂, ∫ z : Circle, G k l z ∂ν
  · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, gmStructuralMatrix_apply,
      gmVecIncrement_eq_sum_unitStep, inner_sum_zsmul_eq_double_sum hY₁, Finset.mul_sum,
      Finset.sum_mul, R₁, R₂, P₁, P₂]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [G, ν]
    rw [integral_const_mul, integral_zpow_matrixSpectralMeasure_quadMeasure hY₁ _ u]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · refine (Finset.sum_congr rfl fun k _ ↦ (integral_finsetSum _ fun l _ ↦ hint k l).symm).trans
      ((integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint k l).symm.trans
        (integral_congr_ae (Eventually.of_forall fun z : Circle ↦ by
          dsimp only [G]; rw [gmStepQuotEval_eq_sum, gmStepQuotEval_eq_sum, star_sum]
          simp only [Finset.mul_sum, Finset.sum_mul, R₁, R₂, P₁, P₂]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [star_mul', RCLike.star_def, map_intCast, ← Circle.coe_zpow z (-(l : ℤ)),
            ← Circle.coe_inv_eq_conj, ← zpow_neg, neg_neg, Circle.coe_zpow, sub_eq_add_neg,
            zpow_add₀ (Circle.coe_ne_zero z), zpow_add₀ (Circle.coe_ne_zero z)]; ring)))
/-- Uniqueness of the unit-step matrix spectral measure in Theorem 2.1. -/
theorem existsUnique_gmUnitSpectralMeasure {d s : Fin r → ℕ} {ξ : ℤ → Fin T → H}
    (hξ : IsHilbertStationaryGMIncrements d s ξ) : ∃! M : MatrixSpectralMeasure T,
      ∀ (μ₁ μ₂ : Fin r → ℕ) (m : ℤ) (u : Fin T → ℂ),
        star u ⬝ᵥ (gmStructuralMatrix d s (fun j ↦ (μ₁ j : ℤ)) (fun j ↦ (μ₂ j : ℤ)) ξ m *ᵥ u) =
          ∫ z : Circle, (z : ℂ) ^ m * gmStepQuotEval d s μ₁ z * star (gmStepQuotEval d s μ₂ z)
            ∂(M.quadMeasure u) :=
  let hY₁ := hξ.isHilbertStationary isUniformSignStep_unitStep
  ⟨matrixSpectralMeasure hY₁, fun μ₁ μ₂ m u ↦ gmStructuralMatrix_quad_eq_integral hξ μ₁ μ₂ m u,
    fun _ hM ↦ eq_matrixSpectralMeasure hY₁ fun m u ↦ by
      simpa [gmStructuralMatrix_def, hilbertAutocov_def] using hM (fun _ ↦ 1) (fun _ ↦ 1) m u⟩
/-- **Theorem 2.1, Part 1b (`strFnaR_vec`)**: spectral-density representation of the GM structural
function for all positive step tuples $\overline{\mu}_1, \overline{\mu}_2$. -/
theorem gmStructuralMatrix_eq_integral_spectralDensity {d s : Fin r → ℕ} {ξ : ℤ → Fin T → H}
    (hξ : IsHilbertStationaryGMIncrements d s ξ) {f : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf : HasSpectralDensity (gmVecIncrement d s (fun _ ↦ 1) ξ)
      (fun lam ↦ ((gmSpectralWeight d s (fun _ ↦ 1) lam : ℝ) : ℂ) • f lam))
    (μ₁ μ₂ : Fin r → ℕ) (m : ℤ) (p q : Fin T) :
    ⟪gmVecIncrement d s (fun j ↦ (μ₂ j : ℤ)) ξ 0 q,
      gmVecIncrement d s (fun j ↦ (μ₁ j : ℤ)) ξ m p⟫_ℂ =
    (2 * Real.pi : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) * gmFreqChar d s (fun j ↦ (μ₁ j : ℤ)) lam *
        star (gmFreqChar d s (fun j ↦ (μ₂ j : ℤ)) lam) *
        (((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ)⁻¹) * f lam p q := by
  rw [gmVecIncrement_eq_sum_unitStep, gmVecIncrement_eq_sum_unitStep,
    inner_sum_zsmul_eq_double_sum (hξ.isHilbertStationary isUniformSignStep_unitStep)]
  simp_rw [hf.hilbertAutocov_eq _ p q]; rw [double_sum_integral_exp _ _ _ _ (hf.integrableOn p q) m]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [← gmStepQuotEval_exp_eq_sum, ← gmStepQuotEval_exp_eq_sum,
      gmFreqChar_eq_stepQuotEval_mul_unitStep, gmFreqChar_eq_stepQuotEval_mul_unitStep, star_mul']
    simp only [cexp, Matrix.smul_apply, smul_eq_mul, gmSpectralWeight_def, div_eq_mul_inv]
    rw [Complex.ofReal_mul, Complex.ofReal_inv, ← mul_star_eq_norm_sq]; ring
/-- Unit-step spectral density implies the step-$\overline{\mu}$ spectral density for all $\mu$. -/
theorem hasSpectralDensity_gmVecIncrement_of_unitStep {d s : Fin r → ℕ} {ξ : ℤ → Fin T → H}
    (hξ : IsHilbertStationaryGMIncrements d s ξ) {f : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf : HasSpectralDensity (gmVecIncrement d s (fun _ ↦ 1) ξ)
      (fun lam ↦ ((gmSpectralWeight d s (fun _ ↦ 1) lam : ℝ) : ℂ) • f lam)) (μ : Fin r → ℕ) :
    HasSpectralDensity (gmVecIncrement d s (fun j ↦ (μ j : ℤ)) ξ)
      (fun lam ↦ ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) • f lam) := by
  have heq : ∀ lam : ℝ, ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) • f lam =
      ((‖gmStepQuotEval d s μ (Circle.exp lam)‖ ^ 2 : ℝ) : ℂ) •
        (((gmSpectralWeight d s (fun _ ↦ 1) lam : ℝ) : ℂ) • f lam) := fun lam ↦ by
    rw [gmSpectralWeight_eq_norm_sq_stepQuot_mul_unitStep, Complex.ofReal_mul, smul_smul]
  refine hasSpectralDensity_iff.mpr ⟨hf.posSemidef_ae.mono fun lam h ↦ by
      rw [heq lam, Complex.coe_smul]; exact h.smul (sq_nonneg _),
    fun p q ↦ (bdd_mul_integrableOn_Icc (Complex.continuous_ofReal.comp
        (((continuous_gmStepQuotEval d s μ).comp Circle.exp.continuous).norm.pow 2)).continuousOn
      (hf.integrableOn p q)).congr (Eventually.of_forall fun lam ↦ by
        simpa [Matrix.smul_apply] using congrFun (congrFun (heq lam).symm p) q),
    fun m p q ↦ by
      rw [hilbertAutocov_apply, gmStructuralMatrix_eq_integral_spectralDensity hξ hf μ μ m p q]
      congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, gmSpectralWeight_def, div_eq_mul_inv]
        rw [Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc (Complex.exp _), mul_star_eq_norm_sq]
        ring⟩
private lemma ae_of_ae_smul {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : ℝ≥0∞}
    {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂(c • μ), p x := by
  rw [ae_iff, smul_apply, smul_eq_mul, ae_iff.mp hp, mul_zero]
private lemma piSingle_sb_props (p : Fin T) {g : ℝ → ℂ} (hg : ContinuousOn g Iccπ) :
    AEStronglyMeasurable (fun ω ↦ (Pi.single p (g ω) : Fin T → ℂ)) spectralBaseMeasure ∧
      ∃ C : ℝ, ∀ᵐ ω ∂spectralBaseMeasure, ∀ q : Fin T,
        ‖(Pi.single p (g ω) : Fin T → ℂ) q‖ ≤ C :=
  let ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  ⟨aestronglyMeasurable_iff_aemeasurable.mpr (aemeasurable_pi_iff.mpr fun q ↦ by
      by_cases hq : q = p
      · subst hq; rw [spectralBaseMeasure_def]; simp only [Pi.single_eq_same]
        exact ((hg.aestronglyMeasurable measurableSet_Icc).smul_measure _).aemeasurable
      · simp [Pi.single_eq_of_ne hq, aemeasurable_const]),
    max C 0, (spectralBaseMeasure_def ▸ ae_of_ae_smul (ae_restrict_mem measurableSet_Icc)).mono
      fun ω hω q ↦ by by_cases hq : q = p <;> simp [hq, (hC ω hω).trans (le_max_left C 0)]⟩
private lemma spectralRiemannSum_diff_finite_tendsto_zero {Z : ℝ → Fin T → H}
    {f : ℝ → Matrix (Fin T) (Fin T) ℂ} (hZ : IsOrthogonalIncrementProcess Z f)
    (hf_int : ∀ p q : Fin T, IntegrableOn (fun lam ↦ f lam p q) Iccπ volume)
    {g₁ g₂ : ℝ → ℂ} {S : Set ℝ} (hS : S.Finite) (heq : ∀ lam ∉ S, g₁ lam = g₂ lam) (p : Fin T) :
    Tendsto (fun N ↦ spectralRiemannSum Z g₁ N p - spectralRiemannSum Z g₂ N p) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let Sf := hS.toFinset; let M : ℝ := ∑ a ∈ Sf, ‖g₁ a - g₂ a‖; let δ : ℝ := ε / (M + 1)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hF_on : IntegrableOn (fun ω ↦ (f ω p p).re) Iccπ volume :=
    Complex.reCLM.integrable_comp (hf_int p p)
  have hF_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hle_pi).mpr hF_on
  let F (x : ℝ) : ℝ := ∫ ω in (-Real.pi)..x, (f ω p p).re
  obtain ⟨η, hη, hη_spec⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (by
      simpa [Set.uIcc_of_le hle_pi] using intervalIntegral.continuousOn_primitive_interval
        (f := fun ω ↦ (f ω p p).re) (μ := volume) (a := -Real.pi) (b := Real.pi)
        (by rwa [Set.uIcc_of_le hle_pi]))) (2 * Real.pi * δ ^ 2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Real.pi / η); refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by have := le_of_max_le_right hN; omega)
  have hstep_pos : (0 : ℝ) < 2 * Real.pi / N := by positivity
  let t (k : ℕ) : ℝ := -Real.pi + (k : ℝ) * (2 * Real.pi / N)
  let Δ (j : Fin N) : H := Z (t (j + 1)) p - Z (t j) p
  have ht_mono : ∀ j k : ℕ, j ≤ k → t j ≤ t k := fun _ _ _ ↦ by dsimp only [t]; gcongr
  have hinc_le : ∀ j : Fin N, ‖Δ j‖ ≤ δ := fun j ↦ by
    have hlo : -Real.pi ≤ t j := by simpa [t] using ht_mono 0 j (Nat.zero_le _)
    have hle : t j ≤ t (j + 1) := ht_mono j (j + 1) (Nat.le_succ _)
    have hhi : t (j + 1) ≤ Real.pi :=
      (ht_mono (j + 1) N j.2).trans_eq (by dsimp only [t]; field_simp [hN_pos.ne']; ring)
    have hsq : ‖Δ j‖ ^ 2 = (2 * Real.pi)⁻¹ * (F (t (j + 1)) - F (t j)) := by
      rw [@norm_sq_eq_re_inner ℂ, (isOrthogonalIncrementProcess_iff.mp hZ).2.2 hlo hle hhi p p]
      change ((2 * Real.pi : ℂ)⁻¹ * ∫ ω in t j..t (j + 1), f ω p p).re = _
      rw [show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, show (∫ ω in t j..t (j + 1), f ω p p).re =
          ∫ ω in t j..t (j + 1), (f ω p p).re from (Complex.reCLM.intervalIntegral_comp_comm
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
              ((hf_int p p).mono_set (Set.Icc_subset_Icc hlo hhi)))).symm]
      congr 1; have := intervalIntegral.integral_add_adjacent_intervals
        (hF_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hlo (hle.trans hhi))))
        (hF_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hlo (hle.trans hhi))
          (Set.mem_uIcc_of_le (hlo.trans hle) hhi))); dsimp only [F]; linarith
    have hF_diff : |F (t (j + 1)) - F (t j)| < 2 * Real.pi * δ ^ 2 := by
      simpa [Real.dist_eq, abs_sub_comm] using hη_spec (t j) ⟨hlo, hle.trans hhi⟩ (t (j + 1))
        ⟨hlo.trans hle, hhi⟩ (by
          rw [Real.dist_eq, show t j - t (j + 1) = -(2 * Real.pi / N) by
            dsimp only [t]; push_cast; ring, abs_neg, abs_of_pos hstep_pos, div_lt_iff₀ hN_pos]
          have := (div_lt_iff₀ hη).mp (hN₀.trans_le (Nat.cast_le.mpr (le_of_max_le_left hN)))
          linarith)
    nlinarith [le_abs_self (F (t (j + 1)) - F (t j)), hsq, hF_diff,
      (by field_simp [Real.pi_ne_zero] : (2 * Real.pi)⁻¹ * (2 * Real.pi * δ ^ 2) = δ ^ 2),
      (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹), norm_nonneg (Δ j), (by positivity : (0 : ℝ) < δ)]
  rw [dist_zero_right, spectralRiemannSum_def, spectralRiemannSum_def, ← Finset.sum_sub_distrib]
  have hsum_le : ∑ j : Fin N, ‖g₁ (t j) - g₂ (t j)‖ ≤ M := by
    rw [show ∑ j : Fin N, ‖g₁ (t j) - g₂ (t j)‖ =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ t j ∈ Sf), ‖g₁ (t j) - g₂ (t j)‖ from
      (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hn ↦ by
        simp [heq (t j) (by simpa [Sf] using hn)]).symm,
      ← Finset.sum_image (f := fun a ↦ ‖g₁ a - g₂ a‖) (fun _ _ _ _ h ↦ Fin.ext
        (Nat.cast_injective (mul_right_cancel₀ hstep_pos.ne' (by dsimp only [t] at h; linarith))))]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr fun j hj ↦ (Finset.mem_filter.mp hj).2) fun _ _ _ ↦ norm_nonneg _
  calc ‖∑ j : Fin N, (g₁ (t j) • Δ j - g₂ (t j) • Δ j)‖
      ≤ ∑ j : Fin N, ‖(g₁ (t j) - g₂ (t j)) • Δ j‖ := by simp_rw [← sub_smul]; exact norm_sum_le _ _
    _ ≤ (∑ j : Fin N, ‖g₁ (t j) - g₂ (t j)‖) * δ := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hinc_le j) (norm_nonneg _)
    _ ≤ M * δ := mul_le_mul_of_nonneg_right hsum_le (by positivity)
    _ < ε := by dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
private noncomputable def specElem [CompleteSpace H] {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) {f : ℝ → Matrix (Fin T) (Fin T) ℂ} (hf : HasSpectralDensity X f)
    (p : Fin T) {g : ℝ → ℂ} (hg : ContinuousOn g Iccπ) : closedSpanTimeSeries X :=
  spectralIsometry hX hf ⟨(memLp_spectralSqrtApply_of_bounded hf.posSemidef_ae hf.integrableOn
      (piSingle_sb_props p hg).1 (piSingle_sb_props p hg).2.choose_spec).toLp _,
    mem_spectralL2Subspace_of_bounded hf (piSingle_sb_props p hg).1
      (piSingle_sb_props p hg).2.choose_spec⟩
private lemma specElem_cexp [CompleteSpace H] {X : ℤ → Fin T → H} (hX : IsHilbertStationary X)
    {f : ℝ → Matrix (Fin T) (Fin T) ℂ} (hf : HasSpectralDensity X f) (k : ℤ) (p : Fin T)
    (hc : ContinuousOn (cexp k) Iccπ) : (specElem hX hf p hc : H) = X k p :=
  (spectralIsometry_apply_exp hX hf k p).symm ▸ congrArg
    (fun x ↦ ((spectralIsometry hX hf x : closedSpanTimeSeries X) : H))
    (Subtype.ext (spectralExpLp_def hf k p).symm)
private lemma inner_specElem_specElem [CompleteSpace H] {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) {f : ℝ → Matrix (Fin T) (Fin T) ℂ} (hf : HasSpectralDensity X f)
    {p q : Fin T} {g₁ g₂ : ℝ → ℂ} (hg₁ : ContinuousOn g₁ Iccπ) (hg₂ : ContinuousOn g₂ Iccπ) :
    ⟪(specElem hX hf q hg₂ : H), (specElem hX hf p hg₁ : H)⟫_ℂ =
      (2 * Real.pi : ℂ)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, star (g₂ ω) * f ω p q * g₁ ω := by
  dsimp only [specElem]; rw [spectralIsometry_inner, inner_toLp_spectralSqrtApply hf.posSemidef_ae,
    spectralSesq_def]; congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by
      simp [Pi.single_apply, apply_ite]
private lemma star_cexp_mul_cexp (l k : ℤ) (ω : ℝ) : star (cexp l ω) * cexp k ω = cexp (k - l) ω :=
  by rw [cexp, cexp, cexp, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
     congr 1; simp [Complex.conj_I]; ring
/-- **Theorem 2.1, Part 2 (`SpectrPred_vec`)**: orthogonal-increment spectral representation of a
Hilbert-stationary GM increment sequence via both `gmRatio` and
$\chi_{\overline{\mu}}^{(d)}(e^{-i\lambda}) / \beta^{(d)}(i\lambda)$. -/
theorem exists_gmSpectralRepresentation [CompleteSpace H] {d s : Fin r → ℕ}
    (hpos : IsPosGMOrders d s) {ξ : ℤ → Fin T → H} (hξ : IsHilbertStationaryGMIncrements d s ξ)
    {f : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf : HasSpectralDensity (gmVecIncrement d s (fun _ ↦ 1) ξ)
      (fun lam ↦ ((gmSpectralWeight d s (fun _ ↦ 1) lam : ℝ) : ℂ) • f lam)) :
    ∃ Z : ℝ → Fin T → H,
      (∀ t : ℝ, ∀ p : Fin T, Z t p ∈ closedSpanTimeSeries (gmVecIncrement d s (fun _ ↦ 1) ξ)) ∧
      IsOrthogonalIncrementProcess Z f ∧
      (∀ (μ : Fin r → ℕ) (m : ℤ) (p : Fin T), Tendsto (fun N ↦ spectralRiemannSum Z
          (fun lam ↦ Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) * gmRatio d s μ lam) N p)
        atTop (nhds (gmVecIncrement d s (fun j ↦ (μ j : ℤ)) ξ m p))) ∧
      (∀ (μ : Fin r → ℕ) (m : ℤ) (p : Fin T), Tendsto (fun N ↦ spectralRiemannSum Z
          (fun lam ↦ Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) *
            gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam) N p)
        atTop (nhds (gmVecIncrement d s (fun j ↦ (μ j : ℤ)) ξ m p))) := by
  let Y₁ := gmVecIncrement d s (fun _ ↦ 1) ξ; let invU (lam : ℝ) : ℂ := (gmUnitRatio d s lam)⁻¹
  let w₁ (lam : ℝ) : ℂ := ((gmSpectralWeight d s (fun _ ↦ 1) lam : ℝ) : ℂ)
  have hY₁ : IsHilbertStationary Y₁ := hξ.isHilbertStationary isUniformSignStep_unitStep
  have hinv : ∀ᵐ lam ∂volume.restrict Iccπ, ((gmUnitWeightInv d s lam : ℝ) : ℂ) •
      (w₁ lam • f lam) = f lam := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, gmBeta_ne_zero_ae d s] with lam hlam hβ
    dsimp only [w₁]; rw [smul_smul, ← Complex.ofReal_mul,
      gmUnitWeightInv_mul_spectralWeight hpos hlam hβ, Complex.ofReal_one, one_smul]
  have hf_psd : ∀ᵐ lam ∂volume.restrict Iccπ, (f lam).PosSemidef :=
    (hf.posSemidef_ae.and ((ae_restrict_mem measurableSet_Icc).and hinv)).mono fun _ ⟨h, hl, heq⟩ ↦
      by rw [← heq, Complex.coe_smul]; exact h.smul (gmUnitWeightInv_pos hpos hl).le
  have hf_int : ∀ p q : Fin T, IntegrableOn (fun lam ↦ f lam p q) Iccπ volume := fun p q ↦
    (bdd_mul_integrableOn_Icc (Complex.continuous_ofReal.continuousOn.comp
      (continuousOn_gmUnitWeightInv hpos) (Set.mapsTo_univ _ _)) (hf.integrableOn p q)).congr
      (hinv.mono fun _ heq ↦ by simpa [Matrix.smul_apply] using congrFun (congrFun heq p) q)
  have hinvU_c : ContinuousOn invU Iccπ :=
    (continuous_gmUnitRatio hpos).continuousOn.inv₀ fun _ h ↦ gmUnitRatio_ne_zero hpos h
  have hcexp_c : ∀ k : ℤ, ContinuousOn (cexp k) Iccπ := fun k ↦
    (show Continuous (cexp k) by unfold cexp; fun_prop).continuousOn
  have hint_ae : ∀ {g₁ g₂ : ℝ → ℂ}, (∀ ω ∈ Iccπ, gmBeta d s ω ≠ 0 → g₁ ω = g₂ ω) →
      ∫ ω in (-Real.pi)..Real.pi, g₁ ω = ∫ ω in (-Real.pi)..Real.pi, g₂ ω := fun h ↦
    intervalIntegral.integral_congr_ae (by
      filter_upwards [compl_mem_ae_iff.mpr (volume_gmBetaZeroSet_eq_zero s)] with ω hω hmem
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hmem
      exact h ω (Set.Ioc_subset_Icc_self hmem) (gmBeta_ne_zero_of_notMem_gmBetaZeroSet d s hω))
  have hinvU_norm : ∀ ω ∈ Iccπ, gmBeta d s ω ≠ 0 → star (invU ω) * invU ω * w₁ ω = 1 :=
    fun ω hω hβ ↦ by
      rw [mul_comm (star _), mul_star_eq_norm_sq, norm_inv, inv_pow, ← gmUnitWeightInv_def,
        ← Complex.ofReal_mul, gmUnitWeightInv_mul_spectralWeight hpos hω hβ, Complex.ofReal_one]
  let X_aux (k : ℤ) (p : Fin T) : H := (specElem hY₁ hf p ((hcexp_c k).mul hinvU_c) : H)
  have hX_inner : ∀ k l p q, ⟪X_aux l q, X_aux k p⟫_ℂ =
      (2 * Real.pi : ℂ)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, cexp (k - l) ω * f ω p q := fun k l p q ↦ by
    rw [inner_specElem_specElem]; congr 1; refine hint_ae fun ω hω hβ ↦ ?_
    simp only [Pi.mul_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
    linear_combination f ω p q * cexp (k - l) ω * hinvU_norm ω hω hβ +
      f ω p q * (star (invU ω) * invU ω * w₁ ω) * star_cexp_mul_cexp l k ω
  have hX_stat : IsHilbertStationary X_aux := isHilbertStationary_iff.mpr fun m k h p q ↦ by
    rw [hX_inner, hX_inner, show (m + h) - (k + h) = m - k by ring]
  have hX_sd : HasSpectralDensity X_aux f := hasSpectralDensity_iff.mpr ⟨hf_psd, hf_int,
    fun m p q ↦ by rw [hilbertAutocov_apply, hX_inner]; simp [cexp]⟩
  let Z := spectralProcess hX_stat hX_sd
  have hZ_orth := isOrthogonalIncrementProcess_spectralProcess hX_stat hX_sd
  have hX_sub : closedSpanTimeSeries X_aux ≤ closedSpanTimeSeries Y₁ :=
    closedSpanTimeSeries_def X_aux ▸ Submodule.topologicalClosure_minimal _
      (spanTimeSeries_def X_aux ▸ Submodule.span_le.mpr fun _ ⟨_, _, h⟩ ↦ h ▸ (specElem ..).2)
      (closedSpanTimeSeries_def Y₁ ▸ Submodule.isClosed_topologicalClosure _)
  have hrep_unit : ∀ k p, Tendsto (fun N ↦ spectralRiemannSum Z
      (fun lam ↦ cexp k lam * gmUnitRatio d s lam) N p) atTop (nhds (Y₁ k p)) := fun k p ↦ by
    have hg_c : ContinuousOn (fun lam ↦ cexp k lam * gmUnitRatio d s lam) Iccπ :=
      (hcexp_c k).mul (continuous_gmUnitRatio hpos).continuousOn
    let v := specElem hX_stat hX_sd p hg_c
    have h1X : ∀ l q, ⟪X_aux l q, (v : H) - Y₁ k p⟫_ℂ = 0 := fun l q ↦ by
      rw [inner_sub_right, sub_eq_zero]
      trans (2 * Real.pi : ℂ)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
          star (cexp l ω) * f ω p q * (cexp k ω * gmUnitRatio d s ω)
      · rw [← specElem_cexp hX_stat hX_sd l q (hcexp_c l), inner_specElem_specElem]
      · dsimp only [X_aux]
        rw [← specElem_cexp hY₁ hf k p (hcexp_c k), inner_specElem_specElem]; congr 1
        refine hint_ae fun ω hω hβ ↦ ?_
        simp only [Pi.mul_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
        have hrat := congrArg (· * gmUnitRatio d s ω) (hinvU_norm ω hω hβ)
        dsimp only [invU] at hrat ⊢
        linear_combination -star (cexp l ω) * cexp k ω * f ω p q * (hrat -
          star (gmUnitRatio d s ω)⁻¹ * w₁ ω * inv_mul_cancel₀ (gmUnitRatio_ne_zero hpos hω))
    have hv_norm : ⟪(v : H), (v : H)⟫_ℂ = ⟪Y₁ k p, Y₁ k p⟫_ℂ := by
      rw [inner_specElem_specElem, hY₁.inner_eq_hilbertAutocov k k p p, sub_self,
        hf.hilbertAutocov_eq 0 p p]; congr 1; refine hint_ae fun ω _ hβ ↦ ?_
      have hnu : star (gmUnitRatio d s ω) * gmUnitRatio d s ω = w₁ ω := by
        dsimp only [w₁]; rw [mul_comm, mul_star_eq_norm_sq, gmUnitRatio_eq_div hpos hβ, norm_div,
          div_pow, gmSpectralWeight_def]
      have hce : star (cexp k ω) * cexp k ω = 1 := by rw [star_cexp_mul_cexp, sub_self, cexp]; simp
      simp only [Matrix.smul_apply, smul_eq_mul, star_mul', Int.cast_zero, mul_zero, zero_mul,
        Complex.exp_zero, one_mul]
      linear_combination f ω p p * w₁ ω * hce + star (cexp k ω) * cexp k ω * f ω p p * hnu
    have htarget : (v : H) = Y₁ k p := by
      have h0 : (v : H) ∈ (innerSL ℂ ((v : H) - Y₁ k p)).ker := (closedSpanTimeSeries_def X_aux ▸
        Submodule.topologicalClosure_minimal _ (spanTimeSeries_def X_aux ▸ Submodule.span_le.mpr (by
          rintro _ ⟨l, q, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
            ← inner_conj_symm, h1X l q, map_zero])) (ContinuousLinearMap.isClosed_ker _)) v.2
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_left,
        sub_eq_zero, hv_norm] at h0
      exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp (by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, ← inner_conj_symm (v : H) (Y₁ k p),
          ← h0, inner_self_conj, hv_norm]; ring))
    exact htarget ▸ tendsto_spectralRiemannSum_spectralProcess hX_stat hX_sd hg_c p
      (piSingle_sb_props p hg_c).1 (piSingle_sb_props p hg_c).2.choose_spec
  have hrep_cont : ∀ (μ : Fin r → ℕ) (m : ℤ) (p : Fin T), Tendsto (fun N ↦ spectralRiemannSum Z
      (fun lam ↦ cexp m lam * gmRatio d s μ lam) N p) atTop
      (nhds (gmVecIncrement d s (fun j ↦ (μ j : ℤ)) ξ m p)) := fun μ m p ↦ by
    let P := gmStepQuotPoly d s μ; let R := Finset.range (P.natDegree + 1)
    have hlin : ∀ N, spectralRiemannSum Z (fun lam ↦ cexp m lam * gmRatio d s μ lam) N p =
        ∑ k ∈ R, (P.coeff k : ℂ) • spectralRiemannSum Z
          (fun lam ↦ cexp (m - (k : ℤ)) lam * gmUnitRatio d s lam) N p := fun N ↦ by
      simp only [spectralRiemannSum_def, gmRatio_def, gmStepQuotEval_exp_eq_sum, Finset.mul_sum,
        Finset.sum_mul, Finset.sum_smul, Finset.smul_sum, R, P]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]; congr 1
      rw [show cexp (m - (k : ℤ)) (-Real.pi + (j.1 : ℝ) * (2 * Real.pi / N)) =
        cexp m (-Real.pi + (j.1 : ℝ) * (2 * Real.pi / N)) *
          Complex.exp (-Complex.I * ((-Real.pi + (j.1 : ℝ) * (2 * Real.pi / N) : ℝ) : ℂ) *
            (k : ℂ)) by rw [cexp, cexp, ← Complex.exp_add]; congr 1; push_cast; ring]; ring
    simp_rw [hlin, gmVecIncrement_eq_sum_unitStep, ← Int.cast_smul_eq_zsmul ℂ]
    exact tendsto_finsetSum R fun k _ ↦ (hrep_unit (m - (k : ℤ)) p).const_smul (P.coeff k : ℂ)
  refine ⟨Z, fun t p ↦ hX_sub (spectralProcess_mem_closedSpanTimeSeries hX_stat hX_sd t p),
    hZ_orth, hrep_cont, fun μ m p ↦ ?_⟩
  simpa [Z] using (spectralRiemannSum_diff_finite_tendsto_zero hZ_orth hf_int
    (g₁ := fun lam ↦ cexp m lam * gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam / gmBeta d s lam)
    (g₂ := fun lam ↦ cexp m lam * gmRatio d s μ lam) (finite_gmBetaZeroSet s)
    (fun lam h ↦ by
      rw [gmRatio_eq_div hpos μ (gmBeta_ne_zero_of_notMem_gmBetaZeroSet d s h), mul_div_assoc])
    p).add (hrep_cont μ m p)

/-! ### Section 5: Additive Uncorrelated Stationary Noise Spectral Density -/
/-- Applying the GM increment operator to a stationary sequence with spectral density $g$
multiplies its spectral density by $|\chi_{\overline{\mu}}^{(d)}(e^{-i\lambda})|^2$. -/
theorem hasSpectralDensity_gmVecIncrement_of_stationary (d s μ : Fin r → ℕ)
    {η : ℤ → Fin T → H} (hη : IsHilbertStationary η)
    {g : ℝ → Matrix (Fin T) (Fin T) ℂ} (hg : HasSpectralDensity η g) :
    HasSpectralDensity (gmVecIncrement d s (fun j ↦ (μ j : ℤ)) η)
      (fun lam ↦ ((‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) • g lam) := by
  refine hasSpectralDensity_iff.mpr ⟨hg.posSemidef_ae.mono fun _ h ↦ by
      rw [Complex.coe_smul]; exact h.smul (sq_nonneg _),
    fun p q ↦ bdd_mul_integrableOn_Icc (Complex.continuous_ofReal.comp
      ((continuous_gmFreqChar d s _).norm.pow 2)).continuousOn (hg.integrableOn p q),
    fun m p q ↦ ?_⟩
  rw [hilbertAutocov_apply, gmVecIncrement_apply, gmVecIncrement_apply,
    gmIncrement_eq_sum_gmCoeff, gmIncrement_eq_sum_gmCoeff, inner_sum_zsmul_eq_double_sum hη]
  simp_rw [hg.hilbertAutocov_eq _ p q]; rw [double_sum_integral_exp _ _ _ _ (hg.integrableOn p q) m]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [← gmFreqChar_eq_sum]; simp only [cexp, Matrix.smul_apply, smul_eq_mul]
    rw [mul_assoc (Complex.exp _), mul_star_eq_norm_sq]; ring
/-- **Additive uncorrelated noise spectral density**: $\vec{\zeta} = \vec{\xi} + \vec{\eta}$ has
GM increment spectral density $p(\lambda) = f(\lambda) + |\beta^{(d)}(i\lambda)|^2 g(\lambda)$. -/
theorem hasSpectralDensity_gmVecIncrement_add_noise {d s : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (μ : Fin r → ℕ) {ξ η : ℤ → Fin T → H} {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf : HasSpectralDensity (gmVecIncrement d s (fun j ↦ (μ j : ℤ)) ξ)
      (fun lam ↦ ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) • f lam))
    (hη : IsHilbertStationary η) (hg : HasSpectralDensity η g)
    (horth : ∀ m k : ℤ, ∀ p q : Fin T,
      ⟪η k q, gmVecIncrement d s (fun j ↦ (μ j : ℤ)) ξ m p⟫_ℂ = 0) :
    HasSpectralDensity (gmVecIncrement d s (fun j ↦ (μ j : ℤ)) (fun m p ↦ ξ m p + η m p))
      (fun lam ↦ ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) •
        combinedSpectralDensity d s f g lam) := by
  let μZ (j : Fin r) : ℤ := (μ j : ℤ)
  have hg_inc := hasSpectralDensity_gmVecIncrement_of_stationary d s μ hη hg
  have hsplit : ∀ lam, ((gmSpectralWeight d s μZ lam : ℝ) : ℂ) •
      combinedSpectralDensity d s f g lam = ((gmSpectralWeight d s μZ lam : ℝ) : ℂ) • f lam +
        ((‖gmFreqChar d s μZ lam‖ ^ 2 : ℝ) : ℂ) • g lam := fun _ ↦ by
    rw [combinedSpectralDensity_apply, smul_add, smul_smul, ← Complex.ofReal_mul,
      gmSpectralWeight_mul_norm_gmBeta_sq hpos]
  have horth_inc : ∀ m k p q, ⟪gmVecIncrement d s μZ η k q, gmVecIncrement d s μZ ξ m p⟫_ℂ = 0 :=
    fun m k p q ↦ by
      rw [gmVecIncrement_apply, gmIncrement_eq_sum_gmCoeff, sum_inner]
      exact Finset.sum_eq_zero fun l _ ↦ by
        rw [← Int.cast_smul_eq_zsmul ℂ, inner_smul_left, horth m (k - l) p q, mul_zero]
  refine hasSpectralDensity_iff.mpr ⟨(hf.posSemidef_ae.and hg_inc.posSemidef_ae).mono
      fun lam ⟨h1, h2⟩ ↦ (hsplit lam).symm ▸ h1.add h2,
    fun p q ↦ ((hf.integrableOn p q).add (hg_inc.integrableOn p q)).congr
      (Eventually.of_forall fun lam ↦ congrFun (congrFun (hsplit lam).symm p) q), fun m p q ↦ ?_⟩
  have hadd (k : ℤ) (r' : Fin T) : gmVecIncrement d s μZ (fun n q' ↦ ξ n q' + η n q') k r' =
      gmVecIncrement d s μZ ξ k r' + gmVecIncrement d s μZ η k r' := by
    rw [gmVecIncrement_apply, gmVecIncrement_apply, gmVecIncrement_apply]
    exact gmIncrement_add d s μZ (fun n ↦ ξ n r') (fun n ↦ η n r') k
  rw [hilbertAutocov_apply, hadd 0 q, hadd m p, inner_add_left, inner_add_right, inner_add_right,
    horth_inc m 0 p q, inner_eq_zero_symm.mp (horth_inc 0 m q p), add_zero, zero_add,
    ← hilbertAutocov_apply, ← hilbertAutocov_apply, hf.hilbertAutocov_eq m p q,
    hg_inc.hilbertAutocov_eq m p q, ← mul_add,
    ← intervalIntegral.integral_add (integrable_cexp_mul_Icc (hf.integrableOn p q) m)
      (integrable_cexp_mul_Icc (hg_inc.integrableOn p q) m)]
  congr 1; exact intervalIntegral.integral_congr fun lam _ ↦ by
    rw [hsplit lam, Matrix.add_apply, mul_add]

/-! ### Section 6: Theorem 2.2 — Wold Decomposition of Stationary GM Increments -/
/-- **Theorem 2.2 (`rozklad`)**: unique orthogonal Wold decomposition of GM increments. -/
theorem gmIncrement_woldDecomposition [CompleteSpace H] {d s : Fin r → ℕ} {μ : Fin r → ℤ}
    {ξ : ℤ → Fin T → H} (hY : IsHilbertStationary (gmVecIncrement d s μ ξ)) :
    let Y := gmVecIncrement d s μ ξ
    (∀ m p, Y m p = singularPart Y m p + regularPart Y m p) ∧
    IsHilbertStationary (singularPart Y) ∧ IsHilbertStationary (regularPart Y) ∧
    IsSingularTimeSeries (singularPart Y) ∧ IsRegularTimeSeries (regularPart Y) ∧
    closedSpanTimeSeries (singularPart Y) = singularSubspace Y ∧
    closedSpanTimeSeries (regularPart Y) = regularSubspace Y ∧
    (∀ m k p q, ⟪regularPart Y m p, singularPart Y k q⟫_ℂ = 0) ∧
    (∀ X_S X_R, Y = X_S + X_R → IsSingularTimeSeries X_S → IsRegularTimeSeries X_R →
      (∀ m k p q, ⟪X_R m p, X_S k q⟫_ℂ = 0) →
      (∀ q, closedPastSpanTimeSeries X_S q ≤ closedPastSpanTimeSeries Y q) →
      (∀ q, closedPastSpanTimeSeries X_R q ≤ closedPastSpanTimeSeries Y q) →
      X_S = singularPart Y ∧ X_R = regularPart Y) :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := woldDecomposition hY
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun _ _ ↦ eq_singularPart_regularPart_of_orthogonal⟩

/-! ### Section 7: Theorem 2.3 and Canonical Spectral Factorization -/
/-- **Theorem 2.3 (`thm 4` / `odnostRuhSer`)**: regularity iff causal $\ell^2$ moving average
driven by orthonormal innovations of dimension $q \le T$. -/
theorem isRegularGMIncrement_iff_exists_movingAverage [CompleteSpace H] {d s : Fin r → ℕ}
    {μ : Fin r → ℤ} {ξ : ℤ → Fin T → H} (hY : IsHilbertStationary (gmVecIncrement d s μ ξ)) :
    IsRegularGMIncrement d s μ ξ ↔
      ∃ (q : ℕ) (ε : ℤ → Fin q → H) (φ : Fin T → Fin q → ℕ → ℂ),
        q ≤ T ∧ IsOrthonormalInnovations (gmVecIncrement d s μ ξ) ε ∧
        Summable (fun k : ℕ ↦ ∑ p : Fin T, ∑ j : Fin q, ‖φ p j k‖ ^ 2) ∧
        ∀ m : ℤ, ∀ p : Fin T, HasSum (fun k : ℕ ↦ ∑ j : Fin q, φ p j k • ε (m - (k : ℤ)) j)
          (gmVecIncrement d s μ ξ m p) :=
  isRegularGMIncrement_iff.trans (isRegularTimeSeries_iff_exists_movingAverage hY)
/-- Moving-average transfer matrix
$\varphi(e^{-i\lambda})_{p,j} = \sum_{k=0}^{\infty} \varphi_{p,j}(k) e^{-i\lambda k}$. -/
noncomputable def maTransferMatrix (φ : Fin T → Fin q → ℕ → ℂ) (lam : ℝ) :
    Matrix (Fin T) (Fin q) ℂ :=
  Matrix.of fun p j ↦ ∑' k : ℕ, φ p j k * Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ))
lemma maTransferMatrix_def (φ : Fin T → Fin q → ℕ → ℂ) (lam : ℝ) : maTransferMatrix φ lam =
    Matrix.of fun p j ↦ ∑' k : ℕ, φ p j k * Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) := by rfl
@[simp] lemma maTransferMatrix_apply (φ : Fin T → Fin q → ℕ → ℂ) (lam : ℝ) (p : Fin T) (j : Fin q) :
    maTransferMatrix φ lam p j =
      ∑' k : ℕ, φ p j k * Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) := by rfl
/-- A.e. uniqueness of the spectral density matrix of a stationary process on $[-\pi,\pi]$. -/
theorem hasSpectralDensity_ae_eq {X : ℤ → Fin T → H} (hX : IsHilbertStationary X)
    {f₁ f₂ : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf₁ : HasSpectralDensity X f₁) (hf₂ : HasSpectralDensity X f₂) :
    f₁ =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f₂ := by
  let qv (u : Fin T → ℂ) (f : ℝ → Matrix (Fin T) (Fin T) ℂ) (ω : ℝ) : ℂ := star u ⬝ᵥ (f ω *ᵥ u)
  have hsb_ioc : ∀ᵐ ω ∂spectralBaseMeasure, ω ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [spectralBaseMeasure_def, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact ae_of_ae_smul (ae_restrict_mem measurableSet_Ioc)
  have hquad_ae : ∀ u, ∀ᵐ ω ∂spectralBaseMeasure, qv u f₁ ω = qv u f₂ ω := fun u ↦ by
    let ρ f := spectralBaseMeasure.withDensity fun ω ↦ ENNReal.ofReal (qv u f ω).re
    have hρ_eq : ρ f₁ = ρ f₂ := Measure.ext fun E hE ↦ by
      let E' : Set Circle := (fun z : Circle ↦ Complex.arg (z : ℂ)) ⁻¹' E
      have h : MeasurableSet E' := continuous_subtype_val.measurable (Complex.measurable_arg hE)
      have hev : ∀ f, ((ρ f).map Circle.exp) E' = ρ f E := fun f ↦ by
        rw [Measure.map_apply Circle.exp.continuous.measurable h,
          withDensity_apply _ (Circle.exp.continuous.measurable h), withDensity_apply _ hE]
        exact setLIntegral_congr (hsb_ioc.mono fun ω hω ↦ by
          simp [E', Circle.coe_exp, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hω])
      rw [← hev f₁, ← hf₁.matrixSpectralMeasure_quadMeasure_eq hX u,
        hf₂.matrixSpectralMeasure_quadMeasure_eq hX u, hev f₂]
    have hq_m : ∀ f, HasSpectralDensity X f →
        AEMeasurable (fun ω ↦ ENNReal.ofReal (qv u f ω).re) spectralBaseMeasure := fun f hf ↦
      (Complex.reCLM.integrable_comp (by
        rw [show (fun ω ↦ qv u f ω) = fun ω ↦ ∑ p, ∑ q', star (u p) * (f ω p q' * u q') by
          ext; simp [qv, dotProduct, Matrix.mulVec, Finset.mul_sum], spectralBaseMeasure_def]
        exact (integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q' _ ↦
          ((hf.integrableOn p q').mul_const _).const_mul _).smul_measure ENNReal.ofReal_ne_top)
        ).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    filter_upwards [(withDensity_eq_iff_of_sigmaFinite (hq_m f₁ hf₁) (hq_m f₂ hf₂)).mp hρ_eq,
      spectralBaseMeasure_def ▸ ae_of_ae_smul hf₁.posSemidef_ae,
      spectralBaseMeasure_def ▸ ae_of_ae_smul hf₂.posSemidef_ae] with ω hω h1 h2
    obtain ⟨hr1, hi1⟩ := Complex.nonneg_iff.mp (h1.dotProduct_mulVec_nonneg u)
    obtain ⟨hr2, hi2⟩ := Complex.nonneg_iff.mp (h2.dotProduct_mulVec_nonneg u)
    exact Complex.ext ((ENNReal.ofReal_eq_ofReal_iff hr1 hr2).mp hω) (by linarith)
  let ep (p : Fin T) : Fin T → ℂ := Pi.single p 1
  have hpol (A : Matrix (Fin T) (Fin T) ℂ) (p p' : Fin T) (a : ℂ) :
      star (ep p + a • ep p') ⬝ᵥ (A *ᵥ (ep p + a • ep p')) =
        A p p + a * A p p' + star a * A p' p + star a * a * A p' p' := by
    simp only [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      show ∀ i j, star (ep i) ⬝ᵥ (A *ᵥ ep j) = A i j from fun _ _ ↦ by
        simp [ep, dotProduct, Matrix.mulVec, Pi.single_apply]]; ring
  have hmat_sb : ∀ᵐ ω ∂spectralBaseMeasure, f₁ ω = f₂ ω := (ae_all_iff.mpr fun p ↦ ae_all_iff.mpr
    fun p' ↦ by
      filter_upwards [hquad_ae (ep p + (1 : ℂ) • ep p'), hquad_ae (ep p + (-1 : ℂ) • ep p'),
        hquad_ae (ep p + Complex.I • ep p'), hquad_ae (ep p + (-Complex.I) • ep p')] with
          ω h1 hm1 hI hmI
      simp only [qv, hpol, one_mul, neg_mul, star_one, star_neg, Complex.star_def, Complex.conj_I,
        neg_neg] at h1 hm1 hI hmI
      linear_combination (1 / 4 : ℂ) * (h1 - hm1 - Complex.I * hI + Complex.I * hmI) +
        (1 / 2 : ℂ) * (f₁ ω p p' - f₂ ω p p' - f₁ ω p' p + f₂ ω p' p) * Complex.I_sq).mono
      fun _ ↦ Matrix.ext
  rw [spectralBaseMeasure_def, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero] at hmat_sb
  exact ae_iff.mpr (hmat_sb.resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne')
private lemma integral_exp_int_mul_two_pi (n : ℤ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, cexp n lam = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [cexp, Complex.real_smul, show Real.pi - -Real.pi = 2 * Real.pi by ring]
    field_simp [Real.pi_ne_zero]
  · simp only [cexp, hn, ↓reduceIte]
    rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)),
      show Complex.I * (n : ℂ) * Real.pi = Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ) +
        (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div, mul_zero]
/-- Any causal $\ell^1$ moving average driven by orthonormal innovations has spectral density
$\varphi(e^{-i\lambda}) \varphi(e^{-i\lambda})^*$. -/
theorem movingAverage_hasSpectralDensity {X : ℤ → Fin T → H} {ε : ℤ → Fin q → H}
    {φ : Fin T → Fin q → ℕ → ℂ}
    (hε : ∀ u v j k, ⟪ε v k, ε u j⟫_ℂ = if u = v ∧ j = k then 1 else 0)
    (hφ : ∀ p j, Summable fun k : ℕ ↦ ‖φ p j k‖)
    (hsum : ∀ m p, HasSum (fun k : ℕ ↦ ∑ j, φ p j k • ε (m - (k : ℤ)) j) (X m p)) :
    HasSpectralDensity X (fun lam ↦ maTransferMatrix φ lam * (maTransferMatrix φ lam)ᴴ) := by
  have hne (k : ℕ) (lam : ℝ) : ‖Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ))‖ = 1 := by
    rw [show -Complex.I * (lam : ℂ) * (k : ℂ) =
      Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (lam : ℂ) by push_cast; ring]; exact norm_cexp _ lam
  have hcont : ∀ p j, Continuous fun lam ↦ maTransferMatrix φ lam p j := fun p j ↦
    continuous_tsum (by fun_prop) (hφ p j) fun k lam ↦ by rw [norm_mul, hne, mul_one]
  refine hasSpectralDensity_iff.mpr ⟨Eventually.of_forall fun _ ↦
      Matrix.posSemidef_self_mul_conjTranspose _,
    fun p p' ↦ (show Continuous fun lam ↦ (maTransferMatrix φ lam * (maTransferMatrix φ lam)ᴴ) p p'
      by simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.mul_apply,
        Function.comp_apply] using continuous_finsetSum Finset.univ fun j _ ↦
          (hcont p j).mul (continuous_star.comp (hcont p' j))).integrableOn_Icc, fun m p p' ↦ ?_⟩
  let a (j : Fin q) (l : ℕ) : ℂ :=
    ∑' k : ℕ, if m - (k : ℤ) = -(l : ℤ) then φ p j k * star (φ p' j l) else 0
  have hφk : ∀ (j : Fin q) (l : ℕ), Summable fun k : ℕ ↦
      if m - (k : ℤ) = -(l : ℤ) then φ p j k * star (φ p' j l) else 0 := fun j l ↦
    ((hφ p j).mul_right ‖φ p' j l‖).of_norm_bounded fun _ ↦ by
      split_ifs; exacts [by simp, by rw [norm_zero]; positivity]
  have hlhs : hilbertAutocov X m p p' = ∑ j : Fin q, ∑' l : ℕ, a j l := by
    have hadd : HasSum (fun l : ℕ ↦ ⟪∑ j', φ p' j' l • ε (0 - l) j', X m p⟫_ℂ) ⟪X 0 p', X m p⟫_ℂ :=
      ((continuous_id.inner continuous_const).continuousAt.tendsto.comp (hsum 0 p')).congr
        fun _ ↦ by simp only [Function.comp_def, id_eq, sum_inner]
    rw [hilbertAutocov_apply, ← hadd.tsum_eq]
    simp_rw [show ∀ l : ℕ, ⟪∑ j', φ p' j' l • ε (0 - l) j', X m p⟫_ℂ = ∑ j, a j l from fun l ↦ by
      rw [← innerSL_apply_apply,
        ← ((hsum m p).map (innerSL ℂ _) (ContinuousLinearMap.continuous _)).tsum_eq]
      simp_rw [Function.comp_def, innerSL_apply_apply, show ∀ k : ℕ,
          ⟪∑ j', φ p' j' l • ε (0 - l) j', ∑ j, φ p j k • ε (m - k) j⟫_ℂ =
            ∑ j, if m - (k : ℤ) = -(l : ℤ) then φ p j k * star (φ p' j l) else 0 from fun k ↦ by
          simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hε, ← RCLike.star_def,
            zero_sub]; by_cases hk : m - (k : ℤ) = -(l : ℤ)
          · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [hk, Ne.symm h]) (by simp)]
              simp [hk, mul_comm]
          · simp [hk]]
      exact Summable.tsum_finsetSum fun j _ ↦ hφk j l]
    refine Summable.tsum_finsetSum fun j _ ↦ ((hφ p' j).mul_left (∑' k, ‖φ p j k‖)).of_norm_bounded
      fun l ↦ (norm_tsum_le_tsum_norm (hφk j l).norm).trans (tsum_mul_right (a := ‖φ p' j l‖) ▸
        (hφk j l).norm.tsum_le_tsum (fun _ ↦ by
          split_ifs; exacts [by simp, by rw [norm_zero]; positivity]) ((hφ p j).mul_right _))
  rw [hlhs, show ∫ lam in (-Real.pi)..Real.pi, cexp m lam *
      (maTransferMatrix φ lam * (maTransferMatrix φ lam)ᴴ) p p' = ∑ j, ∫ lam in (-Real.pi)..Real.pi,
      cexp m lam * (maTransferMatrix φ lam p j * star (maTransferMatrix φ lam p' j)) by
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
    exact intervalIntegral.integral_finsetSum fun j _ ↦
      ((show Continuous (cexp m) by unfold cexp; fun_prop).mul ((hcont p j).mul
        (continuous_star.comp (hcont p' j)))).intervalIntegrable _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Eq.symm ?_
  let term (lk : ℕ × ℕ) (lam : ℝ) : ℂ :=
    φ p j lk.2 * star (φ p' j lk.1) * cexp (m + lk.1 - lk.2) lam
  have hps := (hφ p' j).mul_of_nonneg (hφ p j) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  simp_rw [show ∀ lam, cexp m lam * (maTransferMatrix φ lam p j *
      star (maTransferMatrix φ lam p' j)) = ∑' lk : ℕ × ℕ, term lk lam from fun lam ↦ by
    rw [mul_comm (maTransferMatrix φ lam p j), maTransferMatrix_apply, maTransferMatrix_apply,
      RCLike.star_def, Complex.conj_tsum, ← RCLike.star_def, tsum_mul_tsum_of_summable_norm
        (by simpa only [norm_star, norm_mul, hne, mul_one] using hφ p' j)
        (by simpa only [norm_mul, hne, mul_one] using hφ p j), ← tsum_mul_left]
    exact tsum_congr fun lk ↦ by
      dsimp only [term]; rw [star_mul', star_cexp_neg_nat, show cexp (m + lk.1 - lk.2) lam =
        cexp m lam * Complex.exp (-Complex.I * (lam : ℂ) * (lk.2 : ℂ)) *
          Complex.exp (Complex.I * (lam : ℂ) * (lk.1 : ℂ)) by
            rw [cexp, cexp, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring]; ring]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    MeasureTheory.integral_tsum (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)) (f := term)
      (fun _ ↦ Continuous.aestronglyMeasurable (by dsimp only [term, cexp]; fun_prop)) (by
        simp_rw [show ∀ (lk : ℕ × ℕ) lam, ‖term lk lam‖ₑ = ENNReal.ofReal (‖φ p' j lk.1‖ *
            ‖φ p j lk.2‖) from fun _ _ ↦ by
              rw [← ofReal_norm]; simp [term, norm_cexp, mul_comm], lintegral_const,
          Measure.restrict_apply_univ, Real.volume_Ioc, show Real.pi - -Real.pi = 2 * Real.pi by
            ring, mul_comm _ (ENNReal.ofReal (2 * Real.pi)), ENNReal.tsum_mul_left,
          ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hps]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), ← tsum_mul_left]
  simp_rw [show ∀ lk : ℕ × ℕ, (2 * Real.pi : ℂ)⁻¹ * ∫ lam in Set.Ioc (-Real.pi) Real.pi,
      term lk lam = if m + (lk.1 : ℤ) - (lk.2 : ℤ) = 0 then
        φ p j lk.2 * star (φ p' j lk.1) else 0 from fun lk ↦ by
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    dsimp only [term]; rw [intervalIntegral.integral_const_mul, mul_left_comm,
      integral_exp_int_mul_two_pi]; split_ifs <;> simp]
  have hs_if := hps.of_norm_bounded (f := fun lk : ℕ × ℕ ↦
    if m + (lk.1 : ℤ) - (lk.2 : ℤ) = 0 then φ p j lk.2 * star (φ p' j lk.1) else 0) fun _ ↦ by
      split_ifs; exacts [by simp [mul_comm], by rw [norm_zero]; positivity]
  rw [hs_if.tsum_prod' (fun l ↦ hs_if.prod_factor l)]
  exact tsum_congr fun l ↦ tsum_congr fun k ↦ by congr 1; exact propext (by omega)
/-- **Canonical spectral factorization (`dd`)**: causal $\ell^1$ moving average yields spectral
density $\varphi(e^{-i\lambda})\varphi(e^{-i\lambda})^*$, matching `gmSpectralWeight μ • f` a.e. -/
theorem movingAverage_hasSpectralDensity_factorization {d s : Fin r → ℕ} {μ : Fin r → ℤ}
    {ξ : ℤ → Fin T → H} {ε : ℤ → Fin q → H} {φ : Fin T → Fin q → ℕ → ℂ}
    (hY : IsHilbertStationary (gmVecIncrement d s μ ξ))
    (hε : ∀ u v j k, ⟪ε v k, ε u j⟫_ℂ = if u = v ∧ j = k then 1 else 0)
    (hφ : ∀ p j, Summable fun k : ℕ ↦ ‖φ p j k‖)
    (hsum : ∀ m p, HasSum (fun k : ℕ ↦ ∑ j, φ p j k • ε (m - (k : ℤ)) j)
      (gmVecIncrement d s μ ξ m p)) :
    HasSpectralDensity (gmVecIncrement d s μ ξ)
        (fun lam ↦ maTransferMatrix φ lam * (maTransferMatrix φ lam)ᴴ) ∧
      ∀ f : ℝ → Matrix (Fin T) (Fin T) ℂ,
        HasSpectralDensity (gmVecIncrement d s μ ξ)
          (fun lam ↦ ((gmSpectralWeight d s μ lam : ℝ) : ℂ) • f lam) →
        (fun lam ↦ maTransferMatrix φ lam * (maTransferMatrix φ lam)ᴴ) =ᵐ[
            volume.restrict (Set.Icc (-Real.pi) Real.pi)]
          (fun lam ↦ ((gmSpectralWeight d s μ lam : ℝ) : ℂ) • f lam) :=
  let hsd := movingAverage_hasSpectralDensity hε hφ hsum
  ⟨hsd, fun _ hf ↦ hasSpectralDensity_ae_eq hY hsd hf⟩

end Papers.arxiv_2511_04905
