module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Pseudo-Poisson
   Distributions with Nonlinear Conditional Rates", arXiv:2511.14741,
   https://arxiv.org/abs/2511.14741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2511_14741.ExponentialModel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Exponential Pseudo-Poisson Maximum Likelihood Estimation and Likelihood Ratio Tests

Formalization of Sections 2.4–2.5 (likelihood, MLE optimality, and 5 generalized likelihood ratio
tests) of Jared N. Lakhani, "Pseudo-Poisson Distributions with Nonlinear Conditional Rates"
(arXiv:2511.14741). Formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_14741

open Filter
open scoped Nat

/-! ### Maximum likelihood estimation and Likelihood ratio tests (`main.tex:516-619`) -/

/-- Joint likelihood `L(α, β, γ, δ)` (`main.tex:519`). -/
noncomputable def expLikelihood (n : ℕ) (x : Fin n → ℕ × ℕ) (α β γ δ : ℝ) : ℝ :=
  ∏ i : Fin n, (Real.exp (-α) * α ^ (x i).1 / ((x i).1 ! : ℝ)) *
    (Real.exp (-(δ + β * (1 - Real.exp (-γ * ((x i).1 : ℝ))))) *
      (δ + β * (1 - Real.exp (-γ * ((x i).1 : ℝ)))) ^ (x i).2 / ((x i).2 ! : ℝ))
/-- Unapplied definitional equality for `expLikelihood`. -/
theorem expLikelihood_def : expLikelihood = fun (n : ℕ) (x : Fin n → ℕ × ℕ) α β γ δ ↦
    ∏ i : Fin n, (Real.exp (-α) * α ^ (x i).1 / ((x i).1 ! : ℝ)) *
      (Real.exp (-(δ + β * (1 - Real.exp (-γ * ((x i).1 : ℝ))))) *
        (δ + β * (1 - Real.exp (-γ * ((x i).1 : ℝ)))) ^ (x i).2 / ((x i).2 ! : ℝ)) := by
  rfl
/-- Definitional simplification for `expLikelihood`. -/
@[simp] theorem expLikelihood_apply (n : ℕ) (x : Fin n → ℕ × ℕ) (α β γ δ : ℝ) :
    expLikelihood n x α β γ δ =
      ∏ i : Fin n, (Real.exp (-α) * α ^ (x i).1 / ((x i).1 ! : ℝ)) *
        (Real.exp (-(δ + β * (1 - Real.exp (-γ * ((x i).1 : ℝ))))) *
          (δ + β * (1 - Real.exp (-γ * ((x i).1 : ℝ)))) ^ (x i).2 / ((x i).2 ! : ℝ)) := by
  rfl

/-- Joint log-likelihood `l(α, β, γ, δ)` (`eq: log lik exp`, `main.tex:524-526`). -/
noncomputable def expLogLikelihood (n : ℕ) (x : Fin n → ℕ × ℕ) (α β γ δ : ℝ) : ℝ :=
  -(n : ℝ) * (α + β + δ) + Real.log α * (∑ i : Fin n, ((x i).1 : ℝ)) +
    β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1 +
    ∑ i : Fin n, ((x i).2 : ℝ) * Real.log (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1)) -
    Real.log (∏ i : Fin n, (((x i).1 ! : ℝ) * ((x i).2 ! : ℝ)))
/-- Unapplied definitional equality for `expLogLikelihood`. -/
theorem expLogLikelihood_def : expLogLikelihood = fun (n : ℕ) (x : Fin n → ℕ × ℕ) α β γ δ ↦
    -(n : ℝ) * (α + β + δ) + Real.log α * (∑ i : Fin n, ((x i).1 : ℝ)) +
      β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1 +
      ∑ i : Fin n, ((x i).2 : ℝ) * Real.log (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1)) -
      Real.log (∏ i : Fin n, (((x i).1 ! : ℝ) * ((x i).2 ! : ℝ))) := by
  rfl
/-- Definitional simplification for `expLogLikelihood`. -/
@[simp] theorem expLogLikelihood_apply (n : ℕ) (x : Fin n → ℕ × ℕ) (α β γ δ : ℝ) :
    expLogLikelihood n x α β γ δ = -(n : ℝ) * (α + β + δ) +
      Real.log α * (∑ i : Fin n, ((x i).1 : ℝ)) + β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1 +
      ∑ i : Fin n, ((x i).2 : ℝ) * Real.log (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1)) -
      Real.log (∏ i : Fin n, (((x i).1 ! : ℝ) * ((x i).2 ! : ℝ))) := by
  rfl

private lemma exp_neg_mul_nat_eq (γ : ℝ) (k : ℕ) :
    (Real.exp (-γ)) ^ k = Real.exp (-(γ * (k : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma factorial_prod_pos (n : ℕ) (x : Fin n → ℕ × ℕ) :
    0 < ∏ i : Fin n, (((x i).1 ! : ℝ) * ((x i).2 ! : ℝ)) :=
  Finset.prod_pos fun _ _ ↦ mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- Equivalence of `expLikelihood` with product of singleton probabilities (`main.tex:519`). -/
theorem expLikelihood_eq_prod_measure_real {n : ℕ} {x : Fin n → ℕ × ℕ} {α β γ δ : ℝ}
    (h : IsExpParams α β γ δ) :
    expLikelihood n x α β γ δ = ∏ i : Fin n, (expMeasure α β γ δ).real {x i} := by
  rw [expLikelihood_apply]
  exact Finset.prod_congr rfl fun i _ ↦ (expMeasure_real_singleton h (x i).1 (x i).2).symm

/-- Condensed likelihood formula (`main.tex:520`). -/
theorem expLikelihood_eq_condensed (n : ℕ) (x : Fin n → ℕ × ℕ) (α β γ δ : ℝ) :
    expLikelihood n x α β γ δ =
      (Real.exp (-(n : ℝ) * (α + β + δ)) * α ^ (∑ i : Fin n, (x i).1) *
        Real.exp (β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1) *
        ∏ i : Fin n, (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1)) ^ (x i).2) /
        ∏ i : Fin n, (((x i).1 ! : ℝ) * ((x i).2 ! : ℝ)) := by
  rw [expLikelihood_apply]
  simp_rw [show ∀ i : Fin n, Real.exp (-γ * ((x i).1 : ℝ)) = (Real.exp (-γ)) ^ (x i).1 from
    fun i ↦ by rw [exp_neg_mul_nat_eq, neg_mul], div_mul_div_comm]
  rw [Finset.prod_div_distrib]; congr 1; simp_rw [mul_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.prod_pow_eq_pow_sum, ← Real.exp_sum]
  have hsum : ∑ i : Fin n, -(δ + β * (1 - (Real.exp (-γ)) ^ (x i).1)) =
      -(n : ℝ) * (β + δ) + β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1 := by
    simp only [neg_add_rev, neg_sub, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hexp : Real.exp ((n : ℝ) * -α) * Real.exp (-(n : ℝ) * (β + δ) +
      β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1) =
      Real.exp (-(n : ℝ) * (α + β + δ)) * Real.exp (β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1) :=
    by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hsum]
  linear_combination (α ^ ∑ i : Fin n, (x i).1) *
    (∏ i : Fin n, (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1)) ^ (x i).2) * hexp

/-- Strict positivity of `expLikelihood` when `0 < α` and at every observation either
`0 < expCondRate β γ δ (x i).1` or `(x i).2 = 0` (covering `(0, 0)` when `δ = 0`). -/
theorem expLikelihood_pos_of_supp {n : ℕ} {x : Fin n → ℕ × ℕ} {α β γ δ : ℝ} (hα : 0 < α)
    (hsupp : ∀ i : Fin n, 0 < expCondRate β γ δ (x i).1 ∨ (x i).2 = 0) :
    0 < expLikelihood n x α β γ δ := by
  rw [expLikelihood_eq_condensed]
  have hprod : 0 < ∏ i : Fin n, (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1)) ^ (x i).2 := by
    refine Finset.prod_pos fun i _ ↦ ?_
    rcases hsupp i with hi | hz
    · rw [expCondRate_apply, ← exp_neg_mul_nat_eq] at hi; exact pow_pos hi _
    · simp [hz]
  exact div_pos (mul_pos (mul_pos (mul_pos (Real.exp_pos _) (pow_pos hα _))
    (Real.exp_pos _)) hprod) (factorial_prod_pos n x)

/-- Strict positivity of `expLikelihood` when `0 < α` and conditional rates are positive. -/
theorem expLikelihood_pos {n : ℕ} {x : Fin n → ℕ × ℕ} {α β γ δ : ℝ} (hα : 0 < α)
    (hrate : ∀ i : Fin n, 0 < expCondRate β γ δ (x i).1) : 0 < expLikelihood n x α β γ δ :=
  expLikelihood_pos_of_supp hα fun i ↦ Or.inl (hrate i)

/-- Log-likelihood identity `expLogLikelihood = Real.log ∘ expLikelihood` under the `H₀`-support
guard `0 < expCondRate β γ δ (x i).1 ∨ (x i).2 = 0` (`eq: log lik exp`). -/
theorem expLogLikelihood_eq_log_expLikelihood_of_supp {n : ℕ} {x : Fin n → ℕ × ℕ} {α β γ δ : ℝ}
    (hα : 0 < α) (hsupp : ∀ i : Fin n, 0 < expCondRate β γ δ (x i).1 ∨ (x i).2 = 0) :
    expLogLikelihood n x α β γ δ = Real.log (expLikelihood n x α β γ δ) := by
  rw [expLikelihood_eq_condensed]
  have hf_ne : ∀ i : Fin n, (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1)) ^ (x i).2 ≠ 0 := by
    intro i; rcases hsupp i with hi | hz
    · rw [expCondRate_apply, ← exp_neg_mul_nat_eq] at hi; exact (pow_pos hi _).ne'
    · simp [hz]
  have hp1 : ∏ i : Fin n, (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1)) ^ (x i).2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf_ne i
  have hlog_p :
      ∑ i : Fin n, Real.log ((δ + β * (1 - (Real.exp (-γ)) ^ (x i).1)) ^ (x i).2) =
      ∑ i : Fin n, ((x i).2 : ℝ) * Real.log (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hsupp i with hi | hz
    · rw [Real.log_pow]
    · simp [hz]
  rw [Real.log_div (mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _)
      (pow_pos hα _).ne') (Real.exp_ne_zero _)) hp1) (factorial_prod_pos n x).ne',
    Real.log_mul (mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (pow_pos hα _).ne')
      (Real.exp_ne_zero _)) hp1,
    Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) (pow_pos hα _).ne') (Real.exp_ne_zero _),
    Real.log_mul (Real.exp_ne_zero _) (pow_pos hα _).ne',
    Real.log_exp, Real.log_exp, Real.log_pow,
    Real.log_prod fun i _ ↦ hf_ne i, hlog_p, expLogLikelihood_apply, Nat.cast_sum]
  ring

/-- Log-likelihood identity `expLogLikelihood = Real.log ∘ expLikelihood` (`eq: log lik exp`). -/
theorem expLogLikelihood_eq_log_expLikelihood {n : ℕ} {x : Fin n → ℕ × ℕ} {α β γ δ : ℝ}
    (hα : 0 < α) (hrate : ∀ i : Fin n, 0 < expCondRate β γ δ (x i).1) :
    expLogLikelihood n x α β γ δ = Real.log (expLikelihood n x α β γ δ) :=
  expLogLikelihood_eq_log_expLikelihood_of_supp hα fun i ↦ Or.inl (hrate i)

/-- Equivalence of `expLogLikelihood` with `∑ i, Real.log ((expMeasure α β γ δ).real {x i})`. -/
theorem expLogLikelihood_eq_sum_log_measure_real {n : ℕ} {x : Fin n → ℕ × ℕ} {α β γ δ : ℝ}
    (h : IsExpParams α β γ δ) (hrate : ∀ i : Fin n, 0 < expCondRate β γ δ (x i).1) :
    expLogLikelihood n x α β γ δ =
      ∑ i : Fin n, Real.log ((expMeasure α β γ δ).real {x i}) := by
  rw [expLogLikelihood_eq_log_expLikelihood h.alpha_pos hrate, expLikelihood_eq_prod_measure_real h]
  refine Real.log_prod fun i _ ↦ ?_; rw [expMeasure_real_singleton h]
  have hi := hrate i; rw [expCondRate_apply] at hi
  exact (mul_pos (div_pos (mul_pos (Real.exp_pos _) (pow_pos h.alpha_pos _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (div_pos (mul_pos (Real.exp_pos _) (pow_pos (by simpa [neg_mul] using hi) _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _)))).ne'

/-- Exact `α`-derivative of `expLogLikelihood` away from `α = 0` (`main.tex:527`). -/
theorem hasDerivAt_expLogLikelihood (n : ℕ) (x : Fin n → ℕ × ℕ) {α : ℝ} (hα : α ≠ 0)
    (β γ δ : ℝ) :
    HasDerivAt (fun a ↦ expLogLikelihood n x a β γ δ)
      ((∑ i : Fin n, ((x i).1 : ℝ)) / α - (n : ℝ)) α := by
  set S : ℝ := ∑ i : Fin n, ((x i).1 : ℝ)
  set C : ℝ := -(n : ℝ) * (β + δ) + β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1 +
    ∑ i : Fin n, ((x i).2 : ℝ) * Real.log (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1)) -
    Real.log (∏ i : Fin n, (((x i).1 ! : ℝ) * ((x i).2 ! : ℝ)))
  have h1 : HasDerivAt (fun a : ℝ ↦ -(n : ℝ) * a) (-(n : ℝ)) α := by
    simpa using (hasDerivAt_id α).const_mul (-(n : ℝ))
  have h2 : HasDerivAt (fun a : ℝ ↦ Real.log a * S) (S / α) α := by
    convert (Real.hasDerivAt_log hα).mul_const S using 1; ring
  refine (((h1.add h2).add (hasDerivAt_const α C)).congr_of_eventuallyEq
    (Eventually.of_forall fun a ↦ ?_)).congr_deriv (by ring)
  simp only [Pi.add_apply, expLogLikelihood_apply, S, C]; ring

/-- Unique critical point of `expLogLikelihood` in `α > 0` (`main.tex:527`): `α = M₁`. -/
theorem hasDerivAt_expLogLikelihood_eq_zero_iff {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ × ℕ)
    {α : ℝ} (hα : α ≠ 0) :
    (∑ i : Fin n, ((x i).1 : ℝ)) / α - (n : ℝ) = 0 ↔ α = sampleMeanFst n x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [sampleMeanFst_def, sub_eq_zero, div_eq_iff hα, eq_div_iff hn0]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma expLogLikelihood_sub_sampleMeanFst {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ × ℕ}
    (hM1 : 0 < sampleMeanFst n x) {α : ℝ} (hα : 0 < α) (β γ δ : ℝ) :
    expLogLikelihood n x α β γ δ - expLogLikelihood n x (sampleMeanFst n x) β γ δ =
      (n : ℝ) * sampleMeanFst n x * (Real.log (α / sampleMeanFst n x) -
        (α / sampleMeanFst n x - 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hS : ∑ i : Fin n, ((x i).1 : ℝ) = (n : ℝ) * sampleMeanFst n x := by
    rw [sampleMeanFst_def]; field_simp
  simp only [expLogLikelihood_apply, hS, Real.log_div hα.ne' hM1.ne']; field_simp; ring

/-- Global maximization of `expLogLikelihood` at `α = M₁` (`main.tex:527`). -/
theorem expLogLikelihood_le_at_sampleMeanFst {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ × ℕ}
    (hM1 : 0 < sampleMeanFst n x) {α : ℝ} (hα : 0 < α) (β γ δ : ℝ) :
    expLogLikelihood n x α β γ δ ≤ expLogLikelihood n x (sampleMeanFst n x) β γ δ := by
  rw [← sub_nonpos, expLogLikelihood_sub_sampleMeanFst hn hM1 hα]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (Nat.cast_pos.mpr hn) hM1).le
    (sub_nonpos.mpr (Real.log_le_sub_one_of_pos (div_pos hα hM1)))

/-- Strict global maximization of `expLogLikelihood` at `α = M₁` (`main.tex:527`). -/
theorem expLogLikelihood_lt_at_sampleMeanFst {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ × ℕ}
    (hM1 : 0 < sampleMeanFst n x) {α : ℝ} (hα : 0 < α) (hne : α ≠ sampleMeanFst n x)
    (β γ δ : ℝ) :
    expLogLikelihood n x α β γ δ < expLogLikelihood n x (sampleMeanFst n x) β γ δ := by
  rw [← sub_neg, expLogLikelihood_sub_sampleMeanFst hn hM1 hα]
  have hne1 : α / sampleMeanFst n x ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hM1.ne').mp h)
  exact mul_neg_of_pos_of_neg (mul_pos (Nat.cast_pos.mpr hn) hM1)
    (sub_neg.mpr (Real.log_lt_sub_one_of_pos (div_pos hα hM1) hne1))

/-- Global maximization of `expLikelihood` at `α = M₁` (`main.tex:527`). -/
theorem expLikelihood_le_at_sampleMeanFst {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ × ℕ}
    (hM1 : 0 < sampleMeanFst n x) {α : ℝ} (hα : 0 < α) {β γ δ : ℝ}
    (hrate : ∀ i : Fin n, 0 < expCondRate β γ δ (x i).1) :
    expLikelihood n x α β γ δ ≤ expLikelihood n x (sampleMeanFst n x) β γ δ := by
  rw [← Real.log_le_log_iff (expLikelihood_pos hα hrate) (expLikelihood_pos hM1 hrate),
    ← expLogLikelihood_eq_log_expLikelihood hα hrate,
    ← expLogLikelihood_eq_log_expLikelihood hM1 hrate]
  exact expLogLikelihood_le_at_sampleMeanFst hn hM1 hα β γ δ

/-- Strict global maximization of `expLikelihood` at `α = M₁` (`main.tex:527`). -/
theorem expLikelihood_lt_at_sampleMeanFst {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ × ℕ}
    (hM1 : 0 < sampleMeanFst n x) {α : ℝ} (hα : 0 < α) (hne : α ≠ sampleMeanFst n x) {β γ δ : ℝ}
    (hrate : ∀ i : Fin n, 0 < expCondRate β γ δ (x i).1) :
    expLikelihood n x α β γ δ < expLikelihood n x (sampleMeanFst n x) β γ δ := by
  rw [← Real.log_lt_log_iff (expLikelihood_pos hα hrate) (expLikelihood_pos hM1 hrate),
    ← expLogLikelihood_eq_log_expLikelihood hα hrate,
    ← expLogLikelihood_eq_log_expLikelihood hM1 hrate]
  exact expLogLikelihood_lt_at_sampleMeanFst hn hM1 hα hne β γ δ

/-- General likelihood ratio algebraic identity when `α* = α` (`main.tex:545`). -/
theorem expLikelihood_div_eq {n : ℕ} {x : Fin n → ℕ × ℕ} {α β₀ γ₀ δ₀ β γ δ : ℝ}
    (hα : 0 < α) (hrate : ∀ i : Fin n, 0 < expCondRate β γ δ (x i).1) :
    expLikelihood n x α β₀ γ₀ δ₀ / expLikelihood n x α β γ δ =
      Real.exp (-(n : ℝ) * (β₀ + δ₀ - β - δ)) *
        Real.exp (β₀ * ∑ i : Fin n, (Real.exp (-γ₀)) ^ (x i).1 -
          β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1) *
        ∏ i : Fin n, ((δ₀ + β₀ * (1 - (Real.exp (-γ₀)) ^ (x i).1)) /
          (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1))) ^ (x i).2 := by
  rw [expLikelihood_eq_condensed, expLikelihood_eq_condensed]
  have hfac := (factorial_prod_pos n x).ne'
  have hαp := (pow_pos hα (∑ i : Fin n, (x i).1)).ne'
  have hp_ne : (∏ i : Fin n, (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1)) ^ (x i).2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (by
      have hi := hrate i; rw [expCondRate_apply, ← exp_neg_mul_nat_eq] at hi; exact hi.ne')
  have he1 : Real.exp (-(n : ℝ) * (α + β₀ + δ₀)) / Real.exp (-(n : ℝ) * (α + β + δ)) =
      Real.exp (-(n : ℝ) * (β₀ + δ₀ - β - δ)) := by rw [← Real.exp_sub]; congr 1; ring
  have he2 : Real.exp (β₀ * ∑ i : Fin n, (Real.exp (-γ₀)) ^ (x i).1) /
      Real.exp (β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1) =
      Real.exp (β₀ * ∑ i : Fin n, (Real.exp (-γ₀)) ^ (x i).1 -
        β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1) := (Real.exp_sub _ _).symm
  have hp : (∏ i : Fin n, (δ₀ + β₀ * (1 - (Real.exp (-γ₀)) ^ (x i).1)) ^ (x i).2) /
      (∏ i : Fin n, (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1)) ^ (x i).2) =
      ∏ i : Fin n, ((δ₀ + β₀ * (1 - (Real.exp (-γ₀)) ^ (x i).1)) /
        (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1))) ^ (x i).2 := by
    rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun i _ ↦ (div_pow _ _ _).symm
  rw [← he1, ← he2, ← hp]; field_simp

/-- General log-likelihood ratio identity under the support guard (`main.tex:549`). -/
theorem expLogLikelihood_sub_eq_of_supp {n : ℕ} {x : Fin n → ℕ × ℕ} {α β₀ γ₀ δ₀ β γ δ : ℝ}
    (hα : 0 < α) (hsupp₀ : ∀ i : Fin n, 0 < expCondRate β₀ γ₀ δ₀ (x i).1 ∨ (x i).2 = 0)
    (hsupp : ∀ i : Fin n, 0 < expCondRate β γ δ (x i).1 ∨ (x i).2 = 0) :
    Real.log (expLikelihood n x α β₀ γ₀ δ₀ / expLikelihood n x α β γ δ) =
      -(n : ℝ) * (β₀ + δ₀ - β - δ) +
        (β₀ * ∑ i : Fin n, (Real.exp (-γ₀)) ^ (x i).1 -
          β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1) +
        ∑ i : Fin n, ((x i).2 : ℝ) *
          Real.log ((δ₀ + β₀ * (1 - (Real.exp (-γ₀)) ^ (x i).1)) /
            (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1))) := by
  rw [Real.log_div (expLikelihood_pos_of_supp hα hsupp₀).ne'
      (expLikelihood_pos_of_supp hα hsupp).ne',
    ← expLogLikelihood_eq_log_expLikelihood_of_supp hα hsupp₀,
    ← expLogLikelihood_eq_log_expLikelihood_of_supp hα hsupp]
  simp only [expLogLikelihood_apply]
  have hlog_div : ∑ i : Fin n, ((x i).2 : ℝ) *
      Real.log ((δ₀ + β₀ * (1 - (Real.exp (-γ₀)) ^ (x i).1)) /
        (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1))) =
      ∑ i : Fin n, ((x i).2 : ℝ) * Real.log (δ₀ + β₀ * (1 - (Real.exp (-γ₀)) ^ (x i).1)) -
      ∑ i : Fin n, ((x i).2 : ℝ) * Real.log (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hsupp₀ i with h0 | hz <;> rcases hsupp i with h1 | hz1
    · rw [expCondRate_apply, ← exp_neg_mul_nat_eq] at h0 h1
      rw [Real.log_div h0.ne' h1.ne']; ring
    · simp [hz1]
    · simp [hz]
    · simp [hz]
  rw [hlog_div]; ring

/-- General log-likelihood ratio identity when `α* = α` (`main.tex:549`). -/
theorem expLogLikelihood_sub_eq {n : ℕ} {x : Fin n → ℕ × ℕ} {α β₀ γ₀ δ₀ β γ δ : ℝ}
    (hα : 0 < α) (hrate₀ : ∀ i : Fin n, 0 < expCondRate β₀ γ₀ δ₀ (x i).1)
    (hrate : ∀ i : Fin n, 0 < expCondRate β γ δ (x i).1) :
    Real.log (expLikelihood n x α β₀ γ₀ δ₀ / expLikelihood n x α β γ δ) =
      -(n : ℝ) * (β₀ + δ₀ - β - δ) +
        (β₀ * ∑ i : Fin n, (Real.exp (-γ₀)) ^ (x i).1 -
          β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1) +
        ∑ i : Fin n, ((x i).2 : ℝ) *
          Real.log ((δ₀ + β₀ * (1 - (Real.exp (-γ₀)) ^ (x i).1)) /
            (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1))) :=
  expLogLikelihood_sub_eq_of_supp hα (fun i ↦ Or.inl (hrate₀ i)) (fun i ↦ Or.inl (hrate i))

/-- **LRT 2.5.1** (`main.tex:545`): likelihood ratio for testing `β = ±1` (`s = sign(β)`). -/
theorem expLikelihood_lrt_caseI {n : ℕ} {x : Fin n → ℕ × ℕ} {α s γ₀ δ₀ β γ δ : ℝ}
    (hα : 0 < α) (hrate : ∀ i : Fin n, 0 < expCondRate β γ δ (x i).1) :
    expLikelihood n x α s γ₀ δ₀ / expLikelihood n x α β γ δ =
      Real.exp (-(n : ℝ) * (s + δ₀ - β - δ)) *
        Real.exp (s * ∑ i : Fin n, (Real.exp (-γ₀)) ^ (x i).1 -
          β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1) *
        ∏ i : Fin n, ((δ₀ + s * (1 - (Real.exp (-γ₀)) ^ (x i).1)) /
          (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1))) ^ (x i).2 :=
  expLikelihood_div_eq hα hrate

/-- **LRT 2.5.1** (`main.tex:549`): log-likelihood ratio for testing `β = ±1`. -/
theorem log_expLikelihood_lrt_caseI {n : ℕ} {x : Fin n → ℕ × ℕ} {α s γ₀ δ₀ β γ δ : ℝ}
    (hα : 0 < α) (hrate₀ : ∀ i : Fin n, 0 < expCondRate s γ₀ δ₀ (x i).1)
    (hrate : ∀ i : Fin n, 0 < expCondRate β γ δ (x i).1) :
    Real.log (expLikelihood n x α s γ₀ δ₀ / expLikelihood n x α β γ δ) =
      -(n : ℝ) * (s + δ₀ - β - δ) +
        (s * ∑ i : Fin n, (Real.exp (-γ₀)) ^ (x i).1 -
          β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1) +
        ∑ i : Fin n, ((x i).2 : ℝ) *
          Real.log ((δ₀ + s * (1 - (Real.exp (-γ₀)) ^ (x i).1)) /
            (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1))) :=
  expLogLikelihood_sub_eq hα hrate₀ hrate

private lemma exp_neg_one_eq_inv : Real.exp (-1 : ℝ) = 1 / Real.exp 1 := by
  rw [Real.exp_neg, one_div]

/-- **LRT 2.5.2** (`main.tex:566`): log-likelihood ratio for testing `γ = 1`. -/
theorem log_expLikelihood_lrt_caseII {n : ℕ} {x : Fin n → ℕ × ℕ} {α β₀ δ₀ β γ δ : ℝ}
    (hα : 0 < α) (hrate₀ : ∀ i : Fin n, 0 < expCondRate β₀ 1 δ₀ (x i).1)
    (hrate : ∀ i : Fin n, 0 < expCondRate β γ δ (x i).1) :
    Real.log (expLikelihood n x α β₀ 1 δ₀ / expLikelihood n x α β γ δ) =
      -(n : ℝ) * (β₀ + δ₀ - β - δ) +
        (β₀ * ∑ i : Fin n, (1 / Real.exp 1) ^ (x i).1 -
          β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1) +
        ∑ i : Fin n, ((x i).2 : ℝ) *
          Real.log ((δ₀ + β₀ * (1 - (1 / Real.exp 1) ^ (x i).1)) /
            (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1))) := by
  simpa only [exp_neg_one_eq_inv] using expLogLikelihood_sub_eq (γ₀ := 1) hα hrate₀ hrate

/-- Erratum (`main.tex:571, 605`): in no-intercept LRT null spaces (`δ₀ = 0`), any `β₀ < 0`
violates `Θ₀ ⊆ Θ` (`IsExpParams α β₀ γ₀ 0`). -/
theorem not_isExpParams_lrt_caseIII_of_beta_neg {α β₀ γ₀ : ℝ} (hβ : β₀ < 0) :
    ¬ IsExpParams α β₀ γ₀ 0 := fun h ↦ by
  have hle := ((isExpParams_iff _ _ _ _).mp h).2.2.2.1; linarith

/-- Erratum (`main.tex:571, 605`): for `δ₀ = 0`, `β₀ < 0`, and `0 < γ₀`, the conditional rate is
strictly negative at every `x₁ ≥ 1`, rendering positive-rate LRT hypotheses unsatisfiable. -/
theorem expCondRate_zero_delta_neg_of_beta_neg {β₀ γ₀ : ℝ} {x₁ : ℕ}
    (hβ : β₀ < 0) (hγ : 0 < γ₀) (hx : 0 < x₁) :
    expCondRate β₀ γ₀ 0 x₁ < 0 := by
  rw [expCondRate_apply, zero_add]
  have h1 : 0 < 1 - Real.exp (-(γ₀ * (x₁ : ℝ))) := by
    have : (0 : ℝ) < (x₁ : ℝ) := Nat.cast_pos.mpr hx
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  exact mul_neg_of_neg_of_pos hβ h1

/-- Concrete LRT 2.5.3/2.5.5 null-space disproof (`main.tex:571, 605`): at `(α, β₀, γ₀) =
(1, -1, 1)` and `x₁ = 1`, `¬ IsExpParams 1 (-1) 1 0` and `expCondRate (-1) 1 0 1 < 0`. -/
theorem expLikelihood_lrt_caseIII_inadmissible_witness :
    ¬ IsExpParams 1 (-1) 1 0 ∧ expCondRate (-1) 1 0 1 < 0 :=
  ⟨not_isExpParams_lrt_caseIII_of_beta_neg (by norm_num),
    expCondRate_zero_delta_neg_of_beta_neg (by norm_num) one_pos Nat.one_pos⟩

private lemma expCondRate_zero_delta_pos_of_supp {n : ℕ} {x : Fin n → ℕ × ℕ} {β₀ γ₀ : ℝ}
    (hβ₀ : 0 < β₀) (hγ₀ : 0 < γ₀) (hsupp₀ : ∀ i : Fin n, 0 < (x i).1 ∨ (x i).2 = 0) :
    ∀ i : Fin n, 0 < expCondRate β₀ γ₀ 0 (x i).1 ∨ (x i).2 = 0 := by
  intro i; rcases hsupp₀ i with hx | hz
  · left; rw [expCondRate_apply, zero_add]
    have hx' : (0 : ℝ) < ((x i).1 : ℝ) := Nat.cast_pos.mpr hx
    exact mul_pos hβ₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
  · exact Or.inr hz

/-- **LRT 2.5.3 repaired (`main.tex:571, 583`)**: log-likelihood ratio for testing `δ = 0` under
the repaired admissible null space (`0 < β₀`, `0 < γ₀`) and `H₀`-support condition
`0 < (x i).1 ∨ (x i).2 = 0` (admitting `(0, 0)` observations). -/
theorem log_expLikelihood_lrt_caseIII {n : ℕ} {x : Fin n → ℕ × ℕ} {α β₀ γ₀ β γ δ : ℝ}
    (hα : 0 < α) (hβ₀ : 0 < β₀) (hγ₀ : 0 < γ₀)
    (hsupp₀ : ∀ i : Fin n, 0 < (x i).1 ∨ (x i).2 = 0)
    (hsupp : ∀ i : Fin n, 0 < expCondRate β γ δ (x i).1 ∨ (x i).2 = 0) :
    Real.log (expLikelihood n x α β₀ γ₀ 0 / expLikelihood n x α β γ δ) =
      -(n : ℝ) * (β₀ - β - δ) +
        (β₀ * ∑ i : Fin n, (Real.exp (-γ₀)) ^ (x i).1 -
          β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1) +
        ∑ i : Fin n, ((x i).2 : ℝ) *
          Real.log ((β₀ * (1 - (Real.exp (-γ₀)) ^ (x i).1)) /
            (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1))) := by
  simpa only [add_zero, zero_add] using
    expLogLikelihood_sub_eq_of_supp (δ₀ := 0) hα
      (expCondRate_zero_delta_pos_of_supp hβ₀ hγ₀ hsupp₀) hsupp

/-- **LRT 2.5.4** (`main.tex:600`): log-likelihood ratio for testing `β = ±1` and `γ = 1`. -/
theorem log_expLikelihood_lrt_caseIV {n : ℕ} {x : Fin n → ℕ × ℕ} {α s δ₀ β γ δ : ℝ}
    (hα : 0 < α) (hrate₀ : ∀ i : Fin n, 0 < expCondRate s 1 δ₀ (x i).1)
    (hrate : ∀ i : Fin n, 0 < expCondRate β γ δ (x i).1) :
    Real.log (expLikelihood n x α s 1 δ₀ / expLikelihood n x α β γ δ) =
      -(n : ℝ) * (s + δ₀ - β - δ) +
        (s * ∑ i : Fin n, (1 / Real.exp 1) ^ (x i).1 -
          β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1) +
        ∑ i : Fin n, ((x i).2 : ℝ) *
          Real.log ((δ₀ + s * (1 - (1 / Real.exp 1) ^ (x i).1)) /
            (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1))) := by
  simpa only [exp_neg_one_eq_inv] using
    expLogLikelihood_sub_eq (β₀ := s) (γ₀ := 1) hα hrate₀ hrate

/-- **LRT 2.5.5 repaired (`main.tex:605, 617`)**: log-likelihood ratio for testing `δ = 0` and
`γ = 1` under the repaired admissible null space (`0 < β₀`) and `H₀`-support condition
`0 < (x i).1 ∨ (x i).2 = 0` (admitting `(0, 0)` observations). -/
theorem log_expLikelihood_lrt_caseV {n : ℕ} {x : Fin n → ℕ × ℕ} {α β₀ β γ δ : ℝ}
    (hα : 0 < α) (hβ₀ : 0 < β₀) (hsupp₀ : ∀ i : Fin n, 0 < (x i).1 ∨ (x i).2 = 0)
    (hsupp : ∀ i : Fin n, 0 < expCondRate β γ δ (x i).1 ∨ (x i).2 = 0) :
    Real.log (expLikelihood n x α β₀ 1 0 / expLikelihood n x α β γ δ) =
      -(n : ℝ) * (β₀ - β - δ) +
        (β₀ * ∑ i : Fin n, (1 / Real.exp 1) ^ (x i).1 -
          β * ∑ i : Fin n, (Real.exp (-γ)) ^ (x i).1) +
        ∑ i : Fin n, ((x i).2 : ℝ) *
          Real.log ((β₀ * (1 - (1 / Real.exp 1) ^ (x i).1)) /
            (δ + β * (1 - (Real.exp (-γ)) ^ (x i).1))) := by
  simpa only [exp_neg_one_eq_inv, add_zero, zero_add] using
    expLogLikelihood_sub_eq_of_supp (γ₀ := 1) (δ₀ := 0) hα
      (expCondRate_zero_delta_pos_of_supp hβ₀ one_pos hsupp₀) hsupp

/-- Non-vacuity witness for repaired Exponential Case III/V LRTs on a sample containing `(0, 0)`. -/
theorem expLikelihood_lrt_caseIII_nonvacuity_witness :
    let x : Fin 2 → ℕ × ℕ := ![(0, 0), (1, 1)]
    IsExpCaseV 1 1 1 0 ∧ IsExpParams 1 1 1 1 ∧
      (∀ i : Fin 2, 0 < (x i).1 ∨ (x i).2 = 0) ∧
      (∀ i : Fin 2, 0 < expCondRate 1 1 1 (x i).1 ∨ (x i).2 = 0) ∧
      0 < expLikelihood 2 x 1 1 1 0 := by
  intro x
  have hV : IsExpCaseV 1 1 1 0 := by rw [isExpCaseV_iff]; norm_num
  have hP : IsExpParams 1 1 1 1 := by rw [isExpParams_iff]; norm_num
  have hs₀ : ∀ i : Fin 2, 0 < (x i).1 ∨ (x i).2 = 0 := fun i ↦ by
    fin_cases i <;> simp [x]
  have hs₁ : ∀ i : Fin 2, 0 < expCondRate 1 1 1 (x i).1 ∨ (x i).2 = 0 := fun i ↦ by
    fin_cases i
    · left; simp [x]
    · left; exact hP.expCondRate_pos Nat.one_pos
  exact ⟨hV, hP, hs₀, hs₁,
    expLikelihood_pos_of_supp one_pos (expCondRate_zero_delta_pos_of_supp one_pos one_pos hs₀)⟩

end Papers.arxiv_2511_14741
