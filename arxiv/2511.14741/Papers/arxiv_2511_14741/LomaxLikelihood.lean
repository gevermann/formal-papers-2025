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

public import Papers.arxiv_2511_14741.LomaxModel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Lomax Pseudo-Poisson Maximum Likelihood Estimation and Likelihood Ratio Tests

Formalization of Sections 3.5–3.6 (joint likelihood, log-likelihood, global MLE optimality in
`α' = M₁`, and all six generalized likelihood ratio tests) of Jared N. Lakhani, "Pseudo-Poisson
Distributions with Nonlinear Conditional Rates" (arXiv:2511.14741). Formalized under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2511_14741

open Filter
open scoped Nat

/-! ### Section 3.5: Maximum likelihood estimation (`main.tex:971-984`) -/

/-- Joint likelihood `L(α', β', γ', δ', η')` (`main.tex:974`). -/
noncomputable def lomaxLikelihood (n : ℕ) (x : Fin n → ℕ × ℕ) (α' β' γ' δ' η' : ℝ) : ℝ :=
  ∏ i : Fin n, (Real.exp (-α') * α' ^ (x i).1 / ((x i).1 ! : ℝ)) *
    (Real.exp (-(δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η'))) *
      (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) ^ (x i).2 / ((x i).2 ! : ℝ))

/-- Unapplied definitional equality for `lomaxLikelihood`. -/
theorem lomaxLikelihood_def :
    lomaxLikelihood = fun (n : ℕ) (x : Fin n → ℕ × ℕ) (α' β' γ' δ' η' : ℝ) ↦
      ∏ i : Fin n, (Real.exp (-α') * α' ^ (x i).1 / ((x i).1 ! : ℝ)) *
        (Real.exp (-(δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η'))) *
          (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) ^ (x i).2 /
            ((x i).2 ! : ℝ)) := by
  rfl

/-- Definitional simplification for `lomaxLikelihood`. -/
@[simp] theorem lomaxLikelihood_apply (n : ℕ) (x : Fin n → ℕ × ℕ) (α' β' γ' δ' η' : ℝ) :
    lomaxLikelihood n x α' β' γ' δ' η' =
      ∏ i : Fin n, (Real.exp (-α') * α' ^ (x i).1 / ((x i).1 ! : ℝ)) *
        (Real.exp (-(δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η'))) *
          (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) ^ (x i).2 /
            ((x i).2 ! : ℝ)) := by
  rfl

/-- Joint log-likelihood `l(α', β', γ', δ', η')` (`eq: log lik lomax`, `main.tex:979-982`). -/
noncomputable def lomaxLogLikelihood (n : ℕ) (x : Fin n → ℕ × ℕ) (α' β' γ' δ' η' : ℝ) : ℝ :=
  -(n : ℝ) * (α' + β' + δ') + Real.log α' * (∑ i : Fin n, ((x i).1 : ℝ)) +
    β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η' +
    ∑ i : Fin n, ((x i).2 : ℝ) * Real.log (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) -
    Real.log (∏ i : Fin n, (((x i).1 ! : ℝ) * ((x i).2 ! : ℝ)))

/-- Unapplied definitional equality for `lomaxLogLikelihood`. -/
theorem lomaxLogLikelihood_def :
    lomaxLogLikelihood = fun (n : ℕ) (x : Fin n → ℕ × ℕ) (α' β' γ' δ' η' : ℝ) ↦
      -(n : ℝ) * (α' + β' + δ') + Real.log α' * (∑ i : Fin n, ((x i).1 : ℝ)) +
        β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η' +
        ∑ i : Fin n, ((x i).2 : ℝ) *
          Real.log (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) -
        Real.log (∏ i : Fin n, (((x i).1 ! : ℝ) * ((x i).2 ! : ℝ))) := by
  rfl

/-- Definitional simplification for `lomaxLogLikelihood`. -/
@[simp] theorem lomaxLogLikelihood_apply (n : ℕ) (x : Fin n → ℕ × ℕ) (α' β' γ' δ' η' : ℝ) :
    lomaxLogLikelihood n x α' β' γ' δ' η' = -(n : ℝ) * (α' + β' + δ') +
      Real.log α' * (∑ i : Fin n, ((x i).1 : ℝ)) +
      β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η' +
      ∑ i : Fin n, ((x i).2 : ℝ) *
        Real.log (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) -
      Real.log (∏ i : Fin n, (((x i).1 ! : ℝ) * ((x i).2 ! : ℝ))) := by
  rfl

private lemma lomax_factorial_prod_pos (n : ℕ) (x : Fin n → ℕ × ℕ) :
    0 < ∏ i : Fin n, (((x i).1 ! : ℝ) * ((x i).2 ! : ℝ)) :=
  Finset.prod_pos fun _ _ ↦ mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- Equivalence of `lomaxLikelihood` with product of singleton probabilities (`main.tex:974`). -/
theorem lomaxLikelihood_eq_prod_measure_real {n : ℕ} {x : Fin n → ℕ × ℕ} {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') :
    lomaxLikelihood n x α' β' γ' δ' η' =
      ∏ i : Fin n, (lomaxMeasure α' β' γ' δ' η').real {x i} := by
  rw [lomaxLikelihood_apply]
  exact Finset.prod_congr rfl fun i _ ↦ (lomaxMeasure_real_singleton hp (x i).1 (x i).2).symm

/-- Condensed likelihood formula (`main.tex:975`). -/
theorem lomaxLikelihood_eq_condensed (n : ℕ) (x : Fin n → ℕ × ℕ) (α' β' γ' δ' η' : ℝ) :
    lomaxLikelihood n x α' β' γ' δ' η' =
      (Real.exp (-(n : ℝ) * (α' + β' + δ')) * α' ^ (∑ i : Fin n, (x i).1) *
        Real.exp (β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η') *
        ∏ i : Fin n, (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) ^ (x i).2) /
        ∏ i : Fin n, (((x i).1 ! : ℝ) * ((x i).2 ! : ℝ)) := by
  rw [lomaxLikelihood_apply]
  simp_rw [div_mul_div_comm]
  rw [Finset.prod_div_distrib]; congr 1; simp_rw [mul_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.prod_pow_eq_pow_sum, ← Real.exp_sum]
  have hsum : ∑ i : Fin n, -(δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) =
      -(n : ℝ) * (β' + δ') + β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η' := by
    simp only [neg_add_rev, neg_sub, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hexp : Real.exp ((n : ℝ) * -α') * Real.exp (-(n : ℝ) * (β' + δ') +
      β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η') =
      Real.exp (-(n : ℝ) * (α' + β' + δ')) *
        Real.exp (β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η') := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hsum]
  linear_combination (α' ^ ∑ i : Fin n, (x i).1) *
    (∏ i : Fin n, (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) ^ (x i).2) * hexp

/-- Strict positivity of `lomaxLikelihood` when `0 < α'` and at every observation either
`0 < lomaxCondRate β' γ' δ' η' (x i).1` or `(x i).2 = 0` (covering `(0, 0)` when `δ' = 0`). -/
theorem lomaxLikelihood_pos_of_supp {n : ℕ} {x : Fin n → ℕ × ℕ} {α' β' γ' δ' η' : ℝ}
    (hα : 0 < α')
    (hsupp : ∀ i : Fin n, 0 < lomaxCondRate β' γ' δ' η' (x i).1 ∨ (x i).2 = 0) :
    0 < lomaxLikelihood n x α' β' γ' δ' η' := by
  rw [lomaxLikelihood_eq_condensed]
  have hprod :
      0 < ∏ i : Fin n, (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) ^ (x i).2 := by
    refine Finset.prod_pos fun i _ ↦ ?_
    rcases hsupp i with hi | hz
    · rw [lomaxCondRate_apply] at hi; exact pow_pos hi _
    · simp [hz]
  exact div_pos (mul_pos (mul_pos (mul_pos (Real.exp_pos _) (pow_pos hα _))
    (Real.exp_pos _)) hprod) (lomax_factorial_prod_pos n x)

/-- Strict positivity of `lomaxLikelihood` when `0 < α'` and conditional rates are positive. -/
theorem lomaxLikelihood_pos {n : ℕ} {x : Fin n → ℕ × ℕ} {α' β' γ' δ' η' : ℝ} (hα : 0 < α')
    (hrate : ∀ i : Fin n, 0 < lomaxCondRate β' γ' δ' η' (x i).1) :
    0 < lomaxLikelihood n x α' β' γ' δ' η' :=
  lomaxLikelihood_pos_of_supp hα fun i ↦ Or.inl (hrate i)

/-- Log-likelihood identity `lomaxLogLikelihood = Real.log ∘ lomaxLikelihood` under the
`H₀`-support guard `0 < lomaxCondRate β' γ' δ' η' (x i).1 ∨ (x i).2 = 0` (`eq: log lik lomax`). -/
theorem lomaxLogLikelihood_eq_log_lomaxLikelihood_of_supp {n : ℕ} {x : Fin n → ℕ × ℕ}
    {α' β' γ' δ' η' : ℝ} (hα : 0 < α')
    (hsupp : ∀ i : Fin n, 0 < lomaxCondRate β' γ' δ' η' (x i).1 ∨ (x i).2 = 0) :
    lomaxLogLikelihood n x α' β' γ' δ' η' = Real.log (lomaxLikelihood n x α' β' γ' δ' η') := by
  rw [lomaxLikelihood_eq_condensed]
  have hf_ne :
      ∀ i : Fin n, (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) ^ (x i).2 ≠ 0 := by
    intro i; rcases hsupp i with hi | hz
    · rw [lomaxCondRate_apply] at hi; exact (pow_pos hi _).ne'
    · simp [hz]
  have hp1 : ∏ i : Fin n, (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) ^ (x i).2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf_ne i
  have hlog_p :
      ∑ i : Fin n,
          Real.log ((δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) ^ (x i).2) =
      ∑ i : Fin n,
          ((x i).2 : ℝ) * Real.log (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hsupp i with hi | hz
    · rw [Real.log_pow]
    · simp [hz]
  rw [Real.log_div (mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _)
      (pow_pos hα _).ne') (Real.exp_ne_zero _)) hp1) (lomax_factorial_prod_pos n x).ne',
    Real.log_mul (mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (pow_pos hα _).ne')
      (Real.exp_ne_zero _)) hp1,
    Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) (pow_pos hα _).ne') (Real.exp_ne_zero _),
    Real.log_mul (Real.exp_ne_zero _) (pow_pos hα _).ne',
    Real.log_exp, Real.log_exp, Real.log_pow,
    Real.log_prod fun i _ ↦ hf_ne i, hlog_p, lomaxLogLikelihood_apply, Nat.cast_sum]
  ring

/-- Log-likelihood identity `lomaxLogLikelihood = Real.log ∘ lomaxLikelihood`
(`eq: log lik lomax`, `main.tex:979-982`). -/
theorem lomaxLogLikelihood_eq_log_lomaxLikelihood {n : ℕ} {x : Fin n → ℕ × ℕ}
    {α' β' γ' δ' η' : ℝ} (hα : 0 < α')
    (hrate : ∀ i : Fin n, 0 < lomaxCondRate β' γ' δ' η' (x i).1) :
    lomaxLogLikelihood n x α' β' γ' δ' η' = Real.log (lomaxLikelihood n x α' β' γ' δ' η') :=
  lomaxLogLikelihood_eq_log_lomaxLikelihood_of_supp hα fun i ↦ Or.inl (hrate i)

/-- Equivalence of `lomaxLogLikelihood` with `∑ i, Real.log ((lomaxMeasure ...).real {x i})`. -/
theorem lomaxLogLikelihood_eq_sum_log_measure_real {n : ℕ} {x : Fin n → ℕ × ℕ}
    {α' β' γ' δ' η' : ℝ} (hp : IsLomaxParams α' β' γ' δ' η')
    (hrate : ∀ i : Fin n, 0 < lomaxCondRate β' γ' δ' η' (x i).1) :
    lomaxLogLikelihood n x α' β' γ' δ' η' =
      ∑ i : Fin n, Real.log ((lomaxMeasure α' β' γ' δ' η').real {x i}) := by
  have hα : 0 < α' := ((isLomaxParams_iff _ _ _ _ _).mp hp).1
  rw [lomaxLogLikelihood_eq_log_lomaxLikelihood hα hrate, lomaxLikelihood_eq_prod_measure_real hp]
  refine Real.log_prod fun i _ ↦ ?_; rw [lomaxMeasure_real_singleton hp]
  have hi := hrate i; rw [lomaxCondRate_apply] at hi
  exact (mul_pos (div_pos (mul_pos (Real.exp_pos _) (pow_pos hα _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (div_pos (mul_pos (Real.exp_pos _) (pow_pos hi _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _)))).ne'

/-- Exact `α'`-derivative of `lomaxLogLikelihood` away from `α' = 0` (`main.tex:983`). -/
theorem hasDerivAt_lomaxLogLikelihood (n : ℕ) (x : Fin n → ℕ × ℕ) {α' : ℝ} (hα : α' ≠ 0)
    (β' γ' δ' η' : ℝ) :
    HasDerivAt (fun a ↦ lomaxLogLikelihood n x a β' γ' δ' η')
      ((∑ i : Fin n, ((x i).1 : ℝ)) / α' - (n : ℝ)) α' := by
  set S : ℝ := ∑ i : Fin n, ((x i).1 : ℝ)
  set C : ℝ := -(n : ℝ) * (β' + δ') + β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η' +
    ∑ i : Fin n, ((x i).2 : ℝ) *
      Real.log (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) -
    Real.log (∏ i : Fin n, (((x i).1 ! : ℝ) * ((x i).2 ! : ℝ)))
  have h1 : HasDerivAt (fun a : ℝ ↦ -(n : ℝ) * a) (-(n : ℝ)) α' := by
    simpa using (hasDerivAt_id α').const_mul (-(n : ℝ))
  have h2 : HasDerivAt (fun a : ℝ ↦ Real.log a * S) (S / α') α' := by
    convert (Real.hasDerivAt_log hα).mul_const S using 1; ring
  refine (((h1.add h2).add (hasDerivAt_const α' C)).congr_of_eventuallyEq
    (Eventually.of_forall fun a ↦ ?_)).congr_deriv (by ring)
  simp only [Pi.add_apply, lomaxLogLikelihood_apply, S, C]; ring

/-- Unique critical point of `lomaxLogLikelihood` in `α' > 0` (`main.tex:983`): `α' = M₁`. -/
theorem hasDerivAt_lomaxLogLikelihood_eq_zero_iff {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ × ℕ)
    {α' : ℝ} (hα : α' ≠ 0) :
    (∑ i : Fin n, ((x i).1 : ℝ)) / α' - (n : ℝ) = 0 ↔ α' = sampleMeanFst n x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [sampleMeanFst_def, sub_eq_zero, div_eq_iff hα, eq_div_iff hn0]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma lomaxLogLikelihood_sub_sampleMeanFst {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ × ℕ}
    (hM1 : 0 < sampleMeanFst n x) {α' : ℝ} (hα : 0 < α') (β' γ' δ' η' : ℝ) :
    lomaxLogLikelihood n x α' β' γ' δ' η' -
        lomaxLogLikelihood n x (sampleMeanFst n x) β' γ' δ' η' =
      (n : ℝ) * sampleMeanFst n x * (Real.log (α' / sampleMeanFst n x) -
        (α' / sampleMeanFst n x - 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hS : ∑ i : Fin n, ((x i).1 : ℝ) = (n : ℝ) * sampleMeanFst n x := by
    rw [sampleMeanFst_def]; field_simp
  simp only [lomaxLogLikelihood_apply, hS, Real.log_div hα.ne' hM1.ne']; field_simp; ring

/-- Global maximization of `lomaxLogLikelihood` at `α' = M₁` (`main.tex:983`). -/
theorem lomaxLogLikelihood_le_at_sampleMeanFst {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ × ℕ}
    (hM1 : 0 < sampleMeanFst n x) {α' : ℝ} (hα : 0 < α') (β' γ' δ' η' : ℝ) :
    lomaxLogLikelihood n x α' β' γ' δ' η' ≤
      lomaxLogLikelihood n x (sampleMeanFst n x) β' γ' δ' η' := by
  rw [← sub_nonpos, lomaxLogLikelihood_sub_sampleMeanFst hn hM1 hα]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (Nat.cast_pos.mpr hn) hM1).le
    (sub_nonpos.mpr (Real.log_le_sub_one_of_pos (div_pos hα hM1)))

/-- Strict global maximization of `lomaxLogLikelihood` at `α' = M₁` (`main.tex:983`). -/
theorem lomaxLogLikelihood_lt_at_sampleMeanFst {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ × ℕ}
    (hM1 : 0 < sampleMeanFst n x) {α' : ℝ} (hα : 0 < α') (hne : α' ≠ sampleMeanFst n x)
    (β' γ' δ' η' : ℝ) :
    lomaxLogLikelihood n x α' β' γ' δ' η' <
      lomaxLogLikelihood n x (sampleMeanFst n x) β' γ' δ' η' := by
  rw [← sub_neg, lomaxLogLikelihood_sub_sampleMeanFst hn hM1 hα]
  have hne1 : α' / sampleMeanFst n x ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hM1.ne').mp h)
  exact mul_neg_of_pos_of_neg (mul_pos (Nat.cast_pos.mpr hn) hM1)
    (sub_neg.mpr (Real.log_lt_sub_one_of_pos (div_pos hα hM1) hne1))

/-- Global maximization of `lomaxLikelihood` at `α' = M₁` (`main.tex:983`). -/
theorem lomaxLikelihood_le_at_sampleMeanFst {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ × ℕ}
    (hM1 : 0 < sampleMeanFst n x) {α' : ℝ} (hα : 0 < α') {β' γ' δ' η' : ℝ}
    (hrate : ∀ i : Fin n, 0 < lomaxCondRate β' γ' δ' η' (x i).1) :
    lomaxLikelihood n x α' β' γ' δ' η' ≤
      lomaxLikelihood n x (sampleMeanFst n x) β' γ' δ' η' := by
  rw [← Real.log_le_log_iff (lomaxLikelihood_pos hα hrate) (lomaxLikelihood_pos hM1 hrate),
    ← lomaxLogLikelihood_eq_log_lomaxLikelihood hα hrate,
    ← lomaxLogLikelihood_eq_log_lomaxLikelihood hM1 hrate]
  exact lomaxLogLikelihood_le_at_sampleMeanFst hn hM1 hα β' γ' δ' η'

/-- Strict global maximization of `lomaxLikelihood` at `α' = M₁` (`main.tex:983`). -/
theorem lomaxLikelihood_lt_at_sampleMeanFst {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ × ℕ}
    (hM1 : 0 < sampleMeanFst n x) {α' : ℝ} (hα : 0 < α') (hne : α' ≠ sampleMeanFst n x)
    {β' γ' δ' η' : ℝ} (hrate : ∀ i : Fin n, 0 < lomaxCondRate β' γ' δ' η' (x i).1) :
    lomaxLikelihood n x α' β' γ' δ' η' <
      lomaxLikelihood n x (sampleMeanFst n x) β' γ' δ' η' := by
  rw [← Real.log_lt_log_iff (lomaxLikelihood_pos hα hrate) (lomaxLikelihood_pos hM1 hrate),
    ← lomaxLogLikelihood_eq_log_lomaxLikelihood hα hrate,
    ← lomaxLogLikelihood_eq_log_lomaxLikelihood hM1 hrate]
  exact lomaxLogLikelihood_lt_at_sampleMeanFst hn hM1 hα hne β' γ' δ' η'

/-! ### Section 3.6: Generalized likelihood ratio tests (`main.tex:986-1061`) -/

/-- General Lomax likelihood ratio algebraic identity when `(α')* = α'` (`main.tex:997-1003`). -/
theorem lomaxLikelihood_div_eq {n : ℕ} {x : Fin n → ℕ × ℕ} {α' β₀ γ₀ δ₀ η₀ β' γ' δ' η' : ℝ}
    (hα : 0 < α') (hrate : ∀ i : Fin n, 0 < lomaxCondRate β' γ' δ' η' (x i).1) :
    lomaxLikelihood n x α' β₀ γ₀ δ₀ η₀ / lomaxLikelihood n x α' β' γ' δ' η' =
      Real.exp (-(n : ℝ) * (β₀ + δ₀ - β' - δ')) *
        Real.exp (β₀ * ∑ i : Fin n, (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀ -
          β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η') *
        ∏ i : Fin n, ((δ₀ + β₀ * (1 - (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀)) /
          (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η'))) ^ (x i).2 := by
  rw [lomaxLikelihood_eq_condensed, lomaxLikelihood_eq_condensed]
  have hfac := (lomax_factorial_prod_pos n x).ne'
  have hαp := (pow_pos hα (∑ i : Fin n, (x i).1)).ne'
  have hp_ne :
      (∏ i : Fin n, (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) ^ (x i).2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (by
      have hi := hrate i; rw [lomaxCondRate_apply] at hi; exact hi.ne')
  have he1 : Real.exp (-(n : ℝ) * (α' + β₀ + δ₀)) / Real.exp (-(n : ℝ) * (α' + β' + δ')) =
      Real.exp (-(n : ℝ) * (β₀ + δ₀ - β' - δ')) := by rw [← Real.exp_sub]; congr 1; ring
  have he2 : Real.exp (β₀ * ∑ i : Fin n, (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀) /
      Real.exp (β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η') =
      Real.exp (β₀ * ∑ i : Fin n, (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀ -
        β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η') := (Real.exp_sub _ _).symm
  have hp : (∏ i : Fin n, (δ₀ + β₀ * (1 - (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀)) ^ (x i).2) /
      (∏ i : Fin n, (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) ^ (x i).2) =
      ∏ i : Fin n, ((δ₀ + β₀ * (1 - (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀)) /
        (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η'))) ^ (x i).2 := by
    rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun i _ ↦ (div_pow _ _ _).symm
  rw [← he1, ← he2, ← hp]; field_simp

/-- General Lomax log-likelihood ratio identity under the support guard (`main.tex:1005-1010`). -/
theorem lomaxLogLikelihood_sub_eq_of_supp {n : ℕ} {x : Fin n → ℕ × ℕ}
    {α' β₀ γ₀ δ₀ η₀ β' γ' δ' η' : ℝ} (hα : 0 < α')
    (hsupp₀ : ∀ i : Fin n, 0 < lomaxCondRate β₀ γ₀ δ₀ η₀ (x i).1 ∨ (x i).2 = 0)
    (hsupp : ∀ i : Fin n, 0 < lomaxCondRate β' γ' δ' η' (x i).1 ∨ (x i).2 = 0) :
    Real.log (lomaxLikelihood n x α' β₀ γ₀ δ₀ η₀ / lomaxLikelihood n x α' β' γ' δ' η') =
      -(n : ℝ) * (β₀ + δ₀ - β' - δ') +
        (β₀ * ∑ i : Fin n, (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀ -
          β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η') +
        ∑ i : Fin n, ((x i).2 : ℝ) *
          Real.log ((δ₀ + β₀ * (1 - (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀)) /
            (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η'))) := by
  rw [Real.log_div (lomaxLikelihood_pos_of_supp hα hsupp₀).ne'
      (lomaxLikelihood_pos_of_supp hα hsupp).ne',
    ← lomaxLogLikelihood_eq_log_lomaxLikelihood_of_supp hα hsupp₀,
    ← lomaxLogLikelihood_eq_log_lomaxLikelihood_of_supp hα hsupp]
  simp only [lomaxLogLikelihood_apply]
  have hlog_div : ∑ i : Fin n, ((x i).2 : ℝ) *
      Real.log ((δ₀ + β₀ * (1 - (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀)) /
        (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η'))) =
      ∑ i : Fin n, ((x i).2 : ℝ) *
        Real.log (δ₀ + β₀ * (1 - (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀)) -
      ∑ i : Fin n, ((x i).2 : ℝ) *
        Real.log (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η')) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hsupp₀ i with h0 | hz <;> rcases hsupp i with h1 | hz1
    · rw [lomaxCondRate_apply] at h0 h1; rw [Real.log_div h0.ne' h1.ne']; ring
    · simp [hz1]
    · simp [hz]
    · simp [hz]
  rw [hlog_div]; ring

/-- General Lomax log-likelihood ratio identity when `(α')* = α'` (`main.tex:1005-1010`). -/
theorem lomaxLogLikelihood_sub_eq {n : ℕ} {x : Fin n → ℕ × ℕ}
    {α' β₀ γ₀ δ₀ η₀ β' γ' δ' η' : ℝ} (hα : 0 < α')
    (hrate₀ : ∀ i : Fin n, 0 < lomaxCondRate β₀ γ₀ δ₀ η₀ (x i).1)
    (hrate : ∀ i : Fin n, 0 < lomaxCondRate β' γ' δ' η' (x i).1) :
    Real.log (lomaxLikelihood n x α' β₀ γ₀ δ₀ η₀ / lomaxLikelihood n x α' β' γ' δ' η') =
      -(n : ℝ) * (β₀ + δ₀ - β' - δ') +
        (β₀ * ∑ i : Fin n, (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀ -
          β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η') +
        ∑ i : Fin n, ((x i).2 : ℝ) *
          Real.log ((δ₀ + β₀ * (1 - (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀)) /
            (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η'))) :=
  lomaxLogLikelihood_sub_eq_of_supp hα (fun i ↦ Or.inl (hrate₀ i)) (fun i ↦ Or.inl (hrate i))

/-- **LRT 3.6.1** (`main.tex:997-1003`): likelihood ratio for testing `β' = ±1` (`s = sign(β')`). -/
theorem lomaxLikelihood_lrt_caseI {n : ℕ} {x : Fin n → ℕ × ℕ} {α' s γ₀ δ₀ η₀ β' γ' δ' η' : ℝ}
    (hα : 0 < α') (hrate : ∀ i : Fin n, 0 < lomaxCondRate β' γ' δ' η' (x i).1) :
    lomaxLikelihood n x α' s γ₀ δ₀ η₀ / lomaxLikelihood n x α' β' γ' δ' η' =
      Real.exp (-(n : ℝ) * (s + δ₀ - β' - δ')) *
        Real.exp (s * ∑ i : Fin n, (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀ -
          β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η') *
        ∏ i : Fin n, ((δ₀ + s * (1 - (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀)) /
          (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η'))) ^ (x i).2 :=
  lomaxLikelihood_div_eq hα hrate

/-- **LRT 3.6.1** (`main.tex:1005-1010`): log-likelihood ratio for testing `β' = ±1`. -/
theorem log_lomaxLikelihood_lrt_caseI {n : ℕ} {x : Fin n → ℕ × ℕ}
    {α' s γ₀ δ₀ η₀ β' γ' δ' η' : ℝ} (hα : 0 < α')
    (hrate₀ : ∀ i : Fin n, 0 < lomaxCondRate s γ₀ δ₀ η₀ (x i).1)
    (hrate : ∀ i : Fin n, 0 < lomaxCondRate β' γ' δ' η' (x i).1) :
    Real.log (lomaxLikelihood n x α' s γ₀ δ₀ η₀ / lomaxLikelihood n x α' β' γ' δ' η') =
      -(n : ℝ) * (s + δ₀ - β' - δ') +
        (s * ∑ i : Fin n, (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀ -
          β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η') +
        ∑ i : Fin n, ((x i).2 : ℝ) *
          Real.log ((δ₀ + s * (1 - (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀)) /
            (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η'))) :=
  lomaxLogLikelihood_sub_eq hα hrate₀ hrate

/-- **LRT 3.6.2** (`main.tex:1013-1021`): log-likelihood ratio for testing `γ' = 1`. -/
theorem log_lomaxLikelihood_lrt_caseII {n : ℕ} {x : Fin n → ℕ × ℕ}
    {α' β₀ δ₀ η₀ β' γ' δ' η' : ℝ} (hα : 0 < α')
    (hrate₀ : ∀ i : Fin n, 0 < lomaxCondRate β₀ 1 δ₀ η₀ (x i).1)
    (hrate : ∀ i : Fin n, 0 < lomaxCondRate β' γ' δ' η' (x i).1) :
    Real.log (lomaxLikelihood n x α' β₀ 1 δ₀ η₀ / lomaxLikelihood n x α' β' γ' δ' η') =
      -(n : ℝ) * (β₀ + δ₀ - β' - δ') +
        (β₀ * ∑ i : Fin n, (1 / (((x i).1 : ℝ) + 1)) ^ η₀ -
          β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η') +
        ∑ i : Fin n, ((x i).2 : ℝ) *
          Real.log ((δ₀ + β₀ * (1 - (1 / (((x i).1 : ℝ) + 1)) ^ η₀)) /
            (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η'))) :=
  lomaxLogLikelihood_sub_eq (γ₀ := 1) hα hrate₀ hrate

/-- Erratum (`main.tex:1024, 1044`): in Lomax no-intercept LRT null spaces (`δ₀' = 0`), any
`β₀' < 0` violates `Θ₀ ⊆ Θ` (`IsLomaxParams α' β₀ γ₀ 0 η₀`). -/
theorem not_isLomaxParams_lrt_caseIII_of_beta_neg {α' β₀ γ₀ η₀ : ℝ} (hβ : β₀ < 0) :
    ¬ IsLomaxParams α' β₀ γ₀ 0 η₀ := fun h ↦ by
  have hle := ((isLomaxParams_iff _ _ _ _ _).mp h).2.2.2.2.1; linarith

/-- Erratum (`main.tex:1024, 1044`): for `δ₀' = 0`, `β₀' < 0`, `0 < γ₀'`, and `0 < η₀'`, the Lomax
conditional rate is strictly negative at every `x₁ ≥ 1`, rendering positive-rate LRT hypotheses
unsatisfiable. -/
theorem lomaxCondRate_zero_delta_neg_of_beta_neg {β₀ γ₀ η₀ : ℝ} {x₁ : ℕ}
    (hβ : β₀ < 0) (hγ : 0 < γ₀) (hη : 0 < η₀) (hx : 0 < x₁) :
    lomaxCondRate β₀ γ₀ 0 η₀ x₁ < 0 := by
  rw [lomaxCondRate_apply, zero_add]
  have hx' : (0 : ℝ) < (x₁ : ℝ) := Nat.cast_pos.mpr hx
  have hr : (γ₀ / ((x₁ : ℝ) + γ₀)) ^ η₀ < 1 :=
    Real.rpow_lt_one (by positivity) ((div_lt_one (by linarith)).mpr (by linarith)) hη
  exact mul_neg_of_neg_of_pos hβ (sub_pos.mpr hr)

/-- Concrete LRT 3.6.3/3.6.5 null-space disproof (`main.tex:1024, 1044`): at `(α', β₀, γ₀, η₀) =
(1, -1, 1, 1)` and `x₁ = 1`, `¬ IsLomaxParams 1 (-1) 1 0 1` and `lomaxCondRate (-1) 1 0 1 1 < 0`.
-/
theorem lomaxLikelihood_lrt_caseIII_inadmissible_witness :
    ¬ IsLomaxParams 1 (-1) 1 0 1 ∧ lomaxCondRate (-1) 1 0 1 1 < 0 :=
  ⟨not_isLomaxParams_lrt_caseIII_of_beta_neg (by norm_num),
    lomaxCondRate_zero_delta_neg_of_beta_neg (by norm_num) one_pos one_pos Nat.one_pos⟩

private lemma lomaxCondRate_zero_delta_pos_of_supp {n : ℕ} {x : Fin n → ℕ × ℕ} {β₀ γ₀ η₀ : ℝ}
    (hβ₀ : 0 < β₀) (hγ₀ : 0 < γ₀) (hη₀ : 0 < η₀)
    (hsupp₀ : ∀ i : Fin n, 0 < (x i).1 ∨ (x i).2 = 0) :
    ∀ i : Fin n, 0 < lomaxCondRate β₀ γ₀ 0 η₀ (x i).1 ∨ (x i).2 = 0 := by
  intro i; rcases hsupp₀ i with hx | hz
  · left; rw [lomaxCondRate_apply, zero_add]
    have hx' : (0 : ℝ) < ((x i).1 : ℝ) := Nat.cast_pos.mpr hx
    have hr : (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀ < 1 :=
      Real.rpow_lt_one (by positivity) ((div_lt_one (by linarith)).mpr (by linarith)) hη₀
    exact mul_pos hβ₀ (sub_pos.mpr hr)
  · exact Or.inr hz

/-- **LRT 3.6.3 repaired (`main.tex:1023-1031`)**: log-likelihood ratio for testing `δ' = 0` under
the repaired admissible null space (`0 < β₀'`, `0 < γ₀'`, `0 < η₀'`) and `H₀`-support condition
`0 < (x i).1 ∨ (x i).2 = 0` (admitting `(0, 0)` observations). -/
theorem log_lomaxLikelihood_lrt_caseIII {n : ℕ} {x : Fin n → ℕ × ℕ}
    {α' β₀ γ₀ η₀ β' γ' δ' η' : ℝ} (hα : 0 < α') (hβ₀ : 0 < β₀) (hγ₀ : 0 < γ₀)
    (hη₀ : 0 < η₀) (hsupp₀ : ∀ i : Fin n, 0 < (x i).1 ∨ (x i).2 = 0)
    (hsupp : ∀ i : Fin n, 0 < lomaxCondRate β' γ' δ' η' (x i).1 ∨ (x i).2 = 0) :
    Real.log (lomaxLikelihood n x α' β₀ γ₀ 0 η₀ / lomaxLikelihood n x α' β' γ' δ' η') =
      -(n : ℝ) * (β₀ - β' - δ') +
        (β₀ * ∑ i : Fin n, (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀ -
          β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η') +
        ∑ i : Fin n, ((x i).2 : ℝ) *
          Real.log ((β₀ * (1 - (γ₀ / (((x i).1 : ℝ) + γ₀)) ^ η₀)) /
            (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η'))) := by
  simpa only [add_zero, zero_add] using
    lomaxLogLikelihood_sub_eq_of_supp (δ₀ := 0) hα
      (lomaxCondRate_zero_delta_pos_of_supp hβ₀ hγ₀ hη₀ hsupp₀) hsupp

/-- **LRT 3.6.4** (`main.tex:1033-1041`): log-likelihood ratio for testing `β' = ±1` and
`γ' = 1`. -/
theorem log_lomaxLikelihood_lrt_caseIV {n : ℕ} {x : Fin n → ℕ × ℕ}
    {α' s δ₀ η₀ β' γ' δ' η' : ℝ} (hα : 0 < α')
    (hrate₀ : ∀ i : Fin n, 0 < lomaxCondRate s 1 δ₀ η₀ (x i).1)
    (hrate : ∀ i : Fin n, 0 < lomaxCondRate β' γ' δ' η' (x i).1) :
    Real.log (lomaxLikelihood n x α' s 1 δ₀ η₀ / lomaxLikelihood n x α' β' γ' δ' η') =
      -(n : ℝ) * (s + δ₀ - β' - δ') +
        (s * ∑ i : Fin n, (1 / (((x i).1 : ℝ) + 1)) ^ η₀ -
          β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η') +
        ∑ i : Fin n, ((x i).2 : ℝ) *
          Real.log ((δ₀ + s * (1 - (1 / (((x i).1 : ℝ) + 1)) ^ η₀)) /
            (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η'))) :=
  lomaxLogLikelihood_sub_eq (β₀ := s) (γ₀ := 1) hα hrate₀ hrate

/-- **LRT 3.6.5 repaired (`main.tex:1043-1051`)**: log-likelihood ratio for testing `δ' = 0` and
`γ' = 1` under the repaired admissible null space (`0 < β₀'`, `0 < η₀'`) and `H₀`-support condition
`0 < (x i).1 ∨ (x i).2 = 0` (admitting `(0, 0)` observations). -/
theorem log_lomaxLikelihood_lrt_caseV {n : ℕ} {x : Fin n → ℕ × ℕ}
    {α' β₀ η₀ β' γ' δ' η' : ℝ} (hα : 0 < α') (hβ₀ : 0 < β₀) (hη₀ : 0 < η₀)
    (hsupp₀ : ∀ i : Fin n, 0 < (x i).1 ∨ (x i).2 = 0)
    (hsupp : ∀ i : Fin n, 0 < lomaxCondRate β' γ' δ' η' (x i).1 ∨ (x i).2 = 0) :
    Real.log (lomaxLikelihood n x α' β₀ 1 0 η₀ / lomaxLikelihood n x α' β' γ' δ' η') =
      -(n : ℝ) * (β₀ - β' - δ') +
        (β₀ * ∑ i : Fin n, (1 / (((x i).1 : ℝ) + 1)) ^ η₀ -
          β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η') +
        ∑ i : Fin n, ((x i).2 : ℝ) *
          Real.log ((β₀ * (1 - (1 / (((x i).1 : ℝ) + 1)) ^ η₀)) /
            (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η'))) := by
  simpa only [add_zero, zero_add] using
    lomaxLogLikelihood_sub_eq_of_supp (γ₀ := 1) (δ₀ := 0) hα
      (lomaxCondRate_zero_delta_pos_of_supp hβ₀ one_pos hη₀ hsupp₀) hsupp

/-- Non-vacuity witness for repaired Lomax Case III/V LRTs on a sample containing `(0, 0)`. -/
theorem lomaxLikelihood_lrt_caseIII_nonvacuity_witness :
    let x : Fin 2 → ℕ × ℕ := ![(0, 0), (1, 1)]
    IsLomaxCaseV 1 1 1 0 1 ∧ IsLomaxParams 1 1 1 1 1 ∧
      (∀ i : Fin 2, 0 < (x i).1 ∨ (x i).2 = 0) ∧
      (∀ i : Fin 2, 0 < lomaxCondRate 1 1 1 1 (x i).1 ∨ (x i).2 = 0) ∧
      0 < lomaxLikelihood 2 x 1 1 1 0 1 := by
  intro x
  have hV : IsLomaxCaseV 1 1 1 0 1 := by rw [isLomaxCaseV_iff]; norm_num
  have hP : IsLomaxParams 1 1 1 1 1 := by rw [isLomaxParams_iff]; norm_num
  have hs₀ : ∀ i : Fin 2, 0 < (x i).1 ∨ (x i).2 = 0 := fun i ↦ by
    fin_cases i <;> simp [x]
  have hs₁ : ∀ i : Fin 2, 0 < lomaxCondRate 1 1 1 1 (x i).1 ∨ (x i).2 = 0 := fun i ↦ by
    fin_cases i
    · left; simp [x]
    · left; exact lomaxCondRate_pos_of_pos hP Nat.one_pos
  exact ⟨hV, hP, hs₀, hs₁,
    lomaxLikelihood_pos_of_supp one_pos
      (lomaxCondRate_zero_delta_pos_of_supp one_pos one_pos one_pos hs₀)⟩

/-- **LRT 3.6.6** (`main.tex:1053-1061`): log-likelihood ratio for testing `η' = 1`. -/
theorem log_lomaxLikelihood_lrt_eta_one {n : ℕ} {x : Fin n → ℕ × ℕ}
    {α' β₀ γ₀ δ₀ β' γ' δ' η' : ℝ} (hα : 0 < α')
    (hrate₀ : ∀ i : Fin n, 0 < lomaxCondRate β₀ γ₀ δ₀ 1 (x i).1)
    (hrate : ∀ i : Fin n, 0 < lomaxCondRate β' γ' δ' η' (x i).1) :
    Real.log (lomaxLikelihood n x α' β₀ γ₀ δ₀ 1 / lomaxLikelihood n x α' β' γ' δ' η') =
      -(n : ℝ) * (β₀ + δ₀ - β' - δ') +
        (β₀ * ∑ i : Fin n, γ₀ / (((x i).1 : ℝ) + γ₀) -
          β' * ∑ i : Fin n, (γ' / (((x i).1 : ℝ) + γ')) ^ η') +
        ∑ i : Fin n, ((x i).2 : ℝ) *
          Real.log ((δ₀ + β₀ * (1 - γ₀ / (((x i).1 : ℝ) + γ₀))) /
            (δ' + β' * (1 - (γ' / (((x i).1 : ℝ) + γ')) ^ η'))) := by
  simpa only [Real.rpow_one] using lomaxLogLikelihood_sub_eq (η₀ := 1) hα hrate₀ hrate

end Papers.arxiv_2511_14741
