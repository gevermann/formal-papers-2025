module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Mayrink Verdun, Alex Oesterling,
   Himabindu Lakkaraju, Flavio P. Calmon, "Soft Best-of-n Sampling for Model Alignment",
   arXiv:2505.03156 (v1), https://arxiv.org/abs/2505.03156. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03156.Defs
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Upper Bounds for Soft Best-of-n Sampling

This module formalizes the exact single-sample probability characterization, Jensen lower bound,
non-asymptotic `O(1 / n)` KL divergence upper bounds, temperature inversion corollary, relative
expected-reward upper bound, and Donsker–Varadhan sub-Gaussian reward-gap bounds for Soft
Best-of-`n` sampling over a finite alphabet.

## Main declarations

* `Papers.arxiv_2505_03156.lem_p_char_eq`, `Papers.arxiv_2505_03156.lem_p_char_lb`:
  exact expectation formula and Jensen lower bound for `(softBonMeasure P r n lam).real {x}`.
* `Papers.arxiv_2505_03156.thm_KL_bound_cv`,
  `Papers.arxiv_2505_03156.toReal_klDiv_tiltedDist_softBonMeasure_le_cv`:
  general coefficient-of-variation KL upper bound.
* `Papers.arxiv_2505_03156.thm_KL_bound_sinh`,
  `Papers.arxiv_2505_03156.toReal_klDiv_tiltedDist_softBonMeasure_le_sinh`:
  bounded-reward `sinh` KL upper bound via Bhatia–Davis.
* `Papers.arxiv_2505_03156.cor_lambda_lower_bound`:
  temperature lower bound ensuring `klDiv (tiltedDist P r lam) (softBonMeasure P r n lam) ≤ ε`.
* `Papers.arxiv_2505_03156.M_tilted`, `Papers.arxiv_2505_03156.thm_relative_bound_mul`,
  `Papers.arxiv_2505_03156.thm_relative_bound`:
  `O(1 / n)` relative expected-reward convergence bound for bounded rewards `0 ≤ r ≤ 1`.
* `Papers.arxiv_2505_03156.donsker_varadhan_reward_gap_le`,
  `Papers.arxiv_2505_03156.donsker_varadhan_reward_gap_unbounded_le`,
  `Papers.arxiv_2505_03156.donsker_varadhan_reward_gap_bounded_le`,
  `Papers.arxiv_2505_03156.remark_donsker_varadhan_literal_counterexample`:
  Donsker–Varadhan sub-Gaussian reward-gap bounds and counterexample to the literal
  relative-error remark.

## Source correspondence

* `arxiv/guarantees.tex` & `appendix.tex`:
  `\label{lem:p-char}`, `\label{thm:relative_bound}`.
* `arxiv/appendix.tex:389-411`:
  Donsker–Varadhan sub-Gaussian remark (repaired bounds and literal relative-error counterexample).
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2505_03156

section Helpers

private lemma convexOn_inv_Ici {a : ℝ} (ha : 0 < a) :
    ConvexOn ℝ (Set.Ici a) (fun t : ℝ ↦ t⁻¹) := by
  refine ⟨convex_Ici a, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le ha hx
  have hy0 : 0 < y := lt_of_lt_of_le ha hy
  have ha_le : a ≤ u * x + v * y := by
    have h1 : a * (u + v) ≤ u * x + v * y := by nlinarith [mem_Ici.mp hx, mem_Ici.mp hy]
    rwa [huv, mul_one] at h1
  have hxy : 0 < u * x + v * y := lt_of_lt_of_le ha ha_le
  simp only [smul_eq_mul]
  rw [inv_le_iff_one_le_mul₀ hxy]
  have hdiff : (u * x + v * y) * (u * x⁻¹ + v * y⁻¹) - 1 =
      u * v * (x - y) ^ 2 / (x * y) := by
    calc
      (u * x + v * y) * (u * x⁻¹ + v * y⁻¹) - 1
          = (u ^ 2 + v ^ 2) + u * v * (x / y + y / x) - (u + v) ^ 2 := by
            rw [huv, one_pow]; field_simp; ring
      _ = u * v * (x - y) ^ 2 / (x * y) := by field_simp; ring
  have hnn : 0 ≤ u * v * (x - y) ^ 2 / (x * y) := by positivity
  linarith

private lemma sum_tiltedDist_real_singleton {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) (lam : ℝ) :
    ∑ x : X, (tiltedDist P r lam).real {x} = 1 := by
  have h := integral_eq_sum_measureReal (tiltedDist P r lam) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  exact h.symm

private lemma sq_sinh_half_inv_eq {lam : ℝ} (hlam : lam ≠ 0) :
    (Real.sinh (1 / (2 * lam))) ^ 2 =
      (Real.exp (1 / lam) - 1) ^ 2 / (4 * Real.exp (1 / lam)) := by
  have hneg : Real.exp (-(1 / (2 * lam))) = (Real.exp (1 / (2 * lam)))⁻¹ := Real.exp_neg _
  have hsq : Real.exp (1 / (2 * lam)) ^ 2 = Real.exp (1 / lam) := by
    rw [sq, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [Real.sinh_eq, hneg, ← hsq]
  have he : Real.exp (1 / (2 * lam)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

end Helpers

section Lemma1

/-- Exact representation of the Soft Best-of-`n` singleton probability: `P_{n,λ}(x) = P(x)
e^{r(x)/λ}` times
`E_{P^{⊗(n-1)}}[1 / ((1/n)(e^{r(x)/λ} + ∑_{i=1}^{n-1} e^{r(X_i)/λ}))]`. -/
theorem lem_p_char_eq {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ) {n : ℕ} (hn : 0 < n) (lam : ℝ)
    (x : X) :
    (softBonMeasure P r n lam).real {x} = P.real {x} * Real.exp (r x / lam) *
      ∫ xs : Fin (n - 1) → X, 1 / ((1 / (n : ℝ)) *
        (Real.exp (r x / lam) + ∑ i : Fin (n - 1), Real.exp (r (xs i) / lam)))
        ∂(Measure.pi fun _ : Fin (n - 1) ↦ P) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  subst hm
  dsimp only [Nat.succ_sub_one]
  let _ : Fintype X := Fintype.ofFinite X
  have h_lhs : (softBonMeasure P r (m + 1) lam).real {x} =
      ∑ i : Fin (m + 1), ∑ xs : Fin (m + 1) → X,
        (∏ k : Fin (m + 1), P.real {xs k}) *
          ({x} : Set X).indicator (fun _ ↦ softBonWeight r (m + 1) lam xs i) (xs i) := by
    rw [softBonMeasure_real_singleton P r hn lam x]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have h_term : ∀ i : Fin (m + 1),
      (∑ xs : Fin (m + 1) → X,
        (∏ k : Fin (m + 1), P.real {xs k}) *
          ({x} : Set X).indicator (fun _ ↦ softBonWeight r (m + 1) lam xs i) (xs i)) =
      ∑ ys : Fin m → X, (P.real {x} * ∏ j : Fin m, P.real {ys j}) *
        (Real.exp (r x / lam) /
          (Real.exp (r x / lam) + ∑ j : Fin m, Real.exp (r (ys j) / lam))) := by
    intro i
    let e : (X × (Fin m → X)) ≃ (Fin (m + 1) → X) :=
      Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ X) i
    rw [← Fintype.sum_equiv e
      (fun p : X × (Fin m → X) ↦
        (∏ k : Fin (m + 1), P.real {e p k}) *
          ({x} : Set X).indicator (fun _ ↦ softBonWeight r (m + 1) lam (e p) i) (e p i))
      _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_eq_single x (fun y _ hyx ↦ Finset.sum_eq_zero fun ys _ ↦ ?_)
      (fun hx ↦ absurd (Finset.mem_univ x) hx) |>.trans ?_
    · have hei : e (y, ys) i = y := Fin.insertNth_apply_same (α := fun _ ↦ X) i y ys
      rw [hei, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hyx), mul_zero]
    · refine Finset.sum_congr rfl fun ys _ ↦ ?_
      have hei : e (x, ys) i = x := Fin.insertNth_apply_same (α := fun _ ↦ X) i x ys
      have hes : ∀ j : Fin m, e (x, ys) (i.succAbove j) = ys j :=
        fun j ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ X) i x ys j
      rw [hei, Set.indicator_of_mem (Set.mem_singleton x),
        Fin.prod_univ_succAbove _ i, hei, softBonWeight_def, hei,
        Fin.sum_univ_succAbove _ i, hei]
      simp_rw [hes]
  have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have h_lhs' : (softBonMeasure P r (m + 1) lam).real {x} =
      ((m + 1 : ℕ) : ℝ) * ∑ ys : Fin m → X,
        (P.real {x} * ∏ j : Fin m, P.real {ys j}) *
          (Real.exp (r x / lam) /
            (Real.exp (r x / lam) + ∑ j : Fin m, Real.exp (r (ys j) / lam))) := by
    rw [h_lhs]
    simp_rw [h_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_rhs :
      P.real {x} * Real.exp (r x / lam) *
        ∫ ys : Fin m → X, 1 / ((1 / ((m + 1 : ℕ) : ℝ)) *
          (Real.exp (r x / lam) + ∑ j : Fin m, Real.exp (r (ys j) / lam)))
          ∂(Measure.pi fun _ : Fin m ↦ P) =
      ((m + 1 : ℕ) : ℝ) * ∑ ys : Fin m → X,
        (P.real {x} * ∏ j : Fin m, P.real {ys j}) *
          (Real.exp (r x / lam) /
            (Real.exp (r x / lam) + ∑ j : Fin m, Real.exp (r (ys j) / lam))) := by
    rw [integral_eq_sum_measureReal, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ys _ ↦ ?_
    have hpi : (Measure.pi fun _ : Fin m ↦ P).real {ys} = ∏ j : Fin m, P.real {ys j} := by
      rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
      rfl
    rw [hpi]
    have hD_pos : 0 < Real.exp (r x / lam) + ∑ j : Fin m, Real.exp (r (ys j) / lam) := by
      positivity
    field_simp
  exact h_lhs'.trans h_rhs.symm

/-- Jensen lower bound for the Soft Best-of-`n` singleton probability. -/
theorem lem_p_char_lb {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ) {n : ℕ} (hn : 0 < n) (lam : ℝ)
    (x : X) :
    P.real {x} * Real.exp (r x / lam) *
      ((1 / (n : ℝ)) * Real.exp (r x / lam) +
        ((n - 1 : ℝ) / n) * ∫ y, Real.exp (r y / lam) ∂P)⁻¹ ≤
      (softBonMeasure P r n lam).real {x} := by
  rw [lem_p_char_eq P r hn lam x]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
  set μ : Measure (Fin (n - 1) → X) := Measure.pi fun _ : Fin (n - 1) ↦ P
  set a : ℝ := (1 / (n : ℝ)) * Real.exp (r x / lam)
  have ha : 0 < a := by positivity
  set f : (Fin (n - 1) → X) → ℝ := fun xs ↦
    (1 / (n : ℝ)) * (Real.exp (r x / lam) + ∑ i : Fin (n - 1), Real.exp (r (xs i) / lam))
  have hf_mem : ∀ᵐ xs ∂μ, f xs ∈ Set.Ici a := by
    refine ae_of_all _ fun xs ↦ ?_
    change a ≤ f xs
    have hsum : 0 ≤ ∑ i : Fin (n - 1), Real.exp (r (xs i) / lam) :=
      Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hn_nonneg : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    simpa [a, f, mul_add] using mul_le_mul_of_nonneg_left hsum hn_nonneg
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Ici a) :=
    continuousOn_inv₀.mono fun t ht ↦ (lt_of_lt_of_le ha ht).ne'
  have hjensen := (convexOn_inv_Ici ha).map_integral_le hcont isClosed_Ici hf_mem
    Integrable.of_finite Integrable.of_finite
  have hint_f : ∫ xs, f xs ∂μ =
      (1 / (n : ℝ)) * Real.exp (r x / lam) +
        ((n - 1 : ℝ) / n) * ∫ y, Real.exp (r y / lam) ∂P := by
    have h_each : ∀ i : Fin (n - 1),
        ∫ xs : Fin (n - 1) → X, Real.exp (r (xs i) / lam) ∂μ =
          ∫ y : X, Real.exp (r y / lam) ∂P := by
      intro i
      have hmp := measurePreserving_eval (fun _ : Fin (n - 1) ↦ P) i
      calc
        ∫ xs : Fin (n - 1) → X, Real.exp (r (xs i) / lam) ∂μ
            = ∫ xs, (fun y ↦ Real.exp (r y / lam)) (Function.eval i xs) ∂μ := rfl
        _ = ∫ y, Real.exp (r y / lam) ∂Measure.map (Function.eval i) μ :=
              (integral_map (μ := μ) (φ := Function.eval i) (f := fun y ↦ Real.exp (r y / lam))
                (measurable_pi_apply i).aemeasurable
                (measurable_of_finite _).aestronglyMeasurable).symm
        _ = ∫ y : X, Real.exp (r y / lam) ∂P := by rw [hmp.map_eq]
    simp only [f]
    rw [integral_const_mul, integral_add (integrable_const _) Integrable.of_finite,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    simp_rw [h_each]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pred hn]
    ring
  rw [hint_f] at hjensen
  refine hjensen.trans_eq (integral_congr_ae (ae_of_all _ fun xs ↦ ?_))
  exact (one_div _).symm

end Lemma1

section Theorem1

/-- Coefficient-of-variation KL upper bound:
`klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)` is at most
`ENNReal.ofReal (log (1 + Var(e^{r/λ}) / (n E[e^{r/λ}]^2)))`. -/
theorem thm_KL_bound_cv {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ) {n : ℕ} (hn : 0 < n)
    {lam : ℝ} (hlam : 0 < lam) :
    klDiv (tiltedDist P r lam) (softBonMeasure P r n lam) ≤
      ENNReal.ofReal (Real.log (1 + (1 / (n : ℝ)) *
        (variance (fun x ↦ Real.exp (r x / lam)) P / (∫ x, Real.exp (r x / lam) ∂P) ^ 2))) := by
  let _ : Fintype X := Fintype.ofFinite X
  have _ : Nonempty X := MeasureTheory.nonempty_of_isProbabilityMeasure P
  obtain ⟨x₀, _, hx₀⟩ := Finset.univ.exists_min_image r Finset.univ_nonempty
  have hexp_lb : ∀ x : X, Real.exp (r x₀ / lam) ≤ Real.exp (r x / lam) := fun x ↦
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hx₀ x (Finset.mem_univ x)) hlam.le)
  rw [klDiv_tiltedDist_softBonMeasure_eq P r hn lam]
  refine ENNReal.ofReal_le_ofReal ?_
  set Z := ∫ y, Real.exp (r y / lam) ∂P
  have hZ : 0 < Z := by
    have h_le : Real.exp (r x₀ / lam) ≤ Z := by
      calc
        Real.exp (r x₀ / lam) = ∫ _ : X, Real.exp (r x₀ / lam) ∂P := by simp
        _ ≤ Z := integral_mono (integrable_const _) Integrable.of_finite hexp_lb
    exact lt_of_lt_of_le (Real.exp_pos _) h_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  set g : X → ℝ := fun x ↦ (1 / (n : ℝ)) * (Real.exp (r x / lam) / Z) + ((n - 1 : ℝ) / n)
  have hg_pos : ∀ x : X, 0 < g x := by
    intro x
    have h1 : 0 < (1 / (n : ℝ)) * (Real.exp (r x / lam) / Z) := by positivity
    have h2 : 0 ≤ (n - 1 : ℝ) / n := div_nonneg (sub_nonneg.mpr hn_ge) hn_pos.le
    linarith
  have h_ptwise : ∀ x : X,
      (tiltedDist P r lam).real {x} *
          Real.log ((tiltedDist P r lam).real {x} / (softBonMeasure P r n lam).real {x}) ≤
        (tiltedDist P r lam).real {x} * Real.log (g x) := by
    intro x
    by_cases hPx : P {x} = 0
    · have ht0 : (tiltedDist P r lam).real {x} = 0 := by
        rw [Measure.real, (tiltedDist_singleton_eq_zero_iff P r lam x).mpr hPx, ENNReal.toReal_zero]
      simp [ht0]
    · have hPpos : 0 < P.real {x} := ENNReal.toReal_pos hPx (measure_ne_top P _)
      have ht_pos : 0 < (tiltedDist P r lam).real {x} := by
        rw [tiltedDist_real_singleton]
        exact div_pos (mul_pos hPpos (Real.exp_pos _)) hZ
      have hq_pos : 0 < (softBonMeasure P r n lam).real {x} :=
        softBonMeasure_real_singleton_pos_of_pos P r hn lam hPx
      have hratio_pos :
          0 < (tiltedDist P r lam).real {x} / (softBonMeasure P r n lam).real {x} :=
        div_pos ht_pos hq_pos
      have hlb := lem_p_char_lb P r hn lam x
      set D := (1 / (n : ℝ)) * Real.exp (r x / lam) + ((n - 1 : ℝ) / n) * Z
      have hD_pos : 0 < D := by
        have h1 : 0 < (1 / (n : ℝ)) * Real.exp (r x / lam) := by positivity
        have h2 : 0 ≤ ((n - 1 : ℝ) / n) * Z :=
          mul_nonneg (div_nonneg (sub_nonneg.mpr hn_ge) hn_pos.le) hZ.le
        linarith
      have hratio_le :
          (tiltedDist P r lam).real {x} / (softBonMeasure P r n lam).real {x} ≤ g x := by
        have h_num : (tiltedDist P r lam).real {x} = P.real {x} * Real.exp (r x / lam) / Z :=
          tiltedDist_real_singleton P r lam x
        have h_lb_pos : 0 < P.real {x} * Real.exp (r x / lam) * D⁻¹ := by positivity
        calc
          (tiltedDist P r lam).real {x} / (softBonMeasure P r n lam).real {x}
              ≤ (P.real {x} * Real.exp (r x / lam) / Z) /
                  (P.real {x} * Real.exp (r x / lam) * D⁻¹) := by
                rw [h_num]
                exact div_le_div_of_nonneg_left (by positivity) h_lb_pos hlb
          _ = D / Z := by
                have hPexp : P.real {x} * Real.exp (r x / lam) ≠ 0 := by positivity
                field_simp [hPexp]
          _ = g x := by
                simp only [g, D]
                field_simp
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact Real.log_le_log hratio_pos hratio_le
  have hjensen :
      ∑ x : X, (tiltedDist P r lam).real {x} * Real.log (g x) ≤
        Real.log (∑ x : X, (tiltedDist P r lam).real {x} * g x) := by
    have hconc := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := (Finset.univ : Finset X))
      (w := fun x ↦ (tiltedDist P r lam).real {x}) (p := g)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (sum_tiltedDist_real_singleton P r lam)
      (fun x _ ↦ hg_pos x)
    simpa only [smul_eq_mul] using hconc
  have hsum_g :
      ∑ x : X, (tiltedDist P r lam).real {x} * g x =
        1 + (1 / (n : ℝ)) *
          (variance (fun x ↦ Real.exp (r x / lam)) P / Z ^ 2) := by
    have h_expand : ∀ x : X,
        (tiltedDist P r lam).real {x} * g x =
          (1 / (n : ℝ)) * (P.real {x} * (Real.exp (r x / lam)) ^ 2 / Z ^ 2) +
            ((n - 1 : ℝ) / n) * (tiltedDist P r lam).real {x} := by
      intro x
      simp only [g]
      rw [tiltedDist_real_singleton]
      ring
    simp_rw [h_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_tiltedDist_real_singleton P r lam]
    have h_sq_int :
        (∑ x : X, P.real {x} * (Real.exp (r x / lam)) ^ 2 / Z ^ 2) =
          (∫ x, (Real.exp (r x / lam)) ^ 2 ∂P) / Z ^ 2 := by
      rw [← Finset.sum_div, ← integral_eq_sum_measureReal]
    have hMemLp : MemLp (fun x ↦ Real.exp (r x / lam)) 2 P :=
      (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).mpr
        Integrable.of_finite
    have hvar : variance (fun x ↦ Real.exp (r x / lam)) P =
        (∫ x, (Real.exp (r x / lam)) ^ 2 ∂P) - Z ^ 2 :=
      variance_eq_sub hMemLp
    rw [h_sq_int, hvar]
    field_simp
    ring
  calc
    ∑ x : X, (tiltedDist P r lam).real {x} *
        Real.log ((tiltedDist P r lam).real {x} / (softBonMeasure P r n lam).real {x})
        ≤ ∑ x : X, (tiltedDist P r lam).real {x} * Real.log (g x) :=
          Finset.sum_le_sum fun x _ ↦ h_ptwise x
    _ ≤ Real.log (∑ x : X, (tiltedDist P r lam).real {x} * g x) := hjensen
    _ = Real.log (1 + (1 / (n : ℝ)) *
          (variance (fun x ↦ Real.exp (r x / lam)) P / Z ^ 2)) := by rw [hsum_g]

/-- Real-valued `.toReal` version of `thm_KL_bound_cv`. -/
theorem toReal_klDiv_tiltedDist_softBonMeasure_le_cv {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    (klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)).toReal ≤
      Real.log (1 + (1 / (n : ℝ)) *
        (variance (fun x ↦ Real.exp (r x / lam)) P / (∫ x, Real.exp (r x / lam) ∂P) ^ 2)) := by
  refine ENNReal.toReal_le_of_le_ofReal ?_ (thm_KL_bound_cv P r hn hlam)
  refine Real.log_nonneg ?_
  have hnn : 0 ≤ (1 / (n : ℝ)) *
      (variance (fun x ↦ Real.exp (r x / lam)) P / (∫ x, Real.exp (r x / lam) ∂P) ^ 2) :=
    mul_nonneg (by positivity) (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
  linarith

/-- Bounded-reward `sinh` KL upper bound:
for `0 ≤ r ≤ 1`, `n ≥ 1`, and `λ > 0`, `KL(P^*_λ ‖ P_{n,λ}) ≤ (1/n) sinh(1/(2λ))^2`. -/
theorem thm_KL_bound_sinh {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr : ∀ x : X, 0 ≤ r x ∧ r x ≤ 1) {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    klDiv (tiltedDist P r lam) (softBonMeasure P r n lam) ≤
      ENNReal.ofReal ((1 / (n : ℝ)) * (Real.sinh (1 / (2 * lam))) ^ 2) := by
  set c := Real.exp (1 / lam)
  set Z := ∫ x, Real.exp (r x / lam) ∂P
  have hc_pos : 0 < c := Real.exp_pos _
  have hZ_pos : 0 < Z := integral_exp_div_pos P r lam
  have hmem : ∀ᵐ x ∂P, Real.exp (r x / lam) ∈ Set.Icc 1 c := by
    refine ae_of_all _ fun x ↦ ⟨?_, ?_⟩
    · rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (div_nonneg (hr x).1 hlam.le)
    · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hr x).2 hlam.le)
  have hbd := ProbabilityTheory.variance_le_sub_mul_sub hmem (measurable_of_finite _).aemeasurable
  have hcv_le : variance (fun x ↦ Real.exp (r x / lam)) P / Z ^ 2 ≤
      (c - 1) ^ 2 / (4 * c) := by
    have h1 : variance (fun x ↦ Real.exp (r x / lam)) P / Z ^ 2 ≤ (c - Z) * (Z - 1) / Z ^ 2 :=
      div_le_div_of_nonneg_right hbd (sq_nonneg Z)
    have h2 : (c - Z) * (Z - 1) / Z ^ 2 ≤ (c - 1) ^ 2 / (4 * c) := by
      rw [div_le_div_iff₀ (sq_pos_of_ne_zero hZ_pos.ne') (by positivity)]
      have hid : (c - 1) ^ 2 * Z ^ 2 - (c - Z) * (Z - 1) * (4 * c) =
          ((c + 1) * Z - 2 * c) ^ 2 := by ring
      linarith [sq_nonneg ((c + 1) * Z - 2 * c)]
    exact h1.trans h2
  have hsinh : (c - 1) ^ 2 / (4 * c) = (Real.sinh (1 / (2 * lam))) ^ 2 :=
    (sq_sinh_half_inv_eq hlam.ne').symm
  have hlog_le :
      Real.log (1 + (1 / (n : ℝ)) * (variance (fun x ↦ Real.exp (r x / lam)) P / Z ^ 2)) ≤
        (1 / (n : ℝ)) * (Real.sinh (1 / (2 * lam))) ^ 2 := by
    have h_arg_pos :
        0 < 1 + (1 / (n : ℝ)) * (variance (fun x ↦ Real.exp (r x / lam)) P / Z ^ 2) := by
      have hnn : 0 ≤ (1 / (n : ℝ)) * (variance (fun x ↦ Real.exp (r x / lam)) P / Z ^ 2) :=
        mul_nonneg (by positivity) (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      linarith
    have h_step1 :
        Real.log (1 + (1 / (n : ℝ)) * (variance (fun x ↦ Real.exp (r x / lam)) P / Z ^ 2)) ≤
          Real.log (1 + (1 / (n : ℝ)) * (Real.sinh (1 / (2 * lam))) ^ 2) := by
      refine Real.log_le_log h_arg_pos ?_
      have h1 : variance (fun x ↦ Real.exp (r x / lam)) P / Z ^ 2 ≤
          (Real.sinh (1 / (2 * lam))) ^ 2 := hsinh ▸ hcv_le
      gcongr
    have h_step2 :
        Real.log (1 + (1 / (n : ℝ)) * (Real.sinh (1 / (2 * lam))) ^ 2) ≤
          (1 / (n : ℝ)) * (Real.sinh (1 / (2 * lam))) ^ 2 := by
      have hpos : 0 < 1 + (1 / (n : ℝ)) * (Real.sinh (1 / (2 * lam))) ^ 2 := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    exact h_step1.trans h_step2
  exact (thm_KL_bound_cv P r hn hlam).trans (ENNReal.ofReal_le_ofReal hlog_le)

/-- Real-valued `.toReal` version of `thm_KL_bound_sinh`. -/
theorem toReal_klDiv_tiltedDist_softBonMeasure_le_sinh {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr : ∀ x : X, 0 ≤ r x ∧ r x ≤ 1) {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    (klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)).toReal ≤
      (1 / (n : ℝ)) * (Real.sinh (1 / (2 * lam))) ^ 2 :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (thm_KL_bound_sinh P r hr hn hlam)

end Theorem1

section Corollary1

/-- Temperature lower bound ensuring `klDiv (tiltedDist P r lam) (softBonMeasure P r n lam) ≤
eps`. -/
theorem cor_lambda_lower_bound {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr : ∀ x : X, 0 ≤ r x ∧ r x ≤ 1) {n : ℕ} (hn : 0 < n) {eps : ℝ} (heps : 0 < eps)
    {lam : ℝ} (hlam : 1 / Real.log (1 + 4 * n * eps) ≤ lam) :
    klDiv (tiltedDist P r lam) (softBonMeasure P r n lam) ≤ ENNReal.ofReal eps := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h4ne : 0 < 4 * (n : ℝ) * eps := by positivity
  have hlog_pos : 0 < Real.log (1 + 4 * (n : ℝ) * eps) := Real.log_pos (by linarith)
  have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos one_pos hlog_pos) hlam
  have h_inv_le : 1 / lam ≤ Real.log (1 + 4 * (n : ℝ) * eps) := by
    rw [div_le_iff₀ hlam_pos]
    have h1 := mul_le_mul_of_nonneg_left hlam hlog_pos.le
    rwa [mul_one_div, div_self hlog_pos.ne'] at h1
  set c := Real.exp (1 / lam)
  set B := 1 + 4 * (n : ℝ) * eps
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_ge_one : 1 ≤ c := Real.one_le_exp (div_nonneg zero_le_one hlam_pos.le)
  have hB_gt_one : 1 < B := by linarith
  have hc_le_B : c ≤ B := by
    calc
      c = Real.exp (1 / lam) := rfl
      _ ≤ Real.exp (Real.log B) := Real.exp_le_exp.mpr h_inv_le
      _ = B := Real.exp_log (by linarith)
  have h_sinh_le : (Real.sinh (1 / (2 * lam))) ^ 2 ≤ (n : ℝ) * eps := by
    rw [sq_sinh_half_inv_eq hlam_pos.ne']
    have h_step1 : (c - 1) ^ 2 / (4 * c) ≤ (B - 1) ^ 2 / (4 * B) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hid : (B - 1) ^ 2 * (4 * c) - (c - 1) ^ 2 * (4 * B) =
          4 * (B - c) * (B * c - 1) := by ring
      have hBc : 1 < B * c := one_lt_mul_of_lt_of_le hB_gt_one hc_ge_one
      have hprod : 0 ≤ 4 * (B - c) * (B * c - 1) := by nlinarith
      linarith
    have h_step2 : (B - 1) ^ 2 / (4 * B) ≤ (n : ℝ) * eps := by
      have hB_ge : 4 * (n : ℝ) * eps ≤ B := by simp only [B]; linarith
      calc
        (B - 1) ^ 2 / (4 * B) = (4 * (n : ℝ) * eps) ^ 2 / (4 * B) := by simp [B]
        _ ≤ (4 * (n : ℝ) * eps) ^ 2 / (4 * (4 * (n : ℝ) * eps)) := by gcongr
        _ = (n : ℝ) * eps := by field_simp [h4ne.ne']
    exact h_step1.trans h_step2
  have h_kl_le : (1 / (n : ℝ)) * (Real.sinh (1 / (2 * lam))) ^ 2 ≤ eps := by
    calc
      (1 / (n : ℝ)) * (Real.sinh (1 / (2 * lam))) ^ 2 ≤ (1 / (n : ℝ)) * ((n : ℝ) * eps) := by
        gcongr
      _ = eps := by field_simp [hn_pos.ne']
  exact (thm_KL_bound_sinh P r hr hn hlam_pos).trans (ENNReal.ofReal_le_ofReal h_kl_le)

end Corollary1

section Theorem3

/-- Relative-bound factor `M(λ) = exp(1 / λ) / E_P[exp(r(X) / λ)] - 1` from Theorem 3. -/
noncomputable def M_tilted {X : Type*} [MeasurableSpace X] (P : Measure X) (r : X → ℝ)
    (lam : ℝ) : ℝ :=
  Real.exp (1 / lam) / (∫ x, Real.exp (r x / lam) ∂P) - 1

/-- Definitional unfolding of `M_tilted`. -/
theorem M_tilted_def {X : Type*} [MeasurableSpace X] (P : Measure X) (r : X → ℝ) (lam : ℝ) :
    M_tilted P r lam = Real.exp (1 / lam) / (∫ x, Real.exp (r x / lam) ∂P) - 1 := by rfl

private lemma M_tilted_nonneg {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr : ∀ x : X, 0 ≤ r x ∧ r x ≤ 1) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ M_tilted P r lam := by
  have hZ_pos : 0 < ∫ x, Real.exp (r x / lam) ∂P := integral_exp_div_pos P r lam
  have hZ_le : ∫ x, Real.exp (r x / lam) ∂P ≤ Real.exp (1 / lam) := by
    calc
      ∫ x, Real.exp (r x / lam) ∂P ≤ ∫ _ : X, Real.exp (1 / lam) ∂P :=
        integral_mono Integrable.of_finite (integrable_const _) fun x ↦
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hr x).2 hlam.le)
      _ = Real.exp (1 / lam) := by simp
  rw [M_tilted_def, sub_nonneg, le_div_iff₀ hZ_pos, one_mul]
  exact hZ_le

/-- Multiplicative form of Theorem 3: for bounded rewards
`0 ≤ r ≤ 1`, `E_{P^*_λ}[r_λ] - E_{P_{n,λ}}[r_λ] ≤ (M(λ) / (M(λ) + n)) * E_{P^*_λ}[r_λ]`. -/
theorem thm_relative_bound_mul {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr : ∀ x : X, 0 ≤ r x ∧ r x ≤ 1) {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    (∫ x, r x / lam ∂tiltedDist P r lam) - (∫ x, r x / lam ∂softBonMeasure P r n lam) ≤
      (M_tilted P r lam / (M_tilted P r lam + n)) * (∫ x, r x / lam ∂tiltedDist P r lam) := by
  let _ : Fintype X := Fintype.ofFinite X
  have _ := isProbabilityMeasure_softBonMeasure P r hn lam
  set Z := ∫ x, Real.exp (r x / lam) ∂P
  have hZ_pos : 0 < Z := integral_exp_div_pos P r lam
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  set M := M_tilted P r lam
  have hM_def : M = Real.exp (1 / lam) / Z - 1 := M_tilted_def P r lam
  have hM_nonneg : 0 ≤ M := M_tilted_nonneg P r hr hlam
  have hMn_pos : 0 < M + n := by linarith
  rw [integral_eq_sum_measureReal, integral_eq_sum_measureReal, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← sub_mul]
  have hr_nn : 0 ≤ r x / lam := div_nonneg (hr x).1 hlam.le
  have h_coeff : (tiltedDist P r lam).real {x} - (softBonMeasure P r n lam).real {x} ≤
      (M / (M + n)) * (tiltedDist P r lam).real {x} := by
    have hlb := lem_p_char_lb P r hn lam x
    set D := (1 / (n : ℝ)) * Real.exp (r x / lam) + ((n - 1 : ℝ) / n) * Z
    have hD_pos : 0 < D := by
      have h1 : 0 < (1 / (n : ℝ)) * Real.exp (r x / lam) := by positivity
      have h2 : 0 ≤ ((n - 1 : ℝ) / n) * Z :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hn_ge) hn_pos.le) hZ_pos.le
      linarith
    have h_sub_le : (tiltedDist P r lam).real {x} - (softBonMeasure P r n lam).real {x} ≤
        (tiltedDist P r lam).real {x} * (1 - Z / D) := by
      rw [tiltedDist_real_singleton]
      have h_eq : P.real {x} * Real.exp (r x / lam) / Z * (1 - Z / D) =
          P.real {x} * Real.exp (r x / lam) / Z - P.real {x} * Real.exp (r x / lam) * D⁻¹ := by
        field_simp [hZ_pos.ne', hD_pos.ne']
      rw [h_eq]
      exact sub_le_sub_left hlb _
    have h_ratio_le : 1 - Z / D ≤ M / (M + n) := by
      set u := Real.exp (r x / lam) / Z
      have hu_pos : 0 < u := div_pos (Real.exp_pos _) hZ_pos
      have hu_le : u ≤ M + 1 := by
        rw [hM_def, sub_add_cancel]
        exact div_le_div_of_nonneg_right
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hr x).2 hlam.le)) hZ_pos.le
      have hun_pos : 0 < u + (n : ℝ) - 1 := by linarith
      have hD_eq : D = Z * ((u + (n : ℝ) - 1) / n) := by
        dsimp only [D, u]; field_simp [hZ_pos.ne', hn_pos.ne']; ring
      have h_eq : 1 - Z / D = (u - 1) / (u + (n : ℝ) - 1) := by
        rw [hD_eq]; field_simp [hZ_pos.ne', hn_pos.ne', hun_pos.ne']; ring
      rw [h_eq, div_le_div_iff₀ hun_pos hMn_pos]
      have hid : M * (u + (n : ℝ) - 1) - (u - 1) * (M + n) = (n : ℝ) * (M + 1 - u) := by ring
      have hnn : 0 ≤ (n : ℝ) * (M + 1 - u) := mul_nonneg hn_pos.le (sub_nonneg.mpr hu_le)
      linarith
    calc
      (tiltedDist P r lam).real {x} - (softBonMeasure P r n lam).real {x}
          ≤ (tiltedDist P r lam).real {x} * (1 - Z / D) := h_sub_le
      _ ≤ (tiltedDist P r lam).real {x} * (M / (M + n)) :=
            mul_le_mul_of_nonneg_left h_ratio_le ENNReal.toReal_nonneg
      _ = M / (M + n) * (tiltedDist P r lam).real {x} := mul_comm _ _
  calc
    ((tiltedDist P r lam).real {x} - (softBonMeasure P r n lam).real {x}) * (r x / lam)
        ≤ ((M / (M + n)) * (tiltedDist P r lam).real {x}) * (r x / lam) :=
          mul_le_mul_of_nonneg_right h_coeff hr_nn
    _ = M / (M + n) * ((tiltedDist P r lam).real {x} * (r x / lam)) := by ring

/-- Relative expected-reward convergence bound: holds for all
`0 ≤ r ≤ 1`, `n ≥ 1`, and `λ > 0`, including the degenerate case `E_{P^*_λ}[r_λ] = 0` where the
quotient is `0` by Lean's convention. -/
theorem thm_relative_bound {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr : ∀ x : X, 0 ≤ r x ∧ r x ≤ 1) {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    ((∫ x, r x / lam ∂tiltedDist P r lam) - (∫ x, r x / lam ∂softBonMeasure P r n lam)) /
        (∫ x, r x / lam ∂tiltedDist P r lam) ≤
      M_tilted P r lam / (M_tilted P r lam + n) := by
  set den := ∫ x, r x / lam ∂tiltedDist P r lam
  have hden_nn : 0 ≤ den := integral_nonneg fun x ↦ div_nonneg (hr x).1 hlam.le
  rcases eq_or_lt_of_le hden_nn with hzero | hpos
  · rw [← hzero, div_zero]
    exact div_nonneg (M_tilted_nonneg P r hr hlam) (by linarith [M_tilted_nonneg P r hr hlam,
      (Nat.cast_pos.mpr hn : (0 : ℝ) < n)])
  · rw [div_le_iff₀ hpos]
    exact thm_relative_bound_mul P r hr hn hlam

end Theorem3

section DonskerVaradhan

/-- Donsker–Varadhan reward-gap bound: whenever the centered scaled reward
`r_λ(x) - E_{P_{n,λ}}[r_λ]` has a sub-Gaussian MGF with variance proxy `c : ℝ≥0` under
`P_{n,λ}`, `E_{P^*_λ}[r_λ] - E_{P_{n,λ}}[r_λ] ≤ √(2 c KL(P^*_λ ‖ P_{n,λ}))`. -/
theorem donsker_varadhan_reward_gap_le {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    {n : ℕ} (hn : 0 < n) (lam : ℝ) {c : ℝ≥0}
    (hsg : HasSubgaussianMGF
      (fun x ↦ r x / lam - ∫ y, r y / lam ∂softBonMeasure P r n lam) c
      (softBonMeasure P r n lam)) :
    (∫ x, r x / lam ∂tiltedDist P r lam) - (∫ x, r x / lam ∂softBonMeasure P r n lam) ≤
      Real.sqrt (2 * (c : ℝ) * (klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)).toReal) := by
  let _ : Fintype X := Fintype.ofFinite X
  have _ := isProbabilityMeasure_softBonMeasure P r hn lam
  set μ := tiltedDist P r lam
  set ν := softBonMeasure P r n lam
  set g : X → ℝ := fun x ↦ r x / lam - ∫ y, r y / lam ∂ν
  set Δ := (∫ x, r x / lam ∂μ) - (∫ y, r y / lam ∂ν)
  set D := (klDiv μ ν).toReal
  have hD_nn : 0 ≤ D := ENNReal.toReal_nonneg
  have hkl_ne_top : klDiv μ ν ≠ ⊤ := by
    rw [klDiv_tiltedDist_softBonMeasure_eq P r hn lam]; exact ENNReal.ofReal_ne_top
  have hkl_eq : klDiv μ ν = ENNReal.ofReal D := (ENNReal.ofReal_toReal hkl_ne_top).symm
  have h_quad : ∀ t : ℝ, t * Δ ≤ (c : ℝ) * t ^ 2 / 2 + D := by
    intro t
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
      (μ := μ) (ν := ν) (f := fun x ↦ t * g x) Integrable.of_finite Integrable.of_finite
    rw [hkl_eq, ENNReal.ofReal_le_ofReal_iff hD_nn] at hdv
    have hint_g : ∫ x, t * g x ∂μ = t * Δ := by
      simp only [g, Δ]
      rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hcgf : Real.log (∫ x, Real.exp (t * g x) ∂ν) ≤ (c : ℝ) * t ^ 2 / 2 := by
      simpa [cgf, mgf] using hsg.cgf_le t
    rw [hint_g] at hdv; linarith
  rcases eq_or_lt_of_le (c.coe_nonneg) with hc0 | hc_pos
  · have hΔ_le : Δ ≤ 0 := by
      by_contra! hΔ_pos
      have h1 := h_quad ((D + 1) / Δ)
      rw [← hc0] at h1
      have h_eq : (D + 1) / Δ * Δ = D + 1 := div_mul_cancel₀ _ hΔ_pos.ne'
      linarith
    exact hΔ_le.trans (Real.sqrt_nonneg _)
  · have h1 := h_quad (Δ / (c : ℝ))
    have h_sq : Δ ^ 2 ≤ 2 * (c : ℝ) * D := by
      have hid : Δ / (c : ℝ) * Δ - (c : ℝ) * (Δ / (c : ℝ)) ^ 2 / 2 = Δ ^ 2 / (2 * (c : ℝ)) := by
        field_simp [hc_pos.ne']; ring
      have h_div : Δ ^ 2 / (2 * (c : ℝ)) ≤ D := by linarith
      rw [div_le_iff₀ (by positivity)] at h_div; linarith
    calc
      Δ ≤ |Δ| := le_abs_self Δ
      _ = Real.sqrt (Δ ^ 2) := (Real.sqrt_sq_eq_abs Δ).symm
      _ ≤ Real.sqrt (2 * (c : ℝ) * D) := Real.sqrt_le_sqrt h_sq

/-- Sub-Gaussian reward-gap bound without assuming `0 ≤ r ≤ 1`, combining
`donsker_varadhan_reward_gap_le` with `thm_KL_bound_cv`. -/
theorem donsker_varadhan_reward_gap_unbounded_le {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) {c : ℝ≥0}
    (hsg : HasSubgaussianMGF
      (fun x ↦ r x / lam - ∫ y, r y / lam ∂softBonMeasure P r n lam) c
      (softBonMeasure P r n lam)) :
    (∫ x, r x / lam ∂tiltedDist P r lam) - (∫ x, r x / lam ∂softBonMeasure P r n lam) ≤
      Real.sqrt (2 * (c : ℝ) * Real.log (1 + (1 / (n : ℝ)) *
        (variance (fun x ↦ Real.exp (r x / lam)) P / (∫ x, Real.exp (r x / lam) ∂P) ^ 2))) :=
  (donsker_varadhan_reward_gap_le P r hn lam hsg).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (toReal_klDiv_tiltedDist_softBonMeasure_le_cv P r hn hlam) (by positivity)))

/-- Corrected `O(n⁻¹/²)` sub-Gaussian reward-gap bound for bounded rewards `0 ≤ r ≤ 1`,
combining `donsker_varadhan_reward_gap_le` with `thm_KL_bound_sinh`. -/
theorem donsker_varadhan_reward_gap_bounded_le {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr : ∀ x : X, 0 ≤ r x ∧ r x ≤ 1) {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hsg : HasSubgaussianMGF
      (fun x ↦ r x / lam - ∫ y, r y / lam ∂softBonMeasure P r n lam)
      (Real.toNNReal (σ ^ 2)) (softBonMeasure P r n lam)) :
    (∫ x, r x / lam ∂tiltedDist P r lam) - (∫ x, r x / lam ∂softBonMeasure P r n lam) ≤
      σ * Real.sqrt (2 / (n : ℝ)) * Real.sinh (1 / (2 * lam)) := by
  have h1 := donsker_varadhan_reward_gap_le P r hn lam hsg
  have h2 := toReal_klDiv_tiltedDist_softBonMeasure_le_sinh P r hr hn hlam
  rw [Real.coe_toNNReal _ (sq_nonneg σ)] at h1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_prod_nn : 0 ≤ σ * Real.sqrt (2 / (n : ℝ)) * Real.sinh (1 / (2 * lam)) :=
    mul_nonneg (mul_nonneg hσ (Real.sqrt_nonneg _)) (sinh_nonneg_of_nonneg (by positivity))
  calc
    (∫ x, r x / lam ∂tiltedDist P r lam) - (∫ x, r x / lam ∂softBonMeasure P r n lam)
        ≤ Real.sqrt (2 * σ ^ 2 * (klDiv (tiltedDist P r lam) (softBonMeasure P r n lam)).toReal) :=
          h1
    _ ≤ Real.sqrt (2 * σ ^ 2 * ((1 / (n : ℝ)) * (Real.sinh (1 / (2 * lam))) ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = Real.sqrt ((σ * Real.sqrt (2 / (n : ℝ)) * Real.sinh (1 / (2 * lam))) ^ 2) := by
          congr 1; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    _ = σ * Real.sqrt (2 / (n : ℝ)) * Real.sinh (1 / (2 * lam)) := Real.sqrt_sq h_prod_nn

/-- Counterexample on `Bool` refuting the literal relative-error inequality stated in the
Donsker–Varadhan remark (`appendix.tex:389-411`): with a fair coin `P`, `r false = 0`,
`r true = 1 / 100`, `λ = 1`, `n = 1`, and `σ = 1 / 200` (satisfying both `0 ≤ r ≤ 1` and
`σ²`-sub-Gaussianity under `P_{1,1}`), the true relative reward gap strictly exceeds
`(λ + 1) * sinh (1 / (2 * λ)) * σ / √(8 n)`. -/
theorem remark_donsker_varadhan_literal_counterexample :
    ∃ P : Measure Bool, IsProbabilityMeasure P ∧ ∃ (r : Bool → ℝ) (n : ℕ) (lam σ : ℝ),
      0 < n ∧ 0 < lam ∧ 0 < σ ∧ (∀ x : Bool, 0 ≤ r x ∧ r x ≤ 1) ∧
        HasSubgaussianMGF
          (fun x ↦ r x / lam - ∫ y, r y / lam ∂softBonMeasure P r n lam)
          (Real.toNNReal (σ ^ 2)) (softBonMeasure P r n lam) ∧
        (lam + 1) * Real.sinh (1 / (2 * lam)) * σ / Real.sqrt (8 * n) <
          ((∫ x, r x / lam ∂tiltedDist P r lam) -
            (∫ x, r x / lam ∂softBonMeasure P r n lam)) /
            (∫ x, r x / lam ∂tiltedDist P r lam) := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have hP : IsProbabilityMeasure P := inferInstance
  let r : Bool → ℝ := fun b ↦ if b then (1 / 100 : ℝ) else 0
  have _ := isProbabilityMeasure_softBonMeasure P r Nat.one_pos 1
  refine ⟨P, hP, ⟨r, 1, 1, 1 / 200, Nat.one_pos, one_pos, by norm_num, ?_, ?_, ?_⟩⟩
  · intro x; cases x <;> norm_num [r]
  · have h_subG := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
      (μ := softBonMeasure P r 1 1) (X := fun x : Bool ↦ r x / (1 : ℝ))
      (a := (0 : ℝ)) (b := (1 / 100 : ℝ)) (measurable_of_finite _).aemeasurable
      (ae_of_all _ fun x ↦ by cases x <;> norm_num [r])
    have hc_eq : (‖(1 / 100 : ℝ) - 0‖₊ / 2) ^ 2 = Real.toNNReal ((1 / 200 : ℝ) ^ 2) := by
      ext; norm_num
    rw [hc_eq] at h_subG; exact h_subG
  · have hP_false : P.real {false} = 1 / 2 := by simp [P]; norm_num
    have hP_true : P.real {true} = 1 / 2 := by simp [P]
    have hr0 : r false = 0 := rfl
    have hr1 : r true = 1 / 100 := rfl
    have hsoft_eq : softBonMeasure P r 1 1 = P := by
      refine Measure.ext_of_singleton fun y ↦ ?_
      have h_real : (softBonMeasure P r 1 1).real {y} = P.real {y} := by
        rw [softBonMeasure_real_singleton P r Nat.one_pos 1 y]
        rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
          (fun b : Bool ↦ P.real {b} * ({y} : Set Bool).indicator (fun _ ↦ (1 : ℝ)) b) ?_]
        · rw [Fintype.sum_bool]; cases y <;> simp
        · intro xs
          have hw : softBonWeight r 1 1 xs 0 = 1 := by
            rw [softBonWeight_def, Fin.sum_univ_one, div_self (Real.exp_pos _).ne']
          rw [Fin.prod_univ_one, Fin.sum_univ_one]; simp [Equiv.funUnique, hw]
      have h_eq := congrArg ENNReal.ofReal h_real
      simp only [Measure.real] at h_eq
      rwa [ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_toReal (measure_ne_top _ _)] at h_eq
    have hZ : ∫ x : Bool, Real.exp (r x / 1) ∂P = (1 + Real.exp (1 / 100)) / 2 := by
      rw [integral_eq_sum_measureReal, Fintype.sum_bool, hP_false, hP_true, hr0, hr1]; simp; ring
    have h_int_soft : ∫ x : Bool, r x / 1 ∂softBonMeasure P r 1 1 = 1 / 200 := by
      rw [hsoft_eq, integral_eq_sum_measureReal, Fintype.sum_bool, hP_false, hP_true, hr0, hr1]
      norm_num
    have h_int_tilt :
        ∫ x : Bool, r x / 1 ∂tiltedDist P r 1 =
          (1 / 100) * Real.exp (1 / 100) / (1 + Real.exp (1 / 100)) := by
      rw [integral_eq_sum_measureReal, Fintype.sum_bool, tiltedDist_real_singleton,
        tiltedDist_real_singleton, hP_false, hP_true, hZ, hr0, hr1]
      have hpos : 0 < 1 + Real.exp (1 / 100) := by positivity
      field_simp; ring
    have h_rhs_eq :
        ((∫ x, r x / 1 ∂tiltedDist P r 1) - (∫ x, r x / 1 ∂softBonMeasure P r 1 1)) /
            (∫ x, r x / 1 ∂tiltedDist P r 1) =
          (1 - Real.exp (-(1 / 100))) / 2 := by
      rw [h_int_tilt, h_int_soft, Real.exp_neg]
      have hexp_pos : 0 < Real.exp (1 / 100) := Real.exp_pos _
      field_simp; ring
    have h_exp_neg_half_gt : (1 / 2 : ℝ) < Real.exp (-(1 / 2)) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
    have h_exp_half_lt : Real.exp (1 / 2) < 2 := by
      have h_half_lt : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := by
        simpa [Real.exp_neg] using h_exp_neg_half_gt
      exact (inv_inv (Real.exp (1 / 2))).symm ▸
        (inv_strictAnti₀ (by norm_num) h_half_lt).trans_eq (by norm_num)
    have h_sinh_lt : Real.sinh (1 / 2) < 3 / 4 := by rw [Real.sinh_eq]; linarith
    have h_sqrt_gt : 2 < Real.sqrt 8 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h_lhs_lt :
        (1 + 1) * Real.sinh (1 / (2 * 1)) * (1 / 200) / Real.sqrt (8 * (1 : ℕ)) < 3 / 800 := by
      have h' : Real.sinh (1 / (2 * 1)) < 3 / 4 := by simpa using h_sinh_lt
      have h2 : (2 : ℝ) < Real.sqrt (8 * (1 : ℕ)) := by simpa using h_sqrt_gt
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    have h_exp_neg_le : Real.exp (-(1 / 100)) ≤ 100 / 101 := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num) (Real.add_one_le_exp (1 / 100 : ℝ))).trans_eq (by norm_num)
    have h_rhs_ge : (1 / 202 : ℝ) ≤ (1 - Real.exp (-(1 / 100))) / 2 := by linarith
    rw [h_rhs_eq]; linarith

end DonskerVaradhan

end Papers.arxiv_2505_03156
