module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Adell, J. T. Alcalá, C.
   Sangüesa, "Random positive linear operators and their applications to nonparametric
   statistics", arXiv:2508.13931 (v1), https://arxiv.org/abs/2508.13931, DOI:
   https://doi.org/10.1007/s11749-025-00984-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13931.BernsteinKantorovich

/-!
# Pointwise Confidence Intervals for Distribution Functions (`arXiv:2508.13931v1`, Section 5)

Section 5, Appendix concentration Lemma A.1, and the
Section 5 proofs in the Appendix of José A. Adell, J. T. Alcalá, and C. Sangüesa, *"Random
positive linear operators and their applications to nonparametric statistics"*,
`arXiv:2508.13931v1` (*Test* 34, 981–1011, 2025), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2508_13931`.

## Main declarations

* `Papers.arxiv_2508_13931.cubic_le_bennettRate`,
  `Papers.arxiv_2508_13931.sq_div_three_le_cubic_of_le_one`,
  `Papers.arxiv_2508_13931.sq_div_three_le_bennettRate`:
  cubic and quadratic lower bounds $\tau(\epsilon) \ge \epsilon^2 / 2 - \epsilon^3 / 6 \ge
  \epsilon^2 / 3$ on the Bennett rate function.
* `Papers.arxiv_2508_13931.max_mgf_weightedSum_le`,
  `Papers.arxiv_2508_13931.measureReal_abs_weightedSum_ge_le`:
  convex-combination moment-generating-function bound and Bennett-type tail inequality for finite
  weighted averages of sums of independent centered bounded processes.
* `Papers.arxiv_2508_13931.measureReal_abs_empiricalBernstein_sub_ge_le_bernsteinVariance`:
  general pointwise concentration bound for $|B_m(Y_n; x) - F(x)|$ at interior points
  $x \in (0, 1)$.
* `Papers.arxiv_2508_13931.bernsteinPosLinearMap_varianceWeightCdf_uniform`,
  `Papers.arxiv_2508_13931.measureReal_abs_empiricalBernstein_two_sub_uniform_ge_le`,
  `Papers.arxiv_2508_13931.two_mul_exp_bennettRate_eight_mul_le_cubic`:
  exact Bernstein variance identity and uniform-in-$x$ confidence intervals for $B_2(Y_n; x)$ under
  the uniform distribution on $[0, 1]$.
* `Papers.arxiv_2508_13931.exists_cdfIntervalDegree`,
  `Papers.arxiv_2508_13931.cdfIntervalMinDegree`,
  `Papers.arxiv_2508_13931.measureReal_abs_empiricalBernstein_sub_ge_le_of_bias`,
  `Papers.arxiv_2508_13931.measureReal_abs_empiricalBernstein_sub_ge_le`,
  `Papers.arxiv_2508_13931.cdfIntervalMinDegree_le_of_secondModulus_holder`,
  `Papers.arxiv_2508_13931.cdfIntervalMinDegree_le_of_locallyConstant`:
  unconditional existence of the minimal degree $m > 1$, calibrated $(1 - \alpha)$-confidence
  intervals for $F(x)$, and explicit degree bounds under Hölder smoothness or local constancy.

## Source correspondence

* `randlindArxiv.tex`:
  `\label{secoin}`,
  `\label{ink0bo}`.

## Formalization Notes

None (in the post-corollary locally-constant discussion at line 464 of `randlindArxiv.tex`, the
printed display writes $\sigma(F(c))$ where $F(x) = c$ on $(a, b)$, meaning $\sigma(F(x)) =
\sigma(c) = \sqrt{c(1 - c)}$).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2508_13931

/-! ### Cubic and Quadratic Lower Bounds on the Bennett Rate Function -/

/-- Cubic lower bound $\frac{\epsilon^2}{2} - \frac{\epsilon^3}{6} \le \tau(\epsilon)$ on
`ProbabilityTheory.bennettRate` for all $\epsilon \ge 0$, proved under standard Lean axioms. -/
theorem cubic_le_bennettRate {ε : ℝ} (hε : 0 ≤ ε) :
    ε ^ 2 / 2 - ε ^ 3 / 6 ≤ bennettRate ε := by
  have hden : 0 < 2 * (1 + ε / 3) := by positivity
  have h1 : ε ^ 2 / 2 - ε ^ 3 / 6 ≤ ε ^ 2 / (2 * (1 + ε / 3)) :=
    (le_div_iff₀ hden).mpr (by nlinarith [sq_nonneg (ε ^ 2)])
  exact h1.trans (ProbabilityTheory.bernstein_rate_le_bennettRate hε)

/-- For $\epsilon \in [0, 1]$, the cubic lower bound dominates $\epsilon^2 / 3$:
$\frac{\epsilon^2}{3} \le \frac{\epsilon^2}{2} - \frac{\epsilon^3}{6}$ under standard Lean
axioms. -/
theorem sq_div_three_le_cubic_of_le_one {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    ε ^ 2 / 3 ≤ ε ^ 2 / 2 - ε ^ 3 / 6 := by
  nlinarith [sq_nonneg ε, hε.1, hε.2]

/-- Quadratic lower bound $\frac{\epsilon^2}{3} \le \tau(\epsilon)$ on
`ProbabilityTheory.bennettRate` for all $\epsilon \in [0, 1]$, proved under standard Lean axioms. -/
theorem sq_div_three_le_bennettRate {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    ε ^ 2 / 3 ≤ bennettRate ε :=
  (sq_div_three_le_cubic_of_le_one hε).trans (cubic_le_bennettRate hε.1)

/-! ### Concentration for Weighted Sums of Independent Bounded Processes -/

private lemma exp_sum_mul_le_sum_mul_exp {ι : Type*} (s : Finset ι) {α_w u : ι → ℝ}
    (hα_nn : ∀ i ∈ s, 0 ≤ α_w i) (hα_sum : ∑ i ∈ s, α_w i = 1) :
    Real.exp (∑ i ∈ s, α_w i * u i) ≤ ∑ i ∈ s, α_w i * Real.exp (u i) := by
  let M : ℝ := ∑ i ∈ s, α_w i * u i
  have h1 : 1 = ∑ i ∈ s, α_w i * (1 + u i - M) := by
    have hsplit : ∀ i, α_w i * (1 + u i - M) = α_w i + α_w i * u i - α_w i * M :=
      fun i ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hα_sum]
    dsimp [M]
    ring
  have hle : ∑ i ∈ s, α_w i * (1 + u i - M) ≤
      Real.exp (-M) * ∑ i ∈ s, α_w i * Real.exp (u i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hexp : 1 + u i - M ≤ Real.exp (-M) * Real.exp (u i) := by
      have h := Real.add_one_le_exp (u i - M)
      have heq : Real.exp (u i - M) = Real.exp (-M) * Real.exp (u i) := by
        rw [← Real.exp_add]
        ring_nf
      linarith
    have hmul := mul_le_mul_of_nonneg_left hexp (hα_nn i hi)
    exact hmul.trans_eq (by ring)
  have hprod : 1 ≤ Real.exp (-M) * ∑ i ∈ s, α_w i * Real.exp (u i) := h1 ▸ hle
  have hmul := mul_le_mul_of_nonneg_left hprod (Real.exp_pos M).le
  calc
    Real.exp M = Real.exp M * 1 := (mul_one _).symm
    _ ≤ Real.exp M * (Real.exp (-M) * ∑ i ∈ s, α_w i * Real.exp (u i)) := hmul
    _ = (Real.exp M * Real.exp (-M)) * ∑ i ∈ s, α_w i * Real.exp (u i) := by ring
    _ = ∑ i ∈ s, α_w i * Real.exp (u i) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero,
        one_mul]

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi_int : Integrable (f i) P := hf i (Finset.mem_insert_self i s)
    obtain ⟨hs_int, hs_eq⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simp_rw [Finset.sum_insert hi]
    refine ⟨hi_int.add hs_int, ?_⟩
    rw [integral_add hi_int hs_int, hs_eq]

private lemma mgf_weightedSum_le_aux {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [Fintype κ]
    {α_w v : ι → ℝ} (hα_nn : ∀ i, 0 ≤ α_w i) (hα_sum : ∑ i, α_w i = 1)
    {d : ℝ} (hd : 0 < d) {Z : κ → ι → Ω → ℝ}
    (h_indep : ∀ i : ι, iIndepFun (fun r : κ ↦ Z r i) P)
    (h_meas : ∀ r i, Measurable (Z r i))
    (h_mean : ∀ r i, ∫ ω, Z r i ω ∂P = 0)
    (h_bdd : ∀ r i, ∀ᵐ ω ∂P, |Z r i ω| ≤ d)
    (h_var : ∀ r i, ∫ ω, (Z r i ω) ^ 2 ∂P = v i)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∫ ω, Real.exp (β * ∑ i : ι, α_w i * ∑ r : κ, Z r i ω) ∂P ≤
      Real.exp ((Fintype.card κ : ℝ) * (bennettPhi (β * d) / d ^ 2) * ∑ i, α_w i * v i) := by
  let W : ι → Ω → ℝ := fun i ω ↦ ∑ r : κ, Z r i ω
  let S : Ω → ℝ := fun ω ↦ ∑ i : ι, α_w i * W i ω
  let c : ι → ℝ := fun i ↦ (Fintype.card κ : ℝ) * (bennettPhi (β * d) / d ^ 2) * v i
  let C : ℝ := (Fintype.card κ : ℝ) * (bennettPhi (β * d) / d ^ 2) * ∑ i : ι, α_w i * v i
  have hae_all : ∀ᵐ ω ∂P, ∀ r : κ, ∀ i : ι, |Z r i ω| ≤ d := by
    rw [ae_all_iff]
    intro r
    rw [ae_all_iff]
    intro i
    exact h_bdd r i
  have hint_W : ∀ i : ι, Integrable (fun ω ↦ Real.exp (β * W i ω)) P := by
    intro i
    have hmeas_W : Measurable (fun ω ↦ Real.exp (β * W i ω)) := by
      dsimp [W]
      exact Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum _ fun r _ ↦ h_meas r i))
    refine Integrable.of_bound hmeas_W.aestronglyMeasurable
      (Real.exp (β * ((Fintype.card κ : ℝ) * d))) ?_
    filter_upwards [hae_all] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    refine mul_le_mul_of_nonneg_left ?_ hβ
    calc
      W i ω ≤ |W i ω| := le_abs_self _
      _ ≤ ∑ r : κ, |Z r i ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : κ, d := Finset.sum_le_sum fun r _ ↦ hω r i
      _ = (Fintype.card κ : ℝ) * d := by simp
  have hint_S : Integrable (fun ω ↦ Real.exp (β * S ω - C)) P := by
    have hmeas_S : Measurable (fun ω ↦ Real.exp (β * S ω - C)) := by
      dsimp [S, W]
      refine Real.continuous_exp.measurable.comp ((measurable_const.mul ?_).sub measurable_const)
      exact Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul (Finset.measurable_sum _ fun r _ ↦ h_meas r i)
    refine Integrable.of_bound hmeas_S.aestronglyMeasurable
      (Real.exp (β * ((Fintype.card κ : ℝ) * d) - C)) ?_
    filter_upwards [hae_all] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    refine sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ hβ) C
    calc
      S ω ≤ ∑ i : ι, α_w i * |W i ω| :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_abs_self _) (hα_nn i)
      _ ≤ ∑ i : ι, α_w i * ((Fintype.card κ : ℝ) * d) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hα_nn i)
        calc
          |W i ω| ≤ ∑ r : κ, |Z r i ω| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r : κ, d := Finset.sum_le_sum fun r _ ↦ hω r i
          _ = (Fintype.card κ : ℝ) * d := by simp
      _ = (Fintype.card κ : ℝ) * d := by rw [← Finset.sum_mul, hα_sum, one_mul]
  have hpt : ∀ ω : Ω,
      Real.exp (β * S ω - C) ≤ ∑ i : ι, α_w i * (Real.exp (-c i) * Real.exp (β * W i ω)) := by
    intro ω
    have harg : β * S ω - C = ∑ i : ι, α_w i * (β * W i ω - c i) := by
      dsimp [S, C, c]
      have h1 : ∑ i : ι, α_w i * (β * W i ω -
          (Fintype.card κ : ℝ) * (bennettPhi (β * d) / d ^ 2) * v i) =
          β * (∑ i : ι, α_w i * W i ω) -
            (Fintype.card κ : ℝ) * (bennettPhi (β * d) / d ^ 2) * ∑ i : ι, α_w i * v i := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      exact h1.symm
    rw [harg]
    refine (exp_sum_mul_le_sum_mul_exp Finset.univ (fun i _ ↦ hα_nn i) hα_sum).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_eq_add_neg, add_comm, Real.exp_add]
  obtain ⟨hint_rhs, hsum_int_eq⟩ := integral_finset_sum_aux P Finset.univ
    (fun i ω ↦ α_w i * (Real.exp (-c i) * Real.exp (β * W i ω)))
    (fun i _ ↦ ((hint_W i).const_mul _).const_mul _)
  have hint_ineq := integral_mono hint_S hint_rhs hpt
  have hrhs_le_one :
      ∫ ω, (∑ i : ι, α_w i * (Real.exp (-c i) * Real.exp (β * W i ω))) ∂P ≤ 1 := by
    rw [hsum_int_eq]
    calc
      ∑ i : ι, ∫ ω, α_w i * (Real.exp (-c i) * Real.exp (β * W i ω)) ∂P
        = ∑ i : ι, α_w i * (Real.exp (-c i) * ∫ ω, Real.exp (β * W i ω) ∂P) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_const_mul, integral_const_mul]
      _ ≤ ∑ i : ι, α_w i * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hα_nn i)
          have hmemLp : ∀ r ∈ (Finset.univ : Finset κ), MemLp (Z r i) 2 P := fun r _ ↦
            MemLp.of_bound (h_meas r i).aestronglyMeasurable d
              (by filter_upwards [h_bdd r i] with ω hω; rwa [Real.norm_eq_abs])
          have hb_le : ∀ r ∈ (Finset.univ : Finset κ), ∀ᵐ ω ∂P, Z r i ω ≤ d := fun r _ ↦ by
            filter_upwards [h_bdd r i] with ω hω
            exact (le_abs_self _).trans hω
          have hmgf := (h_indep i).mgf_sum_le_exp_bennettPhi hmemLp (fun r _ ↦ h_mean r i) hb_le
            hd hβ
          rw [ProbabilityTheory.mgf] at hmgf
          have hsum_v : ∑ r : κ, ∫ ω, (Z r i ω) ^ 2 ∂P = (Fintype.card κ : ℝ) * v i := by
            simp [h_var _ i]
          rw [hsum_v] at hmgf
          have hci_eq : (Fintype.card κ : ℝ) * v i / d ^ 2 * bennettPhi (β * d) = c i := by
            dsimp [c]
            ring
          rw [hci_eq] at hmgf
          calc
            Real.exp (-c i) * ∫ ω, Real.exp (β * W i ω) ∂P
              ≤ Real.exp (-c i) * Real.exp (c i) :=
                mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = 1 := by simp [hα_sum]
  have hlhs_eq : ∫ ω, Real.exp (β * S ω - C) ∂P =
      Real.exp (-C) * ∫ ω, Real.exp (β * S ω) ∂P := by
    have heq : (fun ω ↦ Real.exp (β * S ω - C)) =
        fun ω ↦ Real.exp (-C) * Real.exp (β * S ω) := by
      ext ω
      rw [sub_eq_add_neg, add_comm, Real.exp_add]
    rw [heq, integral_const_mul]
  have hprod_le : Real.exp (-C) * ∫ ω, Real.exp (β * S ω) ∂P ≤ 1 :=
    hlhs_eq ▸ hint_ineq.trans hrhs_le_one
  have hmul := mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos C).le
  calc
    ∫ ω, Real.exp (β * S ω) ∂P
      = (Real.exp C * Real.exp (-C)) * ∫ ω, Real.exp (β * S ω) ∂P := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp C * (Real.exp (-C) * ∫ ω, Real.exp (β * S ω) ∂P) := by ring
    _ ≤ Real.exp C * 1 := hmul
    _ = Real.exp C := mul_one _

/-- Two-sided exponential moment bound for convex combinations
$\widetilde{\mathbb{E}} W_n(\widetilde{T}) = \sum_i \alpha_i \sum_r Z_{r, i}$ of independent
centered processes bounded almost surely by $d > 0$, proved under standard Lean axioms:
$$\max\left(\mathbb{E}[e^{\beta S}], \mathbb{E}[e^{-\beta S}]\right)
  \le \exp\left(n \frac{e^{\beta d} - 1 - \beta d}{d^2} \sum_i \alpha_i v_i\right).$$ -/
theorem max_mgf_weightedSum_le {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [Fintype κ]
    {α_w v : ι → ℝ} (hα_nn : ∀ i, 0 ≤ α_w i) (hα_sum : ∑ i, α_w i = 1)
    {d : ℝ} (hd : 0 < d) {Z : κ → ι → Ω → ℝ}
    (h_indep : iIndepFun (fun r ω i ↦ Z r i ω) P)
    (h_meas : ∀ r i, Measurable (Z r i))
    (h_mean : ∀ r i, ∫ ω, Z r i ω ∂P = 0)
    (h_bdd : ∀ r i, ∀ᵐ ω ∂P, |Z r i ω| ≤ d)
    (h_var : ∀ r i, ∫ ω, (Z r i ω) ^ 2 ∂P = v i)
    {β : ℝ} (hβ : 0 ≤ β) :
    max (∫ ω, Real.exp (β * ∑ i : ι, α_w i * ∑ r : κ, Z r i ω) ∂P)
        (∫ ω, Real.exp (-β * ∑ i : ι, α_w i * ∑ r : κ, Z r i ω) ∂P) ≤
      Real.exp ((Fintype.card κ : ℝ) * (bennettPhi (β * d) / d ^ 2) * ∑ i, α_w i * v i) := by
  have hcoord : ∀ i : ι, iIndepFun (fun r : κ ↦ Z r i) P := fun i ↦
    h_indep.comp (fun _ ↦ Function.eval i) (fun _ ↦ measurable_pi_apply i)
  refine max_le
    (mgf_weightedSum_le_aux hα_nn hα_sum hd hcoord h_meas h_mean h_bdd h_var hβ) ?_
  have hneg_indep : ∀ i : ι, iIndepFun (fun r : κ ↦ fun ω ↦ -Z r i ω) P := fun i ↦
    (hcoord i).comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have hneg_meas : ∀ r i, Measurable (fun ω ↦ -Z r i ω) := fun r i ↦ (h_meas r i).neg
  have hneg_mean : ∀ r i, ∫ ω, -Z r i ω ∂P = 0 := fun r i ↦ by
    rw [integral_neg, h_mean r i, neg_zero]
  have hneg_bdd : ∀ r i, ∀ᵐ ω ∂P, |-Z r i ω| ≤ d := fun r i ↦ by
    simpa only [abs_neg] using h_bdd r i
  have hneg_var : ∀ r i, ∫ ω, (-Z r i ω) ^ 2 ∂P = v i := fun r i ↦ by
    simpa only [neg_sq] using h_var r i
  have hbound := mgf_weightedSum_le_aux hα_nn hα_sum hd hneg_indep hneg_meas hneg_mean hneg_bdd
    hneg_var hβ
  refine (le_of_eq ?_).trans hbound
  congr 1
  ext ω
  congr 1
  simp_rw [Finset.sum_neg_distrib, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Bennett-type concentration inequality for convex combinations
$\widetilde{\mathbb{E}} W_n(\widetilde{T}) = \sum_i \alpha_i \sum_r Z_{r, i}$ of independent
centered processes bounded almost surely by $d > 0$, proved under standard Lean axioms:
for every $c \ge d^{-2} \sum_i \alpha_i v_i$ and $\epsilon > 0$,
$$P\left(\left|\sum_i \alpha_i \sum_r Z_{r, i}\right| \ge n c d \epsilon\right)
  \le 2 \exp\left(-n c \tau(\epsilon)\right).$$ -/
theorem measureReal_abs_weightedSum_ge_le {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [Nonempty κ]
    {α_w v : ι → ℝ} (hα_nn : ∀ i, 0 ≤ α_w i) (hα_sum : ∑ i, α_w i = 1)
    {d : ℝ} (hd : 0 < d) {Z : κ → ι → Ω → ℝ}
    (h_indep : iIndepFun (fun r ω i ↦ Z r i ω) P)
    (h_meas : ∀ r i, Measurable (Z r i))
    (h_mean : ∀ r i, ∫ ω, Z r i ω ∂P = 0)
    (h_bdd : ∀ r i, ∀ᵐ ω ∂P, |Z r i ω| ≤ d)
    (h_var : ∀ r i, ∫ ω, (Z r i ω) ^ 2 ∂P = v i)
    {c ε : ℝ} (hc : d⁻¹ ^ 2 * ∑ i, α_w i * v i ≤ c) (hε : 0 < ε) :
    P.real {ω | (Fintype.card κ : ℝ) * c * d * ε ≤
        |∑ i : ι, α_w i * ∑ r : κ, Z r i ω|} ≤
      2 * Real.exp (-(Fintype.card κ : ℝ) * c * bennettRate ε) := by
  let ⟨r₀⟩ := ‹Nonempty κ›
  have hv_nn : ∀ i : ι, 0 ≤ v i := fun i ↦ by
    rw [← h_var r₀ i]
    exact integral_nonneg fun ω ↦ sq_nonneg _
  have hsum_v_nn : 0 ≤ ∑ i : ι, α_w i * v i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα_nn i) (hv_nn i)
  have hc_nn : 0 ≤ c := (mul_nonneg (by positivity) hsum_v_nn).trans hc
  rcases eq_or_lt_of_le hc_nn with rfl | hc_pos
  · simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
    have h1 : P.real {ω | 0 ≤ |∑ i : ι, α_w i * ∑ r : κ, Z r i ω|} ≤ 1 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
    linarith
  · let S : Ω → ℝ := fun ω ↦ ∑ i : ι, α_w i * ∑ r : κ, Z r i ω
    let β : ℝ := Real.log (1 + ε) / d
    have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    have hβ_pos : 0 < β := div_pos hlog_pos hd
    have hβd : β * d = Real.log (1 + ε) := div_mul_cancel₀ _ hd.ne'
    let t : ℝ := (Fintype.card κ : ℝ) * c * d * ε
    have hmeas_S : Measurable S :=
      Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul (Finset.measurable_sum _ fun r _ ↦ h_meas r i)
    have hae_all : ∀ᵐ ω ∂P, ∀ r : κ, ∀ i : ι, |Z r i ω| ≤ d := by
      rw [ae_all_iff]; intro r; rw [ae_all_iff]; intro i; exact h_bdd r i
    have hint_pos : Integrable (fun ω ↦ Real.exp (β * S ω)) P := by
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul hmeas_S)).aestronglyMeasurable
        (Real.exp (β * ((Fintype.card κ : ℝ) * d))) ?_
      filter_upwards [hae_all] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      refine mul_le_mul_of_nonneg_left ?_ hβ_pos.le
      calc
        S ω ≤ ∑ i : ι, α_w i * |∑ r : κ, Z r i ω| :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_abs_self _) (hα_nn i)
        _ ≤ ∑ i : ι, α_w i * ((Fintype.card κ : ℝ) * d) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hα_nn i)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun r _ ↦ hω r i).trans_eq (by simp))
        _ = (Fintype.card κ : ℝ) * d := by rw [← Finset.sum_mul, hα_sum, one_mul]
    have hint_neg : Integrable (fun ω ↦ Real.exp (-β * S ω)) P := by
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul hmeas_S)).aestronglyMeasurable
        (Real.exp (β * ((Fintype.card κ : ℝ) * d))) ?_
      filter_upwards [hae_all] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      have hneg_le : -S ω ≤ (Fintype.card κ : ℝ) * d := by
        calc
          -S ω ≤ |S ω| := neg_le_abs _
          _ ≤ ∑ i : ι, |α_w i * ∑ r : κ, Z r i ω| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : ι, α_w i * |∑ r : κ, Z r i ω| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hα_nn i)]
          _ ≤ ∑ i : ι, α_w i * ((Fintype.card κ : ℝ) * d) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hα_nn i)
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun r _ ↦ hω r i).trans_eq (by simp))
          _ = (Fintype.card κ : ℝ) * d := by rw [← Finset.sum_mul, hα_sum, one_mul]
      nlinarith
    have hmeas_set : MeasurableSet {ω | t ≤ |S ω|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp hmeas_S)
    have hind_pt : ∀ ω : Ω, ({ω | t ≤ |S ω|}).indicator (1 : Ω → ℝ) ω ≤
        Real.exp (-β * t) * (Real.exp (β * S ω) + Real.exp (-β * S ω)) := by
      intro ω
      by_cases hω : t ≤ |S ω|
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        have h1 : 1 ≤ Real.exp (-β * t) * Real.exp (β * |S ω|) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        have h2 : Real.exp (β * |S ω|) ≤ Real.exp (β * S ω) + Real.exp (-β * S ω) := by
          rcases le_or_gt 0 (S ω) with hs | hs
          · rw [abs_of_nonneg hs]
            linarith [Real.exp_pos (-β * S ω)]
          · rw [abs_of_neg hs, mul_neg, ← neg_mul]
            linarith [Real.exp_pos (β * S ω)]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
      · rw [Set.indicator_of_notMem hω]
        positivity
    have hint_ind : Integrable (({ω | t ≤ |S ω|}).indicator (1 : Ω → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hmeas_set
    have hint_chernoff : P.real {ω | t ≤ |S ω|} ≤
        Real.exp (-β * t) * (∫ ω, Real.exp (β * S ω) ∂P + ∫ ω, Real.exp (-β * S ω) ∂P) := by
      rw [← integral_indicator_one hmeas_set, ← integral_add hint_pos hint_neg,
        ← integral_const_mul]
      exact integral_mono hint_ind ((hint_pos.add hint_neg).const_mul (Real.exp (-β * t))) hind_pt
    have hmgf := max_mgf_weightedSum_le hα_nn hα_sum hd h_indep h_meas h_mean h_bdd h_var hβ_pos.le
    have hpos_le : ∫ ω, Real.exp (β * S ω) ∂P ≤
        Real.exp ((Fintype.card κ : ℝ) * c * bennettPhi (β * d)) := by
      refine ((le_max_left _ _).trans hmgf).trans (Real.exp_le_exp.mpr ?_)
      have hphi_nn : 0 ≤ bennettPhi (β * d) := ProbabilityTheory.bennettPhi_nonneg _
      have hdiv_eq : (bennettPhi (β * d) / d ^ 2) * ∑ i, α_w i * v i =
          bennettPhi (β * d) * (d⁻¹ ^ 2 * ∑ i, α_w i * v i) := by
        rw [inv_pow]
        ring
      rw [mul_assoc, hdiv_eq]
      calc
        (Fintype.card κ : ℝ) * (bennettPhi (β * d) * (d⁻¹ ^ 2 * ∑ i, α_w i * v i))
          ≤ (Fintype.card κ : ℝ) * (bennettPhi (β * d) * c) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hphi_nn) (Nat.cast_nonneg _)
        _ = (Fintype.card κ : ℝ) * c * bennettPhi (β * d) := by ring
    have hneg_le : ∫ ω, Real.exp (-β * S ω) ∂P ≤
        Real.exp ((Fintype.card κ : ℝ) * c * bennettPhi (β * d)) := by
      refine ((le_max_right _ _).trans hmgf).trans (Real.exp_le_exp.mpr ?_)
      have hphi_nn : 0 ≤ bennettPhi (β * d) := ProbabilityTheory.bennettPhi_nonneg _
      have hdiv_eq : (bennettPhi (β * d) / d ^ 2) * ∑ i, α_w i * v i =
          bennettPhi (β * d) * (d⁻¹ ^ 2 * ∑ i, α_w i * v i) := by
        rw [inv_pow]
        ring
      rw [mul_assoc, hdiv_eq]
      calc
        (Fintype.card κ : ℝ) * (bennettPhi (β * d) * (d⁻¹ ^ 2 * ∑ i, α_w i * v i))
          ≤ (Fintype.card κ : ℝ) * (bennettPhi (β * d) * c) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hphi_nn) (Nat.cast_nonneg _)
        _ = (Fintype.card κ : ℝ) * c * bennettPhi (β * d) := by ring
    have hsum_le : Real.exp (-β * t) * (∫ ω, Real.exp (β * S ω) ∂P + ∫ ω, Real.exp (-β * S ω) ∂P) ≤
        2 * Real.exp (-β * t + (Fintype.card κ : ℝ) * c * bennettPhi (β * d)) := by
      rw [Real.exp_add]
      have h2 := add_le_add hpos_le hneg_le
      have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-β * t)).le
      linarith
    have hexp_eq : -β * t + (Fintype.card κ : ℝ) * c * bennettPhi (β * d) =
        -(Fintype.card κ : ℝ) * c * bennettRate ε := by
      dsimp [t]
      have hbt : -β * ((Fintype.card κ : ℝ) * c * d * ε) =
          -(Fintype.card κ : ℝ) * c * ((β * d) * ε) := by ring
      rw [hbt, hβd, ← ProbabilityTheory.mul_sub_bennettPhi_log_one_add (by linarith : -1 < ε)]
      ring
    exact (hint_chernoff.trans hsum_le).trans_eq (by rw [hexp_eq])

/-! ### Pointwise Concentration for $B_m(Y_n; x) - F(x)$ -/

private lemma sum_Ico_bernstein_eq_bernsteinInteriorWeight {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ∑ i ∈ Finset.Ico 1 m, (m.choose i : ℝ) * x ^ i * (1 - x) ^ (m - i) =
      bernsteinInteriorWeight m x := by
  have h1 := unitInterval.bernsteinPoly_const m 1 x
  rw [unitInterval.bernsteinPoly_def] at h1
  simp only [one_mul] at h1
  rw [Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m)] at h1
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
    Nat.choose_self, Nat.sub_self] at h1
  rw [bernsteinInteriorWeight_def]
  linarith

private lemma sum_range_mul_bernstein_eq_sum_Ico_of_endpoints_zero {m : ℕ} (hm : 1 ≤ m)
    {g : ℝ → ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = 0) (x : ℝ) :
    ∑ j ∈ Finset.range (m + 1),
        g ((j : ℝ) / m) * (m.choose j : ℝ) * x ^ j * (1 - x) ^ (m - j) =
      ∑ j ∈ Finset.Ico 1 m,
        g ((j : ℝ) / m) * (m.choose j : ℝ) * x ^ j * (1 - x) ^ (m - j) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m)]
  simp only [Nat.cast_zero, zero_div, hg0, zero_mul, zero_add, div_self hm_ne, hg1, add_zero]

private lemma bernsteinPoly_sub_cdf_eq_on_unitInterval {κ : Type*} [Fintype κ] [Nonempty κ]
    (m : ℕ) (y : κ → ℝ) (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval)
    (x : unitInterval) :
    empiricalBernstein m y x - cdf Q x =
      unitInterval.bernsteinPoly m (⇑(empiricalCdfOfFintype y) - ⇑(cdf Q)) x +
        (bernsteinPosLinearMap m (cdfUnitInterval Q hQ) x - cdf Q x) := by
  rw [empiricalBernstein_apply, unitInterval.bernsteinPoly_sub,
    unitInterval.bernsteinPoly_eq_bernsteinPosLinearMap m (cdfUnitInterval Q hQ)
      (fun u ↦ (cdfUnitInterval_apply Q hQ u).symm) x]
  ring

/-- Non-asymptotic pointwise concentration inequality for the empirical Bernstein distribution
estimator $B_m(Y_n; x)$ ($m \ge 2$) at any interior point $x \in (0, 1)$ of a continuous
distribution function $F$ supported on $[0, 1]$, proved under standard Lean axioms:
$$P\left(|B_m(Y_n; x) - F(x)| \ge \epsilon B_m(\sigma^2(F); x) + |B_m(F; x) - F(x)|\right)
  \le 2 \exp\left(-\frac{n}{q_m(x)} B_m(\sigma^2(F); x) \tau(\epsilon)\right).$$ -/
theorem measureReal_abs_empiricalBernstein_sub_ge_le_bernsteinVariance
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] [Fintype κ] [Nonempty κ]
    (hsupp : Q unitInterval = 1) (hcont : Continuous (cdf Q))
    {X : κ → Ω → ℝ} (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = Q) {m : ℕ} (hm : 2 ≤ m)
    {x : unitInterval} (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε * bernsteinPosLinearMap m (varianceWeightCdf Q hcont.continuousOn) x +
        |bernsteinPosLinearMap m (cdfUnitInterval Q hcont.continuousOn) x - cdf Q x| ≤
        |empiricalBernstein m (fun r ↦ X r ω) x - cdf Q x|} ≤
      2 * Real.exp (-(Fintype.card κ : ℝ) / bernsteinInteriorWeight m x *
        bernsteinPosLinearMap m (varianceWeightCdf Q hcont.continuousOn) x * bennettRate ε) := by
  have hm1 : 1 ≤ m := by omega
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hF0 : cdf Q 0 = 0 := cdf_zero_of_measure_unitInterval_of_continuous hsupp hcont
  have hF1 : cdf Q 1 = 1 := cdf_one_of_measure_unitInterval hsupp
  have hq_mem := bernsteinInteriorWeight_mem_Ioo hm hx0 hx1
  have hq_pos : 0 < bernsteinInteriorWeight m x := hq_mem.1
  let p : ℕ → ℝ := fun i ↦ (m.choose i : ℝ) * (x : ℝ) ^ i * (1 - (x : ℝ)) ^ (m - i)
  let α_w : ↥(Finset.Ico 1 m) → ℝ := fun i ↦ p i.1 / bernsteinInteriorWeight m x
  have hp_nn : ∀ i : ℕ, 0 ≤ p i := fun i ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0.le _))
      (pow_nonneg (sub_nonneg.mpr hx1.le) _)
  have hα_nn : ∀ i : ↥(Finset.Ico 1 m), 0 ≤ α_w i := fun i ↦ div_nonneg (hp_nn i.1) hq_pos.le
  have hα_sum : ∑ i : ↥(Finset.Ico 1 m), α_w i = 1 := by
    dsimp [α_w]
    rw [← Finset.sum_div]
    have hsum_eq : ∑ i ∈ (Finset.Ico 1 m).attach, p i.1 = ∑ i ∈ Finset.Ico 1 m, p i :=
      Finset.sum_attach (Finset.Ico 1 m) p
    rw [hsum_eq, sum_Ico_bernstein_eq_bernsteinInteriorWeight hm1 (x : ℝ), div_self hq_pos.ne']
  let Z : κ → ↥(Finset.Ico 1 m) → Ω → ℝ := fun r i ω ↦
    (Set.Iic ((i.1 : ℝ) / m)).indicator (1 : ℝ → ℝ) (X r ω) - cdf Q ((i.1 : ℝ) / m)
  let v : ↥(Finset.Ico 1 m) → ℝ := fun i ↦ cdf Q ((i.1 : ℝ) / m) * (1 - cdf Q ((i.1 : ℝ) / m))
  have hZ_indep : iIndepFun (fun r ω i ↦ Z r i ω) P := by
    let g : ℝ → ↥(Finset.Ico 1 m) → ℝ := fun u i ↦
      (Set.Iic ((i.1 : ℝ) / m)).indicator (1 : ℝ → ℝ) u - cdf Q ((i.1 : ℝ) / m)
    have hg : Measurable g :=
      measurable_pi_iff.mpr fun i ↦
        (measurable_const.indicator measurableSet_Iic).sub measurable_const
    exact h_indep.comp (fun _ ↦ g) (fun _ ↦ hg)
  have hZ_meas : ∀ r i, Measurable (Z r i) := fun r i ↦
    ((measurable_const.indicator measurableSet_Iic).comp (h_meas r)).sub measurable_const
  have h_ind_int : ∀ (r : κ) (t : ℝ),
      ∫ ω, (Set.Iic t).indicator (1 : ℝ → ℝ) (X r ω) ∂P = cdf Q t := by
    intro r t
    have hpre : (fun ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X r ω)) =
        (X r ⁻¹' Set.Iic t).indicator (1 : Ω → ℝ) := by
      ext ω
      by_cases hω : X r ω ≤ t <;> simp [hω]
    rw [hpre, integral_indicator_one (measurableSet_Iic.preimage (h_meas r)),
      measureReal_def, ← Measure.map_apply (h_meas r) measurableSet_Iic,
      h_law r, ← measureReal_def, ← cdf_eq_real]
  have hZ_mean : ∀ r i, ∫ ω, Z r i ω ∂P = 0 := by
    intro r i
    dsimp [Z]
    have hint1 : Integrable
        (fun ω ↦ (Set.Iic ((i.1 : ℝ) / m)).indicator (1 : ℝ → ℝ) (X r ω)) P := by
      refine Integrable.of_bound
        ((measurable_const.indicator measurableSet_Iic).comp (h_meas r)).aestronglyMeasurable 1 ?_
      filter_upwards with ω
      by_cases hω : X r ω ≤ (i.1 : ℝ) / m <;> simp [hω]
    rw [integral_sub hint1 (integrable_const _), h_ind_int r ((i.1 : ℝ) / m), integral_const,
      probReal_univ, one_smul, sub_self]
  have hZ_bdd : ∀ r i, ∀ᵐ ω ∂P, |Z r i ω| ≤ 1 := by
    intro r i
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp [Z]
    have h0 := cdf_nonneg Q ((i.1 : ℝ) / m)
    have h1 := cdf_le_one Q ((i.1 : ℝ) / m)
    by_cases hω : X r ω ≤ (i.1 : ℝ) / m
    · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hω), Pi.one_apply]
      rw [abs_le]; constructor <;> linarith
    · simp only [Set.indicator_of_notMem (show X r ω ∉ Set.Iic ((i.1 : ℝ) / m) from hω)]
      rw [abs_le]; constructor <;> linarith
  have hZ_var : ∀ r i, ∫ ω, (Z r i ω) ^ 2 ∂P = v i := by
    intro r i
    set t : ℝ := (i.1 : ℝ) / m
    have hsq_eq : (fun ω ↦ (Z r i ω) ^ 2) =
        fun ω ↦ (1 - 2 * cdf Q t) * (Set.Iic t).indicator (1 : ℝ → ℝ) (X r ω) +
          (cdf Q t) ^ 2 := by
      ext ω
      dsimp [Z, t]
      by_cases hω : X r ω ≤ (i.1 : ℝ) / m
      · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hω), Pi.one_apply]
        ring
      · simp only [Set.indicator_of_notMem (show X r ω ∉ Set.Iic ((i.1 : ℝ) / m) from hω)]
        ring
    have hint1 : Integrable (fun ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X r ω)) P := by
      refine Integrable.of_bound
        ((measurable_const.indicator measurableSet_Iic).comp (h_meas r)).aestronglyMeasurable 1 ?_
      filter_upwards with ω
      by_cases hω : X r ω ≤ t <;> simp [hω]
    rw [hsq_eq, integral_add (hint1.const_mul _) (integrable_const _), integral_const_mul,
      h_ind_int r t, integral_const, probReal_univ, one_smul]
    dsimp [v, t]
    ring
  have hsum_v : ∑ i : ↥(Finset.Ico 1 m), α_w i * v i =
      bernsteinPosLinearMap m (varianceWeightCdf Q hcont.continuousOn) x /
        bernsteinInteriorWeight m x := by
    have hpoly := unitInterval.bernsteinPoly_eq_bernsteinPosLinearMap m
      (varianceWeightCdf Q hcont.continuousOn)
      (g := fun u ↦ cdf Q u * (1 - cdf Q u))
      (fun u ↦ (varianceWeightCdf_apply Q hcont.continuousOn u).symm) x
    rw [← hpoly, unitInterval.bernsteinPoly_def,
      sum_range_mul_bernstein_eq_sum_Ico_of_endpoints_zero hm1
        (g := fun u ↦ cdf Q u * (1 - cdf Q u))
        (by rw [hF0]; ring) (by rw [hF1]; ring) (x : ℝ)]
    dsimp [α_w, v, p]
    have hmul : ∀ i : ↥(Finset.Ico 1 m),
        ((m.choose i.1 : ℝ) * (x : ℝ) ^ i.1 * (1 - (x : ℝ)) ^ (m - i.1) /
            bernsteinInteriorWeight m x) *
          (cdf Q ((i.1 : ℝ) / m) * (1 - cdf Q ((i.1 : ℝ) / m))) =
        (cdf Q ((i.1 : ℝ) / m) * (1 - cdf Q ((i.1 : ℝ) / m)) * (m.choose i.1 : ℝ) *
            (x : ℝ) ^ i.1 * (1 - (x : ℝ)) ^ (m - i.1)) /
          bernsteinInteriorWeight m x := fun i ↦ by ring
    simp_rw [hmul]
    rw [← Finset.sum_div]
    have hsum_eq : ∑ i ∈ (Finset.Ico 1 m).attach,
        (cdf Q ((i.1 : ℝ) / m) * (1 - cdf Q ((i.1 : ℝ) / m)) * (m.choose i.1 : ℝ) *
          (x : ℝ) ^ i.1 * (1 - (x : ℝ)) ^ (m - i.1)) =
      ∑ i ∈ Finset.Ico 1 m,
        (cdf Q ((i : ℝ) / m) * (1 - cdf Q ((i : ℝ) / m)) * (m.choose i : ℝ) *
          (x : ℝ) ^ i * (1 - (x : ℝ)) ^ (m - i)) :=
      Finset.sum_attach (Finset.Ico 1 m) fun i ↦
        cdf Q ((i : ℝ) / m) * (1 - cdf Q ((i : ℝ) / m)) * (m.choose i : ℝ) *
          (x : ℝ) ^ i * (1 - (x : ℝ)) ^ (m - i)
    exact congrArg (· / bernsteinInteriorWeight m x) hsum_eq
  let c : ℝ := bernsteinPosLinearMap m (varianceWeightCdf Q hcont.continuousOn) x /
      bernsteinInteriorWeight m x
  have hc_ge : (1 : ℝ)⁻¹ ^ 2 * ∑ i : ↥(Finset.Ico 1 m), α_w i * v i ≤ c := by
    rw [inv_one, one_pow, one_mul, hsum_v]
  let E : Set Ω := {ω | ∀ r : κ, X r ω ∈ Set.Ioc (0 : ℝ) 1}
  have hEc_zero : P Eᶜ = 0 := by
    have hae_Q := ae_mem_Ioc_of_measure_unitInterval hsupp hF0
    have hae_P : ∀ᵐ ω ∂P, ∀ r : κ, X r ω ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [ae_all_iff]
      intro r
      have hae_map : ∀ᵐ t ∂(P.map (X r)), t ∈ Set.Ioc (0 : ℝ) 1 := by rwa [h_law r]
      exact (ae_map_iff (h_meas r).aemeasurable measurableSet_Ioc).mp hae_map
    exact ae_iff.mp hae_P
  let A : Set Ω := {ω | ε * bernsteinPosLinearMap m (varianceWeightCdf Q hcont.continuousOn) x +
      |bernsteinPosLinearMap m (cdfUnitInterval Q hcont.continuousOn) x - cdf Q x| ≤
      |empiricalBernstein m (fun r ↦ X r ω) x - cdf Q x|}
  let B : Set Ω := {ω | (Fintype.card κ : ℝ) * c * 1 * ε ≤
      |∑ i : ↥(Finset.Ico 1 m), α_w i * ∑ r : κ, Z r i ω|}
  have hsub : A ⊆ B ∪ Eᶜ := by
    intro ω hω
    by_cases hE : ω ∈ E
    · left
      change (Fintype.card κ : ℝ) * c * 1 * ε ≤ _
      change _ ≤ _ at hω
      rw [bernsteinPoly_sub_cdf_eq_on_unitInterval m (fun r ↦ X r ω) Q hcont.continuousOn x] at hω
      have htri := abs_add_le
        (unitInterval.bernsteinPoly m
          (⇑(empiricalCdfOfFintype (fun r ↦ X r ω)) - ⇑(cdf Q)) x)
        (bernsteinPosLinearMap m (cdfUnitInterval Q hcont.continuousOn) x - cdf Q x)
      have hran_ge : ε * bernsteinPosLinearMap m (varianceWeightCdf Q hcont.continuousOn) x ≤
          |unitInterval.bernsteinPoly m
            (⇑(empiricalCdfOfFintype (fun r ↦ X r ω)) - ⇑(cdf Q)) x| := by
        linarith
      have hy0 : empiricalCdfOfFintype (fun r ↦ X r ω) 0 = 0 := by
        rw [empiricalCdfOfFintype_apply]
        have h0 : ∀ r : κ, (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (X r ω) = 0 := fun r ↦
          Set.indicator_of_notMem (not_le.mpr (hE r).1) _
        simp [h0]
      have hy1 : empiricalCdfOfFintype (fun r ↦ X r ω) 1 = 1 := by
        rw [empiricalCdfOfFintype_apply]
        have h1 : ∀ r : κ, (Set.Iic (1 : ℝ)).indicator (1 : ℝ → ℝ) (X r ω) = 1 := fun r ↦
          Set.indicator_of_mem (hE r).2 _
        simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact inv_mul_cancel₀ hn_pos.ne'
      have hran_eq :
          unitInterval.bernsteinPoly m
            (⇑(empiricalCdfOfFintype (fun r ↦ X r ω)) - ⇑(cdf Q)) x =
            (bernsteinInteriorWeight m x / (Fintype.card κ : ℝ)) *
              ∑ i : ↥(Finset.Ico 1 m), α_w i * ∑ r : κ, Z r i ω := by
        rw [unitInterval.bernsteinPoly_def,
          sum_range_mul_bernstein_eq_sum_Ico_of_endpoints_zero hm1
            (by simp only [Pi.sub_apply, hy0, hF0, sub_self])
            (by simp only [Pi.sub_apply, hy1, hF1, sub_self]) (x : ℝ)]
        have hsum_attach :
            ∑ i : ↥(Finset.Ico 1 m), α_w i * ∑ r : κ, Z r i ω =
              ∑ j ∈ Finset.Ico 1 m,
                (p j / bernsteinInteriorWeight m x) *
                  ∑ r : κ, ((Set.Iic ((j : ℝ) / m)).indicator (1 : ℝ → ℝ) (X r ω) -
                    cdf Q ((j : ℝ) / m)) := by
          dsimp [α_w, Z]
          exact Finset.sum_attach (Finset.Ico 1 m) fun j ↦
            (p j / bernsteinInteriorWeight m x) *
              ∑ r : κ, ((Set.Iic ((j : ℝ) / m)).indicator (1 : ℝ → ℝ) (X r ω) -
                cdf Q ((j : ℝ) / m))
        rw [hsum_attach, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hW : ∑ r : κ, ((Set.Iic ((j : ℝ) / m)).indicator (1 : ℝ → ℝ) (X r ω) -
            cdf Q ((j : ℝ) / m)) =
            (Fintype.card κ : ℝ) *
              (empiricalCdfOfFintype (fun r ↦ X r ω) ((j : ℝ) / m) - cdf Q ((j : ℝ) / m)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            empiricalCdfOfFintype_apply]
          have hne : (Fintype.card κ : ℝ) ≠ 0 := hn_pos.ne'
          field_simp
        rw [hW]
        dsimp only [p, Pi.sub_apply]
        have hne_n : (Fintype.card κ : ℝ) ≠ 0 := hn_pos.ne'
        have hne_q : bernsteinInteriorWeight m x ≠ 0 := hq_pos.ne'
        field_simp
      rw [hran_eq, abs_mul, abs_of_pos (div_pos hq_pos hn_pos)] at hran_ge
      have hmul := mul_le_mul_of_nonneg_left hran_ge (div_pos hn_pos hq_pos).le
      refine (le_of_eq ?_).trans (hmul.trans_eq ?_)
      · dsimp [c]
        have hne_q : bernsteinInteriorWeight m x ≠ 0 := hq_pos.ne'
        field_simp
      · have hne_n : (Fintype.card κ : ℝ) ≠ 0 := hn_pos.ne'
        have hne_q : bernsteinInteriorWeight m x ≠ 0 := hq_pos.ne'
        field_simp
    · exact Or.inr hE
  have hP_le : P A ≤ P B := by
    calc
      P A ≤ P (B ∪ Eᶜ) := measure_mono hsub
      _ ≤ P B + P Eᶜ := measure_union_le B Eᶜ
      _ = P B := by rw [hEc_zero, add_zero]
  have hreal_le : P.real A ≤ P.real B := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P B) hP_le
  have hlem := measureReal_abs_weightedSum_ge_le hα_nn hα_sum one_pos hZ_indep hZ_meas hZ_mean
    hZ_bdd hZ_var hc_ge hε
  refine hreal_le.trans (hlem.trans_eq ?_)
  dsimp [c]
  congr 1
  congr 1
  ring

/-! ### Uniform Distribution on $[0, 1]$: Pointwise Confidence Intervals -/

private lemma isProbabilityMeasure_uniform_unitInterval :
    IsProbabilityMeasure (volume.restrict unitInterval) := by
  constructor
  rw [Measure.restrict_apply_univ, unitInterval, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private lemma uniform_unitInterval_apply_self :
    (volume.restrict unitInterval) unitInterval = 1 := by
  rw [Measure.restrict_apply_self, unitInterval, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private lemma cdf_uniform_unitInterval (t : ℝ) :
    cdf (volume.restrict unitInterval) t = min (max t 0) 1 := by
  let _ := isProbabilityMeasure_uniform_unitInterval
  rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic,
    show Set.Iic t ∩ unitInterval = Set.Icc 0 (min t 1) from by
      ext y
      simp only [unitInterval, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩,
    Real.volume_Icc, sub_zero]
  rcases lt_or_ge t 0 with ht0 | ht0
  · rw [ENNReal.ofReal_of_nonpos (min_le_of_left_le ht0.le), ENNReal.toReal_zero,
      max_eq_right ht0.le, min_eq_left zero_le_one]
  · rw [ENNReal.toReal_ofReal (le_min ht0 zero_le_one), max_eq_left ht0]

/-- Continuity on `ℝ` of the uniform distribution function `cdf (volume.restrict unitInterval)`
under standard Lean axioms. -/
theorem continuous_cdf_volume_restrict_unitInterval :
    Continuous (cdf (volume.restrict unitInterval)) := by
  have heq : ⇑(cdf (volume.restrict unitInterval)) = fun t ↦ min (max t 0) 1 :=
    funext cdf_uniform_unitInterval
  rw [heq]
  fun_prop

private lemma cdf_uniform_unitInterval_coe (x : unitInterval) :
    cdf (volume.restrict unitInterval) x = (x : ℝ) := by
  rw [cdf_uniform_unitInterval, max_eq_left x.2.1, min_eq_left x.2.2]

/-- Exact Bernstein image of the uniform Bernoulli variance profile $\sigma^2(t) = t(1 - t)$ for
$m \ge 1$ under standard Lean axioms:
$$B_m(\sigma^2; x) = \frac{m - 1}{m} x (1 - x).$$ -/
theorem bernsteinPosLinearMap_varianceWeightCdf_uniform {m : ℕ} (hm : 1 ≤ m)
    (x : unitInterval) :
    bernsteinPosLinearMap m
        (varianceWeightCdf (volume.restrict unitInterval)
          continuous_cdf_volume_restrict_unitInterval.continuousOn) x =
      (((m : ℝ) - 1) / m) * (x : ℝ) * (1 - (x : ℝ)) := by
  have hm_ne : m ≠ 0 := by omega
  have hm_real_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
  let idI : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ)
  have hvar_eq :
      varianceWeightCdf (volume.restrict unitInterval)
        continuous_cdf_volume_restrict_unitInterval.continuousOn = idI - idI ^ 2 := by
    ext t
    rw [varianceWeightCdf_apply, cdf_uniform_unitInterval_coe]
    simp [idI]
    ring
  have hcm := bernsteinPosLinearMap_centralMoment_two hm_ne x
  rw [PositiveLinearMap.centralMoment_two, bernsteinPosLinearMap_one,
    PositiveLinearMap.bernsteinPosLinearMap_id hm_ne] at hcm
  simp only [ContinuousMap.one_apply, ContinuousMap.restrict_apply, ContinuousMap.id_apply] at hcm
  have hsq : bernsteinPosLinearMap m (idI ^ 2) x =
      (x : ℝ) ^ 2 + (x : ℝ) * (1 - (x : ℝ)) / m := by
    dsimp [idI]
    linarith
  rw [hvar_eq, map_sub, ContinuousMap.sub_apply, hsq]
  have hid : bernsteinPosLinearMap m idI x = (x : ℝ) := by
    dsimp [idI]
    rw [PositiveLinearMap.bernsteinPosLinearMap_id hm_ne]
    simp
  rw [hid]
  field_simp
  ring

/-- Uniform-in-$x$ pointwise concentration inequality for the quadratic Bernstein estimator
$B_2(Y_n; x)$ of the uniform distribution on $[0, 1]$ at $x \in (0, 1)$ and $\delta > 0$, proved
under standard Lean axioms:
$$P\left(|B_2(Y_n; x) - x| \ge 4 x (1 - x) \delta\right) \le 2 e^{-n \tau(8 \delta) / 4}.$$ -/
theorem measureReal_abs_empiricalBernstein_two_sub_uniform_ge_le
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = volume.restrict unitInterval)
    {x : unitInterval} (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | 4 * ((x : ℝ) * (1 - (x : ℝ))) * δ ≤
        |empiricalBernstein 2 (fun r ↦ X r ω) x - (x : ℝ)|} ≤
      2 * Real.exp (-(Fintype.card κ : ℝ) * bennettRate (8 * δ) / 4) := by
  let _ := isProbabilityMeasure_uniform_unitInterval
  have hcont := continuous_cdf_volume_restrict_unitInterval
  have hth := measureReal_abs_empiricalBernstein_sub_ge_le_bernsteinVariance
    uniform_unitInterval_apply_self hcont h_indep h_meas h_law (by omega : 2 ≤ 2) hx0 hx1
    (by positivity : 0 < 8 * δ)
  have hvar2 := bernsteinPosLinearMap_varianceWeightCdf_uniform (by omega : 1 ≤ 2) x
  have hcdf_eq : cdfUnitInterval (volume.restrict unitInterval) hcont.continuousOn =
      ContinuousMap.restrict unitInterval (.id ℝ) := by
    ext t
    rw [cdfUnitInterval_apply, cdf_uniform_unitInterval_coe]
    simp
  have hbias0 :
      |bernsteinPosLinearMap 2 (cdfUnitInterval (volume.restrict unitInterval) hcont.continuousOn) x
        - cdf (volume.restrict unitInterval) x| = 0 := by
    rw [hcdf_eq, PositiveLinearMap.bernsteinPosLinearMap_id (by omega),
      cdf_uniform_unitInterval_coe]
    simp
  have hlhs_eq :
      (8 * δ) * bernsteinPosLinearMap 2 (varianceWeightCdf (volume.restrict unitInterval)
        hcont.continuousOn) x +
      |bernsteinPosLinearMap 2 (cdfUnitInterval (volume.restrict unitInterval) hcont.continuousOn) x
        - cdf (volume.restrict unitInterval) x| =
      4 * ((x : ℝ) * (1 - (x : ℝ))) * δ := by
    rw [hvar2, hbias0]
    ring
  have hq2 := bernsteinInteriorWeight_two (x : ℝ)
  have hrhs_eq :
      -(Fintype.card κ : ℝ) / bernsteinInteriorWeight 2 x *
        bernsteinPosLinearMap 2 (varianceWeightCdf (volume.restrict unitInterval)
          hcont.continuousOn) x * bennettRate (8 * δ) =
      -(Fintype.card κ : ℝ) * bennettRate (8 * δ) / 4 := by
    rw [hq2, hvar2]
    have h2_ne : 2 * (x : ℝ) * (1 - (x : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hx0.ne') (sub_pos.mpr hx1).ne'
    field_simp
    ring
  rw [hlhs_eq, cdf_uniform_unitInterval_coe, hrhs_eq] at hth
  exact hth

/-- Cubic-exponent upper bound
$2 e^{-n \tau(8 \delta) / 4} \le 2 \exp(-8 n \delta^2 (1 - \frac{8}{3} \delta))$ valid for every
$n \in \mathbb{N}$ and $\delta \ge 0$ (in particular $\delta \le 1 / 8$) under standard Lean
axioms. -/
theorem two_mul_exp_bennettRate_eight_mul_le_cubic (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    2 * Real.exp (-(n : ℝ) * bennettRate (8 * δ) / 4) ≤
      2 * Real.exp (-8 * (n : ℝ) * δ ^ 2 * (1 - 8 / 3 * δ)) := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  have hcub := cubic_le_bennettRate (by positivity : 0 ≤ 8 * δ)
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmul := mul_le_mul_of_nonneg_left hcub hn_nn
  linarith

/-- Combined explicit confidence-interval tail bound for $B_2(Y_n; x)$ under the uniform
distribution on $[0, 1]$ at $x \in (0, 1)$ and $\delta > 0$, proved under standard Lean axioms. -/
theorem measureReal_abs_empiricalBernstein_two_sub_uniform_ge_le_cubic
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = volume.restrict unitInterval)
    {x : unitInterval} (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | 4 * ((x : ℝ) * (1 - (x : ℝ))) * δ ≤
        |empiricalBernstein 2 (fun r ↦ X r ω) x - (x : ℝ)|} ≤
      2 * Real.exp (-8 * (Fintype.card κ : ℝ) * δ ^ 2 * (1 - 8 / 3 * δ)) :=
  (measureReal_abs_empiricalBernstein_two_sub_uniform_ge_le h_indep h_meas h_law hx0 hx1 hδ).trans
    (two_mul_exp_bennettRate_eight_mul_le_cubic (Fintype.card κ) hδ.le)

/-! ### Calibrated Pointwise Confidence Intervals for General $F$ -/

private lemma two_lt_two_mul_exp_one_third : (2 : ℝ) < 2 * Real.exp (1 / 3) := by
  have h1 : (1 : ℝ) < Real.exp (1 / 3) := Real.one_lt_exp_iff.mpr (by norm_num)
  linarith

/-- Strict positivity $0 < l_\alpha$ (`intervalQuantile α`) for every significance level
$\alpha \in (0, 2]$ under standard Lean axioms. -/
theorem intervalQuantile_pos_of_le_two {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    0 < intervalQuantile α :=
  intervalQuantile_pos hα0 (hα2.trans_lt two_lt_two_mul_exp_one_third)

/-- Unconditional existence of a Bernstein degree $m \ge 2$ ($m > 1$) simultaneously meeting both
pointwise variance and distribution-function approximation tolerances at $x \in [0, 1]$ whenever
$0 < F(x) < 1$, $\alpha \in (0, 2 e^{1 / 3})$, and $n \ge 1$, proved under standard Lean axioms. -/
theorem exists_cdfIntervalDegree (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval)
    (x : unitInterval) (hxF0 : 0 < cdf Q x) (hxF1 : cdf Q x < 1)
    (α : ℝ) (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, 2 ≤ m ∧
      |bernsteinPosLinearMap m (varianceWeightCdf Q hQ) x - varianceWeightCdf Q hQ x| ≤
        varianceWeightCdf Q hQ x / intervalQuantile α ^ 2 ∧
      |bernsteinPosLinearMap m (cdfUnitInterval Q hQ) x - cdf Q x| ≤
        Real.sqrt (varianceWeightCdf Q hQ x) * intervalQuantile α / Real.sqrt n := by
  have hs2_pos : 0 < varianceWeightCdf Q hQ x := by
    rw [varianceWeightCdf_apply]
    exact mul_pos hxF0 (sub_pos.mpr hxF1)
  have hl_pos : 0 < intervalQuantile α := intervalQuantile_pos hα0 hα
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hb1_pos : 0 < varianceWeightCdf Q hQ x / intervalQuantile α ^ 2 := by positivity
  have hb2_pos : 0 < Real.sqrt (varianceWeightCdf Q hQ x) * intervalQuantile α / Real.sqrt n := by
    positivity
  have htend1 : Tendsto
      (fun m : ℕ ↦ |bernsteinPosLinearMap m (varianceWeightCdf Q hQ) x - varianceWeightCdf Q hQ x|)
      atTop (𝓝 0) := by
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_bernsteinPosLinearMap (varianceWeightCdf Q hQ))
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) hnorm
    simpa [Real.norm_eq_abs] using
      (bernsteinPosLinearMap m (varianceWeightCdf Q hQ) - varianceWeightCdf Q hQ).norm_coe_le_norm x
  have htend2 : Tendsto
      (fun m : ℕ ↦ |bernsteinPosLinearMap m (cdfUnitInterval Q hQ) x - cdf Q x|)
      atTop (𝓝 0) := by
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_bernsteinPosLinearMap (cdfUnitInterval Q hQ))
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) hnorm
    simpa [Real.norm_eq_abs, cdfUnitInterval_apply] using
      (bernsteinPosLinearMap m (cdfUnitInterval Q hQ) - cdfUnitInterval Q hQ).norm_coe_le_norm x
  have hev1 := htend1.eventually (Iio_mem_nhds hb1_pos)
  have hev2 := htend2.eventually (Iio_mem_nhds hb2_pos)
  obtain ⟨m, hm2, h1, h2⟩ :=
    ((Filter.eventually_ge_atTop 2).and (hev1.and hev2)).exists
  exact ⟨m, hm2, h1.le, h2.le⟩

/-- Minimal Bernstein degree $m > 1$ ($m \ge 2$) simultaneously satisfying the variance and CDF
pointwise approximation conditions for the calibrated $(1 - \alpha)$-confidence interval at $x$,
defined under standard Lean axioms via `Nat.find`. -/
noncomputable def cdfIntervalMinDegree (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval)
    (x : unitInterval) (hxF0 : 0 < cdf Q x) (hxF1 : cdf Q x < 1)
    (α : ℝ) (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (n : ℕ) (hn : 1 ≤ n) : ℕ :=
  @Nat.find _ (Classical.decPred _)
    (exists_cdfIntervalDegree Q hQ x hxF0 hxF1 α hα0 hα n hn)

/-- Explicit unfolding of `cdfIntervalMinDegree`. -/
lemma cdfIntervalMinDegree_def (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval)
    (x : unitInterval) (hxF0 : 0 < cdf Q x) (hxF1 : cdf Q x < 1)
    (α : ℝ) (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (n : ℕ) (hn : 1 ≤ n) :
    cdfIntervalMinDegree Q hQ x hxF0 hxF1 α hα0 hα n hn =
      @Nat.find _ (Classical.decPred _)
        (exists_cdfIntervalDegree Q hQ x hxF0 hxF1 α hα0 hα n hn) := by
  rfl

/-- `cdfIntervalMinDegree` satisfies $2 \le m$ under standard Lean axioms. -/
theorem two_le_cdfIntervalMinDegree (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval)
    (x : unitInterval) (hxF0 : 0 < cdf Q x) (hxF1 : cdf Q x < 1)
    (α : ℝ) (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (n : ℕ) (hn : 1 ≤ n) :
    2 ≤ cdfIntervalMinDegree Q hQ x hxF0 hxF1 α hα0 hα n hn :=
  (@Nat.find_spec _ (Classical.decPred _)
    (exists_cdfIntervalDegree Q hQ x hxF0 hxF1 α hα0 hα n hn)).1

/-- `cdfIntervalMinDegree` strictly exceeds $1$ ($m > 1$) under standard Lean axioms. -/
theorem one_lt_cdfIntervalMinDegree (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval)
    (x : unitInterval) (hxF0 : 0 < cdf Q x) (hxF1 : cdf Q x < 1)
    (α : ℝ) (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (n : ℕ) (hn : 1 ≤ n) :
    1 < cdfIntervalMinDegree Q hQ x hxF0 hxF1 α hα0 hα n hn :=
  Nat.lt_of_succ_le (two_le_cdfIntervalMinDegree Q hQ x hxF0 hxF1 α hα0 hα n hn)

/-- `cdfIntervalMinDegree` satisfies the variance approximation bound
$|B_m(\sigma^2(F); x) - \sigma^2(F(x))| \le \sigma^2(F(x)) / l_\alpha^2$ under standard Lean
axioms. -/
theorem cdfIntervalMinDegree_spec_variance (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval)
    (x : unitInterval) (hxF0 : 0 < cdf Q x) (hxF1 : cdf Q x < 1)
    (α : ℝ) (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (n : ℕ) (hn : 1 ≤ n) :
    let m := cdfIntervalMinDegree Q hQ x hxF0 hxF1 α hα0 hα n hn
    |bernsteinPosLinearMap m (varianceWeightCdf Q hQ) x - varianceWeightCdf Q hQ x| ≤
      varianceWeightCdf Q hQ x / intervalQuantile α ^ 2 :=
  (@Nat.find_spec _ (Classical.decPred _)
    (exists_cdfIntervalDegree Q hQ x hxF0 hxF1 α hα0 hα n hn)).2.1

/-- `cdfIntervalMinDegree` satisfies the distribution-function bias bound
$|B_m(F; x) - F(x)| \le \sigma(F(x)) l_\alpha / \sqrt{n}$ under standard Lean axioms. -/
theorem cdfIntervalMinDegree_spec_cdf (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval)
    (x : unitInterval) (hxF0 : 0 < cdf Q x) (hxF1 : cdf Q x < 1)
    (α : ℝ) (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (n : ℕ) (hn : 1 ≤ n) :
    let m := cdfIntervalMinDegree Q hQ x hxF0 hxF1 α hα0 hα n hn
    |bernsteinPosLinearMap m (cdfUnitInterval Q hQ) x - cdf Q x| ≤
      Real.sqrt (varianceWeightCdf Q hQ x) * intervalQuantile α / Real.sqrt n :=
  (@Nat.find_spec _ (Classical.decPred _)
    (exists_cdfIntervalDegree Q hQ x hxF0 hxF1 α hα0 hα n hn)).2.2

/-- Minimality of `cdfIntervalMinDegree`: no integer $m' < \mathrm{cdfIntervalMinDegree}$ with
$m' \ge 2$ satisfies both the variance and CDF approximation tolerances, proved under standard Lean
axioms. -/
theorem cdfIntervalMinDegree_min (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval)
    (x : unitInterval) (hxF0 : 0 < cdf Q x) (hxF1 : cdf Q x < 1)
    (α : ℝ) (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (n : ℕ) (hn : 1 ≤ n) {m' : ℕ}
    (hm'_lt : m' < cdfIntervalMinDegree Q hQ x hxF0 hxF1 α hα0 hα n hn) (hm'2 : 2 ≤ m') :
    ¬ (|bernsteinPosLinearMap m' (varianceWeightCdf Q hQ) x - varianceWeightCdf Q hQ x| ≤
        varianceWeightCdf Q hQ x / intervalQuantile α ^ 2 ∧
      |bernsteinPosLinearMap m' (cdfUnitInterval Q hQ) x - cdf Q x| ≤
        Real.sqrt (varianceWeightCdf Q hQ x) * intervalQuantile α / Real.sqrt n) := by
  have hnot := @Nat.find_min _ (Classical.decPred _)
    (exists_cdfIntervalDegree Q hQ x hxF0 hxF1 α hα0 hα n hn) m' hm'_lt
  exact fun hboth ↦ hnot ⟨hm'2, hboth⟩

/-- Upper-bound characterization of `cdfIntervalMinDegree`: any degree $m \ge 2$ meeting both
pointwise approximation tolerances bounds `cdfIntervalMinDegree` from above under standard Lean
axioms. -/
theorem cdfIntervalMinDegree_le (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval)
    (x : unitInterval) (hxF0 : 0 < cdf Q x) (hxF1 : cdf Q x < 1)
    (α : ℝ) (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (n : ℕ) (hn : 1 ≤ n) {m : ℕ} (hm2 : 2 ≤ m)
    (hc1 : |bernsteinPosLinearMap m (varianceWeightCdf Q hQ) x - varianceWeightCdf Q hQ x| ≤
      varianceWeightCdf Q hQ x / intervalQuantile α ^ 2)
    (hc2 : |bernsteinPosLinearMap m (cdfUnitInterval Q hQ) x - cdf Q x| ≤
      Real.sqrt (varianceWeightCdf Q hQ x) * intervalQuantile α / Real.sqrt n) :
    cdfIntervalMinDegree Q hQ x hxF0 hxF1 α hα0 hα n hn ≤ m :=
  @Nat.find_min' _ (Classical.decPred _)
    (exists_cdfIntervalDegree Q hQ x hxF0 hxF1 α hα0 hα n hn) m ⟨hm2, hc1, hc2⟩

/-- Explicit non-asymptotic $(1 - \alpha)$-confidence interval for $F(x)$ at $x \in (0, 1)$ with
$0 < F(x) < 1$ and sample size $n \ge l_\alpha^2 / \sigma^2(F(x))$, valid at any degree $m \ge 2$
satisfying the variance and CDF approximation bounds under standard Lean axioms:
$$P\left(|B_m(Y_n; x) - F(x)| \ge \left(2 l_\alpha + \frac{1}{l_\alpha}\right)
  \frac{\sigma(F(x))}{\sqrt{n}}\right) \le \alpha.$$ -/
theorem measureReal_abs_empiricalBernstein_sub_ge_le_of_bias
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] [Fintype κ] [Nonempty κ]
    (hsupp : Q unitInterval = 1) (hcont : Continuous (cdf Q))
    {X : κ → Ω → ℝ} (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = Q)
    {x : unitInterval} (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1)
    (hxF0 : 0 < cdf Q x) (hxF1 : cdf Q x < 1)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (hn_large : intervalQuantile α ^ 2 /
      varianceWeightCdf Q hcont.continuousOn x ≤ (Fintype.card κ : ℝ))
    {m : ℕ} (hm : 2 ≤ m)
    (hc1 : |bernsteinPosLinearMap m (varianceWeightCdf Q hcont.continuousOn) x -
        varianceWeightCdf Q hcont.continuousOn x| ≤
      varianceWeightCdf Q hcont.continuousOn x / intervalQuantile α ^ 2)
    (hc2 : |bernsteinPosLinearMap m (cdfUnitInterval Q hcont.continuousOn) x - cdf Q x| ≤
      Real.sqrt (varianceWeightCdf Q hcont.continuousOn x) *
        intervalQuantile α / Real.sqrt (Fintype.card κ)) :
    P.real {ω | (2 * intervalQuantile α + 1 / intervalQuantile α) *
        Real.sqrt (varianceWeightCdf Q hcont.continuousOn x) / Real.sqrt (Fintype.card κ) ≤
        |empiricalBernstein m (fun r ↦ X r ω) x - cdf Q x|} ≤ α := by
  set s2 : ℝ := varianceWeightCdf Q hcont.continuousOn x
  set s : ℝ := Real.sqrt s2
  set l : ℝ := intervalQuantile α
  set n : ℝ := (Fintype.card κ : ℝ)
  set Bm_var : ℝ := bernsteinPosLinearMap m (varianceWeightCdf Q hcont.continuousOn) x
  have hs2_pos : 0 < s2 := by
    dsimp [s2]
    rw [varianceWeightCdf_apply]
    exact mul_pos hxF0 (sub_pos.mpr hxF1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs2_pos
  have hs_sq : s ^ 2 = s2 := Real.sq_sqrt hs2_pos.le
  have hl_pos : 0 < l := intervalQuantile_pos hα0 hα
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let ε : ℝ := l / (s * Real.sqrt n)
  have hε_pos : 0 < ε := div_pos hl_pos (mul_pos hs_pos hsqrt_n_pos)
  have hε_le_one : ε ≤ 1 := by
    rw [div_le_one (mul_pos hs_pos hsqrt_n_pos)]
    have hsq_le : l ^ 2 ≤ (s * Real.sqrt n) ^ 2 := by
      rw [mul_pow, hs_sq, Real.sq_sqrt hn_pos.le]
      linarith [(div_le_iff₀ hs2_pos).mp hn_large]
    nlinarith [mul_pos hs_pos hsqrt_n_pos]
  have hBm_var_nn : 0 ≤ Bm_var := by
    dsimp [Bm_var]
    have hnonneg_fn : 0 ≤ varianceWeightCdf Q hcont.continuousOn :=
      fun t ↦ varianceWeightCdf_nonneg Q hcont.continuousOn t
    exact (bernsteinPosLinearMap m).map_nonneg hnonneg_fn x
  have hBm_upper : Bm_var ≤ s2 + s2 / l ^ 2 := by
    have habs := (abs_le.mp hc1).2
    linarith
  have hBm_lower : s2 - s2 / l ^ 2 ≤ Bm_var := by
    have habs := (abs_le.mp hc1).1
    linarith
  have hwidth : ε * Bm_var +
      |bernsteinPosLinearMap m (cdfUnitInterval Q hcont.continuousOn) x - cdf Q x| ≤
      (2 * l + 1 / l) * s / Real.sqrt n := by
    have hmul_ε : ε * Bm_var ≤ ε * (s2 + s2 / l ^ 2) :=
      mul_le_mul_of_nonneg_left hBm_upper hε_pos.le
    have halg : ε * (s2 + s2 / l ^ 2) + s * l / Real.sqrt n =
        (2 * l + 1 / l) * s / Real.sqrt n := by
      dsimp [ε]
      rw [← hs_sq]
      have hl_ne : l ≠ 0 := hl_pos.ne'
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have hsn_ne : Real.sqrt n ≠ 0 := hsqrt_n_pos.ne'
      field_simp
      ring
    linarith
  have hsub :
      {ω | (2 * l + 1 / l) * s / Real.sqrt n ≤
        |empiricalBernstein m (fun r ↦ X r ω) x - cdf Q x|} ⊆
      {ω | ε * Bm_var +
        |bernsteinPosLinearMap m (cdfUnitInterval Q hcont.continuousOn) x - cdf Q x| ≤
        |empiricalBernstein m (fun r ↦ X r ω) x - cdf Q x|} :=
    fun ω hω ↦ hwidth.trans hω
  have hth := measureReal_abs_empiricalBernstein_sub_ge_le_bernsteinVariance
    hsupp hcont h_indep h_meas h_law hm hx0 hx1 hε_pos
  have hq_mem := bernsteinInteriorWeight_mem_Ioo hm hx0 hx1
  have hq_pos : 0 < bernsteinInteriorWeight m x := hq_mem.1
  have hq_le_one : bernsteinInteriorWeight m x ≤ 1 := hq_mem.2.le
  have htau_nn : 0 ≤ bennettRate ε := ProbabilityTheory.bennettRate_nonneg hε_pos.le
  have htau_ge : ε ^ 2 / 3 ≤ bennettRate ε := sq_div_three_le_bennettRate ⟨hε_pos.le, hε_le_one⟩
  have hnε2 : n * ε ^ 2 = l ^ 2 / s2 := by
    dsimp [ε]
    rw [div_pow, mul_pow, hs_sq, Real.sq_sqrt hn_pos.le]
    have hn_ne : n ≠ 0 := hn_pos.ne'
    have hs2_ne : s2 ≠ 0 := hs2_pos.ne'
    field_simp
  have hexp_lower : l ^ 2 / 3 - 1 / 3 ≤
      n / bernsteinInteriorWeight m x * Bm_var * bennettRate ε := by
    have hstep1 : n * Bm_var * bennettRate ε ≤
        n / bernsteinInteriorWeight m x * Bm_var * bennettRate ε := by
      have hn_le : n ≤ n / bernsteinInteriorWeight m x :=
        (le_div_iff₀ hq_pos).mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hn_le hBm_var_nn) htau_nn
    have hstep2 : n * Bm_var * (ε ^ 2 / 3) ≤ n * Bm_var * bennettRate ε :=
      mul_le_mul_of_nonneg_left htau_ge (mul_nonneg hn_pos.le hBm_var_nn)
    have hstep3 : l ^ 2 / 3 - 1 / 3 ≤ n * Bm_var * (ε ^ 2 / 3) := by
      have heq1 : n * Bm_var * (ε ^ 2 / 3) = (n * ε ^ 2 / 3) * Bm_var := by ring
      rw [heq1, hnε2]
      have hfac_nn : 0 ≤ l ^ 2 / s2 / 3 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hBm_lower hfac_nn
      have heq2 : (l ^ 2 / s2 / 3) * (s2 - s2 / l ^ 2) = l ^ 2 / 3 - 1 / 3 := by
        have hs2_ne : s2 ≠ 0 := hs2_pos.ne'
        have hl_ne : l ≠ 0 := hl_pos.ne'
        field_simp
      linarith
    linarith
  have hexp_le_alpha :
      2 * Real.exp (-n / bernsteinInteriorWeight m x * Bm_var * bennettRate ε) ≤ α := by
    have hneg : -n / bernsteinInteriorWeight m x * Bm_var * bennettRate ε ≤
        1 / 3 - l ^ 2 / 3 := by
      have : -n / bernsteinInteriorWeight m x * Bm_var * bennettRate ε =
          -(n / bernsteinInteriorWeight m x * Bm_var * bennettRate ε) := by ring
      linarith
    calc
      2 * Real.exp (-n / bernsteinInteriorWeight m x * Bm_var * bennettRate ε)
        ≤ 2 * Real.exp (1 / 3 - l ^ 2 / 3) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) zero_le_two
      _ = α := two_mul_exp_intervalQuantile_eq hα0 hα.le
  exact ((measureReal_mono hsub).trans hth).trans hexp_le_alpha

/-- Calibrated $(1 - \alpha)$-confidence interval for $F(x)$ at the minimal degree
`m = cdfIntervalMinDegree Q hcont.continuousOn x hxF0 hxF1 α hα0 hα (Fintype.card κ)
Fintype.card_pos`, proved under standard Lean axioms. -/
theorem measureReal_abs_empiricalBernstein_sub_ge_le
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] [Fintype κ] [Nonempty κ]
    (hsupp : Q unitInterval = 1) (hcont : Continuous (cdf Q))
    {X : κ → Ω → ℝ} (h_indep : iIndepFun X P) (h_meas : ∀ r, Measurable (X r))
    (h_law : ∀ r, P.map (X r) = Q)
    {x : unitInterval} (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1)
    (hxF0 : 0 < cdf Q x) (hxF1 : cdf Q x < 1)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    (hn_large : intervalQuantile α ^ 2 /
      varianceWeightCdf Q hcont.continuousOn x ≤ (Fintype.card κ : ℝ)) :
    let m := cdfIntervalMinDegree Q hcont.continuousOn x hxF0 hxF1 α hα0 hα
      (Fintype.card κ) Fintype.card_pos
    P.real {ω | (2 * intervalQuantile α + 1 / intervalQuantile α) *
        Real.sqrt (varianceWeightCdf Q hcont.continuousOn x) / Real.sqrt (Fintype.card κ) ≤
        |empiricalBernstein m (fun r ↦ X r ω) x - cdf Q x|} ≤ α :=
  measureReal_abs_empiricalBernstein_sub_ge_le_of_bias hsupp hcont h_indep h_meas h_law
    hx0 hx1 hxF0 hxF1 hα0 hα hn_large
    (two_le_cdfIntervalMinDegree Q hcont.continuousOn x hxF0 hxF1 α hα0 hα
      (Fintype.card κ) Fintype.card_pos)
    (cdfIntervalMinDegree_spec_variance Q hcont.continuousOn x hxF0 hxF1 α hα0 hα
      (Fintype.card κ) Fintype.card_pos)
    (cdfIntervalMinDegree_spec_cdf Q hcont.continuousOn x hxF0 hxF1 α hα0 hα
      (Fintype.card κ) Fintype.card_pos)

/-! ### Smoothness and Local-Constancy Degree Bounds -/

private lemma div_sqrt_rpow_eq (y : ℝ) (hy : 0 ≤ y) (m : ℕ) (β : ℝ) :
    (y / Real.sqrt m) ^ β = y ^ β / (m : ℝ) ^ (β / 2) := by
  rw [Real.div_rpow hy (Real.sqrt_nonneg m), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Nat.cast_nonneg m)]
  ring_nf

/-- Under the second-modulus Lipschitz condition
$\max(\omega_2(F; h), \omega_2(\sigma^2(F); h)) \le C h^\beta$ ($h \ge 0$), any degree $m \ge 2$
with $\frac{3}{2} C \frac{\sigma^\beta(x)}{m^{\beta / 2}} \le \frac{\sigma^2(F(x))}{l_\alpha^2}$ and
$\frac{3}{2} C \frac{\sigma^\beta(x)}{m^{\beta / 2}} \le \frac{\sigma(F(x)) l_\alpha}{\sqrt{n}}$
bounds `cdfIntervalMinDegree` from above under standard Lean axioms. -/
theorem cdfIntervalMinDegree_le_of_secondModulus_holder
    (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval)
    (x : unitInterval) (hxF0 : 0 < cdf Q x) (hxF1 : cdf Q x < 1)
    {C β : ℝ}
    (hholder : ∀ h : ℝ, 0 ≤ h →
      max ((cdfUnitInterval Q hQ).secondModulusOfContinuity h)
          ((varianceWeightCdf Q hQ).secondModulusOfContinuity h) ≤ C * h ^ β)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm2 : 2 ≤ m)
    (hdeg_var : (3 / 2 : ℝ) * C * (unitInterval.jacobiWeight x ^ β / (m : ℝ) ^ (β / 2)) ≤
      varianceWeightCdf Q hQ x / intervalQuantile α ^ 2)
    (hdeg_cdf : (3 / 2 : ℝ) * C * (unitInterval.jacobiWeight x ^ β / (m : ℝ) ^ (β / 2)) ≤
      Real.sqrt (varianceWeightCdf Q hQ x) * intervalQuantile α / Real.sqrt n) :
    cdfIntervalMinDegree Q hQ x hxF0 hxF1 α hα0 hα n hn ≤ m := by
  have hm1 : 1 ≤ m := by omega
  let step : ℝ := unitInterval.jacobiWeight x / Real.sqrt m
  have hstep_nn : 0 ≤ step := div_nonneg (unitInterval.jacobiWeight_nonneg x) (Real.sqrt_nonneg m)
  have hmax := hholder step hstep_nn
  have hpow : step ^ β = unitInterval.jacobiWeight x ^ β / (m : ℝ) ^ (β / 2) :=
    div_sqrt_rpow_eq _ (unitInterval.jacobiWeight_nonneg x) m β
  rw [hpow] at hmax
  have hc1 : |bernsteinPosLinearMap m (varianceWeightCdf Q hQ) x - varianceWeightCdf Q hQ x| ≤
      varianceWeightCdf Q hQ x / intervalQuantile α ^ 2 := by
    have hp := abs_bernsteinPosLinearMap_sub_le hm1 (varianceWeightCdf Q hQ) x
    have hm_le := (le_max_right _ _).trans hmax
    linarith
  have hc2 : |bernsteinPosLinearMap m (cdfUnitInterval Q hQ) x - cdf Q x| ≤
      Real.sqrt (varianceWeightCdf Q hQ x) * intervalQuantile α / Real.sqrt n := by
    have hp := abs_bernsteinPosLinearMap_sub_le hm1 (cdfUnitInterval Q hQ) x
    rw [cdfUnitInterval_apply] at hp
    have hm_le := (le_max_left _ _).trans hmax
    linarith
  exact cdfIntervalMinDegree_le Q hQ x hxF0 hxF1 α hα0 hα n hn hm2 hc1 hc2

/-- Exponential-localization sufficient condition for the CDF bias bound $|B_m(F; x) - F(x)| \le
\sigma(F(x)) l_\alpha / \sqrt{n}$ when $F(t) = c$ on $(a, b) \subseteq [0, 1]$ and $x \in (a, b)$
(where $\sigma(F(x)) = \sqrt{c (1 - c)}$), proved under standard Lean axioms. -/
theorem abs_bernsteinPosLinearMap_cdf_sub_le_of_locallyConstant
    (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval)
    {a b c : ℝ} (ha : 0 < a) (hb : b < 1)
    (hconst : ∀ t : unitInterval, (t : ℝ) ∈ Set.Ioo a b → cdf Q t = c)
    {x : unitInterval} (hxa : a < (x : ℝ)) (hxb : (x : ℝ) < b)
    {m n : ℕ} (hm : 0 < m) {α : ℝ}
    (hexp_cdf : ‖cdfUnitInterval Q hQ - ContinuousMap.const unitInterval c‖ *
        (Real.exp (-(m : ℝ) * unitInterval.bernoulliKL x a) +
          Real.exp (-(m : ℝ) * unitInterval.bernoulliKL x b)) ≤
      Real.sqrt (c * (1 - c)) * intervalQuantile α / Real.sqrt n) :
    |bernsteinPosLinearMap m (cdfUnitInterval Q hQ) x - cdf Q x| ≤
      Real.sqrt (varianceWeightCdf Q hQ x) * intervalQuantile α / Real.sqrt n := by
  have hx_eq : cdf Q x = c := hconst x ⟨hxa, hxb⟩
  have hvar_eq : varianceWeightCdf Q hQ x = c * (1 - c) := by
    rw [varianceWeightCdf_apply, hx_eq]
  have hloc := abs_bernsteinPosLinearMap_sub_le_exp hm ha hb c (cdfUnitInterval Q hQ)
    (fun t ht ↦ by rw [cdfUnitInterval_apply]; exact hconst t ht) hxa hxb
  rw [cdfUnitInterval_apply] at hloc
  rw [hvar_eq]
  exact hloc.trans hexp_cdf

/-- Logarithmic-degree upper bound on `cdfIntervalMinDegree` when $F(t) = c \in (0, 1)$ is locally
constant on $(a, b) \subseteq [0, 1]$ and $x \in (a, b)$, proved via Bernoulli relative-entropy
localization under standard Lean axioms. -/
theorem cdfIntervalMinDegree_le_of_locallyConstant
    (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval)
    {a b c : ℝ} (ha : 0 < a) (hb : b < 1)
    (hconst : ∀ t : unitInterval, (t : ℝ) ∈ Set.Ioo a b → cdf Q t = c)
    {x : unitInterval} (hxa : a < (x : ℝ)) (hxb : (x : ℝ) < b)
    (hxF0 : 0 < cdf Q x) (hxF1 : cdf Q x < 1)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.exp (1 / 3))
    {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm2 : 2 ≤ m)
    (hexp_var : ‖varianceWeightCdf Q hQ - ContinuousMap.const unitInterval (c * (1 - c))‖ *
        (Real.exp (-(m : ℝ) * unitInterval.bernoulliKL x a) +
          Real.exp (-(m : ℝ) * unitInterval.bernoulliKL x b)) ≤
      c * (1 - c) / intervalQuantile α ^ 2)
    (hexp_cdf : ‖cdfUnitInterval Q hQ - ContinuousMap.const unitInterval c‖ *
        (Real.exp (-(m : ℝ) * unitInterval.bernoulliKL x a) +
          Real.exp (-(m : ℝ) * unitInterval.bernoulliKL x b)) ≤
      Real.sqrt (c * (1 - c)) * intervalQuantile α / Real.sqrt n) :
    cdfIntervalMinDegree Q hQ x hxF0 hxF1 α hα0 hα n hn ≤ m := by
  have hm0 : 0 < m := by omega
  have hx_eq : cdf Q x = c := hconst x ⟨hxa, hxb⟩
  have hvar_eq : varianceWeightCdf Q hQ x = c * (1 - c) := by
    rw [varianceWeightCdf_apply, hx_eq]
  have hc1 : |bernsteinPosLinearMap m (varianceWeightCdf Q hQ) x - varianceWeightCdf Q hQ x| ≤
      varianceWeightCdf Q hQ x / intervalQuantile α ^ 2 := by
    have hloc := abs_bernsteinPosLinearMap_sub_le_exp hm0 ha hb (c * (1 - c))
      (varianceWeightCdf Q hQ)
      (fun t ht ↦ by rw [varianceWeightCdf_apply, hconst t ht]) hxa hxb
    refine hloc.trans ?_
    rw [hvar_eq]
    exact hexp_var
  have hc2 := abs_bernsteinPosLinearMap_cdf_sub_le_of_locallyConstant Q hQ ha hb hconst
    hxa hxb hm0 hexp_cdf
  exact cdfIntervalMinDegree_le Q hQ x hxF0 hxF1 α hα0 hα n hn hm2 hc1 hc2

end Papers.arxiv_2508_13931
