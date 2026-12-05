module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, "Function recovery and optimal
   sampling in the presence of nonuniform evaluation costs", arXiv:2502.10613,
   https://arxiv.org/abs/2502.10613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10613.SecondApproach

import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Source Statement Discrepancies

Formalizes explicit counterexamples on canonical `ApproxSpace` and `polyApproxSpace` carriers
under all standing paper assumptions for the three statement discrepancies documented in
`README.md#formalization-notes` (`CostFunctionsMCQMC2024-rev-v4-clean.tex`, `arXiv:2502.10613`):

1. **Section 3.1 (inline display after `\eqref{32C-today}`, line 409)**:
   `subdomainDiscreteStabilityConst` (`α`) need not satisfy `α ≤ discreteStabilityConst` (`α₀`)
   on proper subdomains `Ω ⊆ D`. For `𝒫 = ℙ₀` (`n = 1`) on `D = (-1, 1)` with uniform `ϱ`,
   `Ω = (-1/2, 1/2)`, `w ≡ 1`, `m = 1`, and `x₁ = 0`, we have `α₀ = 1 < √2 = α`.
2. **Section 4.1, Lemma 2 (`\label{lem:Remez}`, lines 566–595)**:
   the normalization factor `(1 - σ)^(-1/2)` of `Φ_i` is omitted from the stated upper bound
   `n (ρ_σ)^(n - 1)`. At `n = 1` (`𝒫 = ℙ₀`) for every `0 < σ < 1`,
   `ℛ(𝒫, L^2_ϱ(Ω), L^2_ϱ(D)) ≥ (1 - σ)^(-1/2) > 1 = 1 · (ρ_σ)^0`.
3. **Section 4.3, Theorem 4 (`\label{thm:second-approach}`, lines 715–725 & 763–767)**:
   at `α = 1 / 2`, the antiderivative `(1 - σ^(1/2 - α)) / (1/2 - α)` divides by zero and the
   true expected cost for `c(x) = (1 - x²)^(-1/2)` grows at least proportionally to
   `n (log n) log(3 n / ε)`, refuting `C_exp ≤ C n log(3 n / ε)` for any constant `C > 0`.

## Main declarations

* `Papers.arxiv_2502_10613.counterexample_subdomainDiscreteStabilityConst_gt`.
* `Papers.arxiv_2502_10613.counterexample_remezConst_gt_rpow_sub_one`.
* `Papers.arxiv_2502_10613.counterexample_secondApproach_half_log_factor`.

## Source correspondence

* `CostFunctionsMCQMC2024-rev-v4-clean.tex` (`arXiv:2502.10613`):
  - Section 3.1 (line 409): `counterexample_subdomainDiscreteStabilityConst_gt`.
  - Section 4.1 (`\label{lem:Remez}`, lines 566–595):
    `counterexample_remezConst_gt_rpow_sub_one`.
  - Section 4.3 (`\label{thm:second-approach}`, lines 715–725, 763–767):
    `counterexample_secondApproach_half_log_factor`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal ComplexConjugate InnerProductSpace Polynomial

namespace Papers.arxiv_2502_10613

section Counterexamples

local instance instIsProbUniformNegOneOneE :
    IsProbabilityMeasure (uniformMeasure (-1) 1) :=
  isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)

private lemma polyApproxSpace_one_eq_const (p : (polyApproxSpace 1 le_rfl).carrier) (x : ℝ) :
    p.1 x = p.1 0 := by
  obtain ⟨Q, hQ_deg, hQ_eval⟩ := (mem_polyApproxSpace_carrier_iff 1 le_rfl p.1).mp p.2
  rw [Polynomial.mem_degreeLE] at hQ_deg
  have hnat0 : Q.natDegree = 0 := Nat.le_zero.mp (Polynomial.natDegree_le_of_degree_le hQ_deg)
  rw [hQ_eval x, hQ_eval 0, Polynomial.eq_C_of_natDegree_eq_zero hnat0]
  simp

private lemma norm_toLp_polyApproxSpace_one (p : (polyApproxSpace 1 le_rfl).carrier) :
    ‖(polyApproxSpace 1 le_rfl).toLp p‖ = ‖p.1 0‖ := by
  have hsq := subdomainL2Norm_sq_eq_integral
    (hf := ((polyApproxSpace 1 le_rfl).memLp_two p.1 p.2).restrict Set.univ)
  rw [Measure.restrict_univ] at hsq
  have hcongr : ∫ x, Complex.normSq (p.1 x) ∂uniformMeasure (-1) 1 = Complex.normSq (p.1 0) := by
    simp_rw [polyApproxSpace_one_eq_const p]
    simp [integral_const]
  rw [hcongr, Complex.normSq_eq_norm_sq] at hsq
  rw [(polyApproxSpace 1 le_rfl).norm_toLp p, ← subdomainL2Norm_univ]
  nlinarith [subdomainL2Norm_nonneg p.1 Set.univ (uniformMeasure (-1) 1), norm_nonneg (p.1 0)]

private lemma norm_toSubdomainLp_polyApproxSpace_one {Ω : Set ℝ}
    (p : (polyApproxSpace 1 le_rfl).carrier) :
    ‖(polyApproxSpace 1 le_rfl).toSubdomainLp Ω p‖ =
      Real.sqrt ((uniformMeasure (-1) 1).real Ω) * ‖p.1 0‖ := by
  have hsq := subdomainL2Norm_sq_eq_integral
    (hf := ((polyApproxSpace 1 le_rfl).memLp_two p.1 p.2).restrict Ω)
  rw [← (polyApproxSpace 1 le_rfl).norm_toSubdomainLp Ω p] at hsq
  have hcongr : ∫ x in Ω, Complex.normSq (p.1 x) ∂uniformMeasure (-1) 1 =
      (uniformMeasure (-1) 1).real Ω * Complex.normSq (p.1 0) := by
    simp_rw [polyApproxSpace_one_eq_const p]
    rw [setIntegral_const, smul_eq_mul]
  rw [hcongr, Complex.normSq_eq_norm_sq] at hsq
  have hsq2 : (Real.sqrt ((uniformMeasure (-1) 1).real Ω) * ‖p.1 0‖) ^ 2 =
      (uniformMeasure (-1) 1).real Ω * ‖p.1 0‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
  have h1 : 0 ≤ ‖(polyApproxSpace 1 le_rfl).toSubdomainLp Ω p‖ := norm_nonneg _
  have h2 : 0 ≤ Real.sqrt ((uniformMeasure (-1) 1).real Ω) * ‖p.1 0‖ :=
    mul_nonneg (Real.sqrt_nonneg ((uniformMeasure (-1) 1).real Ω)) (norm_nonneg (p.1 0))
  nlinarith

/-- **Counterexample 1 (Section 3.1, line 409)**: For `𝒫 = ℙ₀` (`n = 1`) on `D = (-1, 1)` with
uniform measure `ϱ`, proper subdomain `Ω = (-1 / 2, 1 / 2)`, weight `w ≡ 1`, `m = 1`, and
`x = fun _ ↦ 0`, we have `α₀ = 1` and `α = √2`, so `α ≤ α₀` fails (`α₀ < α`). -/
theorem counterexample_subdomainDiscreteStabilityConst_gt :
    let P := polyApproxSpace 1 le_rfl
    let Ω : Set ℝ := Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)
    let w : ℝ → ℝ := fun _ ↦ 1
    let x : Fin 1 → ℝ := fun _ ↦ 0
    discreteStabilityConst P w x = 1 ∧
      subdomainDiscreteStabilityConst P Ω w x = Real.sqrt 2 ∧
      discreteStabilityConst P w x < subdomainDiscreteStabilityConst P Ω w x := by
  intro P Ω w x
  have hmeas_Ω : (uniformMeasure (-1) 1).real Ω = 1 / 2 := by
    rw [Measure.real, uniformMeasure_apply,
      Set.inter_eq_left.mpr
        (show Ω ⊆ Set.Ioc (-1) 1 from fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩),
      Real.volume_Ioo]
    norm_num [ENNReal.toReal_ofReal]
  have hα0 : discreteStabilityConst P w x = 1 := by
    have hset : {r : ℝ | ∃ p : P.carrier, ‖P.toLp p‖ = 1 ∧
        r = Real.sqrt ((1 / ((1 : ℕ) : ℝ)) *
          ∑ i : Fin 1, w (x i) * Complex.normSq (p.1 (x i)))} = {1} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.sum_univ_one]
      constructor
      · rintro ⟨p, hp1, rfl⟩
        rw [norm_toLp_polyApproxSpace_one p] at hp1
        simp [w, x, Complex.normSq_eq_norm_sq, hp1]
      · rintro rfl
        refine ⟨⟨fun _ ↦ (1 : ℂ), P.one_mem⟩, ?_, ?_⟩
        · rw [norm_toLp_polyApproxSpace_one]; simp
        · simp [w, x]
    rw [discreteStabilityConst_def, hset, csInf_singleton]
  have hα : subdomainDiscreteStabilityConst P Ω w x = Real.sqrt 2 := by
    have hset : {r : ℝ | ∃ p : P.carrier, ‖P.toSubdomainLp Ω p‖ = 1 ∧
        r = Real.sqrt ((1 / ((1 : ℕ) : ℝ)) *
          ∑ i : Fin 1, w (x i) * Complex.normSq (p.1 (x i)) * Ω.indicator 1 (x i))} =
        {Real.sqrt 2} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.sum_univ_one]
      constructor
      · rintro ⟨p, hp1, rfl⟩
        rw [norm_toSubdomainLp_polyApproxSpace_one p, hmeas_Ω] at hp1
        have hnorm_sq : ‖p.1 0‖ ^ 2 = 2 := by
          have hsq := congr_arg (fun t : ℝ ↦ t ^ 2) hp1
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), one_pow] at hsq
          linarith
        have hx0 : (0 : ℝ) ∈ Ω := ⟨by norm_num, by norm_num⟩
        simp [w, x, Set.indicator_of_mem hx0, Complex.normSq_eq_norm_sq, hnorm_sq]
      · rintro rfl
        let p₀ : P.carrier := ((Real.sqrt 2 : ℝ) : ℂ) • ⟨fun _ ↦ (1 : ℂ), P.one_mem⟩
        refine ⟨p₀, ?_, ?_⟩
        · rw [norm_toSubdomainLp_polyApproxSpace_one p₀, hmeas_Ω]
          have hp0_norm : ‖p₀.1 0‖ = Real.sqrt 2 := by
            simp [p₀, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          rw [hp0_norm, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          norm_num
        · have hx0 : (0 : ℝ) ∈ Ω := ⟨by norm_num, by norm_num⟩
          have hp0_nsq : Complex.normSq (p₀.1 0) = 2 := by
            simp [p₀, Complex.normSq_ofReal]
          simp [w, x, Set.indicator_of_mem hx0, hp0_nsq]
    rw [subdomainDiscreteStabilityConst_def, hset, csInf_singleton]
  have hlt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  exact ⟨hα0, hα, by linarith⟩

/-- **Counterexample 2 (Section 4.1, Lemma 2, lines 566–595)**:
At `n = 1` (`𝒫 = ℙ₀`) and `Ω = (-(1 - σ), 1 - σ)` for any `0 < σ < 1`, the constant function
`p(x) = (1 - σ)^(-1/2)` has `‖p‖_{L²_ϱ(Ω)} = 1` and
`‖p‖_{L²_ϱ(D)} = ‖p‖_{L^∞_ϱ(D)} = (1 - σ)^(-1/2)`,
so `ℛ(𝒫, L²_ϱ(Ω), L²_ϱ(D)) ≥ (1 - σ)^(-1/2) > 1 = 1 · (ρ_σ)^(1 - 1)`. -/
theorem counterexample_remezConst_gt_rpow_sub_one {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    let P := polyApproxSpace 1 le_rfl
    let Ω : Set ℝ := Set.Ioo (-(1 - σ)) (1 - σ)
    (Real.sqrt (1 - σ))⁻¹ ≤ remezConst P Ω 2 2 ∧
      (Real.sqrt (1 - σ))⁻¹ ≤ remezConst P Ω ⊤ 2 ∧
      (1 : ℝ) * (rhoSigma σ) ^ (1 - 1 : ℕ) < remezConst P Ω 2 2 := by
  intro P Ω
  have ha : 0 < 1 - σ := sub_pos.mpr hσ1
  have hmeas_Ω : (uniformMeasure (-1) 1).real Ω = 1 - σ := by
    rw [Measure.real, uniformMeasure_apply,
      Set.inter_eq_left.mpr
        (show Ω ⊆ Set.Ioc (-1) 1 from fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩),
      Real.volume_Ioo]
    have hnum : (1 - σ) - -(1 - σ) = 2 * (1 - σ) := by ring
    rw [hnum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by linarith)]
    ring
  let c₀ : ℝ := (Real.sqrt (1 - σ))⁻¹
  let p₀ : P.carrier := (c₀ : ℂ) • ⟨fun _ ↦ (1 : ℂ), P.one_mem⟩
  have hp₀_val : ∀ x : ℝ, p₀.1 x = (c₀ : ℂ) := fun _ ↦ by simp [p₀]
  have hp₀_sub : (eLpNorm p₀.1 2 ((uniformMeasure (-1) 1).restrict Ω)).toReal = 1 := by
    rw [← subdomainL2Norm_def, ← P.norm_toSubdomainLp Ω p₀,
      norm_toSubdomainLp_polyApproxSpace_one p₀, hmeas_Ω]
    have hp0_norm : ‖p₀.1 0‖ = c₀ := by simp [hp₀_val 0, c₀]
    rw [hp0_norm]
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr ha).ne'
  have hp₀_l2 : (eLpNorm p₀.1 2 (uniformMeasure (-1) 1)).toReal = c₀ := by
    rw [← P.norm_toLp p₀, norm_toLp_polyApproxSpace_one p₀]
    simp [hp₀_val 0, c₀]
  have hp₀_linf : (eLpNorm p₀.1 ⊤ (uniformMeasure (-1) 1)).toReal = c₀ := by
    have hfun : p₀.1 = fun _ : ℝ ↦ (c₀ : ℂ) := funext hp₀_val
    rw [hfun, eLpNorm_const _ (by norm_num : (⊤ : ℝ≥0∞) ≠ 0)
      (IsProbabilityMeasure.ne_zero (uniformMeasure (-1) 1))]
    simp [c₀]
  obtain ⟨hbdd2, hbddInf, _, _⟩ := remezConst_polyApproxSpace_le 1 le_rfl hσ0 hσ1
  have hge2 : c₀ ≤ remezConst P Ω 2 2 :=
    le_csSup hbdd2 ⟨p₀, by linarith, by linarith, hp₀_l2.symm⟩
  have hgeInf : c₀ ≤ remezConst P Ω ⊤ 2 :=
    le_csSup hbddInf ⟨p₀, by linarith, by linarith, hp₀_linf.symm⟩
  have hc₀_gt1 : 1 < c₀ := by
    rw [one_lt_inv₀ (Real.sqrt_pos.mpr ha), Real.sqrt_lt' zero_lt_one]
    linarith
  simp only [Nat.sub_self, pow_zero, mul_one]
  exact ⟨hge2, hgeInf, hc₀_gt1.trans_le hge2⟩

private lemma integral_Ioo_one_sub_inv_eq_neg_log_err {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∫ x in Set.Ioo (0 : ℝ) (1 - σ), (1 - x) ^ (-1 : ℝ) = -Real.log σ := by
  have ha : 0 < 1 - σ := sub_pos.mpr hσ1
  have hcont : ContinuousOn (fun t : ℝ ↦ -Real.log (1 - t)) (Set.Icc (0 : ℝ) (1 - σ)) := by
    refine ContinuousOn.neg (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) ?_)
    intro t ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.2]
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 - σ),
      HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) ((1 - x) ^ (-1 : ℝ)) x := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    refine (hd1.log h1x.ne').neg.congr_deriv ?_
    rw [Real.rpow_neg_one]; field_simp [h1x.ne']
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    ha.le hcont hderiv (fun x hx ↦ Real.rpow_nonneg (by linarith [hx.2]) _)
  rw [intervalIntegral.integral_of_le ha.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  have hval : -Real.log (1 - (1 - σ)) - -Real.log (1 - 0) = -Real.log σ := by
    simp [sub_sub_cancel]
  rwa [hval] at hftc

private lemma sigmaOpt_le_inv_sq {n : ℕ} (hn : 1 ≤ n) : sigmaOpt n ≤ ((n : ℝ) ^ 2)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2_lt1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
  have ht_le1 : Real.log 2 * (n : ℝ)⁻¹ ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) hlog2_lt1).trans
      (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn))
  have hexp_le : (2 : ℝ) ^ ((n : ℝ)⁻¹) - 1 ≤ 2 * (n : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    set t := Real.log 2 * (n : ℝ)⁻¹
    have ht0 : 0 ≤ t := by positivity
    have h1 := Real.exp_bound (x := t) (n := 2)
      (by rw [abs_of_nonneg ht0]; exact ht_le1) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h1
    rw [sq_abs] at h1
    norm_num [Nat.factorial] at h1
    have hsq_le : t ^ 2 ≤ t := by nlinarith
    have h2 : Real.exp t - 1 ≤ 2 * t := by linarith [(abs_le.mp h1).2]
    nlinarith [inv_nonneg.mpr hn_pos.le]
  have hge1 : 1 ≤ (2 : ℝ) ^ ((n : ℝ)⁻¹) :=
    Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by positivity)
  have hsq : ((2 : ℝ) ^ ((n : ℝ)⁻¹) - 1) ^ 2 ≤ (2 * (n : ℝ)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hexp_le 2
  rw [sigmaOpt_def]
  calc ((2 : ℝ) ^ ((n : ℝ)⁻¹) - 1) ^ 2 / 16
      ≤ (2 * (n : ℝ)⁻¹) ^ 2 / 16 := div_le_div_of_nonneg_right hsq (by norm_num)
    _ = (1 / 4 : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by ring
    _ ≤ ((n : ℝ) ^ 2)⁻¹ := by nlinarith [inv_nonneg.mpr (sq_nonneg (n : ℝ))]

/-- **Counterexample 3 (Section 4.3, Theorem 4, lines 715–725)**:
At `α = 1 / 2` with the cost function `c(x) = (1 - x²)^(-1/2)` on `(-1, 1)` (satisfying all
standing assumptions `c(x) ≥ 0` and `c(x) ≤ 1 · (1 - x²)^(-1/2)`), for every constant `C > 0`
there exists `n ≥ 1` (with `n ≥ log(2) / log(1 + √8)`) and `0 < ε < 1` such that the expected
evaluation cost `expectedCost c (samplingMeasure ϱ (secondApproachDensity n)) m` strictly exceeds
`C * n * log(3 n / ε)`. -/
theorem counterexample_secondApproach_half_log_factor {C : ℝ} (hC : 0 < C) :
    let c : ℝ → ℝ :=
      fun x ↦ Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun t ↦ (1 - t ^ 2) ^ (-(1 / 2 : ℝ))) x
    (∀ y, 0 ≤ c y) ∧
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, c x ≤ 1 * (1 - x ^ 2) ^ (-(1 / 2 : ℝ))) ∧
    ∃ (n : ℕ) (hn : 1 ≤ n),
      Real.log 2 / Real.log (1 + Real.sqrt 8) ≤ (n : ℝ) ∧
      ∃ (ε : ℝ), 0 < ε ∧ ε < 1 ∧
        let P := polyApproxSpace n hn
        let Ω : Set ℝ := Set.Ioo (-(1 - sigmaOpt n)) (1 - sigmaOpt n)
        let v : ℝ → ℝ := secondApproachDensity n
        let m : ℕ := Nat.ceil (8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
          Real.log (3 * (P.dim : ℝ) / ε))
        C * (n : ℝ) * Real.log (3 * (n : ℝ) / ε) <
          expectedCost c (samplingMeasure (uniformMeasure (-1) 1) v) m := by
  intro c
  refine ⟨fun y ↦
      Set.indicator_nonneg (fun t ht ↦ Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _) y,
    fun x hx ↦ by simp [c, Set.indicator_of_mem hx], ?_⟩
  let N₀ : ℕ := max 3 (Nat.ceil (Real.exp (Real.pi * C)))
  refine ⟨N₀, by omega, ?_, 1 / 2, by norm_num, by norm_num, ?_⟩
  · have hN3 : (3 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_max_left 3 _
    have hlog2_lt1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have hden_gt1 : 1 ≤ Real.log (1 + Real.sqrt 8) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have hsq : (2 : ℝ) ^ 2 ≤ (Real.sqrt 8) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]; norm_num
      have h2_le : (2 : ℝ) ≤ Real.sqrt 8 := by nlinarith [Real.sqrt_nonneg 8]
      have hexp3 : Real.exp 1 ≤ 3 := by
        have h1 := Real.add_one_le_exp (-(1 / 10 : ℝ))
        have hle10 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
          rw [show (1 / 10 : ℝ) = -(-(1 / 10 : ℝ)) by norm_num, Real.exp_neg,
            inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith
        have hpow : Real.exp 1 = (Real.exp (1 / 10 : ℝ)) ^ 10 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hpow]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le hle10 10).trans (by norm_num)
      linarith
    have hdiv_le1 : Real.log 2 / Real.log (1 + Real.sqrt 8) ≤ 1 :=
      (div_le_one (by linarith)).mpr (hlog2_lt1.trans hden_gt1)
    linarith
  · intro P Ω v m
    have hn : 1 ≤ N₀ := by omega
    have hσ0 : 0 < sigmaOpt N₀ := sigmaOpt_pos hn
    have hσ16 : sigmaOpt N₀ ≤ 1 / 16 := sigmaOpt_le_one_sixteenth hn
    let σ := sigmaOpt N₀
    have ha : 0 < 1 - σ := by linarith
    have hv_meas : Measurable v := measurable_secondApproachDensity N₀
    have hv_nn : ∀ y, 0 ≤ v y := secondApproachDensity_nonneg N₀
    have hv_int : ∫ y, v y ∂uniformMeasure (-1) 1 = 1 := integral_secondApproachDensity hn
    have hΩ_sub : Ω ⊆ Set.Ioo (-1 : ℝ) 1 := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hv_pos_Ω : ∀ᵐ y ∂((uniformMeasure (-1) 1).restrict Ω), 0 < v y := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      have hy_div : y / (1 - σ) ∈ Set.Ioo (-1 : ℝ) 1 := by
        rw [Set.mem_Ioo, lt_div_iff₀ ha, div_lt_iff₀ ha]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h1t : 0 < 1 - (y / (1 - σ)) ^ 2 := by nlinarith [hy_div.1, hy_div.2]
      simp only [v, secondApproachDensity_def, chebyshevArcsineDensity_def,
        Set.indicator_of_mem hy_div, σ]
      positivity
    have hκw_fin : essSup (fun y ↦ ENNReal.ofReal (weightFn v y * subdomainChristoffelFun P Ω y))
        ((uniformMeasure (-1) 1).restrict Ω) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 * (N₀ : ℝ)))
        (essSup_le_of_ae_le (ENNReal.ofReal (2 * (N₀ : ℝ))) ?_)
      change ∀ᵐ y ∂((uniformMeasure (-1) 1).restrict Ω),
        ENNReal.ofReal (weightFn v y * subdomainChristoffelFun P Ω y) ≤
          ENNReal.ofReal (2 * (N₀ : ℝ))
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Filter.Eventually.of_forall fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
      have hy_div : y / (1 - σ) ∈ Set.Ioo (-1 : ℝ) 1 := by
        rw [Set.mem_Ioo, lt_div_iff₀ ha, div_lt_iff₀ ha]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h1t : 0 < 1 - (y / (1 - σ)) ^ 2 := by nlinarith [hy_div.1, hy_div.2]
      have hs_ne : Real.sqrt (1 - (y / (1 - σ)) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
      have hw_eq : weightFn v y =
          (1 / 2 : ℝ) * (1 - σ) * Real.pi * Real.sqrt (1 - (y / (1 - σ)) ^ 2) := by
        rw [weightFn_def]
        simp only [v, secondApproachDensity_def, chebyshevArcsineDensity_def,
          Set.indicator_of_mem hy_div, σ]
        set s := Real.sqrt (1 - (y / (1 - σ)) ^ 2)
        field_simp [ha.ne', Real.pi_pos.ne', hs_ne]
      have hK_le : subdomainChristoffelFun P Ω y ≤
          (1 - σ)⁻¹ * (4 * (N₀ : ℝ) / (Real.pi * (1 - (y / (1 - σ)) ^ 2) ^ (1 / 2 : ℝ))) :=
        (subdomainChristoffelFun_polyApproxSpace_Ioo_le N₀ hn hσ0.le (by linarith) y).trans
          (mul_le_mul_of_nonneg_left (christoffelFun_polyApproxSpace_le_envelope N₀ hn hy_div)
            (inv_nonneg.mpr ha.le))
      rw [← Real.sqrt_eq_rpow] at hK_le
      rw [hw_eq]
      set s := Real.sqrt (1 - (y / (1 - σ)) ^ 2)
      calc (1 / 2 : ℝ) * (1 - σ) * Real.pi * s * subdomainChristoffelFun P Ω y
          ≤ (1 / 2 : ℝ) * (1 - σ) * Real.pi * s *
              ((1 - σ)⁻¹ * (4 * (N₀ : ℝ) / (Real.pi * s))) :=
            mul_le_mul_of_nonneg_left hK_le (by positivity)
        _ = 2 * (N₀ : ℝ) := by
            field_simp [ha.ne', Real.pi_pos.ne', hs_ne]; norm_num
    have hm_ge : 8 * (N₀ : ℝ) * Real.log (3 * (N₀ : ℝ) / (1 / 2 : ℝ)) ≤ (m : ℝ) := by
      have hn_le_κw := dim_le_subdomainWeightedChristoffelConst_polyApproxSpace
        N₀ hn hσ0.le (by linarith) hv_meas hv_nn hv_int hv_pos_Ω hκw_fin
      have hdim_eq : (P.dim : ℝ) = (N₀ : ℝ) := by exact_mod_cast polyApproxSpace_dim N₀ hn
      have hlog_pos : 0 < Real.log (3 * (N₀ : ℝ) / (1 / 2 : ℝ)) := by
        have hn1 : (1 : ℝ) ≤ (N₀ : ℝ) := Nat.one_le_cast.mpr hn
        refine Real.log_pos ?_; linarith
      calc 8 * (N₀ : ℝ) * Real.log (3 * (N₀ : ℝ) / (1 / 2 : ℝ))
          ≤ 8 * subdomainWeightedChristoffelConst P Ω (weightFn v) *
              Real.log (3 * (P.dim : ℝ) / (1 / 2 : ℝ)) := by
            rw [hdim_eq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hn_le_κw (by norm_num)) hlog_pos.le
        _ ≤ (m : ℝ) := Nat.le_ceil _
    have hpt_lb : ∀ x ∈ Set.Ioo (0 : ℝ) (1 - σ),
        Real.pi⁻¹ * (1 - x) ^ (-1 : ℝ) ≤ c x / weightFn v x := by
      intro x hx
      have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx_div : x / (1 - σ) ∈ Set.Ioo (-1 : ℝ) 1 := by
        rw [Set.mem_Ioo, lt_div_iff₀ ha, div_lt_iff₀ ha]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx_Ioo.1, hx_Ioo.2]
      have h1t2 : 0 < 1 - (x / (1 - σ)) ^ 2 := by nlinarith [hx_div.1, hx_div.2]
      have hc_ge : (Real.sqrt 2)⁻¹ * (1 - x) ^ (-(1 / 2 : ℝ)) ≤ c x := by
        simp only [c, Set.indicator_of_mem hx_Ioo]
        have hprod : 1 - x ^ 2 ≤ 2 * (1 - x) := by nlinarith [hx.1, hx.2]
        rw [Real.rpow_neg h1x2.le, Real.rpow_neg h1x.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          ← mul_inv]
        refine inv_anti₀ (Real.sqrt_pos.mpr h1x2) ?_
        rw [← Real.sqrt_mul zero_le_two]
        exact Real.sqrt_le_sqrt hprod
      have hv_ge : (Real.sqrt 2 / Real.pi) * (1 - x) ^ (-(1 / 2 : ℝ)) ≤ (weightFn v x)⁻¹ := by
        rw [weightFn_def, inv_inv]
        simp only [v, secondApproachDensity_def, chebyshevArcsineDensity_def,
          Set.indicator_of_mem hx_div, σ]
        have ht_le : 1 - (x / (1 - σ)) ^ 2 ≤ 2 * (1 - x) / (1 - σ) := by
          have h1 : 1 - (x / (1 - σ)) ^ 2 = (1 - x / (1 - σ)) * (1 + x / (1 - σ)) := by ring
          have h2 : 1 + x / (1 - σ) ≤ 2 := by
            have hle1 : x / (1 - σ) ≤ 1 := (div_le_one ha).mpr hx.2.le
            linarith
          have h3 : 0 ≤ 1 - x / (1 - σ) := sub_nonneg.mpr ((div_le_one ha).mpr hx.2.le)
          have h4 : 1 - x / (1 - σ) = (1 - σ - x) / (1 - σ) := by field_simp [ha.ne']
          have h5 : (1 - σ - x) / (1 - σ) ≤ (1 - x) / (1 - σ) :=
            div_le_div_of_nonneg_right (by linarith) ha.le
          have hmul := mul_le_mul h5 h2
            (add_nonneg zero_le_one (div_nonneg hx.1.le ha.le)) (div_nonneg h1x.le ha.le)
          calc 1 - (x / (1 - σ)) ^ 2
              = ((1 - σ - x) / (1 - σ)) * (1 + x / (1 - σ)) := by rw [h1, h4]
            _ ≤ ((1 - x) / (1 - σ)) * 2 := hmul
            _ = 2 * (1 - x) / (1 - σ) := by ring
        have hsqrt_le : Real.sqrt (1 - (x / (1 - σ)) ^ 2) ≤
            Real.sqrt 2 * Real.sqrt (1 - x) * (Real.sqrt (1 - σ))⁻¹ := by
          calc Real.sqrt (1 - (x / (1 - σ)) ^ 2)
              ≤ Real.sqrt (2 * (1 - x) / (1 - σ)) := Real.sqrt_le_sqrt ht_le
            _ = Real.sqrt 2 * Real.sqrt (1 - x) * (Real.sqrt (1 - σ))⁻¹ := by
                rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, div_eq_mul_inv]
        have hden_pos : 0 < Real.pi * Real.sqrt (1 - (x / (1 - σ)) ^ 2) := by positivity
        have hden_le : Real.pi * Real.sqrt (1 - (x / (1 - σ)) ^ 2) ≤
            Real.pi * Real.sqrt 2 * Real.sqrt (1 - x) * (Real.sqrt (1 - σ))⁻¹ := by
          calc Real.pi * Real.sqrt (1 - (x / (1 - σ)) ^ 2)
              ≤ Real.pi * (Real.sqrt 2 * Real.sqrt (1 - x) * (Real.sqrt (1 - σ))⁻¹) :=
                mul_le_mul_of_nonneg_left hsqrt_le Real.pi_pos.le
            _ = Real.pi * Real.sqrt 2 * Real.sqrt (1 - x) * (Real.sqrt (1 - σ))⁻¹ := by ring
        have hinv_ge : (Real.pi * Real.sqrt 2 * Real.sqrt (1 - x) * (Real.sqrt (1 - σ))⁻¹)⁻¹ ≤
            (Real.pi * Real.sqrt (1 - (x / (1 - σ)) ^ 2))⁻¹ :=
          inv_anti₀ hden_pos hden_le
        have hsqrt_a : Real.sqrt (1 - σ) ≤ 1 := by
          rw [Real.sqrt_le_iff]; exact ⟨zero_le_one, by linarith⟩
        calc (Real.sqrt 2 / Real.pi) * (1 - x) ^ (-(1 / 2 : ℝ))
            = (2 * (1 - σ)⁻¹ * (Real.pi * Real.sqrt 2 * Real.sqrt (1 - x) *
                (Real.sqrt (1 - σ))⁻¹)⁻¹) * Real.sqrt (1 - σ) := by
              rw [Real.rpow_neg h1x.le, ← Real.sqrt_eq_rpow]
              field_simp [ha.ne', Real.pi_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
                (Real.sqrt_pos.mpr h1x).ne', (Real.sqrt_pos.mpr ha).ne']
              rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt ha.le]
          _ ≤ (2 * (1 - σ)⁻¹ * (Real.pi * Real.sqrt 2 * Real.sqrt (1 - x) *
                (Real.sqrt (1 - σ))⁻¹)⁻¹) * 1 :=
              mul_le_mul_of_nonneg_left hsqrt_a (by positivity)
          _ ≤ 2 * (1 - σ)⁻¹ * (Real.pi * Real.sqrt (1 - (x / (1 - σ)) ^ 2))⁻¹ := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left hinv_ge (by positivity)
      calc Real.pi⁻¹ * (1 - x) ^ (-1 : ℝ)
          = ((Real.sqrt 2)⁻¹ * (1 - x) ^ (-(1 / 2 : ℝ))) *
              ((Real.sqrt 2 / Real.pi) * (1 - x) ^ (-(1 / 2 : ℝ))) := by
            have hadd : (1 - x) ^ (-(1 / 2 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) =
                (1 - x) ^ (-1 : ℝ) := by
              rw [← Real.rpow_add h1x]; norm_num
            calc Real.pi⁻¹ * (1 - x) ^ (-1 : ℝ)
                = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2 / Real.pi)) *
                    ((1 - x) ^ (-(1 / 2 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ))) := by
                  rw [hadd]; field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
              _ = ((Real.sqrt 2)⁻¹ * (1 - x) ^ (-(1 / 2 : ℝ))) *
                    ((Real.sqrt 2 / Real.pi) * (1 - x) ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ c x * (weightFn v x)⁻¹ :=
            mul_le_mul hc_ge hv_ge (by positivity) (le_trans (by positivity) hc_ge)
        _ = c x / weightFn v x := (div_eq_mul_inv _ _).symm
    have hint_ge : (1 / (2 * Real.pi)) * (-Real.log σ) ≤
        ∫ x in {x | 0 < v x}, c x / weightFn v x ∂uniformMeasure (-1) 1 := by
      rw [uniformMeasure_eq_smul, Measure.restrict_smul, MeasureTheory.integral_smul_measure,
        show (ENNReal.ofReal (1 - -1))⁻¹.toReal = (1 / 2 : ℝ) by
          rw [show (1 : ℝ) - -1 = 2 by norm_num, ← ENNReal.ofReal_inv_of_pos (by norm_num),
            ENNReal.toReal_ofReal (by norm_num)]; norm_num,
        smul_eq_mul, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have hsub_pos : {x | 0 < v x} = Ω := by
        ext x
        by_cases hx : x ∈ Ω
        · refine iff_of_true ?_ hx
          have hx' : x ∈ Set.Ioo (-(1 - sigmaOpt N₀)) (1 - sigmaOpt N₀) := hx
          have hx_div : x / (1 - sigmaOpt N₀) ∈ Set.Ioo (-1 : ℝ) 1 := by
            rw [Set.mem_Ioo, lt_div_iff₀ ha, div_lt_iff₀ ha]
            exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
          have h1t : 0 < 1 - (x / (1 - sigmaOpt N₀)) ^ 2 := by nlinarith [hx_div.1, hx_div.2]
          simp only [Set.mem_ofPred_eq, v, secondApproachDensity_def, chebyshevArcsineDensity_def,
            Set.indicator_of_mem hx_div]
          positivity
        · refine iff_of_false ?_ hx
          have hx' : x ∉ Set.Ioo (-(1 - sigmaOpt N₀)) (1 - sigmaOpt N₀) := hx
          have hx_div : x / (1 - sigmaOpt N₀) ∉ Set.Ioo (-1 : ℝ) 1 := by
            rw [Set.mem_Ioo, lt_div_iff₀ ha, div_lt_iff₀ ha]
            intro hmem; apply hx'; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
          simp only [Set.mem_ofPred_eq, v, secondApproachDensity_def, chebyshevArcsineDensity_def,
            Set.indicator_of_notMem hx_div, mul_zero, lt_self_iff_false, not_false_eq_true]
      rw [Measure.restrict_restrict (measurableSet_lt measurable_const hv_meas),
        hsub_pos, Set.inter_eq_left.mpr hΩ_sub]
      have hsub_half : Set.Ioo (0 : ℝ) (1 - σ) ⊆ Ω := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
      have hdom_int : IntegrableOn (fun x : ℝ ↦ Real.pi⁻¹ * (1 - x) ^ (-1 : ℝ))
          (Set.Ioo (0 : ℝ) (1 - σ)) volume := by
        have hcont : ContinuousOn (fun t : ℝ ↦ -Real.log (1 - t)) (Set.Icc (0 : ℝ) (1 - σ)) :=
          ContinuousOn.neg (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
            fun t ht ↦ by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.2])
        have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 - σ),
            HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) ((1 - x) ^ (-1 : ℝ)) x := by
          intro x hx
          have h1x : 0 < 1 - x := by linarith [hx.2]
          refine (((hasDerivAt_id x).const_sub (1 : ℝ)).log h1x.ne').neg.congr_deriv ?_
          simp only [id_eq]
          rw [Real.rpow_neg_one]; field_simp [h1x.ne']
        exact ((_root_.intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv
          (fun x hx ↦ Real.rpow_nonneg (by linarith [hx.2]) _)).mono_set
            Set.Ioo_subset_Ioc_self).const_mul _
      have hint_c : IntegrableOn (fun x : ℝ ↦ c x / weightFn v x) Ω volume := by
        let M : ℝ := 2 * σ ^ (-(1 / 2 : ℝ)) / ((1 - σ) ^ (1 / 2 : ℝ) * Real.pi)
        have hint_pos1 : IntegrableOn (fun x : ℝ ↦ (1 - σ - x) ^ (-(1 / 2 : ℝ)))
            (Set.Ioo (0 : ℝ) (1 - σ)) volume := by
          have hcont : ContinuousOn (fun t : ℝ ↦ -(2 * Real.sqrt (1 - σ - t)))
              (Set.Icc (0 : ℝ) (1 - σ)) :=
            ContinuousOn.neg
              (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).sqrt))
          have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 - σ),
              HasDerivAt (fun t : ℝ ↦ -(2 * Real.sqrt (1 - σ - t)))
                ((1 - σ - x) ^ (-(1 / 2 : ℝ))) x := by
            intro x hx
            have hpos : 0 < 1 - σ - x := by linarith [hx.2]
            have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - σ - t) (-1) x := by
              simpa using (hasDerivAt_id x).const_sub (1 - σ)
            refine ((hd1.sqrt hpos.ne').const_mul 2).neg.congr_deriv ?_
            rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
            field_simp [(Real.sqrt_pos.mpr hpos).ne']
          exact (_root_.intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv
            (fun x hx ↦ Real.rpow_nonneg (by linarith [hx.2]) _)).mono_set Set.Ioo_subset_Ioc_self
        have hint_pos_abs : IntegrableOn (fun x : ℝ ↦ (1 - σ - |x|) ^ (-(1 / 2 : ℝ)))
            (Set.Ioo (0 : ℝ) (1 - σ)) volume :=
          hint_pos1.congr_fun (fun x hx ↦ by simp [abs_of_pos hx.1]) measurableSet_Ioo
        have hint_neg_abs : IntegrableOn (fun x : ℝ ↦ (1 - σ - |x|) ^ (-(1 / 2 : ℝ)))
            (Set.Ioo (-(1 - σ)) 0) volume := by
          simpa [abs_neg] using hint_pos_abs.comp_neg
        have hsplit : Ω = Set.Ioo (-(1 - σ)) 0 ∪ Set.Ioo (0 : ℝ) (1 - σ) ∪ {0} := by
          ext x; simp only [Ω, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hx1, hx2⟩
            rcases lt_trichotomy x 0 with hlt | rfl | hgt
            · exact Or.inl (Or.inl ⟨hx1, hlt⟩)
            · exact Or.inr rfl
            · exact Or.inl (Or.inr ⟨hgt, hx2⟩)
          · rintro ((⟨hx1, hx0⟩ | ⟨hx0, hx2⟩) | rfl) <;> constructor <;> linarith
        have hdom_all : IntegrableOn (fun x : ℝ ↦ M * (1 - σ - |x|) ^ (-(1 / 2 : ℝ))) Ω volume := by
          rw [hsplit]
          exact (((hint_neg_abs.union hint_pos_abs).union
            (integrableOn_singleton (hx := by simp))).const_mul _)
        refine hdom_all.mono' ?_ ?_
        · have hc_meas : Measurable c :=
            (((continuous_const.sub (continuous_id.pow 2)).measurable.pow_const
              (-(1 / 2 : ℝ))).indicator measurableSet_Ioo)
          exact (hc_meas.div hv_meas.inv).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := hΩ_sub hx
          have hx_div : x / (1 - σ) ∈ Set.Ioo (-1 : ℝ) 1 := by
            rw [Set.mem_Ioo, lt_div_iff₀ ha, div_lt_iff₀ ha]
            exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx_Ioo.1, hx_Ioo.2]
          have h1t : 0 < 1 - (x / (1 - σ)) ^ 2 := by nlinarith [hx_div.1, hx_div.2]
          have hshift : 0 < 1 - σ - |x| := by linarith [abs_lt.mpr hx]
          have h1x2_ge : σ ≤ 1 - x ^ 2 := by
            have habs_le : |x| ≤ 1 - σ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
            have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
            nlinarith [abs_nonneg x]
          have h1t_ge : (1 - σ - |x|) / (1 - σ) ≤ 1 - (x / (1 - σ)) ^ 2 := by
            have hsq : (x / (1 - σ)) ^ 2 = (|x| / (1 - σ)) ^ 2 := by
              rw [← sq_abs, abs_div, abs_of_pos ha]
            have habs_le : |x| / (1 - σ) ≤ 1 :=
              (div_le_one ha).mpr (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
            rw [hsq, div_pow]
            have hnum : (1 - σ) * (1 - σ - |x|) ≤ (1 - σ) ^ 2 - |x| ^ 2 := by
              nlinarith [abs_nonneg x]
            have h1_sub : 1 - |x| ^ 2 / (1 - σ) ^ 2 = ((1 - σ) ^ 2 - |x| ^ 2) / (1 - σ) ^ 2 := by
              field_simp [(sq_pos_of_pos ha).ne']
            rw [h1_sub, div_le_div_iff₀ ha (sq_pos_of_pos ha)]
            nlinarith
          have hnonneg_div : 0 ≤ c x / weightFn v x :=
            div_nonneg (Set.indicator_nonneg
              (fun t ht ↦ Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _) x)
              (weightFn_nonneg hv_nn x)
          rw [Real.norm_of_nonneg hnonneg_div, weightFn_def, div_inv_eq_mul]
          dsimp only [c]
          rw [Set.indicator_of_mem hx_Ioo]
          simp only [v, secondApproachDensity_def, chebyshevArcsineDensity_def,
            Set.indicator_of_mem hx_div, σ]
          have hc_le : (1 - x ^ 2) ^ (-(1 / 2 : ℝ)) ≤ σ ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_neg h1x2.le, Real.rpow_neg hσ0.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hσ0 _)
              (Real.rpow_le_rpow hσ0.le h1x2_ge (by norm_num))
          have hden_le : (Real.pi * Real.sqrt (1 - (x / (1 - σ)) ^ 2))⁻¹ ≤
              Real.pi⁻¹ * ((1 - σ) ^ (1 / 2 : ℝ) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ))) := by
            rw [mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg h1t.le]
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
            have hpow1 : (1 - (x / (1 - σ)) ^ 2) ^ (-(1 / 2 : ℝ)) ≤
                ((1 - σ - |x|) / (1 - σ)) ^ (-(1 / 2 : ℝ)) := by
              rw [Real.rpow_neg h1t.le, Real.rpow_neg (div_nonneg hshift.le ha.le)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (div_pos hshift ha) _)
                (Real.rpow_le_rpow (div_nonneg hshift.le ha.le) h1t_ge (by norm_num))
            have hpow2 : ((1 - σ - |x|) / (1 - σ)) ^ (-(1 / 2 : ℝ)) =
                (1 - σ) ^ (1 / 2 : ℝ) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ)) := by
              rw [div_eq_mul_inv, Real.mul_rpow hshift.le (inv_nonneg.mpr ha.le),
                Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, neg_neg, mul_comm]
            exact hpow1.trans_eq hpow2
          calc (1 - x ^ 2) ^ (-(1 / 2 : ℝ)) *
                (2 * (1 - σ)⁻¹ * (Real.pi * Real.sqrt (1 - (x / (1 - σ)) ^ 2))⁻¹)
              ≤ σ ^ (-(1 / 2 : ℝ)) *
                  (2 * (1 - σ)⁻¹ *
                    (Real.pi⁻¹ * ((1 - σ) ^ (1 / 2 : ℝ) * (1 - σ - |x|) ^ (-(1 / 2 : ℝ))))) :=
                mul_le_mul hc_le (mul_le_mul_of_nonneg_left hden_le (by positivity))
                  (by positivity) (by positivity)
            _ = (2 * σ ^ (-(1 / 2 : ℝ)) / Real.pi) * ((1 - σ)⁻¹ * (1 - σ) ^ (1 / 2 : ℝ)) *
                  (1 - σ - |x|) ^ (-(1 / 2 : ℝ)) := by ring
            _ = M * (1 - σ - |x|) ^ (-(1 / 2 : ℝ)) := by
                have hinv_eq : (1 - σ)⁻¹ * (1 - σ) ^ (1 / 2 : ℝ) = ((1 - σ) ^ (1 / 2 : ℝ))⁻¹ := by
                  rw [← Real.rpow_neg_one, ← Real.rpow_add ha, ← Real.rpow_neg ha.le]
                  ring_nf
                dsimp only [M]
                rw [hinv_eq]
                ring
      have hint_main : ∫ x in Set.Ioo (0 : ℝ) (1 - σ), Real.pi⁻¹ * (1 - x) ^ (-1 : ℝ) ≤
          ∫ x in Ω, c x / weightFn v x := by
        calc ∫ x in Set.Ioo (0 : ℝ) (1 - σ), Real.pi⁻¹ * (1 - x) ^ (-1 : ℝ)
            ≤ ∫ x in Set.Ioo (0 : ℝ) (1 - σ), c x / weightFn v x :=
              setIntegral_mono_on hdom_int (hint_c.mono_set hsub_half) measurableSet_Ioo hpt_lb
          _ ≤ ∫ x in Ω, c x / weightFn v x :=
              setIntegral_mono_set hint_c
                (Filter.Eventually.of_forall fun x ↦
                  div_nonneg (Set.indicator_nonneg (fun t ht ↦ Real.rpow_nonneg
                    (by nlinarith [ht.1, ht.2]) _) x) (weightFn_nonneg hv_nn x))
                (Filter.Eventually.of_forall hsub_half)
      rw [integral_const_mul,
        integral_Ioo_one_sub_inv_eq_neg_log_err hσ0 (by linarith)] at hint_main
      calc (1 / (2 * Real.pi)) * (-Real.log σ)
          = (1 / 2 : ℝ) * (Real.pi⁻¹ * (-Real.log σ)) := by ring
        _ ≤ (1 / 2 : ℝ) * ∫ x in Ω, c x / weightFn v x :=
            mul_le_mul_of_nonneg_left hint_main (by norm_num)
    have hlog_inv_ge : Real.pi * C < -Real.log σ := by
      have hN_ge : Real.exp (Real.pi * C) ≤ (N₀ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 _)
      have hN3 : (3 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_max_left 3 _
      have hσ_le : σ ≤ ((N₀ : ℝ) ^ 2)⁻¹ := sigmaOpt_le_inv_sq hn
      have hinv_ge : (N₀ : ℝ) ^ 2 ≤ σ⁻¹ :=
        (le_inv_comm₀ hσ0 (sq_pos_of_pos (by linarith))).mp hσ_le
      rw [← Real.log_inv]
      calc Real.pi * C = Real.log (Real.exp (Real.pi * C)) := (Real.log_exp _).symm
        _ ≤ Real.log (N₀ : ℝ) := Real.log_le_log (Real.exp_pos _) hN_ge
        _ < 2 * Real.log (N₀ : ℝ) := by
            have hlogN : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by linarith)
            linarith
        _ = Real.log ((N₀ : ℝ) ^ 2) := by rw [Real.log_pow]; push_cast; ring
        _ ≤ Real.log σ⁻¹ := Real.log_le_log (sq_pos_of_pos (by linarith)) hinv_ge
    have hlog_eps_pos : 0 < Real.log (3 * (N₀ : ℝ) / (1 / 2 : ℝ)) := by
      have hn1 : (1 : ℝ) ≤ (N₀ : ℝ) := Nat.one_le_cast.mpr hn
      refine Real.log_pos ?_; linarith
    have hneg_log_pos : 0 < -Real.log σ :=
      (mul_pos Real.pi_pos hC).trans hlog_inv_ge
    rw [expectedCost_eq_integral_div_weight hv_meas hv_nn m]
    calc C * (N₀ : ℝ) * Real.log (3 * (N₀ : ℝ) / (1 / 2 : ℝ))
        < (4 / Real.pi * (-Real.log σ)) * (N₀ : ℝ) * Real.log (3 * (N₀ : ℝ) / (1 / 2 : ℝ)) := by
          refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ?_ (by positivity)) hlog_eps_pos
          rw [div_mul_eq_mul_div, lt_div_iff₀ Real.pi_pos]
          linarith [show C * Real.pi = Real.pi * C by ring]
      _ = (8 * (N₀ : ℝ) * Real.log (3 * (N₀ : ℝ) / (1 / 2 : ℝ))) *
            ((1 / (2 * Real.pi)) * (-Real.log σ)) := by ring
      _ ≤ (m : ℝ) * ∫ x in {x | 0 < v x}, c x / weightFn v x ∂uniformMeasure (-1) 1 :=
          mul_le_mul hm_ge hint_ge (mul_nonneg (by positivity) hneg_log_pos.le) (by positivity)

end Counterexamples

end Papers.arxiv_2502_10613
