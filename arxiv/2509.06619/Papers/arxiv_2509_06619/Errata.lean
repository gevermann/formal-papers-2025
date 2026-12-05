module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. G. van Eck, Pieter Kleer, Johan S.
   H. van Leeuwaarden, "Robust Competitive Ratio for Deterministic Monopoly Pricing",
   arXiv:2509.06619, https://arxiv.org/abs/2509.06619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06619.FracOpt
public import Papers.arxiv_2509_06619.VariancePricing

/-!
# Formalized Source Discrepancy Counterexamples

Formalizes under standard Lean axioms concrete counterexamples on the paper's genuine
measure-theoretic ambiguity sets and parameter domains documenting three minor discrepancies in
the compiled source of `arXiv:2509.06619`:

1. In `Theorem th:optimal_price_variance`, the Cardano radical for `p_l^*` omits the square on
   `μ / (2σ)`. At `μ = 3, σ = 1, β = 6`, the repaired expression evaluates to the unique global
   maximizer `2` with worst-case competitive ratio `1 / 2`, whereas the literal expression
   `varLowPriceLiteral 3 1` differs from `2` and achieves a strictly smaller worst-case competitive
   ratio on `varianceAmbiguitySet 3 1 6`.
2. In `Theorem th:optimal_price_variance` and the threshold-switching lemma of Appendix
   `appendix_variance`, defining the dispersion threshold `σ^*` solely by the implicit equation
   `R(p_l^*, σ^*) = R(p_h^*, σ^*)` without the regime-ordering condition `p_l^* ≤ τ₁ ≤ p_h^*`
   admits an additional root `σ₀ = √(√5 - 2) < σ^*` at `μ = 1, β = 2` where
   `p_l^*(σ₀) = p_h^*(σ₀) < τ₁(σ₀)`, while at `σ = 3 / 5 ∈ (σ₀, σ^*)` the low candidate strictly
   outperforms the high candidate.
3. In `Theorem th:optimal_price_q` item `(iii)`, the equation for the upper-regime intersection
   candidate `\bar{p}_h` (even after replacing the typographical `\bar{p}_l` by `p`) has no
   solution in `(0, τ₂]` when `s / μ ≤ β^(q - 1) / 2`; at `q = 2, μ = 1, β = 3, s = 5 / 4`, the
   left-hand side strictly exceeds `3 / 2 > 5 / 4` throughout `(0, τ₂]`, and `g_{2a}(p) < g_{2b}(p)`
   holds on all of `(0, τ₂)`.

## Main declarations

- `varLowPriceLiteral`, `varLowPriceLiteral_def`: literal printed Cardano expression for `p_l^*`
  without squaring `μ / (2σ)` inside the radical.
- `erratum_cardano_missing_square`: counterexample at `μ = 3, σ = 1, β = 6` showing strict
  suboptimality of `varLowPriceLiteral 3 1` on `varianceAmbiguitySet 3 1 6`.
- `erratum_threshold_nonunique`: counterexample at `μ = 1, β = 2` showing that `σ₀ = √(√5 - 2)`
  satisfies `R(p_l^*, σ₀) = R(p_h^*, σ₀)` while lying strictly below `3 / 5 < varThreshold 1 2`.
- `erratum_frac_high_intersection_empty`: counterexample at `q = 2, μ = 1, β = 3, s = 5 / 4`
  showing that the upper-regime intersection equation has no solution in `(0, τ₂]`.

## Source correspondence

- `Main.tex` (`arXiv:2509.06619`), Section `sec:var`
  (Theorem `th:optimal_price_variance`), Appendix `appendix_variance` (second lemma), and Section
  `sec:frac` (Theorem `th:optimal_price_q` item `(iii)`).
-/

public section

namespace Papers.arxiv_2509_06619

open MeasureTheory Set

/-! ### Private Helpers -/

private lemma lt_varThreshold_of_regime_lt {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ))))
    (hlt : varRegime2Max μ σ β < varRegime1Max μ σ) :
    σ < varThreshold μ β := by
  refine lt_of_not_ge fun hge ↦ ?_
  have hth := varThreshold_mem_Ioo hμ hμβ
  have h1 : varRegime1Max μ σ ≤ varRegime1Max μ (varThreshold μ β) :=
    (strictAntiOn_varRegime1Max (β := β) hμ).antitoneOn hth hσ hge
  have h2 : varRegime2Max μ (varThreshold μ β) β ≤ varRegime2Max μ σ β :=
    (strictMonoOn_varRegime2Max hμ).monotoneOn hth hσ hge
  linarith [varThreshold_eq hμ hμβ]

private lemma strictMono_cube_real : StrictMono (fun x : ℝ ↦ x ^ 3) :=
  Odd.strictMono_pow (by decide : Odd 3)

private lemma strictMono_cubic_two : StrictMono (fun x : ℝ ↦ x ^ 3 + 2 * x) :=
  strictMono_cube_real.add (strictMono_mul_left_of_pos (by norm_num))

private lemma lt_realCbrt_of_cube_lt {c x : ℝ} (h : c ^ 3 < x) : c < realCbrt x := by
  refine strictMono_cube_real.lt_iff_lt.mp ?_
  rwa [realCbrt_cube]

private lemma realCbrt_lt_of_lt_cube {x c : ℝ} (h : x < c ^ 3) : realCbrt x < c := by
  refine strictMono_cube_real.lt_iff_lt.mp ?_
  rwa [realCbrt_cube]

/-! ### Cardano Formula Without Squared Linear Term in the Radical -/

/-- Literal expression for the low-regime candidate price omitting the square on `μ / (2 * σ)`
inside the square root of the Cardano formula. -/
noncomputable def varLowPriceLiteral (μ σ : ℝ) : ℝ :=
  μ - σ * (realCbrt (μ / (2 * σ) + Real.sqrt (8 / 27 + μ / (2 * σ))) +
    realCbrt (μ / (2 * σ) - Real.sqrt (8 / 27 + μ / (2 * σ))))

/-- Definitional unfolding lemma for `varLowPriceLiteral`. -/
lemma varLowPriceLiteral_def (μ σ : ℝ) :
    varLowPriceLiteral μ σ =
      μ - σ * (realCbrt (μ / (2 * σ) + Real.sqrt (8 / 27 + μ / (2 * σ))) +
        realCbrt (μ / (2 * σ) - Real.sqrt (8 / 27 + μ / (2 * σ)))) := by rfl

private lemma varLowParam_three_one : varLowParam 3 1 = 1 := by
  refine strictMono_cubic_two.injective ?_
  rw [varLowParam_cubic]
  norm_num

private lemma varLowPrice_three_one : varLowPrice 3 1 = 2 := by
  rw [varLowPrice_def, varLowParam_three_one]
  norm_num

private lemma one_lt_varThreshold_three_six : (1 : ℝ) < varThreshold 3 6 := by
  have hsqrt9 : Real.sqrt ((3 : ℝ) * (6 - 3)) = 3 := by
    rw [show (3 : ℝ) * (6 - 3) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine lt_varThreshold_of_regime_lt (by norm_num) (by norm_num)
    ⟨by norm_num, by rw [hsqrt9]; norm_num⟩ ?_
  have hM1 : varRegime1Max 3 1 = 1 / 2 := by
    rw [varRegime1Max_def, varLowPrice_three_one, varF1a_def]
    norm_num
  have hτ2 : varTau2 3 1 = 10 / 3 := by
    rw [varTau2_def]
    norm_num
  have hp1_lt : varHighPrice1 3 1 6 < 3 := by
    rw [varHighPrice1_def, hτ2]
    have hrad : (10 : ℝ) / 3 < Real.sqrt ((3 * 6 - 10 / 3) ^ 2 - 4 * 6 ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hp2_lt : varHighPrice2 3 1 < 3 := by
    rw [varHighPrice2_def, hτ2]
    norm_num
  have hph_lt : varHighPrice 3 1 6 < 3 := by
    rw [varHighPrice_def]
    exact max_lt hp1_lt hp2_lt
  have hM2_le : varRegime2Max 3 1 6 ≤ varF2b 6 (varHighPrice 3 1 6) := by
    rw [varRegime2Max_def]
    exact min_le_right _ _
  rw [varF2b_def] at hM2_le
  linarith

private lemma varLowPriceLiteral_three_one_mem :
    varLowPriceLiteral 3 1 ∈ Ioo 0 2 := by
  rw [varLowPriceLiteral_def]
  set r : ℝ := Real.sqrt (8 / 27 + 3 / (2 * 1))
  have hr_gt : 1 < r := by
    dsimp only [r]
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hr_lt : r < 3 / 2 := by
    dsimp only [r]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hu_gt : 1 < realCbrt (3 / (2 * 1) + r) :=
    lt_realCbrt_of_cube_lt (by linarith)
  have hu_lt : realCbrt (3 / (2 * 1) + r) < 2 :=
    realCbrt_lt_of_lt_cube (by linarith)
  have hv_gt : 0 < realCbrt (3 / (2 * 1) - r) :=
    lt_realCbrt_of_cube_lt (by linarith)
  have hv_lt : realCbrt (3 / (2 * 1) - r) < 1 :=
    realCbrt_lt_of_lt_cube (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- At `μ = 3, σ = 1, β = 6`, all standing hypotheses hold and `σ < varThreshold 3 6`; the repaired
Cardano formula gives `varLowPrice 3 1 = 2` with worst-case competitive ratio `1 / 2`, whereas the
literal expression `varLowPriceLiteral 3 1` is positive, differs from `2`, and is strictly
suboptimal on `varianceAmbiguitySet 3 1 6`. -/
theorem erratum_cardano_missing_square :
    (0 : ℝ) < 3 ∧
    (3 : ℝ) < 6 ∧
    (0 : ℝ) < 1 ∧
    (1 : ℝ) ^ 2 < 3 * (6 - 3) ∧
    (varianceAmbiguitySet 3 1 6).Nonempty ∧
    (1 : ℝ) < varThreshold 3 6 ∧
    varLowPrice 3 1 = 2 ∧
    infCompRatio (varianceAmbiguitySet 3 1 6) 2 = 1 / 2 ∧
    0 < varLowPriceLiteral 3 1 ∧
    varLowPriceLiteral 3 1 ≠ 2 ∧
    infCompRatio (varianceAmbiguitySet 3 1 6) (varLowPriceLiteral 3 1) <
      infCompRatio (varianceAmbiguitySet 3 1 6) (varLowPrice 3 1) := by
  have hth : (1 : ℝ) < varThreshold 3 6 := one_lt_varThreshold_three_six
  have hlit := varLowPriceLiteral_three_one_mem
  have hval : infCompRatio (varianceAmbiguitySet 3 1 6) 2 = 1 / 2 := by
    have hτ1 : varTau1 3 1 6 = 8 / 3 := by
      rw [varTau1_def]
      norm_num
    rw [infCompRatio_varianceAmbiguitySet_low (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by rw [hτ1]; norm_num⟩, varF1a_def, varF1b_def]
    norm_num
  have hsub :
      infCompRatio (varianceAmbiguitySet 3 1 6) (varLowPriceLiteral 3 1) <
        infCompRatio (varianceAmbiguitySet 3 1 6) (varLowPrice 3 1) :=
    optimal_price_variance_low_unique (by norm_num) (by norm_num) (by norm_num) hth
      (varLowPriceLiteral 3 1) hlit.1 (by rw [varLowPrice_three_one]; exact hlit.2.ne)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, hth,
    varLowPrice_three_one, hval, hlit.1, hlit.2.ne, hsub⟩
  rw [varianceAmbiguitySet_nonempty_iff (by norm_num) (by norm_num)]
  norm_num

/-! ### Non-Uniqueness of the Unconstrained Implicit Threshold Equation -/

private lemma sqrt_five_bounds : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 7 / 3 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
   by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma varLowPrice_eq_golden_at_sigma0 :
    let σ₀ : ℝ := Real.sqrt (Real.sqrt 5 - 2)
    varLowPrice 1 σ₀ = (Real.sqrt 5 - 1) / 2 := by
  intro σ₀
  set s5 : ℝ := Real.sqrt 5
  have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_b : (2 : ℝ) < s5 ∧ s5 < 7 / 3 := sqrt_five_bounds
  have hσ₀_pos : 0 < σ₀ := Real.sqrt_pos.mpr (by linarith)
  have hσ₀_sq : σ₀ ^ 2 = s5 - 2 := Real.sq_sqrt (by linarith)
  set t : ℝ := Real.sqrt ((s5 - 1) / 2)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht_sq : t ^ 2 = (s5 - 1) / 2 := Real.sq_sqrt (by linarith)
  have hprod : σ₀ * t = (3 - s5) / 2 := by
    have hsq : (σ₀ * t) ^ 2 = ((3 - s5) / 2) ^ 2 := by
      rw [mul_pow, hσ₀_sq, ht_sq]
      linear_combination (1 / 4) * hs5_sq
    nlinarith [mul_pos hσ₀_pos ht_pos]
  have hcub : σ₀ * (t ^ 3 + 2 * t) = 1 := by
    calc σ₀ * (t ^ 3 + 2 * t) = (σ₀ * t) * (t ^ 2 + 2) := by ring
      _ = ((3 - s5) / 2) * ((s5 - 1) / 2 + 2) := by rw [hprod, ht_sq]
      _ = 1 := by linear_combination -(1 / 4) * hs5_sq
  have ht_eq : varLowParam 1 σ₀ = t := by
    refine strictMono_cubic_two.injective ?_
    rw [varLowParam_cubic]
    exact (div_eq_iff hσ₀_pos.ne').mpr (by linarith)
  rw [varLowPrice_def, ht_eq, hprod]
  ring

private lemma varHighPrice_eq_golden_at_sigma0 :
    let σ₀ : ℝ := Real.sqrt (Real.sqrt 5 - 2)
    varHighPrice 1 σ₀ 2 = (Real.sqrt 5 - 1) / 2 := by
  intro σ₀
  set s5 : ℝ := Real.sqrt 5
  have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_b : (2 : ℝ) < s5 ∧ s5 < 7 / 3 := sqrt_five_bounds
  have hσ₀_sq : σ₀ ^ 2 = s5 - 2 := Real.sq_sqrt (by linarith)
  have hτ2 : varTau2 1 σ₀ = s5 - 1 := by
    rw [varTau2_def, div_one, hσ₀_sq]
    ring
  have hp2 : varHighPrice2 1 σ₀ = (s5 - 1) / 2 := by
    rw [varHighPrice2_def, hτ2]
  have hp1_le : varHighPrice1 1 σ₀ 2 ≤ (s5 - 1) / 2 := by
    rw [varHighPrice1_def, hτ2]
    set rad : ℝ := Real.sqrt ((3 * 2 - (s5 - 1)) ^ 2 - 4 * 2 ^ 2)
    have hrad : (2 : ℝ) ≤ rad := by
      dsimp only [rad]
      rw [Real.le_sqrt (by norm_num) (by nlinarith)]
      nlinarith
    linarith
  rw [varHighPrice_def, max_eq_right (hp2 ▸ hp1_le), hp2]

private lemma three_fifths_lt_varThreshold_one_two : (3 : ℝ) / 5 < varThreshold 1 2 := by
  have hsqrt1 : Real.sqrt ((1 : ℝ) * (2 - 1)) = 1 := by
    norm_num
  refine lt_varThreshold_of_regime_lt (by norm_num) (by norm_num)
    ⟨by norm_num, by rw [hsqrt1]; norm_num⟩ ?_
  have hτ2 : varTau2 1 (3 / 5) = 34 / 25 := by
    rw [varTau2_def]
    norm_num
  have hp2 : varHighPrice2 1 (3 / 5) = 17 / 25 := by
    rw [varHighPrice2_def, hτ2]
    norm_num
  have hp1_le : varHighPrice1 1 (3 / 5) 2 ≤ 17 / 25 := by
    rw [varHighPrice1_def, hτ2]
    have hrad : (2 : ℝ) ≤ Real.sqrt ((3 * 2 - 34 / 25) ^ 2 - 4 * 2 ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hph : varHighPrice 1 (3 / 5) 2 = 17 / 25 := by
    rw [varHighPrice_def, max_eq_right (hp2 ▸ hp1_le), hp2]
  have hM2_le : varRegime2Max 1 (3 / 5) 2 ≤ 289 / 1089 := by
    rw [varRegime2Max_def, hph]
    refine (min_le_left _ _).trans_eq ?_
    rw [varF2a_def]
    norm_num
  have ht_gt : (2 : ℝ) / 3 < varLowParam 1 (3 / 5) := by
    refine strictMono_cubic_two.lt_iff_lt.mp ?_
    rw [varLowParam_cubic]
    norm_num
  have hM1_gt : (4 : ℝ) / 13 < varRegime1Max 1 (3 / 5) := by
    rw [varRegime1Max_eq_param (by norm_num),
      lt_div_iff₀ (by positivity : 0 < (varLowParam 1 (3 / 5)) ^ 2 + 1)]
    nlinarith
  linarith

/-- At `μ = 1, β = 2`, the dispersion level `σ₀ = √(√5 - 2)` lies strictly inside `(0, √(μ(β-μ)))`
and satisfies `varLowPrice 1 σ₀ = varHighPrice 1 σ₀ 2 < varTau1 1 σ₀ 2`, hence solves the
unconstrained implicit equation `R(p_l^*, σ₀) = R(p_h^*, σ₀)`; nevertheless `σ₀ < 3 / 5 <
varThreshold 1 2` and at `σ = 3 / 5`, `varLowPrice` strictly outperforms `varHighPrice`. -/
theorem erratum_threshold_nonunique :
    let σ₀ : ℝ := Real.sqrt (Real.sqrt 5 - 2)
    σ₀ ∈ Ioo 0 (Real.sqrt (1 * (2 - 1))) ∧
    (varianceAmbiguitySet 1 σ₀ 2).Nonempty ∧
    varLowPrice 1 σ₀ = varHighPrice 1 σ₀ 2 ∧
    varHighPrice 1 σ₀ 2 < varTau1 1 σ₀ 2 ∧
    infCompRatio (varianceAmbiguitySet 1 σ₀ 2) (varLowPrice 1 σ₀) =
      infCompRatio (varianceAmbiguitySet 1 σ₀ 2) (varHighPrice 1 σ₀ 2) ∧
    σ₀ < 3 / 5 ∧
    (3 : ℝ) / 5 < varThreshold 1 2 ∧
    infCompRatio (varianceAmbiguitySet 1 (3 / 5) 2) (varHighPrice 1 (3 / 5) 2) <
      infCompRatio (varianceAmbiguitySet 1 (3 / 5) 2) (varLowPrice 1 (3 / 5)) := by
  intro σ₀
  have hs5 := sqrt_five_bounds
  have hσ₀_pos : 0 < σ₀ := Real.sqrt_pos.mpr (by linarith)
  have hσ₀_sq : σ₀ ^ 2 = Real.sqrt 5 - 2 := Real.sq_sqrt (by linarith)
  have hσ₀_lt : σ₀ < 3 / 5 := by
    have : σ₀ ^ 2 < (3 / 5 : ℝ) ^ 2 := by rw [hσ₀_sq]; linarith
    nlinarith
  have hσ₀_mem : σ₀ ∈ Ioo 0 (Real.sqrt (1 * (2 - 1))) :=
    ⟨hσ₀_pos, by rw [show (1 : ℝ) * (2 - 1) = 1 by norm_num, Real.sqrt_one]; linarith⟩
  have hnonempty : (varianceAmbiguitySet 1 σ₀ 2).Nonempty := by
    rw [varianceAmbiguitySet_nonempty_iff (by norm_num) (by norm_num), hσ₀_sq]
    linarith
  have hpl : varLowPrice 1 σ₀ = (Real.sqrt 5 - 1) / 2 := varLowPrice_eq_golden_at_sigma0
  have hph : varHighPrice 1 σ₀ 2 = (Real.sqrt 5 - 1) / 2 := varHighPrice_eq_golden_at_sigma0
  have heq_p : varLowPrice 1 σ₀ = varHighPrice 1 σ₀ 2 := hpl.trans hph.symm
  have hlt_τ1 : varHighPrice 1 σ₀ 2 < varTau1 1 σ₀ 2 := by
    rw [hph, varTau1_def, show (2 : ℝ) - 1 = 1 by norm_num, div_one, hσ₀_sq]
    linarith
  have heq_R :
      infCompRatio (varianceAmbiguitySet 1 σ₀ 2) (varLowPrice 1 σ₀) =
        infCompRatio (varianceAmbiguitySet 1 σ₀ 2) (varHighPrice 1 σ₀ 2) :=
    congrArg (infCompRatio (varianceAmbiguitySet 1 σ₀ 2)) heq_p
  have hth : (3 : ℝ) / 5 < varThreshold 1 2 := three_fifths_lt_varThreshold_one_two
  have hsub :
      infCompRatio (varianceAmbiguitySet 1 (3 / 5) 2) (varHighPrice 1 (3 / 5) 2) <
        infCompRatio (varianceAmbiguitySet 1 (3 / 5) 2) (varLowPrice 1 (3 / 5)) := by
    have hph_ge : (17 : ℝ) / 25 ≤ varHighPrice 1 (3 / 5) 2 := by
      have hp2 : varHighPrice2 1 (3 / 5) = 17 / 25 := by
        rw [varHighPrice2_def, varTau2_def]
        norm_num
      rw [varHighPrice_def]
      exact hp2.ge.trans (le_max_right _ _)
    have ht_gt : (2 : ℝ) / 3 < varLowParam 1 (3 / 5) := by
      refine strictMono_cubic_two.lt_iff_lt.mp ?_
      rw [varLowParam_cubic]
      norm_num
    have hpl_lt : varLowPrice 1 (3 / 5) < 3 / 5 := by
      rw [varLowPrice_def]
      linarith
    exact optimal_price_variance_low_unique (by norm_num) (by norm_num) (by norm_num) hth
      (varHighPrice 1 (3 / 5) 2) (mem_Ioi.mpr (by linarith)) (ne_of_gt (by linarith))
  exact ⟨hσ₀_mem, hnonempty, heq_p, hlt_τ1, heq_R, hσ₀_lt, hth, hsub⟩

/-! ### Empty Solution Set for the Upper-Regime Fractional-Moment Intersection Equation -/

/-- At `q = 2, μ = 1, β = 3, s = 5 / 4`, all fractional-moment standing hypotheses hold and the
ambiguity set is nonempty with `fracTau2 1 (5 / 4) 2 = 5 / 4`, yet throughout `(0, τ₂]` the
upper-regime intersection ratio strictly exceeds `3 / 2 > 5 / 4`, so the equation has no solution
in `(0, τ₂]` (and `fracG2a < fracG2b` on all of `(0, τ₂)`). -/
theorem erratum_frac_high_intersection_empty :
    (1 : ℝ) < 2 ∧
    (0 : ℝ) < 1 ∧
    (1 : ℝ) < 3 ∧
    (1 : ℝ) ^ (2 : ℝ) < 5 / 4 ∧
    (5 : ℝ) / 4 < 1 * (3 : ℝ) ^ ((2 : ℝ) - 1) ∧
    (ambiguitySet 1 (5 / 4) 3 (fun x ↦ x ^ (2 : ℝ))).Nonempty ∧
    fracTau2 1 (5 / 4) 2 = 5 / 4 ∧
    (∀ p ∈ Ioc 0 (fracTau2 1 (5 / 4) 2),
      (3 : ℝ) / 2 < ((3 : ℝ) ^ (2 : ℝ) - p ^ (2 : ℝ) + 3 * p ^ ((2 : ℝ) - 1)) / (2 * 3 - p) ∧
      ((3 : ℝ) ^ (2 : ℝ) - p ^ (2 : ℝ) + 3 * p ^ ((2 : ℝ) - 1)) / (2 * 3 - p) ≠ (5 / 4) / 1) ∧
    (∀ p ∈ Ioo 0 (fracTau2 1 (5 / 4) 2),
      fracG2a 1 (5 / 4) 3 2 p < fracG2b 3 p) := by
  have h1q : (1 : ℝ) ^ (2 : ℝ) < 5 / 4 := by
    rw [Real.one_rpow]
    norm_num
  have h3q : (5 : ℝ) / 4 < 1 * (3 : ℝ) ^ ((2 : ℝ) - 1) := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    norm_num
  have hnonempty : (ambiguitySet 1 (5 / 4) 3 (fun x ↦ x ^ (2 : ℝ))).Nonempty := by
    rw [ambiguitySet_nonempty_iff_bounds (by norm_num) (by norm_num)
      (strictConvexOn_rpow_Icc (by norm_num)) (continuousOn_rpow_Icc (by norm_num))]
    rw [Real.one_rpow, Real.zero_rpow (by norm_num), Real.rpow_two]
    norm_num
  have hτ2 : fracTau2 1 (5 / 4) 2 = 5 / 4 := by
    rw [fracTau2_def]
    rw [show (1 : ℝ) / ((2 : ℝ) - 1) = 1 by norm_num, div_one, Real.rpow_one]
  have hratio : ∀ p ∈ Ioc 0 (fracTau2 1 (5 / 4) 2),
      (3 : ℝ) / 2 < ((3 : ℝ) ^ (2 : ℝ) - p ^ (2 : ℝ) + 3 * p ^ ((2 : ℝ) - 1)) / (2 * 3 - p) ∧
      ((3 : ℝ) ^ (2 : ℝ) - p ^ (2 : ℝ) + 3 * p ^ ((2 : ℝ) - 1)) / (2 * 3 - p) ≠ (5 / 4) / 1 := by
    intro p hp
    rw [hτ2] at hp
    have hgt :
        (3 : ℝ) / 2 < ((3 : ℝ) ^ (2 : ℝ) - p ^ (2 : ℝ) + 3 * p ^ ((2 : ℝ) - 1)) / (2 * 3 - p) := by
      rw [Real.rpow_two, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        lt_div_iff₀ (by linarith [hp.2] : 0 < 2 * 3 - p)]
      nlinarith [hp.1, hp.2]
    exact ⟨hgt, by linarith⟩
  have hbranch : ∀ p ∈ Ioo 0 (fracTau2 1 (5 / 4) 2),
      fracG2a 1 (5 / 4) 3 2 p < fracG2b 3 p := by
    intro p hp
    rw [fracG2a_lt_fracG2b_iff (by norm_num) (by norm_num) (by norm_num) h1q h3q hp,
      fracHighRatio_def]
    linarith [(hratio p ⟨hp.1, hp.2.le⟩).1]
  exact ⟨by norm_num, by norm_num, by norm_num, h1q, h3q, hnonempty, hτ2, hratio, hbranch⟩

end Papers.arxiv_2509_06619
