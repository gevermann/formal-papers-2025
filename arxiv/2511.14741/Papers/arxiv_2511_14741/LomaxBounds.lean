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
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Lomax Pseudo-Poisson Global Correlation Bounds (General, Case III/V, Case I(+), Case IV(+))

Formalizes the general strict correlation bounds, sign corollaries, and sharp upper bounds for
positive-correlation Lomax sub-models from Section 3.4 and Table 2 of `arXiv:2511.14741` (Jared N.
Lakhani, "Pseudo-Poisson Distributions with Nonlinear Conditional Rates") under standard Lean
axioms:

* Full Lomax (`η' > 0`), `Lomax(η' = 1, γ')`, Case II (`γ' = 1`): `-1 < ρ < 1`.
* Case III (`δ' = 0`) and Case V (`δ' = 0, γ' = 1`): `0 < ρ < 1` (since `δ' = 0` forces
  `β' > 0` for parameter admissibility).
* Case I (`β' = 1`): `0 < ρ < √2 / 2`.
* Case IV (`β' = 1, γ' = 1`): `0 < ρ < √3 / 3`.

Negative-correlation bounds and witnesses for Case IV (`β' = -1`) and Case I (`β' = -1`) are
formalized in `LomaxCaseIVBounds` and `LomaxCaseIBounds`.
-/

public section

namespace Papers.arxiv_2511_14741

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Nat

/-! ### 1. Moment-variance identities and general correlation bounds -/

private lemma poisson_integral_pos_at {α' : ℝ} (hα : 0 < α') {f : ℕ → ℝ}
    (hf : Integrable f (poissonMeasure α'.toNNReal)) (hnn : ∀ x : ℕ, 0 ≤ f x)
    {x₀ : ℕ} (hx₀ : 0 < f x₀) :
    0 < ∫ x : ℕ, f x ∂poissonMeasure α'.toNNReal := by
  have hne : poissonMeasure α'.toNNReal {x₀} ≠ 0 := by
    rw [TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff]
    exact Or.inl (Real.toNNReal_pos.mpr hα).ne'
  have hmeas : 0 < (poissonMeasure α'.toNNReal).real {x₀} :=
    ENNReal.toReal_pos hne (measure_ne_top _ _)
  have hs := integral_singleton (μ := poissonMeasure α'.toNNReal) f x₀
  rw [smul_eq_mul] at hs
  exact lt_of_lt_of_le (mul_pos hmeas hx₀)
    (hs ▸ setIntegral_le_integral hf (Filter.Eventually.of_forall hnn))

private lemma memLp_natCast_poisson {α' : ℝ} :
    MemLp (fun x₁ : ℕ ↦ (x₁ : ℝ)) 2 (poissonMeasure α'.toNNReal) := by
  have hmap := TauCeti.Probability.memLp_id_map_cast_poissonMeasure α'.toNNReal 2
  exact (memLp_map_measure_iff hmap.aestronglyMeasurable measurable_from_nat.aemeasurable).mp hmap

private lemma variance_fst_poisson {α' : ℝ} (hα : 0 ≤ α') :
    Var[fun x₁ : ℕ ↦ (x₁ : ℝ); poissonMeasure α'.toNNReal] = α' := by
  rw [TauCeti.Probability.variance_natCast_poissonMeasure, Real.coe_toNNReal _ hα]

/-- Cauchy–Schwarz bound `Cov(X₁, X₂)² ≤ α' * Var(λ₂(X₁))` for the Lomax model. -/
theorem lomaxCov_sq_le_mul_varRate {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') :
    lomaxCov α' β' γ' η' ^ 2 ≤
      α' * Var[fun x₁ : ℕ ↦ (lomaxCondRateNN β' γ' δ' η' x₁ : ℝ);
        poissonMeasure α'.toNNReal] := by
  have hα : 0 ≤ α' := ((isLomaxParams_iff _ _ _ _ _).mp hp).1.le
  rw [← covariance_lomaxMeasure hp, lomaxMeasure_def,
    covariance_pseudoPoissonMeasure_eq_covariance_rate _ _ (memLp_lomaxCondRateNN hp)]
  have hcs := covariance_sq_le_variance_mul (memLp_natCast_poisson (α' := α'))
    (memLp_lomaxCondRateNN hp)
  rwa [variance_fst_poisson hα] at hcs

/-- Law of total variance decomposition `Var(X₂) = E[λ₂(X₁)] + Var(λ₂(X₁))`. -/
theorem lomax_varSnd_eq_mean_add_varRate {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') :
    lomaxVarSnd α' β' γ' δ' η' =
      (∫ x₁ : ℕ, (lomaxCondRateNN β' γ' δ' η' x₁ : ℝ) ∂poissonMeasure α'.toNNReal) +
        Var[fun x₁ : ℕ ↦ (lomaxCondRateNN β' γ' δ' η' x₁ : ℝ);
          poissonMeasure α'.toNNReal] := by
  rw [← variance_snd_lomaxMeasure hp, lomaxMeasure_def,
    variance_snd_pseudoPoissonMeasure _ _ (memLp_lomaxCondRateNN hp),
    integral_snd_pseudoPoissonMeasure _ _ ((memLp_lomaxCondRateNN hp).integrable one_le_two)]

/-- Squared correlation identity `ρ² = Cov(X₁, X₂)² / (α' * Var(X₂))`. -/
theorem lomaxRho_sq_eq {α' β' γ' δ' η' : ℝ} (hp : IsLomaxParams α' β' γ' δ' η') :
    lomaxRho α' β' γ' δ' η' ^ 2 =
      lomaxCov α' β' γ' η' ^ 2 / (α' * lomaxVarSnd α' β' γ' δ' η') := by
  have hα := ((isLomaxParams_iff _ _ _ _ _).mp hp).1
  have hv := lomaxVarSnd_pos hp
  rw [lomaxRho_def, div_pow,
    show β' ^ 2 * (Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
        (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2) +
        β' * (1 - Real.exp (-α') * lomaxSeries η' γ' α') + δ' = lomaxVarSnd α' β' γ' δ' η' by
      rw [lomaxVarSnd_def]; ring,
    Real.sq_sqrt hv.le]
  rw [show ((Real.sqrt α' * β' / Real.exp α') *
      (lomaxSeries η' γ' α' - (γ' / (γ' + 1)) ^ η' * lomaxSeries η' (γ' + 1) α')) ^ 2 =
      lomaxCov α' β' γ' η' ^ 2 / α' by
    rw [lomaxCov_def, mul_pow, div_pow, mul_pow, Real.sq_sqrt hα.le]
    field_simp [hα.ne']]
  field_simp [hα.ne', hv.ne']

/-- Global strict correlation bounds `-1 < lomaxRho α' β' γ' δ' η' < 1` under `IsLomaxParams`
(`main.tex:872, 958, 961`, Table 2). -/
theorem lomaxRho_strict_bounds {α' β' γ' δ' η' : ℝ} (hp : IsLomaxParams α' β' γ' δ' η') :
    -1 < lomaxRho α' β' γ' δ' η' ∧ lomaxRho α' β' γ' δ' η' < 1 := by
  have hα := ((isLomaxParams_iff _ _ _ _ _).mp hp).1
  have hv := lomaxVarSnd_pos hp
  have hmean_pos :
      0 < ∫ x₁ : ℕ, (lomaxCondRateNN β' γ' δ' η' x₁ : ℝ) ∂poissonMeasure α'.toNNReal :=
    poisson_integral_pos_at hα ((memLp_lomaxCondRateNN hp).integrable one_le_two)
      (fun _ ↦ NNReal.coe_nonneg _) (x₀ := 1)
      (by rw [coe_lomaxCondRateNN hp]; exact lomaxCondRate_pos_of_pos hp Nat.one_pos)
  have hcs := lomaxCov_sq_le_mul_varRate hp
  have hvar := lomax_varSnd_eq_mean_add_varRate hp
  have hlt : lomaxCov α' β' γ' η' ^ 2 < α' * lomaxVarSnd α' β' γ' δ' η' := by
    nlinarith [mul_pos hα hmean_pos]
  have hr2 : lomaxRho α' β' γ' δ' η' ^ 2 < 1 := by
    rw [lomaxRho_sq_eq hp, div_lt_one (mul_pos hα hv)]; exact hlt
  exact abs_lt.mp (by rw [← sq_lt_one_iff_abs_lt_one]; exact hr2)

/-- Positivity of `lomaxRho` for `β' > 0` under `IsLomaxParams`. -/
theorem lomaxRho_pos_of_beta_pos {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') (hβ : 0 < β') :
    0 < lomaxRho α' β' γ' δ' η' := by
  rw [← pearsonCorr_lomaxMeasure hp, pearsonCorr_lomaxMeasure_pos_iff hp]; exact hβ

/-- Negativity of `lomaxRho` for `β' < 0` under `IsLomaxParams`. -/
theorem lomaxRho_neg_of_beta_neg {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') (hβ : β' < 0) :
    lomaxRho α' β' γ' δ' η' < 0 := by
  rw [← pearsonCorr_lomaxMeasure hp, pearsonCorr_lomaxMeasure_neg_iff hp]; exact hβ

/-- Case III (`δ' = 0`) global correlation bounds: `0 < lomaxRho < 1` (`main.tex:632, 958`). -/
theorem lomaxRho_caseIII_pos_bounds {α' β' γ' δ' η' : ℝ}
    (h : IsLomaxCaseIII α' β' γ' δ' η') :
    0 < lomaxRho α' β' γ' δ' η' ∧ lomaxRho α' β' γ' δ' η' < 1 :=
  ⟨lomaxRho_pos_of_beta_pos h.isLomaxUnitEta.isLomaxParams h.beta_pos,
    (lomaxRho_strict_bounds h.isLomaxUnitEta.isLomaxParams).2⟩

/-- Case V (`δ' = 0, γ' = 1`) admissible global correlation bounds: `0 < lomaxRho < 1`
(`main.tex:632`; refutes `-1 < ρ < 1` in `main.tex:950, 964` under admissibility). -/
theorem lomaxRho_caseV_pos_bounds {α' β' γ' δ' η' : ℝ}
    (h : IsLomaxCaseV α' β' γ' δ' η') :
    0 < lomaxRho α' β' γ' δ' η' ∧ lomaxRho α' β' γ' δ' η' < 1 :=
  lomaxRho_caseIII_pos_bounds h.isLomaxCaseIII

/-- Sharp global Case I (`β' = 1`) correlation bounds (`main.tex:872, 959`, Table 2):
`0 < lomaxRho α' 1 γ' δ' 1 < √2 / 2`. -/
theorem lomaxRho_caseI_pos_bounds {α' γ' δ' : ℝ} (hα : 0 < α') (hγ : 0 < γ') (hδ : 0 ≤ δ') :
    0 < lomaxRho α' 1 γ' δ' 1 ∧ lomaxRho α' 1 γ' δ' 1 < Real.sqrt 2 / 2 := by
  have hp : IsLomaxParams α' 1 γ' δ' 1 := by
    rw [isLomaxParams_iff]; refine ⟨hα, hγ, one_pos, one_ne_zero, by linarith, hδ⟩
  have hpos := lomaxRho_pos_of_beta_pos hp one_pos
  let μ₀ := poissonMeasure α'.toNNReal
  let Y : ℕ → ℝ := fun x ↦ 1 - γ' / ((x : ℝ) + γ')
  have hY_mem : MemLp Y 2 μ₀ := MemLp.of_bound measurable_from_nat.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      have h0 : 0 ≤ Y x := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
      have h1 : Y x ≤ 1 := by dsimp [Y]; linarith [show 0 ≤ γ' / ((x : ℝ) + γ') by positivity]
      rw [Real.norm_of_nonneg h0]; exact h1)
  have hY_int : Integrable Y μ₀ := hY_mem.integrable one_le_two
  have hY2_int : Integrable (fun x ↦ Y x ^ 2) μ₀ :=
    (memLp_two_iff_integrable_sq measurable_from_nat.aestronglyMeasurable).mp hY_mem
  have hY_eq : (fun x : ℕ ↦ (lomaxCondRateNN 1 γ' δ' 1 x : ℝ)) = fun x ↦ δ' + Y x := by
    ext x; rw [coe_lomaxCondRateNN hp, lomaxCondRate_apply, Real.rpow_one, one_mul]
  have hvar_eq : Var[fun x ↦ (lomaxCondRateNN 1 γ' δ' 1 x : ℝ); μ₀] = Var[Y; μ₀] := by
    rw [hY_eq]; exact variance_const_add (μ := μ₀) measurable_from_nat.aestronglyMeasurable δ'
  have hmean_ge : ∫ x : ℕ, Y x ∂μ₀ ≤
      ∫ x : ℕ, (lomaxCondRateNN 1 γ' δ' 1 x : ℝ) ∂μ₀ := by
    rw [hY_eq, integral_add (integrable_const _) hY_int, integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul]
    linarith
  have hY1 : 0 < Y 1 - Y 1 ^ 2 := by
    have hlt1 : 0 < γ' / ((1 : ℝ) + γ') := by positivity
    have hlt2 : γ' / ((1 : ℝ) + γ') < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h0 : 0 < Y 1 := by dsimp [Y]; linarith
    have h1 : Y 1 < 1 := by dsimp [Y]; linarith
    nlinarith
  have hdiff_pos : 0 < ∫ x : ℕ, (Y x - Y x ^ 2) ∂μ₀ :=
    poisson_integral_pos_at hα (hY_int.sub hY2_int) (fun x ↦ by
      have h0 : 0 ≤ Y x := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
      have h1 : Y x ≤ 1 := by dsimp [Y]; linarith [show 0 ≤ γ' / ((x : ℝ) + γ') by positivity]
      nlinarith) (x₀ := 1) hY1
  rw [integral_sub hY_int hY2_int] at hdiff_pos
  have hvar_lt_mean : Var[Y; μ₀] < ∫ x : ℕ, Y x ∂μ₀ := by
    rw [variance_eq_sub hY_mem]; dsimp only [Pi.pow_apply]; linarith [sq_nonneg (∫ x : ℕ, Y x ∂μ₀)]
  have hcs := lomaxCov_sq_le_mul_varRate hp
  have hvar := lomax_varSnd_eq_mean_add_varRate hp
  have hv_pos := lomaxVarSnd_pos hp
  have hsq : lomaxRho α' 1 γ' δ' 1 ^ 2 < 1 / 2 := by
    rw [lomaxRho_sq_eq hp, div_lt_div_iff₀ (mul_pos hα hv_pos) zero_lt_two]
    nlinarith
  have hrt : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 2), div_pow,
      Real.sq_sqrt zero_le_two]
    norm_num
  have hlt : lomaxRho α' 1 γ' δ' 1 < Real.sqrt (1 / 2 : ℝ) := by
    rw [← Real.sqrt_sq hpos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  exact ⟨hpos, hrt ▸ hlt⟩

/-! ### 2. Case IV (`β' = 1, γ' = 1`) sharp upper bound `√3 / 3` (`main.tex:911`, Table 2) -/

private lemma sum_range_choose_div_succ (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) / ((i : ℝ) + 1) =
      (2 ^ (n + 1) - 1) / ((n : ℝ) + 1) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff hn1, Finset.sum_mul]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) / ((i : ℝ) + 1) * ((n : ℝ) + 1) =
        ((n + 1).choose (i + 1) : ℝ) := fun i _ ↦ by
    have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, div_eq_iff hi1]
    exact_mod_cast (mul_comm (n.choose i) (n + 1)).trans (Nat.add_one_mul_choose_eq n i)
  rw [Finset.sum_congr rfl hterm]
  have hshift := Finset.sum_range_succ' (fun k ↦ ((n + 1).choose k : ℝ)) (n + 1)
  have htot : ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) = 2 ^ (n + 1) := by
    exact_mod_cast Nat.sum_range_choose (n + 1)
  simp only [Nat.choose_zero_right, Nat.cast_one] at hshift
  linarith

private lemma sum_range_choose_div_succ_mul_succ (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) =
      (2 ^ (n + 2) - (n : ℝ) - 3) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hden : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≠ 0 := by positivity
  rw [eq_div_iff hden, Finset.sum_mul]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) *
        (((n : ℝ) + 1) * ((n : ℝ) + 2)) = ((n + 2).choose (i + 2) : ℝ) := fun i _ ↦ by
    have h1 : (n + 1) * (n.choose i) = (n + 1).choose (i + 1) * (i + 1) :=
      Nat.add_one_mul_choose_eq n i
    have h2 : (n + 2) * ((n + 1).choose (i + 1)) = (n + 2).choose (i + 2) * (i + 2) :=
      Nat.add_one_mul_choose_eq (n + 1) (i + 1)
    have hnat : (n.choose i) * ((n + 1) * (n + 2)) =
        (n + 2).choose (i + 2) * ((i + 1) * (i + 2)) := by
      calc (n.choose i) * ((n + 1) * (n + 2))
          = ((n + 1) * (n.choose i)) * (n + 2) := by ring
        _ = ((n + 1).choose (i + 1) * (i + 1)) * (n + 2) := by rw [h1]
        _ = ((n + 2) * ((n + 1).choose (i + 1))) * (i + 1) := by ring
        _ = ((n + 2).choose (i + 2) * (i + 2)) * (i + 1) := by rw [h2]
        _ = (n + 2).choose (i + 2) * ((i + 1) * (i + 2)) := by ring
    have hcast : (n.choose i : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
        ((n + 2).choose (i + 2) : ℝ) * (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
      exact_mod_cast hnat
    have hi : ((i : ℝ) + 1) * ((i : ℝ) + 2) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, div_eq_iff hi]; exact hcast
  rw [Finset.sum_congr rfl hterm]
  have h1 := Finset.sum_range_succ' (fun k ↦ ((n + 2).choose k : ℝ)) (n + 2)
  have h2 := Finset.sum_range_succ' (fun k ↦ ((n + 2).choose (k + 1) : ℝ)) (n + 1)
  have htot : ∑ k ∈ Finset.range (n + 3), ((n + 2).choose k : ℝ) = 2 ^ (n + 2) := by
    exact_mod_cast Nat.sum_range_choose (n + 2)
  simp only [zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one] at h1 h2
  push_cast at h1 h2
  linarith

private lemma sum_range_choose_div_symm (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) / (((i : ℝ) + 1) * (((n - i : ℕ) : ℝ) + 1)) =
      2 * (2 ^ (n + 1) - 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hsplit : ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) / (((i : ℝ) + 1) * (((n - i : ℕ) : ℝ) + 1)) =
      (1 / ((n : ℝ) + 2)) *
        ((∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) / ((i : ℝ) + 1)) +
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) / (((n - i : ℕ) : ℝ) + 1)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hni : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub hi_le
    rw [hni]
    have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) - (i : ℝ) + 1 ≠ 0 := by
      have : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi_le
      linarith
    have h3 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2, h3]; ring
  have href : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) / (((n - i : ℕ) : ℝ) + 1) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) / ((i : ℝ) + 1) := by
    rw [← Finset.sum_range_reflect (fun i ↦ (n.choose i : ℝ) / (((n - i : ℕ) : ℝ) + 1)) (n + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : n + 1 - 1 - i = n - i := by omega
    rw [hsub, Nat.choose_symm hi_le, Nat.sub_sub_self hi_le]
  rw [hsplit, href, sum_range_choose_div_succ]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn1, hn2]; ring

private lemma case4_pos_coeff_pos {n : ℕ} (hn : 2 ≤ n) :
    (0 : ℝ) < 2 ^ n - (2 ^ (n + 1) - 1) / ((n : ℝ) + 1) +
      4 * (2 ^ (n + 1) - 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) -
      3 * (2 ^ (n + 2) - (n : ℝ) - 3) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) - 1 / 2 := by
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
  rw [← mul_pos_iff_of_pos_right hden]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hid : (2 ^ n - (2 ^ (n + 1) - 1) / ((n : ℝ) + 1) +
      4 * (2 ^ (n + 1) - 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) -
      3 * (2 ^ (n + 2) - (n : ℝ) - 3) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) - 1 / 2) *
      (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) =
      2 * ((n : ℝ) - 2) * ((n : ℝ) + 3) * 2 ^ n + (-(n : ℝ) ^ 2 + 5 * (n : ℝ) + 12) := by
    field_simp [hn1, hn2]; ring
  rw [hid]
  rcases eq_or_lt_of_le hn with rfl | hn3
  · norm_num
  · have hn_ge : 3 ≤ n := hn3
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (show 2 ^ 3 ≤ 2 ^ n from Nat.pow_le_pow_right (by norm_num) hn_ge)
    have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have hprod : 16 * ((n : ℝ) - 2) * ((n : ℝ) + 3) ≤
        2 * ((n : ℝ) - 2) * ((n : ℝ) + 3) * (2 : ℝ) ^ n := by
      have hfac_nn : 0 ≤ 2 * ((n : ℝ) - 2) * ((n : ℝ) + 3) := by nlinarith
      nlinarith
    nlinarith

private lemma case4_pos_cauchy_pos {α' : ℝ} (hα : 0 < α') :
    0 < Real.exp (2 * α') - Real.exp α' * lomaxSeries 1 1 α' -
      2 * Real.exp α' * lomaxSeries 2 1 α' + 2 * lomaxSeries 1 1 α' ^ 2 := by
  let e : ℕ → ℝ := fun i ↦ α' ^ i / (i ! : ℝ)
  let s₁ : ℕ → ℝ := fun i ↦ (1 / ((i : ℝ) + 1)) * (α' ^ i / (i ! : ℝ))
  let s₂ : ℕ → ℝ := fun i ↦ (1 / ((i : ℝ) + 1) ^ 2) * (α' ^ i / (i ! : ℝ))
  have he_norm : Summable (fun i ↦ ‖e i‖) := (Real.summable_pow_div_factorial α').norm
  have hs1_norm : Summable (fun i ↦ ‖s₁ i‖) := by
    simpa [s₁] using (summable_lomaxSeries zero_le_one one_pos α').norm
  have hs2_norm : Summable (fun i ↦ ‖s₂ i‖) := by
    refine (summable_lomaxSeries zero_le_two one_pos α').norm.congr fun i ↦ ?_
    simp [s₂]
  have he_eq : Real.exp α' = ∑' i : ℕ, e i := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hs1_eq : lomaxSeries 1 1 α' = ∑' i : ℕ, s₁ i := by
    rw [lomaxSeries_def]; exact tsum_congr fun i ↦ by simp [s₁]
  have hs2_eq : lomaxSeries 2 1 α' = ∑' i : ℕ, s₂ i := by
    rw [lomaxSeries_def]; exact tsum_congr fun i ↦ by simp [s₂]
  have he2_sum : Summable (fun n : ℕ ↦ (2 * α') ^ n / (n ! : ℝ)) :=
    Real.summable_pow_div_factorial (2 * α')
  have he2_eq : Real.exp (2 * α') = ∑' n : ℕ, (2 * α') ^ n / (n ! : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hp1 := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm he_norm hs1_norm
  have hp2 := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm he_norm hs2_norm
  have hp11 := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs1_norm hs1_norm
  have hsp1 : Summable (fun n ↦ ∑ k ∈ Finset.range (n + 1), e k * s₁ (n - k)) :=
    (summable_norm_sum_mul_range_of_summable_norm he_norm hs1_norm).of_norm
  have hsp2 : Summable (fun n ↦ ∑ k ∈ Finset.range (n + 1), e k * s₂ (n - k)) :=
    (summable_norm_sum_mul_range_of_summable_norm he_norm hs2_norm).of_norm
  have hsp11 : Summable (fun n ↦ ∑ k ∈ Finset.range (n + 1), s₁ k * s₁ (n - k)) :=
    (summable_norm_sum_mul_range_of_summable_norm hs1_norm hs1_norm).of_norm
  have hcomb : Real.exp (2 * α') - Real.exp α' * lomaxSeries 1 1 α' -
      2 * Real.exp α' * lomaxSeries 2 1 α' + 2 * lomaxSeries 1 1 α' ^ 2 =
      ∑' n : ℕ, ((2 * α') ^ n / (n ! : ℝ) -
        (∑ k ∈ Finset.range (n + 1), e k * s₁ (n - k)) -
        2 * (∑ k ∈ Finset.range (n + 1), e k * s₂ (n - k)) +
        2 * (∑ k ∈ Finset.range (n + 1), s₁ k * s₁ (n - k))) := by
    rw [he2_eq, he_eq, hs1_eq, hs2_eq, sq, hp1, mul_assoc (2 : ℝ), hp2, hp11, ← tsum_mul_left,
      ← tsum_mul_left, ← he2_sum.tsum_sub hsp1,
      ← (he2_sum.sub hsp1).tsum_sub (hsp2.mul_left 2),
      ← ((he2_sum.sub hsp1).sub (hsp2.mul_left 2)).tsum_add (hsp11.mul_left 2)]
  have hfac_prod : ∀ n k : ℕ, k ≤ n →
      (α' ^ k / (k ! : ℝ)) * (α' ^ (n - k) / ((n - k)! : ℝ)) =
        (n.choose k : ℝ) * (α' ^ n / (n ! : ℝ)) := fun n k hk ↦ by
    have hch := Nat.choose_mul_factorial_mul_factorial hk
    have hch_r : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
      exact_mod_cast hch
    have hf1 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hf2 : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hf3 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hk]
    rw [← mul_div_assoc, div_eq_div_iff (mul_ne_zero hf1 hf2) hf3]
    linear_combination α' ^ n * hch_r.symm
  have hterm_ge : ∀ n : ℕ,
      (if 2 ≤ n then (2 ^ n - (2 ^ (n + 1) - 1) / ((n : ℝ) + 1) +
        4 * (2 ^ (n + 1) - 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) -
        3 * (2 ^ (n + 2) - (n : ℝ) - 3) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) - 1 / 2) *
        (α' ^ n / (n ! : ℝ)) else 0) ≤
      ((2 * α') ^ n / (n ! : ℝ) -
        (∑ k ∈ Finset.range (n + 1), e k * s₁ (n - k)) -
        2 * (∑ k ∈ Finset.range (n + 1), e k * s₂ (n - k)) +
        2 * (∑ k ∈ Finset.range (n + 1), s₁ k * s₁ (n - k))) := fun n ↦ by
    rcases lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · simp [e, s₁, s₂]
      · simp [e, s₁, s₂, Finset.sum_range_succ]; ring_nf; exact le_rfl
    · simp only [hn2, ↓reduceIte]
      have hs1_sum : ∑ k ∈ Finset.range (n + 1), e k * s₁ (n - k) =
          ((2 ^ (n + 1) - 1) / ((n : ℝ) + 1)) * (α' ^ n / (n ! : ℝ)) := by
        rw [← Finset.sum_range_reflect (fun k ↦ e k * s₁ (n - k)) (n + 1)]
        simp only [Nat.add_sub_cancel]
        have hcon : ∀ i ∈ Finset.range (n + 1),
            e (n - i) * s₁ (n - (n - i)) =
              ((n.choose i : ℝ) / ((i : ℝ) + 1)) * (α' ^ n / (n ! : ℝ)) := fun i hi ↦ by
          have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Nat.sub_sub_self hi_le]
          dsimp [e, s₁]
          rw [mul_left_comm, mul_comm (α' ^ (n - i) / _), hfac_prod n i hi_le]; ring
        rw [Finset.sum_congr rfl hcon, ← Finset.sum_mul, sum_range_choose_div_succ]
      have hs11_sum : ∑ k ∈ Finset.range (n + 1), s₁ k * s₁ (n - k) =
          (2 * (2 ^ (n + 1) - 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
            (α' ^ n / (n ! : ℝ)) := by
        have hcon : ∀ i ∈ Finset.range (n + 1),
            s₁ i * s₁ (n - i) =
              ((n.choose i : ℝ) / (((i : ℝ) + 1) * (((n - i : ℕ) : ℝ) + 1))) *
                (α' ^ n / (n ! : ℝ)) := fun i hi ↦ by
          have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          dsimp [s₁]
          calc (1 / ((i : ℝ) + 1) * (α' ^ i / (i ! : ℝ))) *
                (1 / (((n - i : ℕ) : ℝ) + 1) * (α' ^ (n - i) / ((n - i)! : ℝ)))
              = (1 / ((i : ℝ) + 1) * (1 / (((n - i : ℕ) : ℝ) + 1))) *
                  ((α' ^ i / (i ! : ℝ)) * (α' ^ (n - i) / ((n - i)! : ℝ))) :=
                mul_mul_mul_comm _ _ _ _
            _ = (1 / (((i : ℝ) + 1) * (((n - i : ℕ) : ℝ) + 1))) *
                  ((n.choose i : ℝ) * (α' ^ n / (n ! : ℝ))) := by
                rw [one_div_mul_one_div, hfac_prod n i hi_le]
            _ = ((n.choose i : ℝ) / (((i : ℝ) + 1) * (((n - i : ℕ) : ℝ) + 1))) *
                  (α' ^ n / (n ! : ℝ)) := by ring
        rw [Finset.sum_congr rfl hcon, ← Finset.sum_mul, sum_range_choose_div_symm]
      have hs2_le : ∑ k ∈ Finset.range (n + 1), e k * s₂ (n - k) ≤
          ((3 / 2) * ((2 ^ (n + 2) - (n : ℝ) - 3) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) + 1 / 4) *
            (α' ^ n / (n ! : ℝ)) := by
        rw [← Finset.sum_range_reflect (fun k ↦ e k * s₂ (n - k)) (n + 1)]
        simp only [Nat.add_sub_cancel]
        have hcon : ∀ i ∈ Finset.range (n + 1),
            e (n - i) * s₂ (n - (n - i)) ≤
              ((3 / 2) * ((n.choose i : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2))) +
                (if i = 0 then (1 / 4 : ℝ) else 0)) * (α' ^ n / (n ! : ℝ)) := fun i hi ↦ by
          have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Nat.sub_sub_self hi_le]
          dsimp [e, s₂]
          rw [show (α' ^ (n - i) / ((n - i)! : ℝ)) *
              (1 / ((i : ℝ) + 1) ^ 2 * (α' ^ i / (i ! : ℝ))) =
              (1 / ((i : ℝ) + 1) ^ 2) *
                ((α' ^ i / (i ! : ℝ)) * (α' ^ (n - i) / ((n - i)! : ℝ))) by ring,
            hfac_prod n i hi_le, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rcases eq_or_ne i 0 with rfl | hi0
          · simp; norm_num
          · simp only [hi0, ↓reduceIte, add_zero]
            have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi0
            rw [one_div_mul_eq_div, mul_div_assoc',
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hc1 : (0 : ℝ) ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
            have hpoly : ((i : ℝ) + 1) * ((i : ℝ) + 2) ≤ (3 / 2 : ℝ) * ((i : ℝ) + 1) ^ 2 := by
              nlinarith
            nlinarith [mul_le_mul_of_nonneg_left hpoly hc1]
        refine (Finset.sum_le_sum hcon).trans_eq ?_
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_range_choose_div_succ_mul_succ,
          Finset.sum_ite_eq' (Finset.range (n + 1)) 0 (fun _ ↦ (1 / 4 : ℝ))]
        simp
      have hpow2 : (2 * α') ^ n / (n ! : ℝ) = (2 : ℝ) ^ n * (α' ^ n / (n ! : ℝ)) := by
        rw [mul_pow]; ring
      calc (2 ^ n - (2 ^ (n + 1) - 1) / ((n : ℝ) + 1) +
            4 * (2 ^ (n + 1) - 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) -
            3 * (2 ^ (n + 2) - (n : ℝ) - 3) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) - 1 / 2) *
            (α' ^ n / (n ! : ℝ))
          = (2 : ℝ) ^ n * (α' ^ n / (n ! : ℝ)) -
              ((2 ^ (n + 1) - 1) / ((n : ℝ) + 1)) * (α' ^ n / (n ! : ℝ)) -
              2 * (((3 / 2) * ((2 ^ (n + 2) - (n : ℝ) - 3) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) +
                1 / 4) * (α' ^ n / (n ! : ℝ))) +
              2 * ((2 * (2 ^ (n + 1) - 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
                (α' ^ n / (n ! : ℝ))) := by ring
        _ ≤ (2 * α') ^ n / (n ! : ℝ) - (∑ k ∈ Finset.range (n + 1), e k * s₁ (n - k)) -
              2 * (∑ k ∈ Finset.range (n + 1), e k * s₂ (n - k)) +
              2 * (∑ k ∈ Finset.range (n + 1), s₁ k * s₁ (n - k)) := by
            rw [hs1_sum, hs11_sum, hpow2]; linarith
  rw [hcomb]
  have hsum_tot : Summable (fun n ↦ (2 * α') ^ n / (n ! : ℝ) -
      (∑ k ∈ Finset.range (n + 1), e k * s₁ (n - k)) -
      2 * (∑ k ∈ Finset.range (n + 1), e k * s₂ (n - k)) +
      2 * (∑ k ∈ Finset.range (n + 1), s₁ k * s₁ (n - k))) :=
    ((he2_sum.sub hsp1).sub (hsp2.mul_left 2)).add (hsp11.mul_left 2)
  refine hsum_tot.tsum_pos (fun n ↦ ?_) 2 ?_
  · refine le_trans ?_ (hterm_ge n)
    split_ifs with hn2
    · exact mul_nonneg (case4_pos_coeff_pos hn2).le (by positivity)
    · exact le_rfl
  · refine lt_of_lt_of_le ?_ (hterm_ge 2)
    simp only [le_refl, ↓reduceIte]
    exact mul_pos (case4_pos_coeff_pos (le_refl 2)) (by positivity)

/-- Sharp global Case IV (`β' = 1, γ' = 1`) correlation bounds (`main.tex:911`, Table 2):
`0 < lomaxRho α' 1 1 δ' 1 < √3 / 3`. -/
theorem lomaxRho_caseIV_pos_bounds {α' δ' : ℝ} (hα : 0 < α') (hδ : 0 ≤ δ') :
    0 < lomaxRho α' 1 1 δ' 1 ∧ lomaxRho α' 1 1 δ' 1 < Real.sqrt 3 / 3 := by
  have hp : IsLomaxParams α' 1 1 δ' 1 := by
    rw [isLomaxParams_iff]; refine ⟨hα, one_pos, one_pos, one_ne_zero, by linarith, hδ⟩
  have hpos := lomaxRho_pos_of_beta_pos hp one_pos
  have hv_pos := lomaxVarSnd_pos hp
  have he2_pos : 0 < Real.exp (2 * α') := Real.exp_pos _
  have hcauchy : 0 < 1 - Real.exp (-α') * lomaxSeries 1 1 α' -
      2 * (Real.exp (-α') * lomaxSeries 2 1 α') +
      2 * (Real.exp (-α') * lomaxSeries 1 1 α') ^ 2 := by
    have hmul := case4_pos_cauchy_pos hα
    have he2 : Real.exp (2 * α') = Real.exp α' ^ 2 := by rw [← Real.exp_nat_mul]; simp
    have hneg : Real.exp (-α') = (Real.exp α')⁻¹ := Real.exp_neg α'
    have hne : Real.exp α' ≠ 0 := Real.exp_ne_zero α'
    rw [← mul_pos_iff_of_pos_right he2_pos]
    convert hmul using 1
    rw [he2, hneg]; field_simp [hne]
  have hvar_ge : 3 * (Real.exp (-α') * lomaxSeries 2 1 α' -
        (Real.exp (-α') * lomaxSeries 1 1 α') ^ 2) <
      lomaxVarSnd α' 1 1 δ' 1 := by
    rw [lomaxVarSnd_def]
    simp only [mul_one, one_pow, one_mul]
    linarith
  have hvarRate_eq :
      Var[fun x₁ : ℕ ↦ (lomaxCondRateNN 1 1 δ' 1 x₁ : ℝ); poissonMeasure α'.toNNReal] =
        Real.exp (-α') * lomaxSeries 2 1 α' - (Real.exp (-α') * lomaxSeries 1 1 α') ^ 2 := by
    have h := lomax_varSnd_eq_mean_add_varRate hp
    have hm : ∫ x₁ : ℕ, (lomaxCondRateNN 1 1 δ' 1 x₁ : ℝ) ∂poissonMeasure α'.toNNReal =
        lomaxMeanSnd α' 1 1 δ' 1 := by
      rw [← integral_snd_lomaxMeasure hp, lomaxMeasure_def, integral_snd_pseudoPoissonMeasure _ _
        ((memLp_lomaxCondRateNN hp).integrable one_le_two)]
    rw [hm, lomaxVarSnd_def, lomaxMeanSnd_def] at h
    simp only [mul_one, one_pow, one_mul] at h ⊢
    linarith
  have hcs := lomaxCov_sq_le_mul_varRate hp
  rw [hvarRate_eq] at hcs
  have hsq : lomaxRho α' 1 1 δ' 1 ^ 2 < 1 / 3 := by
    rw [lomaxRho_sq_eq hp, div_lt_div_iff₀ (mul_pos hα hv_pos) zero_lt_three]
    nlinarith
  have hrt : Real.sqrt (1 / 3 : ℝ) = Real.sqrt 3 / 3 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 3), div_pow,
      Real.sq_sqrt zero_le_three]
    norm_num
  have hlt : lomaxRho α' 1 1 δ' 1 < Real.sqrt (1 / 3 : ℝ) := by
    rw [← Real.sqrt_sq hpos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  exact ⟨hpos, hrt ▸ hlt⟩

/-! ### 3. Lifted `IsLomaxPseudoPoisson` Table 2 bounds (general, Case III/V, I(+), IV(+)) -/

section Lifted
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₁ X₂ : Ω → ℕ} {α' β' γ' δ' η' : ℝ}

/-- Lifted strict global correlation bounds `-1 < pearsonCorr < 1` (`main.tex:872, 958, 961`). -/
theorem IsLomaxPseudoPoisson.pearsonCorr_strict_bounds
    (hlaw : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η') (hp : IsLomaxParams α' β' γ' δ' η') :
    -1 < pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P ∧
      pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P < 1 := by
  rw [hlaw.pearsonCorr_eq hp]; exact lomaxRho_strict_bounds hp

/-- Lifted Case III (`δ' = 0`) bounds: `0 < pearsonCorr < 1` (`main.tex:632, 958`). -/
theorem IsLomaxPseudoPoisson.pearsonCorr_caseIII_pos_bounds
    (hlaw : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η') (h : IsLomaxCaseIII α' β' γ' δ' η') :
    0 < pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P ∧
      pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P < 1 := by
  rw [hlaw.pearsonCorr_eq h.isLomaxUnitEta.isLomaxParams]; exact lomaxRho_caseIII_pos_bounds h

/-- Lifted Case V (`δ' = 0, γ' = 1`) bounds: `0 < pearsonCorr < 1` (`main.tex:632`). -/
theorem IsLomaxPseudoPoisson.pearsonCorr_caseV_pos_bounds
    (hlaw : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η') (h : IsLomaxCaseV α' β' γ' δ' η') :
    0 < pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P ∧
      pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P < 1 := by
  rw [hlaw.pearsonCorr_eq h.isLomaxCaseIII.isLomaxUnitEta.isLomaxParams]
  exact lomaxRho_caseV_pos_bounds h

/-- Lifted Case I (`β' = 1`) bounds: `0 < pearsonCorr < √2 / 2` (`main.tex:872, 959`). -/
theorem IsLomaxPseudoPoisson.pearsonCorr_caseI_pos_bounds
    (hlaw : IsLomaxPseudoPoisson P X₁ X₂ α' 1 γ' δ' 1)
    (hα : 0 < α') (hγ : 0 < γ') (hδ : 0 ≤ δ') :
    0 < pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P ∧
      pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P < Real.sqrt 2 / 2 := by
  have hp : IsLomaxParams α' 1 γ' δ' 1 := by
    rw [isLomaxParams_iff]; refine ⟨hα, hγ, one_pos, one_ne_zero, by linarith, hδ⟩
  rw [hlaw.pearsonCorr_eq hp]; exact lomaxRho_caseI_pos_bounds hα hγ hδ

/-- Lifted Case IV (`β' = 1, γ' = 1`) bounds: `0 < pearsonCorr < √3 / 3` (`main.tex:911`). -/
theorem IsLomaxPseudoPoisson.pearsonCorr_caseIV_pos_bounds
    (hlaw : IsLomaxPseudoPoisson P X₁ X₂ α' 1 1 δ' 1) (hα : 0 < α') (hδ : 0 ≤ δ') :
    0 < pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P ∧
      pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P < Real.sqrt 3 / 3 := by
  have hp : IsLomaxParams α' 1 1 δ' 1 := by
    rw [isLomaxParams_iff]; refine ⟨hα, one_pos, one_pos, one_ne_zero, by linarith, hδ⟩
  rw [hlaw.pearsonCorr_eq hp]; exact lomaxRho_caseIV_pos_bounds hα hδ

end Lifted

end Papers.arxiv_2511_14741
