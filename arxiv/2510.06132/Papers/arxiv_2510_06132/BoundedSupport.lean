module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soufiane Atouani, Olivier Marchal, Julyan
   Arbel, "Optimal sub-Gaussian variance proxy for 3-mass distributions", arXiv:2510.06132,
   https://arxiv.org/abs/2510.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06132.GeneralCharacterization

/-!
# Bounded-Support Asymptotics for Sub-Gaussian Variance Proxies

Formalizes the bounded-support completion of Proposition 2.1 (`AsymptInf`) from Section 2 and
Appendix A of `arXiv:2510.06132`: every bounded a.e.-measurable random variable has finite
exponential moments everywhere, satisfies `M_Y(λ) = o(λ^2)`, is sub-Gaussian, and obeys
`g_Y''(λ; s) → s` as `λ → ±∞`.

## Main declarations

* `Papers.arxiv_2510_06132.integrableExpSet_sub_mean_eq_univ_of_bounded`
* `Papers.arxiv_2510_06132.tendsto_centeredCGF_div_sq_of_bounded`
* `Papers.arxiv_2510_06132.asymptInf_bounded`

## Source correspondence

* `arxive.tex` (Section 2, Proposition 2.1 `AsymptInf`, and
  Appendix A proof).

## Formalization notes

* `AsymptInf`: the second-derivative limit `g_Y''(λ; s) → s` does not hold from `M_Y(λ) = o(λ^2)`
  alone; this module proves it under bounded support (see `Errata.lean` for an unbounded
  counterexample with `M_Y(λ) = o(λ^2)`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal

namespace Papers.arxiv_2510_06132

section BoundedSupport

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}

/-- Boundedness of `X` implies `integrableExpSet (X - P[X]) P = Set.univ`. -/
lemma integrableExpSet_sub_mean_eq_univ_of_bounded [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hbd : ∃ M : ℝ, ∀ᵐ ω ∂P, |X ω| ≤ M) :
    integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ := by
  obtain ⟨M, hM⟩ := hbd
  ext t
  simp only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true]
  refine ⟨(hX.sub_const P[X] |>.const_mul t |>.exp).aestronglyMeasurable, ?_⟩
  refine HasFiniteIntegral.of_bounded (C := Real.exp (|t| * (M + |P[X]|))) ?_
  filter_upwards [hM] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc
    t * (X ω - P[X]) ≤ |t * (X ω - P[X])| := le_abs_self _
    _ = |t| * |X ω - P[X]| := abs_mul t _
    _ ≤ |t| * (|X ω| + |P[X]|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg t)
    _ ≤ |t| * (M + |P[X]|) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)

/-- Boundedness of `X` implies `M_Y(λ) = o(λ^2)` as `|λ| → ∞`. -/
lemma tendsto_centeredCGF_div_sq_of_bounded [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hbd : ∃ M : ℝ, ∀ᵐ ω ∂P, |X ω| ≤ M) :
    Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbd
  set C : ℝ := max M 0 + |P[X]| with hC_def
  have hC_nonneg : 0 ≤ C := by positivity
  have hbound (lam : ℝ) : |centeredCGF X P lam| ≤ |lam| * C := by
    have hhi : ∀ᵐ ω ∂P, Real.exp (lam * (X ω - P[X])) ≤ Real.exp (|lam| * C) := by
      filter_upwards [hM] with ω hω
      rw [Real.exp_le_exp]
      have hsub : |X ω - P[X]| ≤ C := (abs_sub _ _).trans (by linarith [le_max_left M 0])
      exact (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsub (abs_nonneg _))
    have hlo : ∀ᵐ ω ∂P, Real.exp (-(|lam| * C)) ≤ Real.exp (lam * (X ω - P[X])) := by
      filter_upwards [hM] with ω hω
      rw [Real.exp_le_exp]
      have hsub : |X ω - P[X]| ≤ C := (abs_sub _ _).trans (by linarith [le_max_left M 0])
      have habs : |lam * (X ω - P[X])| ≤ |lam| * C := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
      linarith [neg_abs_le (lam * (X ω - P[X]))]
    have hint : Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P := by
      have hexp := integrableExpSet_sub_mean_eq_univ_of_bounded hX ⟨M, hM⟩
      have hmem : lam ∈ integrableExpSet (fun ω ↦ X ω - P[X]) P := by rw [hexp]; trivial
      exact hmem
    have hpos : 0 < mgf (fun ω ↦ X ω - P[X]) P lam := mgf_pos hint
    have hmgf_hi : mgf (fun ω ↦ X ω - P[X]) P lam ≤ Real.exp (|lam| * C) := by
      simpa [mgf, integral_const, probReal_univ] using
        integral_mono_ae hint (integrable_const _) hhi
    have hmgf_lo : Real.exp (-(|lam| * C)) ≤ mgf (fun ω ↦ X ω - P[X]) P lam := by
      simpa [mgf, integral_const, probReal_univ] using
        integral_mono_ae (integrable_const _) hint hlo
    rw [centeredCGF_def, cgf, abs_le]
    refine ⟨?_, ?_⟩
    · rw [← Real.log_exp (-(|lam| * C))]
      exact Real.log_le_log (Real.exp_pos _) hmgf_lo
    · rw [← Real.log_exp (|lam| * C)]
      exact Real.log_le_log hpos hmgf_hi
  have h0 : Tendsto (fun lam : ℝ ↦ C / |lam|) (atBot ⊔ atTop) (𝓝 0) := by
    have habs : Tendsto (fun lam : ℝ ↦ |lam|) (atBot ⊔ atTop) atTop :=
      tendsto_sup.mpr ⟨tendsto_abs_atBot_atTop, tendsto_abs_atTop_atTop⟩
    exact tendsto_const_nhds.div_atTop habs
  have h0neg : Tendsto (fun lam : ℝ ↦ -(C / |lam|)) (atBot ⊔ atTop) (𝓝 0) := by
    simpa using h0.neg
  have hne : ∀ᶠ lam : ℝ in atBot ⊔ atTop, lam ≠ 0 := by
    rw [eventually_sup, eventually_atBot, eventually_atTop]
    exact ⟨⟨-1, fun x hx ↦ by linarith⟩, ⟨1, fun x hx ↦ by linarith⟩⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0neg h0 ?_ ?_
  · filter_upwards [hne] with lam hne
    have h1 := neg_abs_le (centeredCGF X P lam)
    have h2 := hbound lam
    have hdiv : -(C / |lam|) = -(|lam| * C) / lam ^ 2 := by
      rw [← sq_abs lam]
      field_simp [abs_ne_zero.mpr hne]
    rw [hdiv]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg lam)
  · filter_upwards [hne] with lam hne
    have h1 := le_abs_self (centeredCGF X P lam)
    have h2 := hbound lam
    have hdiv : |lam| * C / lam ^ 2 = C / |lam| := by
      rw [← sq_abs lam]
      field_simp [abs_ne_zero.mpr hne]
    rw [← hdiv]
    exact div_le_div_of_nonneg_right (h1.trans h2) (sq_nonneg lam)

/-- Auxiliary bound: for a bounded a.e.-measurable random variable `X`, the tilted variance
`iteratedDeriv 2 (centeredCGF X P) lam` tends to `0` as `lam → +∞`. -/
private lemma tendsto_iteratedDeriv_two_centeredCGF_atTop_of_bounded [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hbd : ∃ M : ℝ, ∀ᵐ ω ∂P, |X ω| ≤ M) :
    Tendsto (iteratedDeriv 2 (centeredCGF X P)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbd
  set Y : Ω → ℝ := fun ω ↦ X ω - P[X]
  set C : ℝ := max M 0 + |P[X]| + 1
  have hexp : integrableExpSet Y P = Set.univ :=
    integrableExpSet_sub_mean_eq_univ_of_bounded hX ⟨M, hM⟩
  have hY_meas : AEMeasurable Y P := hX.sub_const P[X]
  set Y₀ : Ω → ℝ := hY_meas.mk Y
  have hY_ae : Y =ᵐ[P] Y₀ := hY_meas.ae_eq_mk
  have hY₀_meas : Measurable Y₀ := hY_meas.measurable_mk
  have hY₀_bd : ∀ᵐ ω ∂P, |Y₀ ω| ≤ C - 1 := by
    filter_upwards [hM, hY_ae] with ω hω hEq
    rw [← hEq]
    calc
      |Y ω| ≤ |X ω| + |P[X]| := abs_sub _ _
      _ ≤ M + |P[X]| := by linarith
      _ ≤ C - 1 := by simp only [C]; linarith [le_max_left M 0]
  have hC_pos : 0 < C := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := Real.sqrt (ε / 2) / 4 with hη_def
  have hη_pos : 0 < η := by positivity
  set S : Set ℝ := {a : ℝ | P {ω | a < Y₀ ω} ≠ 0}
  have hnegC_mem : -C ∈ S := by
    have hnull : P {ω | Y₀ ω ≤ -C} = 0 := by
      rw [show {ω | Y₀ ω ≤ -C} = {ω | ¬(-C < Y₀ ω)} by ext; simp, ← ae_iff]
      filter_upwards [hY₀_bd] with ω hω
      linarith [neg_abs_le (Y₀ ω)]
    have huniv : ({ω | -C < Y₀ ω} : Set Ω) = {ω | Y₀ ω ≤ -C}ᶜ := by
      ext ω; simp
    intro hzero
    have htot : P univ = 0 := by
      rw [← union_compl_self {ω | Y₀ ω ≤ -C}]
      exact measure_union_null hnull (huniv ▸ hzero)
    simp at htot
  have hS_ne : S.Nonempty := ⟨-C, hnegC_mem⟩
  have hS_bdd : BddAbove S := by
    refine ⟨C, fun a ha ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    apply ha
    rw [show {ω | a < Y₀ ω} = {ω | ¬(Y₀ ω ≤ a)} by ext; simp, ← ae_iff]
    filter_upwards [hY₀_bd] with ω hω
    linarith [le_abs_self (Y₀ ω)]
  set m : ℝ := sSup S
  have hm_bd : |m| ≤ C := by
    refine abs_le.mpr ⟨le_csSup hS_bdd hnegC_mem, csSup_le hS_ne fun a ha ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    apply ha
    rw [show {ω | a < Y₀ ω} = {ω | ¬(Y₀ ω ≤ a)} by ext; simp, ← ae_iff]
    filter_upwards [hY₀_bd] with ω hω
    linarith [le_abs_self (Y₀ ω)]
  have hhi_null : P {ω | m + η < Y₀ ω} = 0 := by
    by_contra hne
    linarith [le_csSup hS_bdd (show m + η ∈ S from hne)]
  have hm_sub : m - η < m := by linarith
  obtain ⟨a, haS, ha_gt⟩ := exists_lt_of_lt_csSup hS_ne hm_sub
  set B : Set Ω := {ω | m - η < Y₀ ω}
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const hY₀_meas
  have hB_pos : 0 < P.real B := by
    have hsub : {ω | a < Y₀ ω} ⊆ B := fun ω hω ↦ lt_trans ha_gt hω
    have hB_ne : P B ≠ 0 := fun h0 ↦ haS (measure_mono_null hsub h0)
    rw [measureReal_def]
    exact ENNReal.toReal_pos hB_ne (measure_ne_top P B)
  set A : Set Ω := {ω | Y₀ ω ≤ m - 2 * η}
  have hA_meas : MeasurableSet A := measurableSet_le hY₀_meas measurable_const
  have h_tilt_le (lam : ℝ) :
      iteratedDeriv 2 (centeredCGF X P) lam ≤
        (∫ ω, (Y₀ ω - m) ^ 2 * Real.exp (lam * Y₀ ω) ∂P) / mgf Y₀ P lam := by
    have hlam : lam ∈ interior (integrableExpSet Y P) := by rw [hexp, interior_univ]; trivial
    rw [iteratedDeriv_two_centeredCGF_eq_variance_tilted hlam]
    set μ := P.tilted (fun ω ↦ lam * Y ω)
    have h_int_exp : Integrable (fun ω ↦ Real.exp (lam * Y ω)) P := by
      have hmem : lam ∈ integrableExpSet Y P := by rw [hexp]; trivial
      exact hmem
    have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_tilted h_int_exp
    have hY_μ : Y =ᵐ[μ] Y₀ := (tilted_absolutelyContinuous _ _).ae_eq hY_ae
    have hY₀_memLp2 : MemLp Y₀ 2 μ := (memLp_tilted_mul hlam 2).ae_eq hY_μ
    have hY₀_int : Integrable Y₀ μ := hY₀_memLp2.integrable (by simp)
    have hμ_var : Var[Y; μ] = Var[Y₀; μ] := variance_congr hY_μ
    have hμY₀ : Var[Y₀; μ] = ∫ ω, (Y₀ ω - μ[Y₀]) ^ 2 ∂μ :=
      variance_eq_integral hY₀_meas.aemeasurable
    have h_diff : ∫ ω, (Y₀ ω - m) ^ 2 ∂μ =
        ∫ ω, (Y₀ ω - μ[Y₀]) ^ 2 ∂μ + (μ[Y₀] - m) ^ 2 := by
      have hpt : (fun ω ↦ (Y₀ ω - m) ^ 2) =
          fun ω ↦ ((Y₀ ω - μ[Y₀]) ^ 2 + 2 * (μ[Y₀] - m) * (Y₀ ω - μ[Y₀])) +
            (μ[Y₀] - m) ^ 2 := by
        ext ω; ring
      have h_int_sq : Integrable (fun ω ↦ (Y₀ ω - μ[Y₀]) ^ 2) μ := by
        have hmem := ((hY₀_memLp2.sub (memLp_const μ[Y₀])).norm_rpow_div 2).integrable
          (by rw [ENNReal.div_self (by norm_num) (by norm_num)])
        refine hmem.congr (ae_of_all _ fun ω ↦ ?_)
        simp [Real.norm_eq_abs]
      have h_int_lin : Integrable (fun ω ↦ 2 * (μ[Y₀] - m) * (Y₀ ω - μ[Y₀])) μ :=
        (hY₀_int.sub (integrable_const _)).const_mul _
      have h_int_12 : Integrable
          (fun ω ↦ (Y₀ ω - μ[Y₀]) ^ 2 + 2 * (μ[Y₀] - m) * (Y₀ ω - μ[Y₀])) μ :=
        h_int_sq.add h_int_lin
      rw [hpt, integral_add h_int_12 (integrable_const _),
        integral_add h_int_sq h_int_lin, integral_const_mul,
        integral_sub hY₀_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        one_mul, sub_self, mul_zero, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h_var_le : Var[Y; μ] ≤ ∫ ω, (Y₀ ω - m) ^ 2 ∂μ := by
      rw [hμ_var, hμY₀, h_diff]
      linarith [sq_nonneg (μ[Y₀] - m)]
    refine h_var_le.trans_eq ?_
    have hμ_eq : μ = P.tilted (fun ω ↦ lam * Y₀ ω) :=
      tilted_congr (hY_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
    rw [hμ_eq, integral_tilted_mul_eq_mgf, ← integral_div]
    simp only [smul_eq_mul]
    congr 1 with ω
    ring
  have hmgf_pos (lam : ℝ) : 0 < mgf Y₀ P lam := by
    refine mgf_pos ?_
    have hexp0 : lam ∈ integrableExpSet Y P := by rw [hexp]; trivial
    exact (hexp0.congr (hY_ae.mono fun ω hω ↦ by simp [hω]))
  have hmgf_lo {lam : ℝ} (hlam : 0 ≤ lam) :
      P.real B * Real.exp (lam * (m - η)) ≤ mgf Y₀ P lam := by
    have hint0 : Integrable (fun ω ↦ Real.exp (lam * Y₀ ω)) P := by
      have hexp0 : lam ∈ integrableExpSet Y P := by rw [hexp]; trivial
      exact (hexp0.congr (hY_ae.mono fun ω hω ↦ by simp [hω]))
    calc
      P.real B * Real.exp (lam * (m - η))
        = ∫ _ in B, Real.exp (lam * (m - η)) ∂P := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ ω in B, Real.exp (lam * Y₀ ω) ∂P := by
          refine setIntegral_mono_on (integrable_const _).integrableOn hint0.integrableOn hB_meas
            fun ω hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hlam)
      _ ≤ ∫ ω, Real.exp (lam * Y₀ ω) ∂P :=
          setIntegral_le_integral hint0 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have h_bound {lam : ℝ} (hlam : 0 ≤ lam) :
      iteratedDeriv 2 (centeredCGF X P) lam ≤
        (2 * C) ^ 2 / P.real B * Real.exp (-lam * η) + (2 * η) ^ 2 := by
    have hint0 : Integrable (fun ω ↦ Real.exp (lam * Y₀ ω)) P := by
      have hexp0 : lam ∈ integrableExpSet Y P := by rw [hexp]; trivial
      exact (hexp0.congr (hY_ae.mono fun ω hω ↦ by simp [hω]))
    have hint_prod : Integrable (fun ω ↦ (Y₀ ω - m) ^ 2 * Real.exp (lam * Y₀ ω)) P := by
      refine Integrable.mono' (hint0.const_mul ((2 * C) ^ 2))
        (((hY₀_meas.sub_const m).pow_const 2).mul
          (hY₀_meas.const_mul lam |>.exp)).aestronglyMeasurable ?_
      filter_upwards [hY₀_bd] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      have hsq : (Y₀ ω - m) ^ 2 ≤ (2 * C) ^ 2 := by
        have h1 : |Y₀ ω - m| ≤ 2 * C := (abs_sub _ _).trans (by linarith)
        nlinarith [sq_abs (Y₀ ω - m), abs_nonneg (Y₀ ω - m)]
      exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    have hsplit :
        ∫ ω, (Y₀ ω - m) ^ 2 * Real.exp (lam * Y₀ ω) ∂P =
          (∫ ω in A, (Y₀ ω - m) ^ 2 * Real.exp (lam * Y₀ ω) ∂P) +
            (∫ ω in Aᶜ, (Y₀ ω - m) ^ 2 * Real.exp (lam * Y₀ ω) ∂P) :=
      (integral_add_compl hA_meas hint_prod).symm
    have hA_bd :
        ∫ ω in A, (Y₀ ω - m) ^ 2 * Real.exp (lam * Y₀ ω) ∂P ≤
          (2 * C) ^ 2 * Real.exp (lam * (m - 2 * η)) := by
      have h1 : ∫ ω in A, (Y₀ ω - m) ^ 2 * Real.exp (lam * Y₀ ω) ∂P ≤
          ∫ _ in A, (2 * C) ^ 2 * Real.exp (lam * (m - 2 * η)) ∂P := by
        refine setIntegral_mono_ae_restrict hint_prod.integrableOn
          (integrable_const _).integrableOn ?_
        filter_upwards [ae_restrict_mem hA_meas, ae_restrict_of_ae hY₀_bd] with ω hA hbdω
        have hsq : (Y₀ ω - m) ^ 2 ≤ (2 * C) ^ 2 := by
          have h1 : |Y₀ ω - m| ≤ 2 * C := (abs_sub _ _).trans (by linarith)
          nlinarith [sq_abs (Y₀ ω - m), abs_nonneg (Y₀ ω - m)]
        have hexp_le : Real.exp (lam * Y₀ ω) ≤ Real.exp (lam * (m - 2 * η)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hA hlam)
        exact mul_le_mul hsq hexp_le (Real.exp_pos _).le (by positivity)
      refine h1.trans ?_
      rw [setIntegral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) measureReal_le_one
    have hAc_bd :
        ∫ ω in Aᶜ, (Y₀ ω - m) ^ 2 * Real.exp (lam * Y₀ ω) ∂P ≤ (2 * η) ^ 2 * mgf Y₀ P lam := by
      have hae_Ac : ∀ᵐ ω ∂P.restrict Aᶜ, (Y₀ ω - m) ^ 2 * Real.exp (lam * Y₀ ω) ≤
          (2 * η) ^ 2 * Real.exp (lam * Y₀ ω) := by
        have hle_m : ∀ᵐ ω ∂P, Y₀ ω ≤ m + η := by
          rw [show (fun ω ↦ Y₀ ω ≤ m + η) = fun ω ↦ ¬(m + η < Y₀ ω) by ext; simp, ae_iff]
          convert hhi_null using 2
          ext ω; simp
        filter_upwards [ae_restrict_mem hA_meas.compl, ae_restrict_of_ae hle_m] with ω hAc hhiω
        simp only [A, mem_compl_iff, mem_ofPred_eq, not_le] at hAc
        have hsq : (Y₀ ω - m) ^ 2 ≤ (2 * η) ^ 2 := by
          have h1 : |Y₀ ω - m| ≤ 2 * η := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith [sq_abs (Y₀ ω - m), abs_nonneg (Y₀ ω - m)]
        exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      have h1 : ∫ ω in Aᶜ, (Y₀ ω - m) ^ 2 * Real.exp (lam * Y₀ ω) ∂P ≤
          ∫ ω in Aᶜ, (2 * η) ^ 2 * Real.exp (lam * Y₀ ω) ∂P :=
        setIntegral_mono_ae_restrict hint_prod.integrableOn (hint0.const_mul _).integrableOn hae_Ac
      refine h1.trans ?_
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact setIntegral_le_integral hint0 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    have h_num : ∫ ω, (Y₀ ω - m) ^ 2 * Real.exp (lam * Y₀ ω) ∂P ≤
        (2 * C) ^ 2 * Real.exp (lam * (m - 2 * η)) + (2 * η) ^ 2 * mgf Y₀ P lam := by
      rw [hsplit]; linarith
    refine (h_tilt_le lam).trans ?_
    rw [div_le_iff₀ (hmgf_pos lam)]
    have hterm1 : (2 * C) ^ 2 * Real.exp (lam * (m - 2 * η)) ≤
        (2 * C) ^ 2 / P.real B * Real.exp (-lam * η) * mgf Y₀ P lam := by
      have h1 : (2 * C) ^ 2 / P.real B * Real.exp (-lam * η) *
            (P.real B * Real.exp (lam * (m - η))) =
          (2 * C) ^ 2 * Real.exp (lam * (m - 2 * η)) := by
        rw [show (2 * C) ^ 2 / P.real B * Real.exp (-lam * η) *
              (P.real B * Real.exp (lam * (m - η))) =
            (2 * C) ^ 2 * (Real.exp (-lam * η) * Real.exp (lam * (m - η))) by
              field_simp [hB_pos.ne'], ← Real.exp_add]
        congr 2
        ring
      rw [← h1]
      exact mul_le_mul_of_nonneg_left (hmgf_lo hlam) (by positivity)
    calc
      ∫ ω, (Y₀ ω - m) ^ 2 * Real.exp (lam * Y₀ ω) ∂P
        ≤ (2 * C) ^ 2 * Real.exp (lam * (m - 2 * η)) + (2 * η) ^ 2 * mgf Y₀ P lam := h_num
      _ ≤ (2 * C) ^ 2 / P.real B * Real.exp (-lam * η) * mgf Y₀ P lam +
            (2 * η) ^ 2 * mgf Y₀ P lam := by linarith
      _ = ((2 * C) ^ 2 / P.real B * Real.exp (-lam * η) + (2 * η) ^ 2) * mgf Y₀ P lam := by
          ring
  have hη2 : (2 * η) ^ 2 = ε / 8 := by
    rw [hη_def, show 2 * (Real.sqrt (ε / 2) / 4) = Real.sqrt (ε / 2) / 2 by ring, div_pow,
      Real.sq_sqrt (by linarith)]
    ring
  have hlim_exp : Tendsto (fun lam : ℝ ↦ (2 * C) ^ 2 / P.real B * Real.exp (-lam * η)) atTop
      (𝓝 0) := by
    have ht : Tendsto (fun lam : ℝ ↦ -lam * η) atTop atBot := by
      simpa using tendsto_neg_atTop_atBot.atBot_mul_const hη_pos
    simpa using (Real.tendsto_exp_atBot.comp ht).const_mul ((2 * C) ^ 2 / P.real B)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (hlim_exp.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
  refine ⟨max R 0, fun lam hlam ↦ ?_⟩
  have hlam0 : 0 ≤ lam := (le_max_right R 0).trans hlam
  have hlamR : R ≤ lam := (le_max_left R 0).trans hlam
  have hnn : 0 ≤ iteratedDeriv 2 (centeredCGF X P) lam :=
    iteratedDeriv_two_centeredCGF_nonneg (by rw [hexp, interior_univ]; trivial)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hb := h_bound hlam0
  have hR_lt := hR lam hlamR
  linarith

/-- Proposition 2.1 (bounded-support completion): every bounded a.e.-measurable random variable `X`
has finite exponential moments everywhere, `M_Y(λ) = o(λ^2)`, `X` is sub-Gaussian, and
`g_Y''(λ; s) → s` as `λ → ±∞`. -/
theorem asymptInf_bounded [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hbd : ∃ M : ℝ, ∀ᵐ ω ∂P, |X ω| ≤ M) (s : ℝ) :
    integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ ∧
      Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0) ∧
      IsSubgaussian X P ∧
      Tendsto (iteratedDeriv 2 (gFun X P s)) (atBot ⊔ atTop) (𝓝 s) := by
  have hexp := integrableExpSet_sub_mean_eq_univ_of_bounded hX hbd
  have ho := tendsto_centeredCGF_div_sq_of_bounded hX hbd
  have hsub := asymptInf_subgaussian hexp ho
  refine ⟨hexp, ho, hsub, ?_⟩
  have htop : Tendsto (iteratedDeriv 2 (centeredCGF X P)) atTop (𝓝 0) :=
    tendsto_iteratedDeriv_two_centeredCGF_atTop_of_bounded hX hbd
  have hbot : Tendsto (iteratedDeriv 2 (centeredCGF X P)) atBot (𝓝 0) := by
    obtain ⟨M, hM⟩ := hbd
    have hbd' : ∃ M : ℝ, ∀ᵐ ω ∂P, |(-X ω)| ≤ M := ⟨M, hM.mono fun ω hω ↦ by simpa using hω⟩
    have hneg_top := tendsto_iteratedDeriv_two_centeredCGF_atTop_of_bounded hX.neg hbd'
    have hneg_top' : Tendsto (iteratedDeriv 2 (centeredCGF (fun ω ↦ -X ω) P)) atTop (𝓝 0) :=
      hneg_top
    have hg_top : Tendsto (iteratedDeriv 2 (gFun (fun ω ↦ -X ω) P s)) atTop (𝓝 s) := by
      have hfn : iteratedDeriv 2 (gFun (fun ω ↦ -X ω) P s) =
          fun lam ↦ s - iteratedDeriv 2 (centeredCGF (fun ω ↦ -X ω) P) lam := by
        ext lam
        exact iteratedDeriv_two_gFun ((integrableExpSet_sub_mean_neg_iff P X).mpr hexp) s lam
      rw [hfn]
      simpa using (tendsto_const_nhds (x := s)).sub hneg_top'
    have hg_bot : Tendsto (iteratedDeriv 2 (gFun X P s)) atBot (𝓝 s) := by
      have hfn : iteratedDeriv 2 (gFun X P s) =
          fun lam ↦ iteratedDeriv 2 (gFun (fun ω ↦ -X ω) P s) (-lam) := by
        ext lam
        rw [iteratedDeriv_two_gFun_neg, neg_neg]
      rw [hfn]
      exact hg_top.comp tendsto_neg_atBot_atTop
    have hsub_fn : iteratedDeriv 2 (centeredCGF X P) =
        fun lam ↦ s - iteratedDeriv 2 (gFun X P s) lam := by
      ext lam
      rw [iteratedDeriv_two_gFun hexp s lam]
      ring
    rw [hsub_fn]
    simpa using (tendsto_const_nhds (x := s)).sub hg_bot
  have hboth : Tendsto (iteratedDeriv 2 (centeredCGF X P)) (atBot ⊔ atTop) (𝓝 0) :=
    tendsto_sup.mpr ⟨hbot, htop⟩
  have hfn : iteratedDeriv 2 (gFun X P s) =
      fun lam ↦ s - iteratedDeriv 2 (centeredCGF X P) lam := by
    ext lam
    exact iteratedDeriv_two_gFun hexp s lam
  rw [hfn]
  simpa using (tendsto_const_nhds (x := s)).sub hboth

end BoundedSupport

end Papers.arxiv_2510_06132
