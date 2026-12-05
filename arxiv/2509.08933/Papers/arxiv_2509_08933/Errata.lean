module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Corruption-Tolerant Asynchronous Q-Learning with Near-Optimal Rates", arXiv:2509.08933 (v2),
   https://arxiv.org/abs/2509.08933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08933.Defs
public import Papers.arxiv_2509_08933.KnownMomentsAdv
public import PaperLib.Statistics.Robust.TrimmedMean.Basic
public import PaperLib.Probability.Martingale.ProbabilisticAzuma

/-!
# Verified Source Counterexamples (`arXiv:2509.08933v2`)

Counterexamples to unguarded source statements in
`icml2026_final-v2.tex` (`arXiv:2509.08933v2`) under standard Lean
axioms:
- `thm:lugosi` (`Section 3`, lines 193–201), `thm:lugosi_SC` (`Appendix B`, lines 585–592), and
  `eqn:Tbar` (`Section 3`, lines 209–211; `Theorem 2` `\label{thm:main theorem 1}`, lines 291–296):
  trimmed-mean breakdown witnesses and insufficiency of `burnInTime` (`104 / 3`).
- `eqn:prob_variant_Ah` (`Section 4`, `Theorem 5` `\label{theorem:1986result}`, lines 365–375,
  line 373; `Appendix E`, line 1306): `1`-based sum counterexample for probabilistic
  Azuma–Hoeffding.
- `lemma:det_bound_iterates_raq` (`Appendix E`, lines 1242–1279; `Theorem 4` `\label{thm:raq}`,
  lines 354–360): omitted crossover horizon condition `T^p ≥ σ̃`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory
namespace Papers.arxiv_2509_08933

private def fairCoin : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false

private lemma isProb_fairCoin : IsProbabilityMeasure fairCoin := ⟨by
  simp only [fairCoin, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

/-- Missing upper guard on `ε` and `log (8 / δ) / M` (`\label{thm:lugosi}`, `Section 3`,
`icml2026_final-v2.tex:193-201`). -/
theorem erratum_trimmedMean_breakdown_witness {C : ℝ} (hC : 1 ≤ C) :
    ∃ (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ ∃ (δ : ℝ), δ ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∃ (M : ℕ), 2 ≤ M ∧ 8 * Real.exp (-(M : ℝ) / 2) ≤ δ ∧
    ∃ (P₁ P₂ Q₁ Q₂ : Measure ℝ), IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
      MemLp (id : ℝ → ℝ) 2 P₁ ∧ MemLp (id : ℝ → ℝ) 2 P₂ ∧
      let μ₁ := ∫ x, x ∂P₁; let σ₁ := Real.sqrt (∫ x, (x - μ₁) ^ 2 ∂P₁)
      let μ₂ := ∫ x, x ∂P₂; let σ₂ := Real.sqrt (∫ x, (x - μ₂) ^ 2 ∂P₂)
      σ₁ = 0 ∧ 0 < σ₂ ∧ ENNReal.ofReal (1 - ε) • P₁ + ENNReal.ofReal ε • Q₁ =
        ENNReal.ofReal (1 - ε) • P₂ + ENNReal.ofReal ε • Q₂ ∧
      4 * C * σ₂ * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) < |μ₁ - μ₂| ∧ δ < 1 / 2 ∧
      (1 / 2 ≤ (Measure.pi fun _ : Fin M ↦ (ENNReal.ofReal (1 - ε) • P₁ + ENNReal.ofReal ε •
          Q₁)).real {w | C * σ₁ * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) <
            |trimmedMeanHuber ε δ w - μ₁|} ∨
       1 / 2 ≤ (Measure.pi fun _ : Fin M ↦ (ENNReal.ofReal (1 - ε) • P₂ + ENNReal.ofReal ε •
          Q₂)).real {w | C * σ₂ * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) <
            |trimmedMeanHuber ε δ w - μ₂|}) := by
  have hC_pos : 0 < C := by linarith
  let ε : ℝ := 1 / 2 - 1 / (1024 * C ^ 2)
  have h1024 : (1024 : ℝ) ≤ 1024 * C ^ 2 := by nlinarith
  have hε0 : 0 < ε := by
    have : 1 / (1024 * C ^ 2) ≤ 1 / 1024 :=
      one_div_le_one_div_of_le (by norm_num) h1024
    dsimp [ε]; linarith
  have hε_half : ε < 1 / 2 := by
    have : 0 < 1 / (1024 * C ^ 2) := by positivity
    dsimp [ε]; linarith
  have _hε_gt : 1 / 3 < ε := by
    have : 1 / (1024 * C ^ 2) ≤ 1 / 1024 :=
      one_div_le_one_div_of_le (by norm_num) h1024
    dsimp [ε]; linarith
  let δ : ℝ := 1 / 4; let M : ℕ := 10
  have hexp : 8 * Real.exp (-(M : ℝ) / 2) ≤ δ := by
    have h2e : (2 : ℝ) ^ 5 ≤ Real.exp 5 :=
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)] :
        (2 : ℝ) ≤ Real.exp 1) 5).trans_eq (by rw [← Real.exp_nat_mul, mul_one]; norm_num)
    rw [show -(M : ℝ) / 2 = -5 by norm_num [M], Real.exp_neg]
    exact (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr h2e)
      (by norm_num)).trans (by norm_num [δ])
  let p₀ : ℝ := (1 - 2 * ε) / (1 - ε)
  have h12ε : 1 - 2 * ε = 1 / (512 * C ^ 2) := by dsimp [ε]; ring
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; rw [h12ε]; positivity
  have _hp₀_lt1 : p₀ < 1 := by
    dsimp [p₀]; rw [div_lt_one h1ε_pos]; linarith
  have h1p₀ : 1 - p₀ = ε / (1 - ε) := by
    dsimp [p₀]; field_simp [h1ε_pos.ne']; ring
  let P₁ : Measure ℝ := Measure.dirac 0
  let P₂ : Measure ℝ := ENNReal.ofReal p₀ • Measure.dirac 0 +
    ENNReal.ofReal (1 - p₀) • Measure.dirac 1
  let Q₁ : Measure ℝ := Measure.dirac 1
  let Q₂ : Measure ℝ := Measure.dirac 0
  have hP₁ : IsProbabilityMeasure P₁ := inferInstance
  have hQ₁ : IsProbabilityMeasure Q₁ := inferInstance
  have hQ₂ : IsProbabilityMeasure Q₂ := inferInstance
  have hP₂ : IsProbabilityMeasure P₂ := ⟨by
    simp only [P₂, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hp₀_pos.le (by linarith)]; norm_num⟩
  have hL2₁ : MemLp (id : ℝ → ℝ) 2 P₁ :=
    MemLp.of_bound measurable_id.aestronglyMeasurable 1 (ae_iff.mpr (by simp [P₁]))
  have hL2₂ : MemLp (id : ℝ → ℝ) 2 P₂ :=
    MemLp.of_bound measurable_id.aestronglyMeasurable 1 (ae_iff.mpr (by simp [P₂]))
  have hintP₂ (f : ℝ → ℝ) : ∫ x, f x ∂P₂ = p₀ * f 0 + (1 - p₀) * f 1 := by
    have hi₁ : Integrable f (ENNReal.ofReal p₀ • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (a := (0 : ℝ)) (f := f) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have hi₂ : Integrable f (ENNReal.ofReal (1 - p₀) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (a := (1 : ℝ)) (f := f) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    dsimp [P₂]
    rw [integral_add_measure hi₁ hi₂, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp₀_pos.le,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]
  have hμ₁ : ∫ x, x ∂P₁ = 0 := by dsimp [P₁]; rw [integral_dirac]
  have hσ₁ : Real.sqrt (∫ x, (x - ∫ y, y ∂P₁) ^ 2 ∂P₁) = 0 := by
    rw [hμ₁]; dsimp [P₁]; rw [integral_dirac]; norm_num
  have hμ₂ : ∫ x, x ∂P₂ = 1 - p₀ := by rw [hintP₂]; ring
  have hvar₂ : ∫ x, (x - ∫ y, y ∂P₂) ^ 2 ∂P₂ = p₀ * (1 - p₀) := by
    rw [hμ₂, hintP₂ (fun x ↦ (x - (1 - p₀)) ^ 2)]; ring
  have hσ₂ : 0 < Real.sqrt (∫ x, (x - ∫ y, y ∂P₂) ^ 2 ∂P₂) := by
    rw [hvar₂]; exact Real.sqrt_pos.mpr (mul_pos hp₀_pos (by linarith))
  have hmix : ENNReal.ofReal (1 - ε) • P₁ + ENNReal.ofReal ε • Q₁ =
      ENNReal.ofReal (1 - ε) • P₂ + ENNReal.ofReal ε • Q₂ := by
    have hc0 : (1 - ε) * p₀ + ε = 1 - ε := by dsimp [p₀]; field_simp [h1ε_pos.ne']; ring
    have hc1 : (1 - ε) * (1 - p₀) = ε := by rw [h1p₀]; field_simp [h1ε_pos.ne']
    dsimp [P₁, P₂, Q₁, Q₂]
    rw [smul_add, smul_smul, smul_smul, ← ENNReal.ofReal_mul h1ε_pos.le,
      ← ENNReal.ofReal_mul h1ε_pos.le, add_assoc, add_comm (ENNReal.ofReal _ • Measure.dirac 1),
      ← add_assoc, ← add_smul, ← ENNReal.ofReal_add (mul_nonneg h1ε_pos.le (by linarith)) hε0.le,
      hc0, hc1]
  have hgap : 4 * C * Real.sqrt (∫ x, (x - ∫ y, y ∂P₂) ^ 2 ∂P₂) *
      (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) < |∫ x, x ∂P₁ - ∫ x, x ∂P₂| := by
    have hlog32 : Real.log (8 / δ) / M ≤ 1 := by
      have h25 : (8 / δ : ℝ) ≤ Real.exp 5 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (8 / δ : ℝ) = 2 ^ 5 := by norm_num [δ]
          _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h2e 5
          _ = Real.exp 5 := by rw [← Real.exp_nat_mul, mul_one]; norm_num
      have hle5 : Real.log (8 / δ) ≤ 5 :=
        (Real.log_exp 5).symm ▸ Real.log_le_log (by norm_num [δ]) h25
      rw [div_le_one (by norm_num [M])]; exact hle5.trans (by norm_num [M])
    have hsum_le : Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M) ≤ 2 := by
      have h1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have h2 : Real.sqrt (Real.log (8 / δ) / M) ≤ 1 := Real.sqrt_le_one.mpr hlog32
      linarith
    have hp₀_bd : p₀ < 1 / (256 * C ^ 2) := by
      dsimp [p₀]; rw [h12ε, div_div]; apply div_lt_div_of_pos_left (by norm_num) (by positivity)
      nlinarith
    have hsqp₀ : Real.sqrt p₀ < 1 / (16 * C) := by
      have : 1 / (256 * C ^ 2) = (1 / (16 * C)) ^ 2 := by ring
      rw [this] at hp₀_bd
      exact Real.sqrt_lt' (by positivity) |>.mpr hp₀_bd
    have h8C : 8 * C * Real.sqrt p₀ < 1 / 2 := by
      calc 8 * C * Real.sqrt p₀ < 8 * C * (1 / (16 * C)) :=
            mul_lt_mul_of_pos_left hsqp₀ (by positivity)
        _ = 1 / 2 := by field_simp [hC_pos.ne']; norm_num
    have h1p₀_gt : 1 / 4 < 1 - p₀ := by
      rw [h1p₀]; rw [lt_div_iff₀ h1ε_pos]; linarith
    have hsq_gt : 1 / 2 < Real.sqrt (1 - p₀) :=
      Real.lt_sqrt_of_sq_lt (by linarith : (1 / 2 : ℝ) ^ 2 < 1 - p₀)
    have hσ₂_eq : Real.sqrt (∫ x, (x - ∫ y, y ∂P₂) ^ 2 ∂P₂) =
        Real.sqrt p₀ * Real.sqrt (1 - p₀) := by
      rw [hvar₂, Real.sqrt_mul hp₀_pos.le]
    have hsqrt_pos : 0 < Real.sqrt (1 - p₀) := by linarith
    have hdiff_eq : |∫ x, x ∂P₁ - ∫ x, x ∂P₂| = 1 - p₀ := by
      rw [hμ₁, hμ₂, zero_sub, abs_neg, abs_of_pos (by linarith)]
    calc 4 * C * Real.sqrt (∫ x, (x - ∫ y, y ∂P₂) ^ 2 ∂P₂) *
          (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M))
        ≤ 4 * C * (Real.sqrt p₀ * Real.sqrt (1 - p₀)) * 2 := by
          rw [hσ₂_eq]
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (8 * C * Real.sqrt p₀) * Real.sqrt (1 - p₀) := by ring
      _ < (1 / 2) * Real.sqrt (1 - p₀) := mul_lt_mul_of_pos_right h8C hsqrt_pos
      _ < Real.sqrt (1 - p₀) * Real.sqrt (1 - p₀) := mul_lt_mul_of_pos_right hsq_gt hsqrt_pos
      _ = |∫ x, x ∂P₁ - ∫ x, x ∂P₂| := by rw [Real.mul_self_sqrt (by linarith), hdiff_eq]
  let Pmix : Measure ℝ := ENNReal.ofReal (1 - ε) • P₁ + ENNReal.ofReal ε • Q₁
  have hPmix_prob : IsProbabilityMeasure Pmix := ⟨by
    simp only [Pmix, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h1ε_pos.le hε0.le]; norm_num⟩
  let Pprod : Measure (Fin M → ℝ) := Measure.pi fun _ ↦ Pmix
  have hPprod_prob : IsProbabilityMeasure Pprod := inferInstance
  have huniv :
      {w : Fin M → ℝ | C * Real.sqrt (∫ x, (x - ∫ y, y ∂P₁) ^ 2 ∂P₁) *
          (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) <
            |trimmedMeanHuber ε δ w - ∫ x, x ∂P₁|} ∪
        {w : Fin M → ℝ | C * Real.sqrt (∫ x, (x - ∫ y, y ∂P₂) ^ 2 ∂P₂) *
          (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) <
            |trimmedMeanHuber ε δ w - ∫ x, x ∂P₂|} = Set.univ := by
    rw [Set.eq_univ_iff_forall]; intro w
    simp only [Set.mem_union, Set.mem_ofPred_eq, hσ₁, mul_zero, zero_mul]
    by_contra! hnot
    have htri : |∫ x, x ∂P₁ - ∫ x, x ∂P₂| ≤
        |trimmedMeanHuber ε δ w - ∫ x, x ∂P₁| + |trimmedMeanHuber ε δ w - ∫ x, x ∂P₂| := by
      simpa [abs_sub_comm] using abs_sub_le (∫ x, x ∂P₁) (trimmedMeanHuber ε δ w) (∫ x, x ∂P₂)
    have hnonneg : 0 ≤ C * Real.sqrt (∫ x, (x - ∫ y, y ∂P₂) ^ 2 ∂P₂) *
        (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) := by positivity
    linarith
  have hprob_or : 1 / 2 ≤ Pprod.real {w | C * Real.sqrt (∫ x, (x - ∫ y, y ∂P₁) ^ 2 ∂P₁) *
        (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) <
          |trimmedMeanHuber ε δ w - ∫ x, x ∂P₁|} ∨
      1 / 2 ≤ Pprod.real {w | C * Real.sqrt (∫ x, (x - ∫ y, y ∂P₂) ^ 2 ∂P₂) *
        (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) <
          |trimmedMeanHuber ε δ w - ∫ x, x ∂P₂|} := by
    have hle := measureReal_union_le (μ := Pprod)
      {w | C * Real.sqrt (∫ x, (x - ∫ y, y ∂P₁) ^ 2 ∂P₁) *
        (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) <
          |trimmedMeanHuber ε δ w - ∫ x, x ∂P₁|}
      {w | C * Real.sqrt (∫ x, (x - ∫ y, y ∂P₂) ^ 2 ∂P₂) *
        (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) <
          |trimmedMeanHuber ε δ w - ∫ x, x ∂P₂|}
    rw [huniv, probReal_univ] at hle
    by_contra! hlt
    linarith
  refine ⟨ε, ⟨hε0, hε_half⟩, δ, ⟨by norm_num [δ], by norm_num [δ]⟩, M, by norm_num [M], hexp,
    P₁, P₂, Q₁, Q₂, hP₁, hP₂, hQ₁, hQ₂, hL2₁, hL2₂, hσ₁, hσ₂, hmix, hgap, by norm_num [δ], ?_⟩
  simpa only [← hmix] using hprob_or

/-- Strong-contamination trimmed-mean breakdown (`\label{thm:lugosi_SC}`, `Appendix B`,
`icml2026_final-v2.tex:585-592`): even with `δ ≥ 4 exp(-M/2)` and `η ∈ (0, 1/2)`, without the
`12 η + 128 log(4/δ)/M ≤ 1/4` guard `trimmedMeanSC ζ` fails with probability `1 > δ` for every
`C` and `ζ`. -/
theorem erratum_trimmedMeanSC_breakdown_witness (C ζ : ℝ) :
    ∃ (M : ℕ) (η δ μ σ : ℝ), M = 20 ∧ η = 2 / 5 ∧ δ = 1 / 4 ∧ μ = 0 ∧ σ = 1 ∧
    2 ≤ M ∧ 0 < η ∧ η < 1 / 2 ∧ 0 < δ ∧ δ < 1 ∧ 4 * Real.exp (-(M : ℝ) / 2) ≤ δ ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X XTilde : Fin M → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (XTilde i)) ∧
      iIndepFun X P ∧ (∀ i j, IdentDistrib (X i) (X j) P P) ∧ (∀ i, MemLp (X i) 2 P) ∧
      (∀ i, ∫ ω, X i ω ∂P = μ) ∧ (∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂P = σ ^ 2) ∧
      (∀ ω, ((Finset.univ.filter fun i ↦ XTilde i ω ≠ X i ω).card : ℝ) ≤ η * M) ∧
      δ < P.real {ω | C * σ * (Real.sqrt η + Real.sqrt (Real.log (4 / δ) / M)) <
        |trimmedMeanSC ζ (fun i ↦ XTilde i ω) - μ|} := by
  let M : ℕ := 20; let η : ℝ := 2 / 5; let δ : ℝ := 1 / 4
  let Ω := Fin M → Bool
  let P : Measure Ω := Measure.pi fun _ : Fin M ↦ fairCoin
  have : IsProbabilityMeasure fairCoin := isProb_fairCoin
  have hprob : IsProbabilityMeasure P := inferInstance
  have hexp : 4 * Real.exp (-(M : ℝ) / 2) ≤ δ := by
    have h2e : (2 : ℝ) ^ 10 ≤ Real.exp 10 :=
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)] :
        (2 : ℝ) ≤ Real.exp 1) 10).trans_eq (by rw [← Real.exp_nat_mul, mul_one]; norm_num)
    rw [show -(M : ℝ) / 2 = -10 by norm_num [M], Real.exp_neg]
    exact (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr h2e)
      (by norm_num)).trans (by norm_num [δ])
  let X : Fin M → Ω → ℝ := fun i ω ↦ if ω i then 1 else -1
  let B : ℝ := 10 * (max C 0 * (Real.sqrt η + Real.sqrt (Real.log (4 / δ) / M)) + 1) + 10
  have hB20 : 20 ≤ B := by
    have : 0 ≤ max C 0 * (Real.sqrt η + Real.sqrt (Real.log (4 / δ) / M)) := by positivity
    dsimp [B]; linarith
  let XTilde : Fin M → Ω → ℝ := fun i ω ↦ if 3 ≤ i.1 ∧ i.1 ≤ 10 then B else X i ω
  have hmp (i : Fin M) : MeasurePreserving (fun ω : Ω ↦ ω i) P fairCoin :=
    measurePreserving_eval (fun _ : Fin M ↦ fairCoin) i
  have hX_m (i : Fin M) : Measurable (X i) :=
    (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp (hmp i).measurable
  have hXT_m (i : Fin M) : Measurable (XTilde i) := by
    dsimp only [XTilde]; split_ifs <;> [exact measurable_const; exact hX_m i]
  have hIndep : iIndepFun X P :=
    @ProbabilityTheory.iIndepFun_pi (Fin M) _ (fun _ ↦ Bool) _ (fun _ ↦ fairCoin)
      (fun _ ↦ isProb_fairCoin) (fun _ ↦ ℝ) _ (fun _ b ↦ if b then (1 : ℝ) else -1)
      (fun _ ↦ (measurable_of_finite _).aemeasurable)
  have hIdent (i j : Fin M) : IdentDistrib (X i) (X j) P P :=
    (⟨(hmp i).measurable.aemeasurable, (hmp j).measurable.aemeasurable,
      (hmp i).map_eq.trans (hmp j).map_eq.symm⟩ :
        IdentDistrib (fun ω ↦ ω i) (fun ω ↦ ω j) P P).comp
      (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1))
  have hL2 (i : Fin M) : MemLp (X i) 2 P :=
    MemLp.of_bound (hX_m i).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; by_cases h : ω i = true <;> norm_num [X, h])
  have hMean (i : Fin M) : ∫ ω, X i ω ∂P = 0 := by
    have hmap := integral_map (μ := P) (φ := fun ω : Ω ↦ ω i)
      (f := fun b : Bool ↦ if b then (1 : ℝ) else -1) (hmp i).measurable.aemeasurable
      (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).aestronglyMeasurable
    rw [(hmp i).map_eq, integral_fintype Integrable.of_finite] at hmap
    rw [show X i = fun ω : Ω ↦ if ω i then (1 : ℝ) else -1 from rfl, ← hmap]
    simp [fairCoin, measureReal_def, add_apply, smul_apply]
  have hVar (i : Fin M) : ∫ ω, (X i ω - 0) ^ 2 ∂P = 1 ^ 2 := by
    rw [show (fun ω ↦ (X i ω - 0) ^ 2) = fun _ ↦ (1 : ℝ) from funext fun ω ↦ by
      by_cases h : ω i = true <;> norm_num [X, h]]; simp
  have hcard (ω : Ω) : ((Finset.univ.filter fun i : Fin M ↦ XTilde i ω ≠ X i ω).card : ℝ) ≤
      η * M := by
    have hsub : (Finset.univ.filter fun i : Fin M ↦ XTilde i ω ≠ X i ω) ⊆
        Finset.univ.filter fun i : Fin M ↦ 3 ≤ i.1 ∧ i.1 ≤ 10 := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hnot; exact hi (by simp [XTilde, hnot])
    have hc8 : (Finset.univ.filter fun i : Fin M ↦ 3 ≤ i.1 ∧ i.1 ≤ 10).card = 8 := by decide
    have hle : (Finset.univ.filter fun i : Fin M ↦ XTilde i ω ≠ X i ω).card ≤ 8 :=
      (Finset.card_le_card hsub).trans_eq hc8
    exact (Nat.cast_le (α := ℝ).mpr hle).trans_eq (by norm_num [η, M])
  have hgt : ∀ ω : Ω, C * 1 * (Real.sqrt η + Real.sqrt (Real.log (4 / δ) / M)) <
      |trimmedMeanSC ζ (fun i ↦ XTilde i ω) - 0| := by
    intro ω
    let x : Fin M → ℝ := fun i ↦ XTilde i ω
    have hK : 0 < M / 2 := by norm_num [M]
    have hx_bd (i : Fin M) : -1 ≤ x i ∧ x i ≤ B := by
      dsimp [x, XTilde]; split_ifs
      · exact ⟨by linarith, le_rfl⟩
      · by_cases h : ω i = true <;> exact ⟨by norm_num [X, h], by norm_num [X, h]; linarith⟩
    have hlo : -1 ≤ trimLowerQuantile ζ x := by
      rw [trimLowerQuantile_of_pos hK]
      by_contra! hlt
      rw [TauCeti.orderStatistic_lt_iff] at hlt
      have hempty : (Finset.univ.filter fun i : Fin (M / 2) ↦ firstHalfSample x i < -1) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ ↦ not_lt.mpr (by
          rw [firstHalfSample_apply]; exact (hx_bd _).1)
      rw [hempty, Finset.card_empty] at hlt; omega
    have hup_ge : B ≤ trimUpperQuantile ζ x := by
      rw [trimUpperQuantile_of_pos hK]
      by_contra! hlt
      rw [TauCeti.orderStatistic_lt_iff] at hlt
      have hsub : (Finset.univ.filter fun i : Fin (M / 2) ↦ firstHalfSample x i < B) ⊆
          Finset.univ.filter fun i : Fin (M / 2) ↦ i.1 < 3 := by
        intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra! hi3
        have heqB : firstHalfSample x i = B := by
          rw [firstHalfSample_apply]; dsimp [x, XTilde]
          have : i.1 < 10 := by have := i.isLt; dsimp [M] at this; exact this
          simp [show 3 ≤ i.1 ∧ i.1 ≤ 10 by omega]
        linarith
      have hc3 : (Finset.univ.filter fun i : Fin (M / 2) ↦ i.1 < 3).card = 3 := by decide
      have hcard_lt : (Finset.univ.filter fun i : Fin (M / 2) ↦
          firstHalfSample x i < B).card ≤ 3 := (Finset.card_le_card hsub).trans_eq hc3
      have hidx_ge : 5 ≤ (trimUpperIdx (M / 2) hK ζ).1 := by
        rw [trimUpperIdx_val, trimLowerIdx_def]
        dsimp only [M]
        have : min (Nat.floor (max ζ 0 * ↑(20 / 2))) ((20 / 2 - 1) / 2) ≤ (20 / 2 - 1) / 2 :=
          min_le_right _ _
        omega
      omega
    have hup_le : trimUpperQuantile ζ x ≤ B := by
      rw [trimUpperQuantile_of_pos hK, TauCeti.orderStatistic_le_iff]
      rw [Finset.filter_eq_self.mpr fun i _ ↦ by rw [firstHalfSample_apply]; exact (hx_bd _).2,
        Finset.card_univ, Fintype.card_fin]
      exact Fin.isLt _
    have hup_eq : trimUpperQuantile ζ x = B := le_antisymm hup_le hup_ge
    have h0B : secondHalfSample x ⟨0, by norm_num [M]⟩ = B := by
      rw [secondHalfSample_apply]; simp [x, XTilde, M]
    have hsum_ge : B - 9 ≤ ∑ j : Fin (M - M / 2),
        clipInterval (trimLowerQuantile ζ x) (trimUpperQuantile ζ x) (secondHalfSample x j) := by
      let j₀ : Fin (M - M / 2) := ⟨0, by norm_num [M]⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hclip0 : clipInterval (trimLowerQuantile ζ x) (trimUpperQuantile ζ x)
          (secondHalfSample x j₀) = B := by
        rw [h0B]; exact clipInterval_eq_self
          ((trimLowerQuantile_le_trimUpperQuantile ζ x).trans_eq hup_eq) hup_eq.symm.le
      have hrest : -9 ≤ ∑ j ∈ Finset.univ.erase j₀,
          clipInterval (trimLowerQuantile ζ x) (trimUpperQuantile ζ x) (secondHalfSample x j) := by
        have hsum9 : ∑ _j ∈ Finset.univ.erase j₀, (-1 : ℝ) = -9 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
          norm_num [M]
        rw [← hsum9]
        exact Finset.sum_le_sum fun j _ ↦ hlo.trans (le_clipInterval _ _ _)
      linarith
    have hsc_ge : (B - 9) / 10 ≤ trimmedMeanSC ζ x := by
      rw [trimmedMeanSC_of_ge (by norm_num [M] : 2 ≤ M)]
      have hlen : ((M - M / 2 : ℕ) : ℝ) = 10 := by norm_num [M]
      rw [hlen]
      nlinarith
    have hpos_sc : 0 ≤ trimmedMeanSC ζ x := by linarith
    have hC_lt : C * 1 * (Real.sqrt η + Real.sqrt (Real.log (4 / δ) / M)) < (B - 9) / 10 := by
      have hsq : 0 ≤ Real.sqrt η + Real.sqrt (Real.log (4 / δ) / M) := by positivity
      have hmax : C * 1 * (Real.sqrt η + Real.sqrt (Real.log (4 / δ) / M)) ≤
          max C 0 * (Real.sqrt η + Real.sqrt (Real.log (4 / δ) / M)) := by
        simpa using mul_le_mul_of_nonneg_right (le_max_left C 0) hsq
      dsimp [B] at hmax ⊢; linarith
    rw [sub_zero, abs_of_nonneg hpos_sc]
    exact hC_lt.trans_le hsc_ge
  have huniv : {ω : Ω | C * 1 * (Real.sqrt η + Real.sqrt (Real.log (4 / δ) / M)) <
      |trimmedMeanSC ζ (fun i ↦ XTilde i ω) - 0|} = Set.univ :=
    Set.eq_univ_iff_forall.mpr hgt
  refine ⟨M, η, δ, 0, 1, rfl, rfl, rfl, rfl, rfl, by norm_num [M], by norm_num [η],
    by norm_num [η], by norm_num [δ], by norm_num [δ], hexp, Ω, inferInstance, P, hprob, X, XTilde,
    hX_m, hXT_m, hIndep, hIdent, hL2, hMean, hVar, hcard, ?_⟩
  rw [huniv, probReal_univ]; norm_num [δ]

/-- Even when all standing `Theorem 2` (`\label{thm:main theorem 1}`, `Section 3`,
`icml2026_final-v2.tex:291-296`) assumptions hold (`Assumption 1`, `δ ∈ (0, 1)`,
`δ₁ = δ / (4 T)`, `burnInTime < T`, `log T / (λ_min (1 - γ)) < T`, `ε ∈ [0, 1/2)`),
`burnInTime` (`\label{eqn:Tbar}`, `Section 3`, `icml2026_final-v2.tex:209-211`, factor `104 / 3`)
fails the trimmed-mean guard at `t = Tbar + 1 < T`. -/
theorem erratum_Tbar_insufficient_for_trimmedMean_guard :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (μ : Fin 2 → PMF (Fin 2)) (R : Fin 2 → Fin 2 → ℝ)
      (hIrr : (behaviorStateMatrix P μ).IsIrreducible),
      let lamMin := minVisitProb P μ hIrr
      let γ : ℝ := 1 / 2; let δ : ℝ := 1 / 2; let ε : ℝ := 0; let T : ℕ := 10000
      let δ₁ : ℝ := δ / (4 * T)
      let Tbar := burnInTime (Fintype.card (Fin 2 × Fin 2)) T lamMin δ₁
      IsStochasticMatrix (behaviorStateMatrix P μ) ∧ (behaviorStateMatrix P μ).IsAperiodic ∧
      (∀ s a, 0 < (μ s a).toReal) ∧ (∀ s a, |R s a| ≤ 1) ∧ 0 < lamMin ∧
      0 < Tbar ∧ Tbar < T ∧ Tbar + 1 < T ∧ Real.log T / (lamMin * (1 - γ)) < T ∧
      1 / 4 < 18 * ε + 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1)) := by
  obtain ⟨P, μ, R, hIrr, hStoch, hAp, hμ, hR, hmin⟩ := exists_nondegenerate_mdp_behavior_chain
  let lamMin := minVisitProb P μ hIrr
  let γ : ℝ := 1 / 2; let δ : ℝ := 1 / 2; let ε : ℝ := 0; let T : ℕ := 10000
  let δ₁ : ℝ := δ / (4 * T); let Tbar := burnInTime (Fintype.card (Fin 2 × Fin 2)) T lamMin δ₁
  have hlam : 0 < lamMin := by dsimp [lamMin]; rw [hmin]; norm_num
  have hlog_pow (x : ℝ) (n : ℕ) (hx : 0 < x) (hle : x ≤ 2 ^ n) : Real.log x ≤ n :=
    (Real.log_exp n).symm ▸ Real.log_le_log hx (hle.trans ((pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) n).trans_eq
        (by rw [← Real.exp_nat_mul, mul_one])))
  have hTbar_pos : 0 < Tbar := by
    dsimp [Tbar, lamMin]; rw [burnInTime_def, hmin, Fintype.card_prod, Fintype.card_fin]
    have : 0 < Real.log (8 * (2 * 2 : ℕ) * T / δ₁) := Real.log_pos (by norm_num [δ₁, δ, T])
    exact Nat.ceil_pos.mpr (by positivity)
  have hTbar_4854 : Tbar ≤ 4854 := by
    dsimp [Tbar, lamMin]; rw [burnInTime_def, hmin, Fintype.card_prod, Fintype.card_fin]
    have h35 : Real.log (8 * (2 * 2 : ℕ) * T / δ₁) ≤ 35 :=
      hlog_pow _ 35 (by norm_num [δ₁, δ, T]) (by norm_num [δ₁, δ, T])
    have h1 : (104 / (3 * (1 / 4 : ℝ))) * Real.log (8 * ((2 * 2 : ℕ) : ℝ) * T / δ₁) ≤ 4854 := by
      linarith
    exact Nat.ceil_le.mpr h1
  have hTbar_lt : Tbar < T := by omega
  have hTbar1_lt : Tbar + 1 < T := by omega
  have hT_log : Real.log T / (lamMin * (1 - γ)) < T := by
    have h14 : Real.log T ≤ 14 := hlog_pow _ 14 (by norm_num [T]) (by norm_num [T])
    dsimp [lamMin]; rw [hmin]
    exact (div_le_div_of_nonneg_right h14 (by norm_num [γ])).trans_lt (by norm_num [γ, T])
  have hguard_fail :
      1 / 4 < 18 * ε + 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1)) := by
    have hexp6 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
      have h1 : (5 / 6 : ℝ) ≤ (Real.exp (1 / 6 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
      exact ((le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp h1).trans_eq (by norm_num)
    have hexp1 : Real.exp 1 ≤ 3 :=
      (show Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 by rw [← Real.exp_nat_mul]; norm_num).symm ▸
        (pow_le_pow_left₀ (Real.exp_pos _).le hexp6 6).trans (by norm_num)
    have h12 : 12 < Real.log (8 / δ₁) := by
      have hlt : Real.exp 12 < 8 / δ₁ := by
        rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact ((pow_le_pow_left₀ (Real.exp_pos _).le hexp1 12).trans_lt (by norm_num [δ₁, δ, T]))
      simpa using Real.log_lt_log (Real.exp_pos 12) hlt
    have hden_le : (3 / 4 : ℝ) * lamMin * ((Tbar : ℝ) + 1) ≤ (3 / 4 : ℝ) * (1 / 4) * 4855 := by
      dsimp [lamMin]; rw [hmin]
      gcongr; exact_mod_cast Nat.succ_le_succ hTbar_4854
    have hden_pos : 0 < (3 / 4 : ℝ) * lamMin * ((Tbar : ℝ) + 1) := by positivity
    have hratio : 320 * 12 / ((3 / 4 : ℝ) * (1 / 4) * 4855) <
        320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * lamMin * (Tbar + 1)) :=
      lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith) (by positivity))
        (div_le_div_of_nonneg_left (by linarith) hden_pos hden_le)
    linarith [show (1 / 4 : ℝ) < 320 * 12 / ((3 / 4 : ℝ) * (1 / 4) * 4855) by norm_num,
      show ε = 0 from rfl]
  exact ⟨P, μ, R, hIrr, hStoch, hAp, hμ, hR, hlam, hTbar_pos, hTbar_lt, hTbar1_lt, hT_log,
    hguard_fail⟩

/-- Eq. `eqn:prob_variant_Ah` (`Theorem 5`, `Section 4`,
`icml2026_final-v2.tex:365-375`, line `373`; `Appendix E`, `icml2026_final-v2.tex:1306`) is
false with the `1`-based sum `∑ i ∈ Finset.Icc 1 n, c i ^ 2`. -/
theorem erratum_oneBased_probAzuma_counterexample :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ) (n : ℕ) (b c : ℕ → ℝ) (r δ : ℝ),
      IsProbabilityMeasure μ ∧ Martingale X ℱ μ ∧ (∃ x₀, ∀ ω, X 0 ω = x₀) ∧
      X 1 true ≠ X 1 false ∧ n = 1 ∧ c 0 = 1 ∧ c 1 = 0 ∧ b 0 = 1 ∧ r = 0 ∧ δ = 1 / 2 ∧ 0 ≤ r ∧
      (∀ i < n, 0 ≤ b i) ∧ (∀ i < n, b i * Real.sqrt r ≤ c i) ∧
      (∀ i < n, ∀ ω, |X (i + 1) ω - X i ω| ≤ b i) ∧
      (∀ i < n, ∀ᵐ ω ∂μ, |X (i + 1) ω - X i ω| ≤ b i) ∧
      (∀ i < n, μ.real {ω | c i < |X (i + 1) ω - X i ω|} ≤ r) ∧ 0 < δ ∧ δ < 1 ∧
      δ + 2 * (n : ℝ) * Real.sqrt r < μ.real {ω | Real.sqrt (32 * (∑ i ∈ Finset.Icc 1 n,
        c i ^ 2) * Real.log (2 / δ)) + (∑ i ∈ Finset.range n, b i) * Real.sqrt r <
          |X n ω - X 0 ω|} := by
  obtain ⟨μ, ℱ, X, n, b, c, r, δ, hμ, hmg, hx0, hne, hn, hc0, hc1, hb0, hr, hδ, hr0, hb, hbc,
    hdet_pt, hdet, hprob, hδ0, hδ1, hfail⟩ := exists_counterexample_oneBased_probAzuma
  have h32 : Real.sqrt (32 * (∑ i ∈ Finset.Icc 1 n, c i ^ 2) * Real.log (2 / δ)) =
      Real.sqrt (8 * (∑ i ∈ Finset.Icc 1 n, c i ^ 2) * Real.log (2 / δ)) := by
    rw [show ∑ i ∈ Finset.Icc 1 n, c i ^ 2 = 0 by
      rw [hn, Finset.Icc_self, Finset.sum_singleton, hc1]; norm_num]; norm_num
  exact ⟨μ, ℱ, X, n, b, c, r, δ, hμ, hmg, hx0, hne, hn, hc0, hc1, hb0, hr, hδ, hr0, hb, hbc,
    hdet_pt, hdet, hprob, hδ0, hδ1, by simpa only [h32] using hfail⟩

private lemma zetaNoise_zero_apply_zero
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (P : S → A → PMF S) (R : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (lam : S × A → ℝ) (sa : S × A) (sNext : S) :
    zetaNoise P R γ lam sa sNext 0 sa = (1 - lam sa) * R sa.1 sa.2 := by
  have hs := asyncQIter_sub_optQValue_step (P := P) (R := R) hγ₀ hγ₁ 1 lam
    (fun _ ↦ sa) (fun _ ↦ sNext) (fun _ ↦ 0) 0 0 sa; dsimp only at hs
  have hsm0 (s' : S) : stateMaxQ (0 : S × A → ℝ) s' = 0 := by simp [stateMaxQ_def]
  have hQ1 : asyncQIter (1 : ℝ) γ (fun _ ↦ sa) (fun _ ↦ sNext) (fun _ ↦ 0) 0 1 sa = 0 := by
    rw [asyncQIter_succ, asyncQIter_zero, asyncQUpdate_apply]; simp [hsm0]
  have hB : bellmanQOp P R γ 0 sa = R sa.1 sa.2 := by
    rw [← Prod.mk.eta (p := sa), bellmanQOp_apply]; simp [hsm0]
  rw [asyncQIter_zero, hQ1, hB, show zetaAdv R sa 0 sa = -R sa.1 sa.2 by rw [zetaAdv_apply]; simp,
    bellmanQOp_optQValue] at hs; simp only [Pi.zero_apply, one_mul] at hs; linarith

/-- `\label{lemma:det_bound_iterates_raq}` (`Appendix E`, `icml2026_final-v2.tex:1242-1279`,
specifically step `(b)` at line `1269`) fails without `T^p ≥ σ̃`. -/
theorem erratum_raq_det_bound_missing_horizon {T p : ℕ} (hT : 1 ≤ T) (hp : 1 ≤ p)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (μ : Fin 2 → PMF (Fin 2)) (R : Fin 2 → Fin 2 → ℝ)
      (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (σTilde : ℝ),
      1 ≤ σTilde ∧ (T : ℝ) ≤ (T : ℝ) ^ p ∧ IsStochasticMatrix (behaviorStateMatrix P μ) ∧
      (behaviorStateMatrix P μ).IsAperiodic ∧ (∀ s a, 0 < (μ s a).toReal) ∧
      (∀ s a, |R s a| ≤ σTilde) ∧ minVisitProb P μ hIrr = 1 / 4 ∧
      12 * trimmedMeanHuberConst * (T : ℝ) ^ p / (1 - γ) <
        ‖zetaNoise P R γ (stateActionVisitProb P μ hIrr) (0, 0) 0 (0 : Fin 2 × Fin 2 → ℝ)‖ := by
  obtain ⟨P, μ, _, hIrr, hStoch, hAp, hμ, _, hmin⟩ := exists_nondegenerate_mdp_behavior_chain
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁; have _h1γ_le : 1 - γ ≤ 1 := by linarith
  have hC := one_le_trimmedMeanHuberConst
  let σTilde : ℝ := 25 * trimmedMeanHuberConst * (T : ℝ) ^ p / (1 - γ)
  have hT_pos : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hσ_ge1 : 1 ≤ σTilde := by
    have hnum : (25 : ℝ) ≤ 25 * trimmedMeanHuberConst * (T : ℝ) ^ p := by
      have : 1 ≤ trimmedMeanHuberConst * (T : ℝ) ^ p :=
        one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hT_pos)
      linarith
    exact (by linarith : (1 : ℝ) ≤ 25).trans ((le_div_iff₀ h1γ).mpr (by nlinarith))
  have hσ_pos : 0 < σTilde := zero_lt_one.trans_le hσ_ge1
  let R : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ σTilde
  have hsum : ∑ sa : Fin 2 × Fin 2, (stateActionVisitProb P μ hIrr sa - 1 / 4) = 0 := by
    rw [Finset.sum_sub_distrib, sum_stateActionVisitProb]; simp
  have h00 : stateActionVisitProb P μ hIrr (0, 0) = 1 / 4 := by
    linarith [(Finset.sum_eq_zero_iff_of_nonneg fun sa _ ↦
      sub_nonneg.mpr (hmin ▸ minVisitProb_le P μ hIrr sa)).mp hsum (0, 0) (Finset.mem_univ _)]
  have hz : zetaNoise P R γ (stateActionVisitProb P μ hIrr) (0, 0) 0 0 (0, 0) = 3 / 4 * σTilde :=
    by rw [zetaNoise_zero_apply_zero P R hγ₀.le hγ₁, h00]; norm_num [R]
  have hge : 3 / 4 * σTilde ≤ ‖zetaNoise P R γ (stateActionVisitProb P μ hIrr) (0, 0) 0
      (0 : Fin 2 × Fin 2 → ℝ)‖ := by
    have h1 := norm_le_pi_norm (zetaNoise P R γ (stateActionVisitProb P μ hIrr) (0, 0) 0 0) (0, 0)
    rwa [Real.norm_eq_abs, hz, abs_of_pos (by positivity)] at h1
  have hlt : 12 * trimmedMeanHuberConst * (T : ℝ) ^ p / (1 - γ) < 3 / 4 * σTilde := by
    have : 0 < trimmedMeanHuberConst * (T : ℝ) ^ p := by positivity
    rw [div_lt_iff₀ h1γ, show 3 / 4 * σTilde * (1 - γ) =
      75 / 4 * (trimmedMeanHuberConst * (T : ℝ) ^ p) by dsimp [σTilde]; field_simp [h1γ.ne']; ring]
    linarith
  exact ⟨P, μ, R, hIrr, σTilde, hσ_ge1, le_self_pow₀ hT_pos (by omega), hStoch,
    hAp, hμ, fun _ _ ↦ by simp [R, abs_of_pos hσ_pos], hmin, hlt.trans_le hge⟩

/-- Even past `burnInTime`, `guardedBurnInTime`, and the `log T / (λ_min (1 - γ)) < T` horizon
conditions of `Theorem 4` (`\label{thm:raq}`, `Section 4`, `icml2026_final-v2.tex:354-360`),
`\label{lemma:det_bound_iterates_raq}` (`Appendix E`, `icml2026_final-v2.tex:1242-1279`) fails for
`σ̃ > 24 * 𝒞 * T^p / (1 - γ)`. -/
theorem erratum_raq_det_bound_past_burnIn {p : ℕ} (hp : 1 ≤ p) {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ (T : ℕ), 2 ≤ T ∧
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (μ : Fin 2 → PMF (Fin 2)) (R : Fin 2 → Fin 2 → ℝ)
      (hIrr : (behaviorStateMatrix P μ).IsIrreducible) (σTilde : ℝ),
      let δ₁ : ℝ := δ ^ 2 / (512 * (Fintype.card (Fin 2) : ℝ) ^ 2 *
        (Fintype.card (Fin 2) : ℝ) ^ 2 * (T : ℝ) ^ (2 * p + 3))
      1 ≤ σTilde ∧ IsStochasticMatrix (behaviorStateMatrix P μ) ∧
      (behaviorStateMatrix P μ).IsAperiodic ∧ (∀ s a, 0 < (μ s a).toReal) ∧
      0 < minVisitProb P μ hIrr ∧
      burnInTime (Fintype.card (Fin 2 × Fin 2)) T (minVisitProb P μ hIrr) δ₁ < T ∧
      guardedBurnInTime (Fintype.card (Fin 2 × Fin 2)) T (minVisitProb P μ hIrr) 0 δ₁ < T ∧
      Real.log T / (minVisitProb P μ hIrr * (1 - γ)) < T ∧
      (∀ s a, |R s a| ≤ σTilde) ∧ 12 * trimmedMeanHuberConst * (T : ℝ) ^ p / (1 - γ) <
        ‖zetaNoise P R γ (stateActionVisitProb P μ hIrr) (0, 0) 0 (0 : Fin 2 × Fin 2 → ℝ)‖ := by
  have _h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let K : ℝ := max 7000 (4 / (1 - γ))
  have hK : 7000 ≤ K := le_max_left _ _
  have hK4 : 4 / (1 - γ) ≤ K := le_max_right _ _
  let q : ℝ := 2 * p + 4
  have hq : 6 ≤ q := by dsimp [q]; exact_mod_cast (by omega : 6 ≤ 2 * p + 4)
  let k : ℕ := Nat.ceil (4 * K * q) + 1
  have hk_ge : 4 * K * q ≤ (k : ℝ) := by
    have : (Nat.ceil (4 * K * q) : ℝ) ≤ k := by exact_mod_cast Nat.le_succ _
    linarith [Nat.le_ceil (4 * K * q)]
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  let A : ℝ := K * Real.log (262144 / δ ^ 2); let B : ℝ := K * q * Real.log k
  let S : ℝ := A + B + 2
  have hA0 : 0 ≤ A := mul_nonneg (by linarith)
    (Real.log_nonneg ((one_le_div (sq_pos_of_pos hδ₀)).mpr (by nlinarith)))
  have hB0 : 0 ≤ B := mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hk1))
  let T : ℕ := max 2 (Nat.ceil (2 * S)) + 1
  have hT2 : 2 ≤ T := by dsimp [T]; omega
  have hT1 : 1 ≤ T := by omega
  have _hT_pos : (0 : ℝ) < T := by positivity
  obtain ⟨P, μ, R, hIrr, σTilde, hσ_ge1, _, hStoch, hAp, hμ, hR, hmin, hfail⟩ :=
    erratum_raq_det_bound_missing_horizon hT1 hp hγ₀ hγ₁
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlogT : Real.log T ≤ Real.log k + (T : ℝ) / k := by
    have hTk : (T : ℝ) = (k : ℝ) * ((T : ℝ) / k) := by field_simp [hk_pos.ne']
    conv_lhs => rw [hTk, Real.log_mul hk_pos.ne' (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (T : ℝ) / k by positivity)]
  have hkq_T : K * q * Real.log T ≤ B + (T : ℝ) / 4 := by
    have hratio : K * q / k ≤ 1 / 4 := (div_le_iff₀ hk_pos).mpr (by linarith)
    calc K * q * Real.log T ≤ K * q * (Real.log k + (T : ℝ) / k) :=
          mul_le_mul_of_nonneg_left hlogT (by positivity)
      _ = B + (K * q / k) * T := by dsimp [B]; ring
      _ ≤ B + (1 / 4 : ℝ) * T := by gcongr
      _ = B + (T : ℝ) / 4 := by ring
  have h2S : 2 * S ≤ (T : ℝ) - 1 := by
    have hceil : (Nat.ceil (2 * S) : ℝ) + 1 ≤ T := by
      exact_mod_cast Nat.succ_le_succ (le_max_right 2 (Nat.ceil (2 * S)))
    linarith [Nat.le_ceil (2 * S)]
  let δ₁ : ℝ := δ ^ 2 / (512 * (Fintype.card (Fin 2) : ℝ) ^ 2 *
    (Fintype.card (Fin 2) : ℝ) ^ 2 * (T : ℝ) ^ (2 * p + 3))
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
  have harg32 : 8 * (Fintype.card (Fin 2 × Fin 2) : ℝ) * T / δ₁ =
      (262144 / δ ^ 2) * (T : ℝ) ^ (2 * p + 4) := by
    dsimp only [δ₁]; rw [Fintype.card_prod, Fintype.card_fin]
    rw [show 2 * p + 4 = (2 * p + 3) + 1 by ring, pow_succ]; push_cast; field_simp; ring
  have hlog32 : Real.log (8 * (Fintype.card (Fin 2 × Fin 2) : ℝ) * T / δ₁) =
      Real.log (262144 / δ ^ 2) + q * Real.log T := by
    rw [harg32, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    dsimp [q]; push_cast; rfl
  have hKlog : K * Real.log (8 * (Fintype.card (Fin 2 × Fin 2) : ℝ) * T / δ₁) + 2 < T := by
    rw [hlog32, mul_add, ← mul_assoc]; dsimp [A, B, S] at hkq_T h2S ⊢; linarith
  have h8_le_32 : 8 / δ₁ ≤ 8 * (Fintype.card (Fin 2 × Fin 2) : ℝ) * T / δ₁ := by
    have : (1 : ℝ) ≤ (Fintype.card (Fin 2 × Fin 2) : ℝ) * T := by
      rw [Fintype.card_prod, Fintype.card_fin]; exact_mod_cast (by omega : 1 ≤ 2 * 2 * T)
    exact div_le_div_of_nonneg_right (by nlinarith) hδ₁_pos.le
  have h8_ge1 : 1 ≤ 8 / δ₁ := by
    rw [one_le_div hδ₁_pos]; dsimp [δ₁]; rw [Fintype.card_fin]
    have : (1 : ℝ) ≤ (T : ℝ) ^ (2 * p + 3) := one_le_pow₀ (by exact_mod_cast hT1)
    have : δ ^ 2 ≤ 1 := by nlinarith
    have : δ ^ 2 ≤ 8 * (512 * 2 ^ 2 * 2 ^ 2 * (T : ℝ) ^ (2 * p + 3)) := by nlinarith
    exact (div_le_iff₀ (by positivity)).mpr this
  have hlog8_0 : 0 ≤ Real.log (8 / δ₁) := Real.log_nonneg h8_ge1
  have hlog32_0 : 0 ≤ Real.log (8 * (Fintype.card (Fin 2 × Fin 2) : ℝ) * T / δ₁) :=
    hlog8_0.trans (Real.log_le_log (by positivity) h8_le_32)
  have hburn : burnInTime (Fintype.card (Fin 2 × Fin 2)) T (minVisitProb P μ hIrr) δ₁ < T := by
    rw [burnInTime_def, hmin]
    have hnn : 0 ≤ 104 / (3 * (1 / 4 : ℝ)) *
        Real.log (8 * (Fintype.card (Fin 2 × Fin 2) : ℝ) * T / δ₁) := by positivity
    have hlt : 104 / (3 * (1 / 4 : ℝ)) *
        Real.log (8 * (Fintype.card (Fin 2 × Fin 2) : ℝ) * T / δ₁) + 1 < (T : ℝ) := by
      have : 104 / (3 * (1 / 4 : ℝ)) ≤ K := by linarith
      nlinarith
    exact_mod_cast (Nat.ceil_lt_add_one hnn).trans hlt
  have hceil_g : Nat.ceil (320 * Real.log (8 / δ₁) /
      ((3 / 4 : ℝ) * minVisitProb P μ hIrr * (1 / 4 - 18 * 0))) < T := by
    rw [hmin]
    have hnn : 0 ≤ 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * (1 / 4) * (1 / 4 - 18 * 0)) := by
      positivity
    have hle : 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * (1 / 4) * (1 / 4 - 18 * 0)) ≤
        K * Real.log (8 * (Fintype.card (Fin 2 × Fin 2) : ℝ) * T / δ₁) := by
      have h1 : 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * (1 / 4) * (1 / 4 - 18 * 0)) =
          (20480 / 3 : ℝ) * Real.log (8 / δ₁) := by ring
      rw [h1]; exact mul_le_mul (by linarith) (Real.log_le_log (by positivity) h8_le_32)
        hlog8_0 (by positivity)
    have hlt : 320 * Real.log (8 / δ₁) / ((3 / 4 : ℝ) * (1 / 4) * (1 / 4 - 18 * 0)) + 1 <
        (T : ℝ) := by linarith
    exact_mod_cast (Nat.ceil_lt_add_one hnn).trans hlt
  have hguard : guardedBurnInTime (Fintype.card (Fin 2 × Fin 2)) T
      (minVisitProb P μ hIrr) 0 δ₁ < T := by
    rw [guardedBurnInTime_def]; exact max_lt hburn hceil_g
  have hT_log : Real.log T / (minVisitProb P μ hIrr * (1 - γ)) < T := by
    rw [hmin, show Real.log T / ((1 / 4 : ℝ) * (1 - γ)) = (4 / (1 - γ)) * Real.log T by
      field_simp]
    have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast hT1)
    have h1 : (4 / (1 - γ)) * Real.log T ≤ K * q * Real.log T := by
      exact mul_le_mul_of_nonneg_right (hK4.trans (le_mul_of_one_le_right (by positivity)
        (by linarith))) hlogT0
    dsimp [S] at h2S; linarith [hkq_T]
  exact ⟨T, hT2, P, μ, R, hIrr, σTilde, hσ_ge1, hStoch, hAp, hμ,
    hmin.symm ▸ (by norm_num), hburn, hguard, hT_log, hR, hfail⟩

end Papers.arxiv_2509_08933
end
end
