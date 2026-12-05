module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nada Cvetković, Han Cheng Lie, "Upper and
   lower bounds for local Lipschitz stability of Bayesian posteriors", arXiv:2505.23541,
   https://arxiv.org/abs/2505.23541. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23541.Noninjectivity
public import Papers.arxiv_2505_23541.TotalVariation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Sum

/-!
# Source Statement Discrepancies and Counterexamples (`arXiv:2505.23541`, Sections 2–3)

Formalized counterexamples demonstrating mathematical discrepancies in the compiled LaTeX source
`main.tex` (`arXiv:2505.23541`) in Sections 2 and 3, constructed on
concrete probability spaces satisfying all standing and local assumptions of the corresponding
statements. See `ErrataHellinger.lean`, `ErrataKL.lean`, and `ErrataContinuity.lean` for
Sections 4, 5, and 7.

## Main declarations

* `erratum_ex2_2_linf_limit_fails`: counterexample to the $p = \infty$ case of
  `\Cref{example_misfit_to_log_likelihood_map_not_locally_invertible}` (`L343–350`).
* `erratum_tv_misfit_level_set_missing_nonneg`,
  `erratum_tv_prior_level_set_missing_nonneg`: counterexamples showing that omitting
  nonnegativity on $\Phi$ invalidates the TV evidence level-set upper bounds (`L572–574`,
  `L638–640`).
* `erratum_prop3_3_converse_equality_fails`: counterexample to the converse equality claims in
  `\Cref{proposition_TV_bounds_prior_perturbation_via_triangle_inequality}` (`L603`).
* `erratum_prop3_4_missing_reciprocal`: counterexample to the missing reciprocal on
  $\lVert (\mathrm{d}\mu_2/\mathrm{d}\mu_1)^{-1} \rVert_{L^\infty_{\mu_1}}$ in
  `\Cref{proposition_TV_bounds_prior_perturbations_via_Lipschitz_continuity}` (`L625`, `L1618`).

## Source correspondence

* `main.tex` (`arXiv:2505.23541`): `L343–350`, `L572–574`, `L603`,
  `L625`, `L638–640`, `L1618`.
-/

public section

namespace Papers.arxiv_2505_23541

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

/-! ### Finite-space measure helpers -/

section FiniteMeasureHelpers

private noncomputable def fintypeProb {α : Type*} [MeasurableSpace α]
    (w : α → ℝ) : Measure α :=
  Measure.sum fun x : α ↦ ENNReal.ofReal (w x) • Measure.dirac x

private lemma fintypeProb_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (y : α) :
    fintypeProb w {y} = ENNReal.ofReal (w y) := by
  rw [fintypeProb, Measure.sum_apply _ (measurableSet_singleton y), tsum_eq_single y]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton y)]
  · intro x hxy
    simp [Measure.dirac_apply' _ (measurableSet_singleton y), hxy]

private lemma fintypeProb_real_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (y : α) :
    (fintypeProb w).real {y} = w y := by
  rw [measureReal_def, fintypeProb_singleton, ENNReal.toReal_ofReal (hw y)]

private lemma isProbabilityMeasure_fintypeProb {α : Type*} [Fintype α] [MeasurableSpace α]
    {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) :
    IsProbabilityMeasure (fintypeProb w) := ⟨by
  rw [fintypeProb, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hw x), hsum, ENNReal.ofReal_one]⟩

private lemma ac_of_singleton_ne_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {ν : Measure α} (hν : ∀ x, ν {x} ≠ 0) : μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  have hemp : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hν x (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hx)).trans hs.le) bot_le)
  rw [hemp, measure_empty]

private lemma toReal_rnDeriv_apply_of_singleton_ne_zero {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : ∀ x, ν {x} ≠ 0) (x : α) :
    (μ.rnDeriv ν x).toReal = μ.real {x} / ν.real {x} := by
  have h := Measure.setLIntegral_rnDeriv (ac_of_singleton_ne_zero μ hν) {x}
  rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac x, smul_eq_mul,
    mul_comm] at h
  have htr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul] at htr
  have hνr : ν.real {x} ≠ 0 := (ENNReal.toReal_pos (hν x) (measure_ne_top ν {x})).ne'
  exact eq_div_of_mul_eq hνr htr

private lemma ae_iff_forall_of_singleton_ne_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ : ∀ x, μ {x} ≠ 0) {P : α → Prop} :
    (∀ᵐ x ∂μ, P x) ↔ ∀ x, P x := by
  refine ⟨fun hae x ↦ ?_, fun h ↦ ae_of_all _ h⟩
  by_contra hx
  exact hμ x (measure_mono_null (Set.singleton_subset_iff.mpr hx) (ae_iff.mp hae))

private lemma essInf_eq_zero_of_nonneg_of_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ : ∀ x, μ {x} ≠ 0) {f : α → ℝ} (hnn : ∀ x, 0 ≤ f x)
    {x₀ : α} (hx₀ : f x₀ = 0) :
    essInf f μ = 0 := by
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hμ x₀ (by simp [h0])
  have hcob : IsCoboundedUnder (· ≥ ·) (ae μ) f := by
    by_contra h
    simp only [IsCoboundedUnder, IsCobounded, eventually_map, not_exists, not_forall, not_le] at h
    have hall : ∀ n : ℤ, ∀ᵐ θ ∂μ, (n : ℝ) ≤ f θ := fun n ↦ by
      obtain ⟨a, ha, hna⟩ := h (n : ℝ)
      exact ha.mono fun θ hθ ↦ hna.le.trans hθ
    have hfalse : ∀ᵐ θ ∂μ, False := (ae_all_iff.mpr hall).mono fun θ hθ ↦ by
      obtain ⟨n, hn⟩ := exists_int_gt (f θ)
      exact (hθ n).not_gt hn
    have : (ae μ).NeBot := ae_neBot.mpr hμ_ne
    exact hfalse.exists.choose_spec
  have hbdd : IsBoundedUnder (· ≥ ·) (ae μ) f := ⟨(0 : ℝ), ae_of_all _ hnn⟩
  refine le_antisymm ?_ (le_essInf_of_ae_le (0 : ℝ) (ae_of_all _ hnn) hcob)
  exact ((ae_iff_forall_of_singleton_ne_zero hμ).mp (ae_essInf_le hbdd) x₀).trans_eq hx₀

private lemma lpNorm_top_bool_eq {μ : Measure Bool}
    (hμ : ∀ b : Bool, μ {b} ≠ 0) (f : Bool → ℝ) :
    lpNorm f ∞ μ = max |f true| |f false| := by
  let M : ℝ := max |f true| |f false|
  have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have hbd : ∀ b, ‖f b‖ ≤ M := fun b ↦ by
    rw [Real.norm_eq_abs]; exact Bool.casesOn b (le_max_right _ _) (le_max_left _ _)
  have hmem : MemLp f ∞ μ := memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable M
    (ae_of_all _ hbd)
  refine le_antisymm ?_ ?_
  · rw [← toReal_eLpNorm]
    refine ENNReal.toReal_le_of_le_ofReal hM ?_
    have h := eLpNorm_le_of_ae_bound (p := ∞) (C := M)
      (Measurable.of_discrete.aestronglyMeasurable (μ := μ)) (ae_of_all μ hbd)
    simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using h
  · have hle := (ae_iff_forall_of_singleton_ne_zero hμ).mp (ae_le_lpNorm_exponent_top hmem)
    exact max_le (by simpa [Real.norm_eq_abs] using hle true)
      (by simpa [Real.norm_eq_abs] using hle false)

private lemma lpNorm_one_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    lpNorm f 1 μ = ∑ x : α, μ.real {x} * |f x| := by
  rw [lpNorm_one_eq_integral_abs Integrable.of_finite, integral_fintype Integrable.of_finite]
  rfl

private lemma gibbsPartition_fintypeProb {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (Φ : α → ℝ) :
    gibbsPartition (fintypeProb w) Φ = ∑ x : α, w x * Real.exp (-Φ x) := by
  have hfin : IsFiniteMeasure (fintypeProb w) := ⟨by
    rw [fintypeProb, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp⟩
  let _ : IsFiniteMeasure (fintypeProb w) := hfin
  rw [gibbsPartition_eq_integral, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [fintypeProb_real_singleton hw x, smul_eq_mul]

private lemma isProbabilityMeasure_gibbsPosterior_fintype {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [Finite α] [MeasurableSingletonClass α] (hμ : IsProbabilityMeasure μ)
    (Φ : α → ℝ) :
    IsProbabilityMeasure (gibbsPosterior μ Φ) := by
  let _ : IsProbabilityMeasure μ := hμ
  exact isProbabilityMeasure_gibbsPosterior Integrable.of_finite

private lemma gibbsPosterior_const_eq_self {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ) :
    gibbsPosterior μ (fun _ ↦ c) = μ := by
  have hZ : gibbsPartition μ (fun _ ↦ c) = Real.exp (-c) := by
    rw [gibbsPartition_eq_integral, show (fun _ : α ↦ Real.exp (-c)) = fun _ ↦ Real.exp (-c) from
      rfl, integral_const, probReal_univ, one_smul]
  ext s hs
  rw [gibbsPosterior_apply μ (fun _ ↦ c) hs]
  have hd : ∀ θ, gibbsDensity μ (fun _ ↦ c) θ = 1 := fun θ ↦ by
    rw [gibbsDensity_apply, hZ, inv_mul_cancel₀ (Real.exp_ne_zero (-c))]
  simp_rw [hd, ENNReal.ofReal_one, setLIntegral_one]

private lemma tvDist_fintype_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₁ μ₂ : Measure α) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    (1 / 2 : ℝ) * tvDist μ₁ μ₂ = (1 / 2 : ℝ) * ∑ x : α, |μ₁.real {x} - μ₂.real {x}| := by
  let ν : Measure α := Measure.count
  have hν_pos : ∀ x : α, ν {x} ≠ 0 := fun x ↦ by simp [ν]
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  rw [half_tvDist_eq_integral_abs_sub_rnDeriv (ac_of_singleton_ne_zero μ₁ hν_pos)
    (ac_of_singleton_ne_zero μ₂ hν_pos), integral_fintype Integrable.of_finite]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hνr : ν.real {x} = 1 := by simp [ν, measureReal_def]
  rw [toReal_rnDeriv_apply_of_singleton_ne_zero μ₁ ν hν_pos x,
    toReal_rnDeriv_apply_of_singleton_ne_zero μ₂ ν hν_pos x, hνr, div_one, div_one,
    smul_eq_mul, one_mul]

private def bool_ber_weights (p : ℝ) : Bool → ℝ
  | true => p
  | false => 1 - p

private lemma bool_ber_weights_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    0 < bool_ber_weights p b := by
  cases b <;> dsimp [bool_ber_weights] <;> linarith

private lemma bool_ber_weights_sum (p : ℝ) : ∑ b : Bool, bool_ber_weights p b = 1 := by
  rw [Fintype.sum_bool]
  dsimp [bool_ber_weights]
  ring

private lemma half_tvDist_bernoulli_weights {p q : ℝ}
    (hp : ∀ b, 0 ≤ bool_ber_weights p b) (hq : ∀ b, 0 ≤ bool_ber_weights q b) :
    (1 / 2 : ℝ) * tvDist (fintypeProb (bool_ber_weights p)) (fintypeProb (bool_ber_weights q)) =
      |p - q| := by
  have h1 := isProbabilityMeasure_fintypeProb hp (bool_ber_weights_sum p)
  have h2 := isProbabilityMeasure_fintypeProb hq (bool_ber_weights_sum q)
  rw [tvDist_fintype_eq, Fintype.sum_bool, fintypeProb_real_singleton hp,
    fintypeProb_real_singleton hq, fintypeProb_real_singleton hp,
    fintypeProb_real_singleton hq]
  simp only [bool_ber_weights]
  rw [show (1 - p) - (1 - q) = -(p - q) by ring, abs_neg]
  ring

private lemma gibbsPosterior_fintypeProb_real_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (Φ : α → ℝ) (x : α) :
    (gibbsPosterior (fintypeProb w) Φ).real {x} =
      gibbsDensity (fintypeProb w) Φ x * w x := by
  rw [measureReal_def, gibbsPosterior_apply (fintypeProb w) Φ (measurableSet_singleton x),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac x, smul_eq_mul,
    ENNReal.toReal_mul, fintypeProb_singleton, ENNReal.toReal_ofReal (gibbsDensity_nonneg _ _ _),
    ENNReal.toReal_ofReal (hw x), mul_comm]

private lemma exp_ten_gt_thousand : (1000 : ℝ) < Real.exp 10 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
    pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  linarith

end FiniteMeasureHelpers

/-! ### Section 2 erratum: Example 2.2 ($p = \infty$) -/

section Example22Erratum

/-- Counterexample to the $p = \infty$ convergence claim in Example 2.2 (`L343–350`): with
`μ = volume.restrict (Icc 0 1)`, `Φ₁ = 0`, `M = 1`, and `S n = (Ico (1 - 1 / (n + 2)) 1)ᶜ`,
all hypotheses hold (`⋃ n, S n = univ`, `Monotone S`, `0 < μ (S n)`), yet
`lpNorm (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) - Real.log (gibbsDensity μ (Φ n) θ)) ∞ μ → 1 ≠ 0`.
-/
theorem erratum_ex2_2_linf_limit_fails :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let Φ₁ : ℝ → ℝ := fun _ ↦ 0
    let M : ℝ := 1
    let S : ℕ → Set ℝ := fun n ↦ (Ico (1 - 1 / ((n : ℝ) + 2)) 1)ᶜ
    let Φ : ℕ → ℝ → ℝ := fun n θ ↦ Φ₁ θ + M * (S n).indicator (fun _ ↦ (1 : ℝ)) θ
    IsProbabilityMeasure μ ∧
      (∀ n, MeasurableSet (S n)) ∧ Monotone S ∧ (∀ n, 0 < μ (S n)) ∧ (⋃ n, S n = univ) ∧
      Tendsto (fun n ↦ lpNorm (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) -
        Real.log (gibbsDensity μ (Φ n) θ)) ∞ μ) atTop (𝓝 1) ∧
      ¬ Tendsto (fun n ↦ lpNorm (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) -
        Real.log (gibbsDensity μ (Φ n) θ)) ∞ μ) atTop (𝓝 0) := by
  intro μ Φ₁ M S Φ
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦ measurableSet_Ico.compl
  have hS_mono : Monotone S := by
    intro m n hmn x hx hm
    apply hx
    have hle : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨by linarith [hm.1], hm.2⟩
  have hS_union : ⋃ n, S n = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, S, mem_compl_iff, mem_Ico, not_and, not_lt]
    by_cases hx : x < 1
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      refine ⟨n, fun hle ↦ ?_⟩
      have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    · exact ⟨0, fun _ ↦ not_lt.mp hx⟩
  have hS_pos : ∀ n, 0 < μ (S n) := fun n ↦ by
    have hsub : Ico (0 : ℝ) (1 / 2) ⊆ S n ∩ Icc 0 1 := fun x ⟨hx0, hx2⟩ ↦ by
      have hn : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      refine ⟨fun h ↦ by linarith [h.1], hx0, by linarith⟩
    calc (0 : ℝ≥0∞) < volume (Ico (0 : ℝ) (1 / 2)) := by
          rw [Real.volume_Ico, ENNReal.ofReal_pos]; norm_num
      _ ≤ volume (S n ∩ Icc 0 1) := measure_mono hsub
      _ = μ (S n) := by rw [Measure.restrict_apply (hS_meas n)]
  have hSc_pos : ∀ n, 0 < μ (S n)ᶜ := fun n ↦ by
    have hsub : Ico (1 - 1 / ((n : ℝ) + 2)) 1 ⊆ Icc (0 : ℝ) 1 := fun x ⟨h1, h2⟩ ↦ by
      have hn : 1 / ((n : ℝ) + 2) ≤ 1 :=
        div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨by linarith, h2.le⟩
    rw [Measure.restrict_apply (hS_meas n).compl, compl_compl, Set.inter_eq_left.mpr hsub,
      Real.volume_Ico, ENNReal.ofReal_pos, sub_sub_cancel]
    positivity
  have hprob₁ : IsProbabilityMeasure (gibbsPosterior μ Φ₁) := by
    rw [gibbsPosterior_const_eq_self]; exact hμ_prob
  have hbase := example_misfit_to_log_likelihood_not_locally_invertible
    (hΦ₁_nn := ae_of_all _ fun _ ↦ le_rfl) hprob₁ (by norm_num : (0 : ℝ) < 1) hS_meas hS_mono
    hS_pos hS_union
  have hZ₁ : gibbsPartition μ Φ₁ = 1 := by
    rw [gibbsPartition_eq_integral]
    simp [Φ₁, integral_const, probReal_univ]
  have hlogZ_tend : Tendsto (fun n ↦ Real.log (gibbsPartition μ (Φ n))) atTop (𝓝 (-1)) := by
    have ht := hbase.2.2.2.2.2.1
    change Tendsto (fun n ↦ -Real.log (gibbsPartition μ Φ₁) +
      Real.log (gibbsPartition μ (Φ n))) atTop (𝓝 (-1)) at ht
    simpa only [hZ₁, Real.log_one, neg_zero, zero_add] using ht
  have hevent : ∀ᶠ n in atTop,
      lpNorm (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) -
        Real.log (gibbsDensity μ (Φ n) θ)) ∞ μ =
      |Real.log (gibbsPartition μ (Φ n))| := by
    filter_upwards [hlogZ_tend.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2))]
      with n hlt
    have hZn := gibbsPartition_pos_of_isProbabilityMeasure (hbase.2.1 n)
    have hZ_ge : Real.exp (-1) ≤ gibbsPartition μ (Φ n) := by
      rw [gibbsPartition_eq_integral]
      have hL := integrable_exp_neg_of_isProbabilityMeasure (hbase.2.1 n)
      have hpt : ∀ θ, Real.exp (-1) ≤ Real.exp (-Φ n θ) := fun θ ↦ by
        rw [Real.exp_le_exp, neg_le_neg_iff]
        dsimp only [Φ, Φ₁, M]
        by_cases hθ : θ ∈ S n <;> simp [hθ]
      have h1 := integral_mono (integrable_const (Real.exp (-1))) hL hpt
      rw [integral_const, probReal_univ, one_smul] at h1
      exact h1
    have hlog_ge : -1 ≤ Real.log (gibbsPartition μ (Φ n)) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hZ_ge
    have hae_eq : (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) -
        Real.log (gibbsDensity μ (Φ n) θ)) = fun θ ↦
        (S n).indicator (fun _ ↦ (1 : ℝ)) θ + Real.log (gibbsPartition μ (Φ n)) := by
      ext θ
      have h2 := log_gibbsDensity_eq (Φ := Φ n) hZn (θ := θ)
      rw [log_gibbsDensity_eq (by rw [hZ₁]; norm_num), h2, hZ₁, Real.log_one]
      dsimp only [Φ, Φ₁, M]
      ring
    have hbound : ∀ θ, |Real.log (gibbsDensity μ Φ₁ θ) - Real.log (gibbsDensity μ (Φ n) θ)| ≤
        |Real.log (gibbsPartition μ (Φ n))| := fun θ ↦ by
      rw [congrFun hae_eq θ, abs_of_nonpos (by linarith : Real.log (gibbsPartition μ (Φ n)) ≤ 0)]
      by_cases hθ : θ ∈ S n
      · rw [Set.indicator_of_mem hθ, abs_of_nonneg (by linarith)]; linarith
      · rw [Set.indicator_of_notMem hθ, zero_add, abs_of_nonpos (by linarith)]
    have hmeas : Measurable (fun θ ↦
        (S n).indicator (fun _ ↦ (1 : ℝ)) θ + Real.log (gibbsPartition μ (Φ n))) :=
      (measurable_const.indicator (hS_meas n)).add measurable_const
    have hmem : MemLp (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) -
        Real.log (gibbsDensity μ (Φ n) θ)) ∞ μ := by
      rw [hae_eq]
      exact memLp_top_of_bound hmeas.aestronglyMeasurable
        |Real.log (gibbsPartition μ (Φ n))| (ae_of_all _ fun θ ↦ by
          rw [Real.norm_eq_abs, ← congrFun hae_eq θ]; exact hbound θ)
    refine le_antisymm ?_ ?_
    · rw [← toReal_eLpNorm]
      refine ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) ?_
      have h := eLpNorm_le_of_ae_bound hmem.aestronglyMeasurable (p := ∞)
        (C := |Real.log (gibbsPartition μ (Φ n))|)
        (ae_of_all _ fun θ ↦ by rw [Real.norm_eq_abs]; exact hbound θ)
      simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using h
    · have hae_le := ae_le_lpNorm_exponent_top hmem
      have hex : ∃ θ ∈ (S n)ᶜ,
          ‖Real.log (gibbsDensity μ Φ₁ θ) - Real.log (gibbsDensity μ (Φ n) θ)‖ ≤
            lpNorm (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) -
              Real.log (gibbsDensity μ (Φ n) θ)) ∞ μ := by
        by_contra hnot
        push Not at hnot
        exact (hSc_pos n).ne' (measure_mono_null (fun θ hθ ↦ (hnot θ hθ).not_ge)
          (ae_iff.mp hae_le))
      obtain ⟨θ, hθc, hθle⟩ := hex
      rw [congrFun hae_eq θ, Set.indicator_of_notMem hθc, zero_add, Real.norm_eq_abs] at hθle
      exact hθle
  have ht1 : Tendsto (fun n ↦ lpNorm (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) -
      Real.log (gibbsDensity μ (Φ n) θ)) ∞ μ) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n ↦ |Real.log (gibbsPartition μ (Φ n))|) atTop (𝓝 1) := by
      simpa using hlogZ_tend.abs
    exact hlim.congr' (hevent.mono fun _ h ↦ h.symm)
  exact ⟨hμ_prob, hS_meas, hS_mono, hS_pos, hS_union, ht1,
    fun ht0 ↦ one_ne_zero (tendsto_nhds_unique ht1 ht0)⟩

end Example22Erratum

/-! ### Section 3 errata: TV level sets (`L572`, `L638`), Prop 3.3 (`L603`), Prop 3.4 (`L625`) -/

section Section3Errata

/-- Counterexample to the misfit evidence level-set upper bound (`L572–574`) when nonnegativity on
`Φᵢ` is omitted: on `Bool` with uniform prior, negative misfits `(-11, -10)` and `(-10, -11)`
have `Φ₁, Φ₂ ∈ L^∞_μ(Bool, ℝ)` and equal evidence `Z`, yet
`(gibbsPartition μ Φ₁)⁻¹ * lpNorm (Φ₁ - Φ₂) 1 μ < tvDist (μ_{Φ₁}) (μ_{Φ₂})`. -/
theorem erratum_tv_misfit_level_set_missing_nonneg :
    ∃ (μ : Measure Bool) (Φ₁ Φ₂ : Bool → ℝ),
      IsProbabilityMeasure μ ∧ MemLp Φ₁ ∞ μ ∧ MemLp Φ₂ ∞ μ ∧
        IsProbabilityMeasure (gibbsPosterior μ Φ₁) ∧
        IsProbabilityMeasure (gibbsPosterior μ Φ₂) ∧
        gibbsPartition μ Φ₁ = gibbsPartition μ Φ₂ ∧
        (gibbsPartition μ Φ₁)⁻¹ * lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ <
          2 * ((1 / 2 : ℝ) * tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)) := by
  let μ := fintypeProb (bool_ber_weights (1 / 2))
  let Φ₁ : Bool → ℝ := fun b ↦ if b then -11 else -10
  let Φ₂ : Bool → ℝ := fun b ↦ if b then -10 else -11
  have hw_pos : ∀ b, 0 < bool_ber_weights (1 / 2) b :=
    bool_ber_weights_pos (by norm_num) (by norm_num)
  have hw_nn : ∀ b, 0 ≤ bool_ber_weights (1 / 2) b := fun b ↦ (hw_pos b).le
  have hμ := isProbabilityMeasure_fintypeProb hw_nn (bool_ber_weights_sum _)
  have hZ₁ : gibbsPartition μ Φ₁ = (Real.exp 11 + Real.exp 10) / 2 := by
    rw [gibbsPartition_fintypeProb hw_nn, Fintype.sum_bool]
    simp [bool_ber_weights, Φ₁]; ring
  have hZ₂ : gibbsPartition μ Φ₂ = (Real.exp 11 + Real.exp 10) / 2 := by
    rw [gibbsPartition_fintypeProb hw_nn, Fintype.sum_bool]
    simp [bool_ber_weights, Φ₂]; ring
  have hZ₁_pos : 0 < gibbsPartition μ Φ₁ := by rw [hZ₁]; positivity
  have hZ_big : (500 : ℝ) < gibbsPartition μ Φ₁ := by
    rw [hZ₁]; linarith [exp_ten_gt_thousand, Real.exp_pos 11]
  have h11 : Real.exp 11 = Real.exp 1 * Real.exp 10 := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hge : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have he10 : 0 < Real.exp 10 := Real.exp_pos 10
  have hden : 0 < Real.exp 1 + 1 := add_pos (Real.exp_pos 1) zero_lt_one
  have ha_eq : (Real.exp 11 + Real.exp 10) / 2 = (Real.exp 1 + 1) * Real.exp 10 / 2 := by
    rw [h11]; ring
  have htv : (1 / 2 : ℝ) * tvDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) =
      (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
    have hp1 := isProbabilityMeasure_gibbsPosterior_fintype hμ Φ₁
    have hp2 := isProbabilityMeasure_gibbsPosterior_fintype hμ Φ₂
    have ht1 : (gibbsPosterior μ Φ₁).real {true} = Real.exp 1 / (Real.exp 1 + 1) := by
      rw [gibbsPosterior_fintypeProb_real_singleton hw_nn, gibbsDensity_apply, hZ₁, ha_eq]
      simp only [Φ₁, ↓reduceIte, neg_neg, bool_ber_weights]
      rw [h11]; field_simp [he10.ne', hden.ne']
    have hf1 : (gibbsPosterior μ Φ₁).real {false} = 1 / (Real.exp 1 + 1) := by
      rw [gibbsPosterior_fintypeProb_real_singleton hw_nn, gibbsDensity_apply, hZ₁, ha_eq]
      simp only [Φ₁, Bool.false_eq_true, ↓reduceIte, neg_neg, bool_ber_weights]
      field_simp [he10.ne', hden.ne']; ring
    have ht2 : (gibbsPosterior μ Φ₂).real {true} = 1 / (Real.exp 1 + 1) := by
      rw [gibbsPosterior_fintypeProb_real_singleton hw_nn, gibbsDensity_apply, hZ₂, ha_eq]
      simp only [Φ₂, ↓reduceIte, neg_neg, bool_ber_weights]
      field_simp [he10.ne', hden.ne']
    have hf2 : (gibbsPosterior μ Φ₂).real {false} = Real.exp 1 / (Real.exp 1 + 1) := by
      rw [gibbsPosterior_fintypeProb_real_singleton hw_nn, gibbsDensity_apply, hZ₂, ha_eq]
      simp only [Φ₂, Bool.false_eq_true, ↓reduceIte, neg_neg, bool_ber_weights]
      rw [h11]; field_simp [he10.ne', hden.ne']; ring
    rw [tvDist_fintype_eq, Fintype.sum_bool, ht1, hf1, ht2, hf2]
    have hsub1 : |Real.exp 1 / (Real.exp 1 + 1) - 1 / (Real.exp 1 + 1)| =
        (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
      rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hge) hden.le)]
    have hsub2 : |1 / (Real.exp 1 + 1) - Real.exp 1 / (Real.exp 1 + 1)| =
        (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
      rw [abs_sub_comm, hsub1]
    rw [hsub1, hsub2]; ring
  have hL1 : lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ = 1 := by
    rw [lpNorm_one_fintype, Fintype.sum_bool, fintypeProb_real_singleton hw_nn,
      fintypeProb_real_singleton hw_nn]
    norm_num [bool_ber_weights, Φ₁, Φ₂]
  refine ⟨μ, Φ₁, Φ₂, hμ,
    memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 11
      (ae_of_all _ fun b ↦ by cases b <;> norm_num [Φ₁]),
    memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 11
      (ae_of_all _ fun b ↦ by cases b <;> norm_num [Φ₂]),
    isProbabilityMeasure_gibbsPosterior_fintype hμ Φ₁,
    isProbabilityMeasure_gibbsPosterior_fintype hμ Φ₂, hZ₁.trans hZ₂.symm, ?_⟩
  rw [htv, hL1, mul_one]
  have hleft : (gibbsPartition μ Φ₁)⁻¹ < 1 / 500 := by
    rw [inv_lt_iff_one_lt_mul₀ hZ₁_pos]; linarith
  have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hright : (2 * ((Real.exp 1 - 1) / (Real.exp 1 + 1))) > 2 / 4 := by
    have : 2 * ((Real.exp 1 - 1) / (Real.exp 1 + 1)) - 2 / 4 =
        (3 * Real.exp 1 - 5) / (2 * (Real.exp 1 + 1)) := by
      field_simp [hden.ne']; ring
    have hnum : 0 < 3 * Real.exp 1 - 5 := by linarith
    have hden2 : 0 < 2 * (Real.exp 1 + 1) := by positivity
    linarith [div_pos hnum hden2]
  linarith

/-- Counterexample to the prior evidence level-set upper bound (`L638–640`) when nonnegativity on
`Φ` is omitted: with `Φ ≡ -10`, `Z_{Φ,μ₁} = Z_{Φ,μ₂} = e^{10} > 1`, so
`(gibbsPartition μ₁ Φ)⁻¹ * ((1 / 2) * tvDist μ₁ μ₂) < (1 / 2) * tvDist ((μ₁)_Φ) ((μ₂)_Φ)`. -/
theorem erratum_tv_prior_level_set_missing_nonneg :
    ∃ (μ₁ μ₂ : Measure Bool) (Φ : Bool → ℝ),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
        MemLp Φ ∞ μ₁ ∧ MemLp Φ ∞ μ₂ ∧
        IsProbabilityMeasure (gibbsPosterior μ₁ Φ) ∧
        IsProbabilityMeasure (gibbsPosterior μ₂ Φ) ∧
        gibbsPartition μ₁ Φ = gibbsPartition μ₂ Φ ∧
        (gibbsPartition μ₁ Φ)⁻¹ * ((1 / 2 : ℝ) * tvDist μ₁ μ₂) <
          (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) := by
  let μ₁ := fintypeProb (bool_ber_weights (1 / 4))
  let μ₂ := fintypeProb (bool_ber_weights (3 / 4))
  let Φ : Bool → ℝ := fun _ ↦ -10
  have hw1 : ∀ b, 0 < bool_ber_weights (1 / 4) b := bool_ber_weights_pos (by norm_num) (by norm_num)
  have hw2 : ∀ b, 0 < bool_ber_weights (3 / 4) b := bool_ber_weights_pos (by norm_num) (by norm_num)
  have hμ1 := isProbabilityMeasure_fintypeProb (fun b ↦ (hw1 b).le) (bool_ber_weights_sum _)
  have hμ2 := isProbabilityMeasure_fintypeProb (fun b ↦ (hw2 b).le) (bool_ber_weights_sum _)
  have hZ1 : gibbsPartition μ₁ Φ = Real.exp 10 := by
    rw [gibbsPartition_fintypeProb (fun b ↦ (hw1 b).le), Fintype.sum_bool]
    simp [bool_ber_weights, Φ]; ring
  have hZ2 : gibbsPartition μ₂ Φ = Real.exp 10 := by
    rw [gibbsPartition_fintypeProb (fun b ↦ (hw2 b).le), Fintype.sum_bool]
    simp [bool_ber_weights, Φ]; ring
  have htv : (1 / 2 : ℝ) * tvDist μ₁ μ₂ = 1 / 2 := by
    rw [half_tvDist_bernoulli_weights (fun b ↦ (hw1 b).le) (fun b ↦ (hw2 b).le)]
    norm_num
  refine ⟨μ₁, μ₂, Φ, hμ1, hμ2, memLp_const (-10), memLp_const (-10),
    isProbabilityMeasure_gibbsPosterior_fintype hμ1 Φ,
    isProbabilityMeasure_gibbsPosterior_fintype hμ2 Φ, hZ1.trans hZ2.symm, ?_⟩
  rw [gibbsPosterior_const_eq_self, gibbsPosterior_const_eq_self, hZ1, htv]
  have hinv : (Real.exp 10)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [exp_ten_gt_thousand])
  linarith

/-- Counterexample to the converse equality claims in Proposition 3.3 (`L603`): for `Φ ≡ 0`,
`μ₁ = Ber(1/4)`, and `μ₂ = Ber(3/4)` on `Bool`, all hypotheses hold and equality holds in both
the upper bound (`L593`) and the lower bound (`L600`), yet `(1 / 2) * tvDist μ₁ μ₂ = 1 / 2 ≠ 0`. -/
theorem erratum_prop3_3_converse_equality_fails :
    ∃ (μ₁ μ₂ : Measure Bool) (Φ : Bool → ℝ),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
        IsProbabilityMeasure (gibbsPosterior μ₁ Φ) ∧
        IsProbabilityMeasure (gibbsPosterior μ₂ Φ) ∧
        (∀ᵐ θ ∂μ₁, 0 ≤ Φ θ) ∧ (∀ᵐ θ ∂μ₂, 0 ≤ Φ θ) ∧
        essInf Φ μ₁ = 0 ∧ essInf Φ μ₂ = 0 ∧
        MemLp Φ ∞ μ₁ ∧ MemLp Φ ∞ μ₂ ∧
        (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) =
          (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ)⁻¹ *
            ((1 / 2 : ℝ) * tvDist μ₁ μ₂ + |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| / 2) ∧
        (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) =
          (Real.exp (-lpNorm Φ ∞ μ₁) ⊓ Real.exp (-lpNorm Φ ∞ μ₂)) / gibbsPartition μ₁ Φ *
            |(1 / 2 : ℝ) * tvDist μ₁ μ₂ -
              |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| / (2 * gibbsPartition μ₂ Φ)| ∧
        (1 / 2 : ℝ) * tvDist μ₁ μ₂ ≠ 0 := by
  let μ₁ := fintypeProb (bool_ber_weights (1 / 4))
  let μ₂ := fintypeProb (bool_ber_weights (3 / 4))
  let Φ : Bool → ℝ := fun _ ↦ 0
  have hw1 : ∀ b, 0 < bool_ber_weights (1 / 4) b := bool_ber_weights_pos (by norm_num) (by norm_num)
  have hw2 : ∀ b, 0 < bool_ber_weights (3 / 4) b := bool_ber_weights_pos (by norm_num) (by norm_num)
  have hμ1 := isProbabilityMeasure_fintypeProb (fun b ↦ (hw1 b).le) (bool_ber_weights_sum _)
  have hμ2 := isProbabilityMeasure_fintypeProb (fun b ↦ (hw2 b).le) (bool_ber_weights_sum _)
  have hs1 : ∀ b, μ₁ {b} ≠ 0 := fun b ↦ by
    rw [fintypeProb_singleton]; exact ENNReal.ofReal_ne_zero_iff.mpr (hw1 b)
  have hs2 : ∀ b, μ₂ {b} ≠ 0 := fun b ↦ by
    rw [fintypeProb_singleton]; exact ENNReal.ofReal_ne_zero_iff.mpr (hw2 b)
  have hZ1 : gibbsPartition μ₁ Φ = 1 := by
    rw [gibbsPartition_fintypeProb (fun b ↦ (hw1 b).le), Fintype.sum_bool]
    simp [bool_ber_weights, Φ]
  have hZ2 : gibbsPartition μ₂ Φ = 1 := by
    rw [gibbsPartition_fintypeProb (fun b ↦ (hw2 b).le), Fintype.sum_bool]
    simp [bool_ber_weights, Φ]
  have htv : (1 / 2 : ℝ) * tvDist μ₁ μ₂ = 1 / 2 := by
    rw [half_tvDist_bernoulli_weights (fun b ↦ (hw1 b).le) (fun b ↦ (hw2 b).le)]
    norm_num
  refine ⟨μ₁, μ₂, Φ, hμ1, hμ2, isProbabilityMeasure_gibbsPosterior_fintype hμ1 Φ,
    isProbabilityMeasure_gibbsPosterior_fintype hμ2 Φ,
    ae_of_all _ (fun _ ↦ le_rfl), ae_of_all _ (fun _ ↦ le_rfl),
    essInf_eq_zero_of_nonneg_of_eq_zero hs1 (fun _ ↦ le_rfl) (x₀ := true) rfl,
    essInf_eq_zero_of_nonneg_of_eq_zero hs2 (fun _ ↦ le_rfl) (x₀ := true) rfl,
    memLp_const 0, memLp_const 0, ?_, ?_, ?_⟩
  · rw [gibbsPosterior_const_eq_self, gibbsPosterior_const_eq_self, hZ1, hZ2, max_self, inv_one,
      one_mul, sub_self, abs_zero, zero_div, add_zero]
  · rw [gibbsPosterior_const_eq_self, gibbsPosterior_const_eq_self, hZ1, hZ2,
      show lpNorm Φ ∞ μ₁ = 0 from lpNorm_fun_zero ∞ μ₁,
      show lpNorm Φ ∞ μ₂ = 0 from lpNorm_fun_zero ∞ μ₂, neg_zero, Real.exp_zero, min_self,
      div_one, one_mul, sub_self, abs_zero, zero_div, sub_zero,
      abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) tvDist_nonneg)]
  · rw [htv]; norm_num

/-- Counterexample to the missing reciprocal in Proposition 3.4(ii) (`L625`, `L1618`): with
`μ₁ = Ber(1/2)`, `μ₂ = Ber(3/4)`, and `Φ ≡ 0`, `(μ₂.rnDeriv μ₁)` lies in `[1/2, 3/2]`, yet
`(1 / 2) * tvDist ((μ₁)_Φ) ((μ₂)_Φ) = 1 / 4 < (1 / 2) * log 3`, refuting the bound with
`lpNorm (fun θ ↦ ((μ₂.rnDeriv μ₁ θ).toReal)⁻¹) ∞ μ₁` in place of its reciprocal. -/
theorem erratum_prop3_4_missing_reciprocal :
    ∃ (μ₁ μ₂ : Measure Bool) (Φ : Bool → ℝ) (c C : ℝ),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
        IsProbabilityMeasure (gibbsPosterior μ₁ Φ) ∧
        IsProbabilityMeasure (gibbsPosterior μ₂ Φ) ∧
        0 < c ∧ c < C ∧
        (∀ᵐ θ ∂μ₁, c ≤ (μ₂.rnDeriv μ₁ θ).toReal ∧ (μ₂.rnDeriv μ₁ θ).toReal ≤ C) ∧
        MemLp Φ ∞ μ₁ ∧
        (1 / 2 : ℝ) * tvDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) <
          (1 / 2 : ℝ) * (Real.exp (-lpNorm Φ ∞ μ₁) / (gibbsPartition μ₁ Φ ⊔ gibbsPartition μ₂ Φ)) *
            lpNorm (fun θ ↦ ((μ₂.rnDeriv μ₁ θ).toReal)⁻¹) ∞ μ₁ *
            lpNorm (fun θ ↦ Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ) -
              Real.log (μ₂.rnDeriv μ₁ θ).toReal) 1 μ₁ := by
  let μ₁ := fintypeProb (bool_ber_weights (1 / 2))
  let μ₂ := fintypeProb (bool_ber_weights (3 / 4))
  let Φ : Bool → ℝ := fun _ ↦ 0
  have hw1 : ∀ b, 0 < bool_ber_weights (1 / 2) b := bool_ber_weights_pos (by norm_num) (by norm_num)
  have hw2 : ∀ b, 0 < bool_ber_weights (3 / 4) b := bool_ber_weights_pos (by norm_num) (by norm_num)
  have hμ1 := isProbabilityMeasure_fintypeProb (fun b ↦ (hw1 b).le) (bool_ber_weights_sum _)
  have hμ2 := isProbabilityMeasure_fintypeProb (fun b ↦ (hw2 b).le) (bool_ber_weights_sum _)
  have hs1 : ∀ b, μ₁ {b} ≠ 0 := fun b ↦ by
    rw [fintypeProb_singleton]; exact ENNReal.ofReal_ne_zero_iff.mpr (hw1 b)
  have hrn_t : (μ₂.rnDeriv μ₁ true).toReal = 3 / 2 := by
    rw [toReal_rnDeriv_apply_of_singleton_ne_zero μ₂ μ₁ hs1,
      fintypeProb_real_singleton (fun b ↦ (hw2 b).le),
      fintypeProb_real_singleton (fun b ↦ (hw1 b).le)]
    norm_num [bool_ber_weights]
  have hrn_f : (μ₂.rnDeriv μ₁ false).toReal = 1 / 2 := by
    rw [toReal_rnDeriv_apply_of_singleton_ne_zero μ₂ μ₁ hs1,
      fintypeProb_real_singleton (fun b ↦ (hw2 b).le),
      fintypeProb_real_singleton (fun b ↦ (hw1 b).le)]
    norm_num [bool_ber_weights]
  have hZ1 : gibbsPartition μ₁ Φ = 1 := by
    rw [gibbsPartition_fintypeProb (fun b ↦ (hw1 b).le), Fintype.sum_bool]
    simp [bool_ber_weights, Φ]
  have hZ2 : gibbsPartition μ₂ Φ = 1 := by
    rw [gibbsPartition_fintypeProb (fun b ↦ (hw2 b).le), Fintype.sum_bool]
    simp [bool_ber_weights, Φ]
  have htv : (1 / 2 : ℝ) * tvDist μ₁ μ₂ = 1 / 4 := by
    rw [half_tvDist_bernoulli_weights (fun b ↦ (hw1 b).le) (fun b ↦ (hw2 b).le)]
    norm_num
  have hlinf_inv : lpNorm (fun θ ↦ ((μ₂.rnDeriv μ₁ θ).toReal)⁻¹) ∞ μ₁ = 2 := by
    rw [lpNorm_top_bool_eq hs1, hrn_t, hrn_f]
    norm_num
  have hl1_log : lpNorm (fun θ ↦ Real.log (1 / 1) -
      Real.log (μ₂.rnDeriv μ₁ θ).toReal) 1 μ₁ = (1 / 2 : ℝ) * Real.log 3 := by
    rw [div_self one_ne_zero, Real.log_one, lpNorm_one_fintype, Fintype.sum_bool,
      fintypeProb_real_singleton (fun b ↦ (hw1 b).le),
      fintypeProb_real_singleton (fun b ↦ (hw1 b).le), hrn_t, hrn_f]
    simp only [bool_ber_weights, zero_sub, abs_neg]
    have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have hlog12 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [abs_of_pos hlog32, hlog12, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]
    have hmul : Real.log (3 / 2) + Real.log 2 = Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  have hlog3_gt : (1 / 2 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hsq : Real.exp (1 / 2) ^ 2 < 3 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_three]
    nlinarith [Real.exp_pos (1 / 2)]
  refine ⟨μ₁, μ₂, Φ, 1 / 2, 3 / 2, hμ1, hμ2,
    isProbabilityMeasure_gibbsPosterior_fintype hμ1 Φ,
    isProbabilityMeasure_gibbsPosterior_fintype hμ2 Φ,
    by norm_num, by norm_num, ?_, memLp_const 0, ?_⟩
  · exact ae_of_all _ fun b ↦ by cases b <;> [rw [hrn_f]; rw [hrn_t]] <;> norm_num
  · rw [gibbsPosterior_const_eq_self, gibbsPosterior_const_eq_self, htv, hZ1, hZ2,
      show lpNorm Φ ∞ μ₁ = 0 from lpNorm_fun_zero ∞ μ₁, hlinf_inv, hl1_log]
    norm_num
    linarith

end Section3Errata

end Papers.arxiv_2505_23541
