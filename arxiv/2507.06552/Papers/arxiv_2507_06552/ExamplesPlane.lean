module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyi Dong, Zixuan Liu, Yongyi Mao, "On the
   Hardness of Unsupervised Domain Adaptation: Optimal Learners and Information-Theoretic
   Perspective", arXiv:2507.06552 (v1), https://arxiv.org/abs/2507.06552. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06552.ExamplesLine

/-!
# Measure-Theoretic Planar Case Study: Example 4

This module formalizes Example 4 from Section 3.4 (`sec/4exp.tex:200-248`, `Fig:eg1`) and
Appendix F (`sec/Apdx.tex:308-333`, Table 2) of Dong, Liu, and Mao (`arXiv:2507.06552v1`) directly
on genuine probability measures on `EuclideanSpace ℝ (Fin 2)` and binary labels `Fin 2` under
standard Lean axioms, covering both positive-orientation ($f^c$) and negative-orientation
($\bar{f}^c$) separator branches.

## Main declarations

- `Papers.arxiv_2507_06552.ex4SourceMeas`, `Papers.arxiv_2507_06552.ex4TargetMeas`,
  `Papers.arxiv_2507_06552.ex4PosSep`, `Papers.arxiv_2507_06552.ex4NegSep`,
  `Papers.arxiv_2507_06552.ex4HypClass`: parallel vertical segments in
  `EuclideanSpace ℝ (Fin 2)` and planar separators $f^c$, $\bar{f}^c$.
- `ex4_disjoint_supports`, `ex4_supports_full_measure`, `ex4_target_support_identifies_param`,
  `ex4_source_point_identifies_direction`: identifiability of direction and shift parameter.
- `ex4_aggregate_dirac`, `ex4_aggregate_dirac_neg`, `ex4_optimalSampleWiseRisk`,
  `ex4_optimalSampleWiseRisk_neg`, `ex4_ptlu`, `ex4_ptlu_neg`, `ex4_optimalOverallRisk`:
  posteriors, optimal sample-wise risks, PTLU, and overall risk $R^*_\infty = 0$ across both
  orientation branches.
- `ex4_fDiv`, `ex4_hDeltaHDiv`, `ex4_yDiscrepancy`, `ex4_not_hasMarginalTransferExponent`:
  comparison divergences and nonexistence of a finite marginal transfer exponent.

## Source correspondence

- Section 3.4 (`sec/4exp.tex:200-248`, `Fig:eg1`) and Appendix F (`sec/Apdx.tex:308-333`,
  Table 2).
-/

public section

noncomputable section

open MeasureTheory Set intervalIntegral
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_06552

/-! ### Section 4: Example 4 — Parallel Vertical Segments in `EuclideanSpace ℝ (Fin 2)` -/

private theorem measurable_toLp_pair (x₀ : ℝ) :
    Measurable (fun y : ℝ ↦ WithLp.toLp 2 ![x₀, y]) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).measurable

private theorem measurableSet_ne_fin2 {α : Type*} [MeasurableSpace α] {f g : α → Fin 2}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x : α | f x ≠ g x} := by
  change MeasurableSet ((fun x : α ↦ (f x, g x)) ⁻¹' {p : Fin 2 × Fin 2 | p.1 ≠ p.2})
  exact (hf.prodMk hg) .of_discrete

/-- Source distribution $p$ on $\{0\} \times [-1, 1] \subset \mathbb{R}^2$ in Example 4. -/
def ex4SourceMeas : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (uniformLineIccMeasure (-1) 1).map (fun y ↦ WithLp.toLp 2 ![(0 : ℝ), y])

theorem ex4SourceMeas_def :
    ex4SourceMeas =
      (uniformLineIccMeasure (-1) 1).map (fun y ↦ WithLp.toLp 2 ![(0 : ℝ), y]) := by rfl

/-- Target distribution $q^c$ on $\{1\} \times [c - 1, c + 1] \subset \mathbb{R}^2$ in Example 4.
-/
def ex4TargetMeas (c : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (uniformLineIccMeasure (c - 1) (c + 1)).map (fun y ↦ WithLp.toLp 2 ![(1 : ℝ), y])

theorem ex4TargetMeas_def (c : ℝ) :
    ex4TargetMeas c =
      (uniformLineIccMeasure (c - 1) (c + 1)).map (fun y ↦ WithLp.toLp 2 ![(1 : ℝ), y]) := by rfl

/-- `ex4SourceMeas` is a probability measure. -/
theorem isProbabilityMeasure_ex4SourceMeas : IsProbabilityMeasure ex4SourceMeas := by
  let _ := isProbabilityMeasure_uniformLineIccMeasure (by norm_num : (-1 : ℝ) < 1)
  exact ⟨by rw [ex4SourceMeas_def, Measure.map_apply (measurable_toLp_pair 0) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

instance instIsProbabilityMeasureEx4SourceMeas : IsProbabilityMeasure ex4SourceMeas :=
  isProbabilityMeasure_ex4SourceMeas

/-- `ex4TargetMeas c` is a probability measure for every `c : ℝ`. -/
theorem isProbabilityMeasure_ex4TargetMeas (c : ℝ) : IsProbabilityMeasure (ex4TargetMeas c) := by
  let _ := isProbabilityMeasure_uniformLineIccMeasure (by linarith : c - 1 < c + 1)
  exact ⟨by rw [ex4TargetMeas_def, Measure.map_apply (measurable_toLp_pair 1) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

instance instIsProbabilityMeasureEx4TargetMeas (c : ℝ) :
    IsProbabilityMeasure (ex4TargetMeas c) :=
  isProbabilityMeasure_ex4TargetMeas c

/-- Positive-orientation planar classifier $f^c(x) = \mathbbm{1}\{c x_1 \le x_2\}$ in Example 4.
-/
def ex4PosSep (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 := if c * x 0 ≤ x 1 then 1 else 0

@[simp, grind =]
theorem ex4PosSep_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex4PosSep c x = if c * x 0 ≤ x 1 then 1 else 0 := by rfl

/-- Negative-orientation planar classifier $\bar{f}^c(x) = 1 - f^c(x)$ in Example 4. -/
def ex4NegSep (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 := if c * x 0 ≤ x 1 then 0 else 1

@[simp, grind =]
theorem ex4NegSep_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex4NegSep c x = if c * x 0 ≤ x 1 then 0 else 1 := by rfl

private theorem measurable_ex4PosSep_uncurry :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ex4PosSep p.1 p.2) := by
  have h0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd
  have h1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ex4PosSep p.1 p.2) =
      fun p ↦ if p.1 * p.2 0 ≤ p.2 1 then (1 : Fin 2) else 0 from
    funext fun p ↦ ex4PosSep_apply _ _]
  exact Measurable.ite (measurableSet_le (continuous_fst.mul h0).measurable h1.measurable)
    measurable_const measurable_const

private theorem measurable_ex4PosSep_eval (c : ℝ) : Measurable (ex4PosSep c) :=
  measurable_ex4PosSep_uncurry.comp (measurable_const.prodMk measurable_id)

private theorem measurable_ex4NegSep_uncurry :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ex4NegSep p.1 p.2) := by
  have h0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd
  have h1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ex4NegSep p.1 p.2) =
      fun p ↦ if p.1 * p.2 0 ≤ p.2 1 then (0 : Fin 2) else 1 from
    funext fun p ↦ ex4NegSep_apply _ _]
  exact Measurable.ite (measurableSet_le (continuous_fst.mul h0).measurable h1.measurable)
    measurable_const measurable_const

private theorem measurable_ex4NegSep_eval (c : ℝ) : Measurable (ex4NegSep c) :=
  measurable_ex4NegSep_uncurry.comp (measurable_const.prodMk measurable_id)

/-- Measurability of label fibers `{c | ex4PosSep c x = y}` for `aggregateClassifierMeas`. -/
theorem measurableSet_ex4PosSep (x : EuclideanSpace ℝ (Fin 2)) (y : Fin 2) :
    MeasurableSet {c : ℝ | ex4PosSep c x = y} :=
  (measurableSet_singleton y).preimage
    (measurable_ex4PosSep_uncurry.comp (measurable_id.prodMk measurable_const))

/-- Measurability of label fibers `{c | ex4NegSep c x = y}` for `aggregateClassifierMeas`. -/
theorem measurableSet_ex4NegSep (x : EuclideanSpace ℝ (Fin 2)) (y : Fin 2) :
    MeasurableSet {c : ℝ | ex4NegSep c x = y} :=
  (measurableSet_singleton y).preimage
    (measurable_ex4NegSep_uncurry.comp (measurable_id.prodMk measurable_const))

/-- Hypothesis class $\mathcal{H} = \{f^c, \bar{f}^c : c \in \mathbb{R}\}$ in Example 4. -/
def ex4HypClass : Set (EuclideanSpace ℝ (Fin 2) → Fin 2) :=
  {h | ∃ c : ℝ, h = ex4PosSep c ∨ h = ex4NegSep c}

theorem ex4HypClass_def :
    ex4HypClass = {h | ∃ c : ℝ, h = ex4PosSep c ∨ h = ex4NegSep c} := by rfl

/-- Support $\Omega(p) = \{0\} \times [-1, 1]$ of `ex4SourceMeas`. -/
def ex4SourceSupport : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 = 0 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}

/-- Support $\Omega(q^c) = \{1\} \times [c - 1, c + 1]$ of `ex4TargetMeas c`. -/
def ex4TargetSupport (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 = 1 ∧ x 1 ∈ Set.Icc (c - 1) (c + 1)}

/-- Source and target supports in Example 4 are disjoint for every `c : ℝ`. -/
theorem ex4_disjoint_supports (c : ℝ) : Disjoint ex4SourceSupport (ex4TargetSupport c) :=
  Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ by linarith

/-- `ex4SourceMeas` and `ex4TargetMeas c` concentrate full probability on their disjoint
supports. -/
theorem ex4_supports_full_measure (c : ℝ) :
    ex4SourceMeas ex4SourceSupport = 1 ∧ ex4TargetMeas c (ex4TargetSupport c) = 1 ∧
      ex4SourceMeas (ex4TargetSupport c) = 0 ∧ ex4TargetMeas c ex4SourceSupport = 0 := by
  have h0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have h1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  have hmS : MeasurableSet ex4SourceSupport :=
    (h0 (measurableSet_singleton 0)).inter (h1 measurableSet_Icc)
  have hmT : MeasurableSet (ex4TargetSupport c) :=
    (h0 (measurableSet_singleton 1)).inter (h1 measurableSet_Icc)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ex4SourceMeas_def, Measure.map_apply (measurable_toLp_pair 0) hmS,
      show (fun y : ℝ ↦ WithLp.toLp 2 ![(0 : ℝ), y]) ⁻¹' ex4SourceSupport = Set.Icc (-1) 1 by
        ext y; simp [ex4SourceSupport],
      uniformLineIccMeasure_apply, Set.inter_self, Real.volume_Icc,
      show (1 : ℝ) - (-1) = 2 by norm_num, ENNReal.ofReal_ofNat,
      ENNReal.inv_mul_cancel (by simp) (by simp)]
  · rw [ex4TargetMeas_def, Measure.map_apply (measurable_toLp_pair 1) hmT,
      show (fun y : ℝ ↦ WithLp.toLp 2 ![(1 : ℝ), y]) ⁻¹' ex4TargetSupport c =
          Set.Icc (c - 1) (c + 1) by ext y; simp [ex4TargetSupport],
      uniformLineIccMeasure_apply, Set.inter_self, Real.volume_Icc,
      show c + 1 - (c - 1) = 2 by ring, ENNReal.ofReal_ofNat,
      ENNReal.inv_mul_cancel (by simp) (by simp)]
  · rw [ex4SourceMeas_def, Measure.map_apply (measurable_toLp_pair 0) hmT,
      show (fun y : ℝ ↦ WithLp.toLp 2 ![(0 : ℝ), y]) ⁻¹' ex4TargetSupport c = ∅ by
        ext y; simp [ex4TargetSupport], measure_empty]
  · rw [ex4TargetMeas_def, Measure.map_apply (measurable_toLp_pair 1) hmS,
      show (fun y : ℝ ↦ WithLp.toLp 2 ![(1 : ℝ), y]) ⁻¹' ex4SourceSupport = ∅ by
        ext y; simp [ex4SourceSupport], measure_empty]

/-- Target support `ex4TargetSupport c` uniquely identifies `c : ℝ`. -/
theorem ex4_target_support_identifies_param (c₁ c₂ : ℝ) :
    ex4TargetSupport c₁ = ex4TargetSupport c₂ ↔ c₁ = c₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hm1 : WithLp.toLp 2 ![(1 : ℝ), c₁ + 1] ∈ ex4TargetSupport c₁ := by
    simp [ex4TargetSupport]; linarith
  have hm2 : WithLp.toLp 2 ![(1 : ℝ), c₂ + 1] ∈ ex4TargetSupport c₂ := by
    simp [ex4TargetSupport]; linarith
  rw [heq] at hm1; rw [← heq] at hm2
  simp [ex4TargetSupport] at hm1 hm2
  linarith [hm1.2, hm2.2]

/-- Any single source point `(0, x₂)` separates positive orientation `ex4PosSep c` from negative
orientation `ex4NegSep c'` for all `c, c' : ℝ`. -/
theorem ex4_source_point_identifies_direction (c c' x₂ : ℝ) :
    ex4PosSep c (WithLp.toLp 2 ![(0 : ℝ), x₂]) = (if 0 ≤ x₂ then 1 else 0) ∧
      ex4NegSep c' (WithLp.toLp 2 ![(0 : ℝ), x₂]) = (if 0 ≤ x₂ then 0 else 1) ∧
      ex4PosSep c (WithLp.toLp 2 ![(0 : ℝ), x₂]) ≠
        ex4NegSep c' (WithLp.toLp 2 ![(0 : ℝ), x₂]) := by
  simp only [ex4PosSep_apply, ex4NegSep_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero]
  split_ifs <;> simp

/-- Aggregated posterior at `Measure.dirac cStar` on the positive branch `ex4PosSep` is point
mass `PMF.pure (ex4PosSep cStar x)`. -/
theorem ex4_aggregate_dirac (cStar : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    aggregateClassifierMeas (Measure.dirac cStar) ex4PosSep measurableSet_ex4PosSep x =
      PMF.pure (ex4PosSep cStar x) := by
  ext y
  rw [aggregateClassifierMeas_apply, Measure.dirac_apply' _ (measurableSet_ex4PosSep x y),
    PMF.pure_apply]
  by_cases hy : y = ex4PosSep cStar x
  · subst hy; simp
  · have hnot : cStar ∉ {c : ℝ | ex4PosSep c x = y} := fun h ↦ hy h.symm
    rw [Set.indicator_of_notMem hnot, ite_eq_right hy]

/-- Aggregated posterior at `Measure.dirac cStar` on the negative branch `ex4NegSep` is point
mass `PMF.pure (ex4NegSep cStar x)` (`sec/Apdx.tex:325-329`). -/
theorem ex4_aggregate_dirac_neg (cStar : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    aggregateClassifierMeas (Measure.dirac cStar) ex4NegSep measurableSet_ex4NegSep x =
      PMF.pure (ex4NegSep cStar x) := by
  ext y
  rw [aggregateClassifierMeas_apply, Measure.dirac_apply' _ (measurableSet_ex4NegSep x y),
    PMF.pure_apply]
  by_cases hy : y = ex4NegSep cStar x
  · subst hy; simp
  · have hnot : cStar ∉ {c : ℝ | ex4NegSep c x = y} := fun h ↦ hy h.symm
    rw [Set.indicator_of_notMem hnot, ite_eq_right hy]

/-- Optimal sample-wise risk $e^*(p, q^{c^*}, f^{c^*}_p) = 0$ in Example 4. -/
theorem ex4_optimalSampleWiseRisk (cStar : ℝ) :
    measureOptimalSampleWiseRisk (Measure.dirac cStar) ex4PosSep measurableSet_ex4PosSep
      (ex4TargetMeas cStar) = 0 := by
  rw [measureOptimalSampleWiseRisk_def]
  have hsup : ∀ x : EuclideanSpace ℝ (Fin 2),
      Finset.univ.sup' Finset.univ_nonempty (fun y ↦
        (aggregateClassifierMeas (Measure.dirac cStar) ex4PosSep
          measurableSet_ex4PosSep x y).toReal) = 1 := fun x ↦ by
    rw [sup'_fin2_eq_max, ex4_aggregate_dirac]
    rcases Fin.exists_fin_two.mp ⟨ex4PosSep cStar x, rfl⟩ with h | h <;> rw [h] <;> simp
  simp_rw [hsup]
  rw [MeasureTheory.integral_const, smul_eq_mul, probReal_univ, mul_one, sub_self]

/-- Optimal sample-wise risk $e^*(p, q^{c^*}, \bar{f}^{c^*}_p) = 0$ in Example 4. -/
theorem ex4_optimalSampleWiseRisk_neg (cStar : ℝ) :
    measureOptimalSampleWiseRisk (Measure.dirac cStar) ex4NegSep measurableSet_ex4NegSep
      (ex4TargetMeas cStar) = 0 := by
  rw [measureOptimalSampleWiseRisk_def]
  have hsup : ∀ x : EuclideanSpace ℝ (Fin 2),
      Finset.univ.sup' Finset.univ_nonempty (fun y ↦
        (aggregateClassifierMeas (Measure.dirac cStar) ex4NegSep
          measurableSet_ex4NegSep x y).toReal) = 1 := fun x ↦ by
    rw [sup'_fin2_eq_max, ex4_aggregate_dirac_neg]
    rcases Fin.exists_fin_two.mp ⟨ex4NegSep cStar x, rfl⟩ with h | h <;> rw [h] <;> simp
  simp_rw [hsup]
  rw [MeasureTheory.integral_const, smul_eq_mul, probReal_univ, mul_one, sub_self]

/-- PTLU $U(p, q^{c^*}, f^{c^*}_p) = 0$ in Example 4. -/
theorem ex4_ptlu (cStar : ℝ) :
    ptluMeas (Measure.dirac cStar) ex4PosSep measurableSet_ex4PosSep (ex4TargetMeas cStar) =
      0 := by
  rw [ptluMeas_def]
  have h0 : ∀ x : EuclideanSpace ℝ (Fin 2), shannonEntropyBits (aggregateClassifierMeas
      (Measure.dirac cStar) ex4PosSep measurableSet_ex4PosSep x) = 0 := fun x ↦ by
    rw [ex4_aggregate_dirac]
    apply shannonEntropyBits_fin2_eq_zero_of_det
    rcases Fin.exists_fin_two.mp ⟨ex4PosSep cStar x, rfl⟩ with h | h <;> rw [h] <;> simp
  simp_rw [h0]
  exact MeasureTheory.integral_zero _ ℝ

/-- PTLU $U(p, q^{c^*}, \bar{f}^{c^*}_p) = 0$ in Example 4. -/
theorem ex4_ptlu_neg (cStar : ℝ) :
    ptluMeas (Measure.dirac cStar) ex4NegSep measurableSet_ex4NegSep (ex4TargetMeas cStar) =
      0 := by
  rw [ptluMeas_def]
  have h0 : ∀ x : EuclideanSpace ℝ (Fin 2), shannonEntropyBits (aggregateClassifierMeas
      (Measure.dirac cStar) ex4NegSep measurableSet_ex4NegSep x) = 0 := fun x ↦ by
    rw [ex4_aggregate_dirac_neg]
    apply shannonEntropyBits_fin2_eq_zero_of_det
    rcases Fin.exists_fin_two.mp ⟨ex4NegSep cStar x, rfl⟩ with h | h <;> rw [h] <;> simp
  simp_rw [h0]
  exact MeasureTheory.integral_zero _ ℝ

/-- Optimal overall target domain risk $R^*_\infty = 0$ in Example 4 for any joint prior `μ` over
both positive (`true`: $f^c$) and negative (`false`: $\bar{f}^c$) orientation branches of
$\Omega(\pi_{Q,F}) = \{(q^c, f^c), (q^c, \bar{f}^c) : c \in \mathbb{R}\}$ (`sec/4exp.tex:200`,
`sec/Apdx.tex:308-333`). -/
theorem ex4_optimalOverallRisk (μ : Measure (Bool × ℝ)) :
    (∫ p : Bool × ℝ,
      (if p.1 then
        measureOptimalSampleWiseRisk (Measure.dirac p.2) ex4PosSep
          measurableSet_ex4PosSep (ex4TargetMeas p.2)
      else
        measureOptimalSampleWiseRisk (Measure.dirac p.2) ex4NegSep
          measurableSet_ex4NegSep (ex4TargetMeas p.2)) ∂μ) = 0 := by
  have hzero : ∀ p : Bool × ℝ,
      (if p.1 then
        measureOptimalSampleWiseRisk (Measure.dirac p.2) ex4PosSep
          measurableSet_ex4PosSep (ex4TargetMeas p.2)
      else
        measureOptimalSampleWiseRisk (Measure.dirac p.2) ex4NegSep
          measurableSet_ex4NegSep (ex4TargetMeas p.2)) = 0 := fun p ↦ by
    cases p.1 <;> simp [ex4_optimalSampleWiseRisk, ex4_optimalSampleWiseRisk_neg]
  simp_rw [hzero]
  exact MeasureTheory.integral_zero _ ℝ

/-- Infinite Csiszár $f$-divergence between `ex4SourceMeas` and `ex4TargetMeas cStar`. -/
theorem ex4_fDiv (φ : ℝ → ℝ) (cStar : ℝ) :
    InformationTheory.fDiv φ ex4SourceMeas (ex4TargetMeas cStar) = ⊤ := by
  have ⟨h1, _, _, h0⟩ := ex4_supports_full_measure cStar
  exact fDiv_eq_top_of_pos_measure_zero φ (s := ex4SourceSupport)
    (by rw [h1]; exact one_ne_zero) h0

private theorem ex4_source_risk_pos_pos (a b : ℝ) :
    measureTargetRisk ex4SourceMeas (ex4PosSep a) (ex4PosSep b) = 0 := by
  rw [measureTargetRisk_def, Measure.real, ex4SourceMeas_def,
    Measure.map_apply (measurable_toLp_pair 0)
      (measurableSet_ne_fin2 (measurable_ex4PosSep_eval b) (measurable_ex4PosSep_eval a)),
    show (fun y : ℝ ↦ WithLp.toLp 2 ![(0 : ℝ), y]) ⁻¹'
        {x | ex4PosSep b x ≠ ex4PosSep a x} = ∅ by ext y; simp [ex4PosSep_apply],
    measure_empty, ENNReal.toReal_zero]

private theorem ex4_source_risk_neg_pos (a b : ℝ) :
    measureTargetRisk ex4SourceMeas (ex4PosSep a) (ex4NegSep b) = 1 := by
  let _ := isProbabilityMeasure_uniformLineIccMeasure (by norm_num : (-1 : ℝ) < 1)
  rw [measureTargetRisk_def, Measure.real, ex4SourceMeas_def,
    Measure.map_apply (measurable_toLp_pair 0)
      (measurableSet_ne_fin2 (measurable_ex4NegSep_eval b) (measurable_ex4PosSep_eval a)),
    show (fun y : ℝ ↦ WithLp.toLp 2 ![(0 : ℝ), y]) ⁻¹'
        {x | ex4NegSep b x ≠ ex4PosSep a x} = Set.univ by
      ext y; simp [ex4NegSep_apply, ex4PosSep_apply]; split_ifs <;> simp,
    measure_univ, ENNReal.toReal_one]

private theorem ex4_target_risk_pos_pos (c a b : ℝ) :
    measureTargetRisk (ex4TargetMeas c) (ex4PosSep a) (ex4PosSep b) =
      max 0 (min (c + 1) (max a b) - max (c - 1) (min a b)) / 2 := by
  wlog hle : a ≤ b generalizing a b
  · push Not at hle
    rw [measureTargetRisk_comm, this b a hle.le, max_comm a b, min_comm a b]
  rw [max_eq_right hle, min_eq_left hle, measureTargetRisk_def, Measure.real, ex4TargetMeas_def,
    Measure.map_apply (measurable_toLp_pair 1)
      (measurableSet_ne_fin2 (measurable_ex4PosSep_eval b) (measurable_ex4PosSep_eval a)),
    show (fun y : ℝ ↦ WithLp.toLp 2 ![(1 : ℝ), y]) ⁻¹'
        {x | ex4PosSep b x ≠ ex4PosSep a x} =
        {y : ℝ | realThresholdSepFin b y ≠ realThresholdSepFin a y} by
      ext y; simp [ex4PosSep_apply, realThresholdSepFin_apply],
    ← Measure.real, uniformLineIccMeasure_real_threshold_diff (by linarith) hle]
  ring

private theorem ex4_target_risk_neg_pos (c a b : ℝ) :
    measureTargetRisk (ex4TargetMeas c) (ex4PosSep b) (ex4NegSep a) =
      1 - measureTargetRisk (ex4TargetMeas c) (ex4PosSep b) (ex4PosSep a) := by
  have hcomp : {x : EuclideanSpace ℝ (Fin 2) | ex4NegSep a x ≠ ex4PosSep b x} =
      {x : EuclideanSpace ℝ (Fin 2) | ex4PosSep a x ≠ ex4PosSep b x}ᶜ := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, ex4NegSep_apply, ex4PosSep_apply]
    split_ifs <;> simp
  rw [measureTargetRisk_def, measureTargetRisk_def, hcomp,
    measureReal_compl (measurableSet_ne_fin2 (measurable_ex4PosSep_eval a)
      (measurable_ex4PosSep_eval b)), probReal_univ]

/-- In Example 4, $d_{\mathcal{H}\Delta\mathcal{H}}(p \Vert q^{c^*}) = 1$ for every $c^*$. -/
theorem ex4_hDeltaHDiv (cStar : ℝ) :
    measureHDeltaHDiv ex4SourceMeas (ex4TargetMeas cStar) ex4HypClass = 1 := by
  rw [measureHDeltaHDiv_def, hDeltaHDiv_def]
  apply sSup_eq_of_mem_of_le
  · refine ⟨ex4PosSep (cStar - 1), ⟨cStar - 1, Or.inl rfl⟩,
      ex4PosSep (cStar + 1), ⟨cStar + 1, Or.inl rfl⟩, ?_⟩
    rw [ex4_source_risk_pos_pos, ex4_target_risk_pos_pos,
      max_eq_right (by linarith : cStar - 1 ≤ cStar + 1),
      min_eq_left (by linarith : cStar - 1 ≤ cStar + 1), min_self, max_self,
      max_eq_right (by norm_num : (0 : ℝ) ≤ cStar + 1 - (cStar - 1))]
    norm_num
  · rintro v ⟨h, -, h', -, rfl⟩
    rw [abs_le]
    have hs0 := measureTargetRisk_nonneg ex4SourceMeas h h'
    have hs1 := measureTargetRisk_le_one ex4SourceMeas h h'
    have ht0 := measureTargetRisk_nonneg (ex4TargetMeas cStar) h h'
    have ht1 := measureTargetRisk_le_one (ex4TargetMeas cStar) h h'
    constructor <;> linarith

/-- In Example 4, $d_{\mathcal{Y}}(p \Vert q^{c^*}) = 1/2$ for ground truth $f^{c^*}$. -/
theorem ex4_yDiscrepancy (cStar : ℝ) :
    measureYDiscrepancy ex4SourceMeas (ex4TargetMeas cStar) ex4HypClass (ex4PosSep cStar) =
      1 / 2 := by
  rw [measureYDiscrepancy_def, yDiscrepancy_def]
  apply sSup_eq_of_mem_of_le
  · refine ⟨ex4PosSep (cStar + 1), ⟨cStar + 1, Or.inl rfl⟩, ?_⟩
    rw [ex4_source_risk_pos_pos, ex4_target_risk_pos_pos,
      max_eq_left (by linarith : cStar ≤ cStar + 1),
      min_eq_right (by linarith : cStar ≤ cStar + 1),
      min_self, max_eq_right (by linarith : cStar - 1 ≤ cStar),
      max_eq_right (by norm_num : (0 : ℝ) ≤ cStar + 1 - cStar)]
    norm_num
  · have hbound : ∀ a : ℝ,
        measureTargetRisk (ex4TargetMeas cStar) (ex4PosSep a) (ex4PosSep cStar) ≤ 1 / 2 :=
      fun a ↦ by
        rw [ex4_target_risk_pos_pos]
        rcases le_total a cStar with hac | hca
        · rw [max_eq_right hac, min_eq_left hac, min_eq_right (by linarith : cStar ≤ cStar + 1)]
          have hlo : cStar - 1 ≤ max (cStar - 1) a := le_max_left _ _
          rcases le_total (cStar - max (cStar - 1) a) 0 with h | h
          · rw [max_eq_left h]; norm_num
          · rw [max_eq_right h]; linarith
        · rw [max_eq_left hca, min_eq_right hca, max_eq_right (by linarith : cStar - 1 ≤ cStar)]
          have hhi : min (cStar + 1) a ≤ cStar + 1 := min_le_left _ _
          rcases le_total (min (cStar + 1) a - cStar) 0 with h | h
          · rw [max_eq_left h]; norm_num
          · rw [max_eq_right h]; linarith
    rintro v ⟨h, ⟨a, rfl | rfl⟩, rfl⟩
    · rw [ex4_source_risk_pos_pos, zero_sub, abs_neg,
        abs_of_nonneg (measureTargetRisk_nonneg _ _ _)]
      exact hbound a
    · rw [measureTargetRisk_comm ex4SourceMeas, ex4_source_risk_neg_pos,
        measureTargetRisk_comm (ex4TargetMeas cStar), ex4_target_risk_neg_pos,
        show (1 : ℝ) - (1 - measureTargetRisk (ex4TargetMeas cStar) (ex4PosSep cStar)
          (ex4PosSep a)) = measureTargetRisk (ex4TargetMeas cStar) (ex4PosSep cStar)
          (ex4PosSep a) by ring,
        abs_of_nonneg (measureTargetRisk_nonneg _ _ _), measureTargetRisk_comm]
      exact hbound a

/-- In Example 4, $(p, q^{c^*}, f^{c^*})$ has no finite marginal transfer exponent $\gamma > 0$.
-/
theorem ex4_not_hasMarginalTransferExponent (cStar γ : ℝ) :
    ¬ MeasureHasMarginalTransferExponent ex4SourceMeas (ex4TargetMeas cStar)
      ex4HypClass (ex4PosSep cStar) γ := by
  refine not_measureHasMarginalTransferExponent_of_zero_source_pos_target _ _ ex4HypClass _ _
    ⟨cStar + 1, Or.inl rfl⟩ (ex4_source_risk_pos_pos (cStar + 1) cStar) ?_ γ
  rw [ex4_target_risk_pos_pos, max_eq_left (by linarith : cStar ≤ cStar + 1),
    min_eq_right (by linarith : cStar ≤ cStar + 1), min_self,
    max_eq_right (by linarith : cStar - 1 ≤ cStar),
    max_eq_right (by norm_num : (0 : ℝ) ≤ cStar + 1 - cStar)]
  norm_num

private theorem ex4_targetRisk_neg_neg (μ : Measure (EuclideanSpace ℝ (Fin 2))) (a b : ℝ) :
    measureTargetRisk μ (ex4NegSep a) (ex4NegSep b) =
      measureTargetRisk μ (ex4PosSep a) (ex4PosSep b) := by
  have heq : {x : EuclideanSpace ℝ (Fin 2) | ex4NegSep b x ≠ ex4NegSep a x} =
      {x : EuclideanSpace ℝ (Fin 2) | ex4PosSep b x ≠ ex4PosSep a x} := by
    ext x; simp only [Set.mem_ofPred_eq, ex4NegSep_apply, ex4PosSep_apply]
    split_ifs <;> simp
  simp only [measureTargetRisk_def, heq]

private theorem ex4_targetRisk_pos_neg (μ : Measure (EuclideanSpace ℝ (Fin 2))) (a b : ℝ) :
    measureTargetRisk μ (ex4NegSep a) (ex4PosSep b) =
      measureTargetRisk μ (ex4PosSep a) (ex4NegSep b) := by
  have heq : {x : EuclideanSpace ℝ (Fin 2) | ex4PosSep b x ≠ ex4NegSep a x} =
      {x : EuclideanSpace ℝ (Fin 2) | ex4NegSep b x ≠ ex4PosSep a x} := by
    ext x; simp only [Set.mem_ofPred_eq, ex4NegSep_apply, ex4PosSep_apply]
    split_ifs <;> simp
  simp only [measureTargetRisk_def, heq]

/-- In Example 4, $d_{\mathcal{Y}}(p \Vert q^{c^*}) = 1/2$ for ground truth $\bar{f}^{c^*}$. -/
theorem ex4_yDiscrepancy_neg (cStar : ℝ) :
    measureYDiscrepancy ex4SourceMeas (ex4TargetMeas cStar) ex4HypClass (ex4NegSep cStar) =
      1 / 2 := by
  rw [← ex4_yDiscrepancy cStar, measureYDiscrepancy_def, measureYDiscrepancy_def,
    yDiscrepancy_def, yDiscrepancy_def]
  congr 1; ext v
  constructor
  · rintro ⟨h, ⟨a, rfl | rfl⟩, rfl⟩
    · exact ⟨ex4NegSep a, ⟨a, Or.inr rfl⟩, by
        rw [ex4_targetRisk_pos_neg ex4SourceMeas,
          ex4_targetRisk_pos_neg (ex4TargetMeas cStar)]⟩
    · exact ⟨ex4PosSep a, ⟨a, Or.inl rfl⟩, by
        rw [ex4_targetRisk_neg_neg, ex4_targetRisk_neg_neg]⟩
  · rintro ⟨h, ⟨a, rfl | rfl⟩, rfl⟩
    · exact ⟨ex4NegSep a, ⟨a, Or.inr rfl⟩, by
        rw [ex4_targetRisk_neg_neg, ex4_targetRisk_neg_neg]⟩
    · exact ⟨ex4PosSep a, ⟨a, Or.inl rfl⟩, by
        rw [← ex4_targetRisk_pos_neg ex4SourceMeas,
          ← ex4_targetRisk_pos_neg (ex4TargetMeas cStar)]⟩

/-- In Example 4, $(p, q^{c^*}, \bar{f}^{c^*})$ has no finite marginal transfer exponent
$\gamma > 0$. -/
theorem ex4_not_hasMarginalTransferExponent_neg (cStar γ : ℝ) :
    ¬ MeasureHasMarginalTransferExponent ex4SourceMeas (ex4TargetMeas cStar)
      ex4HypClass (ex4NegSep cStar) γ := by
  refine not_measureHasMarginalTransferExponent_of_zero_source_pos_target _ _ ex4HypClass _ _
    ⟨cStar + 1, Or.inr rfl⟩ ?_ ?_ γ
  · rw [ex4_targetRisk_neg_neg]; exact ex4_source_risk_pos_pos (cStar + 1) cStar
  · rw [ex4_targetRisk_neg_neg, ex4_target_risk_pos_pos,
      max_eq_left (by linarith : cStar ≤ cStar + 1),
      min_eq_right (by linarith : cStar ≤ cStar + 1), min_self,
      max_eq_right (by linarith : cStar - 1 ≤ cStar),
      max_eq_right (by norm_num : (0 : ℝ) ≤ cStar + 1 - cStar)]
    norm_num

end Papers.arxiv_2507_06552

end
