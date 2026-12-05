module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës, "Information Theory for
   Expectation Measures", arXiv:2501.17554 (v1), https://arxiv.org/abs/2501.17554. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17554.InfoDivergence
public import PaperLib.InformationTheory.Entropy.Shannon
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Empirical Measures, Kraft's Inequality, Measure Entropy, and Single-Text Coding

Formalizes Section 3 intro and Section 3.1 ("Coding a single text") of Peter Harremoës,
*Information Theory for Expectation Measures* (`arXiv:2501.17554v1`), together with sharp
repairs and finite-alphabet counterexamples for the single-text coding identity and
the literal real-valued / zero-entropy formulations in Section 3.2.
-/

public section

open MeasureTheory InformationTheory Real Set Filter Function
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_17554

/-! ### 1. Empirical measures, Kraft's inequality, and coding measures -/

section EmpiricalAndKraft

variable {α : Type*}

/-- An empirical measure is an integer-valued measure (Section 3.1). -/
abbrev IsEmpiricalMeasure [MeasurableSpace α] (μ : Measure α) : Prop := μ.IsIntegerValued
theorem isEmpiricalMeasure_def [MeasurableSpace α] (μ : Measure α) :
    IsEmpiricalMeasure μ ↔ μ.IsIntegerValued := Iff.rfl

theorem isEmpiricalMeasure_iff [MeasurableSpace α] (μ : Measure α) :
    IsEmpiricalMeasure μ ↔ ∀ A : Set α, MeasurableSet A → (∃ n : ℕ, μ A = n) ∨ μ A = ∞ :=
  Measure.isIntegerValued_iff

theorem isEmpiricalMeasure_zero [MeasurableSpace α] : IsEmpiricalMeasure (0 : Measure α) :=
  Measure.isIntegerValued_zero

theorem isEmpiricalMeasure_dirac [MeasurableSpace α] (a : α) :
    IsEmpiricalMeasure (Measure.dirac a) := Measure.isIntegerValued_dirac a

theorem isEmpiricalMeasure_sum {ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : ι → Measure α} (hμ : ∀ i ∈ s, IsEmpiricalMeasure (μ i)) :
    IsEmpiricalMeasure (∑ i ∈ s, μ i) := Finset.isIntegerValued_sum s hμ

/-- Real-valued Kraft's inequality on a finite alphabet: `∑ a, exp (-ℓ a) ≤ 1`. -/
def SatisfiesKraft [Fintype α] (ℓ : α → ℝ) : Prop := ∑ a : α, Real.exp (-ℓ a) ≤ 1
theorem satisfiesKraft_def [Fintype α] (ℓ : α → ℝ) :
    SatisfiesKraft ℓ ↔ ∑ a : α, Real.exp (-ℓ a) ≤ 1 := Iff.rfl

/-- Every real-valued function satisfying Kraft's inequality is pointwise nonnegative. -/
theorem nonneg_of_satisfiesKraft [Fintype α] {ℓ : α → ℝ} (hℓ : SatisfiesKraft ℓ) (a : α) :
    0 ≤ ℓ a := by
  have hle : Real.exp (-ℓ a) ≤ 1 :=
    (Finset.single_le_sum (fun b _ ↦ (Real.exp_pos (-ℓ b)).le) (Finset.mem_univ a)).trans hℓ
  rw [← Real.exp_zero, Real.exp_le_exp] at hle; linarith

/-- The set of real-valued length functions satisfying Kraft's inequality is closed. -/
theorem closed_satisfiesKraft [Fintype α] : IsClosed {ℓ : α → ℝ | SatisfiesKraft ℓ} :=
  isClosed_Iic.preimage
    (continuous_finsetSum _ fun a _ ↦ Real.continuous_exp.comp (continuous_apply a).neg)

/-- The set of real-valued length functions satisfying Kraft's inequality is convex. -/
theorem convex_satisfiesKraft [Fintype α] : Convex ℝ {ℓ : α → ℝ | SatisfiesKraft ℓ} := by
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, satisfiesKraft_def] at hℓ₁ hℓ₂ ⊢
  calc ∑ x : α, Real.exp (-((a • ℓ₁ + b • ℓ₂) x))
      = ∑ x : α, Real.exp (a * (-ℓ₁ x) + b * (-ℓ₂ x)) := Finset.sum_congr rfl fun x _ ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring_nf
    _ ≤ ∑ x : α, (a * Real.exp (-ℓ₁ x) + b * Real.exp (-ℓ₂ x)) := Finset.sum_le_sum fun x _ ↦ by
        simpa [smul_eq_mul] using
          convexOn_exp.2 (Set.mem_univ (-ℓ₁ x)) (Set.mem_univ (-ℓ₂ x)) ha hb hab
    _ = a * ∑ x : α, Real.exp (-ℓ₁ x) + b * ∑ x : α, Real.exp (-ℓ₂ x) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 1 := by nlinarith

/-- Extended Kraft's inequality for `ℓ : α → ℝ≥0∞` on a finite alphabet (Section 3.1). -/
def SatisfiesKraftExt [Fintype α] (ℓ : α → ℝ≥0∞) : Prop :=
  ∑ a : α, (ENNReal.expNeg (ℓ a) : ℝ≥0∞) ≤ 1
theorem satisfiesKraftExt_def [Fintype α] (ℓ : α → ℝ≥0∞) :
    SatisfiesKraftExt ℓ ↔ ∑ a : α, (ENNReal.expNeg (ℓ a) : ℝ≥0∞) ≤ 1 := Iff.rfl

private lemma expNeg_ofReal_eq {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [show ENNReal.ofReal x = (Real.toNNReal x : ℝ≥0∞) from rfl,
    ENNReal.expNeg_coe, Real.coe_toNNReal x hx]; rfl

/-- Real-valued Kraft length functions embed into extended Kraft length functions. -/
theorem satisfiesKraftExt_of_real [Fintype α] {ℓ : α → ℝ} (hℓ : SatisfiesKraft ℓ) :
    SatisfiesKraftExt (fun a ↦ ENNReal.ofReal (ℓ a)) := by
  rw [satisfiesKraftExt_def]
  calc ∑ a : α, (ENNReal.expNeg (ENNReal.ofReal (ℓ a)) : ℝ≥0∞)
      = ENNReal.ofReal (∑ a : α, Real.exp (-ℓ a)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ (Real.exp_pos _).le]
        exact Finset.sum_congr rfl fun a _ ↦ expNeg_ofReal_eq (nonneg_of_satisfiesKraft hℓ a)
    _ ≤ 1 := (ENNReal.ofReal_le_ofReal hℓ).trans_eq ENNReal.ofReal_one

theorem satisfiesKraftExt_mono [Fintype α] {ℓ₁ ℓ₂ : α → ℝ≥0∞}
    (hle : ℓ₁ ≤ ℓ₂) (h₁ : SatisfiesKraftExt ℓ₁) : SatisfiesKraftExt ℓ₂ :=
  (Finset.sum_le_sum fun a _ ↦ ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg (hle a))).trans h₁

/-- The set of extended Kraft length functions is closed in `α → ℝ≥0∞`. -/
theorem closed_satisfiesKraftExt [Fintype α] : IsClosed {ℓ : α → ℝ≥0∞ | SatisfiesKraftExt ℓ} :=
  isClosed_Iic.preimage (continuous_finsetSum _ fun a _ ↦
    ENNReal.continuous_coe.comp (ENNReal.continuous_expNeg.comp (continuous_apply a)))

/-- The set of extended Kraft length functions is compact in `α → ℝ≥0∞`. -/
theorem compact_satisfiesKraftExt [Fintype α] :
    IsCompact {ℓ : α → ℝ≥0∞ | SatisfiesKraftExt ℓ} := closed_satisfiesKraftExt.isCompact

/-- A measure `Q` is a coding measure if its total mass is at most `1` (`‖Q‖ ≤ 1`). -/
def IsCodingMeasure [MeasurableSpace α] (Q : Measure α) : Prop := Q Set.univ ≤ 1
theorem isCodingMeasure_def [MeasurableSpace α] (Q : Measure α) :
    IsCodingMeasure Q ↔ Q Set.univ ≤ 1 := Iff.rfl

theorem IsCodingMeasure.isFiniteMeasure [MeasurableSpace α] {Q : Measure α}
    (hQ : IsCodingMeasure Q) : IsFiniteMeasure Q :=
  ⟨lt_of_le_of_lt ((isCodingMeasure_def Q).mp hQ) ENNReal.one_lt_top⟩

theorem isCodingMeasure_iff_sum_le_one [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (Q : Measure α) : IsCodingMeasure Q ↔ ∑ a : α, Q {a} ≤ 1 := by
  rw [isCodingMeasure_def, ← Finset.coe_univ, ← sum_measure_singleton]

/-- Coding measure `Q = ∑ a, exp (-ℓ a) • δ_a` associated to an extended length function `ℓ`. -/
noncomputable def codingMeasureOfKraft [Fintype α] [MeasurableSpace α] (ℓ : α → ℝ≥0∞) :
    Measure α := ∑ a : α, (ENNReal.expNeg (ℓ a) : ℝ≥0∞) • Measure.dirac a
theorem codingMeasureOfKraft_def [Fintype α] [MeasurableSpace α] (ℓ : α → ℝ≥0∞) :
    codingMeasureOfKraft ℓ = ∑ a : α, (ENNReal.expNeg (ℓ a) : ℝ≥0∞) • Measure.dirac a := by
  rw [codingMeasureOfKraft]

@[simp]
theorem codingMeasureOfKraft_apply [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ℓ : α → ℝ≥0∞) (a : α) : codingMeasureOfKraft ℓ {a} = (ENNReal.expNeg (ℓ a) : ℝ≥0∞) := by
  classical
  rw [codingMeasureOfKraft_def, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single a
    (fun b _ hba ↦ by simp [Measure.dirac_apply' _ (measurableSet_singleton a), Ne.symm hba])
    (fun ha ↦ absurd (Finset.mem_univ a) ha)]
  simp

theorem codingMeasureOfKraft_univ [Fintype α] [MeasurableSpace α] (ℓ : α → ℝ≥0∞) :
    codingMeasureOfKraft ℓ Set.univ = ∑ a : α, (ENNReal.expNeg (ℓ a) : ℝ≥0∞) := by
  rw [codingMeasureOfKraft_def, FunLike.coe_sum, Finset.sum_apply]; simp

theorem isCodingMeasure_codingMeasureOfKraft [Fintype α] [MeasurableSpace α] {ℓ : α → ℝ≥0∞}
    (hℓ : SatisfiesKraftExt ℓ) : IsCodingMeasure (codingMeasureOfKraft ℓ) := by
  rw [isCodingMeasure_def, codingMeasureOfKraft_univ]; exact (satisfiesKraftExt_def ℓ).mp hℓ

theorem satisfiesKraftExt_neg_log_of_isCodingMeasure [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Q : Measure α} (hQ : IsCodingMeasure Q) :
    SatisfiesKraftExt (fun a ↦ (-ENNReal.log (Q {a})).toENNReal) := by
  have hfinQ := hQ.isFiniteMeasure
  rw [satisfiesKraftExt_def]
  have hterm : ∀ a : α, (ENNReal.expNeg ((-ENNReal.log (Q {a})).toENNReal) : ℝ≥0∞) = Q {a} :=
    fun a ↦ by
      by_cases hq0 : Q {a} = 0; · simp [hq0]
      have hqp : 0 < Q.real {a} := ENNReal.toReal_pos hq0 (measure_ne_top Q _)
      have hq1 : Q.real {a} ≤ 1 := (ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (Set.subset_univ _)).trans hQ)).trans_eq ENNReal.toReal_one
      rw [← ofReal_measureReal (measure_ne_top Q _), ENNReal.log_ofReal_of_pos hqp,
        ← EReal.coe_neg, EReal.real_coe_toENNReal,
        expNeg_ofReal_eq (neg_nonneg.mpr (Real.log_nonpos hqp.le hq1)), neg_neg, Real.exp_log hqp]
  simp_rw [hterm]; exact (isCodingMeasure_iff_sum_le_one Q).mp hQ

end EmpiricalAndKraft

/-! ### 2. Entropy of a measure (Definition 4) and concavity -/

section MeasureEntropy

variable {α : Type*} [MeasurableSpace α]

/-- Extended entropy of a measure `μ` (Definition 4): `H(μ) = μ(A) * H(μ / ‖μ‖)`. -/
noncomputable def measureEntropy (μ : Measure α) : ℝ≥0∞ :=
  (μ Set.univ) * InformationTheory.shannonEntropy ((μ Set.univ)⁻¹ • μ)
theorem measureEntropy_def (μ : Measure α) :
    measureEntropy μ = (μ Set.univ) * InformationTheory.shannonEntropy ((μ Set.univ)⁻¹ • μ) := by
  rw [measureEntropy]

@[simp]
theorem measureEntropy_zero : measureEntropy (0 : Measure α) = 0 := by simp [measureEntropy_def]

/-- Real-valued entropy of a measure `μ` on a finite space (Definition 4). -/
noncomputable def measureEntropyReal [Fintype α] (μ : Measure α) : ℝ :=
  (μ.real Set.univ) * InformationTheory.shannonEntropyReal ((μ Set.univ)⁻¹ • μ)
theorem measureEntropyReal_def [Fintype α] (μ : Measure α) :
    measureEntropyReal μ =
      (μ.real Set.univ) * InformationTheory.shannonEntropyReal ((μ Set.univ)⁻¹ • μ) := by
  rw [measureEntropyReal]

@[simp]
theorem measureEntropyReal_zero [Fintype α] : measureEntropyReal (0 : Measure α) = 0 := by
  simp [measureEntropyReal_def]

/-- Normalization `(μ Set.univ)⁻¹ • μ` of a nonzero finite measure is a probability measure. -/
theorem isProbabilityMeasure_normalize (μ : Measure α) [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (Measure.measure_univ_eq_zero.not.mpr hμ) (measure_ne_top μ _)⟩

theorem measureEntropyReal_nonneg [Fintype α] (μ : Measure α) [IsFiniteMeasure μ] :
    0 ≤ measureEntropyReal μ := by
  rcases eq_or_ne μ 0 with rfl | hμ; · simp
  have hpm := isProbabilityMeasure_normalize μ hμ; rw [measureEntropyReal_def]
  exact mul_nonneg measureReal_nonneg (InformationTheory.shannonEntropyReal_nonneg _)

theorem measureEntropy_eq_ofReal_measureEntropyReal [Fintype α] (μ : Measure α)
    [IsFiniteMeasure μ] : measureEntropy μ = ENNReal.ofReal (measureEntropyReal μ) := by
  rcases eq_or_ne μ 0 with rfl | hμ; · simp
  have hpm := isProbabilityMeasure_normalize μ hμ
  rw [measureEntropy_def, measureEntropyReal_def,
    InformationTheory.shannonEntropy_eq_ofReal_shannonEntropyReal,
    ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]

theorem toReal_measureEntropy [Fintype α] (μ : Measure α) [IsFiniteMeasure μ] :
    (measureEntropy μ).toReal = measureEntropyReal μ := by
  rw [measureEntropy_eq_ofReal_measureEntropyReal,
    ENNReal.toReal_ofReal (measureEntropyReal_nonneg μ)]

theorem measureEntropy_ne_top [Finite α] (μ : Measure α) [IsFiniteMeasure μ] :
    measureEntropy μ ≠ ⊤ := by
  let _ := Fintype.ofFinite α
  rw [measureEntropy_eq_ofReal_measureEntropyReal]; exact ENNReal.ofReal_ne_top

private lemma inv_smul_smul_eq {c : ℝ≥0} (hc : c ≠ 0) (μ : Measure α) :
    (((c • μ) Set.univ)⁻¹ • (c • μ)) = (μ Set.univ)⁻¹ • μ := by
  rw [Measure.coe_nnreal_smul_apply, ENNReal.mul_inv (Or.inl (ENNReal.coe_ne_zero.mpr hc))
      (Or.inl ENNReal.coe_ne_top), ← Measure.coe_nnreal_smul, smul_smul, mul_right_comm,
    ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top, one_mul]

theorem measureEntropyReal_smul [Fintype α] (c : ℝ≥0) (μ : Measure α) :
    measureEntropyReal (c • μ) = (c : ℝ) * measureEntropyReal μ := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  rw [measureEntropyReal_def, measureEntropyReal_def, inv_smul_smul_eq hc μ,
    measureReal_nnreal_smul_apply, mul_assoc]

theorem measureEntropy_smul (c : ℝ≥0) (μ : Measure α) :
    measureEntropy (c • μ) = (c : ℝ≥0∞) * measureEntropy μ := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  rw [measureEntropy_def, measureEntropy_def, inv_smul_smul_eq hc μ,
    Measure.coe_nnreal_smul_apply, mul_assoc]

private lemma normalize_measureReal_singleton (μ : Measure α) (a : α) :
    ((μ Set.univ)⁻¹ • μ).real {a} = μ.real {a} / μ.real Set.univ := by
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv, div_eq_inv_mul]; rfl

theorem measureEntropyReal_eq_sum_negMulLog [Fintype α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] :
    measureEntropyReal μ =
      ∑ a : α, Real.negMulLog (μ.real {a}) - Real.negMulLog (μ.real Set.univ) := by
  rcases eq_or_ne μ 0 with rfl | hμ; · simp
  have hM_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_eq_zero.not.mpr hμ) (measure_ne_top μ _)
  refine eq_sub_iff_add_eq'.mpr (Eq.symm ?_)
  simp_rw [fun a ↦ show Real.negMulLog (μ.real {a}) =
      (μ.real {a} / μ.real Set.univ) * Real.negMulLog (μ.real Set.univ) +
        μ.real Set.univ * Real.negMulLog (((μ Set.univ)⁻¹ • μ).real {a}) by
    rw [normalize_measureReal_singleton]
    conv_lhs => rw [← mul_div_cancel₀ (μ.real {a}) hM_pos.ne']
    exact Real.negMulLog_mul (μ.real Set.univ) (μ.real {a} / μ.real Set.univ),
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    sum_measureReal_singleton Finset.univ, Finset.coe_univ, div_self hM_pos.ne', one_mul,
    ← Finset.mul_sum, ← InformationTheory.shannonEntropyReal_def, ← measureEntropyReal_def]

theorem measureEntropyReal_eq_sum_log [Fintype α] (μ : Measure α) [IsFiniteMeasure μ] :
    measureEntropyReal μ = ∑ a : α,
      if μ.real {a} = 0 then 0 else μ.real {a} * Real.log (μ.real Set.univ / μ.real {a}) := by
  rcases eq_or_ne μ 0 with rfl | hμ; · simp
  have hM_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_eq_zero.not.mpr hμ) (measure_ne_top μ _)
  rw [measureEntropyReal_def, InformationTheory.shannonEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [normalize_measureReal_singleton μ a]
  by_cases ha : μ.real {a} = 0; · simp [ha]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, Real.negMulLog_def]; dsimp only
  rw [← inv_div (μ.real Set.univ) (μ.real {a}), Real.log_inv]; field_simp [hM_pos.ne']

theorem measureEntropyReal_le_mul_log_card [Fintype α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] :
    measureEntropyReal μ ≤ μ.real Set.univ * Real.log (Fintype.card α) := by
  rcases eq_or_ne μ 0 with rfl | hμ; · simp
  have hpm := isProbabilityMeasure_normalize μ hμ; rw [measureEntropyReal_def]
  exact mul_le_mul_of_nonneg_left (InformationTheory.shannonEntropyReal_le_log_card _)
    measureReal_nonneg

@[simp]
theorem measureEntropyReal_dirac [Fintype α] [MeasurableSingletonClass α] (a : α) :
    measureEntropyReal (Measure.dirac a) = 0 := by rw [measureEntropyReal_def]; simp

private lemma measureEntropyReal_mix_core [Fintype α] [MeasurableSingletonClass α]
    (μ₁ μ₂ : Measure α) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h₁ : μ₁ ≠ 0) (h₂ : μ₂ ≠ 0) {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    (a : ℝ) * measureEntropyReal μ₁ + (b : ℝ) * measureEntropyReal μ₂ ≤
      measureEntropyReal (a • μ₁ + b • μ₂) ∧
      ((a : ℝ) * measureEntropyReal μ₁ + (b : ℝ) * measureEntropyReal μ₂ =
          measureEntropyReal (a • μ₁ + b • μ₂) ↔
        (μ₁ Set.univ)⁻¹ • μ₁ = (μ₂ Set.univ)⁻¹ • μ₂) := by
  let m₁ := (μ₁ Set.univ).toNNReal; let m₂ := (μ₂ Set.univ).toNNReal
  let lam₁ := (a * m₁) / (a * m₁ + b * m₂); let lam₂ := (b * m₂) / (a * m₁ + b * m₂)
  have hm₁ : 0 < m₁ := ENNReal.toNNReal_pos_iff.mpr
    ⟨pos_iff_ne_zero.mpr (Measure.measure_univ_eq_zero.not.mpr h₁), measure_lt_top _ _⟩
  have hm₂ : 0 < m₂ := ENNReal.toNNReal_pos_iff.mpr
    ⟨pos_iff_ne_zero.mpr (Measure.measure_univ_eq_zero.not.mpr h₂), measure_lt_top _ _⟩
  have hden : 0 < a * m₁ + b * m₂ := add_pos (mul_pos ha hm₁) (mul_pos hb hm₂)
  have hlam : lam₁ + lam₂ = 1 := by dsimp [lam₁, lam₂]; rw [← add_div, div_self hden.ne']
  have hc₁ : (m₁ : ℝ≥0∞) = μ₁ Set.univ := ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hc₂ : (m₂ : ℝ≥0∞) = μ₂ Set.univ := ENNReal.coe_toNNReal (measure_ne_top _ _)
  have huniv : (a • μ₁ + b • μ₂) Set.univ = ((a * m₁ + b * m₂ : ℝ≥0) : ℝ≥0∞) := by
    rw [add_apply, Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply, ← hc₁, ← hc₂]
    push_cast; rfl
  have hcoeff : ∀ w m : ℝ≥0, m ≠ 0 → ((a * m₁ + b * m₂ : ℝ≥0) : ℝ≥0∞)⁻¹ * (w : ℝ≥0∞) =
      ((w * m / (a * m₁ + b * m₂) : ℝ≥0) : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹ := fun w m hm ↦ by
    rw [← ENNReal.coe_inv hden.ne', ← ENNReal.coe_inv hm, ← ENNReal.coe_mul, ← ENNReal.coe_mul]
    congr 1; field_simp [hden.ne', hm]
  have hpm₁ := isProbabilityMeasure_normalize μ₁ h₁
  have hpm₂ := isProbabilityMeasure_normalize μ₂ h₂
  let p₁ := ((μ₁ Set.univ)⁻¹ • μ₁).toPMF; let p₂ := ((μ₂ Set.univ)⁻¹ • μ₂).toPMF
  have hmix :
      ((a • μ₁ + b • μ₂) Set.univ)⁻¹ • (a • μ₁ + b • μ₂) = (p₁.mix hlam p₂).toMeasure := by
    rw [huniv, smul_add, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, smul_smul,
      smul_smul, hcoeff a m₁ hm₁.ne', hcoeff b m₂ hm₂.ne', hc₁, hc₂,
      ← smul_smul, ← smul_smul, Measure.coe_nnreal_smul, Measure.coe_nnreal_smul,
      PMF.toMeasure_mix, Measure.toPMF_toMeasure, Measure.toPMF_toMeasure]
  have hden_r : 0 < (a : ℝ) * m₁ + (b : ℝ) * m₂ := by exact_mod_cast hden
  have hl : ∀ (w m : ℝ≥0), ((a : ℝ) * m₁ + (b : ℝ) * m₂) *
      ((w * m / (a * m₁ + b * m₂) : ℝ≥0) : ℝ) = (w : ℝ) * m := fun _ _ ↦ by
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul]; field_simp [hden_r.ne']
  have hp : ∀ (μ : Measure α) [IsProbabilityMeasure μ],
      shannonEntropyReal μ = pmfShannonEntropyReal μ.toPMF := fun μ _ ↦ by
    rw [← InformationTheory.shannonEntropyReal_toMeasure, Measure.toPMF_toMeasure]
  rw [show measureEntropyReal (a • μ₁ + b • μ₂) =
      ((a : ℝ) * m₁ + (b : ℝ) * m₂) * pmfShannonEntropyReal (p₁.mix hlam p₂) by
    rw [measureEntropyReal_def, show (a • μ₁ + b • μ₂).real Set.univ = (a : ℝ) * m₁ + (b : ℝ) * m₂
        by rw [Measure.real, huniv, ENNReal.coe_toReal]; push_cast; rfl,
      hmix, InformationTheory.shannonEntropyReal_toMeasure],
    show (a : ℝ) * measureEntropyReal μ₁ + (b : ℝ) * measureEntropyReal μ₂ =
      ((a : ℝ) * m₁ + (b : ℝ) * m₂) *
        ((lam₁ : ℝ) * pmfShannonEntropyReal p₁ + (lam₂ : ℝ) * pmfShannonEntropyReal p₂) by
    rw [measureEntropyReal_def, measureEntropyReal_def,
      show μ₁.real Set.univ = m₁ by rw [Measure.real, ← hc₁, ENNReal.coe_toReal],
      show μ₂.real Set.univ = m₂ by rw [Measure.real, ← hc₂, ENNReal.coe_toReal],
      hp ((μ₁ Set.univ)⁻¹ • μ₁), hp ((μ₂ Set.univ)⁻¹ • μ₂)]
    dsimp only [p₁, p₂]
    rw [mul_add, ← mul_assoc _ (lam₁ : ℝ), ← mul_assoc _ (lam₂ : ℝ), hl a m₁, hl b m₂]; ring]
  refine ⟨mul_le_mul_of_nonneg_left
    (InformationTheory.add_mul_pmfShannonEntropyReal_le_mix hlam p₁ p₂) hden_r.le, ?_⟩
  rw [mul_right_inj' hden_r.ne', InformationTheory.add_mul_pmfShannonEntropyReal_eq_mix_iff
    (div_pos (mul_pos ha hm₁) hden) (div_pos (mul_pos hb hm₂) hden) hlam,
    ← PMF.toMeasure_inj, Measure.toPMF_toMeasure, Measure.toPMF_toMeasure]

theorem concavity_measureEntropyReal [Fintype α] [MeasurableSingletonClass α]
    (μ₁ μ₂ : Measure α) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {a b : ℝ≥0} (hab : a + b = 1) :
    (a : ℝ) * measureEntropyReal μ₁ + (b : ℝ) * measureEntropyReal μ₂ ≤
      measureEntropyReal (a • μ₁ + b • μ₂) := by
  rcases eq_or_ne a 0 with rfl | ha0; · rw [zero_add] at hab; subst hab; simp
  rcases eq_or_ne b 0 with rfl | hb0; · rw [add_zero] at hab; subst hab; simp
  rcases eq_or_ne μ₁ 0 with rfl | h₁; · simp [measureEntropyReal_smul]
  rcases eq_or_ne μ₂ 0 with rfl | h₂; · simp [measureEntropyReal_smul]
  exact (measureEntropyReal_mix_core μ₁ μ₂ h₁ h₂
    (pos_iff_ne_zero.mpr ha0) (pos_iff_ne_zero.mpr hb0)).1

/-- Equality characterization for concavity of `measureEntropyReal` (for any `0 < a, b`). -/
theorem concavity_measureEntropyReal_eq_iff [Fintype α] [MeasurableSingletonClass α]
    (μ₁ μ₂ : Measure α) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    (a : ℝ) * measureEntropyReal μ₁ + (b : ℝ) * measureEntropyReal μ₂ =
        measureEntropyReal (a • μ₁ + b • μ₂) ↔
      μ₁ = 0 ∨ μ₂ = 0 ∨ (μ₁ Set.univ)⁻¹ • μ₁ = (μ₂ Set.univ)⁻¹ • μ₂ := by
  rcases eq_or_ne μ₁ 0 with rfl | h₁; · simp [measureEntropyReal_smul]
  rcases eq_or_ne μ₂ 0 with rfl | h₂; · simp [measureEntropyReal_smul]
  simp only [h₁, h₂, false_or]
  exact (measureEntropyReal_mix_core μ₁ μ₂ h₁ h₂ ha hb).2

theorem strict_concavity_measureEntropyReal_lt [Fintype α] [MeasurableSingletonClass α]
    {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h₁ : μ₁ ≠ 0) (h₂ : μ₂ ≠ 0) (hne : (μ₁ Set.univ)⁻¹ • μ₁ ≠ (μ₂ Set.univ)⁻¹ • μ₂)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (a : ℝ) * measureEntropyReal μ₁ + (b : ℝ) * measureEntropyReal μ₂ <
      measureEntropyReal (a • μ₁ + b • μ₂) := by
  refine lt_of_le_of_ne (concavity_measureEntropyReal μ₁ μ₂ hab) fun heq ↦ ?_
  rcases (concavity_measureEntropyReal_eq_iff μ₁ μ₂ ha hb).mp heq with rfl | rfl | heq' <;>
    contradiction

theorem measureEntropyReal_eq_zero_iff [Fintype α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] :
    measureEntropyReal μ = 0 ↔ μ = 0 ∨ ∃ a : α, μ = μ Set.univ • Measure.dirac a := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases eq_or_ne μ 0 with rfl | hμ; · exact Or.inl rfl
    right; have hpm := isProbabilityMeasure_normalize μ hμ
    rw [measureEntropyReal_def, mul_eq_zero] at h
    have hM : μ.real Set.univ ≠ 0 :=
      (ENNReal.toReal_pos (Measure.measure_univ_eq_zero.not.mpr hμ) (measure_ne_top μ _)).ne'
    obtain ⟨a, ha⟩ := (InformationTheory.shannonEntropyReal_eq_zero_iff
      ((μ Set.univ)⁻¹ • μ)).1 (h.resolve_left hM)
    exact ⟨a, by have hsm := congrArg (μ Set.univ • ·) ha
                 rwa [smul_smul, ENNReal.mul_inv_cancel (Measure.measure_univ_eq_zero.not.mpr hμ)
                   (measure_ne_top μ _), one_smul] at hsm⟩
  · rintro (rfl | ⟨a, ha⟩); · simp
    rcases eq_or_ne μ 0 with rfl | hμ; · simp
    rw [measureEntropyReal_def, show (μ Set.univ)⁻¹ • μ = Measure.dirac a by
        conv_lhs => rhs; rw [ha]
        rw [smul_smul, ENNReal.inv_mul_cancel (Measure.measure_univ_eq_zero.not.mpr hμ)
          (measure_ne_top μ _), one_smul],
      InformationTheory.shannonEntropyReal_dirac, mul_zero]

end MeasureEntropy

/-! ### 3. Single-text coding (§3.1) and coding-identity repairs -/

section SingleTextCoding

variable {α : Type*} [Fintype α] [MeasurableSpace α]

/-- Extended total code length `∑ a, ℓ a * μ {a}` (Section 3.1). -/
noncomputable def totalCodeLengthExt (ℓ : α → ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  ∑ a : α, ℓ a * μ {a}
theorem totalCodeLengthExt_def (ℓ : α → ℝ≥0∞) (μ : Measure α) :
    totalCodeLengthExt ℓ μ = ∑ a : α, ℓ a * μ {a} := by rw [totalCodeLengthExt]

@[simp]
theorem totalCodeLengthExt_zero_right (ℓ : α → ℝ≥0∞) : totalCodeLengthExt ℓ 0 = 0 := by
  simp [totalCodeLengthExt_def]

theorem totalCodeLengthExt_smul (ℓ : α → ℝ≥0∞) (c : ℝ≥0∞) (μ : Measure α) :
    totalCodeLengthExt ℓ (c • μ) = c * totalCodeLengthExt ℓ μ := by
  simp only [totalCodeLengthExt_def, smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

theorem totalCodeLengthExt_add (ℓ : α → ℝ≥0∞) (μ ν : Measure α) :
    totalCodeLengthExt ℓ (μ + ν) = totalCodeLengthExt ℓ μ + totalCodeLengthExt ℓ ν := by
  simp only [totalCodeLengthExt_def, add_apply, mul_add, Finset.sum_add_distrib]

theorem totalCodeLengthExt_sum {ι : Type*} (ℓ : α → ℝ≥0∞) (s : Finset ι) (μ : ι → Measure α) :
    totalCodeLengthExt ℓ (∑ i ∈ s, μ i) = ∑ i ∈ s, totalCodeLengthExt ℓ (μ i) := by
  simp only [totalCodeLengthExt_def, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Real-valued total code length `∑ a, ℓ a * μ.real {a}` (Section 3.1). -/
noncomputable def totalCodeLength (ℓ : α → ℝ) (μ : Measure α) : ℝ := ∑ a : α, ℓ a * μ.real {a}
theorem totalCodeLength_def (ℓ : α → ℝ) (μ : Measure α) :
    totalCodeLength ℓ μ = ∑ a : α, ℓ a * μ.real {a} := by rw [totalCodeLength]

@[simp]
theorem totalCodeLength_zero_right (ℓ : α → ℝ) : totalCodeLength ℓ 0 = 0 := by
  simp [totalCodeLength_def]

theorem totalCodeLength_smul (ℓ : α → ℝ) (c : ℝ≥0) (μ : Measure α) :
    totalCodeLength ℓ (c • μ) = (c : ℝ) * totalCodeLength ℓ μ := by
  simp only [totalCodeLength_def, measureReal_nnreal_smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

theorem totalCodeLength_add (ℓ : α → ℝ) (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    totalCodeLength ℓ (μ + ν) = totalCodeLength ℓ μ + totalCodeLength ℓ ν := by
  simp_rw [totalCodeLength_def, measureReal_add_apply (measure_ne_top μ _) (measure_ne_top ν _),
    mul_add, Finset.sum_add_distrib]

theorem totalCodeLength_sum {ι : Type*} (ℓ : α → ℝ) (s : Finset ι) (μ : ι → Measure α)
    (hfin : ∀ i ∈ s, IsFiniteMeasure (μ i)) :
    totalCodeLength ℓ (∑ i ∈ s, μ i) = ∑ i ∈ s, totalCodeLength ℓ (μ i) := by
  simp only [totalCodeLength_def, Measure.real, FunLike.coe_sum, Finset.sum_apply,
    ENNReal.toReal_sum fun i hi ↦
      ((measure_mono (Set.subset_univ _)).trans_lt (hfin i hi).measure_univ_lt_top).ne,
    Finset.mul_sum]
  exact Finset.sum_comm

theorem totalCodeLengthExt_of_real {ℓ : α → ℝ} (hℓ : ∀ a, 0 ≤ ℓ a) (μ : Measure α)
    [IsFiniteMeasure μ] :
    totalCodeLengthExt (fun a ↦ ENNReal.ofReal (ℓ a)) μ =
      ENNReal.ofReal (totalCodeLength ℓ μ) := by
  rw [totalCodeLengthExt_def, totalCodeLength_def,
    ENNReal.ofReal_sum_of_nonneg fun a _ ↦ mul_nonneg (hℓ a) measureReal_nonneg]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [ENNReal.ofReal_mul (hℓ a), ofReal_measureReal]

omit [Fintype α] in
theorem infoDiv_smul_ne_top [Finite α] [MeasurableSingletonClass α] (μ Q : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure Q] (hsupp : ∀ a : α, μ {a} ≠ 0 → Q {a} ≠ 0) :
    infoDiv μ ((μ Set.univ) • Q) ≠ ⊤ := by
  let _ := Fintype.ofFinite α
  rw [infoDiv_eq_discreteInfoDiv, discreteInfoDiv_def, tsum_fintype, ne_eq, ENNReal.sum_eq_top]
  rintro ⟨a, _, ha⟩; rw [pointKL_eq_top_iff] at ha
  rcases ha with ⟨hq0, hμ0⟩ | ⟨hqtop, _⟩ | ⟨_, hμtop⟩
  · have hμ_univ : μ Set.univ ≠ 0 := fun h0 ↦ hμ0 (measure_mono_null (Set.subset_univ _) h0)
    rw [smul_apply, smul_eq_mul, mul_eq_zero] at hq0; exact hsupp a hμ0 (hq0.resolve_left hμ_univ)
  · exact ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top Q _) hqtop
  · exact measure_ne_top μ {a} hμtop

/-- Exact coding-measure identity (repairing `infoExp.tex:232–235` for `‖Q‖ < 1`): when `Q` is a
coding measure with `μ ≪ Q`, the cross-entropy sum equals `measureEntropyReal μ` plus
`infoDiv μ ((μ Set.univ) • Q)` plus the mass deficit `μ.real Set.univ * (1 - Q.real Set.univ)`. -/
theorem sum_neg_log_mul_measureReal_eq [MeasurableSingletonClass α] (μ Q : Measure α)
    [IsFiniteMeasure μ] (hQ : IsCodingMeasure Q) (hsupp : ∀ a : α, μ {a} ≠ 0 → Q {a} ≠ 0) :
    ∑ a : α, (-Real.log (Q.real {a})) * μ.real {a} =
      measureEntropyReal μ + (infoDiv μ ((μ Set.univ) • Q)).toReal +
        μ.real Set.univ * (1 - Q.real Set.univ) := by
  have hfinQ := hQ.isFiniteMeasure
  rcases eq_or_ne μ 0 with rfl | hμ; · simp
  have hM_ne0 : μ Set.univ ≠ 0 := Measure.measure_univ_eq_zero.not.mpr hμ
  have hM_pos : 0 < μ.real Set.univ := ENNReal.toReal_pos hM_ne0 (measure_ne_top μ _)
  have hsum := infoDiv_smul_ne_top μ Q hsupp
  rw [infoDiv_eq_discreteInfoDiv, discreteInfoDiv_def, tsum_fintype, ne_eq,
    ENNReal.sum_eq_top] at hsum
  have hterm_ne : ∀ a : α, pointKL (μ {a}) (((μ Set.univ) • Q) {a}) ≠ ⊤ :=
    fun a htop ↦ hsum ⟨a, Finset.mem_univ a, htop⟩
  have hterm : ∀ a : α,
      (if μ.real {a} = 0 then 0 else μ.real {a} * Real.log (μ.real Set.univ / μ.real {a})) +
        (pointKL (μ {a}) (((μ Set.univ) • Q) {a})).toReal =
      (-Real.log (Q.real {a})) * μ.real {a} + μ.real Set.univ * Q.real {a} - μ.real {a} := by
    intro a; by_cases ha : μ {a} = 0
    · simp [ha, Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul]
    · have hqa := hsupp a ha
      have hν0 : ((μ Set.univ) • Q) {a} ≠ 0 := by
        rw [smul_apply, smul_eq_mul]; exact mul_ne_zero hM_ne0 hqa
      have hμpos : 0 < μ.real {a} := ENNReal.toReal_pos ha (measure_ne_top μ _)
      have hqpos : 0 < Q.real {a} := ENNReal.toReal_pos hqa (measure_ne_top Q _)
      have hν : ((μ Set.univ) • Q).real {a} = μ.real Set.univ * Q.real {a} := by
        rw [measureReal_ennreal_smul_apply]; rfl
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hμpos.ne', pointKL_of_finite hν0
        (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top Q _)) (measure_ne_top _ _)]
      simp only [← Measure.real_def]
      rw [ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg
          (klFun_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg))),
        hν, klFun_apply, Real.log_div hM_pos.ne' hμpos.ne',
        Real.log_div hμpos.ne' (mul_pos hM_pos hqpos).ne', Real.log_mul hM_pos.ne' hqpos.ne']
      field_simp [hM_pos.ne', hqpos.ne']; ring
  have hsum : measureEntropyReal μ + (infoDiv μ ((μ Set.univ) • Q)).toReal =
      (∑ a : α, (-Real.log (Q.real {a})) * μ.real {a}) +
        μ.real Set.univ * Q.real Set.univ - μ.real Set.univ := by
    rw [measureEntropyReal_eq_sum_log, infoDiv_eq_discreteInfoDiv, discreteInfoDiv_def,
      tsum_fintype, ENNReal.toReal_sum fun a _ ↦ hterm_ne a, ← Finset.sum_add_distrib]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_measureReal_singleton Finset.univ, Finset.coe_univ]
  linarith

theorem measureEntropyReal_le_sum_neg_log [MeasurableSingletonClass α] (μ Q : Measure α)
    [IsFiniteMeasure μ] (hQ : IsCodingMeasure Q) (hsupp : ∀ a : α, μ {a} ≠ 0 → Q {a} ≠ 0) :
    measureEntropyReal μ ≤ ∑ a : α, (-Real.log (Q.real {a})) * μ.real {a} := by
  have hfinQ := hQ.isFiniteMeasure
  have hq : Q.real Set.univ ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top hQ).trans_eq ENNReal.toReal_one
  rw [sum_neg_log_mul_measureReal_eq μ Q hQ hsupp]
  linarith [ENNReal.toReal_nonneg (a := infoDiv μ ((μ Set.univ) • Q)),
    mul_nonneg (measureReal_nonneg (μ := μ) (s := Set.univ)) (sub_nonneg.mpr hq)]

theorem measureEntropyReal_eq_sum_neg_log_iff [MeasurableSingletonClass α] {μ Q : Measure α}
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hQ : IsCodingMeasure Q)
    (hsupp : ∀ a : α, μ {a} ≠ 0 → Q {a} ≠ 0) :
    measureEntropyReal μ = ∑ a : α, (-Real.log (Q.real {a})) * μ.real {a} ↔
      Q = (μ Set.univ)⁻¹ • μ := by
  have hfinQ := hQ.isFiniteMeasure
  have hM_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_eq_zero.not.mpr hμ) (measure_ne_top μ _)
  have hq : Q.real Set.univ ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top hQ).trans_eq ENNReal.toReal_one
  rw [sum_neg_log_mul_measureReal_eq μ Q hQ hsupp]
  refine ⟨fun heq ↦ ?_, fun hQeq ↦ ?_⟩
  · have h1 : (infoDiv μ ((μ Set.univ) • Q)).toReal = 0 := by
      nlinarith [ENNReal.toReal_nonneg (a := infoDiv μ ((μ Set.univ) • Q)),
        mul_nonneg hM_pos.le (sub_nonneg.mpr hq)]
    have hinv := congrArg ((μ Set.univ)⁻¹ • ·) (infoDiv_eq_zero_iff.mp
      (((ENNReal.toReal_eq_zero_iff _).mp h1).resolve_right (infoDiv_smul_ne_top μ Q hsupp)))
    rwa [smul_smul, ENNReal.inv_mul_cancel (Measure.measure_univ_eq_zero.not.mpr hμ)
      (measure_ne_top μ _), one_smul, eq_comm] at hinv
  · subst hQeq; have hpm := isProbabilityMeasure_normalize μ hμ
    rw [smul_smul, ENNReal.mul_inv_cancel (Measure.measure_univ_eq_zero.not.mpr hμ)
        (measure_ne_top μ _), one_smul, infoDiv_self, ENNReal.toReal_zero,
      probReal_univ (μ := (μ Set.univ)⁻¹ • μ), sub_self, mul_zero, add_zero, add_zero]

private lemma codingMeasureOfKraft_supp [MeasurableSingletonClass α] {ℓ : α → ℝ≥0∞}
    {μ : Measure α} (h : ∀ a : α, μ {a} ≠ 0 → ℓ a ≠ ⊤) :
    ∀ a : α, μ {a} ≠ 0 → codingMeasureOfKraft ℓ {a} ≠ 0 := fun a ha ↦ by
  rw [codingMeasureOfKraft_apply]
  exact ENNReal.coe_ne_zero.mpr (ENNReal.expNeg_eq_zero_iff.not.mpr (h a ha))

private lemma totalCodeLengthExt_eq_ofReal_codingMeasure [MeasurableSingletonClass α]
    {ℓ : α → ℝ≥0∞} {μ : Measure α} [IsFiniteMeasure μ]
    (hsupp : ∀ a : α, μ {a} ≠ 0 → ℓ a ≠ ⊤) :
    totalCodeLengthExt ℓ μ = ENNReal.ofReal
      (∑ a : α, (-Real.log ((codingMeasureOfKraft ℓ).real {a})) * μ.real {a}) := by
  have hterm : ∀ a : α, ENNReal.ofReal
      ((-Real.log ((codingMeasureOfKraft ℓ).real {a})) * μ.real {a}) = ℓ a * μ {a} ∧
      0 ≤ (-Real.log ((codingMeasureOfKraft ℓ).real {a})) * μ.real {a} := fun a ↦ by
    by_cases hμa : μ {a} = 0; · simp [Measure.real, hμa]
    have hqr : (codingMeasureOfKraft ℓ).real {a} = Real.exp (-((ℓ a).toNNReal : ℝ)) := by
      rw [Measure.real, codingMeasureOfKraft_apply]
      conv_lhs => rw [← ENNReal.coe_toNNReal (hsupp a hμa)]
      rw [ENNReal.expNeg_coe, ENNReal.coe_toReal, Real.coe_toNNReal _ (Real.exp_pos _).le]
    rw [hqr, Real.log_exp, neg_neg]
    exact ⟨by rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
        ENNReal.coe_toNNReal (hsupp a hμa), ofReal_measureReal],
      mul_nonneg (NNReal.coe_nonneg _) measureReal_nonneg⟩
  rw [totalCodeLengthExt_def, ENNReal.ofReal_sum_of_nonneg fun a _ ↦ (hterm a).2]
  exact Finset.sum_congr rfl fun a _ ↦ (hterm a).1.symm

private lemma totalCodeLengthExt_eq_top_of_not_supp {ℓ : α → ℝ≥0∞} {μ : Measure α}
    (h : ¬ ∀ a : α, μ {a} ≠ 0 → ℓ a ≠ ⊤) : totalCodeLengthExt ℓ μ = ⊤ := by
  push Not at h; obtain ⟨a, ha0, ha_top⟩ := h
  rw [totalCodeLengthExt_def, eq_top_iff]
  exact (by rw [ha_top, ENNReal.top_mul ha0] : ⊤ ≤ ℓ a * μ {a}).trans
    (Finset.single_le_sum (f := fun b ↦ ℓ b * μ {b}) (fun _ _ ↦ zero_le) (Finset.mem_univ a))

/-- Extended source coding inequality (Section 3.1): `H(μ) ≤ ∑ a, ℓ a * μ {a}` for every
extended length function `ℓ : α → ℝ≥0∞` satisfying Kraft's inequality. -/
theorem measureEntropy_le_totalCodeLengthExt [MeasurableSingletonClass α] {ℓ : α → ℝ≥0∞}
    (hℓ : SatisfiesKraftExt ℓ) (μ : Measure α) [IsFiniteMeasure μ] :
    measureEntropy μ ≤ totalCodeLengthExt ℓ μ := by
  by_cases hsupp : ∀ a : α, μ {a} ≠ 0 → ℓ a ≠ ⊤
  · rw [measureEntropy_eq_ofReal_measureEntropyReal,
      totalCodeLengthExt_eq_ofReal_codingMeasure hsupp]
    exact ENNReal.ofReal_le_ofReal (measureEntropyReal_le_sum_neg_log μ _
      (isCodingMeasure_codingMeasureOfKraft hℓ) (codingMeasureOfKraft_supp hsupp))
  · rw [totalCodeLengthExt_eq_top_of_not_supp hsupp]; exact le_top

omit [Fintype α] in
theorem expNeg_eq_normalized_singleton_iff {ℓ : α → ℝ≥0∞} {μ : Measure α}
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) (a : α) :
    (ENNReal.expNeg (ℓ a) : ℝ≥0∞) = (μ Set.univ)⁻¹ * μ {a} ↔
      ℓ a = if μ {a} = 0 then ⊤
        else ENNReal.ofReal (Real.log (μ.real Set.univ / μ.real {a})) := by
  have hM_ne0 : μ Set.univ ≠ 0 := Measure.measure_univ_eq_zero.not.mpr hμ
  have hM_top : μ Set.univ ≠ ⊤ := measure_ne_top μ _
  by_cases ha : μ {a} = 0; · simp [ha]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
  have ha_pos : 0 < μ.real {a} := ENNReal.toReal_pos ha (measure_ne_top μ _)
  have hM_pos : 0 < μ.real Set.univ := ENNReal.toReal_pos hM_ne0 hM_top
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hℓ_top : ℓ a ≠ ⊤ := fun htop ↦ by
      rw [htop, ENNReal.expNeg_top, ENNReal.coe_zero, eq_comm, mul_eq_zero] at h
      exact h.elim (fun hinv ↦ hM_top (ENNReal.inv_eq_zero.mp hinv)) ha
    have hcoe : ℓ a = ((ℓ a).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hℓ_top).symm
    have hr := congrArg (fun z : ℝ≥0∞ ↦ Real.log z.toReal) h
    conv_lhs at hr => rw [hcoe, ENNReal.expNeg_coe, ENNReal.coe_toReal,
      Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, ← div_eq_mul_inv] at hr
    have hreal : ((ℓ a).toNNReal : ℝ) = Real.log (μ.real Set.univ / μ.real {a}) := by
      rw [neg_eq_iff_eq_neg.mp hr, ← Real.log_inv, inv_div]; rfl
    rw [hcoe, ← hreal, ENNReal.ofReal_coe_nnreal]
  · have hlog_nn : 0 ≤ Real.log (μ.real Set.univ / μ.real {a}) := Real.log_nonneg
      ((one_le_div ha_pos).mpr (ENNReal.toReal_mono hM_top (measure_mono (Set.subset_univ _))))
    rw [h, expNeg_ofReal_eq hlog_nn, show -Real.log (μ.real Set.univ / μ.real {a}) =
        Real.log (μ.real {a} / μ.real Set.univ) by rw [← Real.log_inv, inv_div],
      Real.exp_log (div_pos ha_pos hM_pos), ENNReal.ofReal_div_of_pos hM_pos,
      ofReal_measureReal, ofReal_measureReal, div_eq_mul_inv, mul_comm]

theorem measureEntropy_eq_totalCodeLengthExt_iff [MeasurableSingletonClass α]
    {ℓ : α → ℝ≥0∞} (hℓ : SatisfiesKraftExt ℓ) {μ : Measure α} [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    measureEntropy μ = totalCodeLengthExt ℓ μ ↔
      ∀ a : α, (ENNReal.expNeg (ℓ a) : ℝ≥0∞) = (μ Set.univ)⁻¹ * μ {a} := by
  have hQ := isCodingMeasure_codingMeasureOfKraft hℓ
  refine ⟨fun heq ↦ ?_, fun hmatch ↦ ?_⟩
  · have hsupp : ∀ a : α, μ {a} ≠ 0 → ℓ a ≠ ⊤ := by
      by_contra hnot; have htop := totalCodeLengthExt_eq_top_of_not_supp hnot
      rw [← heq] at htop; exact measureEntropy_ne_top μ htop
    rw [measureEntropy_eq_ofReal_measureEntropyReal,
      totalCodeLengthExt_eq_ofReal_codingMeasure hsupp] at heq
    have h1 := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_ofReal (measureEntropyReal_nonneg μ),
      ENNReal.toReal_ofReal ((measureEntropyReal_nonneg μ).trans
        (measureEntropyReal_le_sum_neg_log μ _ hQ (codingMeasureOfKraft_supp hsupp))),
      measureEntropyReal_eq_sum_neg_log_iff hμ hQ (codingMeasureOfKraft_supp hsupp)] at h1
    intro a; rw [← codingMeasureOfKraft_apply ℓ a, h1, smul_apply, smul_eq_mul]
  · have hsupp : ∀ a : α, μ {a} ≠ 0 → ℓ a ≠ ⊤ := fun a ha0 ↦ by
      rw [(expNeg_eq_normalized_singleton_iff hμ a).mp (hmatch a),
        ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
      exact ENNReal.ofReal_ne_top
    have hQeq : codingMeasureOfKraft ℓ = (μ Set.univ)⁻¹ • μ := Measure.ext_of_singleton fun a ↦ by
      rw [codingMeasureOfKraft_apply, hmatch a, smul_apply, smul_eq_mul]
    rw [measureEntropy_eq_ofReal_measureEntropyReal,
      totalCodeLengthExt_eq_ofReal_codingMeasure hsupp,
      ← (measureEntropyReal_eq_sum_neg_log_iff hμ hQ (codingMeasureOfKraft_supp hsupp)).mpr hQeq]

theorem measureEntropyReal_le_totalCodeLength [MeasurableSingletonClass α] {ℓ : α → ℝ}
    (hℓ : SatisfiesKraft ℓ) (μ : Measure α) [IsFiniteMeasure μ] :
    measureEntropyReal μ ≤ totalCodeLength ℓ μ := by
  have hle := measureEntropy_le_totalCodeLengthExt (satisfiesKraftExt_of_real hℓ) μ
  rw [measureEntropy_eq_ofReal_measureEntropyReal,
    totalCodeLengthExt_of_real (nonneg_of_satisfiesKraft hℓ)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun a _ ↦
    mul_nonneg (nonneg_of_satisfiesKraft hℓ a) measureReal_nonneg)).mp hle

end SingleTextCoding

/-! ### 4. Finite-Alphabet Counterexamples (§3.1 line 233 and §3.2 Theorems 5 and 8) -/

section Counterexamples

/-- Counterexample to the literal line 233 identity when `‖Q‖ < 1`. -/
theorem counterexample_line233_coding_identity :
    ∃ (μ Q : Measure (Fin 2)), IsFiniteMeasure μ ∧ IsCodingMeasure Q ∧ μ ≪ Q ∧
      ∑ a : Fin 2, (-Real.log (Q.real {a})) * μ.real {a} ≠
        measureEntropyReal μ + (infoDiv μ ((μ Set.univ) • Q)).toReal := by
  let μ : Measure (Fin 2) := Measure.dirac 0
  let Q : Measure (Fin 2) := (2⁻¹ : ℝ≥0) • Measure.dirac 0
  have hQ : IsCodingMeasure Q := by rw [isCodingMeasure_def]; simp [Q]
  have hac : μ ≪ Q := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [Measure.coe_nnreal_smul_apply, mul_eq_zero] at hs; exact hs.resolve_left (by simp)
  refine ⟨μ, Q, inferInstance, hQ, hac, ?_⟩
  rw [sum_neg_log_mul_measureReal_eq μ Q hQ fun a ha hq ↦ ha (hac hq),
    show μ.real Set.univ * (1 - Q.real Set.univ) = 2⁻¹ by simp [μ, Q, Measure.real]; norm_num]
  linarith

/-- Counterexample to the literal real-valued Theorem 5 (lines 255–270). -/
theorem counterexample_thm5_real_literal :
    ∃ (μ : Fin 1 → Measure (Fin 2)),
      (∀ ω, IsEmpiricalMeasure (μ ω) ∧ IsFiniteMeasure (μ ω)) ∧
      ¬ ∃ (w : Fin 1 → ℝ≥0) (ℓstar : Fin 2 → ℝ) (c : ℝ),
        (∑ ω, w ω = 1) ∧ SatisfiesKraft ℓstar ∧
        (∀ v : Fin 1 → ℝ≥0, ∑ ω, v ω = 1 → totalCodeLength ℓstar (∑ ω, v ω • μ ω) ≤ c) ∧
        (∀ ℓ : Fin 2 → ℝ, SatisfiesKraft ℓ → c ≤ totalCodeLength ℓ (∑ ω, w ω • μ ω)) := by
  let μ : Fin 1 → Measure (Fin 2) := fun _ ↦ Measure.dirac 0
  refine ⟨μ, fun _ ↦ ⟨isEmpiricalMeasure_dirac 0, inferInstance⟩, ?_⟩
  rintro ⟨w, ℓstar, c, hw, hℓstar, hupper, hlower⟩
  have hmix : (∑ ω : Fin 1, w ω • μ ω) = Measure.dirac 0 := by
    simp [μ, show w 0 = 1 by simpa using hw]
  have hlen : ∀ ℓ : Fin 2 → ℝ, totalCodeLength ℓ (Measure.dirac 0) = ℓ 0 := fun ℓ ↦ by
    rw [totalCodeLength_def, Fin.sum_univ_two]; simp [Measure.real]
  have hc_le : c ≤ 0 := by
    by_contra hc_pos; push Not at hc_pos
    have hrem : 0 < 1 - Real.exp (-(c / 2)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hc_pos)))
    have hlow := hlower ![c / 2, -Real.log (1 - Real.exp (-(c / 2)))] (by
      rw [satisfiesKraft_def, Fin.sum_univ_two]; simp [Real.exp_log hrem])
    rw [hmix, hlen] at hlow; dsimp at hlow; linarith
  have hup := hupper w hw; rw [hmix, hlen] at hup
  have h0_eq : ℓstar 0 = 0 := le_antisymm (hup.trans hc_le) (nonneg_of_satisfiesKraft hℓstar 0)
  have hkraft := (satisfiesKraft_def ℓstar).mp hℓstar
  rw [Fin.sum_univ_two, h0_eq, neg_zero, Real.exp_zero] at hkraft
  linarith [Real.exp_pos (-ℓstar 1)]

/-- Counterexample to the literal uniqueness of maximum-entropy measures in Theorem 8
(lines 336–340) when the maximum entropy is zero. -/
theorem counterexample_thm8_zero_entropy_nonunique_measure :
    ∃ (μ : Fin 2 → Measure (Fin 1)),
      (∀ ω, IsEmpiricalMeasure (μ ω) ∧ IsFiniteMeasure (μ ω)) ∧
      ∃ (ν₁ ν₂ : Measure (Fin 1)), ν₁ ≠ ν₂ ∧
        (∃ w₁ : Fin 2 → ℝ≥0, ∑ ω, w₁ ω = 1 ∧ ν₁ = ∑ ω, w₁ ω • μ ω) ∧
        (∃ w₂ : Fin 2 → ℝ≥0, ∑ ω, w₂ ω = 1 ∧ ν₂ = ∑ ω, w₂ ω • μ ω) ∧
        (∀ v : Fin 2 → ℝ≥0, ∑ ω, v ω = 1 →
          measureEntropyReal (∑ ω, v ω • μ ω) ≤ measureEntropyReal ν₁) ∧
        (∀ v : Fin 2 → ℝ≥0, ∑ ω, v ω = 1 →
          measureEntropyReal (∑ ω, v ω • μ ω) ≤ measureEntropyReal ν₂) := by
  let μ : Fin 2 → Measure (Fin 1) :=
    fun ω ↦ if ω = 0 then Measure.dirac 0 else (2 : ℝ≥0) • Measure.dirac 0
  have hemp : ∀ ω, IsEmpiricalMeasure (μ ω) ∧ IsFiniteMeasure (μ ω) := fun ω ↦ by
    dsimp [μ]; split_ifs
    · exact ⟨isEmpiricalMeasure_dirac 0, inferInstance⟩
    · exact ⟨by change Measure.IsIntegerValued _; rw [← Measure.coe_nnreal_smul,
        Measure.isIntegerValued_smul_dirac_iff]; exact Or.inl ⟨2, rfl⟩, inferInstance⟩
  have hmax : ∀ v : Fin 2 → ℝ≥0, measureEntropyReal (∑ ω, v ω • μ ω) ≤ 0 := fun v ↦ by
    have hfin0 := (hemp 0).2; have hfin1 := (hemp 1).2
    have hfin_sum : IsFiniteMeasure (∑ ω : Fin 2, v ω • μ ω) := by
      rw [Fin.sum_univ_two]; infer_instance
    have hle := measureEntropyReal_le_mul_log_card (∑ ω : Fin 2, v ω • μ ω)
    rwa [Fintype.card_fin, Nat.cast_one, Real.log_one, mul_zero] at hle
  refine ⟨μ, hemp, μ 0, μ 1, fun heq ↦ by simpa [μ] using congrArg (· Set.univ) heq,
    ⟨![1, 0], by simp, by simp⟩, ⟨![0, 1], by simp, by simp⟩,
    fun v _ ↦ (hmax v).trans_eq (by simp [μ]),
    fun v _ ↦ (hmax v).trans_eq (by dsimp [μ]; simp [measureEntropyReal_smul])⟩

/-- Counterexample to the literal uniqueness of optimal length functions in Theorem 8
(lines 336–340) when all empirical measures are zero (`c = 0`). -/
theorem counterexample_thm8_zero_entropy_nonunique_length :
    ∃ (μ : Fin 1 → Measure (Fin 2)),
      (∀ ω, IsEmpiricalMeasure (μ ω) ∧ IsFiniteMeasure (μ ω)) ∧
      ∃ (w : Fin 1 → ℝ≥0) (ℓ₁ ℓ₂ : Fin 2 → ℝ) (c : ℝ),
        (∑ ω, w ω = 1) ∧ ℓ₁ ≠ ℓ₂ ∧ SatisfiesKraft ℓ₁ ∧ SatisfiesKraft ℓ₂ ∧
        (∀ v : Fin 1 → ℝ≥0, ∑ ω, v ω = 1 → totalCodeLength ℓ₁ (∑ ω, v ω • μ ω) ≤ c) ∧
        (∀ v : Fin 1 → ℝ≥0, ∑ ω, v ω = 1 → totalCodeLength ℓ₂ (∑ ω, v ω • μ ω) ≤ c) ∧
        (∀ ℓ : Fin 2 → ℝ, SatisfiesKraft ℓ → c ≤ totalCodeLength ℓ (∑ ω, w ω • μ ω)) := by
  let μ : Fin 1 → Measure (Fin 2) := fun _ ↦ 0
  let ℓ₁ : Fin 2 → ℝ := fun _ ↦ 1; let ℓ₂ : Fin 2 → ℝ := fun _ ↦ 2
  have hexp1 : Real.exp (-1) ≤ 2⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  refine ⟨μ, fun _ ↦ ⟨isEmpiricalMeasure_zero, inferInstance⟩,
    fun _ ↦ 1, ℓ₁, ℓ₂, 0, by simp, fun h ↦ by have h0 := congrFun h 0; norm_num [ℓ₁, ℓ₂] at h0,
    by rw [satisfiesKraft_def, Fin.sum_univ_two]; dsimp [ℓ₁]; linarith,
    by rw [satisfiesKraft_def, Fin.sum_univ_two]; dsimp [ℓ₂]
       linarith [Real.exp_le_exp.mpr (by norm_num : (-2 : ℝ) ≤ -1)],
    fun v _ ↦ by simp [μ], fun v _ ↦ by simp [μ], fun ℓ _ ↦ by simp [μ]⟩

end Counterexamples

end Papers.arxiv_2501_17554
