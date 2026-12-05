module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Minglong Qin, Haochen Xu,
   Penghui Yao, "Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity",
   arXiv:2509.20350, https://arxiv.org/abs/2509.20350. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_20350/README.md.
-/

public import CslibFrontier.Probability.Concentration
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2509_20350.GameDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hoeffding's Inequality and the CHSH Trace Test (`arXiv:2509.20350`, Appendix B)

This module formalizes Appendix B (`app:chsh-trace-test`) of Fu, Qin, Xu, and Yao
(`arXiv:2509.20350`):

* `fact_hoeffding` (`fact:Hoeffding`): the general two-sided Hoeffding inequality for sums of
  independent bounded real random variables.
* `prop_chsh_trace_test` (`prop:chsh-trace-test-appendix`): passing the i.i.d. trace test for
  the noisy CHSH game with probability at least `p` enforces `ε_tr ≤ 3 δ` for
  `δ = √(2 ln(2 / p) / t)`.
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset MeasureTheory ProbabilityTheory Cslib.Quantum Cslib.Probability
open scoped BigOperators NNReal ComplexOrder

/-- **Hoeffding's inequality** (`fact:Hoeffding`, Appendix B): if `X₁, …, Xₜ` are independent
measurable random variables satisfying `aᵢ ≤ Xᵢ ≤ bᵢ` almost surely, then for every `s ≥ 0`,
`Pr[|∑ Xᵢ - ∑ E[Xᵢ]| ≥ s] ≤ 2 exp(-2 s² / ∑ (bᵢ - aᵢ)²)`. -/
theorem fact_hoeffding {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {t : ℕ} {X : Fin t → Ω → ℝ} {a b : Fin t → ℝ}
    (h_indep : iIndepFun X μ)
    (h_meas : ∀ i, AEMeasurable (X i) μ)
    (h_bound : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s ≤ |(∑ i : Fin t, X i ω) - ∑ i : Fin t, μ[X i]|} ≤
      2 * Real.exp (-2 * s ^ 2 / ∑ i : Fin t, (b i - a i) ^ 2) := by
  let c : Fin t → ℝ≥0 := fun i => (‖b i - a i‖₊ / 2) ^ 2
  have hsub_pos (i : Fin t) :
      HasSubgaussianMGF (fun ω => X i ω - μ[X i]) (c i) μ :=
    hasSubgaussianMGF_of_mem_Icc (h_meas i) (h_bound i)
  have hsub_neg (i : Fin t) :
      HasSubgaussianMGF (fun ω => -(X i ω - μ[X i])) (c i) μ := by
    have hneg_mem : ∀ᵐ ω ∂μ, (-X i) ω ∈ Set.Icc (-b i) (-a i) :=
      (h_bound i).mono fun ω hω => ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩
    have h1 := hasSubgaussianMGF_of_mem_Icc (h_meas i).neg hneg_mem
    have hmean : (fun ω => (-X i) ω - μ[-X i]) = fun ω => -(X i ω - μ[X i]) := by
      funext ω
      simp only [Pi.neg_apply, integral_neg]
      ring
    have hc_eq : (‖-a i - -b i‖₊ / 2) ^ 2 = c i := by
      simp only [c, sub_neg_eq_add, neg_add_eq_sub]
    rw [hmean, hc_eq] at h1
    exact h1
  have hindep_pos : iIndepFun (fun i ω => X i ω - μ[X i]) μ := by
    simpa only [Function.comp_def] using
      h_indep.comp (fun i (x : ℝ) => x - μ[X i]) fun i => measurable_id.sub measurable_const
  have hindep_neg : iIndepFun (fun i ω => -(X i ω - μ[X i])) μ := by
    simpa only [Function.comp_def] using
      hindep_pos.comp (fun _ (x : ℝ) => -x) fun _ => measurable_neg
  have hupper := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_pos
    (s := Finset.univ) (fun i _ => hsub_pos i) hs
  have hlower := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_neg
    (s := Finset.univ) (fun i _ => hsub_neg i) hs
  have hexp_eq : -s ^ 2 / (2 * ((∑ i : Fin t, c i : ℝ≥0) : ℝ)) =
      -2 * s ^ 2 / ∑ i : Fin t, (b i - a i) ^ 2 := by
    have hsum_c : ((∑ i : Fin t, c i : ℝ≥0) : ℝ) = (∑ i : Fin t, (b i - a i) ^ 2) / 4 := by
      simp only [c, NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
        NNReal.coe_ofNat, div_pow, sq_abs, Finset.sum_div]
      norm_num
    rw [hsum_c]
    ring
  rw [hexp_eq] at hupper hlower
  have hsubset :
      {ω | s ≤ |(∑ i : Fin t, X i ω) - ∑ i : Fin t, μ[X i]|} ⊆
      {ω | s ≤ ∑ i : Fin t, (X i ω - μ[X i])} ∪
      {ω | s ≤ ∑ i : Fin t, -(X i ω - μ[X i])} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  calc μ.real {ω | s ≤ |(∑ i : Fin t, X i ω) - ∑ i : Fin t, μ[X i]|}
      ≤ μ.real ({ω | s ≤ ∑ i : Fin t, (X i ω - μ[X i])} ∪
          {ω | s ≤ ∑ i : Fin t, -(X i ω - μ[X i])}) :=
        measureReal_mono hsubset
    _ ≤ μ.real {ω | s ≤ ∑ i : Fin t, (X i ω - μ[X i])} +
          μ.real {ω | s ≤ ∑ i : Fin t, -(X i ω - μ[X i])} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * s ^ 2 / ∑ i : Fin t, (b i - a i) ^ 2) +
          Real.exp (-2 * s ^ 2 / ∑ i : Fin t, (b i - a i) ^ 2) :=
        add_le_add hupper hlower
    _ = 2 * Real.exp (-2 * s ^ 2 / ∑ i : Fin t, (b i - a i) ^ 2) := by ring

/-- The maximally mixed state `I / |ι|` on `ι` is a density matrix when `ι` is nonempty. -/
theorem isDensityMatrix_maxMixed {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsDensityMatrix ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) := by
  constructor
  · have hc : (0 : ℂ) ≤ (Fintype.card ι : ℂ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.nonneg_iff]
      exact ⟨by simp [inv_nonneg], by simp⟩
    exact PosSemidef.one.smul hc
  · rw [trace_smul, trace_one, smul_eq_mul]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Measuring a binary POVM `M` on the maximally mixed state produces `false` (`+1`) with
probability `1/2 + normTrace(M.observable).re / 2`, so the expected `±1` outcome equals
`normTrace(M.observable).re`. -/
theorem sum_measureDensity_maxMixed_boolSign {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : POVM Bool ι) :
    ∑ a : Bool, ((M.measureDensity ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ))
        isDensityMatrix_maxMixed) a).toReal * boolSign a =
      (normTrace M.observable).re := by
  have hprob (a : Bool) :
      ((M.measureDensity ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ))
        isDensityMatrix_maxMixed) a).toReal = (normTrace (M.effect a)).re := by
    rw [POVM.measureDensity_apply, ENNReal.toReal_ofReal
      (M.densityProb_nonneg isDensityMatrix_maxMixed.posSemidef a)]
    simp only [POVM.densityProb, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul,
      normTrace_eq]
  simp only [Fintype.sum_bool, hprob, boolSign_true, boolSign_false, mul_neg_one, mul_one,
    POVM.observable, normTrace_sub, Complex.sub_re]
  ring

/-- The empirical frequency of answer `+1` (`false`) among `t` trials `ω : Fin t → Bool`. -/
noncomputable def empiricalFreqPlus {t : ℕ} (ω : Fin t → Bool) : ℝ :=
  (∑ i : Fin t, if ω i = false then (1 : ℝ) else 0) / (t : ℝ)

/-- Relation between the empirical frequency of `+1` and the empirical average of `±1` signs. -/
theorem empiricalFreqPlus_sub_half {t : ℕ} (ht : 0 < t) (ω : Fin t → Bool) :
    empiricalFreqPlus ω - 1 / 2 = (∑ i : Fin t, boolSign (ω i)) / (2 * (t : ℝ)) := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ht)
  have hpt (b : Bool) : 2 * (if b = false then (1 : ℝ) else 0) - 1 = boolSign b := by
    cases b <;> norm_num
  have hsum : ∑ i : Fin t, boolSign (ω i) =
      2 * (∑ i : Fin t, if ω i = false then (1 : ℝ) else 0) - (t : ℝ) := by
    simp_rw [← hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [empiricalFreqPlus, hsum]
  field_simp

/-- Single-observable trace test bound: if `t` i.i.d. measurements of `M` on the maximally mixed
state pass the trace test `|p̂(1) - 1/2| ≤ δ` with probability at least `p` where
`δ = √(2 ln(2 / p) / t)`, then `|normTrace(M.observable).re| ≤ 3 δ`. -/
theorem single_observable_trace_test_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : POVM Bool ι) {t : ℕ} (ht : 0 < t) {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hδ : δ = Real.sqrt (2 * Real.log (2 / p) / t))
    (hpass : ENNReal.ofReal p ≤
      (PMF.pi fun _ : Fin t =>
        M.measureDensity ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ))
          isDensityMatrix_maxMixed).toOuterMeasure
        {ω | |empiricalFreqPlus ω - 1 / 2| ≤ δ}) :
    |(normTrace M.observable).re| ≤ 3 * δ := by
  by_contra hgt
  push Not at hgt
  set q := M.measureDensity
    ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) isDensityMatrix_maxMixed
  set μ := (normTrace M.observable).re
  have hlog_pos : 0 < Real.log (2 / p) := Real.log_pos (by rw [one_lt_div hp0]; linarith)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hδ_pos : 0 < δ := by
    rw [hδ]; exact Real.sqrt_pos.mpr (by positivity)
  have hγ_pos : 0 < |μ| - 2 * δ := by linarith
  have hsub :
      {ω : Fin t → Bool | |empiricalFreqPlus ω - 1 / 2| ≤ δ} ⊆
      {ω : Fin t → Bool | |μ| - 2 * δ ≤ |(∑ i : Fin t, boolSign (ω i)) / t -
        ∑ a : Bool, (q a).toReal * boolSign a|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [sum_measureDensity_maxMixed_boolSign]
    have havg : |(∑ i : Fin t, boolSign (ω i)) / t| ≤ 2 * δ := by
      have h1 := empiricalFreqPlus_sub_half ht ω
      rw [h1, show (∑ i : Fin t, boolSign (ω i)) / (2 * (t : ℝ)) =
        ((∑ i : Fin t, boolSign (ω i)) / t) / 2 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hω
      linarith
    have htri := abs_sub_abs_le_abs_sub μ ((∑ i : Fin t, boolSign (ω i)) / t)
    rw [abs_sub_comm] at htri
    linarith
  have hhoeff := PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := t) q boolSign
    (fun b => by rw [abs_boolSign]) hγ_pos.le
  have hle : ENNReal.ofReal p ≤
      ENNReal.ofReal (2 * Real.exp (-((t : ℝ) * (|μ| - 2 * δ) ^ 2) / 2)) :=
    hpass.trans (((PMF.pi fun _ : Fin t => q).toOuterMeasure.mono hsub).trans hhoeff)
  have hreal : p ≤ 2 * Real.exp (-((t : ℝ) * (|μ| - 2 * δ) ^ 2) / 2) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  have hsq : δ ^ 2 < (|μ| - 2 * δ) ^ 2 := by
    nlinarith
  have hδ2 : δ ^ 2 = 2 * Real.log (2 / p) / t := by
    rw [hδ, Real.sq_sqrt (by positivity)]
  have hexp_lt : 2 * Real.exp (-((t : ℝ) * (|μ| - 2 * δ) ^ 2) / 2) < p := by
    have hlt1 : -((t : ℝ) * (|μ| - 2 * δ) ^ 2) / 2 < -((t : ℝ) * δ ^ 2) / 2 := by
      have h1 : (t : ℝ) * δ ^ 2 < (t : ℝ) * (|μ| - 2 * δ) ^ 2 :=
        mul_lt_mul_of_pos_left hsq ht_pos
      linarith
    have hval : -((t : ℝ) * δ ^ 2) / 2 = -Real.log (2 / p) := by
      rw [hδ2]; field_simp
    calc 2 * Real.exp (-((t : ℝ) * (|μ| - 2 * δ) ^ 2) / 2)
        < 2 * Real.exp (-((t : ℝ) * δ ^ 2) / 2) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlt1) (by norm_num)
      _ = 2 * Real.exp (-Real.log (2 / p)) := by rw [hval]
      _ = 2 * (Real.exp (Real.log (2 / p)))⁻¹ := by rw [Real.exp_neg]
      _ = 2 * (2 / p)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = p := by field_simp
  linarith

/-- **Trace test for the CHSH game under noise** (`prop:chsh-trace-test-appendix`, Appendix B):
under Assumption `repetition-iid` on `Ψ^{⊗ n}` with `ChshNoiseModel ρ Ψ`, if the players'
measurements pass the `t`-sample trace test for each player `D ∈ {A, B}` and question
`x ∈ {0, 1}` with probability at least `p ∈ (0, 1)` at threshold
`δ = √(2 ln(2 / p) / t)`, then the normalized trace error satisfies `ε_tr ≤ 3 δ`. -/
theorem prop_chsh_trace_test {n : ℕ} {ρ : ℝ} {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hΨ : ChshNoiseModel ρ Ψ)
    (P Q : Bool → POVM Bool (Fin n → Fin 2))
    {t : ℕ} (ht : 0 < t) {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hδ : δ = Real.sqrt (2 * Real.log (2 / p) / t))
    (hpassA : ∀ x : Bool, ENNReal.ofReal p ≤
      (PMF.pi fun _ : Fin t =>
        (P x).measureDensity (partialTraceRight (bipartiteTensorPower n Ψ))
          (isDensityMatrix_bipartiteTensorPower hΨ.isDensity).partialTraceRight).toOuterMeasure
        {ω | |empiricalFreqPlus ω - 1 / 2| ≤ δ})
    (hpassB : ∀ y : Bool, ENNReal.ofReal p ≤
      (PMF.pi fun _ : Fin t =>
        (Q y).measureDensity (partialTraceLeft (bipartiteTensorPower n Ψ))
          (isDensityMatrix_bipartiteTensorPower hΨ.isDensity).partialTraceLeft).toOuterMeasure
        {ω | |empiricalFreqPlus ω - 1 / 2| ≤ δ}) :
    chshTraceError (fun x => (P x).observable) (fun y => (Q y).observable) ≤ 3 * δ := by
  have hmargR : partialTraceRight (bipartiteTensorPower n Ψ) =
      (Fintype.card (Fin n → Fin 2) : ℂ)⁻¹ • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
    rw [partialTraceRight_bipartiteTensorPower, hΨ.maxMixed.partialTraceRight_eq]
    ext u v
    simp only [tensorProd_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, inv_pow]
    congr 1
    by_cases h : u = v
    · subst h; simp
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' h]
      obtain ⟨k, hk⟩ : ∃ k, u k ≠ v k := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ k)
        (ite_eq_right_iff.mpr fun h' => absurd h' hk)
  have hmargL : partialTraceLeft (bipartiteTensorPower n Ψ) =
      (Fintype.card (Fin n → Fin 2) : ℂ)⁻¹ • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
    rw [partialTraceLeft_bipartiteTensorPower, hΨ.maxMixed.partialTraceLeft_eq]
    ext u v
    simp only [tensorProd_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, inv_pow]
    congr 1
    by_cases h : u = v
    · subst h; simp
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' h]
      obtain ⟨k, hk⟩ : ∃ k, u k ≠ v k := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ k)
        (ite_eq_right_iff.mpr fun h' => absurd h' hk)
  have hA (x : Bool) : |(normTrace (P x).observable).re| ≤ 3 * δ := by
    have hpx := hpassA x
    have hpmf : (P x).measureDensity (partialTraceRight (bipartiteTensorPower n Ψ))
        (isDensityMatrix_bipartiteTensorPower hΨ.isDensity).partialTraceRight =
        (P x).measureDensity
          ((Fintype.card (Fin n → Fin 2) : ℂ)⁻¹ • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ))
          isDensityMatrix_maxMixed := by
      ext a
      simp only [POVM.measureDensity_apply, hmargR]
    simp_rw [hpmf] at hpx
    exact single_observable_trace_test_bound (P x) ht hp0 hp1 hδ hpx
  have hB (y : Bool) : |(normTrace (Q y).observable).re| ≤ 3 * δ := by
    have hpy := hpassB y
    have hpmf : (Q y).measureDensity (partialTraceLeft (bipartiteTensorPower n Ψ))
        (isDensityMatrix_bipartiteTensorPower hΨ.isDensity).partialTraceLeft =
        (Q y).measureDensity
          ((Fintype.card (Fin n → Fin 2) : ℂ)⁻¹ • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ))
          isDensityMatrix_maxMixed := by
      ext a
      simp only [POVM.measureDensity_apply, hmargL]
    simp_rw [hpmf] at hpy
    exact single_observable_trace_test_bound (Q y) ht hp0 hp1 hδ hpy
  rw [chshTraceError_le_iff]
  exact ⟨⟨hA false, hA true⟩, ⟨hB false, hB true⟩⟩

end Papers.arxiv_2509_20350
