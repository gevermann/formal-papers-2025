module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan B. Hill, "Symmetrization for high
   dimensional dependent random variables", arXiv:2506.00547v1, https://arxiv.org/abs/2506.00547v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_00547.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# High-Dimensional Log-Exp Tail Concentration

Log-exp concentration bounds for the coordinate-wise $\ell_\infty$ norm
$\max_{1 \le i \le p} |\bar{x}_{i,n}|$ of sample averages in high dimension (`arXiv:2506.00547v1`).

## Main declarations

- `maxCoordTailProb`: maximum coordinate-wise tail probability
  $\bar{\mathbb{P}}_{\mathcal{U}} :=
  \max_{1 \le i \le p} \mathbb{P}(|\bar{x}_{i,n}| \ge \mathcal{U})$.
- `prob_max_abs_ge_le_log_exp`: log-exp tuning bound (`\label{PP}`):
  $\mathbb{P}(\max_i |\bar{x}_{i,n}| \ge \mathcal{U}) \le \lambda^{-1}\ln(p) +
  \lambda^{-1}e^\lambda \bar{\mathbb{P}}_{\mathcal{U}}$.
- `prob_max_abs_ge_claim_a`: general concentration bound without higher moments (`\label{lm:concen}`
  Claim (a)):
  $\mathbb{P}(\max_i |\bar{x}_{i,n}| \ge \mathcal{U}) \le 2\ln(p) /
  \ln(\bar{\mathbb{P}}_{\mathcal{U}}^{-1}\ln(p))$.
- `maxCoordMoment`, `prob_max_abs_ge_claim_b`: $\mathcal{L}_q$-moment concentration bound
  (`\label{lm:concen}` Claim (b)):
  $\mathbb{P}(\max_i |\bar{x}_{i,n}| \ge \mathcal{U}) \le 2\ln(p) /
  \ln(\mathcal{U}^q [\max_i \mathbb{E}|\bar{x}_{i,n}|^q]^{-1}\ln(p))$.
- `prob_max_abs_ge_claim_c`, `prob_max_abs_ge_claim_c_of_const`: stretched-exponential tail
  concentration bound (`\label{lm:concen}` Claim (c)):
  $\mathbb{P}(\max_i |\bar{x}_{i,n}| \ge \mathcal{U}) \le (1 + a)\ln(p) /
  (n^\phi \mathcal{U}^\phi \ln(\ln p))$.

## Source correspondence

`symm_convex_dep_v12.tex`: Lemma 2.3 (`\label{lm:concen}`) and
Eq. (A.3) (`\label{PP}`).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped BigOperators

namespace Papers.arxiv_2506_00547

/-! ### 1. Maximum Coordinate-Wise Tail Probability -/

section TailProb

variable {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ} [NeZero p]

/-- Maximum coordinate-wise tail probability
$\bar{\mathbb{P}}_{\mathcal{U}} :=
\max_{1 \le i \le p} \mathbb{P}(|\bar{x}_{i,n}| \ge \mathcal{U})$. -/
@[expose] def maxCoordTailProb (μ : Measure Ω) (x : Fin p → Fin n → Ω → ℝ) (U : ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty
    (fun i : Fin p ↦ μ.real {ω | U ≤ |sampleMean x i ω|})

/-- Definitional unfolding of `maxCoordTailProb`. -/
lemma maxCoordTailProb_def (μ : Measure Ω) (x : Fin p → Fin n → Ω → ℝ) (U : ℝ) :
    maxCoordTailProb μ x U =
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun i : Fin p ↦ μ.real {ω | U ≤ |sampleMean x i ω|}) := rfl

/-- Nonnegativity of `maxCoordTailProb`. -/
lemma maxCoordTailProb_nonneg (μ : Measure Ω) (x : Fin p → Fin n → Ω → ℝ) (U : ℝ) :
    0 ≤ maxCoordTailProb μ x U := by
  obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := Fin p)
  exact measureReal_nonneg.trans
    (Finset.le_sup' (fun i : Fin p ↦ μ.real {ω | U ≤ |sampleMean x i ω|}) hi₀)

/-- Every coordinate tail probability is bounded above by `maxCoordTailProb`. -/
lemma prob_abs_sampleMean_le_maxCoordTailProb (μ : Measure Ω)
    (x : Fin p → Fin n → Ω → ℝ) (U : ℝ) (i : Fin p) :
    μ.real {ω | U ≤ |sampleMean x i ω|} ≤ maxCoordTailProb μ x U :=
  Finset.le_sup' (fun j : Fin p ↦ μ.real {ω | U ≤ |sampleMean x j ω|}) (Finset.mem_univ i)

/-- Characterization
`maxCoordTailProb μ x U ≤ c ↔ ∀ i, μ.real {ω | U ≤ |sampleMean x i ω|} ≤ c`. -/
@[simp, grind =] lemma maxCoordTailProb_le_iff (μ : Measure Ω)
    (x : Fin p → Fin n → Ω → ℝ) (U c : ℝ) :
    maxCoordTailProb μ x U ≤ c ↔ ∀ i : Fin p, μ.real {ω | U ≤ |sampleMean x i ω|} ≤ c := by
  simp [maxCoordTailProb_def]

/-- On a probability space, `maxCoordTailProb μ x U ≤ 1`. -/
lemma maxCoordTailProb_le_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Fin p → Fin n → Ω → ℝ) (U : ℝ) :
    maxCoordTailProb μ x U ≤ 1 := by
  rw [maxCoordTailProb_le_iff]
  intro i
  calc μ.real {ω | U ≤ |sampleMean x i ω|} ≤ μ.real univ :=
        measureReal_mono (subset_univ _) (measure_ne_top μ _)
    _ = 1 := probReal_univ

/-- When `maxCoordTailProb μ x U = 0`, every coordinate tail probability vanishes. -/
lemma prob_abs_sampleMean_eq_zero_of_maxCoordTailProb_eq_zero {μ : Measure Ω}
    {x : Fin p → Fin n → Ω → ℝ} {U : ℝ} (h0 : maxCoordTailProb μ x U = 0) (i : Fin p) :
    μ.real {ω | U ≤ |sampleMean x i ω|} = 0 :=
  le_antisymm ((prob_abs_sampleMean_le_maxCoordTailProb μ x U i).trans_eq h0) measureReal_nonneg

/-- If every coordinate tail probability vanishes (`maxCoordTailProb μ x U = 0`), then
$\mathbb{P}(\max_i |\bar{x}_{i,n}| \ge \mathcal{U}) = 0$. -/
theorem prob_max_abs_ge_eq_zero_of_tail_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {x : Fin p → Fin n → Ω → ℝ} {U : ℝ} (h0 : maxCoordTailProb μ x U = 0) :
    μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)} = 0 := by
  have hsub : {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)} ⊆
      ⋃ i : Fin p, {ω | U ≤ |sampleMean x i ω|} := by
    intro ω hω
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin p ↦ |sampleMean x i ω|)
    change U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω) at hω
    rw [coordMaxAbs_def, hi₀] at hω
    exact mem_iUnion.mpr ⟨i₀, hω⟩
  apply le_antisymm _ measureReal_nonneg
  calc μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)}
      ≤ μ.real (⋃ i : Fin p, {ω | U ≤ |sampleMean x i ω|}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ i : Fin p, μ.real {ω | U ≤ |sampleMean x i ω|} :=
        measureReal_iUnion_fintype_le _
    _ = 0 := by
        simp only [prob_abs_sampleMean_eq_zero_of_maxCoordTailProb_eq_zero h0,
          Finset.sum_const_zero]

end TailProb

/-! ### 2. Base Log-Exp Tail Inequality -/

section LogExpBase

variable {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ} [NeZero p]

omit [NeZero p] in
private lemma aemeasurable_sampleMean {μ : Measure Ω} {x : Fin p → Fin n → Ω → ℝ}
    (hx : ∀ i t, AEMeasurable (x i t) μ) (i : Fin p) :
    AEMeasurable (sampleMean x i) μ := by
  have hsum : AEMeasurable (fun ω ↦ ∑ t : Fin n, x i t ω) μ :=
    Finset.aemeasurable_fun_sum Finset.univ fun t _ ↦ hx i t
  exact hsum.const_mul (n : ℝ)⁻¹

private lemma aemeasurable_coordMaxAbs_sampleMean {μ : Measure Ω} {x : Fin p → Fin n → Ω → ℝ}
    (hx : ∀ i t, AEMeasurable (x i t) μ) :
    AEMeasurable (fun ω ↦ coordMaxAbs (fun i ↦ sampleMean x i ω)) μ := by
  have haux : ∀ (s : Finset (Fin p)) (hs : s.Nonempty),
      AEMeasurable (fun ω ↦ s.sup' hs (fun i ↦ |sampleMean x i ω|)) μ := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i =>
      simpa using (aemeasurable_sampleMean hx i).norm
    | cons i s hi hs ih =>
      have hsup : (fun ω ↦ (Finset.cons i s hi).sup' (Finset.cons_nonempty hi)
          (fun j ↦ |sampleMean x j ω|)) =
          fun ω ↦ |sampleMean x i ω| ⊔ s.sup' hs (fun j ↦ |sampleMean x j ω|) := by
        ext ω
        exact Finset.sup'_cons hs (fun j ↦ |sampleMean x j ω|)
      rw [hsup]
      exact (aemeasurable_sampleMean hx i).norm.sup ih
  simpa [coordMaxAbs_def] using haux Finset.univ Finset.univ_nonempty

private lemma nullMeasurableSet_coordMaxAbs_sampleMean_ge {μ : Measure Ω}
    {x : Fin p → Fin n → Ω → ℝ} (hx : ∀ i t, AEMeasurable (x i t) μ) (U : ℝ) :
    NullMeasurableSet {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)} μ :=
  (aemeasurable_coordMaxAbs_sampleMean hx).nullMeasurable measurableSet_Ici

omit [NeZero p] in
private lemma integral_exp_mul_indicator {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set Ω} (hs : NullMeasurableSet s μ) (lam : ℝ) :
    ∫ ω, Real.exp (lam * s.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ =
      1 + (Real.exp lam - 1) * μ.real s := by
  let t : Set Ω := toMeasurable μ s
  have ht : MeasurableSet t := measurableSet_toMeasurable μ s
  have hst : t =ᵐ[μ] s := hs.toMeasurable_ae_eq
  have hreal : μ.real t = μ.real s := measureReal_congr hst
  have hae : (fun ω ↦ Real.exp (lam * s.indicator (fun _ ↦ (1 : ℝ)) ω)) =ᵐ[μ]
      fun ω ↦ t.indicator (fun _ ↦ Real.exp lam) ω + tᶜ.indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hst] with ω hω
    by_cases hωs : ω ∈ s
    · have hωt : ω ∈ t := hω.mpr hωs
      simp [hωs, hωt]
    · have hωt : ω ∉ t := fun h ↦ hωs (hω.mp h)
      simp [hωs, hωt]
  rw [integral_congr_ae hae,
    integral_add ((integrable_const (Real.exp lam)).indicator ht)
      ((integrable_const (1 : ℝ)).indicator ht.compl),
    integral_indicator_const (Real.exp lam) ht,
    integral_indicator_const (1 : ℝ) ht.compl,
    probReal_compl_eq_one_sub ht, hreal]
  simp only [smul_eq_mul, mul_one]
  ring

omit [NeZero p] in
private lemma mul_le_log_one_add_exp_sub_one_mul {lam t : ℝ} (hlam : 0 < lam)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    lam * t ≤ Real.log (1 + (Real.exp lam - 1) * t) := by
  have hexp_gt : 1 < Real.exp lam := Real.one_lt_exp_iff.mpr hlam
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ lam) h1t ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hlin : (1 - t) + t * Real.exp lam = 1 + (Real.exp lam - 1) * t := by ring
  rw [hlin, mul_comm t lam] at hconv
  have hpos : 0 < 1 + (Real.exp lam - 1) * t := by nlinarith
  calc lam * t = Real.log (Real.exp (lam * t)) := (Real.log_exp _).symm
    _ ≤ Real.log (1 + (Real.exp lam - 1) * t) :=
        Real.log_le_log (Real.exp_pos _) hconv

/-- Base log-exp concentration inequality (`\label{PP}`, Eq. (A.3)): for any $\lambda > 0$,
$$\mathbb{P}\Big(\max_{1 \le i \le p} |\bar{x}_{i,n}| \ge \mathcal{U}\Big) \le
\frac{\ln(p)}{\lambda} + \frac{e^\lambda}{\lambda} \bar{\mathbb{P}}_{\mathcal{U}}.$$ -/
theorem prob_max_abs_ge_le_log_exp {μ : Measure Ω} [IsProbabilityMeasure μ]
    (x : Fin p → Fin n → Ω → ℝ) (hx : ∀ i t, AEMeasurable (x i t) μ)
    (U : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)} ≤
      Real.log p / lam + Real.exp lam * maxCoordTailProb μ x U / lam := by
  set s : Set Ω := {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)}
  set P : ℝ := μ.real s
  set Pbar : ℝ := maxCoordTailProb μ x U
  have hs : NullMeasurableSet s μ := nullMeasurableSet_coordMaxAbs_sampleMean_ge hx U
  have hP0 : 0 ≤ P := measureReal_nonneg
  have hP1 : P ≤ 1 := by
    calc P ≤ μ.real univ := measureReal_mono (subset_univ _) (measure_ne_top μ _)
      _ = 1 := probReal_univ
  have hPbar0 : 0 ≤ Pbar := maxCoordTailProb_nonneg μ x U
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (NeZero.pos p))
  have hsub : s ⊆ ⋃ i : Fin p, {ω | U ≤ |sampleMean x i ω|} := by
    intro ω hω
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin p ↦ |sampleMean x i ω|)
    change U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω) at hω
    rw [coordMaxAbs_def, hi₀] at hω
    exact mem_iUnion.mpr ⟨i₀, hω⟩
  have hunion : P ≤ (p : ℝ) * Pbar := by
    calc P ≤ μ.real (⋃ i : Fin p, {ω | U ≤ |sampleMean x i ω|}) :=
          measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ ∑ i : Fin p, μ.real {ω | U ≤ |sampleMean x i ω|} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin p, Pbar :=
          Finset.sum_le_sum fun i _ ↦ prob_abs_sampleMean_le_maxCoordTailProb μ x U i
      _ = (p : ℝ) * Pbar := by simp
  have hexp_gt : 1 < Real.exp lam := Real.one_lt_exp_iff.mpr hlam
  have h1pos : 0 < 1 + (Real.exp lam - 1) * P := by nlinarith
  have h2pos : 0 < 1 + Real.exp lam * Pbar := by positivity
  have hint_eq := integral_exp_mul_indicator hs lam
  have hmgf_le : 1 + (Real.exp lam - 1) * P ≤ (p : ℝ) * (1 + Real.exp lam * Pbar) := by
    calc 1 + (Real.exp lam - 1) * P
        ≤ (p : ℝ) + (Real.exp lam - 1) * ((p : ℝ) * Pbar) :=
          add_le_add hp_ge_one (mul_le_mul_of_nonneg_left hunion (by linarith))
      _ = (p : ℝ) * (1 + (Real.exp lam - 1) * Pbar) := by ring
      _ ≤ (p : ℝ) * (1 + Real.exp lam * Pbar) := by
          gcongr
          linarith
  have hlog_one_add : Real.log (1 + Real.exp lam * Pbar) ≤ Real.exp lam * Pbar :=
    (Real.log_le_sub_one_of_pos h2pos).trans_eq (by ring)
  have hlog_step : lam * P ≤ Real.log p + Real.exp lam * Pbar := by
    calc lam * P ≤ Real.log (1 + (Real.exp lam - 1) * P) :=
          mul_le_log_one_add_exp_sub_one_mul hlam hP0 hP1
      _ = Real.log (∫ ω, Real.exp (lam * s.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ) := by
          rw [hint_eq]
      _ ≤ Real.log ((p : ℝ) * (1 + Real.exp lam * Pbar)) := by
          rw [hint_eq]
          exact Real.log_le_log h1pos hmgf_le
      _ = Real.log p + Real.log (1 + Real.exp lam * Pbar) :=
          Real.log_mul hp_pos.ne' h2pos.ne'
      _ ≤ Real.log p + Real.exp lam * Pbar :=
          add_le_add le_rfl hlog_one_add
  rw [← add_div, le_div_iff₀' hlam]
  exact hlog_step

end LogExpBase

/-! ### 3. Lemma 2.3(a): General Tail Bound -/

section ClaimA

variable {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ} [NeZero p]

/-- Lemma 2.3(a) (`\label{lm:concen}`): when
$0 < \bar{\mathbb{P}}_{\mathcal{U}} < \ln(p)$,
$$\mathbb{P}\Big(\max_{1 \le i \le p} |\bar{x}_{i,n}| \ge \mathcal{U}\Big) \le
\frac{2\ln(p)}{\ln(\bar{\mathbb{P}}_{\mathcal{U}}^{-1}\ln(p))}.$$ -/
theorem prob_max_abs_ge_claim_a {μ : Measure Ω} [IsProbabilityMeasure μ]
    (x : Fin p → Fin n → Ω → ℝ) (hx : ∀ i t, AEMeasurable (x i t) μ) (U : ℝ)
    (hpos : 0 < maxCoordTailProb μ x U) (hlt : maxCoordTailProb μ x U < Real.log p) :
    μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)} ≤
      2 * Real.log p / Real.log ((maxCoordTailProb μ x U)⁻¹ * Real.log p) := by
  set Pbar : ℝ := maxCoordTailProb μ x U
  have hratio_gt_one : 1 < Pbar⁻¹ * Real.log p := by
    calc (1 : ℝ) = Pbar⁻¹ * Pbar := (inv_mul_cancel₀ hpos.ne').symm
      _ < Pbar⁻¹ * Real.log p := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hpos)
  set lam : ℝ := Real.log (Pbar⁻¹ * Real.log p)
  have hlam : 0 < lam := Real.log_pos hratio_gt_one
  have hexp_lam : Real.exp lam = Pbar⁻¹ * Real.log p :=
    Real.exp_log (zero_lt_one.trans hratio_gt_one)
  have hexp_mul : Real.exp lam * Pbar = Real.log p := by
    rw [hexp_lam, mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul]
  calc μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)}
      ≤ Real.log p / lam + Real.exp lam * Pbar / lam :=
        prob_max_abs_ge_le_log_exp x hx U hlam
    _ = Real.log p / lam + Real.log p / lam := by rw [hexp_mul]
    _ = 2 * Real.log p / lam := by ring

end ClaimA

/-! ### 4. Lemma 2.3(b): $\mathcal{L}_q$-Moment Bound -/

section ClaimB

variable {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ} [NeZero p]

/-- Maximum $q$-th absolute moment of the coordinate-wise sample mean
$\max_{1 \le i \le p} \mathbb{E}[|\bar{x}_{i,n}|^q]$. -/
@[expose] def maxCoordMoment (μ : Measure Ω) (x : Fin p → Fin n → Ω → ℝ) (q : ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty
    (fun i : Fin p ↦ ∫ ω, |sampleMean x i ω| ^ q ∂μ)

/-- Definitional unfolding of `maxCoordMoment`. -/
lemma maxCoordMoment_def (μ : Measure Ω) (x : Fin p → Fin n → Ω → ℝ) (q : ℝ) :
    maxCoordMoment μ x q =
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun i : Fin p ↦ ∫ ω, |sampleMean x i ω| ^ q ∂μ) := rfl

/-- Nonnegativity of `maxCoordMoment`. -/
lemma maxCoordMoment_nonneg (μ : Measure Ω) (x : Fin p → Fin n → Ω → ℝ) (q : ℝ) :
    0 ≤ maxCoordMoment μ x q := by
  obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := Fin p)
  have hint0 : 0 ≤ ∫ ω, |sampleMean x i₀ ω| ^ q ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q
  exact hint0.trans (Finset.le_sup' (fun i : Fin p ↦ ∫ ω, |sampleMean x i ω| ^ q ∂μ) hi₀)

/-- Every coordinate $q$-th moment is bounded above by `maxCoordMoment`. -/
lemma integral_abs_sampleMean_rpow_le_maxCoordMoment (μ : Measure Ω)
    (x : Fin p → Fin n → Ω → ℝ) (q : ℝ) (i : Fin p) :
    ∫ ω, |sampleMean x i ω| ^ q ∂μ ≤ maxCoordMoment μ x q :=
  Finset.le_sup' (fun j : Fin p ↦ ∫ ω, |sampleMean x j ω| ^ q ∂μ) (Finset.mem_univ i)

/-- Characterization
`maxCoordMoment μ x q ≤ c ↔ ∀ i, ∫ ω, |sampleMean x i ω| ^ q ∂μ ≤ c`. -/
@[simp, grind =] lemma maxCoordMoment_le_iff (μ : Measure Ω)
    (x : Fin p → Fin n → Ω → ℝ) (q c : ℝ) :
    maxCoordMoment μ x q ≤ c ↔ ∀ i : Fin p, ∫ ω, |sampleMean x i ω| ^ q ∂μ ≤ c := by
  simp [maxCoordMoment_def]

/-- Markov's inequality bound on `maxCoordTailProb`:
$\bar{\mathbb{P}}_{\mathcal{U}} \le \mathcal{U}^{-q}
\max_{1 \le i \le p} \mathbb{E}[|\bar{x}_{i,n}|^q]$
for $q > 0$ and $\mathcal{U} > 0$. -/
lemma maxCoordTailProb_le_rpow_mul_maxCoordMoment {μ : Measure Ω} [IsFiniteMeasure μ]
    {x : Fin p → Fin n → Ω → ℝ} {U q : ℝ} (hU : 0 < U) (hq : 0 < q)
    (hint : ∀ i : Fin p, Integrable (fun ω ↦ |sampleMean x i ω| ^ q) μ) :
    maxCoordTailProb μ x U ≤ U ^ (-q) * maxCoordMoment μ x q := by
  rw [maxCoordTailProb_le_iff]
  intro i
  have hUq_pos : 0 < U ^ q := Real.rpow_pos_of_pos hU q
  have hsub : {ω | U ≤ |sampleMean x i ω|} ⊆ {ω | U ^ q ≤ |sampleMean x i ω| ^ q} :=
    fun _ hω ↦ Real.rpow_le_rpow hU.le hω hq.le
  have hmarkov : U ^ q * μ.real {ω | U ≤ |sampleMean x i ω|} ≤ maxCoordMoment μ x q := by
    calc U ^ q * μ.real {ω | U ≤ |sampleMean x i ω|}
        ≤ U ^ q * μ.real {ω | U ^ q ≤ |sampleMean x i ω| ^ q} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top μ _)) hUq_pos.le
      _ ≤ ∫ ω, |sampleMean x i ω| ^ q ∂μ :=
          mul_meas_ge_le_integral_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
            (hint i) (U ^ q)
      _ ≤ maxCoordMoment μ x q :=
          integral_abs_sampleMean_rpow_le_maxCoordMoment μ x q i
  have hneg_mul : U ^ (-q) * U ^ q = 1 := by
    rw [← Real.rpow_add hU, neg_add_cancel, Real.rpow_zero]
  calc μ.real {ω | U ≤ |sampleMean x i ω|}
      = U ^ (-q) * (U ^ q * μ.real {ω | U ≤ |sampleMean x i ω|}) := by
        rw [← mul_assoc, hneg_mul, one_mul]
    _ ≤ U ^ (-q) * maxCoordMoment μ x q :=
        mul_le_mul_of_nonneg_left hmarkov (Real.rpow_nonneg hU.le (-q))

/-- Lemma 2.3(b) (`\label{lm:concen}`): for $q > 0$ and $\mathcal{U} > 0$, when
$0 < \mathcal{U}^{-q}\max_i \mathbb{E}|\bar{x}_{i,n}|^q < \ln(p)$,
$$\mathbb{P}\Big(\max_{1 \le i \le p} |\bar{x}_{i,n}| \ge \mathcal{U}\Big) \le
\frac{2\ln(p)}{\ln(\mathcal{U}^q [\max_i \mathbb{E}|\bar{x}_{i,n}|^q]^{-1}\ln(p))}.$$ -/
theorem prob_max_abs_ge_claim_b {μ : Measure Ω} [IsProbabilityMeasure μ]
    (x : Fin p → Fin n → Ω → ℝ) (hx : ∀ i t, AEMeasurable (x i t) μ)
    {U q : ℝ} (hU : 0 < U) (hq : 0 < q)
    (hint : ∀ i : Fin p, Integrable (fun ω ↦ |sampleMean x i ω| ^ q) μ)
    (hmom_pos : 0 < U ^ (-q) * maxCoordMoment μ x q)
    (hmom_lt : U ^ (-q) * maxCoordMoment μ x q < Real.log p) :
    μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)} ≤
      2 * Real.log p / Real.log (U ^ q * (maxCoordMoment μ x q)⁻¹ * Real.log p) := by
  set M : ℝ := maxCoordMoment μ x q
  set B : ℝ := U ^ (-q) * M
  set Pbar : ℝ := maxCoordTailProb μ x U
  have hlogp_pos : 0 < Real.log p := hmom_pos.trans hmom_lt
  have hB_inv : B⁻¹ = U ^ q * M⁻¹ := by
    simp only [B, mul_inv, Real.rpow_neg hU.le, inv_inv]
  have hB_ratio_gt_one : 1 < B⁻¹ * Real.log p := by
    calc (1 : ℝ) = B⁻¹ * B := (inv_mul_cancel₀ hmom_pos.ne').symm
      _ < B⁻¹ * Real.log p := mul_lt_mul_of_pos_left hmom_lt (inv_pos.mpr hmom_pos)
  have hB_log_pos : 0 < Real.log (B⁻¹ * Real.log p) := Real.log_pos hB_ratio_gt_one
  have hPbar_le_B : Pbar ≤ B := maxCoordTailProb_le_rpow_mul_maxCoordMoment hU hq hint
  rcases eq_or_lt_of_le (maxCoordTailProb_nonneg μ x U) with hPbar0 | hPbar_pos
  · rw [prob_max_abs_ge_eq_zero_of_tail_zero hPbar0.symm, ← hB_inv]
    exact div_nonneg (mul_nonneg zero_le_two hlogp_pos.le) hB_log_pos.le
  · have hPbar_lt : Pbar < Real.log p := hPbar_le_B.trans_lt hmom_lt
    have hinv_le : B⁻¹ ≤ Pbar⁻¹ := inv_anti₀ hPbar_pos hPbar_le_B
    have hmul_le : B⁻¹ * Real.log p ≤ Pbar⁻¹ * Real.log p :=
      mul_le_mul_of_nonneg_right hinv_le hlogp_pos.le
    have hlog_le : Real.log (B⁻¹ * Real.log p) ≤ Real.log (Pbar⁻¹ * Real.log p) :=
      Real.log_le_log (zero_lt_one.trans hB_ratio_gt_one) hmul_le
    calc μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)}
        ≤ 2 * Real.log p / Real.log (Pbar⁻¹ * Real.log p) :=
          prob_max_abs_ge_claim_a x hx U hPbar_pos hPbar_lt
      _ ≤ 2 * Real.log p / Real.log (B⁻¹ * Real.log p) :=
          div_le_div_of_nonneg_left (mul_nonneg zero_le_two hlogp_pos.le) hB_log_pos hlog_le
      _ = 2 * Real.log p / Real.log (U ^ q * M⁻¹ * Real.log p) := by
          rw [hB_inv]

end ClaimB

/-! ### 5. Lemma 2.3(c): Stretched-Exponential Tail Bound -/

section ClaimC

variable {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ} [NeZero p]

/-- Lemma 2.3(c) (`\label{lm:concen}`), explicit-constant form: for $n \ge 1$, $\mathcal{U} > 0$,
$a, b, \gamma > 0$, $\phi \in (0, \gamma)$, $p > e$, and $C_0 > 0$, if
$\mathbb{P}(|\bar{x}_{i,n}| \ge \mathcal{U}) \le a \exp(-b n^\gamma \mathcal{U}^\gamma)$ for all $i$
and $\ln(p) \le C_0 \exp(b n^{\gamma - \phi} \mathcal{U}^{\gamma - \phi})$, then
$$\mathbb{P}\Big(\max_{1 \le i \le p} |\bar{x}_{i,n}| \ge \mathcal{U}\Big) \le
\left(1 + \frac{a\, C_0^{n^\phi \mathcal{U}^\phi}}{\ln(p)}\right)
\frac{\ln(p)}{n^\phi \mathcal{U}^\phi \ln(\ln p)}.$$ -/
theorem prob_max_abs_ge_claim_c_of_const {μ : Measure Ω} [IsProbabilityMeasure μ]
    (x : Fin p → Fin n → Ω → ℝ) (hx : ∀ i t, AEMeasurable (x i t) μ)
    {U a b γ φ C₀ : ℝ} (hn : 1 ≤ n) (hU : 0 < U) (ha : 0 < a) (hb : 0 < b)
    (hγ : 0 < γ) (hφ : 0 < φ) (hφγ : φ < γ) (hp : Real.exp 1 < (p : ℝ)) (hC₀ : 0 < C₀)
    (htail : ∀ i : Fin p, μ.real {ω | U ≤ |sampleMean x i ω|} ≤
      a * Real.exp (-b * (n : ℝ) ^ γ * U ^ γ))
    (hdim : Real.log p ≤ C₀ * Real.exp (b * (n : ℝ) ^ (γ - φ) * U ^ (γ - φ))) :
    μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)} ≤
      (1 + a * C₀ ^ ((n : ℝ) ^ φ * U ^ φ) / Real.log p) *
        (Real.log p / ((n : ℝ) ^ φ * U ^ φ * Real.log (Real.log p))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogp_gt_one : 1 < Real.log p := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log p := Real.log_lt_log (Real.exp_pos 1) hp
  have hlogp_pos : 0 < Real.log p := zero_lt_one.trans hlogp_gt_one
  have hloglogp_pos : 0 < Real.log (Real.log p) := Real.log_pos hlogp_gt_one
  set A : ℝ := (n : ℝ) ^ φ * U ^ φ
  set B : ℝ := (n : ℝ) ^ (γ - φ) * U ^ (γ - φ)
  have hA_nonneg : 0 ≤ A :=
    mul_nonneg (Real.rpow_nonneg hn_pos.le φ) (Real.rpow_nonneg hU.le φ)
  have hA_pos : 0 < A := mul_pos (Real.rpow_pos_of_pos hn_pos φ) (Real.rpow_pos_of_pos hU φ)
  have hγφ_nonneg : 0 ≤ γ - φ := sub_nonneg.mpr hφγ.le
  have hAB : A * B = (n : ℝ) ^ γ * U ^ γ := by
    calc A * B = ((n : ℝ) ^ φ * (n : ℝ) ^ (γ - φ)) * (U ^ φ * U ^ (γ - φ)) := by
          dsimp [A, B]; ring
      _ = (n : ℝ) ^ (φ + (γ - φ)) * U ^ (φ + (γ - φ)) := by
          rw [← Real.rpow_add_of_nonneg hn_pos.le hφ.le hγφ_nonneg,
            ← Real.rpow_add_of_nonneg hU.le hφ.le hγφ_nonneg]
      _ = (n : ℝ) ^ γ * U ^ γ := by
          rw [add_sub_cancel]
  set lam : ℝ := A * Real.log (Real.log p)
  have hlam : 0 < lam := mul_pos hA_pos hloglogp_pos
  have hexp_lam : Real.exp lam = (Real.log p) ^ A := by
    calc Real.exp lam = Real.exp (Real.log (Real.log p) * A) := by
          dsimp [lam]; rw [mul_comm]
      _ = (Real.exp (Real.log (Real.log p))) ^ A := Real.exp_mul _ _
      _ = (Real.log p) ^ A := by rw [Real.exp_log hlogp_pos]
  have hdim' : Real.log p ≤ C₀ * Real.exp (b * B) := by
    simpa [B, mul_assoc] using hdim
  have hlogp_rpow_le : (Real.log p) ^ A ≤ C₀ ^ A * Real.exp (b * (n : ℝ) ^ γ * U ^ γ) := by
    calc (Real.log p) ^ A
        ≤ (C₀ * Real.exp (b * B)) ^ A :=
          Real.rpow_le_rpow hlogp_pos.le hdim' hA_nonneg
      _ = C₀ ^ A * (Real.exp (b * B)) ^ A :=
          Real.mul_rpow hC₀.le (Real.exp_pos _).le
      _ = C₀ ^ A * Real.exp ((b * B) * A) := by
          rw [← Real.exp_mul (b * B) A]
      _ = C₀ ^ A * Real.exp (b * (n : ℝ) ^ γ * U ^ γ) := by
          have harg : (b * B) * A = b * (n : ℝ) ^ γ * U ^ γ := by
            calc (b * B) * A = b * (A * B) := by ring
              _ = b * ((n : ℝ) ^ γ * U ^ γ) := by rw [hAB]
              _ = b * (n : ℝ) ^ γ * U ^ γ := by ring
          rw [harg]
  have hPbar_le : maxCoordTailProb μ x U ≤ a * Real.exp (-b * (n : ℝ) ^ γ * U ^ γ) :=
    (maxCoordTailProb_le_iff μ x U _).mpr htail
  have hnγ_ge_one : 1 ≤ (n : ℝ) ^ γ :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hn) hγ.le
  have hexp_cancel : Real.exp (b * (n : ℝ) ^ γ * U ^ γ) *
      Real.exp (-b * (n : ℝ) ^ γ * U ^ γ) = 1 := by
    rw [← Real.exp_add]
    have hzero : b * (n : ℝ) ^ γ * U ^ γ + -b * (n : ℝ) ^ γ * U ^ γ = 0 := by ring
    rw [hzero, Real.exp_zero]
  have hprod_le : Real.exp lam * maxCoordTailProb μ x U ≤ a * C₀ ^ A := by
    calc Real.exp lam * maxCoordTailProb μ x U
        ≤ (Real.log p) ^ A * (a * Real.exp (-b * (n : ℝ) ^ γ * U ^ γ)) := by
          rw [hexp_lam]
          exact mul_le_mul_of_nonneg_left hPbar_le (Real.rpow_nonneg hlogp_pos.le A)
      _ ≤ (C₀ ^ A * Real.exp (b * (n : ℝ) ^ γ * U ^ γ)) *
            (a * Real.exp (-b * (n : ℝ) ^ γ * U ^ γ)) :=
          mul_le_mul_of_nonneg_right hlogp_rpow_le
            (mul_nonneg ha.le (Real.exp_pos _).le)
      _ = (a * C₀ ^ A) *
            (Real.exp (b * (n : ℝ) ^ γ * U ^ γ) * Real.exp (-b * (n : ℝ) ^ γ * U ^ γ)) := by
          have hpos_b : 0 < b := hb
          have hnγ_pos : 0 < (n : ℝ) ^ γ := zero_lt_one.trans_le hnγ_ge_one
          linarith [show (C₀ ^ A * Real.exp (b * (n : ℝ) ^ γ * U ^ γ)) *
              (a * Real.exp (-b * (n : ℝ) ^ γ * U ^ γ)) =
              (a * C₀ ^ A) *
                (Real.exp (b * (n : ℝ) ^ γ * U ^ γ) * Real.exp (-b * (n : ℝ) ^ γ * U ^ γ)) by ring,
            hpos_b, hnγ_pos]
      _ = a * C₀ ^ A := by rw [hexp_cancel, mul_one]
  calc μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)}
      ≤ Real.log p / lam + Real.exp lam * maxCoordTailProb μ x U / lam :=
        prob_max_abs_ge_le_log_exp x hx U hlam
    _ ≤ Real.log p / lam + (a * C₀ ^ A) / lam :=
        add_le_add le_rfl (div_le_div_of_nonneg_right hprod_le hlam.le)
    _ = (1 + a * C₀ ^ A / Real.log p) * (Real.log p / lam) := by
        field_simp [hlogp_pos.ne', hlam.ne']

/-- Lemma 2.3(c) (`\label{lm:concen}`) for any sub-unit dimension constant $0 < C_0 \le 1$:
when $\ln(p) \le C_0 \exp(b n^{\gamma - \phi} \mathcal{U}^{\gamma - \phi})$,
$$\mathbb{P}\Big(\max_{1 \le i \le p} |\bar{x}_{i,n}| \ge \mathcal{U}\Big) \le
\frac{(1 + a)\ln(p)}{n^\phi \mathcal{U}^\phi \ln(\ln p)}.$$ -/
theorem prob_max_abs_ge_claim_c_of_le_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    (x : Fin p → Fin n → Ω → ℝ) (hx : ∀ i t, AEMeasurable (x i t) μ)
    {U a b γ φ C₀ : ℝ} (hn : 1 ≤ n) (hU : 0 < U) (ha : 0 < a) (hb : 0 < b)
    (hγ : 0 < γ) (hφ : 0 < φ) (hφγ : φ < γ) (hp : Real.exp 1 < (p : ℝ))
    (hC₀_pos : 0 < C₀) (hC₀_le : C₀ ≤ 1)
    (htail : ∀ i : Fin p, μ.real {ω | U ≤ |sampleMean x i ω|} ≤
      a * Real.exp (-b * (n : ℝ) ^ γ * U ^ γ))
    (hdim : Real.log p ≤ C₀ * Real.exp (b * (n : ℝ) ^ (γ - φ) * U ^ (γ - φ))) :
    μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)} ≤
      (1 + a) * (Real.log p / ((n : ℝ) ^ φ * U ^ φ * Real.log (Real.log p))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogp_gt_one : 1 < Real.log p := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log p := Real.log_lt_log (Real.exp_pos 1) hp
  have hlogp_pos : 0 < Real.log p := zero_lt_one.trans hlogp_gt_one
  have hloglogp_pos : 0 < Real.log (Real.log p) := Real.log_pos hlogp_gt_one
  have hA_nonneg : 0 ≤ (n : ℝ) ^ φ * U ^ φ :=
    mul_nonneg (Real.rpow_nonneg hn_pos.le φ) (Real.rpow_nonneg hU.le φ)
  have hdenom_pos : 0 < (n : ℝ) ^ φ * U ^ φ * Real.log (Real.log p) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hn_pos φ) (Real.rpow_pos_of_pos hU φ)) hloglogp_pos
  have hC₀_rpow : C₀ ^ ((n : ℝ) ^ φ * U ^ φ) ≤ 1 :=
    Real.rpow_le_one hC₀_pos.le hC₀_le hA_nonneg
  have hcoeff : 1 + a * C₀ ^ ((n : ℝ) ^ φ * U ^ φ) / Real.log p ≤ 1 + a := by
    have h1 : a * C₀ ^ ((n : ℝ) ^ φ * U ^ φ) ≤ a := by
      simpa using mul_le_mul_of_nonneg_left hC₀_rpow ha.le
    have h2 : a * C₀ ^ ((n : ℝ) ^ φ * U ^ φ) / Real.log p ≤ a :=
      (div_le_iff₀ hlogp_pos).mpr (h1.trans (le_mul_of_one_le_right ha.le hlogp_gt_one.le))
    linarith
  calc μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)}
      ≤ (1 + a * C₀ ^ ((n : ℝ) ^ φ * U ^ φ) / Real.log p) *
          (Real.log p / ((n : ℝ) ^ φ * U ^ φ * Real.log (Real.log p))) :=
        prob_max_abs_ge_claim_c_of_const x hx hn hU ha hb hγ hφ hφγ hp hC₀_pos htail hdim
    _ ≤ (1 + a) * (Real.log p / ((n : ℝ) ^ φ * U ^ φ * Real.log (Real.log p))) :=
        mul_le_mul_of_nonneg_right hcoeff (div_nonneg hlogp_pos.le hdenom_pos.le)

/-- Lemma 2.3(c) (`\label{lm:concen}`): for $n \ge 1$, $\mathcal{U} > 0$, $a, b, \gamma > 0$,
$\phi \in (0, \gamma)$, and $p > e$, if
$\mathbb{P}(|\bar{x}_{i,n}| \ge \mathcal{U}) \le a \exp(-b n^\gamma \mathcal{U}^\gamma)$ for all $i$
and $\ln(p) \le \exp(b n^{\gamma - \phi} \mathcal{U}^{\gamma - \phi})$, then
$$\mathbb{P}\Big(\max_{1 \le i \le p} |\bar{x}_{i,n}| \ge \mathcal{U}\Big) \le
\frac{(1 + a)\ln(p)}{n^\phi \mathcal{U}^\phi \ln(\ln p)}.$$ -/
theorem prob_max_abs_ge_claim_c {μ : Measure Ω} [IsProbabilityMeasure μ]
    (x : Fin p → Fin n → Ω → ℝ) (hx : ∀ i t, AEMeasurable (x i t) μ)
    {U a b γ φ : ℝ} (hn : 1 ≤ n) (hU : 0 < U) (ha : 0 < a) (hb : 0 < b)
    (hγ : 0 < γ) (hφ : 0 < φ) (hφγ : φ < γ) (hp : Real.exp 1 < (p : ℝ))
    (htail : ∀ i : Fin p, μ.real {ω | U ≤ |sampleMean x i ω|} ≤
      a * Real.exp (-b * (n : ℝ) ^ γ * U ^ γ))
    (hdim : Real.log p ≤ Real.exp (b * (n : ℝ) ^ (γ - φ) * U ^ (γ - φ))) :
    μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)} ≤
      (1 + a) * (Real.log p / ((n : ℝ) ^ φ * U ^ φ * Real.log (Real.log p))) :=
  prob_max_abs_ge_claim_c_of_le_one x hx hn hU ha hb hγ hφ hφγ hp zero_lt_one le_rfl
    htail (by simpa using hdim)

end ClaimC

end Papers.arxiv_2506_00547
