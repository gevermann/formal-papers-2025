module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Ruizhi Zhang, "Sequential Change
   Detection With Differential Privacy", arXiv:2509.02768, https://arxiv.org/abs/2509.02768,
   DOI: https://doi.org/10.1109/tit.2025.3644744. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2509_02768.Defs

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Auxiliary Random-Walk Stopping Time and Renewal Overshoot (`arXiv:2509.02768`)

Sub-Gaussian LLR bridges, unclipped random-walk + Laplace noise stopping time `auxStop`,
exponential tail bounds, Wald's first identity expectation, Laplace noise Part I/II bounds, and
unit-interval potential-measure hitting bounds for Liyan Xie and Ruizhi Zhang, *Sequential Change
Detection with Differential Privacy* (`TIT_final.tex`,
`arXiv:2509.02768`).

## Main declarations

- `Papers.arxiv_2509_02768.integrable_llr_of_hasSubgaussianMGF`
- `Papers.arxiv_2509_02768.integrable_sq_llr_of_hasSubgaussianMGF`
- `Papers.arxiv_2509_02768.hasSubgaussianMGF_llr_of_bddAbove`
- `Papers.arxiv_2509_02768.auxPartialSum`, `Papers.arxiv_2509_02768.relaxedNoise`,
  `Papers.arxiv_2509_02768.auxStat`, `Papers.arxiv_2509_02768.auxStop`
- `Papers.arxiv_2509_02768.wald_auxStop`
- `Papers.arxiv_2509_02768.lintegral_relaxedNoise_stopped_le`
- `Papers.arxiv_2509_02768.tsum_measure_auxPartialSum_Ico_le`

## Source correspondence

From `TIT_final.tex`:

- Steps 1–3 of Theorem 3 and Corollary 2:
  `Papers.arxiv_2509_02768.auxStop`, `Papers.arxiv_2509_02768.wald_auxStop`,
  `Papers.arxiv_2509_02768.lintegral_relaxedNoise_stopped_le`,
  `Papers.arxiv_2509_02768.tsum_measure_auxPartialSum_Ico_le`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2509_02768

/-! ### Sub-Gaussian LLR bridges -/

section SubgaussianBridges

/-- If the centered log-likelihood ratio `ℓ - ∫ ℓ` has sub-Gaussian MGF under `μ₁`, then `ℓ` is
`μ₁`-integrable. -/
theorem integrable_llr_of_hasSubgaussianMGF {E : Type*} [MeasurableSpace E] {μ₁ : Measure E}
    [IsProbabilityMeasure μ₁] {ℓ : E → ℝ} {c : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁) :
    Integrable ℓ μ₁ := by
  have hadd := hsubG.integrable.add (integrable_const (∫ y, ℓ y ∂μ₁))
  exact hadd.congr (Eventually.of_forall fun x ↦ sub_add_cancel (ℓ x) (∫ y, ℓ y ∂μ₁))

/-- If the centered log-likelihood ratio `ℓ - ∫ ℓ` has sub-Gaussian MGF under `μ₁`, then `ℓ ^ 2`
is `μ₁`-integrable. -/
theorem integrable_sq_llr_of_hasSubgaussianMGF {E : Type*} [MeasurableSpace E] {μ₁ : Measure E}
    [IsProbabilityMeasure μ₁] {ℓ : E → ℝ} {c : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁) :
    Integrable (fun x ↦ ℓ x ^ 2) μ₁ := by
  have hadd := (hsubG.memLp 2).add (memLp_const (∫ y, ℓ y ∂μ₁))
  have hmem : MemLp ℓ 2 μ₁ :=
    hadd.ae_eq (Eventually.of_forall fun x ↦ sub_add_cancel (ℓ x) (∫ y, ℓ y ∂μ₁))
  exact hmem.integrable_sq

/-- A measurable log-likelihood ratio `ℓ` with bounded global sensitivity
`BddAbove (Set.range fun p : E × E ↦ |ℓ p.1 - ℓ p.2|)` satisfies `HasSubgaussianMGF` under any
probability measure `μ₁` with variance proxy `(llrSensitivity ℓ / 2) ^ 2`. -/
theorem hasSubgaussianMGF_llr_of_bddAbove {E : Type*} [MeasurableSpace E] {μ₁ : Measure E}
    [IsProbabilityMeasure μ₁] {ℓ : E → ℝ} (hℓ : Measurable ℓ)
    (hbdd : BddAbove (Set.range fun p : E × E ↦ |ℓ p.1 - ℓ p.2|)) :
    HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁)
      ⟨(llrSensitivity ℓ / 2) ^ 2, sq_nonneg _⟩ μ₁ := by
  have hne_E : (Set.univ : Set E).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
    have h1 := measure_univ (μ := μ₁)
    rw [h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨x₀, _⟩ := hne_E
  have hr_ne : (Set.range ℓ).Nonempty := ⟨ℓ x₀, ⟨x₀, rfl⟩⟩
  have h_up : BddAbove (Set.range ℓ) := ⟨ℓ x₀ + llrSensitivity ℓ, by
    rintro _ ⟨x, rfl⟩
    linarith [(le_abs_self (ℓ x - ℓ x₀)).trans (abs_sub_le_llrSensitivity hbdd x x₀)]⟩
  have h_lo : BddBelow (Set.range ℓ) := ⟨ℓ x₀ - llrSensitivity ℓ, by
    rintro _ ⟨x, rfl⟩
    linarith [(neg_le_abs (ℓ x - ℓ x₀)).trans (abs_sub_le_llrSensitivity hbdd x x₀)]⟩
  let a : ℝ := sInf (Set.range ℓ)
  let b : ℝ := sSup (Set.range ℓ)
  have hab_mem : ∀ᵐ x ∂μ₁, ℓ x ∈ Set.Icc a b :=
    Eventually.of_forall fun x ↦ ⟨csInf_le h_lo ⟨x, rfl⟩, le_csSup h_up ⟨x, rfl⟩⟩
  have h0 := hasSubgaussianMGF_of_mem_Icc hℓ.aemeasurable hab_mem
  have hab_le : a ≤ b := (csInf_le h_lo ⟨x₀, rfl⟩).trans (le_csSup h_up ⟨x₀, rfl⟩)
  have hba_le : b - a ≤ llrSensitivity ℓ := by
    have h_low : ∀ y : E, b - llrSensitivity ℓ ≤ ℓ y := fun y ↦ sub_le_iff_le_add.mpr <|
      csSup_le hr_ne fun _ ⟨x, hx⟩ ↦ hx ▸
        by linarith [(le_abs_self (ℓ x - ℓ y)).trans (abs_sub_le_llrSensitivity hbdd x y)]
    linarith [le_csInf hr_ne fun _ ⟨y, hy⟩ ↦ hy ▸ h_low y]
  have hc_le : ((‖b - a‖₊ / 2) ^ 2 : ℝ) ≤ (llrSensitivity ℓ / 2) ^ 2 := by
    have hnn : 0 ≤ b - a := sub_nonneg.mpr hab_le
    rw [coe_nnNorm, Real.norm_of_nonneg hnn]
    exact sq_le_sq' (by linarith [llrSensitivity_nonneg ℓ]) (by linarith)
  refine ⟨h0.integrable_exp_mul, fun t ↦ (h0.mgf_le t).trans ?_⟩
  have hle_exp : ((‖b - a‖₊ / 2) ^ 2 : ℝ) * t ^ 2 / 2 ≤
      ((⟨(llrSensitivity ℓ / 2) ^ 2, sq_nonneg _⟩ : ℝ≥0) : ℝ) * t ^ 2 / 2 := by
    change ((‖b - a‖₊ / 2) ^ 2 : ℝ) * t ^ 2 / 2 ≤ (llrSensitivity ℓ / 2) ^ 2 * t ^ 2 / 2
    gcongr
  exact Real.exp_le_exp.mpr hle_exp

end SubgaussianBridges

/-! ### Auxiliary random-walk stopping time and tail estimates -/

section AuxProcessAndTail

variable {E : Type*} [MeasurableSpace E]

private lemma natCast_eq_some_aux (m : ℕ) : (m : WithTop ℕ) = WithTop.some m := by
  induction m with
  | zero => rfl
  | succ k ih => rw [Nat.cast_succ, ih]; rfl

/-- Unclipped cumulative LLR partial sum $U_t = \sum_{j=0}^{t-1} \ell(X_j)$. -/
noncomputable def auxPartialSum {E : Type*} (ℓ : E → ℝ) (t : ℕ) (x : ℕ → E) : ℝ :=
  partialSumProcess (fun j (x' : ℕ → E) ↦ ℓ (x' j)) t x

@[simp] lemma auxPartialSum_zero {E : Type*} (ℓ : E → ℝ) (x : ℕ → E) :
    auxPartialSum ℓ 0 x = 0 := by
  simp [auxPartialSum, partialSumProcess_zero]

@[simp] lemma auxPartialSum_succ {E : Type*} (ℓ : E → ℝ) (t : ℕ) (x : ℕ → E) :
    auxPartialSum ℓ (t + 1) x = auxPartialSum ℓ t x + ℓ (x t) := by
  simp [auxPartialSum, partialSumProcess_succ]

/-- Warm-start Laplace noise sequence $Z_t^{(m_0)} = Z_t \mathbf{1}_{\{t > m_0\}}$ (`0` at `0`). -/
noncomputable def relaxedNoise (m₀ : ℕ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | k + 1, z => if m₀ < k + 1 then z k else 0

@[simp] lemma relaxedNoise_zero (m₀ : ℕ) (z : ℕ → ℝ) : relaxedNoise m₀ 0 z = 0 := by
  rw [relaxedNoise]

@[simp] lemma relaxedNoise_succ (m₀ k : ℕ) (z : ℕ → ℝ) :
    relaxedNoise m₀ (k + 1) z = if m₀ < k + 1 then z k else 0 := by
  rw [relaxedNoise]

/-- Unclipped relaxed DP-CUSUM process $U_t + Z_t^{(m_0)}$. -/
noncomputable def auxStat {E : Type*} (ℓ : E → ℝ) (m₀ t : ℕ) (p : (ℕ → E) × (ℕ → ℝ)) : ℝ :=
  auxPartialSum ℓ t p.1 + relaxedNoise m₀ t p.2

lemma auxStat_def {E : Type*} (ℓ : E → ℝ) (m₀ t : ℕ) (p : (ℕ → E) × (ℕ → ℝ)) :
    auxStat ℓ m₀ t p = auxPartialSum ℓ t p.1 + relaxedNoise m₀ t p.2 := by
  rw [auxStat]

/-- Auxiliary stopping time $\nu(m_0, \tilde b) = \inf\{t \ge 1 : U_t + Z_t^{(m_0)} \ge \tilde b\}$
in $\mathrm{WithTop}\,\mathbb{N}$. -/
noncomputable def auxStop {E : Type*} (ℓ : E → ℝ) (m₀ : ℕ) (btilde : ℝ)
    (p : (ℕ → E) × (ℕ → ℝ)) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 0 < t ∧ btilde ≤ auxStat ℓ m₀ t p})

omit [MeasurableSpace E] in
lemma auxStop_eq_hittingAfter (ℓ : E → ℝ) (m₀ : ℕ) (btilde : ℝ) :
    auxStop ℓ m₀ btilde = hittingAfter (auxStat ℓ m₀) (Set.Ici btilde) 1 := by
  classical
  funext p
  rw [auxStop, hittingAfter_def]
  simp only [mem_Ici]
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    refine le_antisymm ?_ (le_sInf ?_)
    · exact sInf_le ⟨sInf {i : ℕ | 1 ≤ i ∧ btilde ≤ auxStat ℓ m₀ i p}, Nat.sInf_mem ⟨j, hj⟩, rfl⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact WithTop.coe_le_coe.mpr (Nat.sInf_le hk)
  · have hemp : {t : ℕ | 0 < t ∧ btilde ≤ auxStat ℓ m₀ t p} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ h ⟨t, ht⟩
    simp [hemp]

omit [MeasurableSpace E] in
lemma one_le_auxStop (ℓ : E → ℝ) (m₀ : ℕ) (btilde : ℝ) (p : (ℕ → E) × (ℕ → ℝ)) :
    (1 : WithTop ℕ) ≤ auxStop ℓ m₀ btilde p := by
  rw [auxStop_eq_hittingAfter]
  exact le_hittingAfter p

omit [MeasurableSpace E] in
lemma auxStop_lt_iff {ℓ : E → ℝ} {m₀ k : ℕ} {btilde : ℝ} {p : (ℕ → E) × (ℕ → ℝ)}
    (hk0 : 0 < k) (hk : (k : WithTop ℕ) < auxStop ℓ m₀ btilde p) :
    auxStat ℓ m₀ k p < btilde := by
  rw [auxStop_eq_hittingAfter, natCast_eq_some_aux] at hk
  exact not_le.mp (notMem_of_lt_hittingAfter hk hk0)

omit [MeasurableSpace E] in
lemma auxStop_eq_nat_iff {ℓ : E → ℝ} {m₀ n : ℕ} (hn : 0 < n) {btilde : ℝ}
    {p : (ℕ → E) × (ℕ → ℝ)} :
    auxStop ℓ m₀ btilde p = (n : WithTop ℕ) ↔
      (∀ j, 0 < j → j < n → auxStat ℓ m₀ j p < btilde) ∧ btilde ≤ auxStat ℓ m₀ n p := by
  constructor
  · intro heq
    refine ⟨fun j hj0 hjn ↦ auxStop_lt_iff hj0 (heq ▸ WithTop.coe_lt_coe.mpr hjn), ?_⟩
    have hne : auxStop ℓ m₀ btilde p ≠ ⊤ := heq ▸ WithTop.coe_ne_top
    rw [auxStop_eq_hittingAfter] at hne
    have hm := hittingAfter_mem_set_of_ne_top hne
    rw [← auxStop_eq_hittingAfter] at hm
    change btilde ≤ auxStat ℓ m₀ (auxStop ℓ m₀ btilde p).untopA p at hm
    rwa [heq] at hm
  · rintro ⟨hlt, hge⟩
    refine le_antisymm (sInf_le ⟨n, ⟨hn, hge⟩, rfl⟩) (le_sInf ?_)
    rintro _ ⟨k, ⟨hk0, hkb⟩, rfl⟩
    exact WithTop.coe_le_coe.mpr (Nat.le_of_not_lt fun hkn ↦ (hlt k hk0 hkn).not_ge hkb)

omit [MeasurableSpace E] in
lemma auxPartialSum_le_cusumStat (ℓ : E → ℝ) (t : ℕ) (x : ℕ → E) :
    auxPartialSum ℓ t x ≤ cusumStat ℓ t x := by
  induction t with
  | zero => simp [auxPartialSum, cusumStat_zero]
  | succ k ih =>
    rw [auxPartialSum, partialSumProcess_succ, cusumStat_succ]
    exact add_le_add (ih.trans (le_max_right 0 _)) le_rfl

omit [MeasurableSpace E] in
lemma relaxedDpCusumStop_le_auxStop_add_abs (ℓ : E → ℝ) (m₀ : ℕ) (b w : ℝ)
    (x : ℕ → E) (z : ℕ → ℝ) :
    relaxedDpCusumStop ℓ m₀ b (x, z, w) ≤ auxStop ℓ m₀ (b + |w|) (x, z) := by
  rw [relaxedDpCusumStop_def, auxStop]
  refine le_sInf ?_
  rintro _ ⟨t, ⟨ht, hbt⟩, rfl⟩
  refine sInf_le ⟨t, ⟨ht, ?_⟩, rfl⟩
  have hbw : b + w ≤ b + |w| := add_le_add_right (le_abs_self w) b
  have hst : auxStat ℓ m₀ t (x, z) ≤ relaxedDpCusumStat ℓ m₀ t (x, z) := by
    cases t with
    | zero => exact absurd ht (lt_irrefl 0)
    | succ k =>
      rw [auxStat, relaxedDpCusumStat_succ]
      exact add_le_add (auxPartialSum_le_cusumStat ℓ (k + 1) x) le_rfl
  exact hbw.trans (hbt.trans hst)

lemma measurable_relaxedNoise (m₀ t : ℕ) : Measurable (relaxedNoise m₀ t) := by
  cases t with
  | zero => exact measurable_const
  | succ k =>
    by_cases hm₀ : m₀ < k + 1
    · have h_eq : relaxedNoise m₀ (k + 1) = fun z : ℕ → ℝ ↦ z k :=
        funext fun z ↦ ite_eq_left hm₀
      rw [h_eq]; exact measurable_pi_apply k
    · have h_eq : relaxedNoise m₀ (k + 1) = fun _ : ℕ → ℝ ↦ 0 :=
        funext fun z ↦ ite_eq_right hm₀
      rw [h_eq]; exact measurable_const

lemma auxPartialSum_measurable {ℓ : E → ℝ} (hℓ : Measurable ℓ) (t : ℕ) :
    Measurable[dataFiltration E t] (auxPartialSum ℓ t) := by
  change Measurable[dataFiltration E t] (partialSumProcess (fun j (x' : ℕ → E) ↦ ℓ (x' j)) t)
  exact ((stronglyAdapted_partialSumProcess (ℱ := dataFiltration E) fun k ↦
    (hℓ.comp (measurable_dataFiltration_succ E k)).stronglyMeasurable) t).measurable

lemma indep_dataFiltration_eval_preChange (μ : Measure E) [IsProbabilityMeasure μ]
    (n : ℕ) :
    Indep (dataFiltration E n) (MeasurableSpace.comap (fun x : ℕ → E ↦ x n) inferInstance)
      (preChangeStreamLaw μ) := by
  rw [preChangeStreamLaw_def]
  have hdata : dataFiltration E =
      prefixFiltration (fun k (x : ℕ → E) ↦ x k) (fun k ↦ measurable_pi_apply k) :=
    Filtration.ext (funext fun m ↦ (dataFiltration_def E m).trans (prefixFiltration_def _ _ m).symm)
  rw [hdata]
  exact (iIndepFun_infinitePi (X := fun _ ↦ (id : E → E))
    (fun _ ↦ measurable_id)).indep_prefixFiltration measurable_pi_apply n

private lemma integral_exp_neg_mul_llr_le {μ₁ : Measure E} {ℓ : E → ℝ}
    {c : ℝ≥0} (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁) (lam : ℝ) :
    Integrable (fun x ↦ Real.exp (-lam * ℓ x)) μ₁ ∧
      ∫ x, Real.exp (-lam * ℓ x) ∂μ₁ ≤
        Real.exp (-lam * (∫ y, ℓ y ∂μ₁) + (c : ℝ) * lam ^ 2 / 2) := by
  let I₀ : ℝ := ∫ y, ℓ y ∂μ₁
  have h_eq : (fun x ↦ Real.exp (-lam * ℓ x)) =
      fun x ↦ Real.exp (-lam * I₀) * Real.exp (-lam * (ℓ x - I₀)) := by
    ext x; rw [← Real.exp_add]; congr 1; ring
  rw [h_eq]
  refine ⟨(hsubG.integrable_exp_mul (-lam)).const_mul _, ?_⟩
  rw [integral_const_mul, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simpa [mgf, neg_sq] using hsubG.mgf_le (-lam)

private lemma lintegral_exp_neg_mul_auxPartialSum_le {μ₁ : Measure E} [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁) (lam : ℝ) (t : ℕ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-lam * auxPartialSum ℓ t x)) ∂(preChangeStreamLaw μ₁) ≤
      ENNReal.ofReal ((Real.exp (-lam * (∫ y, ℓ y ∂μ₁) + (c : ℝ) * lam ^ 2 / 2)) ^ t) := by
  let P₁ := preChangeStreamLaw μ₁
  let r : ℝ := Real.exp (-lam * (∫ y, ℓ y ∂μ₁) + (c : ℝ) * lam ^ 2 / 2)
  obtain ⟨h_int_1, h_le_1⟩ := integral_exp_neg_mul_llr_le hsubG lam
  have hexp_meas : Measurable (fun y : E ↦ Real.exp (-lam * ℓ y)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hℓ)
  have h_step_int : ∀ k, Integrable (fun x : ℕ → E ↦ Real.exp (-lam * ℓ (x k))) P₁ := fun k ↦
    (integrable_map_measure hexp_meas.aestronglyMeasurable
      (measurable_pi_apply k).aemeasurable).mp (by rwa [preChangeStreamLaw_map_eval])
  have h_prod_int : ∀ t, Integrable (fun x : ℕ → E ↦ Real.exp (-lam * auxPartialSum ℓ t x)) P₁ ∧
      ∫ x, Real.exp (-lam * auxPartialSum ℓ t x) ∂P₁ ≤ r ^ t := by
    intro t
    induction t with
    | zero => simp [auxPartialSum]
    | succ k ih =>
      have h_eq : (fun x : ℕ → E ↦ Real.exp (-lam * auxPartialSum ℓ (k + 1) x)) =
          fun x ↦ Real.exp (-lam * auxPartialSum ℓ k x) * Real.exp (-lam * ℓ (x k)) := by
        ext x; rw [auxPartialSum, partialSumProcess_succ, mul_add, Real.exp_add]; rfl
      have h_meas_k : Measurable[dataFiltration E k]
          (fun x : ℕ → E ↦ Real.exp (-lam * auxPartialSum ℓ k x)) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul (auxPartialSum_measurable hℓ k))
      have h_ind : (fun x : ℕ → E ↦ Real.exp (-lam * auxPartialSum ℓ k x)) ⟂ᵢ[P₁]
          fun x ↦ Real.exp (-lam * ℓ (x k)) :=
        indep_of_indep_of_le (indep_dataFiltration_eval_preChange μ₁ k) h_meas_k.comap_le
          (hexp_meas.comp (comap_measurable _)).comap_le
      have hint_succ : Integrable (fun x : ℕ → E ↦ Real.exp (-lam * auxPartialSum ℓ (k + 1) x))
          P₁ := by
        rw [h_eq]; exact h_ind.integrable_mul ih.1 (h_step_int k)
      refine ⟨hint_succ, ?_⟩
      rw [h_eq, h_ind.integral_fun_mul_eq_mul_integral ih.1.aestronglyMeasurable
        (h_step_int k).aestronglyMeasurable]
      have h_eval_int : ∫ x : ℕ → E, Real.exp (-lam * ℓ (x k)) ∂P₁ =
          ∫ y, Real.exp (-lam * ℓ y) ∂μ₁ := by
        rw [← integral_map (φ := fun z : ℕ → E ↦ z k) (f := fun y : E ↦ Real.exp (-lam * ℓ y))
          (measurable_pi_apply k).aemeasurable hexp_meas.aestronglyMeasurable,
          preChangeStreamLaw_map_eval]
      rw [h_eval_int, pow_succ]
      exact mul_le_mul ih.2 h_le_1 (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
        (pow_nonneg (Real.exp_pos _).le k)
  obtain ⟨hint_t, hle_t⟩ := h_prod_int t
  rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal hle_t

private lemma lintegral_exp_neg_mul_relaxedNoise_le {scale lam : ℝ} (hscale : 0 ≤ scale)
    (hlam0 : 0 < lam) (hlam_sq : scale ^ 2 * lam ^ 2 ≤ 1 / 2) (m₀ t : ℕ) :
    ∫⁻ z : ℕ → ℝ, ENNReal.ofReal (Real.exp (-lam * relaxedNoise m₀ t z))
        ∂(Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale) ≤ 2 := by
  let Zlaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale
  cases t with
  | zero => simp [relaxedNoise]
  | succ k =>
    by_cases hm₀ : m₀ < k + 1
    · have hmeas : Measurable (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-lam * y))) :=
        ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
      have hmap : ∫⁻ z : ℕ → ℝ, ENNReal.ofReal (Real.exp (-lam * relaxedNoise m₀ (k + 1) z))
          ∂Zlaw = ∫⁻ y, ENNReal.ofReal (Real.exp (-lam * y)) ∂(dpNoiseMeasure scale) := by
        simp only [relaxedNoise, hm₀, ↓reduceIte]
        rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ dpNoiseMeasure scale) k,
          lintegral_map hmeas (measurable_pi_apply k)]
      rw [hmap]
      rcases hscale.eq_or_lt with rfl | hpos
      · simp
      · have h_lt : scale * lam < 1 := by
          have h1 : scale ^ 2 * lam ^ 2 < 1 := hlam_sq.trans_lt (by norm_num)
          nlinarith [mul_nonneg hpos.le hlam0.le]
        have h_inv : lam < scale⁻¹ := by
          rw [inv_eq_one_div, lt_div_iff₀ hpos, mul_comm]; exact h_lt
        have hmem : -lam ∈ Set.Ioo (-scale⁻¹) scale⁻¹ :=
          ⟨neg_lt_neg h_inv, lt_trans (neg_lt_zero.mpr hlam0) (inv_pos.mpr hpos)⟩
        have hint := (TauCeti.Probability.integrable_exp_mul_laplaceMeasure_iff hpos 0 (-lam)).mpr
          hmem
        have hmgf : ∫ y, Real.exp (-lam * y) ∂(TauCeti.Probability.laplaceMeasure 0 scale) =
            1 / (1 - scale ^ 2 * lam ^ 2) := by
          simpa [mgf, id_eq, neg_sq] using TauCeti.Probability.mgf_id_laplaceMeasure 0 hmem
        rw [dpNoiseMeasure_of_pos hpos,
          ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
          hmgf, ← ENNReal.ofReal_ofNat (n := 2)]
        exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by linarith)).mpr (by linarith))
    · simp [relaxedNoise, hm₀]

private lemma measure_auxStat_lt_le {μ₁ : Measure E} [IsProbabilityMeasure μ₁] {ℓ : E → ℝ}
    (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁)
    {scale lam : ℝ} (hscale : 0 ≤ scale) (hlam0 : 0 < lam)
    (hlam_sq : scale ^ 2 * lam ^ 2 ≤ 1 / 2) (btilde : ℝ) (m₀ t : ℕ) :
    ((preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale))
        {p : (ℕ → E) × (ℕ → ℝ) | auxStat ℓ m₀ t p < btilde} ≤
      ENNReal.ofReal (2 * Real.exp (lam * btilde) *
        (Real.exp (-lam * (∫ y, ℓ y ∂μ₁) + (c : ℝ) * lam ^ 2 / 2)) ^ t) := by
  let P₁ := preChangeStreamLaw μ₁
  let Zlaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale
  let f₁ : (ℕ → E) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-lam * auxPartialSum ℓ t x))
  let f₂ : (ℕ → ℝ) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (-lam * relaxedNoise m₀ t z))
  have hf₁ : Measurable f₁ := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      ((auxPartialSum_measurable hℓ t).mono ((dataFiltration E).le t) le_rfl)))
  have hf₂ : Measurable f₂ := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_relaxedNoise m₀ t)))
  let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-lam * btilde))
  have hsub : {p : (ℕ → E) × (ℕ → ℝ) | auxStat ℓ m₀ t p < btilde} ⊆
      {p : (ℕ → E) × (ℕ → ℝ) | K ≤ f₁ p.1 * f₂ p.2} := fun ⟨x, z⟩ hx ↦ by
    change auxPartialSum ℓ t x + relaxedNoise m₀ t z < btilde at hx
    change K ≤ f₁ x * f₂ z
    dsimp [K, f₁, f₂]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  have hK : K * (P₁.prod Zlaw) {p | auxStat ℓ m₀ t p < btilde} ≤
      2 * ENNReal.ofReal ((Real.exp (-lam * (∫ y, ℓ y ∂μ₁) + (c : ℝ) * lam ^ 2 / 2)) ^ t) := calc
    K * (P₁.prod Zlaw) {p | auxStat ℓ m₀ t p < btilde}
        ≤ K * (P₁.prod Zlaw) {p | K ≤ f₁ p.1 * f₂ p.2} := by gcongr
      _ ≤ ∫⁻ p, f₁ p.1 * f₂ p.2 ∂(P₁.prod Zlaw) := mul_meas_ge_le_lintegral₀
          ((hf₁.comp measurable_fst).mul (hf₂.comp measurable_snd)).aemeasurable K
      _ = (∫⁻ x, f₁ x ∂P₁) * (∫⁻ z, f₂ z ∂Zlaw) :=
          lintegral_prod_mul hf₁.aemeasurable hf₂.aemeasurable
      _ ≤ ENNReal.ofReal ((Real.exp (-lam * (∫ y, ℓ y ∂μ₁) + (c : ℝ) * lam ^ 2 / 2)) ^ t) * 2 :=
          mul_le_mul (lintegral_exp_neg_mul_auxPartialSum_le hℓ hsubG lam t)
            (lintegral_exp_neg_mul_relaxedNoise_le hscale hlam0 hlam_sq m₀ t) zero_le zero_le
      _ = 2 * ENNReal.ofReal ((Real.exp (-lam * (∫ y, ℓ y ∂μ₁) + (c : ℝ) * lam ^ 2 / 2)) ^ t) :=
          mul_comm _ _
  calc (P₁.prod Zlaw) {p | auxStat ℓ m₀ t p < btilde}
      = ENNReal.ofReal (Real.exp (lam * btilde)) *
          (K * (P₁.prod Zlaw) {p | auxStat ℓ m₀ t p < btilde}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_mul,
          add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (lam * btilde)) *
          (2 * ENNReal.ofReal
            ((Real.exp (-lam * (∫ y, ℓ y ∂μ₁) + (c : ℝ) * lam ^ 2 / 2)) ^ t)) := by gcongr
    _ = ENNReal.ofReal (2 * Real.exp (lam * btilde) *
          (Real.exp (-lam * (∫ y, ℓ y ∂μ₁) + (c : ℝ) * lam ^ 2 / 2)) ^ t) := by
        rw [← ENNReal.ofReal_ofNat (n := 2), mul_left_comm,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        ring_nf

/-- Optimal Chernoff tilt $\bar\lambda$ for the exponential tail bound of `auxStop`. -/
noncomputable def lamOpt (I₀ : ℝ) (c : ℝ≥0) (scale : ℝ) : ℝ :=
  min (I₀ / ((c : ℝ) + 1)) (1 / (2 * Real.sqrt 2 * (scale + 1)))

/-- Exponential tail decay rate $C_1 = \bar\lambda I_0 - c\bar\lambda^2 / 2 > 0$. -/
noncomputable def rateOpt (I₀ : ℝ) (c : ℝ≥0) (scale : ℝ) : ℝ :=
  lamOpt I₀ c scale * I₀ - (c : ℝ) * (lamOpt I₀ c scale) ^ 2 / 2

lemma lamOpt_pos {I₀ : ℝ} (hI₀ : 0 < I₀) (c : ℝ≥0) {scale : ℝ} (hscale : 0 ≤ scale) :
    0 < lamOpt I₀ c scale := by
  dsimp [lamOpt]
  exact lt_min (div_pos hI₀ (by positivity)) (by positivity)

lemma scale_sq_mul_lamOpt_sq_le {I₀ : ℝ} (hI₀ : 0 < I₀) (c : ℝ≥0) {scale : ℝ}
    (hscale : 0 ≤ scale) :
    scale ^ 2 * (lamOpt I₀ c scale) ^ 2 ≤ 1 / 2 := by
  have h1 : scale * lamOpt I₀ c scale ≤ 1 / (2 * Real.sqrt 2) := by
    have hle : lamOpt I₀ c scale ≤ 1 / (2 * Real.sqrt 2 * (scale + 1)) := min_le_right _ _
    have h2 : scale * lamOpt I₀ c scale ≤ scale * (1 / (2 * Real.sqrt 2 * (scale + 1))) :=
      mul_le_mul_of_nonneg_left hle hscale
    refine h2.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sqrt_nonneg 2]
  have hsq : (scale * lamOpt I₀ c scale) ^ 2 ≤ (1 / (2 * Real.sqrt 2)) ^ 2 :=
    sq_le_sq' (by nlinarith [mul_nonneg hscale (lamOpt_pos hI₀ c hscale).le]) h1
  have hrhs : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / 8 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [mul_pow] at hsq
  linarith

lemma rateOpt_ge {I₀ : ℝ} (hI₀ : 0 < I₀) (c : ℝ≥0) {scale : ℝ} (hscale : 0 ≤ scale) :
    lamOpt I₀ c scale * I₀ / 2 ≤ rateOpt I₀ c scale := by
  have hlam0 := lamOpt_pos hI₀ c hscale
  have hlam_le : lamOpt I₀ c scale ≤ I₀ / ((c : ℝ) + 1) := min_le_left _ _
  have hc_mul : (c : ℝ) * lamOpt I₀ c scale ≤ I₀ := by
    have h1 : (c : ℝ) * lamOpt I₀ c scale ≤ ((c : ℝ) + 1) * lamOpt I₀ c scale := by nlinarith
    have h2 : ((c : ℝ) + 1) * lamOpt I₀ c scale ≤ I₀ := by rwa [← le_div_iff₀' (by positivity)]
    exact h1.trans h2
  dsimp [rateOpt]
  nlinarith

lemma rateOpt_pos {I₀ : ℝ} (hI₀ : 0 < I₀) (c : ℝ≥0) {scale : ℝ} (hscale : 0 ≤ scale) :
    0 < rateOpt I₀ c scale :=
  lt_of_lt_of_le (by positivity [lamOpt_pos hI₀ c hscale]) (rateOpt_ge hI₀ c hscale)

lemma measure_lt_auxStop_le {μ₁ : Measure E} [IsProbabilityMeasure μ₁] {ℓ : E → ℝ}
    (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {scale btilde : ℝ} (hscale : 0 ≤ scale) (hbt : 0 ≤ btilde)
    (m₀ t : ℕ) :
    ((preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale))
        {p : (ℕ → E) × (ℕ → ℝ) | (t : WithTop ℕ) < auxStop ℓ m₀ btilde p} ≤
      ENNReal.ofReal (2 * Real.exp (lamOpt (∫ y, ℓ y ∂μ₁) c scale * btilde) *
        Real.exp (-(t : ℝ) * rateOpt (∫ y, ℓ y ∂μ₁) c scale)) := by
  let I₀ := ∫ y, ℓ y ∂μ₁
  let lam := lamOpt I₀ c scale
  let C₁ := rateOpt I₀ c scale
  cases t with
  | zero =>
    have h_le : (1 : ℝ) ≤ 2 * Real.exp (lam * btilde) * Real.exp (-(0 : ℝ) * C₁) := by
      have hexp : 1 ≤ Real.exp (lam * btilde) :=
        Real.one_le_exp_iff.mpr (mul_nonneg (lamOpt_pos hI₀ c hscale).le hbt)
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
      linarith
    exact (measure_mono (Set.subset_univ _)).trans (by simpa using ENNReal.ofReal_le_ofReal h_le)
  | succ k =>
    have hsub : {p : (ℕ → E) × (ℕ → ℝ) | ((k + 1 : ℕ) : WithTop ℕ) < auxStop ℓ m₀ btilde p} ⊆
        {p : (ℕ → E) × (ℕ → ℝ) | auxStat ℓ m₀ (k + 1) p < btilde} :=
      fun p hp ↦ auxStop_lt_iff (Nat.succ_pos k) hp
    refine (measure_mono hsub).trans ?_
    refine (measure_auxStat_lt_le hℓ hsubG hscale (lamOpt_pos hI₀ c hscale)
      (scale_sq_mul_lamOpt_sq_le hI₀ c hscale) btilde m₀ (k + 1)).trans_eq ?_
    congr 2
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [C₁, rateOpt]
    push_cast
    ring

end AuxProcessAndTail

/-- Prefix filtration generated by `(X_k, Z_k)` on `(ℕ → E) × (ℕ → ℝ)`. -/
def auxFiltration (E : Type*) [MeasurableSpace E] :
    Filtration ℕ (inferInstance : MeasurableSpace ((ℕ → E) × (ℕ → ℝ))) :=
  prefixFiltration (fun k (p : (ℕ → E) × (ℕ → ℝ)) ↦ (p.1 k, p.2 k))
    (fun k ↦ ((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd))

section AuxProcessAndTail

variable {E : Type*} [MeasurableSpace E]

lemma stronglyAdapted_auxStat {ℓ : E → ℝ} (hℓ : Measurable ℓ) (m₀ : ℕ) :
    StronglyAdapted (auxFiltration E) (auxStat ℓ m₀) := by
  intro t
  have h1 : StronglyMeasurable[auxFiltration E t] (fun p : (ℕ → E) × (ℕ → ℝ) ↦
      auxPartialSum ℓ t p.1) := by
    change StronglyMeasurable[auxFiltration E t]
      (partialSumProcess (fun k (p : (ℕ → E) × (ℕ → ℝ)) ↦ ℓ (p.1 k)) t)
    exact stronglyAdapted_partialSumProcess (ℱ := auxFiltration E) (fun k ↦
      (hℓ.comp (measurable_fst.comp (measurable_prefixFiltration_succ _ _ k))).stronglyMeasurable) t
  have h2 : StronglyMeasurable[auxFiltration E t] (fun p : (ℕ → E) × (ℕ → ℝ) ↦
      relaxedNoise m₀ t p.2) := by
    cases t with
    | zero =>
      let _ := auxFiltration E 0
      exact stronglyMeasurable_const
    | succ k =>
      dsimp [relaxedNoise]
      split_ifs
      · exact (measurable_snd.comp (measurable_prefixFiltration_succ _ _ k)).stronglyMeasurable
      · let _ := auxFiltration E (k + 1)
        exact stronglyMeasurable_const
  exact h1.add h2

lemma isStoppingTime_auxStop {ℓ : E → ℝ} (hℓ : Measurable ℓ) (m₀ : ℕ) (btilde : ℝ) :
    IsStoppingTime (auxFiltration E) (auxStop ℓ m₀ btilde) := by
  rw [auxStop_eq_hittingAfter]
  exact (stronglyAdapted_auxStat hℓ m₀).adapted.isStoppingTime_hittingAfter measurableSet_Ici

lemma lintegral_auxStop_ne_top {μ₁ : Measure E} [IsProbabilityMeasure μ₁] {ℓ : E → ℝ}
    (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {scale btilde : ℝ} (hscale : 0 ≤ scale) (hbt : 0 ≤ btilde)
    (m₀ : ℕ) :
    ∫⁻ p : (ℕ → E) × (ℕ → ℝ), ENat.toENNReal (auxStop ℓ m₀ btilde p)
        ∂((preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)) ≠
      ⊤ := by
  let Q := (preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
  let I₀ := ∫ y, ℓ y ∂μ₁
  let lam := lamOpt I₀ c scale
  let C₁ := rateOpt I₀ c scale
  have hC₁ : 0 < C₁ := rateOpt_pos hI₀ c hscale
  have hr_lt : Real.exp (-C₁) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hC₁)
  rw [lintegral_toENNReal_eq_tsum_measure_gt Q (isStoppingTime_auxStop hℓ m₀ btilde).measurable']
  have hle : ∑' t : ℕ, Q {p | (t : WithTop ℕ) < auxStop ℓ m₀ btilde p} ≤
      ENNReal.ofReal (2 * Real.exp (lam * btilde) / (1 - Real.exp (-C₁))) := by
    calc ∑' t : ℕ, Q {p | (t : WithTop ℕ) < auxStop ℓ m₀ btilde p}
        ≤ ∑' t : ℕ, ENNReal.ofReal (2 * Real.exp (lam * btilde) * (Real.exp (-C₁)) ^ t) :=
          tsum_le_tsum fun t ↦ by
            simpa only [← Real.exp_nat_mul, mul_neg, neg_mul] using
              measure_lt_auxStop_le hℓ hsubG hI₀ hscale hbt m₀ t
      _ = ENNReal.ofReal (∑' t : ℕ, 2 * Real.exp (lam * btilde) * (Real.exp (-C₁)) ^ t) := by
          refine (ENNReal.ofReal_tsum_of_nonneg (fun t ↦ by positivity) ?_).symm
          exact (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _
      _ = ENNReal.ofReal (2 * Real.exp (lam * btilde) / (1 - Real.exp (-C₁))) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt, ← div_eq_mul_inv]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

end AuxProcessAndTail

/-! ### Independence, Wald's first identity, and Laplace noise bound -/

section WaldAndNoise

variable {E : Type*} [MeasurableSpace E]

lemma indepFun_prod_snd_of_indepFun_aux {α β γ₁ γ₂ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ₁]
    [MeasurableSpace γ₂] [MeasurableSpace δ]
    {P₁ : Measure α} {P₂ : Measure β} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (g₁ : α → γ₁) (g₂ : α → γ₂) (h : β → δ)
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hh : Measurable h)
    (hind : g₁ ⟂ᵢ[P₁] g₂) :
    (fun ω : α × β ↦ g₁ ω.1) ⟂ᵢ[P₁.prod P₂] (fun ω : α × β ↦ (g₂ ω.1, h ω.2)) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hf₁ : Measurable (fun ω : α × β ↦ g₁ ω.1) := hg₁.comp measurable_fst
  have hf₂ : Measurable (fun ω : α × β ↦ (g₂ ω.1, h ω.2)) :=
    (hg₂.comp measurable_fst).prodMk (hh.comp measurable_snd)
  have hpre₁ : (fun ω : α × β ↦ g₁ ω.1) ⁻¹' s = (g₁ ⁻¹' s) ×ˢ (Set.univ : Set β) := by
    ext ⟨a, b⟩; simp
  have hL : (P₁.prod P₂)
      ((fun ω : α × β ↦ g₁ ω.1) ⁻¹' s ∩ (fun ω : α × β ↦ (g₂ ω.1, h ω.2)) ⁻¹' t) =
      ∫⁻ y : β, P₁ (g₁ ⁻¹' s ∩ g₂ ⁻¹' ((fun z : γ₂ ↦ (z, h y)) ⁻¹' t)) ∂P₂ := by
    rw [Measure.prod_apply_symm ((hf₁ hs).inter (hf₂ ht))]
    refine lintegral_congr fun y ↦ congrArg P₁ ?_
    ext x; simp
  have hR : (P₁.prod P₂) ((fun ω : α × β ↦ (g₂ ω.1, h ω.2)) ⁻¹' t) =
      ∫⁻ y : β, P₁ (g₂ ⁻¹' ((fun z : γ₂ ↦ (z, h y)) ⁻¹' t)) ∂P₂ := by
    rw [Measure.prod_apply_symm (hf₂ ht)]
    refine lintegral_congr fun y ↦ congrArg P₁ ?_
    ext x; simp
  rw [hL, hR, hpre₁, Measure.prod_prod, measure_univ, mul_one]
  have hslice : ∀ y : β,
      P₁ (g₁ ⁻¹' s ∩ g₂ ⁻¹' ((fun z : γ₂ ↦ (z, h y)) ⁻¹' t)) =
        P₁ (g₁ ⁻¹' s) * P₁ (g₂ ⁻¹' ((fun z : γ₂ ↦ (z, h y)) ⁻¹' t)) := fun y ↦
    hind.measure_inter_preimage_eq_mul s ((fun z : γ₂ ↦ (z, h y)) ⁻¹' t) hs
      (ht.preimage (measurable_id.prodMk measurable_const))
  simp_rw [hslice]
  exact lintegral_const_mul' (P₁ (g₁ ⁻¹' s)) _ (measure_ne_top P₁ _)

private lemma indep_auxFiltration_fst {μ₁ : Measure E} [IsProbabilityMeasure μ₁] (scale : ℝ)
    (k : ℕ) :
    Indep (auxFiltration E k)
      (MeasurableSpace.comap (fun p : (ℕ → E) × (ℕ → ℝ) ↦ p.1 k) inferInstance)
      ((preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)) := by
  let P₁ := preChangeStreamLaw μ₁
  let Zlaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale
  have hind_x : (fun x : ℕ → E ↦ x k) ⟂ᵢ[P₁] (fun x : ℕ → E ↦ fun j : Fin k ↦ x j.1) :=
    indep_of_indep_of_le_right (indep_dataFiltration_eval_preChange μ₁ k).symm
      (@Measurable.of_eval (ℕ → E) (Fin k) (fun _ ↦ E) (dataFiltration E k) _
        (fun x j ↦ x j.1) fun j : Fin k ↦ measurable_dataFiltration_of_lt (E := E) j.2).comap_le
  have hind_prod := indepFun_prod_snd_of_indepFun_aux (P₂ := Zlaw) (fun x : ℕ → E ↦ x k)
    (fun x : ℕ → E ↦ fun j : Fin k ↦ x j.1) (fun z : ℕ → ℝ ↦ fun j : Fin k ↦ z j.1)
    (measurable_pi_apply k) (Measurable.of_eval fun j : Fin k ↦ measurable_pi_apply j.1)
    (Measurable.of_eval fun j : Fin k ↦ measurable_pi_apply j.1) hind_x
  have hle : auxFiltration E k ≤
      MeasurableSpace.comap (fun p : (ℕ → E) × (ℕ → ℝ) ↦
        ((fun j : Fin k ↦ p.1 j.1), (fun j : Fin k ↦ p.2 j.1))) inferInstance := by
    rw [auxFiltration, prefixFiltration_def]
    refine iSup₂_le fun j hj ↦ ?_
    change MeasurableSpace.comap
      ((fun q : (Fin k → E) × (Fin k → ℝ) ↦ (q.1 ⟨j, hj⟩, q.2 ⟨j, hj⟩)) ∘
        (fun p : (ℕ → E) × (ℕ → ℝ) ↦ ((fun i : Fin k ↦ p.1 i.1), (fun i : Fin k ↦ p.2 i.1))))
      inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (((measurable_pi_apply (⟨j, hj⟩ : Fin k)).comp measurable_fst).prodMk
        ((measurable_pi_apply (⟨j, hj⟩ : Fin k)).comp measurable_snd)).comap_le
  exact indep_of_indep_of_le_left (IndepFun_iff_Indep _ _ _ |>.mp hind_prod).symm hle

/-- Wald's first identity for the stopped unclipped partial sum $U_{\nu(m_0, \tilde b)}$. -/
lemma wald_auxStop {μ₁ : Measure E} [IsProbabilityMeasure μ₁] {ℓ : E → ℝ}
    (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {scale btilde : ℝ} (hscale : 0 ≤ scale) (hbt : 0 ≤ btilde)
    (m₀ : ℕ) :
    let Q := (preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
    Integrable (fun p : (ℕ → E) × (ℕ → ℝ) ↦
      auxPartialSum ℓ ((auxStop ℓ m₀ btilde p).untopA) p.1) Q ∧
    ∫ p : (ℕ → E) × (ℕ → ℝ), auxPartialSum ℓ ((auxStop ℓ m₀ btilde p).untopA) p.1 ∂Q =
      (∫ y, ℓ y ∂μ₁) *
        (∫⁻ p, ENat.toENNReal (auxStop ℓ m₀ btilde p) ∂Q).toReal := by
  let Q := (preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
  let X : ℕ → (ℕ → E) × (ℕ → ℝ) → ℝ := fun k p ↦ ℓ (p.1 k)
  have hX_meas : ∀ k, StronglyMeasurable[auxFiltration E (k + 1)] (X k) := fun k ↦
    (hℓ.comp (measurable_fst.comp (measurable_prefixFiltration_succ _ _ k))).stronglyMeasurable
  have hind : ∀ k, Indep (auxFiltration E k) (MeasurableSpace.comap (X k) inferInstance) Q :=
    fun k ↦ by
      refine indep_of_indep_of_le_right (indep_auxFiltration_fst scale k) ?_
      change MeasurableSpace.comap (ℓ ∘ fun p : (ℕ → E) × (ℕ → ℝ) ↦ p.1 k) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hℓ.comap_le
  have hmap_k : ∀ k, Q.map (fun p : (ℕ → E) × (ℕ → ℝ) ↦ p.1 k) = μ₁ := fun k ↦ by
    change Q.map ((fun x : ℕ → E ↦ x k) ∘ Prod.fst) = μ₁
    rw [← Measure.map_map (measurable_pi_apply k) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, preChangeStreamLaw_map_eval]
  have hmap_X : ∀ k, Q.map (X k) = μ₁.map ℓ := fun k ↦ by
    change Q.map (ℓ ∘ fun p : (ℕ → E) × (ℕ → ℝ) ↦ p.1 k) = μ₁.map ℓ
    rw [← Measure.map_map (g := ℓ) (f := fun p : (ℕ → E) × (ℕ → ℝ) ↦ p.1 k)
      hℓ ((measurable_pi_apply k).comp measurable_fst), hmap_k k]
  have hident : ∀ k, IdentDistrib (X k) (X 0) Q Q := fun k ↦
    ⟨(hℓ.comp ((measurable_pi_apply k).comp measurable_fst)).aemeasurable,
     (hℓ.comp ((measurable_pi_apply 0).comp measurable_fst)).aemeasurable,
     (hmap_X k).trans (hmap_X 0).symm⟩
  have hX0_int : Integrable (X 0) Q :=
    (integrable_map_measure hℓ.aestronglyMeasurable
      ((measurable_pi_apply 0).comp measurable_fst).aemeasurable).mp
      (by rw [hmap_k 0]; exact integrable_llr_of_hasSubgaussianMGF hsubG)
  have hτ := isStoppingTime_auxStop hℓ m₀ btilde
  have hτ_int := lintegral_auxStop_ne_top hℓ hsubG hI₀ hscale hbt m₀
  have hint :=
    integrable_stoppedValue_partialSumProcess_of_indep hX_meas hind hident hX0_int hτ hτ_int
  have heq := integral_stoppedValue_partialSumProcess_of_indep hX_meas hind hident hX0_int hτ hτ_int
  have h_eval0 : ∫ p, X 0 p ∂Q = ∫ y, ℓ y ∂μ₁ := by
    change ∫ p : (ℕ → E) × (ℕ → ℝ), ℓ ((fun q : (ℕ → E) × (ℕ → ℝ) ↦ q.1 0) p) ∂Q = _
    rw [← integral_map (φ := fun q : (ℕ → E) × (ℕ → ℝ) ↦ q.1 0) (f := ℓ)
      ((measurable_pi_apply 0).comp measurable_fst).aemeasurable
      hℓ.aestronglyMeasurable, hmap_k 0]
  rw [h_eval0] at heq
  exact ⟨hint, heq⟩

lemma lintegral_abs_dpNoiseMeasure {scale : ℝ} (hscale : 0 ≤ scale) :
    ∫⁻ y : ℝ, ENNReal.ofReal |y| ∂(dpNoiseMeasure scale) = ENNReal.ofReal scale := by
  rcases hscale.eq_or_lt with rfl | hpos
  · simp
  · have h_int : ∫ y : ℝ, |y| ∂(TauCeti.Probability.laplaceMeasure 0 scale) = scale := by
      simpa using TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hpos 0 1
    have hi : Integrable (fun y : ℝ ↦ |y|) (TauCeti.Probability.laplaceMeasure 0 scale) := by
      simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := scale) 0 1
    rw [dpNoiseMeasure_of_pos hpos]
    conv_rhs => rw [← h_int]
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ abs_nonneg _)]

private lemma lintegral_sq_abs_dpNoiseMeasure {scale : ℝ} (hscale : 0 ≤ scale) :
    ∫⁻ y : ℝ, (ENNReal.ofReal |y|) ^ (2 : ℝ) ∂(dpNoiseMeasure scale) =
      ENNReal.ofReal (2 * scale ^ 2) := by
  rcases hscale.eq_or_lt with rfl | hpos
  · simp
  · have h_int :
        ∫ y : ℝ, |y| ^ 2 ∂(TauCeti.Probability.laplaceMeasure 0 scale) = 2 * scale ^ 2 := by
      simpa using TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hpos 0 2
    have hi : Integrable (fun y : ℝ ↦ |y| ^ 2) (TauCeti.Probability.laplaceMeasure 0 scale) := by
      simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := scale) 0 2
    rw [dpNoiseMeasure_of_pos hpos, ← h_int,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun y ↦ ?_
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg y)]

private lemma lintegral_noiseTerm_step_le {μ₁ : Measure E} [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {scale btilde : ℝ} (hscale : 0 ≤ scale) (m₀ i : ℕ) :
    let Q := (preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
    ∫⁻ p : (ℕ → E) × (ℕ → ℝ),
        {p' | auxStop ℓ m₀ btilde p' = ((i + 2 : ℕ) : WithTop ℕ)}.indicator
          (fun p' ↦ ENNReal.ofReal |p'.2 i|) p ∂Q ≤
      ENNReal.ofReal (Real.sqrt 2 * scale) *
        (Q {p | auxStop ℓ m₀ btilde p = ((i + 2 : ℕ) : WithTop ℕ)}) ^ (1 / 2 : ℝ) := by
  let Q := (preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
  have hτ := isStoppingTime_auxStop hℓ m₀ btilde
  let f : (ℕ → E) × (ℕ → ℝ) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal |p.2 i|
  let g : (ℕ → E) × (ℕ → ℝ) → ℝ≥0∞ :=
    {p | auxStop ℓ m₀ btilde p = ((i + 2 : ℕ) : WithTop ℕ)}.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf_meas : Measurable f := ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp ((measurable_pi_apply i).comp measurable_snd))
  have hg_meas : Measurable g :=
    measurable_const.indicator (hτ.measurable' (measurableSet_singleton _))
  have hT_eq : {p' | auxStop ℓ m₀ btilde p' = ((i + 2 : ℕ) : WithTop ℕ)}.indicator
      (fun p' ↦ ENNReal.ofReal |p'.2 i|) = fun p ↦ f p * g p := by
    ext p
    by_cases hp : auxStop ℓ m₀ btilde p = ((i + 2 : ℕ) : WithTop ℕ)
    · simp only [f, g, Set.mem_ofPred_eq, hp, Set.indicator_of_mem, mul_one]
    · simp only [f, g, Set.mem_ofPred_eq, hp, not_false_eq_true, Set.indicator_of_notMem, mul_zero]
  rw [hT_eq]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq Q Real.HolderConjugate.two_two
    hf_meas.aemeasurable hg_meas.aemeasurable).trans ?_
  have hf2 : (∫⁻ p, f p ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt 2 * scale) := by
    have hmap : Q.map (fun p : (ℕ → E) × (ℕ → ℝ) ↦ p.2 i) = dpNoiseMeasure scale := by
      change Q.map ((fun z : ℕ → ℝ ↦ z i) ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.infinitePi_map_eval]
    have h_int : ∫⁻ p, f p ^ (2 : ℝ) ∂Q = ENNReal.ofReal (2 * scale ^ 2) := by
      have hm : Measurable (fun y : ℝ ↦ ENNReal.ofReal |y| ^ (2 : ℝ)) :=
        (ENNReal.measurable_ofReal.comp continuous_abs.measurable).pow_const _
      change ∫⁻ p : (ℕ → E) × (ℕ → ℝ),
        (fun y : ℝ ↦ ENNReal.ofReal |y| ^ (2 : ℝ)) ((fun q : (ℕ → E) × (ℕ → ℝ) ↦ q.2 i) p) ∂Q = _
      rw [← lintegral_map (f := fun y : ℝ ↦ ENNReal.ofReal |y| ^ (2 : ℝ))
          (g := fun q : (ℕ → E) × (ℕ → ℝ) ↦ q.2 i)
          hm ((measurable_pi_apply i).comp measurable_snd),
        hmap, lintegral_sq_abs_dpNoiseMeasure hscale]
    rw [h_int, ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 2 * scale ^ 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul zero_le_two, Real.sqrt_sq hscale]
  have hg2 : ∫⁻ p, g p ^ (2 : ℝ) ∂Q =
      Q {p | auxStop ℓ m₀ btilde p = ((i + 2 : ℕ) : WithTop ℕ)} := by
    have h_eq : (fun p ↦ g p ^ (2 : ℝ)) = g := by
      ext p; dsimp [g]
      by_cases hp : auxStop ℓ m₀ btilde p = ((i + 2 : ℕ) : WithTop ℕ)
      · rw [Set.indicator_of_mem hp, ENNReal.one_rpow]
      · rw [Set.indicator_of_notMem hp]; simp
    rw [h_eq]
    change ∫⁻ p, (auxStop ℓ m₀ btilde ⁻¹' {((i + 2 : ℕ) : WithTop ℕ)}).indicator 1 p ∂Q = _
    rw [lintegral_indicator_one (hτ.measurable' (measurableSet_singleton _))]
    rfl
  rw [hf2, hg2]

private lemma lintegral_noiseTerm_part1_le {μ₁ : Measure E} [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {scale btilde : ℝ} (hscale : 0 ≤ scale) (hbt : 0 < btilde)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) (m₀ : ℕ) :
    let Q := (preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
    let m₁ : ℕ := Nat.floor (2 * btilde / ∫ y, ℓ y ∂μ₁) + 1
    ∑ i ∈ Finset.range m₁, ∫⁻ p : (ℕ → E) × (ℕ → ℝ),
        {p' | auxStop ℓ m₀ btilde p' = ((i + 2 : ℕ) : WithTop ℕ)}.indicator
          (fun p' ↦ ENNReal.ofReal |p'.2 i|) p ∂Q ≤
      ENNReal.ofReal (2 * scale * Real.sqrt (btilde / ∫ y, ℓ y ∂μ₁) + Real.sqrt 2 * scale) := by
  let Q := (preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
  let I₀ := ∫ y, ℓ y ∂μ₁
  let m₁ : ℕ := Nat.floor (2 * btilde / I₀) + 1
  have hτ := isStoppingTime_auxStop hℓ m₀ btilde
  have hdisj : (Finset.range m₁ : Set ℕ).PairwiseDisjoint fun i ↦
      {p : (ℕ → E) × (ℕ → ℝ) | auxStop ℓ m₀ btilde p = ((i + 2 : ℕ) : WithTop ℕ)} := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro p hpi hpj
    rw [Set.mem_ofPred_eq] at hpi hpj
    have hij2 : i + 2 = j + 2 := by exact_mod_cast hpi.symm.trans hpj
    omega
  have hsum_prob : ∑ i ∈ Finset.range m₁,
      Q.real {p | auxStop ℓ m₀ btilde p = ((i + 2 : ℕ) : WithTop ℕ)} ≤ 1 := by
    have h_enn : ∑ i ∈ Finset.range m₁,
        Q {p | auxStop ℓ m₀ btilde p = ((i + 2 : ℕ) : WithTop ℕ)} ≤ 1 := by
      rw [← measure_biUnion_finset hdisj fun i _ ↦ hτ.measurable' (measurableSet_singleton _)]
      exact (measure_mono (Set.subset_univ _)).trans (by simp)
    have h_to := ENNReal.toReal_mono ENNReal.one_ne_top h_enn
    rwa [ENNReal.toReal_sum (fun i _ ↦ measure_ne_top Q _), ENNReal.toReal_one] at h_to
  have hcs_real : ∑ i ∈ Finset.range m₁,
      Real.sqrt (Q.real {p | auxStop ℓ m₀ btilde p = ((i + 2 : ℕ) : WithTop ℕ)}) ≤
        Real.sqrt m₁ := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m₁) (fun _ ↦ (1 : ℝ))
      (fun i ↦ Real.sqrt (Q.real {p | auxStop ℓ m₀ btilde p = ((i + 2 : ℕ) : WithTop ℕ)}))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsq
    have hsq2 : (∑ i ∈ Finset.range m₁,
        Real.sqrt (Q.real {p | auxStop ℓ m₀ btilde p = ((i + 2 : ℕ) : WithTop ℕ)})) ^ 2 ≤
          (m₁ : ℝ) := by
      have h_sum_sq : ∑ i ∈ Finset.range m₁,
          Real.sqrt (Q.real {p | auxStop ℓ m₀ btilde p = ((i + 2 : ℕ) : WithTop ℕ)}) ^ 2 ≤
            1 := by
        simpa only [Real.sq_sqrt (@measureReal_nonneg _ _ Q _)] using hsum_prob
      have hm1_nn : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg m₁
      exact hsq.trans ((mul_le_mul_of_nonneg_left h_sum_sq hm1_nn).trans_eq (mul_one _))
    exact Real.le_sqrt_of_sq_le hsq2
  have h_m1_sqrt : Real.sqrt m₁ ≤ Real.sqrt (2 * btilde / I₀) + 1 := by
    have hm1_le : (m₁ : ℝ) ≤ 2 * btilde / I₀ + 1 := by
      dsimp [m₁]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 2 * btilde / I₀)]
    have h_add : Real.sqrt (2 * btilde / I₀ + 1) ≤ Real.sqrt (2 * btilde / I₀) + 1 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq_pos : 0 ≤ 2 * btilde / I₀ := by positivity
      nlinarith [Real.sqrt_nonneg (2 * btilde / I₀), Real.sq_sqrt hsq_pos]
    exact (Real.sqrt_le_sqrt hm1_le).trans h_add
  have h_mul_le : Real.sqrt 2 * scale * Real.sqrt m₁ ≤
      2 * scale * Real.sqrt (btilde / I₀) + Real.sqrt 2 * scale := by
    have h_eq : Real.sqrt 2 * scale * (Real.sqrt (2 * btilde / I₀) + 1) =
        2 * scale * Real.sqrt (btilde / I₀) + Real.sqrt 2 * scale := by
      rw [show 2 * btilde / I₀ = 2 * (btilde / I₀) by ring, Real.sqrt_mul zero_le_two]
      calc Real.sqrt 2 * scale * (Real.sqrt 2 * Real.sqrt (btilde / I₀) + 1)
          = (Real.sqrt 2 * Real.sqrt 2) * scale * Real.sqrt (btilde / I₀) + Real.sqrt 2 * scale :=
            by ring
        _ = 2 * scale * Real.sqrt (btilde / I₀) + Real.sqrt 2 * scale := by
            rw [Real.mul_self_sqrt zero_le_two]
    exact (mul_le_mul_of_nonneg_left h_m1_sqrt (by positivity)).trans_eq h_eq
  calc ∑ i ∈ Finset.range m₁, ∫⁻ p,
        {p' | auxStop ℓ m₀ btilde p' = ((i + 2 : ℕ) : WithTop ℕ)}.indicator
          (fun p' ↦ ENNReal.ofReal |p'.2 i|) p ∂Q
      ≤ ∑ i ∈ Finset.range m₁, ENNReal.ofReal (Real.sqrt 2 * scale) *
          (Q {p | auxStop ℓ m₀ btilde p = ((i + 2 : ℕ) : WithTop ℕ)}) ^ (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ lintegral_noiseTerm_step_le hℓ hscale m₀ i
    _ = ENNReal.ofReal (Real.sqrt 2 * scale) *
          ∑ i ∈ Finset.range m₁,
            ENNReal.ofReal (Real.sqrt (Q.real {p | auxStop ℓ m₀ btilde p =
              ((i + 2 : ℕ) : WithTop ℕ)})) := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← ENNReal.ofReal_toReal (measure_ne_top Q _),
          ENNReal.ofReal_rpow_of_nonneg
            (ENNReal.toReal_nonneg
              (a := Q {p | auxStop ℓ m₀ btilde p = ((i + 2 : ℕ) : WithTop ℕ)}))
            (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← Real.sqrt_eq_rpow, ← measureReal_def]
    _ = ENNReal.ofReal (Real.sqrt 2 * scale *
          ∑ i ∈ Finset.range m₁,
            Real.sqrt (Q.real {p | auxStop ℓ m₀ btilde p = ((i + 2 : ℕ) : WithTop ℕ)})) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.sqrt_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 * scale * Real.sqrt (btilde / I₀) + Real.sqrt 2 * scale) :=
        ENNReal.ofReal_le_ofReal
          ((mul_le_mul_of_nonneg_left hcs_real (by positivity)).trans h_mul_le)

private lemma lintegral_noiseTerm_part2_le {μ₁ : Measure E} [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {scale btilde : ℝ} (hscale : 0 ≤ scale) (hbt : 0 < btilde)
    (m₀ : ℕ) :
    let Q := (preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
    let C₁ := rateOpt (∫ y, ℓ y ∂μ₁) c scale
    let m₁ : ℕ := Nat.floor (2 * btilde / ∫ y, ℓ y ∂μ₁) + 1
    ∑' j : ℕ, ∫⁻ p : (ℕ → E) × (ℕ → ℝ),
        {p' | auxStop ℓ m₀ btilde p' = ((m₁ + j + 2 : ℕ) : WithTop ℕ)}.indicator
          (fun p' ↦ ENNReal.ofReal |p'.2 (m₁ + j)|) p ∂Q ≤
      ENNReal.ofReal (2 * scale / (1 - Real.exp (-C₁ / 2))) := by
  let Q := (preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
  let I₀ := ∫ y, ℓ y ∂μ₁
  let lam := lamOpt I₀ c scale
  let C₁ := rateOpt I₀ c scale
  let m₁ : ℕ := Nat.floor (2 * btilde / I₀) + 1
  have hlam0 : 0 < lam := lamOpt_pos hI₀ c hscale
  have hC₁ : 0 < C₁ := rateOpt_pos hI₀ c hscale
  have hr_lt : Real.exp (-C₁ / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h_m1_ge : lam * btilde ≤ (m₁ : ℝ) * C₁ := by
    have hm1_gt : 2 * btilde / I₀ < (m₁ : ℝ) := by
      dsimp [m₁]; push_cast; exact Nat.lt_floor_add_one _
    have hI₀_ne : I₀ ≠ 0 := hI₀.ne'
    calc lam * btilde = (2 * btilde / I₀) * (lam * I₀ / 2) := by field_simp
      _ ≤ (m₁ : ℝ) * C₁ := mul_le_mul hm1_gt.le (rateOpt_ge hI₀ c hscale)
          (by positivity) (Nat.cast_nonneg m₁)
  have h_term : ∀ j : ℕ, ∫⁻ p,
      {p' | auxStop ℓ m₀ btilde p' = ((m₁ + j + 2 : ℕ) : WithTop ℕ)}.indicator
        (fun p' ↦ ENNReal.ofReal |p'.2 (m₁ + j)|) p ∂Q ≤
      ENNReal.ofReal (2 * scale * (Real.exp (-C₁ / 2)) ^ j) := fun j ↦ by
    have hsub : {p : (ℕ → E) × (ℕ → ℝ) |
        auxStop ℓ m₀ btilde p = ((m₁ + j + 2 : ℕ) : WithTop ℕ)} ⊆
        {p : (ℕ → E) × (ℕ → ℝ) | ((m₁ + j + 1 : ℕ) : WithTop ℕ) < auxStop ℓ m₀ btilde p} :=
      fun p hp ↦ by
        change auxStop ℓ m₀ btilde p = ((m₁ + j + 2 : ℕ) : WithTop ℕ) at hp
        change ((m₁ + j + 1 : ℕ) : WithTop ℕ) < auxStop ℓ m₀ btilde p
        rw [hp]
        exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self (m₁ + j + 1))
    have h_prob : Q {p | auxStop ℓ m₀ btilde p = ((m₁ + j + 2 : ℕ) : WithTop ℕ)} ≤
        ENNReal.ofReal (2 * Real.exp (lam * btilde) *
          Real.exp (-((m₁ + j + 1 : ℕ) : ℝ) * C₁)) :=
      (measure_mono hsub).trans (measure_lt_auxStop_le hℓ hsubG hI₀ hscale hbt.le m₀ _)
    have h_rpow : (Q {p | auxStop ℓ m₀ btilde p = ((m₁ + j + 2 : ℕ) : WithTop ℕ)}) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt 2 *
          Real.exp ((lam * btilde - ((m₁ + j + 1 : ℕ) : ℝ) * C₁) / 2)) := by
      refine (ENNReal.rpow_le_rpow h_prob (by norm_num)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 2 * Real.exp (lam * btilde) *
            Real.exp (-((m₁ + j + 1 : ℕ) : ℝ) * C₁)) (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← Real.sqrt_eq_rpow,
        show 2 * Real.exp (lam * btilde) * Real.exp (-((m₁ + j + 1 : ℕ) : ℝ) * C₁) =
          2 * (Real.exp (lam * btilde) * Real.exp (-((m₁ + j + 1 : ℕ) : ℝ) * C₁)) by ring,
        Real.sqrt_mul zero_le_two, ← Real.exp_add, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
      congr 2; rw [one_div, ← div_eq_mul_inv, sub_eq_add_neg, neg_mul]
    have h_exp_le : (lam * btilde - ((m₁ + j + 1 : ℕ) : ℝ) * C₁) / 2 ≤
        -(j : ℝ) * (C₁ / 2) := by push_cast; nlinarith [hC₁.le]
    refine (lintegral_noiseTerm_step_le hℓ hscale m₀ (m₁ + j)).trans ?_
    refine (mul_le_mul_of_nonneg_left h_rpow zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.sqrt 2 * scale *
          (Real.sqrt 2 * Real.exp ((lam * btilde - ((m₁ + j + 1 : ℕ) : ℝ) * C₁) / 2))
        = (Real.sqrt 2 * Real.sqrt 2) * scale *
            Real.exp ((lam * btilde - ((m₁ + j + 1 : ℕ) : ℝ) * C₁) / 2) := by ring
      _ = 2 * scale * Real.exp ((lam * btilde - ((m₁ + j + 1 : ℕ) : ℝ) * C₁) / 2) := by
          rw [Real.mul_self_sqrt zero_le_two]
      _ ≤ 2 * scale * Real.exp (-(j : ℝ) * (C₁ / 2)) := by gcongr
      _ = 2 * scale * (Real.exp (-C₁ / 2)) ^ j := by rw [← Real.exp_nat_mul]; congr 2; ring
  calc ∑' j : ℕ, ∫⁻ p,
        {p' | auxStop ℓ m₀ btilde p' = ((m₁ + j + 2 : ℕ) : WithTop ℕ)}.indicator
          (fun p' ↦ ENNReal.ofReal |p'.2 (m₁ + j)|) p ∂Q
      ≤ ∑' j : ℕ, ENNReal.ofReal (2 * scale * (Real.exp (-C₁ / 2)) ^ j) := tsum_le_tsum h_term
    _ = ENNReal.ofReal (∑' j : ℕ, 2 * scale * (Real.exp (-C₁ / 2)) ^ j) := by
        refine (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) ?_).symm
        exact (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _
    _ = ENNReal.ofReal (2 * scale / (1 - Real.exp (-C₁ / 2))) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt, ← div_eq_mul_inv]

/-- Laplace noise expectation bound $\mathbf{E}_0[|Z_{\nu - 1}^{(m_0)}|]$ via the Part I/II
splitting at $m_1 = \lfloor 2\tilde b / I_0 \rfloor + 1$. -/
lemma lintegral_relaxedNoise_stopped_le {μ₁ : Measure E} [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) {scale btilde : ℝ} (hscale : 0 ≤ scale) (hbt : 0 < btilde)
    (m₀ : ℕ) :
    let Q := (preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
    let C₁ := rateOpt (∫ y, ℓ y ∂μ₁) c scale
    ∫⁻ p : (ℕ → E) × (ℕ → ℝ),
        ENNReal.ofReal |relaxedNoise m₀ ((auxStop ℓ m₀ btilde p).untopA - 1) p.2| ∂Q ≤
      ENNReal.ofReal (2 * scale * Real.sqrt (btilde / ∫ y, ℓ y ∂μ₁) + Real.sqrt 2 * scale +
        2 * scale / (1 - Real.exp (-C₁ / 2))) := by
  let Q := (preChangeStreamLaw μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale)
  let I₀ := ∫ y, ℓ y ∂μ₁
  let C₁ := rateOpt I₀ c scale
  let ν := auxStop ℓ m₀ btilde
  have hτ := isStoppingTime_auxStop hℓ m₀ btilde
  have hae_fin := hτ.ae_ne_top_of_lintegral_toENNReal_ne_top
    (lintegral_auxStop_ne_top hℓ hsubG hI₀ hscale hbt.le m₀)
  let T : ℕ → (ℕ → E) × (ℕ → ℝ) → ℝ≥0∞ := fun i p ↦
    {p' | ν p' = ((i + 2 : ℕ) : WithTop ℕ)}.indicator (fun p' ↦ ENNReal.ofReal |p'.2 i|) p
  have hT_meas : ∀ i, Measurable (T i) := fun i ↦
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((measurable_pi_apply i).comp measurable_snd))).indicator
      (hτ.measurable' (measurableSet_singleton _))
  have hae_le : (fun p : (ℕ → E) × (ℕ → ℝ) ↦
      ENNReal.ofReal |relaxedNoise m₀ ((ν p).untopA - 1) p.2|) ≤ᵐ[Q] fun p ↦ ∑' i : ℕ, T i p := by
    filter_upwards [hae_fin] with p hp
    have h1 := one_le_auxStop ℓ m₀ btilde p
    lift ν p to ℕ using hp with k hk
    have hk1 : 1 ≤ k := WithTop.coe_le_coe.mp (hk ▸ h1)
    change ENNReal.ofReal |relaxedNoise m₀ (((k : WithTop ℕ)).untopA - 1) p.2| ≤ _
    rw [show ((k : WithTop ℕ)).untopA = k from rfl]
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp [relaxedNoise]
    · obtain ⟨i, hi⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
      subst hi
      have hterm : ENNReal.ofReal |relaxedNoise m₀ (i + 1) p.2| ≤ T i p := by
        dsimp [T]
        rw [Set.indicator_of_mem (show p ∈ {p' | ν p' = ((i + 2 : ℕ) : WithTop ℕ)} from hk.symm)]
        dsimp [relaxedNoise]; split_ifs <;> simp
      exact hterm.trans (le_tsum (fun j ↦ T j p) i)
  let m₁ : ℕ := Nat.floor (2 * btilde / I₀) + 1
  have hC₁ : 0 < C₁ := rateOpt_pos hI₀ c hscale
  have hden : 0 < 1 - Real.exp (-C₁ / 2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h_split_nat : ∀ m (a : ℕ → ℝ≥0∞),
      (∑' i : ℕ, a i) = (∑ i ∈ Finset.range m, a i) + ∑' j : ℕ, a (m + j) := by
    intro m
    induction m with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      rw [ih a, Finset.sum_range_succ, add_assoc]
      congr 1
      rw [tsum_eq_zero_add' CompleteLattice.summable, add_zero]
      congr 1; exact tsum_congr fun j ↦ by congr 1; omega
  calc ∫⁻ p, ENNReal.ofReal |relaxedNoise m₀ ((ν p).untopA - 1) p.2| ∂Q
      ≤ ∫⁻ p, ∑' i : ℕ, T i p ∂Q := lintegral_mono_ae hae_le
    _ = ∑' i : ℕ, ∫⁻ p, T i p ∂Q := lintegral_tsum fun i ↦ (hT_meas i).aemeasurable
    _ = (∑ i ∈ Finset.range m₁, ∫⁻ p, T i p ∂Q) + ∑' j : ℕ, ∫⁻ p, T (m₁ + j) p ∂Q :=
        h_split_nat m₁ (fun i ↦ ∫⁻ p, T i p ∂Q)
    _ ≤ ENNReal.ofReal (2 * scale * Real.sqrt (btilde / I₀) + Real.sqrt 2 * scale) +
          ENNReal.ofReal (2 * scale / (1 - Real.exp (-C₁ / 2))) :=
        add_le_add (lintegral_noiseTerm_part1_le hℓ hscale hbt hI₀ m₀)
          (lintegral_noiseTerm_part2_le hℓ hsubG hI₀ hscale hbt m₀)
    _ = ENNReal.ofReal (2 * scale * Real.sqrt (btilde / I₀) + Real.sqrt 2 * scale +
          2 * scale / (1 - Real.exp (-C₁ / 2))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end WaldAndNoise

/-! ### Potential-measure unit-interval hitting bound -/

section PotentialMeasure

variable {E : Type*} [MeasurableSpace E]

/-- Uniform renewal potential constant bounding
$\sum_{t=0}^\infty \mathbf{P}_0(U_t \in [u-1, u))$. -/
noncomputable def potentialConst (I₀ : ℝ) (c : ℝ≥0) : ℝ :=
  let lam₀ := I₀ / ((c : ℝ) + 1)
  let C₀ := lam₀ * I₀ - (c : ℝ) * lam₀ ^ 2 / 2
  Real.exp lam₀ / (1 - Real.exp (-C₀))

lemma potentialConst_pos {I₀ : ℝ} (hI₀ : 0 < I₀) (c : ℝ≥0) :
    0 < potentialConst I₀ c := by
  dsimp [potentialConst]
  have hlam₀ : 0 < I₀ / ((c : ℝ) + 1) := div_pos hI₀ (by positivity)
  have hc_le : (c : ℝ) * (I₀ / ((c : ℝ) + 1)) ≤ I₀ := by
    have h1 : (c : ℝ) * (I₀ / ((c : ℝ) + 1)) ≤ ((c : ℝ) + 1) * (I₀ / ((c : ℝ) + 1)) := by
      nlinarith
    have h2 : ((c : ℝ) + 1) * (I₀ / ((c : ℝ) + 1)) = I₀ := mul_div_cancel₀ _ (by positivity)
    linarith
  have hC₀ : 0 < (I₀ / ((c : ℝ) + 1)) * I₀ - (c : ℝ) * (I₀ / ((c : ℝ) + 1)) ^ 2 / 2 := by
    nlinarith
  exact div_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hC₀)))

private lemma tsum_measure_auxPartialSum_lt_one_le {μ₁ : Measure E} [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) :
    ∑' k : ℕ, (preChangeStreamLaw μ₁) {x | auxPartialSum ℓ k x < 1} ≤
      ENNReal.ofReal (potentialConst (∫ y, ℓ y ∂μ₁) c) := by
  let P₁ := preChangeStreamLaw μ₁
  let I₀ := ∫ y, ℓ y ∂μ₁
  let lam₀ := I₀ / ((c : ℝ) + 1)
  let C₀ := lam₀ * I₀ - (c : ℝ) * lam₀ ^ 2 / 2
  have hlam₀ : 0 < lam₀ := div_pos hI₀ (by positivity)
  have hc_le : (c : ℝ) * lam₀ ≤ I₀ := by
    have h1 : (c : ℝ) * lam₀ ≤ ((c : ℝ) + 1) * lam₀ := by nlinarith
    have h2 : ((c : ℝ) + 1) * lam₀ = I₀ := mul_div_cancel₀ _ (by positivity)
    linarith
  have hC₀ : 0 < C₀ := by dsimp [C₀]; nlinarith
  have hr_lt : Real.exp (-C₀) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hC₀)
  have hk_le : ∀ k : ℕ, P₁ {x | auxPartialSum ℓ k x < 1} ≤
      ENNReal.ofReal (Real.exp lam₀ * (Real.exp (-C₀)) ^ k) := fun k ↦ by
    let f : (ℕ → E) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-lam₀ * auxPartialSum ℓ k x))
    have hf : Measurable f := ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        ((auxPartialSum_measurable hℓ k).mono ((dataFiltration E).le k) le_rfl)))
    let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-lam₀))
    have hsub : {x | auxPartialSum ℓ k x < 1} ⊆ {x | K ≤ f x} := fun x hx ↦ by
      dsimp [K, f]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [Set.mem_ofPred_eq.mp hx]))
    have hK : K * P₁ {x | auxPartialSum ℓ k x < 1} ≤ ENNReal.ofReal ((Real.exp (-C₀)) ^ k) := by
      refine (mul_le_mul_right (measure_mono hsub) K).trans
        ((mul_meas_ge_le_lintegral₀ hf.aemeasurable K).trans ?_)
      have hexp_eq : -C₀ = -lam₀ * (∫ y, ℓ y ∂μ₁) + (c : ℝ) * lam₀ ^ 2 / 2 := by
        dsimp [C₀, I₀]; ring
      rw [hexp_eq]
      exact lintegral_exp_neg_mul_auxPartialSum_le hℓ hsubG lam₀ k
    calc P₁ {x | auxPartialSum ℓ k x < 1}
        = ENNReal.ofReal (Real.exp lam₀) * (K * P₁ {x | auxPartialSum ℓ k x < 1}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp lam₀) * ENNReal.ofReal ((Real.exp (-C₀)) ^ k) := by gcongr
      _ = ENNReal.ofReal (Real.exp lam₀ * (Real.exp (-C₀)) ^ k) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  calc ∑' k : ℕ, P₁ {x | auxPartialSum ℓ k x < 1}
      ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp lam₀ * (Real.exp (-C₀)) ^ k) := tsum_le_tsum hk_le
    _ = ENNReal.ofReal (∑' k : ℕ, Real.exp lam₀ * (Real.exp (-C₀)) ^ k) := by
        refine (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) ?_).symm
        exact (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _
    _ = ENNReal.ofReal (potentialConst I₀ c) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt,
          ← div_eq_mul_inv]; rfl

private lemma tsum_measure_auxPartialSum_Ico_unit_le {μ₁ : Measure E} [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) (u : ℝ) :
    ∑' t : ℕ, (preChangeStreamLaw μ₁) {x | u - 1 ≤ auxPartialSum ℓ t x ∧ auxPartialSum ℓ t x < u} ≤
      ENNReal.ofReal (potentialConst (∫ y, ℓ y ∂μ₁) c) := by
  let P₁ := preChangeStreamLaw μ₁
  let T : (ℕ → E) → WithTop ℕ := hittingAfter (auxPartialSum ℓ) (Set.Ici (u - 1)) 0
  have hT_stop : IsStoppingTime (dataFiltration E) T :=
    ((stronglyAdapted_partialSumProcess (ℱ := dataFiltration E) fun k ↦
      (hℓ.comp (measurable_dataFiltration_succ E k)).stronglyMeasurable).adapted
      ).isStoppingTime_hittingAfter measurableSet_Ici
  have hshift_sum : ∀ m k (x : ℕ → E),
      auxPartialSum ℓ (m + k) x =
        auxPartialSum ℓ m x + auxPartialSum ℓ k (fun j ↦ x (m + j)) := by
    intro m k x
    induction k with
    | zero => simp [auxPartialSum]
    | succ r ih =>
      have hlhs : auxPartialSum ℓ (m + (r + 1)) x = auxPartialSum ℓ (m + r) x + ℓ (x (m + r)) := by
        rw [← add_assoc]; exact partialSumProcess_succ _ (m + r) x
      have hrhs : auxPartialSum ℓ (r + 1) (fun j ↦ x (m + j)) =
          auxPartialSum ℓ r (fun j ↦ x (m + j)) + ℓ (x (m + r)) :=
        partialSumProcess_succ _ r (fun j ↦ x (m + j))
      rw [hlhs, hrhs, ih, add_assoc]
  let A : ℕ → ℕ → Set (ℕ → E) := fun m k ↦
    {x | T x = (m : WithTop ℕ)} ∩ {x | auxPartialSum ℓ k (fun j ↦ x (m + j)) < 1}
  have h_sub : ∀ t : ℕ,
      {x | u - 1 ≤ auxPartialSum ℓ t x ∧ auxPartialSum ℓ t x < u} ⊆
        ⋃ m ∈ Finset.range (t + 1), A m (t - m) := fun t x ⟨hlo, hhi⟩ ↦ by
    have hT_le : T x ≤ (t : WithTop ℕ) :=
      hittingAfter_le_iff.mpr ⟨t, ⟨Nat.zero_le t, le_rfl⟩, hlo⟩
    have hT_ne : T x ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hT_le
    lift T x to ℕ using hT_ne with m hm
    have hmt : m ≤ t := WithTop.coe_le_coe.mp (hm ▸ hT_le)
    have hmem : u - 1 ≤ auxPartialSum ℓ m x := by
      have hm_set := hittingAfter_mem_set_of_ne_top (hm ▸ WithTop.coe_ne_top : T x ≠ ⊤)
      change auxPartialSum ℓ (T x).untopA x ∈ Set.Ici (u - 1) at hm_set
      rwa [← hm] at hm_set
    refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hmt)) ⟨hm.symm, ?_⟩
    rw [Set.mem_ofPred_eq]
    have h_eq := hshift_sum m (t - m) x
    rw [Nat.add_sub_of_le hmt] at h_eq
    linarith
  have h_ind_meas : ∀ m k : ℕ, P₁ (A m k) =
      P₁ {x | T x = (m : WithTop ℕ)} * P₁ {x | auxPartialSum ℓ k x < 1} := fun m k ↦ by
    let S : Set ℕ := {i | i < m}
    let R : Set ℕ := {i | m ≤ i}
    have hSR : Disjoint S R := Set.disjoint_left.mpr fun i hi1 hi2 ↦
      (Set.mem_ofPred_eq.mp hi1).not_ge (Set.mem_ofPred_eq.mp hi2)
    have hind : (S.domRestrict : (ℕ → E) → S → E) ⟂ᵢ[P₁] (R.domRestrict : (ℕ → E) → R → E) := by
      rw [show P₁ = Measure.infinitePi fun _ ↦ μ₁ from preChangeStreamLaw_def μ₁]
      exact TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ μ₁) hSR
    have hTm_meas : MeasurableSet[dataFiltration E m] {x | T x = (m : WithTop ℕ)} :=
      hT_stop.measurableSet_eq m
    have hF_le : dataFiltration E m ≤
        MeasurableSpace.comap (S.domRestrict : (ℕ → E) → S → E) inferInstance := by
      rw [dataFiltration_def]
      refine iSup₂_le fun j hj ↦ ?_
      change MeasurableSpace.comap
          ((fun z : S → E ↦ z ⟨j, hj⟩) ∘ (S.domRestrict : (ℕ → E) → S → E)) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨j, hj⟩ : S)).comap_le
    have hR_proj : Measurable (fun (z : R → E) j ↦ z ⟨m + j, Nat.le_add_right m j⟩) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply (⟨m + j, Nat.le_add_right m j⟩ : R)
    have hk_meas_set : MeasurableSet {x : ℕ → E | auxPartialSum ℓ k x < 1} :=
      measurableSet_lt ((auxPartialSum_measurable hℓ k).mono ((dataFiltration E).le k) le_rfl)
        measurable_const
    obtain ⟨s₀, hs₀_meas, hs₀_eq⟩ := hF_le _ hTm_meas
    have h_mul := hind.measure_inter_preimage_eq_mul s₀
      ((fun z : R → E ↦ fun j ↦ z ⟨m + j, Nat.le_add_right m j⟩) ⁻¹' {y | auxPartialSum ℓ k y < 1})
      hs₀_meas (hR_proj hk_meas_set)
    have hpreR : (R.domRestrict : (ℕ → E) → R → E) ⁻¹'
        ((fun z : R → E ↦ fun j ↦ z ⟨m + j, Nat.le_add_right m j⟩) ⁻¹'
          {y | auxPartialSum ℓ k y < 1}) =
        {x | auxPartialSum ℓ k (fun j ↦ x (m + j)) < 1} := by ext x; simp [Set.domRestrict]
    rw [hs₀_eq, hpreR] at h_mul
    have hmap_shift : P₁.map (fun x : ℕ → E ↦ fun j ↦ x (m + j)) = P₁ := by
      rw [show P₁ = Measure.infinitePi fun _ ↦ μ₁ from preChangeStreamLaw_def μ₁,
        Measure.map_infinitePi_infinitePi_of_inj (add_right_injective m)]
    have h_shift_meas : P₁ {x | auxPartialSum ℓ k (fun j ↦ x (m + j)) < 1} =
        (P₁.map (fun x : ℕ → E ↦ fun j ↦ x (m + j))) {x | auxPartialSum ℓ k x < 1} := by
      rw [Measure.map_apply (Measurable.of_eval fun j ↦ measurable_pi_apply (m + j)) hk_meas_set]
      rfl
    rw [h_mul, h_shift_meas, hmap_shift]
  have h_disj_T : Pairwise (Disjoint on fun m : ℕ ↦ {x : ℕ → E | T x = (m : WithTop ℕ)}) := by
    intro m₁ m₂ hm
    rw [Function.onFun, Set.disjoint_left]
    intro x h1 h2
    rw [Set.mem_ofPred_eq] at h1 h2
    exact hm (WithTop.coe_injective (h1.symm.trans h2))
  have h_sum_T : ∑' m : ℕ, P₁ {x | T x = (m : WithTop ℕ)} ≤ 1 := by
    rw [← measure_iUnion h_disj_T fun m ↦ (dataFiltration E).le m _ (hT_stop.measurableSet_eq m)]
    exact (measure_mono (Set.subset_univ _)).trans (by simp)
  let f : ℕ → ℕ → ℝ≥0∞ := fun t m ↦
    if m ≤ t then P₁ {x | T x = (m : WithTop ℕ)} * P₁ {x | auxPartialSum ℓ (t - m) x < 1} else 0
  have h_t_le : ∀ t : ℕ, P₁ {x | u - 1 ≤ auxPartialSum ℓ t x ∧ auxPartialSum ℓ t x < u} ≤
      ∑' m : ℕ, f t m := fun t ↦ by
    calc P₁ {x | u - 1 ≤ auxPartialSum ℓ t x ∧ auxPartialSum ℓ t x < u}
        ≤ P₁ (⋃ m ∈ Finset.range (t + 1), A m (t - m)) := measure_mono (h_sub t)
      _ ≤ ∑ m ∈ Finset.range (t + 1), P₁ (A m (t - m)) := measure_biUnion_finset_le _ _
      _ = ∑ m ∈ Finset.range (t + 1), f t m := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          dsimp [f]; rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), h_ind_meas]
      _ = ∑' m : ℕ, f t m := by
          refine (tsum_eq_sum (s := Finset.range (t + 1)) fun m hm ↦ ?_).symm
          dsimp [f]
          exact ite_eq_right (by have := Finset.mem_range.not.mp hm; omega)
  calc ∑' t : ℕ, P₁ {x | u - 1 ≤ auxPartialSum ℓ t x ∧ auxPartialSum ℓ t x < u}
      ≤ ∑' t : ℕ, ∑' m : ℕ, f t m := tsum_le_tsum h_t_le
    _ = ∑' m : ℕ, ∑' t : ℕ, f t m := tsum_comm
    _ = ∑' m : ℕ, P₁ {x | T x = (m : WithTop ℕ)} *
          ∑' k : ℕ, P₁ {x | auxPartialSum ℓ k x < 1} := by
        refine tsum_congr fun m ↦ ?_
        rw [← ENNReal.tsum_mul_left]
        have h_eq_shift :
            (∑' k : ℕ, P₁ {x | T x = (m : WithTop ℕ)} * P₁ {x | auxPartialSum ℓ k x < 1}) =
              ∑' k : ℕ, f (m + k) m := by
          refine tsum_congr fun k ↦ ?_
          dsimp [f]; rw [ite_eq_left (Nat.le_add_right m k), Nat.add_sub_cancel_left]
        rw [h_eq_shift]
        exact (Function.Injective.tsum_eq (g := fun k : ℕ ↦ m + k) (f := fun t ↦ f t m)
          (fun _ _ h ↦ add_left_cancel h) fun t ht ↦ by
            have hmt : m ≤ t := by by_contra h; simp [f, h] at ht
            exact ⟨t - m, Nat.add_sub_of_le hmt⟩).symm
    _ = (∑' m : ℕ, P₁ {x | T x = (m : WithTop ℕ)}) *
          ∑' k : ℕ, P₁ {x | auxPartialSum ℓ k x < 1} := ENNReal.tsum_mul_right
    _ ≤ 1 * ENNReal.ofReal (potentialConst (∫ y, ℓ y ∂μ₁) c) :=
        mul_le_mul h_sum_T (tsum_measure_auxPartialSum_lt_one_le hℓ hsubG hI₀) zero_le zero_le
    _ = ENNReal.ofReal (potentialConst (∫ y, ℓ y ∂μ₁) c) := one_mul _

/-- Uniform renewal potential bound on intervals $[u - L, u)$ of length $L \ge 0$. -/
lemma tsum_measure_auxPartialSum_Ico_le {μ₁ : Measure E} [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {c : ℝ≥0}
    (hsubG : HasSubgaussianMGF (fun x ↦ ℓ x - ∫ y, ℓ y ∂μ₁) c μ₁)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) (u : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∑' t : ℕ, (preChangeStreamLaw μ₁) {x | u - L ≤ auxPartialSum ℓ t x ∧ auxPartialSum ℓ t x < u} ≤
      ENNReal.ofReal ((L + 1) * potentialConst (∫ y, ℓ y ∂μ₁) c) := by
  let P₁ := preChangeStreamLaw μ₁
  let K : ℕ := Nat.ceil L
  have h_sub : ∀ t : ℕ,
      {x | u - L ≤ auxPartialSum ℓ t x ∧ auxPartialSum ℓ t x < u} ⊆
        ⋃ j ∈ Finset.range K,
          {x | (u - j) - 1 ≤ auxPartialSum ℓ t x ∧ auxPartialSum ℓ t x < u - j} := by
    intro t x ⟨hlo, hhi⟩
    have hpos : 0 < u - auxPartialSum ℓ t x := sub_pos.mpr hhi
    have hleK : u - auxPartialSum ℓ t x ≤ K := by
      have := Nat.le_ceil L; linarith
    let m : ℕ := Nat.ceil (u - auxPartialSum ℓ t x)
    have hm_pos : 0 < m := Nat.ceil_pos.mpr hpos
    have hm_le : m ≤ K := Nat.ceil_le.mpr hleK
    let j : ℕ := m - 1
    have hj_lt : j < K := by omega
    have hj_gt : (j : ℝ) < u - auxPartialSum ℓ t x := by
      by_contra h; push Not at h; have hceil_le : m ≤ j := Nat.ceil_le.mpr h; omega
    have h_ceil_ge : u - auxPartialSum ℓ t x ≤ (m : ℝ) := Nat.le_ceil _
    have hm_eq : (m : ℝ) = (j : ℝ) + 1 := by exact_mod_cast (by omega : m = j + 1)
    refine Set.mem_biUnion (Finset.mem_range.mpr hj_lt) ⟨?_, ?_⟩ <;> linarith
  have hK_le : (K : ℝ) ≤ L + 1 := by
    by_cases hL0 : L = 0
    · simp [K, hL0]
    · exact (Nat.ceil_lt_add_one hL).le
  calc ∑' t : ℕ, P₁ {x | u - L ≤ auxPartialSum ℓ t x ∧ auxPartialSum ℓ t x < u}
      ≤ ∑' t : ℕ, ∑ j ∈ Finset.range K,
          P₁ {x | (u - j) - 1 ≤ auxPartialSum ℓ t x ∧ auxPartialSum ℓ t x < u - j} :=
        tsum_le_tsum fun t ↦ (measure_mono (h_sub t)).trans (measure_biUnion_finset_le _ _)
    _ = ∑ j ∈ Finset.range K, ∑' t : ℕ,
          P₁ {x | (u - j) - 1 ≤ auxPartialSum ℓ t x ∧ auxPartialSum ℓ t x < u - j} :=
        Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable
    _ ≤ ∑ _j ∈ Finset.range K, ENNReal.ofReal (potentialConst (∫ y, ℓ y ∂μ₁) c) :=
        Finset.sum_le_sum fun j _ ↦ tsum_measure_auxPartialSum_Ico_unit_le hℓ hsubG hI₀ (u - j)
    _ = ENNReal.ofReal (K * potentialConst (∫ y, ℓ y ∂μ₁) c) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
    _ ≤ ENNReal.ofReal ((L + 1) * potentialConst (∫ y, ℓ y ∂μ₁) c) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK_le (potentialConst_pos hI₀ c).le)

end PotentialMeasure

end Papers.arxiv_2509_02768
