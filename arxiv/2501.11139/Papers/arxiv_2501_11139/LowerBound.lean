module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dian Jin, Yuqian Zhang, Qiaosheng Zhang,
   "Community Detection for Contextual-LSBM: Theoretical Limitations of Misclassification Rate
   and Efficient Algorithms", arXiv:2501.11139 (v3), https://arxiv.org/abs/2501.11139. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11139.Divergence
public import Papers.arxiv_2501_11139.PerturbedModel

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Information-Theoretic Misclassification Lower Bound (`thm:main`)

Formalizes the finite-`n` non-asymptotic lower bound `finite_n_misclassification_lower_bound`,
Theorem 1 (`thm:main`, `main.tex:413-419, 602-778`) as `theorem_main_lower_bound` (which cleanly
generalizes `thm:main` by not requiring `p̄ = ω(1/n)`, `p̄ = o(1)`, or `η₂ = o(n)`), and the
joint non-vacuity witness `exists_thm_main_hypotheses_inhabited` verifying all standing and
asymptotic hypotheses simultaneously on a concrete sequence.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2501_11139

private lemma alpha_pos {K : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α) (k : Fin K) : 0 < α k :=
  ((isValidAlpha_iff α).mp hα).1 k

private lemma alpha_sum {K : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α) : ∑ k, α k = 1 :=
  ((isValidAlpha_iff α).mp hα).2

private lemma exists_edgeProb_pos {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (k₁ k₂ : Fin K) : ∃ l : Fin (L + 1), 0 < P k₁ k₂ l := by
  have hP' := (isValidEdgeProb_iff P).mp hP
  by_contra hno; push Not at hno
  linarith [hP'.2.1 k₁ k₂, show ∑ l, P k₁ k₂ l = 0 from
    Finset.sum_eq_zero fun l _ ↦ le_antisymm (hno l) (hP'.1 k₁ k₂ l)]

private lemma clsbmDivergence_nonneg {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    0 ≤ clsbmDivergence hK α hP μ n := by
  rw [clsbmDivergence_def]
  refine Finset.le_inf' _ _ fun p _ ↦ ?_
  rw [pairDivergence_def, attrDivOpt_eq]
  exact add_nonneg (edgeDivOpt_nonneg α hP p.1 p.2) (by positivity)

private lemma measurableSet_nodeError {K L d n : ℕ} (perm : Equiv.Perm (Fin K))
    {σHat : Estimator L d n K} (hmeas : Measurable (Function.uncurry σHat)) (i : Fin n) :
    MeasurableSet { ω : CLSBMSpace L d n K |
      perm (σHat (adjMatrices L n ω.2.1) ω.2.2 i) ≠ ω.1 i } :=
  (Set.toFinite {p : Fin K × Fin K | p.1 ≠ p.2}).measurableSet.preimage <|
    ((measurable_of_finite perm).comp ((measurable_pi_apply i).comp (hmeas.comp
      (((measurable_adjMatrices L n).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))))).prodMk
      ((measurable_pi_apply i).comp measurable_fst)

private lemma expectedMisclassified_eq_sum {K L d n : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (perm : Equiv.Perm (Fin K))
    {σHat : Estimator L d n K} (hmeas : Measurable (Function.uncurry σHat)) :
    expectedMisclassified (n := n) hP α μ perm σHat =
      ∑ i : Fin n, (clsbmMeasure (n := n) hP α μ
        { ω | perm (σHat (adjMatrices L n ω.2.1) ω.2.2 i) ≠ ω.1 i }).toReal := by
  have := isProbabilityMeasure_clsbmMeasure (n := n) hP hα μ
  let E (i : Fin n) : Set (CLSBMSpace L d n K) :=
    { ω | perm (σHat (adjMatrices L n ω.2.1) ω.2.2 i) ≠ ω.1 i }
  have hEm (i : Fin n) : MeasurableSet (E i) := measurableSet_nodeError perm hmeas i
  have hsum ω : (misclassifiedCount perm (σHat (adjMatrices L n ω.2.1) ω.2.2) ω.1 : ℝ) =
      ∑ i : Fin n, (E i).indicator (fun _ ↦ (1 : ℝ)) ω := by
    rw [misclassifiedCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : ω ∈ E i
    · have h' : perm (σHat (adjMatrices L n ω.2.1) ω.2.2 i) ≠ ω.1 i := h
      simp [h, h']
    · have h' : ¬ perm (σHat (adjMatrices L n ω.2.1) ω.2.2 i) ≠ ω.1 i := h
      simp [h, h']
  rw [expectedMisclassified_def]; simp_rw [hsum]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hEm i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun _ : CLSBMSpace L d n K ↦ (1 : ℝ)) = 1 from rfl,
    integral_indicator_one (hEm i), Measure.real_def]

private lemma exists_node_error_le_div {K L d n : ℕ} (hn : 1 ≤ n) {α : Fin K → ℝ}
    (hα : IsValidAlpha α) {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (perm : Equiv.Perm (Fin K))
    {σHat : Estimator L d n K} (hmeas : Measurable (Function.uncurry σHat)) :
    ∃ i₀ : Fin n, (clsbmMeasure (n := n) hP α μ
        { ω | perm (σHat (adjMatrices L n ω.2.1) ω.2.2 i₀) ≠ ω.1 i₀ }).toReal ≤
      expectedMisclassified (n := n) hP α μ perm σHat / n := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let f (i : Fin n) : ℝ :=
    (clsbmMeasure (n := n) hP α μ
      { ω | perm (σHat (adjMatrices L n ω.2.1) ω.2.2 i) ≠ ω.1 i }).toReal
  obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_min_image f hne
  refine ⟨i₀, ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ hn_pos, mul_comm, expectedMisclassified_eq_sum hα hP μ perm hmeas]
  calc (n : ℝ) * f i₀ = ∑ _ : Fin n, f i₀ := by simp
    _ ≤ ∑ i : Fin n, f i := Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)

/-! ### 1. Finite-`n` Non-Asymptotic Misclassification Lower Bound -/

/-- Non-asymptotic finite-`n` lower bound on the expected misclassification count under
`Assumption1`: for any `n ≥ 1`, `K ≥ 2`, measurable estimator `σHat`, and permutation `perm`
with `expectedMisclassified ≤ r` (`0 < r`), writing `αMin := min_k α_k`,
`log (n / r) - (log (2 / αMin) + 1) ≤ n * D + sqrt ((4 * η₁^4 / αMin) * (n * D))`. -/
theorem finite_n_misclassification_lower_bound {K L d n : ℕ}
    (hn : 1 ≤ n) (hK : 2 ≤ K) {α : Fin K → ℝ} (hα : IsValidAlpha α)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {η₁ η₂ : ℝ} (hAssump : Assumption1 P μ η₁ η₂)
    (perm : Equiv.Perm (Fin K)) {σHat : Estimator L d n K}
    (hmeas : Measurable (Function.uncurry σHat)) {r : ℝ} (hr : 0 < r)
    (hexp : expectedMisclassified (n := n) hP α μ perm σHat ≤ r) :
    let αMin : ℝ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ α
    Real.log ((n : ℝ) / r) - (Real.log (2 / αMin) + 1) ≤
      (n : ℝ) * clsbmDivergence hK α hP μ n +
        Real.sqrt ((4 * η₁ ^ 4 / αMin) * ((n : ℝ) * clsbmDivergence hK α hP μ n)) := by
  have := isProbabilityMeasure_clsbmMeasure (n := n) hP hα μ
  obtain ⟨hη₁, -, hbound, -⟩ := (assumption1_iff P μ η₁ η₂).mp hAssump
  obtain ⟨k₁, k₂, qA, Q_X, hmin, -, hB₁, hB₂⟩ :=
    exists_clsbmDivergence_minimizer hK hα hP hAssump n
  obtain ⟨hk, -, hqA_enn, -, hpair⟩ :=
    (isClsbmDivergenceMinimizer_iff hK α hP μ n k₁ k₂ qA Q_X).mp hmin
  have heq_kl := (eq_of_isClsbmDivergenceMinimizer hK hα hP hAssump hmin).1
  obtain ⟨l₀, hl₀⟩ := exists_edgeProb_pos hP k₁ k₁
  have hη_ge1 : 1 ≤ η₁ := le_of_mul_le_mul_right (by simpa using hbound l₀ k₁ k₁ k₁) hl₀
  have hrpow2 : η₁ ^ (2 : ℝ) = η₁ ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hBound₁ : ∀ k l, (qA k l).toReal ≤ η₁ ^ 2 * P k k₁ l := fun k l ↦
    (hB₁ k l).2.trans_eq (by rw [hrpow2])
  have hBound₂ : ∀ k l, (qA k l).toReal ≤ η₁ ^ 2 * P k k₂ l := fun k l ↦
    (hB₂ k l).2.trans_eq (by rw [hrpow2])
  have hSupp_of {r₀ : Fin K} (hBd : ∀ k l, (qA k l).toReal ≤ η₁ ^ 2 * P k r₀ l)
      (k : Fin K) (l : Fin (L + 1)) (h0 : P k r₀ l = 0) : qA k l = 0 := by
    have hle0 : (qA k l).toReal ≤ 0 := by simpa [h0] using hBd k l
    by_contra hne
    linarith [ENNReal.toReal_pos hne ((qA k).apply_ne_top l)]
  have hSupp₁ := hSupp_of hBound₁
  have hSupp₂ := hSupp_of hBound₂
  have hsub {r₀ : Fin K} (hs : ∀ k l, P k r₀ l = 0 → qA k l = 0) (k : Fin K) :
      (qA k).support ⊆ (edgePMF hP k r₀).support := fun l hl hpmf ↦ by
    have hp0 : P k r₀ l = 0 := by
      have h0 : ENNReal.ofReal (P k r₀ l) = 0 := by simpa [PMF.mem_support_iff, edgePMF_apply]
        using hpmf
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp h0) (((isValidEdgeProb_iff P).mp hP).1 k r₀ l)
    exact hl (hs k l hp0)
  have hDA_eq_kl :
      ∑ k, α k * (klDiv (qA k).toMeasure (edgePMF hP k k₁).toMeasure).toReal =
        edgeDivOpt α hP k₁ k₂ := by
    have hne : edgeDivENN α hP k₁ k₂ qA ≠ ⊤ := hqA_enn ▸ ENNReal.ofReal_ne_top
    have hto := toReal_edgeDivENN_of_ne_top hα hP hne
    rw [hqA_enn, ENNReal.toReal_ofReal (edgeDivOpt_nonneg α hP k₁ k₂), heq_kl, max_self] at hto
    exact heq_kl.trans hto.symm
  have hEq₁ : ∑ k, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k₁) =
      edgeDivOpt α hP k₁ k₂ := by
    calc ∑ k, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k₁)
        = ∑ k, α k * (klDiv (qA k).toMeasure (edgePMF hP k k₁).toMeasure).toReal := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [toReal_klDiv_pmf_eq_discreteKLDiv (hsub hSupp₁ k)]
          simp_rw [edgePMF_toReal]
      _ = edgeDivOpt α hP k₁ k₂ := hDA_eq_kl
  have hEq₂ : ∑ k, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k₂) =
      edgeDivOpt α hP k₁ k₂ := by
    calc ∑ k, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k₂)
        = ∑ k, α k * (klDiv (qA k).toMeasure (edgePMF hP k k₂).toMeasure).toReal := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [toReal_klDiv_pmf_eq_discreteKLDiv (hsub hSupp₂ k)]
          simp_rw [edgePMF_toReal]
      _ = ∑ k, α k * (klDiv (qA k).toMeasure (edgePMF hP k k₁).toMeasure).toReal := heq_kl.symm
      _ = edgeDivOpt α hP k₁ k₂ := hDA_eq_kl
  have hSupp_or : ∀ k l, (P k k₁ l = 0 ∨ P k k₂ l = 0) → qA k l = 0 := by
    rintro k l (h1 | h2)
    · exact hSupp₁ k l h1
    · exact hSupp₂ k l h2
  obtain ⟨i₀, hi₀⟩ := exists_node_error_le_div hn hα hP μ perm hmeas
  have hi₀_r : (clsbmMeasure (n := n) hP α μ
      { ω | perm (σHat (adjMatrices L n ω.2.1) ω.2.2 i₀) ≠ ω.1 i₀ }).toReal ≤ r / n :=
    hi₀.trans (div_le_div_of_nonneg_right hexp (Nat.cast_nonneg n))
  set DA := edgeDivOpt α hP k₁ k₂
  set D := clsbmDivergence hK α hP μ n
  set αMin : ℝ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ α
  have hαMin_pos : 0 < αMin :=
    (Finset.lt_inf'_iff ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).mpr fun k _ ↦ alpha_pos hα k
  have hαMin_le : αMin ≤ min (α k₁) (α k₂) :=
    le_min (Finset.inf'_le α (Finset.mem_univ k₁)) (Finset.inf'_le α (Finset.mem_univ k₂))
  have hα_sum2 : α k₁ + α k₂ ≤ 1 := by
    have hs : ∑ k ∈ ({k₁, k₂} : Finset (Fin K)), α k ≤ ∑ k : Fin K, α k :=
      Finset.sum_le_univ_sum_of_nonneg fun k ↦ (alpha_pos hα k).le
    rw [Finset.sum_pair hk, alpha_sum hα] at hs; exact hs
  have hD_eq : D = DA + (n : ℝ)⁻¹ * (‖μ k₁ - μ k₂‖ ^ 2 / 8) := by
    rw [← hpair, pairDivergence_def, attrDivOpt_eq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hDA_nn : 0 ≤ DA := edgeDivOpt_nonneg α hP k₁ k₂
  have hD_nn : 0 ≤ D := clsbmDivergence_nonneg hK α hP μ n
  have hnD_eq : (n : ℝ) * D = (n : ℝ) * DA + ‖μ k₁ - μ k₂‖ ^ 2 / 8 := by
    rw [hD_eq, mul_add, mul_inv_cancel_left₀ hn_pos.ne']
  set M : ℝ := ((n : ℝ) - 1) * DA + ‖μ k₁ - μ k₂‖ ^ 2 / 8
  set V : ℝ := ((n : ℝ) - 1) * (2 * η₁ ^ 4) * DA + ‖μ k₁ - μ k₂‖ ^ 2 / 4
  have hM_le : M ≤ (n : ℝ) * D := by dsimp only [M]; rw [hnD_eq]; linarith
  have hV_nn : 0 ≤ V := add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hn1) (by positivity))
    hDA_nn) (by positivity)
  have hV_le : V ≤ (2 * η₁ ^ 4) * ((n : ℝ) * D) := by
    have hη4 : 1 ≤ η₁ ^ 4 := by
      have : 1 ≤ η₁ ^ 2 := by nlinarith
      nlinarith
    have hX : ‖μ k₁ - μ k₂‖ ^ 2 / 4 ≤ (2 * η₁ ^ 4) * (‖μ k₁ - μ k₂‖ ^ 2 / 8) := by
      have hsq : 0 ≤ ‖μ k₁ - μ k₂‖ ^ 2 / 8 := by positivity
      calc ‖μ k₁ - μ k₂‖ ^ 2 / 4 = 2 * (‖μ k₁ - μ k₂‖ ^ 2 / 8) := by ring
        _ ≤ (2 * η₁ ^ 4) * (‖μ k₁ - μ k₂‖ ^ 2 / 8) := by nlinarith
    dsimp only [V]; rw [hnD_eq, mul_add]
    have hA : ((n : ℝ) - 1) * (2 * η₁ ^ 4) * DA ≤ (2 * η₁ ^ 4) * ((n : ℝ) * DA) := by
      have h2η : 0 ≤ 2 * η₁ ^ 4 := by positivity
      calc ((n : ℝ) - 1) * (2 * η₁ ^ 4) * DA = (2 * η₁ ^ 4) * (((n : ℝ) - 1) * DA) := by ring
        _ ≤ (2 * η₁ ^ 4) * ((n : ℝ) * DA) := mul_le_mul_of_nonneg_left (by linarith) h2η
    linarith
  set t : ℝ := Real.sqrt ((4 * η₁ ^ 4 / αMin) * ((n : ℝ) * D)) + 1
  have ht_pos : 0 < t := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  have ht_sq_gt : (4 * η₁ ^ 4 / αMin) * ((n : ℝ) * D) < t ^ 2 := by
    have harg_nn : 0 ≤ (4 * η₁ ^ 4 / αMin) * ((n : ℝ) * D) := by positivity
    have hsq := Real.sq_sqrt harg_nn
    have hrt := Real.sqrt_nonneg ((4 * η₁ ^ 4 / αMin) * ((n : ℝ) * D))
    dsimp only [t]; nlinarith
  have htail_le : (α k₁ + α k₂) * (V / t ^ 2) ≤ min (α k₁) (α k₂) / 2 := by
    have hVt : V / t ^ 2 ≤ αMin / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos ht_pos)]
      calc V ≤ (2 * η₁ ^ 4) * ((n : ℝ) * D) := hV_le
        _ = (αMin / 2) * ((4 * η₁ ^ 4 / αMin) * ((n : ℝ) * D)) := by
          field_simp [hαMin_pos.ne']; ring
        _ ≤ (αMin / 2) * t ^ 2 :=
          mul_le_mul_of_nonneg_left ht_sq_gt.le (half_pos hαMin_pos).le
    calc (α k₁ + α k₂) * (V / t ^ 2)
        ≤ 1 * (αMin / 2) :=
          mul_le_mul hα_sum2 hVt (div_nonneg hV_nn (sq_nonneg t)) zero_le_one
      _ ≤ min (α k₁) (α k₂) / 2 := by linarith
  have := isProbabilityMeasure_psiMeasure (n := n) hP hα μ i₀ k₁ k₂ qA
  let E : Set (CLSBMSpace L d n K) :=
    { ω | perm (σHat (adjMatrices L n ω.2.1) ω.2.2 i₀) ≠ ω.1 i₀ }
  let Lgood : Set (CLSBMSpace L d n K) :=
    { ω | pseudoLLR P μ i₀ k₁ k₂ qA ω ≤ M + t }
  let Lbad : Set (CLSBMSpace L d n K) :=
    { ω | M + t < pseudoLLR P μ i₀ k₁ k₂ qA ω }
  have hEm : MeasurableSet E := measurableSet_nodeError perm hmeas i₀
  have hsub_union : { ω : CLSBMSpace L d n K |
      perm (σHat (adjMatrices L n ω.2.1) ω.2.2 i₀) ≠ ω.1 i₀ ∧
        (ω.1 i₀ = k₁ ∨ ω.1 i₀ = k₂) } ⊆
      ((E ∩ perturbedEvent i₀ k₁ k₂) ∩ Lgood) ∪ (perturbedEvent i₀ k₁ k₂ ∩ Lbad) := by
    intro ω ⟨hEω, hPω⟩
    have hPm : ω ∈ perturbedEvent i₀ k₁ k₂ := (mem_perturbedEvent_iff i₀ k₁ k₂ ω).mpr hPω
    rcases le_or_gt (pseudoLLR P μ i₀ k₁ k₂ qA ω) (M + t) with hle | hgt
    · exact Or.inl ⟨⟨hEω, hPm⟩, hle⟩
    · exact Or.inr ⟨hPm, hgt⟩
  have hpsi_le :=
    (measure_mono (μ := psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA) hsub_union).trans
      (measure_union_le _ _)
  have hgood := psiMeasure_inter_pseudoLLR_le (n := n) hP α μ i₀ k₁ k₂ qA hSupp_or
    (hEm.inter (measurableSet_perturbedEvent i₀ k₁ k₂)) (M + t)
  have hbad := psiMeasure_perturbedEvent_inter_pseudoLLR_gt_le (n := n) hP hα μ i₀ hk qA
    hη_ge1 ht_pos hBound₁ hBound₂ hEq₁ hEq₂
  have hgood' : psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA ((E ∩ perturbedEvent i₀ k₁ k₂) ∩ Lgood) ≤
      ENNReal.ofReal (Real.exp (M + t)) * clsbmMeasure (n := n) hP α μ E :=
    hgood.trans (mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_left) zero_le)
  have hpsi_sum : ENNReal.ofReal (min (α k₁) (α k₂)) ≤
      ENNReal.ofReal (Real.exp (M + t)) * clsbmMeasure (n := n) hP α μ E +
        ENNReal.ofReal ((α k₁ + α k₂) * (V / t ^ 2)) := by
    calc ENNReal.ofReal (min (α k₁) (α k₂))
        ≤ psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA { ω |
            perm (σHat (adjMatrices L n ω.2.1) ω.2.2 i₀) ≠ ω.1 i₀ ∧
              (ω.1 i₀ = k₁ ∨ ω.1 i₀ = k₂) } :=
          ennreal_min_alpha_le_psiMeasure_error hP hα μ i₀ hk qA perm hmeas
      _ ≤ psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA ((E ∩ perturbedEvent i₀ k₁ k₂) ∩ Lgood) +
            psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA (perturbedEvent i₀ k₁ k₂ ∩ Lbad) := hpsi_le
      _ ≤ ENNReal.ofReal (Real.exp (M + t)) * clsbmMeasure (n := n) hP α μ E +
            ENNReal.ofReal ((α k₁ + α k₂) * (V / t ^ 2)) :=
          add_le_add hgood' (by simpa [Lbad, M, V, mul_div_assoc] using hbad)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _), ENNReal.ofReal_ne_top⟩)
    hpsi_sum
  rw [ENNReal.toReal_ofReal (le_min (alpha_pos hα k₁).le (alpha_pos hα k₂).le),
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (mul_nonneg (add_pos (alpha_pos hα k₁) (alpha_pos hα k₂)).le
      (div_nonneg hV_nn (sq_nonneg t)))] at hreal
  have hexp_lb : αMin / 2 ≤ Real.exp (M + t) * (r / n) := by
    have hstep1 : min (α k₁) (α k₂) / 2 ≤ Real.exp (M + t) * (clsbmMeasure hP α μ E).toReal := by
      linarith
    exact (div_le_div_of_nonneg_right hαMin_le (by norm_num)).trans
      (hstep1.trans (mul_le_mul_of_nonneg_left hi₀_r (Real.exp_pos _).le))
  have hlog := Real.log_le_log (half_pos hαMin_pos) hexp_lb
  rw [Real.log_mul (Real.exp_pos _).ne' (div_pos hr hn_pos).ne', Real.log_exp,
    Real.log_div hαMin_pos.ne' (by norm_num), Real.log_div hr.ne' hn_pos.ne'] at hlog
  dsimp only
  rw [Real.log_div hn_pos.ne' hr.ne', Real.log_div (by norm_num) hαMin_pos.ne']
  dsimp only [t] at hlog
  linarith [hM_le]

/-! ### 2. Asymptotic Lower Bound (`thm:main`) -/

/-- **Theorem 1** (`thm:main`, `main.tex:413-419`): Asymptotic information-theoretic lower bound on
the CLSBM divergence. Note this version generalizes `thm:main` by not requiring `p̄ = ω(1/n)`,
`p̄ = o(1)`, or `η₂ = o(n)` (and proves both `(1 - ε) * log(n / s n) ≤ n * D` eventually for all
`ε > 0` and `(1 : EReal) ≤ liminf ((n * D) / log(n / s n))`). -/
theorem theorem_main_lower_bound {K L d : ℕ} (hK : 2 ≤ K)
    {α : Fin K → ℝ} (hα : IsValidAlpha α)
    {P : ℕ → Fin K → Fin K → Fin (L + 1) → ℝ} (hP : ∀ n, IsValidEdgeProb (P n))
    (μ : ℕ → Fin K → EuclideanSpace ℝ (Fin d))
    {η₁ : ℝ} {η₂ s : ℕ → ℝ}
    (hAssump : ∀ n, Assumption1 (P n) (μ n) η₁ (η₂ n))
    (hs_pos : ∀ᶠ n in atTop, 0 < s n)
    (hs_sub : Tendsto (fun n ↦ s n / (n : ℝ)) atTop (𝓝 0))
    (hlim : Filter.limsup (fun n ↦
      ((misclassificationRate (n := n) (hP n) α (μ n) / s n : ℝ) : EReal)) atTop ≤ 1) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in atTop,
      (1 - ε) * Real.log ((n : ℝ) / s n) ≤ (n : ℝ) * clsbmDivergence hK α (hP n) (μ n) n) ∧
    ((1 : EReal) ≤ Filter.liminf (fun (n : ℕ) ↦
      (((n : ℝ) * clsbmDivergence hK α (hP n) (μ n) n /
        Real.log ((n : ℝ) / s n) : ℝ) : EReal)) atTop) := by
  have h_eventually : ∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in atTop,
      (1 - ε) * Real.log ((n : ℝ) / s n) ≤ (n : ℝ) * clsbmDivergence hK α (hP n) (μ n) n := by
    intro ε hε
    let ε' : ℝ := min ε (1 / 2)
    have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
    have hε'_le : ε' ≤ ε := min_le_left _ _
    have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
    let δ : ℝ := ε' / 2
    have hδ_pos : 0 < δ := half_pos hε'_pos
    have hlt2 : Filter.limsup (fun n ↦
        ((misclassificationRate (n := n) (hP n) α (μ n) / s n : ℝ) : EReal)) atTop <
        ((2 : ℝ) : EReal) :=
      hlim.trans_lt (by norm_cast)
    have hev_lt : ∀ᶠ n in atTop,
        misclassificationRate (n := n) (hP n) α (μ n) / s n < 2 := by
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt2] with n hn
      exact EReal.coe_lt_coe_iff.mp hn
    have hratio_pos : ∀ᶠ n in atTop, (0 : ℝ) < s n / (n : ℝ) := by
      filter_upwards [hs_pos, eventually_ge_atTop 1] with n hsn hn1
      exact div_pos hsn (Nat.cast_pos.mpr hn1)
    have hinv_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) / s n) atTop atTop := by
      have h_eq : (fun n : ℕ ↦ (n : ℝ) / s n) = fun n ↦ (s n / (n : ℝ))⁻¹ := by
        ext n; rw [inv_div]
      rw [h_eq]
      exact (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hs_sub, hratio_pos⟩))
    have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / s n)) atTop atTop :=
      Real.tendsto_log_atTop.comp hinv_atTop
    let αMin : ℝ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ α
    have hαMin_pos : 0 < αMin :=
      (Finset.lt_inf'_iff ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).mpr fun k _ ↦ alpha_pos hα k
    have hη₁ : 0 < η₁ := ((assumption1_iff _ _ _ _).mp (hAssump 0)).1
    let A : ℝ := 4 * η₁ ^ 4 / αMin
    have hA_nn : 0 ≤ A := by positivity
    let C : ℝ := Real.log 2 + (Real.log (2 / αMin) + 1) + A / (4 * δ)
    have hlog_big : ∀ᶠ (n : ℕ) in atTop, C ≤ (ε' / 2) * Real.log ((n : ℝ) / s n) ∧
        0 ≤ Real.log ((n : ℝ) / s n) :=
      ((hlog_atTop.const_mul_atTop (half_pos hε'_pos)).eventually_ge_atTop C).and
        (hlog_atTop.eventually_ge_atTop 0)
    filter_upwards [eventually_ge_atTop 1, hs_pos, hev_lt, hlog_big] with
      n hn1 hsn hrate ⟨hC, hlog_nn⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hmis_lt : misclassificationRate (n := n) (hP n) α (μ n) < 2 * s n :=
      (div_lt_iff₀ hsn).mp hrate
    have hset_ne : { r : ℝ | ∃ (perm : Equiv.Perm (Fin K)) (σHat : Estimator L d n K),
        Measurable (Function.uncurry σHat) ∧
          r = expectedMisclassified (n := n) (hP n) α (μ n) perm σHat }.Nonempty :=
      ⟨expectedMisclassified (n := n) (hP n) α (μ n) 1 (fun _ _ _ ↦ ⟨0, by omega⟩),
        1, fun _ _ _ ↦ ⟨0, by omega⟩, measurable_const, rfl⟩
    have hbdd : BddBelow { r : ℝ | ∃ (perm : Equiv.Perm (Fin K)) (σHat : Estimator L d n K),
        Measurable (Function.uncurry σHat) ∧
          r = expectedMisclassified (n := n) (hP n) α (μ n) perm σHat } :=
      ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact expectedMisclassified_nonneg _ _ _ _ _⟩
    rw [misclassificationRate_def] at hmis_lt
    obtain ⟨r, hr_mem, hr_lt⟩ := (csInf_lt_iff hbdd hset_ne).mp hmis_lt
    rcases hr_mem with ⟨perm, σHat, hmeas, rfl⟩
    have hfin := finite_n_misclassification_lower_bound hn1 hK hα (hP n) (μ n) (hAssump n)
      perm hmeas (by positivity : (0 : ℝ) < 2 * s n) hr_lt.le
    dsimp only at hfin
    set y : ℝ := (n : ℝ) * clsbmDivergence hK α (hP n) (μ n) n
    have hy_nn : 0 ≤ y := mul_nonneg hn_pos.le (clsbmDivergence_nonneg hK α (hP n) (μ n) n)
    have hrt_le : Real.sqrt (A * y) ≤ δ * y + A / (4 * δ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq : 0 ≤ (δ * y - A / (4 * δ)) ^ 2 := sq_nonneg _
      have hmid : 2 * (δ * y) * (A / (4 * δ)) = (A * y) / 2 := by field_simp [hδ_pos.ne']; ring
      nlinarith [sq_nonneg (δ * y + A / (4 * δ))]
    have hlog2 : Real.log ((n : ℝ) / (2 * s n)) = Real.log ((n : ℝ) / s n) - Real.log 2 := by
      rw [show (n : ℝ) / (2 * s n) = ((n : ℝ) / s n) / 2 by ring,
        Real.log_div (div_pos hn_pos hsn).ne' (by norm_num)]
    have hcomb : Real.log ((n : ℝ) / s n) - C ≤ (1 + δ) * y := by
      dsimp only [C]; linarith [hfin, hrt_le, hlog2]
    have h1 : (1 - ε') * (1 + δ) ≤ 1 - ε' / 2 := by
      dsimp only [δ]; nlinarith [sq_nonneg ε']
    have h2 : (1 - ε') * (1 + δ) * Real.log ((n : ℝ) / s n) ≤ (1 + δ) * y :=
      calc (1 - ε') * (1 + δ) * Real.log ((n : ℝ) / s n)
          ≤ (1 - ε' / 2) * Real.log ((n : ℝ) / s n) := mul_le_mul_of_nonneg_right h1 hlog_nn
        _ ≤ Real.log ((n : ℝ) / s n) - C := by linarith
        _ ≤ (1 + δ) * y := hcomb
    have h3 : (1 - ε') * Real.log ((n : ℝ) / s n) ≤ y := by
      have h1d : 0 < 1 + δ := by linarith
      rw [show (1 - ε') * (1 + δ) * Real.log ((n : ℝ) / s n) =
          (1 + δ) * ((1 - ε') * Real.log ((n : ℝ) / s n)) by ring] at h2
      exact (mul_le_mul_iff_of_pos_left h1d).mp h2
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hε'_le 1) hlog_nn).trans h3
  refine ⟨h_eventually, ?_⟩
  have hlog_pos : ∀ᶠ (n : ℕ) in atTop, (0 : ℝ) < Real.log ((n : ℝ) / s n) := by
    have hratio_pos : ∀ᶠ n in atTop, (0 : ℝ) < s n / (n : ℝ) := by
      filter_upwards [hs_pos, eventually_ge_atTop 1] with n hsn hn1
      exact div_pos hsn (Nat.cast_pos.mpr hn1)
    have hinv_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) / s n) atTop atTop := by
      have h_eq : (fun n : ℕ ↦ (n : ℝ) / s n) = fun n ↦ (s n / (n : ℝ))⁻¹ := by ext n; rw [inv_div]
      rw [h_eq]
      exact Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hs_sub, hratio_pos⟩)
    exact (Real.tendsto_log_atTop.comp hinv_atTop).eventually_gt_atTop 0
  have hle_of_lt : ∀ b < (1 : EReal),
      b < Filter.liminf (fun (n : ℕ) ↦
        (((n : ℝ) * clsbmDivergence hK α (hP n) (μ n) n /
          Real.log ((n : ℝ) / s n) : ℝ) : EReal)) atTop := by
    intro b hb
    induction b using EReal.rec with
    | bot =>
      have hge : ((1 / 2 : ℝ) : EReal) ≤ Filter.liminf (fun (n : ℕ) ↦
          (((n : ℝ) * clsbmDivergence hK α (hP n) (μ n) n /
            Real.log ((n : ℝ) / s n) : ℝ) : EReal)) atTop := by
        refine Filter.le_liminf_of_le (u := fun (n : ℕ) ↦
          (((n : ℝ) * clsbmDivergence hK α (hP n) (μ n) n /
            Real.log ((n : ℝ) / s n) : ℝ) : EReal)) (h := ?_)
        filter_upwards [h_eventually (1 / 2) (by norm_num), hlog_pos] with n hn hln
        rw [EReal.coe_le_coe_iff, le_div_iff₀ hln]
        exact (mul_le_mul_of_nonneg_right (by norm_num) hln.le).trans hn
      exact lt_of_lt_of_le (EReal.bot_lt_coe _) hge
    | top => exact absurd hb (not_lt_of_ge le_top)
    | coe r =>
      have hr : r < 1 := EReal.coe_lt_coe_iff.mp hb
      let ε : ℝ := (1 - r) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hge : (((1 - ε : ℝ) : EReal)) ≤ Filter.liminf (fun (n : ℕ) ↦
          (((n : ℝ) * clsbmDivergence hK α (hP n) (μ n) n /
            Real.log ((n : ℝ) / s n) : ℝ) : EReal)) atTop := by
        refine Filter.le_liminf_of_le (u := fun (n : ℕ) ↦
          (((n : ℝ) * clsbmDivergence hK α (hP n) (μ n) n /
            Real.log ((n : ℝ) / s n) : ℝ) : EReal)) (h := ?_)
        filter_upwards [h_eventually ε hε, hlog_pos] with n hn hln
        rw [EReal.coe_le_coe_iff, le_div_iff₀ hln]
        exact hn
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by dsimp [ε]; linarith)) hge
  exact le_of_forall_lt hle_of_lt

/-! ### 3. Joint Standing-Hypothesis Non-Vacuity Witness -/

private lemma variance_gaussianReal_one (m : ℝ) :
    Var[id; gaussianReal m 1] = 1 := by
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal m 1) := IsGaussian.memLp_two_id
  rw [variance_eq_sub hmem, show (fun x : ℝ ↦ (id ^ 2) x) = fun x ↦ x ^ 2 from rfl,
    show (fun x : ℝ ↦ id x) = fun x ↦ x from rfl,
    integral_id_gaussianReal, TauCeti.Probability.integral_sq_gaussianReal, NNReal.coe_one]
  ring

private lemma gaussianReal_tail_le_inv_n {n : ℕ} (hn : 1 ≤ n) (m : ℝ) :
    gaussianReal m 1 { x : ℝ | Real.sqrt n ≤ |x - m| } ≤ ENNReal.ofReal (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hcheb := meas_ge_le_variance_div_sq (μ := gaussianReal m 1) (X := id)
    IsGaussian.memLp_two_id hrt_pos
  simp only [id_eq, integral_id_gaussianReal, variance_gaussianReal_one,
    Real.sq_sqrt hn_pos.le, one_div] at hcheb
  exact hcheb

/-- Joint non-vacuity witness establishing that all standing and asymptotic hypotheses of
`theorem_main_lower_bound` AND `thm:main` (`2 ≤ K`, `1 ≤ L`, `IsValidAlpha α`,
`IsValidEdgeProb (P n)`, `Assumption1 (P n) (μ n) η₁ (η₂ n)`, `p̄ = ω(1/n)`, `p̄ = o(1)`,
`η₂ = o(n)`, `0 < s n`, `s n / n → 0`, and `limsup (s̄ / s) ≤ 1`) are jointly inhabited on a
concrete nontrivial model sequence. -/
theorem exists_thm_main_hypotheses_inhabited :
    ∃ (K L d : ℕ) (_hK : 2 ≤ K) (_hL : 1 ≤ L) (α : Fin K → ℝ)
      (P : ℕ → Fin K → Fin K → Fin (L + 1) → ℝ) (hP : ∀ n, IsValidEdgeProb (P n))
      (μ : ℕ → Fin K → EuclideanSpace ℝ (Fin d)) (η₁ : ℝ) (η₂ s : ℕ → ℝ),
      IsValidAlpha α ∧
      (∀ n, Assumption1 (P n) (μ n) η₁ (η₂ n)) ∧
      Tendsto (fun (n : ℕ) ↦ (n : ℝ) * @edgeMaxProb K L ⟨by omega⟩ ⟨by omega⟩ (P n)) atTop
        atTop ∧
      Tendsto (fun n ↦ @edgeMaxProb K L ⟨by omega⟩ ⟨by omega⟩ (P n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ η₂ n / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < s n) ∧
      Tendsto (fun n ↦ s n / (n : ℝ)) atTop (𝓝 0) ∧
      Filter.limsup (fun n ↦
        ((misclassificationRate (n := n) (hP n) α (μ n) / s n : ℝ) : EReal)) atTop ≤ 1 := by
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let p : ℕ → ℝ := fun n ↦ (Real.sqrt n + 2)⁻¹
  let P : ℕ → Fin 2 → Fin 2 → Fin 2 → ℝ := fun n _ _ l ↦ if l = 1 then p n else 1 - p n
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let μ : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun n k ↦
    (if k = 0 then Real.sqrt n else -Real.sqrt n) • e₀
  let η₂ : ℕ → ℝ := fun n ↦ Real.sqrt n + 1
  let s : ℕ → ℝ := fun _ ↦ 1
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [e₀]
  have hp_pos (n : ℕ) : 0 < p n := inv_pos.mpr (by positivity)
  have hp_le (n : ℕ) : p n ≤ 1 / 2 := by
    dsimp only [p]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith [Real.sqrt_nonneg n]
  have hα : IsValidAlpha α := (isValidAlpha_iff α).mpr
    ⟨fun _ ↦ by norm_num [α], by rw [Fin.sum_univ_two]; norm_num [α]⟩
  have hP (n : ℕ) : IsValidEdgeProb (P n) := (isValidEdgeProb_iff (P n)).mpr
    ⟨fun _ _ l ↦ by have := hp_pos n; have := hp_le n; by_cases hl : l = 1 <;>
        simp [P, hl] <;> linarith,
     fun _ _ ↦ by rw [Fin.sum_univ_two]; simp [P],
     fun _ _ _ ↦ rfl⟩
  have hAssump (n : ℕ) : Assumption1 (P n) (μ n) 2 (η₂ n) := (assumption1_iff _ _ _ _).mpr
    ⟨by norm_num, by dsimp [η₂]; positivity,
     fun l i j k ↦ by
       have hnn := ((isValidEdgeProb_iff (P n)).mp (hP n)).1 i k l
       change P n i k l ≤ 2 * P n i k l; linarith,
     fun k ↦ by
       dsimp only [μ, η₂]; rw [norm_smul, he₀, mul_one, Real.norm_eq_abs]
       split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg n)]⟩
  have hmax (n : ℕ) : edgeMaxProb (P n) = p n := le_antisymm
    ((edgeMaxProb_le_iff (P n)).mpr fun i j l ↦ by
      simp [P, Fin.eq_zero l, Fin.succ_zero_eq_one])
    ((le_edgeMaxProb (P n) 0 0 0).trans_eq' (by simp [P]))
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hp_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) * edgeMaxProb (P n)) atTop atTop := by
    simp_rw [hmax]
    refine tendsto_atTop_mono' atTop (f₁ := fun n : ℕ ↦ Real.sqrt n / 3) ?_
      (hsqrt_atTop.atTop_div_const (by norm_num))
    filter_upwards [eventually_ge_atTop 4] with n hn4
    have h2 : (2 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_cast)
    have hrt_pos : 0 < Real.sqrt n := by linarith
    have hadd : Real.sqrt n + 2 ≤ 2 * Real.sqrt n := by linarith
    have hn_sq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (by positivity)).symm
    dsimp only [p]
    calc Real.sqrt n / 3 ≤ Real.sqrt n / 2 := by linarith
      _ = (Real.sqrt n * Real.sqrt n) / (2 * Real.sqrt n) := by field_simp [hrt_pos.ne']
      _ ≤ (n : ℝ) / (Real.sqrt n + 2) := by
          calc (Real.sqrt n * Real.sqrt n) / (2 * Real.sqrt n)
              ≤ (Real.sqrt n * Real.sqrt n) / (Real.sqrt n + 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hadd
            _ = (n : ℝ) / (Real.sqrt n + 2) := by rw [← hn_sq]
      _ = (n : ℝ) * (Real.sqrt n + 2)⁻¹ := div_eq_mul_inv _ _
  have hp_zero : Tendsto (fun n : ℕ ↦ edgeMaxProb (P n)) atTop (𝓝 0) := by
    simp_rw [hmax]
    exact (hsqrt_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
  have hη₂_zero : Tendsto (fun n : ℕ ↦ η₂ n / (n : ℝ)) atTop (𝓝 0) := by
    have h_eq : ∀ᶠ n : ℕ in atTop,
        η₂ n / (n : ℝ) = (Real.sqrt n)⁻¹ + (n : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      dsimp only [η₂]
      calc (Real.sqrt n + 1) / (n : ℝ) = Real.sqrt n / (Real.sqrt n * Real.sqrt n) + (n : ℝ)⁻¹ := by
            rw [Real.mul_self_sqrt hn_pos.le, add_div, one_div]
        _ = (Real.sqrt n)⁻¹ + (n : ℝ)⁻¹ := by field_simp [hrt_pos.ne']
    refine Tendsto.congr' (h_eq.mono fun _ h ↦ h.symm) ?_
    simpa using (hsqrt_atTop.inv_tendsto_atTop).add
      (tendsto_natCast_atTop_atTop.inv_tendsto_atTop)
  have hmis_le : ∀ᶠ n : ℕ in atTop,
      ((misclassificationRate (n := n) (hP n) α (μ n) / s n : ℝ) : EReal) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
    dsimp only [s]; rw [div_one]
    let σHat : Estimator 1 1 n 2 := fun _ X i ↦ if 0 ≤ X i 0 then 0 else 1
    have hmeas : Measurable (Function.uncurry σHat) := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      have hcoord : Measurable fun q : (Fin 2 → Matrix (Fin n) (Fin n) ℝ) ×
          (Fin n → EuclideanSpace ℝ (Fin 1)) ↦ q.2 i 0 :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
          ((measurable_pi_apply i).comp measurable_snd))
      exact Measurable.ite (measurableSet_Ici.preimage hcoord) measurable_const measurable_const
    refine (misclassificationRate_le_expectedMisclassified (hP n) α (μ n) 1 σHat hmeas).trans ?_
    rw [expectedMisclassified_eq_sum hα (hP n) (μ n) 1 hmeas]
    have hi_le (i : Fin n) : (clsbmMeasure (n := n) (hP n) α (μ n)
        { ω | σHat (adjMatrices 1 n ω.2.1) ω.2.2 i ≠ ω.1 i }).toReal ≤ (n : ℝ)⁻¹ := by
      let E_i : Set (CLSBMSpace 1 1 n 2) :=
        { ω | σHat (adjMatrices 1 n ω.2.1) ω.2.2 i ≠ ω.1 i }
      have hEm : MeasurableSet E_i := by
        simpa only [Equiv.Perm.coe_one, id_eq] using
          measurableSet_nodeError (1 : Equiv.Perm (Fin 2)) hmeas i
      rw [clsbmMeasure_apply (hP n) α (μ n) hEm]
      have hterm (σ : Fin n → Fin 2) :
          ((graphCondMeasure (hP n) σ).prod (attrCondMeasure (μ n) σ))
            { obs | (σ, obs) ∈ E_i } ≤ ENNReal.ofReal (n : ℝ)⁻¹ := by
        let A_σ : Set (Fin n → EuclideanSpace ℝ (Fin 1)) :=
          { x | (if 0 ≤ x i 0 then (0 : Fin 2) else 1) ≠ σ i }
        have hpre : { obs : (UpperPair n → Fin 2) × (Fin n → EuclideanSpace ℝ (Fin 1)) |
            (σ, obs) ∈ E_i } = Set.univ ×ˢ A_σ := by
          ext ⟨e, x⟩; simp [E_i, A_σ, σHat]
        have mp1 : MeasurePreserving (Function.eval i) (attrCondMeasure (μ n) σ)
            (multivariateGaussian (μ n (σ i)) 1) := by
          rw [attrCondMeasure_def]; exact measurePreserving_eval _ i
        have mp2 : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
            (multivariateGaussian (μ n (σ i)) 1) (gaussianReal (μ n (σ i) 0) 1) := by
          simpa using measurePreserving_eval_multivariateGaussian
            (μ := μ n (σ i)) Matrix.PosSemidef.one
        have mp := mp2.comp mp1
        let S_σ : Set ℝ := { z : ℝ | (if 0 ≤ z then (0 : Fin 2) else 1) ≠ σ i }
        have hSm : MeasurableSet S_σ := (measurableSet_singleton (σ i)).compl.preimage
          (Measurable.ite measurableSet_Ici measurable_const measurable_const)
        have hApre : A_σ =
            ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘ Function.eval i) ⁻¹' S_σ := rfl
        have hS_sub : S_σ ⊆ { z : ℝ | Real.sqrt n ≤ |z - μ n (σ i) 0| } := by
          intro z hz
          change Real.sqrt n ≤ |z - μ n (σ i) 0|
          have hrt : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
          by_cases hk : σ i = 0
          · have hlt : z < 0 := by
              by_contra hge; exact hz (by simp [not_lt.mp hge, hk])
            have hmu : μ n (σ i) 0 = Real.sqrt n := by simp [μ, hk, e₀]
            rw [hmu, abs_of_nonpos (by linarith)]; linarith
          · have hk1 : σ i = 1 := by ext; omega
            have hge : 0 ≤ z := by
              by_contra hlt; exact hz (by simp [not_le.mp hlt, hk1])
            have hmu : μ n (σ i) 0 = -Real.sqrt n := by simp [μ, hk1, e₀]
            rw [hmu, sub_neg_eq_add, abs_of_nonneg (by linarith)]; linarith
        rw [hpre, Measure.prod_prod, measure_univ, one_mul, hApre,
          mp.measure_preimage hSm.nullMeasurableSet]
        exact (measure_mono hS_sub).trans (gaussianReal_tail_le_inv_n hn1 _)
      have hsum_le : ∑ σ : Fin n → Fin 2, ENNReal.ofReal (∏ j, α (σ j)) *
            ((graphCondMeasure (hP n) σ).prod (attrCondMeasure (μ n) σ))
              { obs | (σ, obs) ∈ E_i } ≤ ENNReal.ofReal (n : ℝ)⁻¹ := by
        have hsum_one : ∑ σ : Fin n → Fin 2, ∏ j, α (σ j) = 1 := by
          have hs := Fintype.sum_pow (fun k ↦ α k) n
          rw [alpha_sum hα, one_pow] at hs
          exact hs.symm
        calc ∑ σ : Fin n → Fin 2, ENNReal.ofReal (∏ j, α (σ j)) *
              ((graphCondMeasure (hP n) σ).prod (attrCondMeasure (μ n) σ))
                { obs | (σ, obs) ∈ E_i }
            ≤ ∑ σ : Fin n → Fin 2, ENNReal.ofReal (∏ j, α (σ j)) *
                ENNReal.ofReal (n : ℝ)⁻¹ :=
              Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hterm σ) zero_le
          _ = (∑ σ : Fin n → Fin 2, ENNReal.ofReal (∏ j, α (σ j))) *
                ENNReal.ofReal (n : ℝ)⁻¹ := (Finset.sum_mul ..).symm
          _ = ENNReal.ofReal 1 * ENNReal.ofReal (n : ℝ)⁻¹ := by
              have hof : ∑ σ : Fin n → Fin 2, ENNReal.ofReal (∏ j, α (σ j)) = ENNReal.ofReal 1 := by
                have hpos : ∀ σ ∈ (Finset.univ : Finset (Fin n → Fin 2)),
                    0 ≤ ∏ j : Fin n, α (σ j) := fun σ _ ↦
                  Finset.prod_nonneg fun j _ ↦ (alpha_pos hα (σ j)).le
                exact (ENNReal.ofReal_sum_of_nonneg hpos).symm.trans
                  (congrArg ENNReal.ofReal hsum_one)
              rw [hof]
          _ = ENNReal.ofReal (n : ℝ)⁻¹ := by rw [ENNReal.ofReal_one, one_mul]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le).trans_eq
        (ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg n)))
    calc ∑ i : Fin n, (clsbmMeasure (n := n) (hP n) α (μ n)
            { ω | σHat (adjMatrices 1 n ω.2.1) ω.2.2 i ≠ ω.1 i }).toReal
        ≤ ∑ _ : Fin n, (n : ℝ)⁻¹ := Finset.sum_le_sum fun i _ ↦ hi_le i
      _ = (n : ℝ) * (n : ℝ)⁻¹ := by simp
      _ = 1 := mul_inv_cancel₀ (Nat.cast_pos.mpr hn1).ne'
  exact ⟨2, 1, 1, by decide, by decide, α, P, hP, μ, 2, η₂, s, hα, hAssump, hp_atTop, hp_zero,
    hη₂_zero, Eventually.of_forall fun _ ↦ zero_lt_one,
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, Filter.limsup_le_of_le (h := hmis_le)⟩

end Papers.arxiv_2501_11139
