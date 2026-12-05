module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamitra Chaudhuri, Yang Ni, and Anirban
   Bhattacharya, "Consistent Bayesian causal discovery for structural equation models with equal
   error variances", arXiv:2509.15197v2 (2026-03-23 revision, 2026-03-25 update),
   https://arxiv.org/abs/2509.15197. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Probability.Concentration.StochasticOrder
public import Papers.arxiv_2509_15197.RiskIdentifiability
public import TauCeti.Probability.Moments.Pi

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Ring.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Stochastic Asymptotics, Weak Law of Large Numbers, and Sample Covariance Convergence

Asymptotic probability calculus (`o_p(1)` and `O_p(1)`), Weak Law of Large Numbers on product
probability spaces, continuous mapping in probability, and sample covariance / Schur-complement
convergence for `LinearEqualVarSEM` (`arXiv:2509.15197v2`, Section 4 and Appendix):

1. **Convergence and boundedness in probability (`o_p(1)` and `O_p(1)`)**: `TendstoInProb` and
   `ProbabilityTheory.IsBigOProb` (from `PaperLib.Probability.Concentration.StochasticOrder`),
   algebraic closure (`TendstoInProb.const`, `TendstoInProb.add`, `TendstoInProb.sub`,
   `TendstoInProb.mul_const`, `TendstoInProb.div_nat`, `TendstoInProb.mul`,
   `TendstoInProb.mul_of_isBigOProb_one`, `tendstoInProb_finset_sum`), Markov and domination
   bounds (`TendstoInProb.isBigOProb_one`, `isBigOProb_one_of_le_abs`,
   `isBigOProb_one_of_nonneg_integral_le`), high-probability event congruence
   (`isBigOProb_one_congr_of_tendsto_prob_one`, `tendstoInProb_congr_of_tendsto_prob_one`), and
   scalar and multivariate continuous mapping (`TendstoInProb.continuousAt_comp`,
   `TendstoInProb.continuousAt_pi_comp`).
2. **Weak Law of Large Numbers for i.i.d. `L¹` random variables**: `sampleMeasure` on `Fin n → Ω`
   and `tendstoInProb_empiricalMean_pi`, proved via symmetric truncation, Chebyshev's inequality
   `TauCeti.meas_ge_le_variance_div_card_mul_sq_pi`, Markov's inequality, and dominated convergence.
3. **Sample covariance and Schur-complement convergence**: `sampleMatrix`, `empiricalCovEntry`,
   `empiricalCovMatrix`, `empiricalCovSubmatrix`, `empiricalSubsetRisk`, matrix determinant and
   inverse continuity (`continuousAt_matrix_det`, `continuousAt_matrix_inv_of_isUnit_det`,
   `tendstoInProb_matrix_det`, `tendstoInProb_matrix_inv_apply`, `tendstoInProb_quadForm_inv`),
   and convergence of empirical covariance entries, submatrix determinants, and subset risks.

## Main declarations

- `Papers.arxiv_2509_15197.TendstoInProb`, `ProbabilityTheory.IsBigOProb`,
  `Papers.arxiv_2509_15197.TendstoInProb.continuousAt_comp`,
  `Papers.arxiv_2509_15197.TendstoInProb.continuousAt_pi_comp`,
  `Papers.arxiv_2509_15197.TendstoInProb.isBigOProb_one`,
  `Papers.arxiv_2509_15197.isBigOProb_one_of_le_abs`,
  `Papers.arxiv_2509_15197.isBigOProb_one_of_nonneg_integral_le`,
  `Papers.arxiv_2509_15197.TendstoInProb.mul_of_isBigOProb_one`,
  `Papers.arxiv_2509_15197.isBigOProb_one_congr_of_tendsto_prob_one`,
  `Papers.arxiv_2509_15197.tendstoInProb_congr_of_tendsto_prob_one`
- `Papers.arxiv_2509_15197.sampleMeasure`,
  `Papers.arxiv_2509_15197.tendstoInProb_empiricalMean_pi`
- `Papers.arxiv_2509_15197.sampleMatrix`, `Papers.arxiv_2509_15197.empiricalCovEntry`,
  `Papers.arxiv_2509_15197.empiricalCovMatrix`, `Papers.arxiv_2509_15197.empiricalCovSubmatrix`,
  `Papers.arxiv_2509_15197.empiricalSubsetRisk`,
  `Papers.arxiv_2509_15197.tendstoInProb_empiricalCovEntry`,
  `Papers.arxiv_2509_15197.tendstoInProb_matrix_det`,
  `Papers.arxiv_2509_15197.tendstoInProb_matrix_inv_apply`,
  `Papers.arxiv_2509_15197.tendstoInProb_quadForm_inv`,
  `Papers.arxiv_2509_15197.tendstoInProb_empiricalSubsetRisk`

## Source correspondence

- `uai2026-template.tex`:
  - Section 4, Theorem 2 statement: `TendstoInProb`, `ProbabilityTheory.IsBigOProb`.
  - Appendix, proof of Theorem 2:
    `tendstoInProb_empiricalMean_pi`, `tendstoInProb_empiricalCovEntry`,
    `tendstoInProb_matrix_det`, `tendstoInProb_matrix_inv_apply`, `tendstoInProb_quadForm_inv`,
    `tendstoInProb_empiricalSubsetRisk`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15197

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Matrix ENNReal

/-! ### 1. Convergence in Probability (`o_p(1)`) and Boundedness in Probability (`O_p(1)`) -/

section StochasticAsymptotics

/-- A sequence `Z n` on `(Ω n, P n)` converges in probability to `c` (`Z n - c = o_p(1)`). -/
def TendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (Z : ∀ n, Ω n → ℝ) (c : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |Z n ω - c|}) atTop (nhds 0)

/-- Definitional unfolding of `TendstoInProb`. -/
lemma tendstoInProb_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (Z : ∀ n, Ω n → ℝ) (c : ℝ) :
    TendstoInProb P Z c =
      ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |Z n ω - c|}) atTop (nhds 0) := rfl

/-- A constant sequence `fun _ _ ↦ c` converges in probability to `c`. -/
theorem TendstoInProb.const {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (c : ℝ) : TendstoInProb P (fun _ _ ↦ c) c := by
  intro ε hε; simp [hε.not_ge]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measureReal_iUnion_finset_le {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → Set α) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add_right ih _)

section ProbabilityCalculus

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} {Y Z : ∀ n, Ω n → ℝ} {a b c : ℝ}

/-- Convergence in probability is preserved under negation. -/
theorem TendstoInProb.neg (hZ : TendstoInProb P Z c) :
    TendstoInProb P (fun n ω ↦ -Z n ω) (-c) := by
  intro ε hε
  have heq : ∀ n, {ω | ε ≤ |-Z n ω - -c|} = {ω | ε ≤ |Z n ω - c|} := fun n ↦ by
    ext ω
    simp only [Set.mem_ofPred_eq, sub_neg_eq_add]
    rw [add_comm, ← sub_eq_add_neg, abs_sub_comm]
  simp only [heq]; exact hZ ε hε

/-- Convergence in probability is preserved under right scalar multiplication. -/
theorem TendstoInProb.mul_const (hZ : TendstoInProb P Z c) (r : ℝ) :
    TendstoInProb P (fun n ω ↦ Z n ω * r) (c * r) := by
  by_cases hr : r = 0
  · subst hr; simpa using TendstoInProb.const P 0
  · intro ε hε
    have hrpos : 0 < |r| := abs_pos.mpr hr
    have heq : ∀ n, {ω | ε ≤ |Z n ω * r - c * r|} = {ω | ε / |r| ≤ |Z n ω - c|} := fun n ↦ by
      ext ω; simp only [Set.mem_ofPred_eq, ← sub_mul, abs_mul, div_le_iff₀ hrpos]
    simpa [heq] using hZ (ε / |r|) (div_pos hε hrpos)

/-- Convergence in probability is preserved under left scalar multiplication. -/
theorem TendstoInProb.const_mul (r : ℝ) (hZ : TendstoInProb P Z c) :
    TendstoInProb P (fun n ω ↦ r * Z n ω) (r * c) := by
  simpa [mul_comm] using hZ.mul_const r

variable [∀ n, IsProbabilityMeasure (P n)]

/-- Convergence in probability is preserved under addition. -/
theorem TendstoInProb.add (hY : TendstoInProb P Y a) (hZ : TendstoInProb P Z b) :
    TendstoInProb P (fun n ω ↦ Y n ω + Z n ω) (a + b) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hY (ε / 2) (half_pos hε)).add (hZ (ε / 2) (half_pos hε)))
    (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
  have hsub : {ω | ε ≤ |Y n ω + Z n ω - (a + b)|} ⊆
      {ω | ε / 2 ≤ |Y n ω - a|} ∪ {ω | ε / 2 ≤ |Z n ω - b|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hnot; push Not at hnot
    have htri : |Y n ω + Z n ω - (a + b)| ≤ |Y n ω - a| + |Z n ω - b| := by
      simpa [add_sub_add_comm] using abs_add_le (Y n ω - a) (Z n ω - b)
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Convergence in probability is preserved under subtraction. -/
theorem TendstoInProb.sub (hY : TendstoInProb P Y a) (hZ : TendstoInProb P Z b) :
    TendstoInProb P (fun n ω ↦ Y n ω - Z n ω) (a - b) := by
  simpa [sub_eq_add_neg] using hY.add hZ.neg

/-- Dividing an `o_p(1)`-plus-constant sequence by `n` yields convergence in probability to `0`. -/
theorem TendstoInProb.div_nat (hZ : TendstoInProb P Z c) :
    TendstoInProb P (fun n ω ↦ Z n ω / (n : ℝ)) 0 := by
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ |c| / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop,
      (P n).real {ω | ε ≤ |Z n ω / (n : ℝ) - 0|} ≤ (P n).real {ω | ε / 2 ≤ |Z n ω - c|} := by
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (Iic_mem_nhds (half_pos hε))] with
      n hn1 hcn
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, sub_zero, abs_div, Nat.abs_cast] at hω ⊢
    have hmul : ε * (n : ℝ) ≤ |Z n ω| := (le_div_iff₀ hn).mp hω
    have hcmul : |c| ≤ (ε / 2) * (n : ℝ) := (div_le_iff₀ hn).mp hcn
    have htri : |Z n ω| ≤ |Z n ω - c| + |c| := by simpa using abs_add_le (Z n ω - c) c
    have hhalf : (ε / 2) * (n : ℝ) ≤ |Z n ω - c| := by linarith
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hZ (ε / 2) (half_pos hε))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev

/-- Scalar continuous mapping theorem in probability. -/
theorem TendstoInProb.continuousAt_comp {f : ℝ → ℝ} (hf : ContinuousAt f c)
    (hZ : TendstoInProb P Z c) : TendstoInProb P (fun n ω ↦ f (Z n ω)) (f c) := by
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hf ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hZ δ hδ)
    (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt; push Not at hlt
  have hdist : dist (f (Z n ω)) (f c) < ε := hcont (by simpa [Real.dist_eq] using hlt)
  rw [Real.dist_eq] at hdist; linarith

/-- Multivariate continuous mapping theorem in probability for a finite family of variables. -/
theorem TendstoInProb.continuousAt_pi_comp {ι : Type*} [Finite ι]
    {X : ι → ∀ n, Ω n → ℝ} {x₀ : ι → ℝ} (hX : ∀ i : ι, TendstoInProb P (X i) (x₀ i))
    {f : (ι → ℝ) → ℝ} (hf : ContinuousAt f x₀) :
    TendstoInProb P (fun n ω ↦ f (fun i ↦ X i n ω)) (f x₀) := by
  cases nonempty_fintype ι
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hf ε hε
  have hsum : Tendsto (fun n ↦ ∑ i : ι, (P n).real {ω | δ ≤ |X i n ω - x₀ i|}) atTop (nhds 0) :=
    tendsto_finset_sum_zero Finset.univ fun i _ ↦ hX i δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
  have hsub : {ω | ε ≤ |f (fun i ↦ X i n ω) - f x₀|} ⊆
      ⋃ i ∈ (Finset.univ : Finset ι), {ω | δ ≤ |X i n ω - x₀ i|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion] at hω ⊢
    by_contra hall; push Not at hall
    have hdist_pi : dist (fun i ↦ X i n ω) x₀ < δ :=
      (dist_pi_lt_iff hδ).mpr fun i ↦ by simpa [Real.dist_eq] using hall i
    have hdist : dist (f (fun i ↦ X i n ω)) (f x₀) < ε := hcont hdist_pi
    rw [Real.dist_eq] at hdist; linarith
  exact (measureReal_mono hsub (measure_ne_top (P n) _)).trans
    (measureReal_iUnion_finset_le (P n) Finset.univ _)

/-- Convergence in probability of two sequences implies convergence of their product. -/
theorem TendstoInProb.mul (hY : TendstoInProb P Y a) (hZ : TendstoInProb P Z b) :
    TendstoInProb P (fun n ω ↦ Y n ω * Z n ω) (a * b) := by
  let X : Fin 2 → ∀ n, Ω n → ℝ := ![Y, Z]
  let x₀ : Fin 2 → ℝ := ![a, b]
  have hX : ∀ i : Fin 2, TendstoInProb P (X i) (x₀ i) := fun i ↦ by
    fin_cases i <;> simpa [X, x₀]
  have hf : ContinuousAt (fun x : Fin 2 → ℝ ↦ x 0 * x 1) x₀ :=
    ((continuous_apply (0 : Fin 2)).mul (continuous_apply (1 : Fin 2))).continuousAt
  simpa [X, x₀] using TendstoInProb.continuousAt_pi_comp hX hf

/-- Every sequence converging in probability to a constant is `O_p(1)`. -/
theorem TendstoInProb.isBigOProb_one (hZ : TendstoInProb P Z c) :
    IsBigOProb P Z (fun _ _ ↦ 1) := by
  rw [isBigOProb_def]
  intro δ hδ _
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hZ 1 zero_lt_one).eventually (Iio_mem_nhds hδ))
  refine ⟨N, |c| + 1, by positivity, fun n hn ↦ ?_⟩
  have hsub : {ω | (|c| + 1) * |(1 : ℝ)| < |Z n ω|} ⊆ {ω | 1 ≤ |Z n ω - c|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
    have htri : |Z n ω| ≤ |Z n ω - c| + |c| := by simpa using abs_add_le (Z n ω - c) c
    linarith
  exact (measureReal_mono hsub).trans_lt (hN n hn.le)

/-- Being `O_p(1)` is downward-closed under eventual pointwise domination in absolute value. -/
theorem isBigOProb_one_of_le_abs (hle : ∀ᶠ n in atTop, ∀ ω, |Y n ω| ≤ |Z n ω|)
    (hZ : IsBigOProb P Z (fun _ _ ↦ 1)) : IsBigOProb P Y (fun _ _ ↦ 1) := by
  rw [isBigOProb_def] at hZ ⊢
  intro δ hδ0 hδ1
  obtain ⟨N₁, C, hC, hN₁⟩ := hZ δ hδ0 hδ1
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hle
  refine ⟨max N₁ N₂, C, hC, fun n hn ↦ ?_⟩
  have hn1 : N₁ < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn.le
  exact (measureReal_mono fun ω hω ↦ lt_of_lt_of_le hω (hN₂ n hn2 ω)).trans_lt (hN₁ n hn1)

/-- Markov's inequality implies nonnegative integrable sequences with uniformly bounded
expectations are `O_p(1)`. -/
theorem isBigOProb_one_of_nonneg_integral_le (hint : ∀ n, Integrable (Z n) (P n))
    (hnonneg : ∀ n ω, 0 ≤ Z n ω) {C : ℝ} (hC : ∀ n, ∫ ω, Z n ω ∂(P n) ≤ C) :
    IsBigOProb P Z (fun _ _ ↦ 1) := by
  rw [isBigOProb_def]
  intro δ hδ0 _
  let B : ℝ := max C 0 / δ + 1
  have hB : 0 < B := by positivity
  refine ⟨0, B, hB, fun n _ ↦ ?_⟩
  have hsub : {ω | B * |(1 : ℝ)| < |Z n ω|} ⊆ {ω | B ≤ Z n ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, abs_one, mul_one, abs_of_nonneg (hnonneg n ω)] at hω ⊢
    exact hω.le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hnonneg n)) (hint n) B
  have hbound : B * (P n).real {ω | B * |(1 : ℝ)| < |Z n ω|} < B * δ := by
    calc B * (P n).real {ω | B * |(1 : ℝ)| < |Z n ω|}
        ≤ B * (P n).real {ω | B ≤ Z n ω} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) hB.le
      _ ≤ ∫ ω, Z n ω ∂(P n) := hmarkov
      _ ≤ max C 0 := (hC n).trans (le_max_left C 0)
      _ = (max C 0 / δ) * δ := by field_simp [hδ0.ne']
      _ < B * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ0
  exact lt_of_mul_lt_mul_left hbound hB.le

/-- Multiplying an `O_p(1)` sequence by an `o_p(1)` sequence yields an `o_p(1)` sequence. -/
theorem TendstoInProb.mul_of_isBigOProb_one (hZ : TendstoInProb P Z 0)
    (hY : IsBigOProb P Y (fun _ _ ↦ 1)) : TendstoInProb P (fun n ω ↦ Y n ω * Z n ω) 0 := by
  intro ε hε
  rw [Metric.tendsto_atTop]; intro δ hδ
  let δ₀ : ℝ := min (δ / 2) (1 / 2)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hδ) (by norm_num)
  have hδ₀_lt : δ₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨N₁, B, hB, hN₁⟩ := (isBigOProb_def P Y (fun _ _ ↦ 1)).mp hY δ₀ hδ₀ hδ₀_lt
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((hZ (ε / B) (div_pos hε hB)).eventually (Iio_mem_nhds (half_pos hδ)))
  refine ⟨max (N₁ + 1) N₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ < n := by omega
  have hn2 : N₂ ≤ n := by omega
  dsimp only; rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | ε ≤ |Y n ω * Z n ω - 0|} ⊆
      {ω | B * |(1 : ℝ)| < |Y n ω|} ∪ {ω | ε / B ≤ |Z n ω - 0|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sub_zero, abs_mul, abs_one, mul_one, Set.mem_union] at hω ⊢
    by_cases hYBω : B < |Y n ω|
    · exact Or.inl hYBω
    · right; push Not at hYBω; rw [div_le_iff₀ hB]
      calc ε ≤ |Y n ω| * |Z n ω| := hω
        _ ≤ B * |Z n ω| := mul_le_mul_of_nonneg_right hYBω (abs_nonneg _)
        _ = |Z n ω| * B := mul_comm _ _
  calc (P n).real {ω | ε ≤ |Y n ω * Z n ω - 0|}
      ≤ (P n).real ({ω | B * |(1 : ℝ)| < |Y n ω|} ∪ {ω | ε / B ≤ |Z n ω - 0|}) :=
        measureReal_mono hsub
    _ ≤ (P n).real {ω | B * |(1 : ℝ)| < |Y n ω|} +
          (P n).real {ω | ε / B ≤ |Z n ω - 0|} := measureReal_union_le _ _
    _ < δ₀ + δ / 2 := add_lt_add (hN₁ n hn1) (hN₂ n hn2)
    _ ≤ δ / 2 + δ / 2 := add_le_add (min_le_left _ _) le_rfl
    _ = δ := add_halves δ

private lemma tendsto_probReal_compl_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {E : ∀ n, Set (Ω n)}
    (hEm : ∀ n, MeasurableSet (E n))
    (hE : Tendsto (fun n ↦ (P n).real (E n)) atTop (nhds 1)) :
    Tendsto (fun n ↦ (P n).real (E n)ᶜ) atTop (nhds 0) := by
  have hcompl : (fun n ↦ (P n).real (E n)ᶜ) = fun n ↦ 1 - (P n).real (E n) :=
    funext fun n ↦ probReal_compl_eq_one_sub (hEm n)
  rw [hcompl]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hE

/-- Eventual equality on measurable events whose probability converges to `1` preserves
`O_p(1)`. -/
theorem isBigOProb_one_congr_of_tendsto_prob_one {E : ∀ n, Set (Ω n)}
    (hEm : ∀ n, MeasurableSet (E n))
    (hE : Tendsto (fun n ↦ (P n).real (E n)) atTop (nhds 1))
    (hU : IsBigOProb P Y (fun _ _ ↦ 1))
    (heq : ∀ᶠ n in atTop, ∀ ω ∈ E n, Z n ω = Y n ω) :
    IsBigOProb P Z (fun _ _ ↦ 1) := by
  rw [isBigOProb_def] at hU ⊢
  intro δ hδ0 hδ1
  have hδ2_pos : 0 < δ / 2 := half_pos hδ0
  have hδ2_lt : δ / 2 < 1 := by linarith
  obtain ⟨N₁, C, hC, hN₁⟩ := hU (δ / 2) hδ2_pos hδ2_lt
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((tendsto_probReal_compl_zero hEm hE).eventually (Iio_mem_nhds hδ2_pos))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp heq
  refine ⟨max N₁ (max N₂ N₃), C, hC, fun n hn ↦ ?_⟩
  have hn1 : N₁ < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn.le)
  have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn.le)
  have hsub : {ω | C * |(1 : ℝ)| < |Z n ω|} ⊆
      {ω | C * |(1 : ℝ)| < |Y n ω|} ∪ (E n)ᶜ := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff] at hω ⊢
    by_cases hωE : ω ∈ E n
    · left; rwa [← hN₃ n hn3 ω hωE]
    · exact Or.inr hωE
  calc (P n).real {ω | C * |(1 : ℝ)| < |Z n ω|}
      ≤ (P n).real ({ω | C * |(1 : ℝ)| < |Y n ω|} ∪ (E n)ᶜ) := measureReal_mono hsub
    _ ≤ (P n).real {ω | C * |(1 : ℝ)| < |Y n ω|} + (P n).real (E n)ᶜ :=
        measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add (hN₁ n hn1) (hN₂ n hn2)
    _ = δ := add_halves δ

/-- Eventual equality on measurable events whose probability converges to `1` preserves
convergence in probability. -/
theorem tendstoInProb_congr_of_tendsto_prob_one {E : ∀ n, Set (Ω n)}
    (hEm : ∀ n, MeasurableSet (E n))
    (hE : Tendsto (fun n ↦ (P n).real (E n)) atTop (nhds 1))
    (hW : TendstoInProb P Y c)
    (heq : ∀ᶠ n in atTop, ∀ ω ∈ E n, Z n ω = Y n ω) :
    TendstoInProb P Z c := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hW ε hε).add (tendsto_probReal_compl_zero hEm hE))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [heq] with n hn
  have hsub : {ω | ε ≤ |Z n ω - c|} ⊆ {ω | ε ≤ |Y n ω - c|} ∪ (E n)ᶜ := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff] at hω ⊢
    by_cases hωE : ω ∈ E n
    · left; rwa [← hn ω hωE]
    · exact Or.inr hωE
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- A finite sum of sequences converging in probability converges to the sum of their limits. -/
theorem tendstoInProb_finset_sum {ι : Type*} (s : Finset ι)
    {X : ι → ∀ n, Ω n → ℝ} {l : ι → ℝ} (hX : ∀ i ∈ s, TendstoInProb P (X i) (l i)) :
    TendstoInProb P (fun n ω ↦ ∑ i ∈ s, X i n ω) (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TendstoInProb.const P 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hX a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))

end ProbabilityCalculus

end StochasticAsymptotics

/-! ### 2. Weak Law of Large Numbers for I.I.D. `L¹` Variables on `Measure.pi` -/

section WeakLawOfLargeNumbers

/-- The `n`-fold i.i.d. product measure `P^{⊗ n}` on `Fin n → Ω`. -/
noncomputable def sampleMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ) :
    Measure (Fin n → Ω) :=
  Measure.pi fun _ : Fin n ↦ P

/-- Definitional unfolding of `sampleMeasure`. -/
lemma sampleMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ) :
    sampleMeasure P n = Measure.pi fun _ : Fin n ↦ P := rfl

/-- `sampleMeasure P n` is a probability measure whenever `P` is a probability measure. -/
instance instIsProbabilityMeasureSampleMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (sampleMeasure P n) := by
  rw [sampleMeasure_def]; infer_instance

private def symmTrunc (M x : ℝ) : ℝ := max (-M) (min M x)

private lemma abs_symmTrunc_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |symmTrunc M x| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_symmTrunc_le_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |symmTrunc M x| ≤ |x| := by
  rw [abs_le]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    exact ⟨le_max_of_le_right (le_min (by linarith) (by linarith)),
      max_le (by linarith) (min_le_right _ _)⟩
  · push Not at hx; rw [abs_of_neg hx, neg_neg]
    exact ⟨le_max_of_le_right (le_min (by linarith) le_rfl),
      max_le (by linarith) ((min_le_right _ _).trans (by linarith))⟩

private lemma tendsto_abs_sub_symmTrunc (x : ℝ) :
    Tendsto (fun M : ℕ ↦ |x - symmTrunc (M : ℝ) x|) atTop (nhds 0) := by
  refine tendsto_atTop_of_eventually_const (i₀ := ⌈|x|⌉₊) fun M hM ↦ ?_
  obtain ⟨hlo, hhi⟩ := abs_le.mp ((Nat.le_ceil |x|).trans (Nat.cast_le.mpr hM))
  simp [symmTrunc, min_eq_right hhi, max_eq_right hlo]

private lemma integrable_abs_sub_symmTrunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P) (M : ℝ) :
    Integrable (fun x ↦ |f x - symmTrunc M (f x)|) P := by
  have hcont : Continuous (fun y : ℝ ↦ symmTrunc M y) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hg : Integrable (fun x ↦ symmTrunc M (f x)) P :=
    Integrable.of_mem_Icc (-|M|) |M| (hcont.measurable.comp_aemeasurable hf.aemeasurable)
      (Eventually.of_forall fun x ↦ Set.mem_Icc.mpr (abs_le.mp (by
        by_cases hM : 0 ≤ M
        · rw [abs_of_nonneg hM]; exact abs_symmTrunc_le hM (f x)
        · push Not at hM
          have h1 : symmTrunc M (f x) = -M := by
            simp only [symmTrunc, max_eq_left_iff]; exact (min_le_left _ _).trans (by linarith)
          rw [h1, abs_neg])))
  exact (hf.sub hg).norm

/-- **Weak Law of Large Numbers on `Measure.pi`**: for any `L¹` real random variable `f` under a
probability measure `P`, the sample average `n⁻¹ ∑_{i=1}^n f(ω_i)` converges in probability to
`∫ x, f x ∂P` under `sampleMeasure P`. -/
theorem tendstoInProb_empiricalMean_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P) :
    TendstoInProb (sampleMeasure P)
      (fun n ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (ω i)) (∫ x, f x ∂P) := by
  intro ε hε
  rw [Metric.tendsto_atTop]; intro δ hδ
  let δ₀ : ℝ := min δ 1
  have hδ₀ : 0 < δ₀ := lt_min hδ zero_lt_one
  have hdom : Tendsto (fun M : ℕ ↦ ∫ x, |f x - symmTrunc (M : ℝ) (f x)| ∂P) atTop (nhds 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ 2 * |f x|)
      (fun M ↦ (integrable_abs_sub_symmTrunc hf (M : ℝ)).aestronglyMeasurable)
      (hf.norm.const_mul 2)
      (fun M ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        calc |f x - symmTrunc (M : ℝ) (f x)|
            ≤ |f x| + |symmTrunc (M : ℝ) (f x)| := abs_sub _ _
          _ ≤ |f x| + |f x| := add_le_add_right (abs_symmTrunc_le_abs (Nat.cast_nonneg M) (f x)) _
          _ = 2 * |f x| := by ring)
      (Eventually.of_forall fun x ↦ tendsto_abs_sub_symmTrunc (f x))
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hdom.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < (ε / 3) * (δ₀ / 3))))
  let g : Ω → ℝ := fun x ↦ symmTrunc (M : ℝ) (f x)
  let h : Ω → ℝ := fun x ↦ f x - g x
  have hcont_g : Continuous (fun y : ℝ ↦ symmTrunc (M : ℝ) y) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hg_memLp : MemLp g 2 P :=
    MemLp.of_bound (hcont_g.comp_aestronglyMeasurable hf.aestronglyMeasurable) (M : ℝ)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_symmTrunc_le (Nat.cast_nonneg M) (f x))
  have hg_int : Integrable g P := hg_memLp.integrable one_le_two
  have hh_int : Integrable h P := hf.sub hg_int
  have habsH_int : Integrable (fun x ↦ |h x|) P := hh_int.norm
  have hM_bound : ∫ x, |h x| ∂P ≤ (ε / 3) * (δ₀ / 3) := hM M le_rfl
  have hmean_h : |∫ x, h x ∂P| ≤ ε / 3 := by
    calc |∫ x, h x ∂P| ≤ ∫ x, |h x| ∂P := abs_integral_le_integral_abs
      _ ≤ (ε / 3) * (δ₀ / 3) := hM_bound
      _ ≤ (ε / 3) * 1 := mul_le_mul_of_nonneg_left (by linarith [min_le_right δ 1]) (by positivity)
      _ = ε / 3 := mul_one _
  have hvar_lim : Tendsto (fun n : ℕ ↦ Var[g; P] / ((n : ℝ) * (ε / 3) ^ 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    (hvar_lim.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < δ₀ / 3))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hvar_n⟩ := hN n hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  dsimp only; rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsplit : {ω : Fin n → Ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (ω i) - ∫ x, f x ∂P|} ⊆
      {ω : Fin n → Ω | ε / 3 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ x, g x ∂P|} ∪
        {ω : Fin n → Ω | ε / 3 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |h (ω i)|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hnot; push Not at hnot
    have hf_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, f (ω i) - ∫ x, f x ∂P =
        ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ x, g x ∂P) +
          ((n : ℝ)⁻¹ * ∑ i : Fin n, h (ω i)) - ∫ x, h x ∂P := by
      have hfg : ∀ x, f x = g x + h x := fun x ↦ by simp [h]
      simp_rw [hfg, Finset.sum_add_distrib, mul_add]; rw [integral_add hg_int hh_int]; ring
    have habs_h : |(n : ℝ)⁻¹ * ∑ i : Fin n, h (ω i)| ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |h (ω i)| := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
    have htri : |(n : ℝ)⁻¹ * ∑ i : Fin n, f (ω i) - ∫ x, f x ∂P| ≤
        |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ x, g x ∂P| +
          |(n : ℝ)⁻¹ * ∑ i : Fin n, h (ω i)| + |∫ x, h x ∂P| := by
      rw [hf_eq]
      linarith [abs_sub ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ x, g x ∂P +
          (n : ℝ)⁻¹ * ∑ i : Fin n, h (ω i)) (∫ x, h x ∂P),
        abs_add_le ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ x, g x ∂P)
          ((n : ℝ)⁻¹ * ∑ i : Fin n, h (ω i))]
    linarith
  have hp1 : (sampleMeasure P n).real
      {ω | ε / 3 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ x, g x ∂P|} ≤ δ₀ / 3 := by
    have hcheb := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin n) hg_memLp
      (by positivity : (0 : ℝ) < ε / 3)
    have hset_eq :
        {ω : Fin n → Ω | ε / 3 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ x, g x ∂P|} =
          {ω : Fin n → Ω | ε / 3 ≤
            |(∑ i : Fin n, g (ω i)) / Fintype.card (Fin n) - ∫ x, g x ∂P|} := by
      ext ω; simp [div_eq_inv_mul, mul_comm]
    refine (ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (variance_nonneg g P) (by positivity)) ?_).trans hvar_n
    rw [sampleMeasure_def, hset_eq]; simpa [Fintype.card_fin] using hcheb
  have hp2 : (sampleMeasure P n).real
      {ω | ε / 3 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |h (ω i)|} ≤ δ₀ / 3 := by
    let S : (Fin n → Ω) → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, |h (ω i)|
    have hS_int : Integrable S (sampleMeasure P n) := by
      rw [sampleMeasure_def]
      exact (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_comp_eval (μ := fun _ : Fin n ↦ P) (i := i) habsH_int).const_mul _
    have hS_mean : ∫ ω, S ω ∂(sampleMeasure P n) = ∫ x, |h x| ∂P := by
      rw [sampleMeasure_def, integral_const_mul,
        integral_finsetSum Finset.univ fun i _ ↦
          integrable_comp_eval (μ := fun _ : Fin n ↦ P) (i := i) habsH_int]
      simp_rw [integral_comp_eval (μ := fun _ : Fin n ↦ P) habsH_int.aestronglyMeasurable]
      simp [hn_pos.ne']
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦
        mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      hS_int (ε / 3)
    rw [hS_mean] at hmarkov
    exact le_of_mul_le_mul_left (hmarkov.trans hM_bound) (by positivity : (0 : ℝ) < ε / 3)
  calc (sampleMeasure P n).real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (ω i) - ∫ x, f x ∂P|}
      ≤ (sampleMeasure P n).real
          ({ω | ε / 3 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ x, g x ∂P|} ∪
            {ω | ε / 3 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |h (ω i)|}) := measureReal_mono hsplit
    _ ≤ (sampleMeasure P n).real
          {ω | ε / 3 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ x, g x ∂P|} +
        (sampleMeasure P n).real
          {ω | ε / 3 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |h (ω i)|} := measureReal_union_le _ _
    _ ≤ δ₀ / 3 + δ₀ / 3 := add_le_add hp1 hp2
    _ < δ₀ := by linarith
    _ ≤ δ := min_le_left δ 1

end WeakLawOfLargeNumbers

/-! ### 3. Empirical Covariance Convergence and Matrix Inversion Continuity -/

section EmpiricalCovariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}

/-- The `n × p` sample matrix whose `(i, j)` entry is `M.obs j (ω i)`. -/
noncomputable def sampleMatrix (M : LinearEqualVarSEM Ω P p) (n : ℕ) (ω : Fin n → Ω) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ M.obs j (ω i)

/-- Definitional unfolding of `sampleMatrix`. -/
lemma sampleMatrix_def (M : LinearEqualVarSEM Ω P p) (n : ℕ) (ω : Fin n → Ω) :
    sampleMatrix M n ω = Matrix.of fun i j ↦ M.obs j (ω i) := rfl

/-- Entrywise evaluation of `sampleMatrix`. -/
@[simp, grind =]
theorem sampleMatrix_apply (M : LinearEqualVarSEM Ω P p) (n : ℕ) (ω : Fin n → Ω)
    (i : Fin n) (j : Fin p) : sampleMatrix M n ω i j = M.obs j (ω i) := rfl

/-- The `(j, k)` entry `n⁻¹ ∑_{i=1}^n M.obs j (ω i) * M.obs k (ω i)` of the empirical
second-moment matrix. -/
noncomputable def empiricalCovEntry (M : LinearEqualVarSEM Ω P p) (n : ℕ) (j k : Fin p)
    (ω : Fin n → Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, M.obs j (ω i) * M.obs k (ω i)

/-- Definitional unfolding of `empiricalCovEntry`. -/
lemma empiricalCovEntry_def (M : LinearEqualVarSEM Ω P p) (n : ℕ) (j k : Fin p)
    (ω : Fin n → Ω) :
    empiricalCovEntry M n j k ω = (n : ℝ)⁻¹ * ∑ i : Fin n, M.obs j (ω i) * M.obs k (ω i) := rfl

/-- The `p × p` empirical second-moment matrix `n⁻¹ (sampleMatrix M n ω)ᵀ * sampleMatrix M n ω`. -/
noncomputable def empiricalCovMatrix (M : LinearEqualVarSEM Ω P p) (n : ℕ) (ω : Fin n → Ω) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k ↦ empiricalCovEntry M n j k ω

/-- Definitional unfolding of `empiricalCovMatrix`. -/
lemma empiricalCovMatrix_def (M : LinearEqualVarSEM Ω P p) (n : ℕ) (ω : Fin n → Ω) :
    empiricalCovMatrix M n ω = Matrix.of fun j k ↦ empiricalCovEntry M n j k ω := rfl

/-- Entrywise evaluation of `empiricalCovMatrix`. -/
@[simp, grind =]
theorem empiricalCovMatrix_apply (M : LinearEqualVarSEM Ω P p) (n : ℕ) (ω : Fin n → Ω)
    (j k : Fin p) : empiricalCovMatrix M n ω j k = empiricalCovEntry M n j k ω := rfl

/-- Gram-matrix identity `empiricalCovMatrix M n ω = n⁻¹ • (Xᵀ * X)`. -/
theorem empiricalCovMatrix_eq_smul_transpose_mul (M : LinearEqualVarSEM Ω P p) (n : ℕ)
    (ω : Fin n → Ω) :
    empiricalCovMatrix M n ω = (n : ℝ)⁻¹ • ((sampleMatrix M n ω)ᵀ * sampleMatrix M n ω) := by
  ext j k
  simp [empiricalCovMatrix_apply, empiricalCovEntry_def, Matrix.mul_apply, sampleMatrix_apply]

/-- Principal submatrix of `empiricalCovMatrix M n ω` indexed by `S : Finset (Fin p)`. -/
noncomputable def empiricalCovSubmatrix (M : LinearEqualVarSEM Ω P p) (n : ℕ)
    (S : Finset (Fin p)) (ω : Fin n → Ω) : Matrix ↥S ↥S ℝ :=
  (empiricalCovMatrix M n ω).submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `empiricalCovSubmatrix`. -/
lemma empiricalCovSubmatrix_def (M : LinearEqualVarSEM Ω P p) (n : ℕ)
    (S : Finset (Fin p)) (ω : Fin n → Ω) :
    empiricalCovSubmatrix M n S ω =
      (empiricalCovMatrix M n ω).submatrix Subtype.val Subtype.val := rfl

/-- Entrywise evaluation of `empiricalCovSubmatrix`. -/
@[simp, grind =]
theorem empiricalCovSubmatrix_apply (M : LinearEqualVarSEM Ω P p) (n : ℕ)
    (S : Finset (Fin p)) (ω : Fin n → Ω) (k l : ↥S) :
    empiricalCovSubmatrix M n S ω k l = empiricalCovEntry M n k.1 l.1 ω := rfl

/-- Empirical Schur-complement residual mean squared error for regressing node `j` on `S`. -/
noncomputable def empiricalSubsetRisk (M : LinearEqualVarSEM Ω P p) (n : ℕ)
    (S : Finset (Fin p)) (j : Fin p) (ω : Fin n → Ω) : ℝ :=
  empiricalCovEntry M n j j ω -
    (fun k : ↥S ↦ empiricalCovEntry M n j k.1 ω) ⬝ᵥ
      ((empiricalCovSubmatrix M n S ω)⁻¹ *ᵥ fun k : ↥S ↦ empiricalCovEntry M n k.1 j ω)

/-- Definitional unfolding of `empiricalSubsetRisk`. -/
lemma empiricalSubsetRisk_def (M : LinearEqualVarSEM Ω P p) (n : ℕ)
    (S : Finset (Fin p)) (j : Fin p) (ω : Fin n → Ω) :
    empiricalSubsetRisk M n S j ω =
      empiricalCovEntry M n j j ω -
        (fun k : ↥S ↦ empiricalCovEntry M n j k.1 ω) ⬝ᵥ
          ((empiricalCovSubmatrix M n S ω)⁻¹ *ᵥ
            fun k : ↥S ↦ empiricalCovEntry M n k.1 j ω) := rfl

/-- The product `M.obs j * M.obs k` is integrable under `P`. -/
theorem integrable_obs_mul_obs (M : LinearEqualVarSEM Ω P p) (j k : Fin p) :
    Integrable (fun ω ↦ M.obs j ω * M.obs k ω) P :=
  (M.memLp_obs j).integrable_mul (M.memLp_obs k)

/-- Each empirical second-moment entry `empiricalCovEntry M n j k` converges in probability to
`M.covMatrix j k`. -/
theorem tendstoInProb_empiricalCovEntry [IsProbabilityMeasure P] (M : LinearEqualVarSEM Ω P p)
    (j k : Fin p) :
    TendstoInProb (sampleMeasure P) (empiricalCovEntry M · j k) (M.covMatrix j k) :=
  tendstoInProb_empiricalMean_pi (f := fun ω ↦ M.obs j ω * M.obs k ω)
    (integrable_obs_mul_obs M j k)

end EmpiricalCovariance

section MatrixContinuityAndConvergence

/-- The matrix determinant is continuous at every square matrix `A₀`. -/
theorem continuousAt_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] (A₀ : Matrix ι ι R) :
    ContinuousAt (fun A : Matrix ι ι R ↦ A.det) A₀ :=
  (continuous_id.matrix_det).continuousAt

/-- Matrix inversion is continuous at every matrix `A₀` whose determinant is a unit. -/
theorem continuousAt_matrix_inv_of_isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
    {A₀ : Matrix ι ι K} (hA₀ : IsUnit A₀.det) :
    ContinuousAt (fun A : Matrix ι ι K ↦ A⁻¹) A₀ :=
  continuousAt_id.matrix_inv hA₀.ne_zero

/-- Entrywise convergence in probability implies convergence in probability of determinants. -/
theorem tendstoInProb_matrix_det {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ∀ n, Ω n → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ}
    (hA : ∀ k l : ι, TendstoInProb P (fun n ω ↦ A n ω k l) (A₀ k l)) :
    TendstoInProb P (fun n ω ↦ (A n ω).det) A₀.det := by
  let x₀ : ι × ι → ℝ := fun p ↦ A₀ p.1 p.2
  let unpack : (ι × ι → ℝ) → Matrix ι ι ℝ := fun x ↦ Matrix.of fun k l ↦ x (k, l)
  have hunpack : Continuous unpack :=
    continuous_pi fun k ↦ continuous_pi fun l ↦ continuous_apply (k, l)
  have hunpack_eq : ∀ B : Matrix ι ι ℝ, unpack (fun p : ι × ι ↦ B p.1 p.2) = B := fun B ↦ by
    ext k l; rfl
  have hf : ContinuousAt (fun x : ι × ι → ℝ ↦ (unpack x).det) x₀ :=
    (continuousAt_matrix_det (unpack x₀)).comp hunpack.continuousAt
  simpa only [x₀, hunpack_eq] using
    TendstoInProb.continuousAt_pi_comp (fun p : ι × ι ↦ hA p.1 p.2) hf

/-- Entrywise convergence in probability to a nonsingular matrix `A₀` implies entrywise
convergence in probability of inverses. -/
theorem tendstoInProb_matrix_inv_apply {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ∀ n, Ω n → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ}
    (hA : ∀ k l : ι, TendstoInProb P (fun n ω ↦ A n ω k l) (A₀ k l))
    (hA₀ : IsUnit A₀.det) (k l : ι) :
    TendstoInProb P (fun n ω ↦ (A n ω)⁻¹ k l) (A₀⁻¹ k l) := by
  let x₀ : ι × ι → ℝ := fun p ↦ A₀ p.1 p.2
  let unpack : (ι × ι → ℝ) → Matrix ι ι ℝ := fun x ↦ Matrix.of fun a b ↦ x (a, b)
  have hunpack : Continuous unpack :=
    continuous_pi fun a ↦ continuous_pi fun b ↦ continuous_apply (a, b)
  have hunpack_eq : ∀ B : Matrix ι ι ℝ, unpack (fun p : ι × ι ↦ B p.1 p.2) = B := fun B ↦ by
    ext a b; rfl
  have hdet0 : (unpack x₀).det ≠ 0 := by
    have hx₀ : unpack x₀ = A₀ := hunpack_eq A₀; rw [hx₀]; exact hA₀.ne_zero
  have hf : ContinuousAt (fun x : ι × ι → ℝ ↦ (unpack x)⁻¹ k l) x₀ :=
    ContinuousAt.matrix_inv_apply hunpack.continuousAt hdet0 k l
  simpa only [x₀, hunpack_eq] using
    TendstoInProb.continuousAt_pi_comp (fun p : ι × ι ↦ hA p.1 p.2) hf

/-- Convergence in probability of inverse quadratic forms `uₙ ⬝ᵥ (Aₙ⁻¹ *ᵥ vₙ)`. -/
theorem tendstoInProb_quadForm_inv {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ∀ n, Ω n → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ}
    {u : ∀ n, Ω n → ι → ℝ} {u₀ : ι → ℝ} {v : ∀ n, Ω n → ι → ℝ} {v₀ : ι → ℝ}
    (hA : ∀ k l : ι, TendstoInProb P (fun n ω ↦ A n ω k l) (A₀ k l))
    (hu : ∀ k : ι, TendstoInProb P (fun n ω ↦ u n ω k) (u₀ k))
    (hv : ∀ l : ι, TendstoInProb P (fun n ω ↦ v n ω l) (v₀ l))
    (hA₀ : IsUnit A₀.det) :
    TendstoInProb P (fun n ω ↦ u n ω ⬝ᵥ ((A n ω)⁻¹ *ᵥ v n ω)) (u₀ ⬝ᵥ (A₀⁻¹ *ᵥ v₀)) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine tendstoInProb_finset_sum Finset.univ fun k _ ↦
    tendstoInProb_finset_sum Finset.univ fun l _ ↦ ?_
  exact (hu k).mul ((tendstoInProb_matrix_inv_apply hA hA₀ k l).mul (hv l))

section SEMSubmatrixLimits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}

/-- The determinant of `empiricalCovSubmatrix M n S` converges in probability to
`(M.covSubmatrix S).det`. -/
theorem tendstoInProb_det_empiricalCovSubmatrix (M : LinearEqualVarSEM Ω P p)
    (S : Finset (Fin p)) :
    TendstoInProb (sampleMeasure P)
      (fun n ω ↦ (empiricalCovSubmatrix M n S ω).det) (M.covSubmatrix S).det :=
  tendstoInProb_matrix_det fun k l ↦ tendstoInProb_empiricalCovEntry M k.1 l.1

/-- The probability that `empiricalCovSubmatrix M n S` has strictly positive determinant tends to
`1` as `n → ∞`. -/
theorem tendsto_prob_pos_det_empiricalCovSubmatrix (M : LinearEqualVarSEM Ω P p)
    (S : Finset (Fin p)) :
    Tendsto (fun n ↦ (sampleMeasure P n).real {ω | 0 < (empiricalCovSubmatrix M n S ω).det})
      atTop (nhds 1) := by
  have hd₀ : 0 < (M.covSubmatrix S).det := (M.posDef_covSubmatrix S).det_pos
  have hdet := tendstoInProb_det_empiricalCovSubmatrix M S ((M.covSubmatrix S).det / 2)
    (half_pos hd₀)
  have hmeas_entry : ∀ (n : ℕ) (k l : ↥S),
      Measurable fun ω : Fin n → Ω ↦ empiricalCovSubmatrix M n S ω k l := fun n k l ↦ by
    simp only [empiricalCovSubmatrix_apply, empiricalCovEntry_def]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      ((M.measurable_obs k.1).comp (measurable_pi_apply i)).mul
        ((M.measurable_obs l.1).comp (measurable_pi_apply i))).const_mul _
  have hmeas_det : ∀ n : ℕ,
      Measurable fun ω : Fin n → Ω ↦ (empiricalCovSubmatrix M n S ω).det := fun n ↦ by
    simp only [Matrix.det_apply]
    refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
    exact (Finset.measurable_prod Finset.univ fun i _ ↦ hmeas_entry n (σ i) i).const_smul _
  have hcompl_eq : ∀ n : ℕ,
      (sampleMeasure P n).real {ω | 0 < (empiricalCovSubmatrix M n S ω).det} =
        1 - (sampleMeasure P n).real {ω | (empiricalCovSubmatrix M n S ω).det ≤ 0} := fun n ↦ by
    have hs : MeasurableSet {ω : Fin n → Ω | (empiricalCovSubmatrix M n S ω).det ≤ 0} :=
      (hmeas_det n) measurableSet_Iic
    have hset : {ω : Fin n → Ω | 0 < (empiricalCovSubmatrix M n S ω).det} =
        {ω : Fin n → Ω | (empiricalCovSubmatrix M n S ω).det ≤ 0}ᶜ := by ext ω; simp
    rw [hset, probReal_compl_eq_one_sub hs]
  have hzero : Tendsto
      (fun n ↦ (sampleMeasure P n).real {ω | (empiricalCovSubmatrix M n S ω).det ≤ 0})
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdet
      (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [abs_of_neg (by linarith)]; linarith
  simp_rw [hcompl_eq]; simpa using tendsto_const_nhds.sub hzero

/-- The empirical Schur-complement residual `empiricalSubsetRisk M n S j` converges in
probability to the population subset risk `M.subsetRisk S j`. -/
theorem tendstoInProb_empiricalSubsetRisk (M : LinearEqualVarSEM Ω P p)
    (S : Finset (Fin p)) (j : Fin p) :
    TendstoInProb (sampleMeasure P) (empiricalSubsetRisk M · S j) (M.subsetRisk S j) := by
  rw [M.subsetRisk_eq_schur S j]
  refine (tendstoInProb_empiricalCovEntry M j j).sub ?_
  exact tendstoInProb_quadForm_inv
    (fun k l ↦ tendstoInProb_empiricalCovEntry M k.1 l.1)
    (fun k ↦ tendstoInProb_empiricalCovEntry M j k.1)
    (fun l ↦ tendstoInProb_empiricalCovEntry M l.1 j)
    (M.posDef_covSubmatrix S).det_pos.ne'.isUnit

end SEMSubmatrixLimits

end MatrixContinuityAndConvergence

end Papers.arxiv_2509_15197
