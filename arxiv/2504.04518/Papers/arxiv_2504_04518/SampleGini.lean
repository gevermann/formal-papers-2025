module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Helton Saulo, "On the bias of
   the Gini coefficient estimator for zero-truncated Poisson distributions", arXiv:2504.04518
   (v1), https://arxiv.org/abs/2504.04518. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GammaCharacterization
public import PaperLib.Statistics.Clustering.Standardization
public import Papers.arxiv_2504_04518.TechnicalResults

/-!
# Sample Gini Coefficient Estimator and Theorem 3.1

Formalizes the sample Gini coefficient estimator and Theorem 3.1 of Roberto Vila and Helton
Saulo, *"On the bias of the Gini coefficient
estimator for zero-truncated Poisson distributions"* (`arXiv:2504.04518v1`):

1. **Sample Gini coefficient estimator**: defines `sampleGini`
   canonically via `(1 / 2) * ProbabilityTheory.sampleGiniMeanDiff x / sampleMean x`
   and proves equivalence with Equation (8) (`sampleGini_eq_sum_lt`), the off-diagonal sum
   (`sampleGini_eq_sum_offDiag`), and the double sum (`sampleGini_eq_double_sum`), together with
   the i.i.d. `n`-sample ZTP measure `ztpSampleMeasure` and `ztpSampleGiniExpectedValue`.
2. **Theorem 3.1**: proves from first principles the Laplace and
   size-biased decomposition
   `E[Ĝ] = n E[X] (2 R_1(F) - R_∞(F) + E[g(X*, X) 1_{X = X*}])`
   over both `ztpSampleMeasure n r` and arbitrary i.i.d. finite tuples or infinite sequences
   `X : ℕ → Ω → ℕ` of copies of `ZTP(λ)`, including the explicit `Filter.limUnder` forms for
   `R_1(F)` and `R_∞(F)`.

## Main declarations

* `Papers.arxiv_2504_04518.sampleGini`,
  `Papers.arxiv_2504_04518.sampleGini_eq_sum_lt`,
  `Papers.arxiv_2504_04518.sampleGini_eq_sum_offDiag`,
  `Papers.arxiv_2504_04518.sampleGini_eq_double_sum`,
  `Papers.arxiv_2504_04518.ztpSampleMeasure`,
  `Papers.arxiv_2504_04518.ztpSampleGiniExpectedValue`,
  `Papers.arxiv_2504_04518.integrable_sampleGini_ztpSampleMeasure`,
  `Papers.arxiv_2504_04518.integral_sampleGini_eq_ztpSampleGiniExpectedValue`.
* `Papers.arxiv_2504_04518.ztpSampleGiniExpectedValue_eq_decomposition`,
  `Papers.arxiv_2504_04518.ztpSampleGiniExpectedValue_eq_decomposition_limUnder`,
  `Papers.arxiv_2504_04518.integral_sampleGini_ztp_eq_decomposition`,
  `Papers.arxiv_2504_04518.integral_sampleGini_ztp_eq_decomposition_limUnder`,
  `Papers.arxiv_2504_04518.integral_sampleGini_ztp_eq_decomposition_rv`,
  `Papers.arxiv_2504_04518.integral_sampleGini_ztp_seq_eq_decomposition_rv`.

## Source correspondence

* `Bias-Gini-ZTP.tex` (`arXiv:2504.04518v1`):
  - `\label{gini-estimadtor-def}` (Equation (8), lines 388–396): `sampleGini`,
    `sampleGini_eq_sum_lt`, `sampleGini_eq_sum_offDiag`, `sampleGini_eq_double_sum`.
  - `\label{the-main-2}` (Theorem 3.1, lines 402–475):
    `ztpSampleGiniExpectedValue_eq_decomposition`,
    `ztpSampleGiniExpectedValue_eq_decomposition_limUnder`,
    `integral_sampleGini_ztp_eq_decomposition`,
    `integral_sampleGini_ztp_eq_decomposition_limUnder`,
    `integral_sampleGini_ztp_eq_decomposition_rv`,
    `integral_sampleGini_ztp_seq_eq_decomposition_rv`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology Interval

namespace Papers.arxiv_2504_04518

/-! ### Section 3.0: Sample Gini coefficient estimator -/

/-- The sample Gini coefficient estimator `Ĝ`, defined canonically
via `ProbabilityTheory.sampleGiniMeanDiff` and `ProbabilityTheory.sampleMean`:
`Ĝ(x) = (1 / 2) * sampleGiniMeanDiff x / sampleMean x`.
For `n ≥ 2` and positive sample sum, this agrees identically with
`(1 / (n - 1)) * (∑_{i < j} |x_i - x_j|) / (∑_i x_i)` (Equation (8)). -/
def sampleGini (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ProbabilityTheory.sampleGiniMeanDiff x / ProbabilityTheory.sampleMean x

/-- Unfolding lemma for `sampleGini`. -/
theorem sampleGini_def (n : ℕ) (x : Fin n → ℝ) :
    sampleGini n x =
      (1 / 2 : ℝ) * ProbabilityTheory.sampleGiniMeanDiff x / ProbabilityTheory.sampleMean x := by
  rfl

/-- By symmetry `|x_i - x_j| = |x_j - x_i|`, the upper-triangular sum over `i < j` is half the
off-diagonal sum over `i ≠ j`. -/
theorem sum_lt_abs_sub_eq_half_sum_offDiag (n : ℕ) (x : Fin n → ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), |x p.1 - x p.2|) =
      (1 / 2 : ℝ) *
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), |x p.1 - x p.2| := by
  let S_lt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  let S_gt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.2 < p.1)
  let S_ne : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  have h_union : S_ne = S_lt ∪ S_gt := by
    ext p
    simp only [S_ne, S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      ne_iff_lt_or_gt]
  have h_disj : Disjoint S_lt S_gt :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have h_swap : (∑ p ∈ S_gt, |x p.1 - x p.2|) = ∑ p ∈ S_lt, |x p.1 - x p.2| := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
      (fun p _ ↦ abs_sub_comm (x p.1) (x p.2))
    · intro p hp
      simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  change (∑ p ∈ S_lt, |x p.1 - x p.2|) = (1 / 2 : ℝ) * ∑ p ∈ S_ne, |x p.1 - x p.2|
  rw [h_union, Finset.sum_union h_disj, h_swap]
  ring

private lemma sum_offDiag_abs_sub_eq_double_sum (n : ℕ) (x : Fin n → ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), |x p.1 - x p.2|) =
      ∑ i : Fin n, ∑ j : Fin n, |x i - x j| := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
    (p := fun p : Fin n × Fin n ↦ p.1 ≠ p.2) (f := fun p ↦ |x p.1 - x p.2|)).symm
  have hdiag :
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 ≠ p.2), |x p.1 - x p.2|) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] at hp
    simp [hp]
  rw [hdiag, add_zero, Fintype.sum_prod_type] at hsplit
  exact hsplit.symm

/-- **Equation (8)**:
`Ĝ = (1 / (n - 1)) * ((∑_{1 ≤ i < j ≤ n} |X_i - X_j|) / (∑_{i=1}^n X_i))`.
Holds unconditionally for every `n : ℕ` and `x : Fin n → ℝ`. -/
theorem sampleGini_eq_sum_lt (n : ℕ) (x : Fin n → ℝ) :
    sampleGini n x =
      1 / ((n : ℝ) - 1) *
        ((∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), |x p.1 - x p.2|) /
          (∑ i : Fin n, x i)) := by
  have hdouble :
      (∑ i : Fin n, ∑ j : Fin n, |x i - x j|) =
        2 * ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), |x p.1 - x p.2| := by
    rw [← sum_offDiag_abs_sub_eq_double_sum, sum_lt_abs_sub_eq_half_sum_offDiag]
    ring
  rcases n with _ | _ | m
  · simp [sampleGini_def, ProbabilityTheory.sampleGiniMeanDiff_apply,
      ProbabilityTheory.sampleMean_apply]
  · simp [sampleGini_def, ProbabilityTheory.sampleGiniMeanDiff_apply,
      ProbabilityTheory.sampleMean_apply]
  · rw [sampleGini_def, ProbabilityTheory.sampleGiniMeanDiff_apply,
      ProbabilityTheory.sampleMean_apply, Fintype.card_fin, hdouble]
    by_cases hsum : (∑ i : Fin (m + 2), x i) = 0
    · simp [hsum]
    · have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm1 : ((m + 2 : ℕ) : ℝ) - 1 ≠ 0 := by
        rw [show ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 by push_cast; ring]
        positivity
      field_simp [hsum, hm2, hm1]

/-- Off-diagonal representation of the sample Gini estimator:
`Ĝ = (1 / (2 (n - 1))) * ((∑_{i ≠ j} |X_i - X_j|) / (∑_i X_i))`. -/
theorem sampleGini_eq_sum_offDiag (n : ℕ) (x : Fin n → ℝ) :
    sampleGini n x =
      (1 / (2 * ((n : ℝ) - 1))) *
        ((∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), |x p.1 - x p.2|) /
          (∑ i : Fin n, x i)) := by
  rw [sampleGini_eq_sum_lt, sum_lt_abs_sub_eq_half_sum_offDiag, one_div (2 * ((n : ℝ) - 1)),
    mul_inv, one_div]
  ring

/-- Full double-sum representation of the sample Gini estimator:
`Ĝ = (1 / (2 (n - 1))) * ((∑_{i=1}^n ∑_{j=1}^n |X_i - X_j|) / (∑_{i=1}^n X_i))`. -/
theorem sampleGini_eq_double_sum (n : ℕ) (x : Fin n → ℝ) :
    sampleGini n x =
      (1 / (2 * ((n : ℝ) - 1))) *
        ((∑ i : Fin n, ∑ j : Fin n, |x i - x j|) / (∑ i : Fin n, x i)) := by
  rw [sampleGini_eq_sum_offDiag, sum_offDiag_abs_sub_eq_double_sum]

/-- The joint distribution of `n` independent, identically distributed `ZTP(λ)` observations on
`Fin n → ℕ`. -/
def ztpSampleMeasure (n : ℕ) (r : ℝ) : Measure (Fin n → ℕ) :=
  Measure.pi fun _ : Fin n ↦ ztpMeasure r

/-- Unfolding lemma for `ztpSampleMeasure`. -/
theorem ztpSampleMeasure_def (n : ℕ) (r : ℝ) :
    ztpSampleMeasure n r = Measure.pi fun _ : Fin n ↦ ztpMeasure r := by rfl

/-- `ztpSampleMeasure n r` is a probability measure on `Fin n → ℕ` for every `n : ℕ` and `r : ℝ`. -/
instance isProbabilityMeasure_ztpSampleMeasure (n : ℕ) (r : ℝ) :
    IsProbabilityMeasure (ztpSampleMeasure n r) := by
  rw [ztpSampleMeasure_def]
  infer_instance

/-- The coordinate projections `X_i(x) = x_i` on `(Fin n → ℕ, ztpSampleMeasure n r)` are
mutually independent. -/
theorem iIndepFun_eval_ztpSampleMeasure (n : ℕ) (r : ℝ) :
    iIndepFun (fun i (x : Fin n → ℕ) ↦ x i) (ztpSampleMeasure n r) := by
  rw [ztpSampleMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi (X := fun _ (m : ℕ) ↦ m) fun _ ↦ aemeasurable_id

/-- Each coordinate projection `X_i(x) = x_i` on `(Fin n → ℕ, ztpSampleMeasure n r)` has law
`ztpMeasure r`. -/
theorem hasLaw_eval_ztpSampleMeasure (n : ℕ) (r : ℝ) (i : Fin n) :
    HasLaw (fun x : Fin n → ℕ ↦ x i) (ztpMeasure r) (ztpSampleMeasure n r) := by
  rw [ztpSampleMeasure_def]
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ztpMeasure r) i).hasLaw

/-- Expected value `E[Ĝ]` of the sample Gini estimator under `n` i.i.d. `ZTP(λ)` observations. -/
def ztpSampleGiniExpectedValue (n : ℕ) (r : ℝ) : ℝ :=
  ∫ x : Fin n → ℕ, sampleGini n (fun i ↦ (x i : ℝ)) ∂ztpSampleMeasure n r

/-- Unfolding lemma for `ztpSampleGiniExpectedValue`. -/
theorem ztpSampleGiniExpectedValue_def (n : ℕ) (r : ℝ) :
    ztpSampleGiniExpectedValue n r =
      ∫ x : Fin n → ℕ, sampleGini n (fun i ↦ (x i : ℝ)) ∂ztpSampleMeasure n r := by rfl

/-- If `X₁, ..., X_n : Ω → ℕ` are independent copies of `X ~ ZTP(λ)` on `(Ω, P)`, their joint
tuple `ω ↦ (i ↦ X i ω)` has law `ztpSampleMeasure n r`. -/
theorem hasLaw_pi_ztpSampleMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {r : ℝ} {X : Fin n → Ω → ℕ}
    (h_indep : iIndepFun X P) (h_law : ∀ i : Fin n, HasLaw (X i) (ztpMeasure r) P) :
    HasLaw (fun ω i ↦ X i ω) (ztpSampleMeasure n r) P where
  aemeasurable := AEMeasurable.of_eval fun i ↦ (h_law i).aemeasurable
  map_eq := by
    rw [ztpSampleMeasure_def,
      (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (h_law i).aemeasurable).mp h_indep]
    congr 1
    funext i
    exact (h_law i).map_eq

/-- For any probability space `(Ω, P)` and i.i.d. random variables `X : Fin n → Ω → ℕ` with law
`ztpMeasure r`, the expected sample Gini estimator `E[Ĝ]` equals
`ztpSampleGiniExpectedValue n r`. -/
theorem integral_sampleGini_eq_ztpSampleGiniExpectedValue {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {r : ℝ} {X : Fin n → Ω → ℕ}
    (h_indep : iIndepFun X P) (h_law : ∀ i : Fin n, HasLaw (X i) (ztpMeasure r) P) :
    (∫ ω, sampleGini n (fun i ↦ (X i ω : ℝ)) ∂P) = ztpSampleGiniExpectedValue n r := by
  have hjoint := hasLaw_pi_ztpSampleMeasure h_indep h_law
  rw [ztpSampleGiniExpectedValue_def]
  simpa [Function.comp_def] using
    hjoint.integral_comp (f := fun x : Fin n → ℕ ↦ sampleGini n (fun i ↦ (x i : ℝ)))
      AEStronglyMeasurable.of_discrete

/-! ### Section 3.1: Proof of Theorem 3.1 -/

/-- Pairwise ratio `|x_{p.1} - x_{p.2}| / ∑_i x_i` appearing in the sample Gini estimator. -/
private def pairRatio (n : ℕ) (p : Fin n × Fin n) (x : Fin n → ℕ) : ℝ :=
  |(x p.1 : ℝ) - (x p.2 : ℝ)| / (∑ i : Fin n, (x i : ℝ))

private lemma pairRatio_nonneg (n : ℕ) (p : Fin n × Fin n) (x : Fin n → ℕ) :
    0 ≤ pairRatio n p x :=
  div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (x i))

private lemma norm_pairRatio_le_one (n : ℕ) (p : Fin n × Fin n) (x : Fin n → ℕ) :
    ‖pairRatio n p x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (pairRatio_nonneg n p x)]
  dsimp [pairRatio]
  have hS : 0 ≤ ∑ i : Fin n, (x i : ℝ) := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (x i)
  have h1 : (x p.1 : ℝ) ≤ ∑ i : Fin n, (x i : ℝ) :=
    Finset.single_le_sum (fun i _ ↦ Nat.cast_nonneg (x i)) (Finset.mem_univ p.1)
  have h2 : (x p.2 : ℝ) ≤ ∑ i : Fin n, (x i : ℝ) :=
    Finset.single_le_sum (fun i _ ↦ Nat.cast_nonneg (x i)) (Finset.mem_univ p.2)
  have habs : |(x p.1 : ℝ) - (x p.2 : ℝ)| ≤ ∑ i : Fin n, (x i : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (x p.1), Nat.cast_nonneg (α := ℝ) (x p.2)]
  exact div_le_one_of_le₀ habs hS

private lemma integrable_pairRatio (n : ℕ) (r : ℝ) (p : Fin n × Fin n) :
    Integrable (pairRatio n p) (ztpSampleMeasure n r) :=
  (integrable_const (1 : ℝ)).mono' AEStronglyMeasurable.of_discrete
    (ae_of_all _ (norm_pairRatio_le_one n p))

/-- Integrability of the sample Gini estimator on `(Fin n → ℕ, ztpSampleMeasure n r)`. -/
theorem integrable_sampleGini_ztpSampleMeasure (n : ℕ) (r : ℝ) :
    Integrable (fun x : Fin n → ℕ ↦ sampleGini n (fun i ↦ (x i : ℝ)))
      (ztpSampleMeasure n r) := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  have hfun :
      (fun x : Fin n → ℕ ↦ sampleGini n (fun i ↦ (x i : ℝ))) =
        fun x : Fin n → ℕ ↦ (1 / ((n : ℝ) - 1)) * ∑ p ∈ S, pairRatio n p x := by
    ext x
    rw [sampleGini_eq_sum_lt, Finset.sum_div]
    rfl
  rw [hfun]
  exact (integrable_finsetSum S fun p _ ↦ integrable_pairRatio n r p).const_mul _

/-- Exchangeability of `ztpSampleMeasure (m + 2) r`: for any distinct indices `p.1 ≠ p.2` in
`Fin (m + 2)`, the expected pairwise ratio for `(p.1, p.2)` equals that for `(0, 1)`. -/
private lemma integral_pairRatio_eq_zero_one (m : ℕ) (r : ℝ)
    {p : Fin (m + 2) × Fin (m + 2)} (hp : p.1 ≠ p.2) :
    (∫ x : Fin (m + 2) → ℕ, pairRatio (m + 2) p x ∂ztpSampleMeasure (m + 2) r) =
      ∫ x : Fin (m + 2) → ℕ, pairRatio (m + 2) (0, 1) x ∂ztpSampleMeasure (m + 2) r := by
  let i₀ : Fin (m + 2) := 0
  let i₁ : Fin (m + 2) := 1
  have hi10 : i₁ ≠ i₀ := by
    intro h
    have hval : (1 : Fin (m + 2)).val = (0 : Fin (m + 2)).val := congrArg Fin.val h
    simp at hval
  let τ : Fin (m + 2) ≃ Fin (m + 2) := Equiv.swap i₀ p.1
  have hτ2 : τ.symm p.2 ≠ i₀ := fun h ↦ hp.symm <| by
    rw [← τ.apply_symm_apply p.2, h, Equiv.swap_apply_left i₀ p.1]
  let ρ : Fin (m + 2) ≃ Fin (m + 2) := Equiv.swap i₁ (τ.symm p.2)
  let σ : Fin (m + 2) ≃ Fin (m + 2) := ρ.trans τ
  have hσ0 : σ i₀ = p.1 := by
    dsimp [σ, ρ]
    rw [Equiv.swap_apply_of_ne_of_ne hi10.symm hτ2.symm]
    exact Equiv.swap_apply_left i₀ p.1
  have hσ1 : σ i₁ = p.2 := by
    dsimp [σ, ρ]
    rw [Equiv.swap_apply_left, τ.apply_symm_apply]
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 2) ↦ ℕ) σ.symm)
      (ztpSampleMeasure (m + 2) r) (ztpSampleMeasure (m + 2) r) := by
    rw [ztpSampleMeasure_def]
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (m + 2) ↦ ztpMeasure r) σ.symm
  rw [← hmp.integral_comp' (g := pairRatio (m + 2) (0, 1))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp [pairRatio]
  have happ (i : Fin (m + 2)) :
      MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 2) ↦ ℕ) σ.symm x i = x (σ i) := by
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [happ 0, happ 1]
  change |(x p.1 : ℝ) - (x p.2 : ℝ)| / (∑ i : Fin (m + 2), (x i : ℝ)) =
    |(x (σ i₀) : ℝ) - (x (σ i₁) : ℝ)| /
      (∑ i : Fin (m + 2), ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℕ) σ.symm x i : ℕ) : ℝ))
  simp_rw [happ, hσ0, hσ1, Equiv.sum_comp σ (fun i ↦ (x i : ℝ))]

private lemma sum_offDiag_one (n : ℕ) :
    (∑ _p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), (1 : ℝ)) =
      (n : ℝ) * ((n : ℝ) - 1) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
    (p := fun p : Fin n × Fin n ↦ p.1 ≠ p.2) (f := fun _ ↦ (1 : ℝ))).symm
  have hfull : (∑ _p : Fin n × Fin n, (1 : ℝ)) = (n : ℝ) * (n : ℝ) := by simp [Fintype.card_prod]
  have hdiag :
      (∑ _p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 ≠ p.2), (1 : ℝ)) = (n : ℝ) := by
    simp only [not_ne_iff]
    have hbij :
        (∑ _p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2), (1 : ℝ)) =
          ∑ _i : Fin n, (1 : ℝ) := by
      refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
      · exact fun i _ ↦ ⟨(i, i), by simp, rfl⟩
    rw [hbij]
    simp
  linarith

/-- Exchangeability reduction of `ztpSampleGiniExpectedValue (m + 2) r` to the single pair
`(0, 1)`. -/
private lemma ztpSampleGiniExpectedValue_eq_pairRatio_zero_one (m : ℕ) (r : ℝ) :
    ztpSampleGiniExpectedValue (m + 2) r =
      (((m + 2 : ℕ) : ℝ) / 2) *
        ∫ x : Fin (m + 2) → ℕ, pairRatio (m + 2) (0, 1) x ∂ztpSampleMeasure (m + 2) r := by
  let S : Finset (Fin (m + 2) × Fin (m + 2)) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  have hfun : (fun x : Fin (m + 2) → ℕ ↦ sampleGini (m + 2) (fun i ↦ (x i : ℝ))) =
      fun x : Fin (m + 2) → ℕ ↦
        (1 / (2 * (((m + 2 : ℕ) : ℝ) - 1))) * ∑ p ∈ S, pairRatio (m + 2) p x := by
    ext x
    rw [sampleGini_eq_sum_offDiag, Finset.sum_div]
    rfl
  rw [ztpSampleGiniExpectedValue_def, hfun, integral_const_mul,
    integral_finsetSum S fun p _ ↦ integrable_pairRatio (m + 2) r p]
  have hcongr :
      (∑ p ∈ S, ∫ x : Fin (m + 2) → ℕ, pairRatio (m + 2) p x ∂ztpSampleMeasure (m + 2) r) =
        ∑ _p ∈ S, (1 : ℝ) * ∫ x : Fin (m + 2) → ℕ, pairRatio (m + 2) (0, 1) x
          ∂ztpSampleMeasure (m + 2) r := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [one_mul, integral_pairRatio_eq_zero_one m r hp]
  rw [hcongr, ← Finset.sum_mul, sum_offDiag_one (m + 2)]
  have hm1 : (((m + 2 : ℕ) : ℝ) - 1) ≠ 0 := by
    rw [show (((m + 2 : ℕ) : ℝ) - 1) = (m : ℝ) + 1 by push_cast; ring]
    positivity
  field_simp [hm1]

/-- Recursive decomposition of an integral against `ztpSampleMeasure (k + 1) r` along coordinate
`0 : Fin (k + 1)` via `Fin.cons`. -/
private lemma integral_ztpSampleMeasure_succ {k : ℕ} {r : ℝ} {f : (Fin (k + 1) → ℕ) → ℝ}
    (hf : Integrable f (ztpSampleMeasure (k + 1) r)) :
    (∫ x : Fin (k + 1) → ℕ, f x ∂ztpSampleMeasure (k + 1) r) =
      ∫ a : ℕ, (∫ y : Fin k → ℕ, f (Fin.cons a y) ∂ztpSampleMeasure k r) ∂ztpMeasure r := by
  have hmp : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℕ) 0).symm)
      ((ztpMeasure r).prod (ztpSampleMeasure k r)) (ztpSampleMeasure (k + 1) r) := by
    rw [ztpSampleMeasure_def, ztpSampleMeasure_def]
    exact (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ ztpMeasure r) 0).symm
  have hint_comp : Integrable
      (f ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℕ) 0).symm)
      ((ztpMeasure r).prod (ztpSampleMeasure k r)) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf
  rw [← hmp.integral_comp' f,
    show (∫ x : ℕ × (Fin k → ℕ),
        f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℕ) 0).symm x)
        ∂(ztpMeasure r).prod (ztpSampleMeasure k r)) =
      ∫ x : ℕ × (Fin k → ℕ),
        (f ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℕ) 0).symm) x
        ∂(ztpMeasure r).prod (ztpSampleMeasure k r) from rfl,
    integral_prod _ hint_comp]
  refine integral_congr_ae (ae_of_all _ fun a ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- Two-coordinate peel of `pairRatio (m + 2) (0, 1)` over `ztpSampleMeasure (m + 2) r`. -/
private lemma integral_pairRatio_zero_one_eq_prod (m : ℕ) (r : ℝ) :
    (∫ x : Fin (m + 2) → ℕ, pairRatio (m + 2) (0, 1) x ∂ztpSampleMeasure (m + 2) r) =
      ∫ p : ℕ × ℕ,
        |(p.1 : ℝ) - (p.2 : ℝ)| *
          (∫ y : Fin m → ℕ, 1 / ((p.1 : ℝ) + (p.2 : ℝ) + ∑ l : Fin m, (y l : ℝ))
            ∂ztpSampleMeasure m r)
        ∂((ztpMeasure r).prod (ztpMeasure r)) := by
  rw [integral_ztpSampleMeasure_succ (integrable_pairRatio (m + 2) r (0, 1))]
  have hint_inner (j : ℕ) :
      Integrable (fun z : Fin (m + 1) → ℕ ↦ pairRatio (m + 2) (0, 1) (Fin.cons j z))
        (ztpSampleMeasure (m + 1) r) :=
    (integrable_const (1 : ℝ)).mono' AEStronglyMeasurable.of_discrete
      (ae_of_all _ fun z ↦ norm_pairRatio_le_one (m + 2) (0, 1) (Fin.cons j z))
  have hcons (j k : ℕ) (y : Fin m → ℕ) :
      pairRatio (m + 2) (0, 1) (Fin.cons j (Fin.cons k y)) =
        |(j : ℝ) - (k : ℝ)| * (1 / ((j : ℝ) + (k : ℝ) + ∑ l : Fin m, (y l : ℝ))) := by
    dsimp [pairRatio]
    rw [Fin.cons_zero, Fin.cons_one, Fin.cons_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← add_assoc, mul_one_div]
  have hstep (j : ℕ) :
      (∫ z : Fin (m + 1) → ℕ, pairRatio (m + 2) (0, 1) (Fin.cons j z)
        ∂ztpSampleMeasure (m + 1) r) =
      ∫ k : ℕ, |(j : ℝ) - (k : ℝ)| *
        (∫ y : Fin m → ℕ, 1 / ((j : ℝ) + (k : ℝ) + ∑ l : Fin m, (y l : ℝ))
          ∂ztpSampleMeasure m r) ∂ztpMeasure r := by
    rw [integral_ztpSampleMeasure_succ (hint_inner j)]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    simp_rw [hcons j k, integral_const_mul]
  simp_rw [hstep]
  have hint_prod : Integrable
      (fun p : ℕ × ℕ ↦ |(p.1 : ℝ) - (p.2 : ℝ)| *
        (∫ y : Fin m → ℕ, 1 / ((p.1 : ℝ) + (p.2 : ℝ) + ∑ l : Fin m, (y l : ℝ))
          ∂ztpSampleMeasure m r))
      ((ztpMeasure r).prod (ztpMeasure r)) := by
    refine (integrable_const (1 : ℝ)).mono' AEStronglyMeasurable.of_discrete
      (ae_of_all _ fun p ↦ ?_)
    have hrew : |(p.1 : ℝ) - (p.2 : ℝ)| *
        (∫ y : Fin m → ℕ, 1 / ((p.1 : ℝ) + (p.2 : ℝ) + ∑ l : Fin m, (y l : ℝ))
          ∂ztpSampleMeasure m r) =
        ∫ y : Fin m → ℕ, pairRatio (m + 2) (0, 1) (Fin.cons p.1 (Fin.cons p.2 y))
          ∂ztpSampleMeasure m r := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ (hcons p.1 p.2 y).symm)
    rw [hrew]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle :
        (∫ y : Fin m → ℕ, ‖pairRatio (m + 2) (0, 1) (Fin.cons p.1 (Fin.cons p.2 y))‖
          ∂ztpSampleMeasure m r) ≤
        ∫ _ : Fin m → ℕ, (1 : ℝ) ∂ztpSampleMeasure m r :=
      integral_mono
        ((integrable_const (1 : ℝ)).mono' AEStronglyMeasurable.of_discrete
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact norm_pairRatio_le_one (m + 2) (0, 1) (Fin.cons p.1 (Fin.cons p.2 y))))
        (integrable_const (1 : ℝ))
        (fun y ↦ norm_pairRatio_le_one (m + 2) (0, 1) (Fin.cons p.1 (Fin.cons p.2 y)))
    simpa using hle
  exact (integral_prod _ hint_prod).symm

/-- For `0 < r` and `0 ≤ x`, the `m`-sample expectation of `∏_{l=1}^m exp (-x y_l)` under
`ztpSampleMeasure m r` equals `ztpLaplace r x ^ m`. -/
private lemma integral_prod_exp_ztpSampleMeasure (m : ℕ) {r : ℝ} (hr : 0 < r)
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ y : Fin m → ℕ, (∏ l : Fin m, Real.exp (-x * (y l : ℝ))) ∂ztpSampleMeasure m r) =
      ztpLaplace r x ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    let F : (Fin (k + 1) → ℕ) → ℝ := fun y ↦ ∏ l : Fin (k + 1), Real.exp (-x * (y l : ℝ))
    have hint : Integrable F (ztpSampleMeasure (k + 1) r) := by
      refine (integrable_const (1 : ℝ)).mono' AEStronglyMeasurable.of_discrete
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs]
      dsimp [F]
      rw [← Real.exp_sum, abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      exact Finset.sum_nonpos fun l _ ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) (y l)]
    change (∫ y : Fin (k + 1) → ℕ, F y ∂ztpSampleMeasure (k + 1) r) = _
    rw [integral_ztpSampleMeasure_succ hint]
    have hinner (a : ℕ) :
        (∫ y : Fin k → ℕ, F (Fin.cons a y) ∂ztpSampleMeasure k r) =
          Real.exp (-x * (a : ℝ)) * ztpLaplace r x ^ k := by
      have hprod (y : Fin k → ℕ) :
          F (Fin.cons a y) =
            Real.exp (-x * (a : ℝ)) * ∏ l : Fin k, Real.exp (-x * (y l : ℝ)) := by
        dsimp [F]
        rw [Fin.prod_univ_succ]
        rfl
      simp_rw [hprod, integral_const_mul, ih]
    simp_rw [hinner, integral_mul_const, ← ztpLaplace_eq_integral hr hx, pow_succ']

private lemma inv_eq_integral_exp_neg_mul {S : ℝ} (hS : 0 < S) :
    1 / S = ∫ x in Ioi (0 : ℝ), Real.exp (-(S * x)) := by
  have h := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul zero_lt_one hS
  simp only [sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, mul_one,
    Real.rpow_neg_one, one_div] at h ⊢
  exact h.symm

/-- Schwinger Laplace identity: for `j, k ≥ 1`, the expected reciprocal sum
`E[1 / (j + k + ∑_{l=1}^m Y_l)]` under `Y_1, ..., Y_m ~ i.i.d. ZTP(λ)` equals
`ztpGKernel (m + 2) λ j k`. -/
private lemma integral_inv_add_sum_ztpSampleMeasure (m : ℕ) {r : ℝ} (hr : 0 < r)
    {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (∫ y : Fin m → ℕ, 1 / ((j : ℝ) + (k : ℝ) + ∑ l : Fin m, (y l : ℝ))
      ∂ztpSampleMeasure m r) =
      ztpGKernel (m + 2) r (j : ℝ) (k : ℝ) := by
  let S : (Fin m → ℕ) → ℝ := fun y ↦ (j : ℝ) + (k : ℝ) + ∑ l : Fin m, (y l : ℝ)
  have hS_ge (y : Fin m → ℕ) : (2 : ℝ) ≤ S y := by
    dsimp [S]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsum : 0 ≤ ∑ l : Fin m, (y l : ℝ) := Finset.sum_nonneg fun l _ ↦ Nat.cast_nonneg (y l)
    linarith
  have hrew : (fun y : Fin m → ℕ ↦ 1 / S y) =
      fun y : Fin m → ℕ ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-(S y * x)) :=
    funext fun y ↦ inv_eq_integral_exp_neg_mul (zero_lt_two.trans_le (hS_ge y))
  change (∫ y : Fin m → ℕ, 1 / S y ∂ztpSampleMeasure m r) = _
  rw [hrew]
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hg_int : Integrable (fun x : ℝ ↦ Real.exp (-((2 : ℝ) * x))) ν := by
    refine IntegrableOn.congr_fun
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos zero_lt_one zero_lt_two le_rfl)
      (fun x _ ↦ ?_) measurableSet_Ioi
    rw [sub_self, Real.rpow_zero, one_mul]
  have hF_int : Integrable (fun p : (Fin m → ℕ) × ℝ ↦ Real.exp (-(S p.1 * p.2)))
      ((ztpSampleMeasure m r).prod ν) := by
    refine (hg_int.comp_snd (ztpSampleMeasure m r)).mono' (by dsimp [S]; fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)]
      with p (hp : (0 : ℝ) < p.2)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    nlinarith [hS_ge p.1]
  rw [MeasureTheory.integral_integral_swap hF_int, ztpGKernel_def, show m + 2 - 2 = m by omega]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : (0 : ℝ) < x) ↦ ?_
  have hexp_split (y : Fin m → ℕ) :
      Real.exp (-(S y * x)) =
        Real.exp (-((j : ℝ) + (k : ℝ)) * x) * ∏ l : Fin m, Real.exp (-x * (y l : ℝ)) := by
    dsimp [S]
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [(Finset.mul_sum Finset.univ (fun l : Fin m ↦ (y l : ℝ)) (-x)).symm]
    ring
  simp_rw [hexp_split, integral_const_mul, integral_prod_exp_ztpSampleMeasure m hr hx.le]

private lemma ae_one_le_ztpMeasure (r : ℝ) : ∀ᵐ j ∂ztpMeasure r, 1 ≤ j := by
  rw [ae_iff, show {j : ℕ | ¬ 1 ≤ j} = {0} by ext j; simp, ztpMeasure_def]
  exact ProbabilityTheory.ztPoissonMeasure_singleton_zero r.toNNReal

private lemma ztpSampleGiniExpectedValue_eq_integral_ztpGKernel (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ztpSampleGiniExpectedValue (m + 2) r =
      (((m + 2 : ℕ) : ℝ) / 2) *
        ∫ p : ℕ × ℕ, |(p.1 : ℝ) - (p.2 : ℝ)| * ztpGKernel (m + 2) r (p.1 : ℝ) (p.2 : ℝ)
          ∂((ztpMeasure r).prod (ztpMeasure r)) := by
  rw [ztpSampleGiniExpectedValue_eq_pairRatio_zero_one, integral_pairRatio_zero_one_eq_prod]
  congr 1
  have hae : ∀ᵐ p ∂((ztpMeasure r).prod (ztpMeasure r)), 1 ≤ p.1 ∧ 1 ≤ p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_one_le_ztpMeasure r)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_one_le_ztpMeasure r))
  refine integral_congr_ae (hae.mono fun p ⟨hp1, hp2⟩ ↦ ?_)
  dsimp only
  rw [integral_inv_add_sum_ztpSampleMeasure m hr hp1 hp2]

private lemma ztpLaplace_pow_nonneg (m : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    0 ≤ ztpLaplace r x ^ m :=
  pow_nonneg (ztpLaplace_nonneg hr x) m

private lemma ztpLaplace_pow_le_one (m : ℕ) {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    ztpLaplace r x ^ m ≤ 1 :=
  pow_le_one₀ (ztpLaplace_nonneg hr x) (ztpLaplace_le_one_of_nonneg hr hx)

private lemma integrableOn_exp_neg_one_Ioi :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-((1 : ℝ) * x))) (Ioi (0 : ℝ)) volume := by
  refine IntegrableOn.congr_fun
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos zero_lt_one zero_lt_one le_rfl)
    (fun x _ ↦ ?_) measurableSet_Ioi
  rw [sub_self, Real.rpow_zero, one_mul]

private lemma ztpGKernel_nonneg (n : ℕ) {r u v : ℝ} (hr : 0 < r) :
    0 ≤ ztpGKernel n r u v := by
  rw [ztpGKernel_def]
  exact setIntegral_nonneg measurableSet_Ioi fun x _ ↦
    mul_nonneg (Real.exp_nonneg _) (ztpLaplace_pow_nonneg (n - 2) hr x)

private lemma ztpGKernel_le_one (n : ℕ) {r u v : ℝ} (hr : 0 < r) (huv : 1 ≤ u + v) :
    ztpGKernel n r u v ≤ 1 := by
  rw [ztpGKernel_def]
  have huv_pos : 0 < u + v := zero_lt_one.trans_le huv
  have hmono :
      (∫ x in Ioi (0 : ℝ), Real.exp (-(u + v) * x) * ztpLaplace r x ^ (n - 2)) ≤
        ∫ x in Ioi (0 : ℝ), Real.exp (-((1 : ℝ) * x)) := by
    refine setIntegral_mono_on (integrableOn_ztpGKernel n hr huv_pos)
      integrableOn_exp_neg_one_Ioi measurableSet_Ioi fun x (hx : (0 : ℝ) < x) ↦ ?_
    calc
      Real.exp (-(u + v) * x) * ztpLaplace r x ^ (n - 2) ≤ Real.exp (-(u + v) * x) * 1 :=
        mul_le_mul_of_nonneg_left (ztpLaplace_pow_le_one (n - 2) hr hx.le) (Real.exp_nonneg _)
      _ ≤ Real.exp (-((1 : ℝ) * x)) := by rw [mul_one, Real.exp_le_exp]; nlinarith
  have hint1 : (∫ x in Ioi (0 : ℝ), Real.exp (-((1 : ℝ) * x))) = 1 := by
    rw [← inv_eq_integral_exp_neg_mul zero_lt_one, div_one]
  exact hmono.trans_eq hint1

private lemma norm_ztpGKernel_natCast_le (n : ℕ) {r : ℝ} (hr : 0 < r) (j k : ℕ) :
    ‖ztpGKernel n r (j : ℝ) (k : ℝ)‖ ≤ max 1 |ztpGKernel n r 0 0| := by
  rcases Nat.eq_zero_or_pos (j + k) with h0 | hpos
  · have hj0 : j = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hj0 hk0
    rw [Nat.cast_zero, Real.norm_eq_abs]
    exact le_max_right 1 _
  · have huv : (1 : ℝ) ≤ (j : ℝ) + (k : ℝ) := by exact_mod_cast hpos
    rw [Real.norm_of_nonneg (ztpGKernel_nonneg n hr)]
    exact (ztpGKernel_le_one n hr huv).trans (le_max_left 1 _)

/-- Asymmetric size-biased kernel for Theorem 3.1 whose symmetrization
`K(j, k) + K(k, j)` equals `|j - k| * ztpGKernel n r j k`. -/
private def sizeBiasedSampleGiniKernel (n : ℕ) (r : ℝ) (p : ℕ × ℕ) : ℝ :=
  (p.2 : ℝ) *
    (2 * (if p.1 < p.2 then (1 : ℝ) else 0) - 1 + (if p.1 = p.2 then (1 : ℝ) else 0)) *
    ztpGKernel n r (p.1 : ℝ) (p.2 : ℝ)

private lemma abs_sub_mul_ztpGKernel_eq_add_swap (n : ℕ) (r : ℝ) (p : ℕ × ℕ) :
    |(p.1 : ℝ) - (p.2 : ℝ)| * ztpGKernel n r (p.1 : ℝ) (p.2 : ℝ) =
      sizeBiasedSampleGiniKernel n r p + sizeBiasedSampleGiniKernel n r p.swap := by
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  · have hnot_gt : ¬ p.2 < p.1 := not_lt_of_gt hlt
    have hne : p.1 ≠ p.2 := ne_of_lt hlt
    have hle : (p.1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hlt.le
    simp only [sizeBiasedSampleGiniKernel, Prod.fst_swap, Prod.snd_swap, hlt, hnot_gt, hne,
      hne.symm, ↓reduceIte, abs_of_nonpos (sub_nonpos.mpr hle),
      ztpGKernel_comm n r (p.2 : ℝ) (p.1 : ℝ)]
    ring
  · simp [sizeBiasedSampleGiniKernel, heq]
  · have hnot_lt : ¬ p.1 < p.2 := not_lt_of_gt hgt
    have hne : p.1 ≠ p.2 := ne_of_gt hgt
    have hle : (p.2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hgt.le
    simp only [sizeBiasedSampleGiniKernel, Prod.fst_swap, Prod.snd_swap, hgt, hnot_lt, hne,
      hne.symm, ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr hle),
      ztpGKernel_comm n r (p.2 : ℝ) (p.1 : ℝ)]
    ring

private lemma abs_sizeBiasedSign_le_one (p : ℕ × ℕ) :
    |2 * (if p.1 < p.2 then (1 : ℝ) else 0) - 1 + (if p.1 = p.2 then (1 : ℝ) else 0)| ≤ 1 := by
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  · have hne : p.1 ≠ p.2 := ne_of_lt hlt
    simp only [hlt, hne, ↓reduceIte]
    norm_num
  · simp only [heq, lt_irrefl, ↓reduceIte]
    norm_num
  · have hnot_lt : ¬ p.1 < p.2 := not_lt_of_gt hgt
    have hne : p.1 ≠ p.2 := ne_of_gt hgt
    simp only [hnot_lt, hne, ↓reduceIte]
    norm_num

private lemma norm_sizeBiasedSampleGiniKernel_le (n : ℕ) {r : ℝ} (hr : 0 < r) (p : ℕ × ℕ) :
    ‖sizeBiasedSampleGiniKernel n r p‖ ≤ (p.2 : ℝ) := by
  rcases Nat.eq_zero_or_pos p.2 with hp2 | hp2
  · simp [sizeBiasedSampleGiniKernel, hp2]
  · have huv : (1 : ℝ) ≤ (p.1 : ℝ) + (p.2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ p.1 + p.2)
    have hg_nn : 0 ≤ ztpGKernel n r (p.1 : ℝ) (p.2 : ℝ) := ztpGKernel_nonneg n hr
    have hg_le : ztpGKernel n r (p.1 : ℝ) (p.2 : ℝ) ≤ 1 := ztpGKernel_le_one n hr huv
    rw [sizeBiasedSampleGiniKernel, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg p.2), abs_of_nonneg hg_nn]
    calc
      (p.2 : ℝ) *
          |2 * (if p.1 < p.2 then (1 : ℝ) else 0) - 1 + (if p.1 = p.2 then (1 : ℝ) else 0)| *
          ztpGKernel n r (p.1 : ℝ) (p.2 : ℝ) ≤
        (p.2 : ℝ) * 1 * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (abs_sizeBiasedSign_le_one p)
          (Nat.cast_nonneg p.2)) hg_le hg_nn (by positivity)
      _ = (p.2 : ℝ) := by ring

private lemma integrable_sizeBiasedSampleGiniKernel (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (sizeBiasedSampleGiniKernel n r) ((ztpMeasure r).prod (ztpMeasure r)) :=
  ((integrable_natCast_ztpMeasure r).comp_snd
    (ztpMeasure r)).mono' AEStronglyMeasurable.of_discrete
    (ae_of_all _ (norm_sizeBiasedSampleGiniKernel_le n hr))

private lemma integrable_sizeBiasedSampleGiniKernel_swap (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : ℕ × ℕ ↦ sizeBiasedSampleGiniKernel n r p.swap)
      ((ztpMeasure r).prod (ztpMeasure r)) :=
  ((integrable_natCast_ztpMeasure r).comp_fst
    (ztpMeasure r)).mono' AEStronglyMeasurable.of_discrete
    (ae_of_all _ fun p ↦ by simpa using norm_sizeBiasedSampleGiniKernel_le n hr p.swap)

private lemma integral_sizeBiasedSampleGiniKernel_eq (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ p : ℕ × ℕ, sizeBiasedSampleGiniKernel n r p ∂((ztpMeasure r).prod (ztpMeasure r))) =
      ztpExpectedValue r *
        (2 * (∫ p : ℕ × ℕ,
              (if p.1 < p.2 then ztpGKernel n r (p.1 : ℝ) (p.2 : ℝ) else 0)
              ∂((ztpMeasure r).prod (ztpSizeBiasedMeasure r))) -
          (∫ p : ℕ × ℕ, ztpGKernel n r (p.1 : ℝ) (p.2 : ℝ)
            ∂((ztpMeasure r).prod (ztpSizeBiasedMeasure r))) +
          ztpDiagGExpectedValue n r) := by
  let μ := ztpMeasure r
  let ν := ztpSizeBiasedMeasure r
  let B : ℝ := max 1 |ztpGKernel n r 0 0|
  let g : ℕ × ℕ → ℝ := fun p ↦
    (2 * (if p.1 < p.2 then (1 : ℝ) else 0) - 1 + (if p.1 = p.2 then (1 : ℝ) else 0)) *
      ztpGKernel n r (p.1 : ℝ) (p.2 : ℝ)
  have hg_bdd (p : ℕ × ℕ) : ‖g p‖ ≤ B := by
    have hsign :
        ‖2 * (if p.1 < p.2 then (1 : ℝ) else 0) - 1 + (if p.1 = p.2 then (1 : ℝ) else 0)‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact abs_sizeBiasedSign_le_one p
    change ‖(2 * (if p.1 < p.2 then (1 : ℝ) else 0) - 1 + (if p.1 = p.2 then (1 : ℝ) else 0)) *
      ztpGKernel n r (p.1 : ℝ) (p.2 : ℝ)‖ ≤ B
    rw [norm_mul]
    exact (mul_le_mul hsign (norm_ztpGKernel_natCast_le n hr p.1 p.2) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul B)
  have hg_int_prod : Integrable g (μ.prod ν) :=
    (integrable_const B).mono' AEStronglyMeasurable.of_discrete (ae_of_all _ hg_bdd)
  have hint_outer :
      Integrable (fun k : ℕ ↦ ∫ j : ℕ, sizeBiasedSampleGiniKernel n r (j, k) ∂μ) μ :=
    (integrable_sizeBiasedSampleGiniKernel n hr).integral_prod_right
  rw [integral_prod_symm _ (integrable_sizeBiasedSampleGiniKernel n hr),
    integral_countable hint_outer]
  have hinner (k : ℕ) :
      μ.real {k} • (∫ j : ℕ, sizeBiasedSampleGiniKernel n r (j, k) ∂μ) =
        ztpExpectedValue r * (ztpSizeBiasedPmf r k * ∫ j : ℕ, g (j, k) ∂μ) := by
    rw [smul_eq_mul, ztpMeasure_real_singleton hr k]
    have hk_out :
        (∫ j : ℕ, sizeBiasedSampleGiniKernel n r (j, k) ∂μ) =
          (k : ℝ) * ∫ j : ℕ, g (j, k) ∂μ := by
      have hfun : (fun j : ℕ ↦ sizeBiasedSampleGiniKernel n r (j, k)) =
          fun j : ℕ ↦ (k : ℝ) * g (j, k) := by
        ext j
        dsimp [sizeBiasedSampleGiniKernel, g]
        ring
      rw [hfun, integral_const_mul]
    rw [hk_out, ← mul_assoc, mul_comm (ztpPmf r k) (k : ℝ),
      mul_ztpPmf_eq_expectedValue_mul_sizeBiasedPmf hr k, mul_assoc]
  simp_rw [hinner, tsum_mul_left]
  congr 1
  have hν_tsum :
      (∑' k : ℕ, ztpSizeBiasedPmf r k * ∫ j : ℕ, g (j, k) ∂μ) =
        ∫ k : ℕ, (∫ j : ℕ, g (j, k) ∂μ) ∂ν := by
    rw [integral_countable hg_int_prod.integral_prod_right]
    refine tsum_congr fun k ↦ ?_
    rw [smul_eq_mul, ztpSizeBiasedMeasure_real_singleton hr.le k]
  rw [hν_tsum, ← integral_prod_symm _ hg_int_prod]
  let f_lt : ℕ × ℕ → ℝ := fun p ↦ if p.1 < p.2 then ztpGKernel n r (p.1 : ℝ) (p.2 : ℝ) else 0
  let f_all : ℕ × ℕ → ℝ := fun p ↦ ztpGKernel n r (p.1 : ℝ) (p.2 : ℝ)
  let f_eq : ℕ × ℕ → ℝ := fun p ↦ if p.1 = p.2 then ztpGKernel n r (p.2 : ℝ) (p.1 : ℝ) else 0
  have h_lt_int : Integrable f_lt (μ.prod ν) := by
    refine (integrable_const B).mono' AEStronglyMeasurable.of_discrete (ae_of_all _ fun p ↦ ?_)
    change ‖if p.1 < p.2 then ztpGKernel n r (p.1 : ℝ) (p.2 : ℝ) else 0‖ ≤ B
    split_ifs
    · exact norm_ztpGKernel_natCast_le n hr p.1 p.2
    · rw [norm_zero]
      exact zero_le_one.trans (le_max_left 1 _)
  have h_all_int : Integrable f_all (μ.prod ν) :=
    (integrable_const B).mono' AEStronglyMeasurable.of_discrete
      (ae_of_all _ fun p ↦ norm_ztpGKernel_natCast_le n hr p.1 p.2)
  have h_eq_int : Integrable f_eq (μ.prod ν) := by
    refine (integrable_const B).mono' AEStronglyMeasurable.of_discrete (ae_of_all _ fun p ↦ ?_)
    change ‖if p.1 = p.2 then ztpGKernel n r (p.2 : ℝ) (p.1 : ℝ) else 0‖ ≤ B
    split_ifs
    · exact norm_ztpGKernel_natCast_le n hr p.2 p.1
    · rw [norm_zero]
      exact zero_le_one.trans (le_max_left 1 _)
  have hg_split (p : ℕ × ℕ) : g p = (2 * f_lt p - f_all p) + f_eq p := by
    dsimp [g, f_lt, f_all, f_eq]
    by_cases h1 : p.1 < p.2 <;> by_cases h2 : p.1 = p.2
    · exact False.elim (ne_of_lt h1 h2)
    · simp only [h1, h2, ↓reduceIte]; ring
    · simp only [h2, lt_irrefl, ↓reduceIte]; ring
    · simp only [h1, h2, ↓reduceIte]; ring
  have h_sub_int : Integrable (fun p : ℕ × ℕ ↦ 2 * f_lt p - f_all p) (μ.prod ν) :=
    (h_lt_int.const_mul 2).sub h_all_int
  simp_rw [hg_split]
  rw [integral_add h_sub_int h_eq_int,
    integral_sub (h_lt_int.const_mul 2) h_all_int, integral_const_mul, ← ztpDiagGExpectedValue_def]

private lemma integral_ztpMeasure_if_lt {r : ℝ} (hr : 0 < r) (k : ℕ) (g : ℕ → ℝ) :
    (∫ j : ℕ, (if j < k then g j else 0) ∂ztpMeasure r) =
      ∑ j ∈ Finset.range k, ztpPmf r j * g j := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : (fun j : ℕ ↦ if j < m + 1 then g j else 0) =
        fun j : ℕ ↦ (if j < m then g j else 0) + g m * ({m} : Set ℕ).indicator (1 : ℕ → ℝ) j := by
      ext j
      rcases lt_trichotomy j m with hlt | rfl | hgt
      · have hlt' : j < m + 1 := Nat.lt_succ_of_lt hlt
        have hne : j ≠ m := ne_of_lt hlt
        simp [Set.indicator, hlt, hlt', hne]
      · simp [Set.indicator]
      · have hnot1 : ¬ j < m := not_lt_of_gt hgt
        have hnot2 : ¬ j < m + 1 := by omega
        have hne : j ≠ m := ne_of_gt hgt
        simp [Set.indicator, hnot1, hnot2, hne]
    have hint1 : Integrable (fun j : ℕ ↦ if j < m then g j else 0) (ztpMeasure r) := by
      let C : ℝ := ∑ i ∈ Finset.range m, |g i|
      refine (integrable_const C).mono' AEStronglyMeasurable.of_discrete (ae_of_all _ fun j ↦ ?_)
      split_ifs with hj
      · rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (g i)) (Finset.mem_range.mpr hj)
      · rw [norm_zero]
        exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (g i)
    have hint2 :
        Integrable (fun j : ℕ ↦ g m * ({m} : Set ℕ).indicator (1 : ℕ → ℝ) j) (ztpMeasure r) :=
      ((integrable_indicator_iff MeasurableSet.of_discrete).mpr
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top _ _))).const_mul (g m)
    rw [hsplit, integral_add hint1 hint2, ih, integral_const_mul,
      integral_indicator_one MeasurableSet.of_discrete, ztpMeasure_real_singleton hr m,
      Finset.sum_range_succ, mul_comm (g m) (ztpPmf r m)]

/-- Evaluation of `I_lt`: the size-biased integral of `1_{X < X*} g(X, X*)` equals `ztpR1 n r`. -/
private lemma integral_ztpGKernel_if_lt_eq_ztpR1 (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ p : ℕ × ℕ, (if p.1 < p.2 then ztpGKernel n r (p.1 : ℝ) (p.2 : ℝ) else 0)
      ∂((ztpMeasure r).prod (ztpSizeBiasedMeasure r))) = ztpR1 n r := by
  let μ := ztpMeasure r
  let ν := ztpSizeBiasedMeasure r
  let B : ℝ := max 1 |ztpGKernel n r 0 0|
  have hint_lt :
      Integrable (fun p : ℕ × ℕ ↦ if p.1 < p.2 then ztpGKernel n r (p.1 : ℝ) (p.2 : ℝ) else 0)
        (μ.prod ν) := by
    refine (integrable_const B).mono' AEStronglyMeasurable.of_discrete (ae_of_all _ fun p ↦ ?_)
    split_ifs
    · exact norm_ztpGKernel_natCast_le n hr p.1 p.2
    · rw [norm_zero]
      exact zero_le_one.trans (le_max_left 1 _)
  rw [integral_prod_symm _ hint_lt]
  have hinner (k : ℕ) :
      (∫ j : ℕ, (if j < k then ztpGKernel n r (j : ℝ) (k : ℝ) else 0) ∂μ) =
        ∫ x in Ioi (0 : ℝ),
          Real.exp (-x * (k : ℝ)) * ztpH r x k * ztpLaplace r x ^ (n - 2) := by
    rw [integral_ztpMeasure_if_lt hr k (fun j ↦ ztpGKernel n r (j : ℝ) (k : ℝ))]
    rcases k with _ | m
    · simp
    · rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos m)]
      simp only [Finset.sum_range_one, ztpPmf_zero, zero_mul, zero_add]
      have hterm (j : ℕ) :
          ztpPmf r j * ztpGKernel n r (j : ℝ) ((m + 1 : ℕ) : ℝ) =
            ∫ x in Ioi (0 : ℝ),
              ztpPmf r j *
                (Real.exp (-((j : ℝ) + ((m + 1 : ℕ) : ℝ)) * x) * ztpLaplace r x ^ (n - 2)) := by
        rw [ztpGKernel_def, integral_const_mul]
      simp_rw [hterm]
      rw [← integral_finsetSum (Finset.Ico 1 (m + 1)) fun j hj ↦
        (integrableOn_ztpGKernel n hr (by
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          exact_mod_cast (by omega : 1 ≤ j + (m + 1)))).const_mul (ztpPmf r j)]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [ztpH_def, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp :
          Real.exp (-((j : ℝ) + ((m + 1 : ℕ) : ℝ)) * x) =
            Real.exp (-x * ((m + 1 : ℕ) : ℝ)) * Real.exp (-x * (j : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
  simp_rw [hinner]
  let vol_Ioi : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hH_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ztpH r x k ∧ ztpH r x k ≤ 1 := by
    refine ⟨by rw [ztpH_def]; exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Real.exp_nonneg _) (ztpPmf_nonneg hr j), ?_⟩
    rw [ztpH_eq_sum_range]
    calc
      (∑ j ∈ Finset.range k, Real.exp (-x * (j : ℝ)) * ztpPmf r j) ≤
          ∑ j ∈ Finset.range k, 1 * ztpPmf r j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j]))
          (ztpPmf_nonneg hr j)
      _ ≤ ∑' j : ℕ, ztpPmf r j := by
        simp_rw [one_mul]
        exact (hasSum_ztpPmf hr).summable.sum_le_tsum (Finset.range k)
          (fun j _ ↦ ztpPmf_nonneg hr j)
      _ = 1 := (hasSum_ztpPmf hr).tsum_eq
  have hae_ν : ∀ᵐ k ∂ν, 1 ≤ k := by
    rw [ae_iff, show {k : ℕ | ¬ 1 ≤ k} = {0} by ext k; simp,
      ← measureReal_eq_zero_iff (measure_ne_top ν {0}),
      ztpSizeBiasedMeasure_real_singleton hr.le 0, ztpSizeBiasedPmf_zero]
  have hF_int :
      Integrable
        (fun q : ℕ × ℝ ↦
          Real.exp (-q.2 * (q.1 : ℝ)) * ztpH r q.2 q.1 * ztpLaplace r q.2 ^ (n - 2))
        (ν.prod vol_Ioi) := by
    have hmeas :
        Measurable
          (fun q : ℕ × ℝ ↦
            Real.exp (-q.2 * (q.1 : ℝ)) * ztpH r q.2 q.1 * ztpLaplace r q.2 ^ (n - 2)) := by
      have hlap : Continuous (ztpLaplace r) := by
        rw [funext (ztpLaplace_eq hr)]
        fun_prop
      have hH_cont : Continuous (fun q : ℕ × ℝ ↦ ztpH r q.2 q.1) := by
        rw [continuous_prod_of_discrete_left]
        intro k
        simp only [ztpH_def]
        fun_prop
      exact ((by fun_prop : Measurable fun q : ℕ × ℝ ↦ Real.exp (-q.2 * (q.1 : ℝ))).mul
        hH_cont.measurable).mul ((hlap.pow (n - 2)).measurable.comp measurable_snd)
    refine (integrableOn_exp_neg_one_Ioi.comp_snd ν).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_ν,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)]
      with q (hq1 : 1 ≤ q.1) (hq2 : (0 : ℝ) < q.2)
    have hH := hH_le q.1 hq2.le
    have hlap_nn := ztpLaplace_pow_nonneg (n - 2) hr q.2
    have hlap_le := ztpLaplace_pow_le_one (n - 2) hr hq2.le
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hH.1) hlap_nn)]
    calc
      Real.exp (-q.2 * (q.1 : ℝ)) * ztpH r q.2 q.1 * ztpLaplace r q.2 ^ (n - 2) ≤
          Real.exp (-q.2 * (q.1 : ℝ)) * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hH.2 (Real.exp_nonneg _)) hlap_le hlap_nn
          (by positivity)
      _ ≤ Real.exp (-((1 : ℝ) * q.2)) := by
        rw [mul_one, mul_one, Real.exp_le_exp]
        have hq1_real : (1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hq1
        nlinarith
  rw [MeasureTheory.integral_integral_swap hF_int, ztpR1_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [integral_mul_const, ← ztpSizeBiasedExpH_one_eq_ztpH hr x]

/-- Evaluation of `I_all`: the size-biased integral of `g(X, X*)` equals `ztpRInfty n r`. -/
private lemma integral_ztpGKernel_all_eq_ztpRInfty (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ p : ℕ × ℕ, ztpGKernel n r (p.1 : ℝ) (p.2 : ℝ)
      ∂((ztpMeasure r).prod (ztpSizeBiasedMeasure r))) = ztpRInfty n r := by
  let μ := ztpMeasure r
  let ν := ztpSizeBiasedMeasure r
  let μ_pair := μ.prod ν
  let vol_Ioi : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hae_pair : ∀ᵐ p ∂μ_pair, 1 ≤ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_one_le_ztpMeasure r)
  have hF_int :
      Integrable
        (fun q : (ℕ × ℕ) × ℝ ↦
          Real.exp (-((q.1.1 : ℝ) + (q.1.2 : ℝ)) * q.2) * ztpLaplace r q.2 ^ (n - 2))
        (μ_pair.prod vol_Ioi) := by
    have hlap : Continuous (ztpLaplace r) := by
      rw [funext (ztpLaplace_eq hr)]
      fun_prop
    refine (integrableOn_exp_neg_one_Ioi.comp_snd μ_pair).mono' (by fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_pair,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)]
      with q (hq1 : 1 ≤ q.1.1) (hq2 : (0 : ℝ) < q.2)
    have hlap_nn := ztpLaplace_pow_nonneg (n - 2) hr q.2
    have hlap_le := ztpLaplace_pow_le_one (n - 2) hr hq2.le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hlap_nn)]
    calc
      Real.exp (-((q.1.1 : ℝ) + (q.1.2 : ℝ)) * q.2) * ztpLaplace r q.2 ^ (n - 2) ≤
          Real.exp (-((q.1.1 : ℝ) + (q.1.2 : ℝ)) * q.2) * 1 :=
        mul_le_mul_of_nonneg_left hlap_le (Real.exp_nonneg _)
      _ ≤ Real.exp (-((1 : ℝ) * q.2)) := by
        rw [mul_one, Real.exp_le_exp]
        have h1 : (1 : ℝ) ≤ (q.1.1 : ℝ) := by exact_mod_cast hq1
        have h2 : (0 : ℝ) ≤ (q.1.2 : ℝ) := Nat.cast_nonneg q.1.2
        nlinarith
  simp_rw [ztpGKernel_def]
  rw [MeasureTheory.integral_integral_swap hF_int, ztpRInfty_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : (0 : ℝ) < x) ↦ ?_
  rw [integral_mul_const]
  congr 1
  have hexp_prod :
      (fun p : ℕ × ℕ ↦ Real.exp (-((p.1 : ℝ) + (p.2 : ℝ)) * x)) =
        fun p : ℕ × ℕ ↦ Real.exp (-x * (p.1 : ℝ)) * Real.exp (-x * (p.2 : ℝ)) := by
    ext p
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_prod,
    integral_prod_mul (μ := μ) (ν := ν)
      (f := fun j : ℕ ↦ Real.exp (-x * (j : ℝ)))
      (g := fun k : ℕ ↦ Real.exp (-x * (k : ℝ))),
    ← ztpLaplace_eq_integral hr hx.le, mul_comm (ztpLaplace r x),
    ztpSizeBiasedExpH_limit_atTop_eq_mul_laplace hr x]

/-- **Theorem 3.1**:
For `2 ≤ n` and `0 < λ`, the expected value of the sample Gini estimator under `n` i.i.d.
`ZTP(λ)` observations satisfies the Laplace and size-biased decomposition
`E[Ĝ] = n E[X] (2 R_1(F) - R_∞(F) + E[g(X*, X) 1_{X = X*}])`. -/
theorem ztpSampleGiniExpectedValue_eq_decomposition {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    ztpSampleGiniExpectedValue n r =
      (n : ℝ) * ztpExpectedValue r *
        (2 * ztpR1 n r - ztpRInfty n r + ztpDiagGExpectedValue n r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ztpSampleGiniExpectedValue_eq_integral_ztpGKernel m hr]
  have hdecomp :
      (∫ p : ℕ × ℕ, |(p.1 : ℝ) - (p.2 : ℝ)| * ztpGKernel (m + 2) r (p.1 : ℝ) (p.2 : ℝ)
        ∂((ztpMeasure r).prod (ztpMeasure r))) =
        2 * ∫ p : ℕ × ℕ, sizeBiasedSampleGiniKernel (m + 2) r p
          ∂((ztpMeasure r).prod (ztpMeasure r)) := by
    have hfun :
        (fun p : ℕ × ℕ ↦ |(p.1 : ℝ) - (p.2 : ℝ)| * ztpGKernel (m + 2) r (p.1 : ℝ) (p.2 : ℝ)) =
          fun p : ℕ × ℕ ↦
            sizeBiasedSampleGiniKernel (m + 2) r p +
              sizeBiasedSampleGiniKernel (m + 2) r p.swap :=
      funext (abs_sub_mul_ztpGKernel_eq_add_swap (m + 2) r)
    rw [hfun,
      integral_add (integrable_sizeBiasedSampleGiniKernel (m + 2) hr)
        (integrable_sizeBiasedSampleGiniKernel_swap (m + 2) hr)]
    have hswap :
        (∫ p : ℕ × ℕ, sizeBiasedSampleGiniKernel (m + 2) r p.swap
          ∂((ztpMeasure r).prod (ztpMeasure r))) =
          ∫ p : ℕ × ℕ, sizeBiasedSampleGiniKernel (m + 2) r p
            ∂((ztpMeasure r).prod (ztpMeasure r)) := by
      have hm := Measure.prod_swap (μ := ztpMeasure r) (ν := ztpMeasure r)
      conv_rhs => rw [← hm]
      rw [integral_map Measurable.of_discrete.aemeasurable AEStronglyMeasurable.of_discrete]
    rw [hswap, two_mul]
  rw [hdecomp, integral_sizeBiasedSampleGiniKernel_eq (m + 2) hr,
    integral_ztpGKernel_if_lt_eq_ztpR1 (m + 2) hr,
    integral_ztpGKernel_all_eq_ztpRInfty (m + 2) hr]
  ring

/-- `Filter.limUnder` form of **Theorem 3.1**, with
`R_1(F) = lim_{ε → 1} R_ε(F)` and `R_∞(F) = lim_{ε → ∞} R_ε(F)`. -/
theorem ztpSampleGiniExpectedValue_eq_decomposition_limUnder {n : ℕ} (hn : 2 ≤ n)
    {r : ℝ} (hr : 0 < r) :
    ztpSampleGiniExpectedValue n r =
      (n : ℝ) * ztpExpectedValue r *
        (2 * Filter.limUnder (𝓝 (1 : ℝ)) (ztpR n r) - Filter.limUnder atTop (ztpR n r) +
          ztpDiagGExpectedValue n r) := by
  rw [limUnder_ztpR_nhds_one n hr, limUnder_ztpR_atTop n hr,
    ztpSampleGiniExpectedValue_eq_decomposition hn hr]

/-- Random-variable formulation of **Theorem 3.1** for `n` i.i.d.
observations `X : Fin n → Ω → ℕ` with law `ztpMeasure r`. -/
theorem integral_sampleGini_ztp_eq_decomposition {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {X : Fin n → Ω → ℕ} (h_indep : iIndepFun X P)
    (h_law : ∀ i : Fin n, HasLaw (X i) (ztpMeasure r) P) :
    (∫ ω, sampleGini n (fun i ↦ (X i ω : ℝ)) ∂P) =
      (n : ℝ) * ztpExpectedValue r *
        (2 * ztpR1 n r - ztpRInfty n r + ztpDiagGExpectedValue n r) := by
  rw [integral_sampleGini_eq_ztpSampleGiniExpectedValue h_indep h_law,
    ztpSampleGiniExpectedValue_eq_decomposition hn hr]

/-- `Filter.limUnder` random-variable formulation of **Theorem 3.1**. -/
theorem integral_sampleGini_ztp_eq_decomposition_limUnder {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {X : Fin n → Ω → ℕ} (h_indep : iIndepFun X P)
    (h_law : ∀ i : Fin n, HasLaw (X i) (ztpMeasure r) P) :
    (∫ ω, sampleGini n (fun i ↦ (X i ω : ℝ)) ∂P) =
      (n : ℝ) * ztpExpectedValue r *
        (2 * Filter.limUnder (𝓝 (1 : ℝ)) (ztpR n r) - Filter.limUnder atTop (ztpR n r) +
          ztpDiagGExpectedValue n r) := by
  rw [limUnder_ztpR_nhds_one n hr, limUnder_ztpR_atTop n hr,
    integral_sampleGini_ztp_eq_decomposition hn hr h_indep h_law]

/-- Random-variable formulation of **Theorem 3.1** with explicit random
variables `X₀ ~ ztpMeasure r` and independent size-biased `X* ~ ztpSizeBiasedMeasure r`. -/
theorem integral_sampleGini_ztp_eq_decomposition_rv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {X : Fin n → Ω → ℕ} (h_indep : iIndepFun X P)
    (h_law : ∀ i : Fin n, HasLaw (X i) (ztpMeasure r) P)
    {X₀ Xstar : Ω → ℕ} (h_indep_star : IndepFun X₀ Xstar P)
    (hX₀ : HasLaw X₀ (ztpMeasure r) P) (hXstar : HasLaw Xstar (ztpSizeBiasedMeasure r) P) :
    (∫ ω, sampleGini n (fun i ↦ (X i ω : ℝ)) ∂P) =
      (n : ℝ) * (∫ ω, (X₀ ω : ℝ) ∂P) *
        (2 * Filter.limUnder (𝓝 (1 : ℝ)) (ztpR n r) - Filter.limUnder atTop (ztpR n r) +
          ∫ ω, (if X₀ ω = Xstar ω then ztpGKernel n r (Xstar ω : ℝ) (X₀ ω : ℝ) else 0) ∂P) := by
  have hmean : (∫ ω, (X₀ ω : ℝ) ∂P) = ztpExpectedValue r := by
    rw [ztpExpectedValue_def]
    simpa [Function.comp_def] using
      hX₀.integral_comp (f := fun k : ℕ ↦ (k : ℝ)) AEStronglyMeasurable.of_discrete
  have hdiag :
      (∫ ω, (if X₀ ω = Xstar ω then ztpGKernel n r (Xstar ω : ℝ) (X₀ ω : ℝ) else 0) ∂P) =
        ztpDiagGExpectedValue n r := by
    rw [integral_ztpGKernel_indicator_diag_rv hn hr h_indep_star hX₀ hXstar,
      ztpDiagGExpectedValue_eq hn hr]
  rw [hmean, hdiag, integral_sampleGini_ztp_eq_decomposition_limUnder hn hr h_indep h_law]

/-- Infinite-sequence formulation of **Theorem 3.1** for a sequence
`X : ℕ → Ω → ℕ` of independent copies of `X₀ ~ ZTP(λ)` and an independent size-biased
variable `X* ~ P_λ^*`, taking the sample Gini estimator on the first `n ≥ 2` observations. -/
theorem integral_sampleGini_ztp_seq_eq_decomposition_rv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {X : ℕ → Ω → ℕ} (h_indep : iIndepFun X P)
    (h_law : ∀ i : ℕ, HasLaw (X i) (ztpMeasure r) P)
    {X₀ Xstar : Ω → ℕ} (h_indep_star : IndepFun X₀ Xstar P)
    (hX₀ : HasLaw X₀ (ztpMeasure r) P) (hXstar : HasLaw Xstar (ztpSizeBiasedMeasure r) P) :
    (∫ ω, sampleGini n (fun i : Fin n ↦ (X (i : ℕ) ω : ℝ)) ∂P) =
      (n : ℝ) * (∫ ω, (X₀ ω : ℝ) ∂P) *
        (2 * Filter.limUnder (𝓝 (1 : ℝ)) (ztpR n r) - Filter.limUnder atTop (ztpR n r) +
          ∫ ω, (if X₀ ω = Xstar ω then ztpGKernel n r (Xstar ω : ℝ) (X₀ ω : ℝ) else 0) ∂P) :=
  integral_sampleGini_ztp_eq_decomposition_rv hn hr
    (h_indep.precomp Fin.val_injective) (fun i ↦ h_law (i : ℕ))
    h_indep_star hX₀ hXstar

end Papers.arxiv_2504_04518

end
