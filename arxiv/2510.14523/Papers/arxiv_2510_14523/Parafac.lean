module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliezer da Silva, Arto Klami, Diego
   Mesquita, Iñigo Urteaga, "On the Identifiability of Tensor Ranks via Prior Predictive
   Matching", arXiv:2510.14523 (v2), https://arxiv.org/abs/2510.14523. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14523.Defs
public import PaperLib.LinearAlgebra.TensorProduct.Rank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# Rank Identifiability for the PARAFAC/CP Tensor Model

Formalizes Section 4.1 (`sec:parafac:main`) and the PARAFAC/CP portion of Appendix B.1 of
*On the Identifiability of Tensor Ranks via Prior Predictive Matching* (`arXiv:2510.14523v2`).

## Main declarations

* `Papers.arxiv_2510_14523.cpIdxMap`, `cpRate`, `cpRate_eq_rateOfFactors`,
  `cpRate_eq_sum_outerProd`, `isCPDecomp_cpRate`, `IsCPPrior`.
* `Papers.arxiv_2510_14523.cp_rateMean`, `cp_rateCov`, `pureTerm_congr`, `cp_ratePureTerm`,
  `cp_obsMean_sq`, `cp_obsPureTerm`, `cp_obsPureTerm_singleton`, `cp_obsPureTerm_pair`,
  `cp_obsCov_empty_eq_zero`, `cp_obsPureTerm_singleton_eq_cov`, `cp_obsPureTerm_pair_eq_cov_sub`.
* `Papers.arxiv_2510_14523.cpEstimator`, `cp_closed_form_identifiability`,
  `cpEstimator_eq_rank`, `cpDesignMatrix`, `cpElimMatrix`, `cpLogLinearSystem`,
  `cpReducedLogLinearSystem`, `cp_log_rank_unique`.
* `Papers.arxiv_2510_14523.cpKnownPriorEstimator`, `cpKnownPriorEstimator_obs_eq_rank`.
* `Papers.arxiv_2510_14523.cp_closed_form_identifiability_witness`.

## Source correspondence

* Section 4.1 (`sec:parafac:main`): `cpRate`, `IsCPPrior`, `cp_obsMean_sq`,
  `cp_obsPureTerm_singleton`, `cp_obsPureTerm_pair`, `cpEstimator`,
  `cp_closed_form_identifiability`, `cpLogLinearSystem`, `cp_log_rank_unique`.
* Appendix B.1 (PARAFAC/CP paragraph): `cp_obsPureTerm_singleton_eq_cov`,
  `cp_obsPureTerm_pair_eq_cov_sub`, `cpKnownPriorEstimator`, `cpKnownPriorEstimator_obs_eq_rank`.
-/

public section

namespace Papers.arxiv_2510_14523

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ENNReal

/-! ### 1. Canonical CP Rate & Factor Prior -/

section CPModel

/-- Latent index projection for the PARAFAC/CP factorization: `(i, k) ↦ (i p, k)`. -/
def cpIdxMap {M r : ℕ} (N : Fin M → ℕ) (p : Fin M) (i : TensorIndex N) (k : Fin r) :
    Fin (N p) × Fin r := (i p, k)
theorem cpIdxMap_def {M r : ℕ} (N : Fin M → ℕ) :
    cpIdxMap (r := r) N = fun p i k ↦ (i p, k) := by rfl
@[simp, grind =]
theorem cpIdxMap_apply {M r : ℕ} (N : Fin M → ℕ) (p : Fin M) (i : TensorIndex N) (k : Fin r) :
    cpIdxMap N p i k = (i p, k) := by rfl

/-- The PARAFAC/CP rate tensor `η_i = ∑ k : Fin r, ∏ p : Fin M, θ p (i p, k)`. -/
def cpRate {Ω : Type*} {M r : ℕ} {N : Fin M → ℕ}
    (θ : (p : Fin M) → (Fin (N p) × Fin r) → Ω → ℝ) (i : TensorIndex N) (ω : Ω) : ℝ :=
  ∑ k : Fin r, ∏ p : Fin M, θ p (i p, k) ω
theorem cpRate_def {Ω : Type*} {M r : ℕ} {N : Fin M → ℕ}
    (θ : (p : Fin M) → (Fin (N p) × Fin r) → Ω → ℝ) :
    cpRate θ = fun i ω ↦ ∑ k : Fin r, ∏ p : Fin M, θ p (i p, k) ω := by rfl
@[simp, grind =]
theorem cpRate_apply {Ω : Type*} {M r : ℕ} {N : Fin M → ℕ}
    (θ : (p : Fin M) → (Fin (N p) × Fin r) → Ω → ℝ) (i : TensorIndex N) (ω : Ω) :
    cpRate θ i ω = ∑ k : Fin r, ∏ p : Fin M, θ p (i p, k) ω := by rfl

/-- `cpRate` specializes `rateOfFactors` to `cpIdxMap N`. -/
theorem cpRate_eq_rateOfFactors {Ω : Type*} {M r : ℕ} {N : Fin M → ℕ}
    (θ : (p : Fin M) → (Fin (N p) × Fin r) → Ω → ℝ) (i : TensorIndex N) (ω : Ω) :
    cpRate θ i ω = rateOfFactors θ (cpIdxMap N) i ω := by simp [cpRate_apply, rateOfFactors_def]

/-- Pointwise realization of `cpRate` as a sum of `r` rank-one `Matrix.outerProd`s. -/
theorem cpRate_eq_sum_outerProd {Ω : Type*} {M r : ℕ} {N : Fin M → ℕ}
    (θ : (p : Fin M) → (Fin (N p) × Fin r) → Ω → ℝ) (ω : Ω) :
    (fun i : TensorIndex N ↦ cpRate θ i ω) =
      ∑ k : Fin r, Matrix.outerProd (fun p m ↦ θ p (m, k) ω) := by
  ext i; rw [cpRate_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ (Matrix.outerProd_apply (fun p m ↦ θ p (m, k) ω) i).symm

/-- For `0 < M`, every realization of `cpRate` is a CP decomposition of length `r`. -/
theorem isCPDecomp_cpRate {Ω : Type*} {M r : ℕ} {N : Fin M → ℕ} (hM : 0 < M)
    (θ : (p : Fin M) → (Fin (N p) × Fin r) → Ω → ℝ) (ω : Ω) :
    Matrix.IsCPDecomp (fun i : TensorIndex N ↦ cpRate θ i ω) r :=
  (Matrix.isCPDecomp_iff_unweighted hM).mpr ⟨fun k p m ↦ θ p (m, k) ω, cpRate_eq_sum_outerProd θ ω⟩

/-- Independent factor prior specialization for the PARAFAC/CP model. -/
abbrev IsCPPrior {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M r : ℕ} {N : Fin M → ℕ} (θ : (p : Fin M) → (Fin (N p) × Fin r) → Ω → ℝ)
    (μ σSq : Fin M → ℝ) : Prop :=
  IsFactorPrior P (fun p ↦ Fin (N p) × Fin r) θ μ σSq

/-- Measurability of every entry of `cpRate`. -/
theorem measurable_cpRate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M r : ℕ} {N : Fin M → ℕ} {θ : (p : Fin M) → (Fin (N p) × Fin r) → Ω → ℝ} {μ σSq : Fin M → ℝ}
    (hθ : IsCPPrior P θ μ σSq) (i : TensorIndex N) : Measurable (cpRate θ i) := by
  rw [show cpRate θ i = rateOfFactors θ (cpIdxMap N) i from funext (cpRate_eq_rateOfFactors θ i)]
  exact measurable_rateOfFactors hθ (cpIdxMap N) i

/-- Square-integrability (`MemLp 2`) of every entry of `cpRate`. -/
theorem memLp_cpRate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M r : ℕ} {N : Fin M → ℕ} {θ : (p : Fin M) → (Fin (N p) × Fin r) → Ω → ℝ} {μ σSq : Fin M → ℝ}
    (hθ : IsCPPrior P θ μ σSq) (i : TensorIndex N) : MemLp (cpRate θ i) 2 P := by
  rw [show cpRate θ i = rateOfFactors θ (cpIdxMap N) i from funext (cpRate_eq_rateOfFactors θ i)]
  exact memLp_rateOfFactors hθ (cpIdxMap N) i

end CPModel

/-! ### 2. CP Moments & Pure Interaction Terms -/

section CPMoments

/-- Marginal mean of any entry of the PARAFAC/CP rate tensor: `E[η_i] = r * ∏ p, μ p`. -/
theorem cp_rateMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M r : ℕ} {N : Fin M → ℕ} {θ : (p : Fin M) → (Fin (N p) × Fin r) → Ω → ℝ} {μ σSq : Fin M → ℝ}
    (hθ : IsCPPrior P θ μ σSq) (i : TensorIndex N) :
    ∫ ω, cpRate θ i ω ∂P = (r : ℝ) * ∏ p : Fin M, μ p := by
  simp_rw [cpRate_eq_rateOfFactors]
  simpa [Fintype.card_fin] using general_rateMean hθ (cpIdxMap N) i

/-- Exact covariance formula for any two PARAFAC/CP rate entries `η_i` and `η_j`. -/
theorem cp_rateCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M r : ℕ} {N : Fin M → ℕ} {θ : (p : Fin M) → (Fin (N p) × Fin r) → Ω → ℝ} {μ σSq : Fin M → ℝ}
    (hθ : IsCPPrior P θ μ σSq) (i j : TensorIndex N) :
    cov[cpRate θ i, cpRate θ j; P] =
      ∑ T ∈ (sharedModes i j).powerset.filter Finset.Nonempty,
        (r : ℝ) * (∏ p ∈ T, σSq p) * (∏ p ∈ Finset.univ \ T, μ p ^ 2) := by
  have hi : cpRate θ i = rateOfFactors θ (cpIdxMap N) i := funext (cpRate_eq_rateOfFactors θ i)
  have hj : cpRate θ j = rateOfFactors θ (cpIdxMap N) j := funext (cpRate_eq_rateOfFactors θ j)
  rw [hi, hj, general_rateCov_eq_sum_nonempty hθ (cpIdxMap N) i j]
  have hsub : (sharedModes i j).powerset.filter Finset.Nonempty ⊆
      (Finset.univ : Finset (Fin M)).powerset.filter Finset.Nonempty := fun T hT ↦ by
    rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
    exact ⟨hT.1.trans (Finset.subset_univ _), hT.2⟩
  refine Eq.trans (Finset.sum_subset hsub ?_).symm (Finset.sum_congr rfl ?_)
  · intro T hT_univ hT_not
    rw [Finset.mem_filter, Finset.mem_powerset] at hT_univ
    rcases Finset.not_subset.mp (fun h ↦
      hT_not (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, hT_univ.2⟩)) with ⟨p₀, hp₀T, hp₀⟩
    have hne_ij : i p₀ ≠ j p₀ := by simpa [mem_sharedModes_iff] using hp₀
    rw [mul_eq_zero, mul_eq_zero]; left; left
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun k' _ ↦ ?_
    split_ifs with h
    · exact False.elim (hne_ij (congrArg Prod.fst (h p₀ hp₀T)))
    · rfl
  · intro T hT_shared
    rw [Finset.mem_filter, Finset.mem_powerset] at hT_shared
    rcases hT_shared with ⟨hT_sub, ⟨p₀, hp₀T⟩⟩
    have hiff : ∀ k k' : Fin r, (∀ p ∈ T, cpIdxMap N p i k = cpIdxMap N p j k') ↔ k = k' :=
      fun k k' ↦ ⟨fun h ↦ congrArg Prod.snd (h p₀ hp₀T), fun hk p hp ↦ by
        simp [cpIdxMap_apply, (mem_sharedModes_iff i j p).mp (hT_sub hp), hk]⟩
    simp_rw [hiff]; simp

/-- Congruence of `pureTerm C S` when two covariance functions agree on all subsets `T ⊆ S`. -/
theorem pureTerm_congr {α : Type*} {C₁ C₂ : Finset α → ℝ} {S : Finset α}
    (h : ∀ T ⊆ S, C₁ T = C₂ T) : pureTerm C₁ S = pureTerm C₂ S := by
  rw [pureTerm_def, pureTerm_def]
  exact Finset.sum_congr rfl fun T hT ↦ by rw [h T (Finset.mem_powerset.mp hT)]

/-- General pure interaction term for any nonempty mode set `S` from CP rate covariances. -/
theorem cp_ratePureTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M r : ℕ} {N : Fin M → ℕ} (hN : ∀ m, 2 ≤ N m)
    {θ : (p : Fin M) → (Fin (N p) × Fin r) → Ω → ℝ} {μ σSq : Fin M → ℝ}
    (hθ : IsCPPrior P θ μ σSq) {S : Finset (Fin M)} (hS : S.Nonempty) (C_rate : Finset (Fin M) → ℝ)
    (hC : ∀ T ⊆ S, ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_rate T = cov[cpRate θ i, cpRate θ j; P]) :
    pureTerm C_rate S = (r : ℝ) * (∏ p ∈ S, σSq p) * (∏ p ∈ Finset.univ \ S, μ p ^ 2) := by
  let C_can : Finset (Fin M) → ℝ := fun T ↦ ∑ U ∈ T.powerset.filter Finset.Nonempty,
    (r : ℝ) * (∏ p ∈ U, σSq p) * (∏ p ∈ Finset.univ \ U, μ p ^ 2)
  have hcongr : pureTerm C_rate S = pureTerm C_can S := pureTerm_congr fun T hTS ↦ by
    rcases exists_pair_sharedModes hN T with ⟨i, j, hij⟩
    rw [hC T hTS i j hij, cp_rateCov hθ i j, (isExactSharing_def T i j).mp hij]
  rw [hcongr]; exact pureTerm_of_eq_sum_nonempty (fun _ ↦ rfl) hS

private lemma ssubset_univ_of_card_lt {M : ℕ} {S : Finset (Fin M)} (h : S.card < M) :
    S ⊂ Finset.univ :=
  Finset.ssubset_univ_iff.mpr fun heq ↦ by have hc := congrArg Finset.card heq; simp at hc; omega

section CPObsMoments

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {M r : ℕ} {N : Fin M → ℕ}
  {θ : (p : Fin M) → (Fin (N p) × Fin r) → Ω → ℝ} {μ σSq : Fin M → ℝ}
  {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
  (hθ : IsCPPrior P θ μ σSq) (hY : IsCondObsTensor P (cpRate θ) Y φ)
include hθ hY

/-- Squared marginal observation mean (Lemma `lem:CP-monomials`). -/
theorem cp_obsMean_sq (i : TensorIndex N) :
    (∫ ω, Y i ω ∂P) ^ 2 = (r : ℝ) ^ 2 * ∏ p : Fin M, μ p ^ 2 := by
  rw [hY.obsMean_eq_rateMean i, cp_rateMean hθ i, mul_pow, Finset.prod_pow]

/-- Pure interaction term for any nonempty proper subset `S ⊂ Finset.univ` from off-diagonal
observable covariances (`S ⊂ Finset.univ` avoids diagonal `i = j`). -/
theorem cp_obsPureTerm (hN : ∀ m, 2 ≤ N m) {S : Finset (Fin M)} (hS_ne : S.Nonempty)
    (hS_sub : S ⊂ Finset.univ) (C_obs : Finset (Fin M) → ℝ)
    (hC : ∀ T ⊆ S, ∀ i j : TensorIndex N, IsExactSharing T i j → C_obs T = cov[Y i, Y j; P]) :
    pureTerm C_obs S = (r : ℝ) * (∏ p ∈ S, σSq p) * (∏ p ∈ Finset.univ \ S, μ p ^ 2) := by
  refine cp_ratePureTerm hN hθ hS_ne C_obs fun T hTS i j hij ↦ ?_
  have hij_ne := ne_of_sharedModes_ssubset (lt_of_le_of_lt hTS hS_sub)
    ((isExactSharing_def T i j).mp hij)
  rw [hC T hTS i j hij, hY.obsCov_eq_rateCov hij_ne]

/-- Singleton observable pure interaction term (Lemma `lem:CP-monomials`). -/
theorem cp_obsPureTerm_singleton (hM : 2 ≤ M) (hN : ∀ m, 2 ≤ N m) (p : Fin M)
    (C_obs : Finset (Fin M) → ℝ) (hC : ∀ T ⊆ ({p} : Finset (Fin M)),
      ∀ i j : TensorIndex N, IsExactSharing T i j → C_obs T = cov[Y i, Y j; P]) :
    pureTerm C_obs {p} = (r : ℝ) * σSq p * ∏ k ∈ Finset.univ \ {p}, μ k ^ 2 := by
  simpa using cp_obsPureTerm hθ hY hN (Finset.singleton_nonempty p)
    (ssubset_univ_of_card_lt (by simp; omega)) C_obs hC

/-- Pairwise observable pure interaction term (Lemma `lem:CP-monomials`). -/
theorem cp_obsPureTerm_pair (hM : 3 ≤ M) (hN : ∀ m, 2 ≤ N m) {p q : Fin M} (hpq : p ≠ q)
    (C_obs : Finset (Fin M) → ℝ) (hC : ∀ T ⊆ ({p, q} : Finset (Fin M)),
      ∀ i j : TensorIndex N, IsExactSharing T i j → C_obs T = cov[Y i, Y j; P]) :
    pureTerm C_obs {p, q} = (r : ℝ) * σSq p * σSq q * ∏ k ∈ Finset.univ \ {p, q}, μ k ^ 2 := by
  simpa [Finset.prod_pair hpq, mul_assoc] using cp_obsPureTerm hθ hY hN
    (Finset.insert_nonempty p {q}) (ssubset_univ_of_card_lt (by rw [Finset.card_pair hpq]; omega))
    C_obs hC

/-- Observable covariance vanishes when two multi-indices share no modes (`M ≥ 1`). -/
theorem cp_obsCov_empty_eq_zero (hM : 1 ≤ M) {i j : TensorIndex N}
    (hij : IsExactSharing ∅ i j) : cov[Y i, Y j; P] = 0 := by
  have hsm : sharedModes i j = ∅ := (isExactSharing_def ∅ i j).mp hij
  rw [hY.obsCov_eq_rateCov (ne_of_sharedModes_ssubset
    (ssubset_univ_of_card_lt (by simp; omega)) hsm), cp_rateCov hθ i j, hsm,
    Finset.powerset_empty, Finset.filter_singleton]
  simp

/-- Appendix B.1 singleton pure term: `v_{\{p\}} = C_{\{p\}}` since `C_{\emptyset} = 0`. -/
theorem cp_obsPureTerm_singleton_eq_cov (hM : 2 ≤ M) (hN : ∀ m, 2 ≤ N m) (p : Fin M)
    (C_obs : Finset (Fin M) → ℝ) (hC : ∀ T ⊆ ({p} : Finset (Fin M)),
      ∀ i j : TensorIndex N, IsExactSharing T i j → C_obs T = cov[Y i, Y j; P]) :
    pureTerm C_obs {p} = C_obs {p} := by
  rcases exists_pair_sharedModes hN ∅ with ⟨i, j, hij⟩
  rw [pureTerm_singleton, hC ∅ (Finset.empty_subset _) i j hij,
    cp_obsCov_empty_eq_zero hθ hY (by omega) hij, sub_zero]

/-- Appendix B.1 pairwise pure term: `v_{\{p, q\}} = C_{\{p, q\}} - C_{\{p\}} - C_{\{q\}}`. -/
theorem cp_obsPureTerm_pair_eq_cov_sub (hM : 3 ≤ M) (hN : ∀ m, 2 ≤ N m) {p q : Fin M}
    (hpq : p ≠ q) (C_obs : Finset (Fin M) → ℝ) (hC : ∀ T ⊆ ({p, q} : Finset (Fin M)),
      ∀ i j : TensorIndex N, IsExactSharing T i j → C_obs T = cov[Y i, Y j; P]) :
    pureTerm C_obs {p, q} = C_obs {p, q} - C_obs {p} - C_obs {q} := by
  rcases exists_pair_sharedModes hN ∅ with ⟨i, j, hij⟩
  rw [pureTerm_pair C_obs hpq, hC ∅ (Finset.empty_subset _) i j hij,
    cp_obsCov_empty_eq_zero hθ hY (by omega) hij, add_zero]

end CPObsMoments

end CPMoments

/-! ### 3. Closed-Form Estimator, Log-Linear System, and Known-Prior Estimator -/

section Identifiability

/-- Closed-form PARAFAC/CP rank estimator (Equation `eq:parafac:closed`):
`r = v_{p,q} * (E[Y])^2 / (v_{p} * v_{q})`. -/
noncomputable def cpEstimator (eY v_p v_q v_pq : ℝ) : ℝ := v_pq * eY ^ 2 / (v_p * v_q)
theorem cpEstimator_def :
    cpEstimator = fun eY v_p v_q v_pq ↦ v_pq * eY ^ 2 / (v_p * v_q) := by rfl
@[simp, grind =]
theorem cpEstimator_apply (eY v_p v_q v_pq : ℝ) :
    cpEstimator eY v_p v_q v_pq = v_pq * eY ^ 2 / (v_p * v_q) := by rfl

private lemma prod_sdiff_singleton_sq {M : ℕ} (μ : Fin M → ℝ) {p q : Fin M} (hpq : p ≠ q) :
    ∏ k ∈ Finset.univ \ {p}, μ k ^ 2 = μ q ^ 2 * ∏ k ∈ Finset.univ \ {p, q}, μ k ^ 2 := by
  have hset : Finset.univ \ {p} = insert q (Finset.univ \ {p, q}) := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, Finset.mem_insert,
      true_and]
    refine ⟨fun hkp ↦ ?_, fun hk ↦ hk.elim (fun h ↦ h ▸ hpq.symm) fun h hkp ↦ h (Or.inl hkp)⟩
    by_cases hkq : k = q
    · exact Or.inl hkq
    · exact Or.inr (by simp [hkp, hkq])
  rw [hset, Finset.prod_insert (by simp)]

private lemma prod_univ_sq_split {M : ℕ} (μ : Fin M → ℝ) {p q : Fin M} (hpq : p ≠ q) :
    ∏ k : Fin M, μ k ^ 2 = μ p ^ 2 * μ q ^ 2 * ∏ k ∈ Finset.univ \ {p, q}, μ k ^ 2 := by
  have hset : (Finset.univ : Finset (Fin M)) = insert p (Finset.univ \ {p}) := by ext k; simp
  conv_lhs => rw [hset, Finset.prod_insert (by simp), prod_sdiff_singleton_sq μ hpq]
  rw [mul_assoc]

/-- Integer-valued `4 × (1 + (M + 2))` design matrix for the PARAFAC/CP log-linear system. -/
def cpDesignMatrix (M : ℕ) (p q : Fin M) : Matrix (Fin 4) (Fin 1 ⊕ Fin (M + 2)) ℝ :=
  Matrix.of fun row ↦ Sum.elim (fun _ ↦ ![2, 1, 1, 1] row) <| Fin.addCases
    (fun m ↦ ![1, if m = p then 0 else 1, if m = q then 0 else 1,
      if m = p ∨ m = q then 0 else 1] row) (fun j ↦ ![![0, 1, 0, 1], ![0, 0, 1, 1]] j row)
theorem cpDesignMatrix_def (M : ℕ) (p q : Fin M) :
    cpDesignMatrix M p q = Matrix.of fun row ↦ Sum.elim (fun _ ↦ ![2, 1, 1, 1] row) <|
      Fin.addCases (fun m ↦ ![1, if m = p then 0 else 1, if m = q then 0 else 1,
        if m = p ∨ m = q then 0 else 1] row)
        (fun j ↦ ![![0, 1, 0, 1], ![0, 0, 1, 1]] j row) := by rfl
@[simp, grind =]
theorem cpDesignMatrix_apply (M : ℕ) (p q : Fin M) (row : Fin 4) (col : Fin 1 ⊕ Fin (M + 2)) :
    cpDesignMatrix M p q row col = (Sum.elim (fun _ ↦ ![2, 1, 1, 1] row) <| Fin.addCases
      (fun m ↦ ![1, if m = p then 0 else 1, if m = q then 0 else 1,
        if m = p ∨ m = q then 0 else 1] row)
      (fun j ↦ ![![0, 1, 0, 1], ![0, 0, 1, 1]] j row)) col := by rfl

/-- Nuisance log-moment vector `(log(μ_0^2), ..., log(μ_{M-1}^2), log(σ_p^2), log(σ_q^2))`. -/
noncomputable def cpLogNuisance {M : ℕ} (p q : Fin M) (μ σSq : Fin M → ℝ) : Fin (M + 2) → ℝ :=
  Fin.addCases (fun m ↦ Real.log (μ m ^ 2)) ![Real.log (σSq p), Real.log (σSq q)]
theorem cpLogNuisance_def {M : ℕ} (p q : Fin M) (μ σSq : Fin M → ℝ) :
    cpLogNuisance p q μ σSq =
      Fin.addCases (fun m ↦ Real.log (μ m ^ 2)) ![Real.log (σSq p), Real.log (σSq q)] := by rfl
@[simp, grind =]
theorem cpLogNuisance_apply {M : ℕ} (p q : Fin M) (μ σSq : Fin M → ℝ) (k : Fin (M + 2)) :
    cpLogNuisance p q μ σSq k =
      Fin.addCases (fun m ↦ Real.log (μ m ^ 2)) ![Real.log (σSq p), Real.log (σSq q)] k := by rfl

/-- Observable log-moment right-hand side vector for the PARAFAC/CP log-linear system. -/
noncomputable def cpLogRhs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {M : ℕ} {N : Fin M → ℕ}
    (Y : TensorIndex N → Ω → ℝ) (i₀ : TensorIndex N) (C_obs : Finset (Fin M) → ℝ)
    (p q : Fin M) : Fin 4 → ℝ :=
  ![Real.log ((∫ ω, Y i₀ ω ∂P) ^ 2), Real.log (pureTerm C_obs {p}),
    Real.log (pureTerm C_obs {q}), Real.log (pureTerm C_obs {p, q})]
theorem cpLogRhs_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {M : ℕ} {N : Fin M → ℕ}
    (Y : TensorIndex N → Ω → ℝ) (i₀ : TensorIndex N) (C_obs : Finset (Fin M) → ℝ)
    (p q : Fin M) :
    cpLogRhs P Y i₀ C_obs p q =
      ![Real.log ((∫ ω, Y i₀ ω ∂P) ^ 2), Real.log (pureTerm C_obs {p}),
        Real.log (pureTerm C_obs {q}), Real.log (pureTerm C_obs {p, q})] := by rfl
@[simp, grind =]
theorem cpLogRhs_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {M : ℕ} {N : Fin M → ℕ}
    (Y : TensorIndex N → Ω → ℝ) (i₀ : TensorIndex N) (C_obs : Finset (Fin M) → ℝ) (p q : Fin M)
    (row : Fin 4) :
    cpLogRhs P Y i₀ C_obs p q row =
      ![Real.log ((∫ ω, Y i₀ ω ∂P) ^ 2), Real.log (pureTerm C_obs {p}),
        Real.log (pureTerm C_obs {q}), Real.log (pureTerm C_obs {p, q})] row := by rfl

private lemma sum_ite_sdiff {M : ℕ} (S : Finset (Fin M)) (g : Fin M → ℝ) :
    ∑ j : Fin M, (if j ∈ S then (0 : ℝ) else 1) * g j = ∑ j ∈ Finset.univ \ S, g j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ∈ S)]
  have h1 : (∑ j ∈ Finset.univ.filter (fun j ↦ j ∈ S),
      (if j ∈ S then (0 : ℝ) else 1) * g j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  have hfilt : Finset.univ.filter (fun j : Fin M ↦ j ∉ S) = Finset.univ \ S := by ext j; simp
  rw [h1, zero_add, hfilt]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]

private lemma log_cp_pure {M : ℕ} {r : ℕ} (hr : (r : ℝ) ≠ 0) {a : ℝ} (ha : a ≠ 0)
    {μ : Fin M → ℝ} (hμ : ∀ k, μ k ^ 2 ≠ 0) (S : Finset (Fin M)) :
    Real.log ((r : ℝ) * a * ∏ k ∈ Finset.univ \ S, μ k ^ 2) =
      Real.log (r : ℝ) + Real.log a + ∑ k ∈ Finset.univ \ S, Real.log (μ k ^ 2) := by
  rw [Real.log_mul (mul_ne_zero hr ha) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hμ k),
    Real.log_mul hr ha, Real.log_prod (fun k _ ↦ hμ k)]

/-- Row elimination matrix `![![1, -1, -1, 1]]` eliminating all nuisance parameters from
`cpLogLinearSystem` (matching `[2, -1, -1, 1]` when row 0 uses `log |E[Y]|`). -/
def cpElimMatrix : Matrix (Fin 1) (Fin 4) ℝ := ![![1, -1, -1, 1]]
theorem cpElimMatrix_def : cpElimMatrix = ![![1, -1, -1, 1]] := by rfl
@[simp, grind =]
theorem cpElimMatrix_apply (i : Fin 1) (j : Fin 4) :
    cpElimMatrix i j = ![![1, -1, -1, 1]] i j := by rfl

section CPIdent

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {M : ℕ} (hM : 3 ≤ M) {N : Fin M → ℕ} (hN : ∀ m, 2 ≤ N m)
  {r : ℕ} (hr : 0 < r) {θ : (p : Fin M) → (Fin (N p) × Fin r) → Ω → ℝ} {μ σSq : Fin M → ℝ}
  {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ} (hθ : IsCPPrior P θ μ σSq)
  (hY : IsCondObsTensor P (cpRate θ) Y φ) {p q : Fin M} (hpq : p ≠ q) (hμ : ∀ k, μ k ≠ 0)
  (hσp : σSq p ≠ 0) (hσq : σSq q ≠ 0) (i₀ : TensorIndex N) (C_obs : Finset (Fin M) → ℝ)
  (hC : ∀ T ⊆ ({p, q} : Finset (Fin M)), ∀ i j : TensorIndex N, IsExactSharing T i j →
    C_obs T = cov[Y i, Y j; P])
include hM hN hr hθ hY hpq hμ hσp hσq i₀ C_obs hC

/-- **Closed-Form Rank Identifiability for PARAFAC/CP** (Equation `eq:parafac:closed`). -/
theorem cp_closed_form_identifiability :
    (r : ℝ) = pureTerm C_obs {p, q} * (∫ ω, Y i₀ ω ∂P) ^ 2 /
      (pureTerm C_obs {p} * pureTerm C_obs {q}) := by
  have hCp : ∀ T ⊆ ({p} : Finset (Fin M)), ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_obs T = cov[Y i, Y j; P] :=
    fun T hT ↦ hC T (hT.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self p {q})))
  have hCq : ∀ T ⊆ ({q} : Finset (Fin M)), ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_obs T = cov[Y i, Y j; P] :=
    fun T hT ↦ hC T (hT.trans (Finset.singleton_subset_iff.mpr (by simp)))
  have hm2 : 2 ≤ M := by omega
  rw [cp_obsMean_sq hθ hY i₀, cp_obsPureTerm_pair hθ hY hM hN hpq C_obs hC,
    cp_obsPureTerm_singleton hθ hY hm2 hN p C_obs hCp,
    cp_obsPureTerm_singleton hθ hY hm2 hN q C_obs hCq,
    prod_univ_sq_split μ hpq, prod_sdiff_singleton_sq μ hpq]
  have hq_split : ∏ k ∈ Finset.univ \ {q}, μ k ^ 2 =
      μ p ^ 2 * ∏ k ∈ Finset.univ \ {p, q}, μ k ^ 2 := by
    rw [Finset.pair_comm p q]; exact prod_sdiff_singleton_sq μ hpq.symm
  rw [hq_split]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hμp : μ p ≠ 0 := hμ p; have hμq : μ q ≠ 0 := hμ q
  have hrest : (∏ k ∈ Finset.univ \ {p, q}, μ k ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero 2 (hμ k)
  field_simp

/-- Corollary expressing `cp_closed_form_identifiability` via `cpEstimator`. -/
theorem cpEstimator_eq_rank :
    cpEstimator (∫ ω, Y i₀ ω ∂P) (pureTerm C_obs {p}) (pureTerm C_obs {q})
      (pureTerm C_obs {p, q}) = (r : ℝ) := by
  rw [cpEstimator_apply]
  exact (cp_closed_form_identifiability hM hN hr hθ hY hpq hμ hσp hσq i₀ C_obs hC).symm

/-- Explicit `LogLinearSystem 4 1 (M + 2)` for the PARAFAC/CP model. -/
noncomputable def cpLogLinearSystem : LogLinearSystem 4 1 (M + 2) where
  A := cpDesignMatrix M p q
  logRanks := fun _ ↦ Real.log (r : ℝ)
  logNuisance := cpLogNuisance p q μ σSq
  rhs := cpLogRhs P Y i₀ C_obs p q
  eq_rhs := by
    have hCp : ∀ T ⊆ ({p} : Finset (Fin M)), ∀ i j : TensorIndex N, IsExactSharing T i j →
        C_obs T = cov[Y i, Y j; P] :=
      fun T hT ↦ hC T (hT.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self p {q})))
    have hCq : ∀ T ⊆ ({q} : Finset (Fin M)), ∀ i j : TensorIndex N, IsExactSharing T i j →
        C_obs T = cov[Y i, Y j; P] :=
      fun T hT ↦ hC T (hT.trans (Finset.singleton_subset_iff.mpr (by simp)))
    have hm2 : 2 ≤ M := by omega
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have hμsq : ∀ k, μ k ^ 2 ≠ 0 := fun k ↦ pow_ne_zero 2 (hμ k)
    ext row
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_add,
      Fin.sum_univ_two]
    simp only [Sum.elim_inl, Sum.elim_inr, cpDesignMatrix_apply, cpLogNuisance_apply,
      cpLogRhs_apply, Fin.addCases_left, Fin.addCases_right]
    rcases (by fin_cases row <;> simp : row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3) with
      rfl | rfl | rfl | rfl
    · simp only [Matrix.cons_val_zero, one_mul, zero_mul]
      rw [cp_obsMean_sq hθ hY i₀, Real.log_mul (pow_ne_zero 2 hr0)
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hμsq k), Real.log_pow,
        Real.log_prod (fun k _ ↦ hμsq k)]; simp
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, zero_mul, add_zero]
      have hs := sum_ite_sdiff ({p} : Finset (Fin M)) (fun j ↦ Real.log (μ j ^ 2))
      simp only [Finset.mem_singleton] at hs
      rw [hs, cp_obsPureTerm_singleton hθ hY hm2 hN p C_obs hCp, log_cp_pure hr0 hσp hμsq]; ring
    · simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
        Matrix.tail_cons, one_mul, zero_mul, zero_add]
      have hs := sum_ite_sdiff ({q} : Finset (Fin M)) (fun j ↦ Real.log (μ j ^ 2))
      simp only [Finset.mem_singleton] at hs
      rw [hs, cp_obsPureTerm_singleton hθ hY hm2 hN q C_obs hCq, log_cp_pure hr0 hσq hμsq]; ring
    · simp only [Matrix.cons_val_three, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
        Matrix.tail_cons, one_mul]
      have hs := sum_ite_sdiff ({p, q} : Finset (Fin M)) (fun j ↦ Real.log (μ j ^ 2))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rw [hs, cp_obsPureTerm_pair hθ hY hM hN hpq C_obs hC, mul_assoc (r : ℝ),
        log_cp_pure hr0 (mul_ne_zero hσp hσq) hμsq, Real.log_mul hσp hσq]; ring

@[simp] theorem cpLogLinearSystem_A :
    (cpLogLinearSystem hM hN hr hθ hY hpq hμ hσp hσq i₀ C_obs hC).A = cpDesignMatrix M p q := by
  rfl
@[simp] theorem cpLogLinearSystem_logRanks :
    (cpLogLinearSystem hM hN hr hθ hY hpq hμ hσp hσq i₀ C_obs hC).logRanks =
      fun _ ↦ Real.log (r : ℝ) := by rfl

/-- Reduced rank-only log-linear system for PARAFAC/CP. -/
noncomputable def cpReducedLogLinearSystem :
    ReducedLogLinearSystem (cpLogLinearSystem hM hN hr hθ hY hpq hμ hσp hσq i₀ C_obs hC) 1 where
  elim := cpElimMatrix
  elim_nuisance := by
    intro i k; fin_cases i
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [cpLogLinearSystem_A, cpElimMatrix_apply, cpDesignMatrix_apply, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one]
    rcases Nat.lt_or_ge k.1 M with hlt | hge
    · obtain ⟨m, rfl⟩ : ∃ m : Fin M, k = Fin.castAdd 2 m := ⟨⟨k.1, hlt⟩, Fin.ext rfl⟩
      simp only [Fin.addCases_left]
      by_cases hmp : m = p
      · simp [hmp, hpq]
      · by_cases hmq : m = q <;> simp [hmp, hmq, hpq.symm]
    · by_cases hkM : k.1 = M
      · obtain rfl : k = Fin.natAdd M 0 := Fin.ext (by simp [hkM]); simp
      · obtain rfl : k = Fin.natAdd M 1 := Fin.ext (by simp; omega); simp

@[simp] theorem cpReducedLogLinearSystem_elim :
    (cpReducedLogLinearSystem hM hN hr hθ hY hpq hμ hσp hσq i₀ C_obs hC).elim = cpElimMatrix := by
  rfl

/-- The reduced PARAFAC/CP log-rank matrix is `!![1]`. -/
theorem cpReducedMatrix_eq_one :
    (cpReducedLogLinearSystem hM hN hr hθ hY hpq hμ hσp hσq i₀ C_obs hC).reducedMatrix =
      !![1] := by
  ext i j; fin_cases i; fin_cases j
  rw [ReducedLogLinearSystem.reducedMatrix_apply, Matrix.mul_apply, Fin.sum_univ_four]
  simp; norm_num

/-- The reduced PARAFAC/CP log-rank matrix has injective `mulVec`. -/
theorem cpReducedMatrix_injective :
    Function.Injective (cpReducedLogLinearSystem
      hM hN hr hθ hY hpq hμ hσp hσq i₀ C_obs hC).reducedMatrix.mulVec := by
  rw [cpReducedMatrix_eq_one]; intro x y hxy; ext i; fin_cases i
  simpa [Matrix.mulVec, dotProduct] using congrFun hxy 0

/-- Uniqueness of the PARAFAC/CP rank from the reduced log-linear system via Proposition
`prop:identifiability` (`identifiable_of_reduced_injective`). -/
theorem cp_log_rank_unique {x_r' : Fin 1 → ℝ} {x_nuis' : Fin (M + 2) → ℝ}
    (hsol : (cpLogLinearSystem hM hN hr hθ hY hpq hμ hσp hσq i₀ C_obs hC).A *ᵥ
        Sum.elim x_r' x_nuis' =
      (cpLogLinearSystem hM hN hr hθ hY hpq hμ hσp hσq i₀ C_obs hC).rhs) :
    x_r' 0 = Real.log (r : ℝ) ∧ Real.exp (x_r' 0) = (r : ℝ) := by
  have hid := identifiable_of_reduced_injective
    (cpReducedLogLinearSystem hM hN hr hθ hY hpq hμ hσp hσq i₀ C_obs hC)
    (cpReducedMatrix_injective hM hN hr hθ hY hpq hμ hσp hσq i₀ C_obs hC) hsol
  refine ⟨congrFun hid.1 0, ?_⟩
  rw [hid.2 0]; exact Real.exp_log (Nat.cast_pos.mpr hr)

end CPIdent

/-- Known-prior PARAFAC/CP rank estimator:
`R̂_S = v_S / (∏_{k ∈ S} σ_k^2 * ∏_{k ∉ S} μ_k^2)`. -/
noncomputable def cpKnownPriorEstimator {M : ℕ} (v_S : ℝ) (σSq μ : Fin M → ℝ)
    (S : Finset (Fin M)) : ℝ :=
  v_S / ((∏ p ∈ S, σSq p) * ∏ p ∈ Finset.univ \ S, μ p ^ 2)
theorem cpKnownPriorEstimator_def {M : ℕ} :
    cpKnownPriorEstimator (M := M) = fun v_S σSq μ S ↦
      v_S / ((∏ p ∈ S, σSq p) * ∏ p ∈ Finset.univ \ S, μ p ^ 2) := by rfl
@[simp, grind =]
theorem cpKnownPriorEstimator_apply {M : ℕ} (v_S : ℝ) (σSq μ : Fin M → ℝ) (S : Finset (Fin M)) :
    cpKnownPriorEstimator v_S σSq μ S =
      v_S / ((∏ p ∈ S, σSq p) * ∏ p ∈ Finset.univ \ S, μ p ^ 2) := by rfl

/-- Exact rank recovery for the known-prior PARAFAC/CP estimator on any nonempty proper mode
subset `S ⊂ Finset.univ`. -/
theorem cpKnownPriorEstimator_obs_eq_rank {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M r : ℕ} {N : Fin M → ℕ} (hN : ∀ m, 2 ≤ N m)
    {θ : (p : Fin M) → (Fin (N p) × Fin r) → Ω → ℝ} {μ σSq : Fin M → ℝ}
    {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ} (hθ : IsCPPrior P θ μ σSq)
    (hY : IsCondObsTensor P (cpRate θ) Y φ) {S : Finset (Fin M)} (hS_ne : S.Nonempty)
    (hS_sub : S ⊂ Finset.univ) (hσ : ∀ p ∈ S, σSq p ≠ 0) (hμ : ∀ p ∈ Finset.univ \ S, μ p ≠ 0)
    (C_obs : Finset (Fin M) → ℝ)
    (hC : ∀ T ⊆ S, ∀ i j : TensorIndex N, IsExactSharing T i j → C_obs T = cov[Y i, Y j; P]) :
    cpKnownPriorEstimator (pureTerm C_obs S) σSq μ S = (r : ℝ) := by
  rw [cpKnownPriorEstimator_apply, cp_obsPureTerm hθ hY hN hS_ne hS_sub C_obs hC]
  have hden1 : (∏ p ∈ S, σSq p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hσ
  have hden2 : (∏ p ∈ Finset.univ \ S, μ p ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero 2 (hμ p hp)
  field_simp

end Identifiability

/-! ### 4. Joint Non-Vacuity Witness on a Standard Borel Space -/

section NonVacuityWitness

private noncomputable def boolCoin : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count
private local instance instIsProbBoolCoin : IsProbabilityMeasure boolCoin := ⟨by
  rw [boolCoin, smul_apply, smul_eq_mul, Measure.count_univ]
  norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
private lemma integral_boolCoin (f : Bool → ℝ) : ∫ b, f b ∂boolCoin = (f false + f true) / 2 := by
  rw [boolCoin, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    integral_fintype (μ := Measure.count) (Integrable.of_finite (f := f))]
  simp [smul_eq_mul]; ring

private abbrev WIdx : Type := Fin 3 × Fin 2 × Fin 2
private abbrev WTensorIdx : Type := TensorIndex (fun _ : Fin 3 ↦ 2)
private abbrev WOmega1 : Type := WIdx → Bool
private abbrev WOmega2 : Type := WTensorIdx → Bool
private abbrev WOmega : Type := WOmega1 × WOmega2
private noncomputable def wP1 : Measure WOmega1 := Measure.pi fun _ ↦ boolCoin
private noncomputable def wP2 : Measure WOmega2 := Measure.pi fun _ ↦ boolCoin
private noncomputable def wP : Measure WOmega := wP1.prod wP2
private local instance instIsProbWP1 : IsProbabilityMeasure wP1 :=
  @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦ instIsProbBoolCoin
private local instance instIsProbWP2 : IsProbabilityMeasure wP2 :=
  @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦ instIsProbBoolCoin
private local instance instIsProbWP : IsProbabilityMeasure wP :=
  @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ instIsProbWP1 instIsProbWP2

private noncomputable def wTheta (p : Fin 3) (a : Fin 2 × Fin 2) (ω : WOmega) : ℝ :=
  cond (ω.1 (p, a)) 2 1
private noncomputable def wEta0 (i : WTensorIdx) (ω₁ : WOmega1) : ℝ :=
  ∑ k : Fin 2, ∏ p : Fin 3, cond (ω₁ (p, (i p, k))) (2 : ℝ) 1
private noncomputable def wNoise (b : Bool) : ℝ := cond b (1 / 2 : ℝ) (-(1 / 2 : ℝ))
private noncomputable def wY (i : WTensorIdx) (ω : WOmega) : ℝ := cpRate wTheta i ω + wNoise (ω.2 i)

private lemma integral_wP_fst_eval (f : Bool → ℝ) (idx : WIdx) :
    ∫ ω : WOmega, f (ω.1 idx) ∂wP = (f false + f true) / 2 := by
  rw [wP, integral_prod _ Integrable.of_finite]
  have h1 : (fun ω₁ : WOmega1 ↦ ∫ _ : WOmega2, f (ω₁ idx) ∂wP2) = fun ω₁ ↦ f (ω₁ idx) := by
    ext ω₁; rw [integral_const]; simp
  rw [h1, wP1, integral_comp_eval (μ := fun _ : WIdx ↦ boolCoin)
    Measurable.of_discrete.aestronglyMeasurable, integral_boolCoin]

private lemma isCPPrior_w : IsCPPrior wP wTheta (fun _ ↦ 3 / 2) (fun _ ↦ 1 / 4) := by
  have hind_sig := (iIndepFun_pi (μ := fun _ : WIdx ↦ boolCoin) (X := fun _ b ↦ cond b (2 : ℝ) 1)
    fun _ ↦ Measurable.of_discrete.aemeasurable).precomp
    (show Function.Injective (fun pa : Σ p : Fin 3, Fin 2 × Fin 2 ↦ (pa.1, pa.2)) from by
      rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl)
  have hmean : ∀ p a, ∫ ω, wTheta p a ω ∂wP = 3 / 2 := fun p a ↦ by
    rw [show (fun ω ↦ wTheta p a ω) = fun ω ↦ cond (ω.1 (p, a)) (2 : ℝ) 1 from rfl,
      integral_wP_fst_eval (fun b ↦ cond b (2 : ℝ) 1) (p, a)]; norm_num
  refine ⟨fun _ _ ↦ Measurable.of_discrete, fun _ _ ↦ MemLp.of_discrete, ?_, hmean, ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_sig
    simp_rw [show ∀ pa, (fun ω : WOmega ↦ wTheta pa.1 pa.2 ω) ⁻¹' sets pa = Prod.fst ⁻¹'
        ((fun ω₁ : WOmega1 ↦ cond (ω₁ (pa.1, pa.2)) (2 : ℝ) 1) ⁻¹' sets pa) from fun _ ↦ rfl,
      ← Set.preimage_iInter₂]
    simp_rw [wP, measurePreserving_fst.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
      wP1]
    exact hind_sig S (sets := sets) hsets
  · intro p a
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hmean p a,
      show (fun ω ↦ (wTheta p a ω - 3 / 2) ^ 2) =
        fun ω ↦ (cond (ω.1 (p, a)) (2 : ℝ) 1 - 3 / 2) ^ 2 from rfl,
      integral_wP_fst_eval (fun b ↦ (cond b (2 : ℝ) 1 - 3 / 2) ^ 2) (p, a)]; norm_num

private lemma ae_eq_condExp_wSlice
    (hm : rateSigmaAlg (cpRate wTheta) ≤ (inferInstance : MeasurableSpace WOmega))
    {f : WOmega → ℝ} (g₁ : WOmega1 → ℝ)
    (hgm : AEStronglyMeasurable[rateSigmaAlg (cpRate wTheta)] (fun ω : WOmega ↦ g₁ ω.1) wP)
    (hslice : ∀ ω₁ : WOmega1, ∫ ω₂ : WOmega2, f (ω₁, ω₂) ∂wP2 = g₁ ω₁) :
    (fun ω : WOmega ↦ g₁ ω.1) =ᵐ[wP] wP[f | rateSigmaAlg (cpRate wTheta)] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq hm Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite) ?_ hgm
  intro s hs _; rw [rateSigmaAlg_def] at hs; rcases hs with ⟨B, _, rfl⟩
  let s₁ : Set WOmega1 := (fun ω₁ i ↦ wEta0 i ω₁) ⁻¹' B
  rw [show (fun ω : WOmega ↦ fun i ↦ cpRate wTheta i ω) ⁻¹' B = s₁ ×ˢ Set.univ from by
      ext ⟨ω₁, ω₂⟩; simp [s₁, wEta0, wTheta],
    wP, setIntegral_prod _ Integrable.of_finite.integrableOn,
    setIntegral_prod _ Integrable.of_finite.integrableOn]
  refine setIntegral_congr_fun MeasurableSet.of_discrete fun ω₁ _ ↦ ?_
  rw [setIntegral_univ, setIntegral_univ, hslice ω₁]; simp

private lemma isCondObsTensor_w : IsCondObsTensor wP (cpRate wTheta) wY (fun _ ↦ 1 / 4) := by
  have hm := rateSigmaAlg_le (η := cpRate wTheta) fun _ ↦ Measurable.of_discrete
  have hmeas_eta : ∀ i, Measurable[rateSigmaAlg (cpRate wTheta)]
      (fun ω : WOmega ↦ wEta0 i ω.1) := fun i ↦ by
    rw [rateSigmaAlg_def]
    exact (measurable_pi_apply i).comp (comap_measurable (fun ω j ↦ cpRate wTheta j ω))
  have hce : ∀ i, wP[wY i | rateSigmaAlg (cpRate wTheta)] =ᵐ[wP] cpRate wTheta i := fun i ↦ by
    refine (ae_eq_condExp_wSlice hm (wEta0 i)
      (hmeas_eta i).stronglyMeasurable.aestronglyMeasurable fun ω₁ ↦ ?_).symm
    rw [show (fun ω₂ ↦ wY i (ω₁, ω₂)) = fun ω₂ ↦ wEta0 i ω₁ + wNoise (ω₂ i) from rfl,
      integral_add (integrable_const _) Integrable.of_finite, integral_const, wP2,
      integral_comp_eval (μ := fun _ : WTensorIdx ↦ boolCoin)
        (f := wNoise) Measurable.of_discrete.aestronglyMeasurable, integral_boolCoin]
    norm_num [wNoise]
  have hcond : iCondIndepFun (rateSigmaAlg (cpRate wTheta)) hm wY wP := by
    rw [iCondIndepFun_iff_condExp_inter_preimage_eq_mul _ _ (fun _ ↦ Measurable.of_discrete)]
    intro S sets hsets
    let ind : WTensorIdx → WOmega1 → Bool → ℝ := fun i ω₁ b ↦
      (sets i).indicator (fun _ ↦ (1 : ℝ)) (wEta0 i ω₁ + wNoise b)
    let ψ : WTensorIdx → ℝ → ℝ := fun i y ↦ ((sets i).indicator (fun _ ↦ (1 : ℝ)) (y + 1 / 2) +
      (sets i).indicator (fun _ ↦ (1 : ℝ)) (y - 1 / 2)) / 2
    have hψ_meas : ∀ i ∈ S, Measurable (ψ i) := fun i hi ↦
      (((measurable_const.indicator (hsets i hi)).comp (measurable_id.add_const _)).add
        ((measurable_const.indicator (hsets i hi)).comp (measurable_id.sub_const _))).div_const 2
    have hslice1 : ∀ i ω₁, ∫ ω₂ : WOmega2, ind i ω₁ (ω₂ i) ∂wP2 = ψ i (wEta0 i ω₁) := fun i ω₁ ↦ by
      rw [wP2, integral_comp_eval (μ := fun _ : WTensorIdx ↦ boolCoin) (f := fun b ↦ ind i ω₁ b)
        Measurable.of_discrete.aestronglyMeasurable, integral_boolCoin]
      simp [ind, ψ, wNoise, sub_eq_add_neg, add_comm]
    have hsingle : ∀ i ∈ S, (fun ω : WOmega ↦ ψ i (wEta0 i ω.1)) =ᵐ[wP]
        wP[(wY i ⁻¹' sets i).indicator fun _ ↦ (1 : ℝ) | rateSigmaAlg (cpRate wTheta)] :=
      fun i hi ↦ ae_eq_condExp_wSlice hm (fun ω₁ ↦ ψ i (wEta0 i ω₁))
        ((hψ_meas i hi).comp (hmeas_eta i)).stronglyMeasurable.aestronglyMeasurable fun ω₁ ↦
        hslice1 i ω₁
    have hinter_slice : ∀ ω₁ : WOmega1, ∫ ω₂ : WOmega2,
        ((⋂ i ∈ S, wY i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ))) (ω₁, ω₂) ∂wP2 =
        ∏ i ∈ S, ψ i (wEta0 i ω₁) := by
      intro ω₁
      have hprod_ind : (fun ω₂ : WOmega2 ↦
          ((⋂ i ∈ S, wY i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ))) (ω₁, ω₂)) =
          fun ω₂ ↦ ∏ i : WTensorIdx, if i ∈ S then ind i ω₁ (ω₂ i) else 1 := by
        ext ω₂
        classical
        rw [Finset.prod_ite_mem, Finset.univ_inter]
        by_cases h : ∀ i ∈ S, wY i (ω₁, ω₂) ∈ sets i
        · rw [Set.indicator_of_mem (Set.mem_iInter₂.mpr h)]
          exact (Finset.prod_eq_one fun i hi ↦ Set.indicator_of_mem
            (show wEta0 i ω₁ + wNoise (ω₂ i) ∈ sets i from h i hi) (fun _ ↦ (1 : ℝ))).symm
        · rw [Set.indicator_of_notMem fun hm ↦ h (Set.mem_iInter₂.mp hm)]
          push Not at h; rcases h with ⟨i, hi, hni⟩
          exact (Finset.prod_eq_zero hi <| Set.indicator_of_notMem
            (show wEta0 i ω₁ + wNoise (ω₂ i) ∉ sets i from hni) (fun _ ↦ (1 : ℝ))).symm
      have hind2 : iIndepFun (fun i (ω₂ : WOmega2) ↦ if i ∈ S then ind i ω₁ (ω₂ i) else 1) wP2 :=
        iIndepFun_pi (X := fun i b ↦ if i ∈ S then ind i ω₁ b else 1)
          (fun _ ↦ Measurable.of_discrete.aemeasurable)
      rw [hprod_ind, hind2.integral_fun_prod_eq_prod_integral
        (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)]
      trans ∏ i : WTensorIdx, if i ∈ S then ψ i (wEta0 i ω₁) else 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]; exact hslice1 i ω₁
        · simp [hi]
      · rw [Finset.prod_ite_mem, Finset.univ_inter]
    have hprod_ae : (fun ω : WOmega ↦ ∏ i ∈ S, ψ i (wEta0 i ω.1)) =ᵐ[wP]
        ∏ i ∈ S, wP[(wY i ⁻¹' sets i).indicator fun _ ↦ (1 : ℝ) |
          rateSigmaAlg (cpRate wTheta)] := by
      filter_upwards [(Finset.eventually_all S).mpr hsingle] with ω hω
      simp only [Finset.prod_apply]; exact Finset.prod_congr rfl hω
    exact (ae_eq_condExp_wSlice hm (fun ω₁ ↦ ∏ i ∈ S, ψ i (wEta0 i ω₁))
      (Finset.measurable_fun_prod S fun i hi ↦
        (hψ_meas i hi).comp (hmeas_eta i)).stronglyMeasurable.aestronglyMeasurable
      hinter_slice).symm.trans hprod_ae
  refine ⟨fun _ ↦ Measurable.of_discrete, fun _ ↦ Measurable.of_discrete,
    fun _ ↦ MemLp.of_discrete, fun _ ↦ MemLp.of_discrete, hcond, hce, fun i ↦ ?_⟩
  rw [condVar]
  have hsq : (fun ω ↦ (wY i ω - wP[wY i | rateSigmaAlg (cpRate wTheta)] ω) ^ 2) =ᵐ[wP]
      fun _ ↦ (1 / 4 : ℝ) := by
    filter_upwards [hce i] with ω hω
    rw [hω, wY, add_sub_cancel_left]; cases ω.2 i <;> norm_num [wNoise]
  exact (condExp_congr_ae hsq).trans (condExp_const hm (1 / 4 : ℝ)).eventuallyEq

/-- **Joint Non-Vacuity Witness** for `cp_closed_form_identifiability` on a concrete
`StandardBorelSpace` probability space (`M = 3`, `r = 2`, `N = fun _ ↦ 2`, `μ ≡ 3 / 2`,
`σSq ≡ 1 / 4`, `φ ≡ 1 / 4`), verifying all hypotheses jointly and recovering `r = 2`. -/
theorem cp_closed_form_identifiability_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : @StandardBorelSpace Ω mΩ)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (N : Fin 3 → ℕ) (θ : (p : Fin 3) → (Fin (N p) × Fin 2) → Ω → ℝ)
      (μ σSq : Fin 3 → ℝ) (Y : TensorIndex N → Ω → ℝ) (φ : ℝ → ℝ)
      (p q : Fin 3) (i₀ : TensorIndex N) (C_obs : Finset (Fin 3) → ℝ),
      p ≠ q ∧ (∀ m, 2 ≤ N m) ∧ (∀ k, μ k ≠ 0) ∧ σSq p ≠ 0 ∧ σSq q ≠ 0 ∧
      IsCPPrior P θ μ σSq ∧ IsCondObsTensor P (cpRate θ) Y φ ∧
      (∀ T ⊆ ({p, q} : Finset (Fin 3)), ∀ i j : TensorIndex N, IsExactSharing T i j →
        C_obs T = cov[Y i, Y j; P]) ∧
      cpEstimator (∫ ω, Y i₀ ω ∂P) (pureTerm C_obs {p}) (pureTerm C_obs {q})
        (pureTerm C_obs {p, q}) = (2 : ℝ) := by
  let N : Fin 3 → ℕ := fun _ ↦ 2; let μ : Fin 3 → ℝ := fun _ ↦ 3 / 2
  let σSq : Fin 3 → ℝ := fun _ ↦ 1 / 4; let φ : ℝ → ℝ := fun _ ↦ 1 / 4
  let p : Fin 3 := 0; let q : Fin 3 := 1; let i₀ : TensorIndex N := fun _ ↦ 0
  let C_obs : Finset (Fin 3) → ℝ := fun T ↦
    cov[wY (fun _ ↦ 0), wY (fun m ↦ if m ∈ T then 0 else 1); wP]
  have hθ := isCPPrior_w; have hY := isCondObsTensor_w
  have hN : ∀ m, 2 ≤ N m := fun _ ↦ le_rfl; have hpq : p ≠ q := by decide
  have hμ : ∀ k, μ k ≠ 0 := fun _ ↦ by norm_num
  have hσp : σSq p ≠ 0 := by norm_num
  have hσq : σSq q ≠ 0 := by norm_num
  have hC : ∀ T ⊆ ({p, q} : Finset (Fin 3)), ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_obs T = cov[wY i, wY j; wP] := by
    intro T hTS i j hij
    let i_T : TensorIndex N := fun _ ↦ 0; let j_T : TensorIndex N := fun m ↦ if m ∈ T then 0 else 1
    have hT_sub : T ⊂ Finset.univ :=
      lt_of_le_of_lt hTS (ssubset_univ_of_card_lt (by rw [Finset.card_pair hpq]; decide))
    have hsm_T : sharedModes i_T j_T = T := (isExactSharing_def T i_T j_T).mp
      (isExactSharing_iff.mpr fun m ↦ by by_cases hm : m ∈ T <;> simp [i_T, j_T, hm])
    have hsm : sharedModes i j = T := (isExactSharing_def T i j).mp hij
    change cov[wY i_T, wY j_T; wP] = cov[wY i, wY j; wP]
    rw [hY.obsCov_eq_rateCov (ne_of_sharedModes_ssubset hT_sub hsm_T),
      hY.obsCov_eq_rateCov (ne_of_sharedModes_ssubset hT_sub hsm),
      cp_rateCov hθ i_T j_T, cp_rateCov hθ i j, hsm_T, hsm]
  refine ⟨WOmega, inferInstance, inferInstance, wP, inferInstance, N, wTheta, μ, σSq, wY, φ,
    p, q, i₀, C_obs, hpq, hN, hμ, hσp, hσq, hθ, hY, hC, ?_⟩
  exact cpEstimator_eq_rank le_rfl hN (by norm_num) hθ hY hpq hμ hσp hσq i₀ C_obs hC

end NonVacuityWitness

end Papers.arxiv_2510_14523
