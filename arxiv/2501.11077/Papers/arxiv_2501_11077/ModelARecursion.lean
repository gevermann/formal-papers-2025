module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiffany Y. Y. Lo, Gesine Reinert, Ruihua
   Zhang, "Isolated vertices in two duplication-divergence models with edge deletion",
   arXiv:2501.11077 (v1), https://arxiv.org/abs/2501.11077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11077.ModelATrajectory
public import Papers.arxiv_2501_11077.StepRecursion

import Papers.arxiv_2501_11077.StepSecondMoment

/-!
# Model A Conditional Recursions, Second-Moment Bounds, and Step Moment Inequalities

Conditional degree-count recursions, expected degree moments `ψ_k(m)`, conditional and
unconditional squared increment bounds, and one-step expected degree-moment inequalities for
Model A (`arXiv:2501.11077v1`, under standard Lean axioms).

## Main declarations

* Conditional degree-count recursions:
  `Papers.«arxiv-2501.11077».condExp_sub_modelADegreeCount_zero_eq`,
  `Papers.«arxiv-2501.11077».condExp_modelADegreeCount_zero_eq`,
  `Papers.«arxiv-2501.11077».condExp_modelADegreeCount_zero_of_p_eq_one`,
  `Papers.«arxiv-2501.11077».condExp_sub_modelADegreeCount_pos_eq`.
* Expected degree moments and second-moment increment bounds:
  `Papers.«arxiv-2501.11077».ddExpectedMoment`,
  `Papers.«arxiv-2501.11077».ddExpectedMoment_def`,
  `Papers.«arxiv-2501.11077».ddExpectedMoment_nonneg`,
  `Papers.«arxiv-2501.11077».ddExpectedMoment_one_right`,
  `Papers.«arxiv-2501.11077».ddExpectedMoment_eq_inv_mul_integral_sum_vertexDegree`,
  `Papers.«arxiv-2501.11077».condExp_sq_sub_modelADegreeCount_zero_le`,
  `Papers.«arxiv-2501.11077».condExp_sq_sub_modelADegreeCount_pos_le`,
  `Papers.«arxiv-2501.11077».integral_sq_sub_modelADegreeCount_zero_le`,
  `Papers.«arxiv-2501.11077».integral_sq_sub_modelADegreeCount_pos_le`.
* One-step expected degree-moment inequalities:
  `Papers.«arxiv-2501.11077».ddExpectedMoment_one_step_le`,
  `Papers.«arxiv-2501.11077».ddExpectedMoment_two_step_le`.

## Source correspondence

`arXiv:2501.11077v1` (`arxiv_main.tex`):
* Proposition 4.1(1) (`\label{prop:recursion}`, `\eqref{eq:new_nm0_diff}`,
  `\eqref{eq:new_nmk_diff}`, lines 455–468, 767–772, 793–801):
  `condExp_sub_modelADegreeCount_zero_eq`, `condExp_modelADegreeCount_zero_eq`,
  `condExp_modelADegreeCount_zero_of_p_eq_one`, `condExp_sub_modelADegreeCount_pos_eq`.
* Proposition 4.2 (`\label{prop:isolatedbound}`, `\eqref{eq:isolatedbd}`, `\eqref{eq:sqdiffk}`,
  lines 482–502): `condExp_sq_sub_modelADegreeCount_zero_le`,
  `condExp_sq_sub_modelADegreeCount_pos_le`, `integral_sq_sub_modelADegreeCount_zero_le`,
  `integral_sq_sub_modelADegreeCount_pos_le`.
* Equation `\label{de:psi}` and Lemma 4.3 one-step inequalities (`\label{lemmafirstmoment}`,
  `\eqref{psi1}`, `\eqref{eq:genpsi2}`, lines 504–510, 1185–1242):
  `ddExpectedMoment`, `ddExpectedMoment_one_step_le`, `ddExpectedMoment_two_step_le`.

-/

public section
noncomputable section

namespace Papers.arxiv_2501_11077

open Finset Filter MeasureTheory Preorder ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology

/-! ### 1. Conditional degree-count recursions for Model A -/

/-- Conditional expectation of the one-step isolated-vertex increment in Model A. -/
theorem condExp_sub_modelADegreeCount_zero_eq {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    (modelAMeasure m₀ p q r)[fun ω ↦ (modelADegreeCount G₀ m 0 ω : ℝ) -
        (modelADegreeCount G₀ (m - 1) 0 ω : ℝ) | ddFiltration m₀ (m - 1)] =ᵐ[modelAMeasure m₀ p q r]
      fun ω ↦ q * (1 - 2 * r) * ((modelADegreeCount G₀ (m - 1) 0 ω : ℝ) / ((m - 1 : ℕ) : ℝ)) +
        q * (1 - r) * (∑ j ∈ Finset.Icc 1 (m - 2),
          ((modelADegreeCount G₀ (m - 1) j ω : ℝ) / ((m - 1 : ℕ) : ℝ)) * p ^ j) +
        (1 - q) * (2 + ((modelADegreeCount G₀ (m - 1) 1 ω : ℝ) -
          (modelADegreeCount G₀ (m - 1) 0 ω : ℝ)) / ((m - 1 : ℕ) : ℝ)) := by
  refine (condExp_sub_modelADegreeCount_succ hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ 0).trans
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa only [degreeCount_modelAGraph (by omega : m₀ ≤ m - 1), (by omega : m - 1 - 1 = m - 2)] using
    modelAStepExpectation_degreeCount_zero_sub (by omega : 1 ≤ m - 1) p q r
      (modelAGraph G₀ (m - 1) (by omega) ω)

/-- Linearized conditional isolated-vertex recursion for Model A via `ddParamU` and `ddDriftV`. -/
theorem condExp_modelADegreeCount_zero_eq {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    (modelAMeasure m₀ p q r)[fun ω ↦ (modelADegreeCount G₀ m 0 ω : ℝ) |
        ddFiltration m₀ (m - 1)] =ᵐ[modelAMeasure m₀ p q r]
      fun ω ↦ (1 - ddParamU q r / ((m - 1 : ℕ) : ℝ)) * (modelADegreeCount G₀ (m - 1) 0 ω : ℝ) +
        ddDriftV p q r (modelAGraph G₀ (m - 1) (by omega) ω) := by
  refine (condExp_modelADegreeCount_succ hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ 0).trans
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa only [degreeCount_modelAGraph (by omega : m₀ ≤ m - 1)] using
    modelAStepExpectation_degreeCount_zero_eq_ddDriftV (by omega : 1 ≤ m - 1) p q r
      (modelAGraph G₀ (m - 1) (by omega) ω)

/-- Specialization of the Model A conditional isolated-vertex recursion to `p = 1`. -/
theorem condExp_modelADegreeCount_zero_of_p_eq_one {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    {q r : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G₀ : SimpleGraph (Fin m₀)) :
    (modelAMeasure m₀ 1 q r)[fun ω ↦ (modelADegreeCount G₀ m 0 ω : ℝ) |
        ddFiltration m₀ (m - 1)] =ᵐ[modelAMeasure m₀ 1 q r]
      fun ω ↦ (1 - (1 - q + q * r) / ((m - 1 : ℕ) : ℝ)) * (modelADegreeCount G₀ (m - 1) 0 ω : ℝ) +
        (q * (1 - r) + (1 - q) *
          (2 + (modelADegreeCount G₀ (m - 1) 1 ω : ℝ) / ((m - 1 : ℕ) : ℝ))) := by
  refine (condExp_modelADegreeCount_succ hm₀ hm zero_le_one le_rfl hq₀ hq₁ hr₀ hr₁ G₀ 0).trans
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa only [degreeCount_modelAGraph (by omega : m₀ ≤ m - 1)] using
    modelAStepExpectation_one_p_degreeCount_zero (by omega : 1 ≤ m - 1) q r
      (modelAGraph G₀ (m - 1) (by omega) ω)

/-- Conditional expectation of the one-step degree-`k` vertex-count increment in Model A
(`1 ≤ k`). -/
theorem condExp_sub_modelADegreeCount_pos_eq {m₀ m k : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    (hk : 1 ≤ k) {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    (modelAMeasure m₀ p q r)[fun ω ↦ (modelADegreeCount G₀ m k ω : ℝ) -
        (modelADegreeCount G₀ (m - 1) k ω : ℝ) | ddFiltration m₀ (m - 1)] =ᵐ[modelAMeasure m₀ p q r]
      fun ω ↦ ((modelADegreeCount G₀ (m - 1) (k - 1) ω : ℝ) / ((m - 1 : ℕ) : ℝ)) * q *
          (r + r * (1 - p) ^ (k - 1) + (1 - p) * ((k - 1 : ℕ) : ℝ)) -
        ((modelADegreeCount G₀ (m - 1) k ω : ℝ) / ((m - 1 : ℕ) : ℝ)) * q * (r + (1 - p) * (k : ℝ)) +
        q * (1 - r) * (∑ j ∈ Finset.Icc k (m - 2),
          ((modelADegreeCount G₀ (m - 1) j ω : ℝ) / ((m - 1 : ℕ) : ℝ)) *
            (Nat.choose j k : ℝ) * p ^ (j - k) * (1 - p) ^ k) +
        q * r * (∑ j ∈ Finset.Icc k (m - 2),
          ((modelADegreeCount G₀ (m - 1) j ω : ℝ) / ((m - 1 : ℕ) : ℝ)) *
            (Nat.choose j (k - 1) : ℝ) * p ^ (j - k + 1) * (1 - p) ^ (k - 1)) +
        (1 - q) * ((k + 1 : ℕ) : ℝ) * (((modelADegreeCount G₀ (m - 1) (k + 1) ω : ℝ) -
          (modelADegreeCount G₀ (m - 1) k ω : ℝ)) / ((m - 1 : ℕ) : ℝ)) := by
  refine (condExp_sub_modelADegreeCount_succ hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ k).trans
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa only [degreeCount_modelAGraph (by omega : m₀ ≤ m - 1), (by omega : m - 1 - 1 = m - 2)] using
    modelAStepExpectation_degreeCount_pos_sub (by omega : 1 ≤ m - 1) hk p q r
      (modelAGraph G₀ (m - 1) (by omega) ω)

/-! ### 2. Expected degree moments `ψ_k(m)` and second-moment increment bounds -/

/-- Expected `k`-th degree moment `ψ_k(m) = ∑_{j = 0}^{m - 1} j^k (𝔼[N_{m, j}] / m)` in Model A. -/
def ddExpectedMoment {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (p q r : ℝ) (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m,
    (j : ℝ) ^ k * ((∫ ω, (modelADegreeCount G₀ m j ω : ℝ) ∂modelAMeasure m₀ p q r) / (m : ℝ))

/-- Unfolding identity for `ddExpectedMoment`. -/
theorem ddExpectedMoment_def {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (p q r : ℝ) (k m : ℕ) :
    ddExpectedMoment G₀ p q r k m = ∑ j ∈ Finset.range m, (j : ℝ) ^ k *
      ((∫ ω, (modelADegreeCount G₀ m j ω : ℝ) ∂modelAMeasure m₀ p q r) / (m : ℝ)) := by
  rfl

/-- Nonnegativity `0 ≤ ψ_k(m)` of the expected degree moments in Model A. -/
theorem ddExpectedMoment_nonneg {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (p q r : ℝ) (k m : ℕ) :
    0 ≤ ddExpectedMoment G₀ p q r k m := by
  rw [ddExpectedMoment_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
    (div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (by positivity))

/-- At `m = 1`, every positive-order expected degree moment vanishes (`ψ_k(1) = 0` for `1 ≤ k`). -/
theorem ddExpectedMoment_one_right {m₀ : ℕ} (G₀ : SimpleGraph (Fin m₀)) (p q r : ℝ)
    {k : ℕ} (hk : 1 ≤ k) : ddExpectedMoment G₀ p q r k 1 = 0 := by
  rw [ddExpectedMoment_def, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
    zero_pow (by omega : k ≠ 0), zero_mul]

private lemma integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

private lemma integrable_comp_modelAGraph {m₀ : ℕ} (m : ℕ) (hm : m₀ ≤ m)
    (G₀ : SimpleGraph (Fin m₀)) (f : SimpleGraph (Fin m) → ℝ)
    (μ : Measure (ddTrajSpace m₀)) [IsFiniteMeasure μ] :
    Integrable (fun ω ↦ f (modelAGraph G₀ m hm ω)) μ :=
  integrable_of_congr (fun _ _ h ↦ congrArg f (modelAGraph_congr G₀ m hm h)) μ

/-- Vertex-sum representation `ψ_k(m) = m⁻¹ * 𝔼[∑_{v ∈ V(G_m)} d_{G_m}(v)^k]` for `m ≥ m₀`. -/
theorem ddExpectedMoment_eq_inv_mul_integral_sum_vertexDegree {m₀ m : ℕ} (hm : m₀ ≤ m)
    (G₀ : SimpleGraph (Fin m₀)) (p q r : ℝ) (k : ℕ) :
    ddExpectedMoment G₀ p q r k m = (m : ℝ)⁻¹ *
      ∫ ω, (∑ v : Fin m, (vertexDegree (modelAGraph G₀ m hm ω) v : ℝ) ^ k)
        ∂modelAMeasure m₀ p q r := by
  let μ := modelAMeasure m₀ p q r
  have hterm (j : ℕ) : (j : ℝ) ^ k * ((∫ ω, (modelADegreeCount G₀ m j ω : ℝ) ∂μ) / (m : ℝ)) =
      (m : ℝ)⁻¹ * ∫ ω, (j : ℝ) ^ k * (modelADegreeCount G₀ m j ω : ℝ) ∂μ := by
    rw [div_eq_mul_inv, ← mul_assoc, ← integral_const_mul]; ring
  rw [ddExpectedMoment_def, Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
    ← (integrable_and_integral_finset_sum μ (Finset.range m) _ fun j _ ↦
      (integrable_modelADegreeCount G₀ m j μ).const_mul ((j : ℝ) ^ k)).2]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp_rw [← degreeCount_modelAGraph hm]; exact sum_range_pow_mul_degreeCount _ k

/-- Conditional second-moment bound for the isolated-vertex increment in Model A. -/
theorem condExp_sq_sub_modelADegreeCount_zero_le {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    (modelAMeasure m₀ p q r)[fun ω ↦ ((modelADegreeCount G₀ m 0 ω : ℝ) -
        (modelADegreeCount G₀ (m - 1) 0 ω : ℝ)) ^ 2 |
        ddFiltration m₀ (m - 1)] ≤ᵐ[modelAMeasure m₀ p q r]
      fun ω ↦ 5 * (1 - q) * (∑ j ∈ Finset.Icc 0 (m - 2),
        (j : ℝ) ^ 2 * ((modelADegreeCount G₀ (m - 1) j ω : ℝ) / ((m - 1 : ℕ) : ℝ))) + 5 := by
  refine (condExp_sq_sub_modelADegreeCount_succ hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ 0).le.trans
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa only [degreeCount_modelAGraph (by omega : m₀ ≤ m - 1), (by omega : m - 1 - 1 = m - 2)] using
    modelAStepExpectation_sq_sub_degreeCount_zero_le_Icc (by omega : 1 ≤ m - 1)
      hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ (modelAGraph G₀ (m - 1) (by omega) ω)

/-- Conditional second-moment bound for the degree-`k` vertex-count increment in Model A
(`1 ≤ k`). -/
theorem condExp_sq_sub_modelADegreeCount_pos_le {m₀ m k : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    (hk : 1 ≤ k) {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    (modelAMeasure m₀ p q r)[fun ω ↦ ((modelADegreeCount G₀ m k ω : ℝ) -
        (modelADegreeCount G₀ (m - 1) k ω : ℝ)) ^ 2 |
        ddFiltration m₀ (m - 1)] ≤ᵐ[modelAMeasure m₀ p q r]
      fun ω ↦ (3 + 2 * q) * (∑ j ∈ Finset.Icc 0 (m - 2),
        (j : ℝ) ^ 2 * ((modelADegreeCount G₀ (m - 1) j ω : ℝ) / ((m - 1 : ℕ) : ℝ))) + 4 := by
  refine (condExp_sq_sub_modelADegreeCount_succ hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀ k).le.trans
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa only [degreeCount_modelAGraph (by omega : m₀ ≤ m - 1), (by omega : m - 1 - 1 = m - 2)] using
    modelAStepExpectation_sq_sub_degreeCount_pos_le_Icc (by omega : 1 ≤ m - 1) hk
      hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ (modelAGraph G₀ (m - 1) (by omega) ω)

private lemma integral_le_linear_ddExpectedMoment_two {m₀ m : ℕ} (hm : 2 ≤ m)
    (G₀ : SimpleGraph (Fin m₀)) (p q r a c : ℝ) {X : ddTrajSpace m₀ → ℝ}
    (hce : (modelAMeasure m₀ p q r)[X | ddFiltration m₀ (m - 1)] ≤ᵐ[modelAMeasure m₀ p q r]
      fun ω ↦ a * (∑ j ∈ Finset.Icc 0 (m - 2),
        (j : ℝ) ^ 2 * ((modelADegreeCount G₀ (m - 1) j ω : ℝ) / ((m - 1 : ℕ) : ℝ))) + c) :
    ∫ ω, X ω ∂modelAMeasure m₀ p q r ≤ a * ddExpectedMoment G₀ p q r 2 (m - 1) + c := by
  let μ := modelAMeasure m₀ p q r
  obtain ⟨hint_sum, hsum_eq⟩ := integrable_and_integral_finset_sum μ (Finset.Icc 0 (m - 2))
    (fun j ω ↦ (j : ℝ) ^ 2 * ((modelADegreeCount G₀ (m - 1) j ω : ℝ) / ((m - 1 : ℕ) : ℝ)))
    fun j _ ↦ ((integrable_modelADegreeCount G₀ (m - 1) j μ).div_const _).const_mul _
  have hmono := integral_mono_ae integrable_condExp
    ((hint_sum.const_mul a).add (integrable_const c)) hce
  change ∫ x, μ[X | ddFiltration m₀ (m - 1)] x ∂μ ≤ ∫ x,
    (a * (∑ j ∈ Finset.Icc 0 (m - 2),
      (j : ℝ) ^ 2 * ((modelADegreeCount G₀ (m - 1) j x : ℝ) / ((m - 1 : ℕ) : ℝ))) + c) ∂μ at hmono
  rw [integral_condExp ((ddFiltration m₀).le (m - 1)),
    integral_add (hint_sum.const_mul a) (integrable_const c), integral_const_mul, hsum_eq] at hmono
  have hIcc : Finset.Icc 0 (m - 2) = Finset.range (m - 1) := by
    ext j; simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_range]; omega
  simp_rw [integral_const_mul, integral_div] at hmono
  rw [hIcc, ← ddExpectedMoment_def] at hmono; simpa [integral_const, measureReal_def] using hmono

/-- Unconditional isolated-vertex second-moment bound `𝔼[(N_{m, 0} - N_{m - 1, 0})^2] ≤
5 (1 - q) ψ_2(m - 1) + 5` for Model A. -/
theorem integral_sq_sub_modelADegreeCount_zero_le {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    ∫ ω, ((modelADegreeCount G₀ m 0 ω : ℝ) - (modelADegreeCount G₀ (m - 1) 0 ω : ℝ)) ^ 2
        ∂modelAMeasure m₀ p q r ≤ 5 * (1 - q) * ddExpectedMoment G₀ p q r 2 (m - 1) + 5 :=
  integral_le_linear_ddExpectedMoment_two (by omega) G₀ p q r (5 * (1 - q)) 5
    (condExp_sq_sub_modelADegreeCount_zero_le hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀)

/-- Unconditional positive-degree second-moment bound `𝔼[(N_{m, k} - N_{m - 1, k})^2] ≤
(3 + 2q) ψ_2(m - 1) + 4` (`1 ≤ k`) for Model A. -/
theorem integral_sq_sub_modelADegreeCount_pos_le {m₀ m k : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    (hk : 1 ≤ k) {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    ∫ ω, ((modelADegreeCount G₀ m k ω : ℝ) - (modelADegreeCount G₀ (m - 1) k ω : ℝ)) ^ 2
        ∂modelAMeasure m₀ p q r ≤ (3 + 2 * q) * ddExpectedMoment G₀ p q r 2 (m - 1) + 4 :=
  integral_le_linear_ddExpectedMoment_two (by omega) G₀ p q r (3 + 2 * q) 4
    (condExp_sq_sub_modelADegreeCount_pos_le hm₀ hm hk hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀)

/-! ### 3. One-step expected degree-moment inequalities -/

private lemma ddExpectedMoment_le_pred_inv_mul_integral_step {m₀ m : ℕ} (hm₀ : 1 ≤ m₀)
    (hm : m₀ + 1 ≤ m) {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) (k : ℕ) :
    ddExpectedMoment G₀ p q r k m ≤ (((m - 1 : ℕ) : ℝ))⁻¹ *
      ∫ ω, modelAStepExpectation p q r (modelAGraph G₀ (m - 1) (by omega) ω)
        (fun H ↦ ∑ w : Fin (m - 1 + 1), (vertexDegree H w : ℝ) ^ k) ∂modelAMeasure m₀ p q r := by
  let μ := modelAMeasure m₀ p q r
  rw [ddExpectedMoment_eq_inv_mul_integral_sum_vertexDegree (by omega : m₀ ≤ m) G₀ p q r k]
  have hint_nn : 0 ≤ ∫ ω, (∑ v : Fin m, (vertexDegree (modelAGraph G₀ m (by omega) ω) v : ℝ) ^ k)
      ∂μ := integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hinv : (m : ℝ)⁻¹ ≤ (((m - 1 : ℕ) : ℝ))⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.sub_le m 1))
  refine (mul_le_mul_of_nonneg_right hinv hint_nn).trans_eq ?_
  congr 1; rw [← integral_condExp ((ddFiltration m₀).le (m - 1))]
  refine integral_congr_ae ((condExp_modelAGraph_succ hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G₀
    (fun G ↦ ∑ v : Fin m, (vertexDegree G v : ℝ) ^ k)).trans
    (Filter.Eventually.of_forall fun ω ↦ congrArg (modelAStepExpectation p q r _)
      (funext fun H ↦ ?_)))
  simp_rw [vertexDegree_castFinGraph]
  exact Fintype.sum_equiv (Fin.castOrderIso (by omega : m = m - 1 + 1)).toEquiv _ _ fun _ ↦ rfl

/-- One-step inequality for the first expected degree moment `ψ_1(m)` in Model A. -/
theorem ddExpectedMoment_one_step_le {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    ddExpectedMoment G₀ p q r 1 m ≤
      (1 + ddKappa p q / ((m - 1 : ℕ) : ℝ)) * ddExpectedMoment G₀ p q r 1 (m - 1) +
        2 * q * r / ((m - 1 : ℕ) : ℝ) := by
  let μ := modelAMeasure m₀ p q r
  refine (ddExpectedMoment_le_pred_inv_mul_integral_step hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
    G₀ 1).trans_eq ?_
  simp_rw [pow_one, modelAStepExpectation_sum_vertexDegree (by omega : 1 ≤ m - 1) p q r]
  have hint1 := integrable_comp_modelAGraph (m - 1) (by omega) G₀
    (fun G ↦ ∑ v : Fin (m - 1), (vertexDegree G v : ℝ)) μ
  rw [integral_add (hint1.const_mul _) (integrable_const _), integral_const_mul,
    ddExpectedMoment_eq_inv_mul_integral_sum_vertexDegree (by omega : m₀ ≤ m - 1) G₀ p q r 1]
  simp only [pow_one, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  ring

/-- One-step inequality for the second expected degree moment `ψ_2(m)` in Model A. -/
theorem ddExpectedMoment_two_step_le {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ + 1 ≤ m)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (G₀ : SimpleGraph (Fin m₀)) :
    ddExpectedMoment G₀ p q r 2 m ≤
      (1 + ddTau p q / ((m - 1 : ℕ) : ℝ)) * ddExpectedMoment G₀ p q r 2 (m - 1) +
        (ddLambda p q r / ((m - 1 : ℕ) : ℝ)) * ddExpectedMoment G₀ p q r 1 (m - 1) +
        2 * q * r / ((m - 1 : ℕ) : ℝ) := by
  let μ := modelAMeasure m₀ p q r
  refine (ddExpectedMoment_le_pred_inv_mul_integral_step hm₀ hm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁
    G₀ 2).trans_eq ?_
  simp_rw [modelAStepExpectation_sum_sq_vertexDegree (by omega : 1 ≤ m - 1) p q r]
  have hint2 := integrable_comp_modelAGraph (m - 1) (by omega) G₀
    (fun G ↦ ∑ v : Fin (m - 1), (vertexDegree G v : ℝ) ^ 2) μ
  have hint1 := integrable_comp_modelAGraph (m - 1) (by omega) G₀
    (fun G ↦ ∑ v : Fin (m - 1), (vertexDegree G v : ℝ)) μ
  have hint12 : Integrable (fun ω ↦
      (1 + ddTau p q / ((m - 1 : ℕ) : ℝ)) *
        (∑ v : Fin (m - 1), (vertexDegree (modelAGraph G₀ (m - 1) (by omega) ω) v : ℝ) ^ 2) +
      (ddLambda p q r / ((m - 1 : ℕ) : ℝ)) *
        (∑ v : Fin (m - 1), (vertexDegree (modelAGraph G₀ (m - 1) (by omega) ω) v : ℝ))) μ :=
    (hint2.const_mul _).add (hint1.const_mul _)
  rw [integral_add hint12 (integrable_const _),
    integral_add (hint2.const_mul _) (hint1.const_mul _), integral_const_mul, integral_const_mul,
    ddExpectedMoment_eq_inv_mul_integral_sum_vertexDegree (by omega : m₀ ≤ m - 1) G₀ p q r 2,
    ddExpectedMoment_eq_inv_mul_integral_sum_vertexDegree (by omega : m₀ ≤ m - 1) G₀ p q r 1]
  simp only [pow_one, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  ring

end Papers.arxiv_2501_11077
