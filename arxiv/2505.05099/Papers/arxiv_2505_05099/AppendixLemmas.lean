module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Zhiying Wang, "Balancing
   Client Participation in Federated Learning Using AoI", arXiv:2505.05099 (v1),
   https://arxiv.org/abs/2505.05099. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05099.Defs
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix Lemmas for Federated Convergence Analysis

Formalization of the four appendix lemmas from arXiv:2505.05099v1 (*Balancing Client Participation
in Federated Learning Using AoI*, Alireza Javani and Zhiying Wang), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2505_05099.lem1_grad_sq_le`: gradient squared norm bound
  `‖∇F_i(θ)‖^2 ≤ 2 L (F_i(θ) - F_i(θ_i^*))` for `L`-smooth objectives.
- `Papers.arxiv_2505_05099.sum_weightSecondMoment_le`:
  `∑ i, γ_i ≤ Σ + 1` for normalized nonnegative aggregation weights.
- `Papers.arxiv_2505_05099.lem2_fixed_subset`: weighted norm-squared bound for a deterministic
  sampling subset `S` of size `m`.
- `Papers.arxiv_2505_05099.lem2_repaired`: repaired weighted norm-squared bound for random
  subsets `S` summing `γ_i ‖x_i‖^2` over all `n` clients.
- `Papers.arxiv_2505_05099.lem2_random_subset_counterexample`: counterexample on
  `EuclideanSpace ℝ (Fin 2)` showing the realization-wise random-`S` right-hand side
  `∑_{i ∈ S(ω₀)} γ_i ‖x_i‖^2` can fail (`0 < 1/2`).
- `Papers.arxiv_2505_05099.decayStepsize_le_two_mul_succ`: stepsize doubling bound
  `decayStepsize μ L K t ≤ 2 * decayStepsize μ L K (t + 1)`.
- `Papers.arxiv_2505_05099.lem3_local_discrepancy`: expected average discrepancy bound
  `(1/m) E[∑_{k ∈ S} ‖θ^t - θ_k^t‖^2] ≤ 16 G^2 η_t^2 K^2 m (Σ + 1)`.
- `Papers.arxiv_2505_05099.lem4_global_sq_dist_le`: convexity inequality
  `E[‖θ^t - θ^*‖^2] ≤ E[∑_{k ∈ S} ω_k ‖θ_k^t - θ^*‖^2]`.

## Source correspondence

Compiled `main.tex` (`arXiv:2505.05099v1`):
- `\label{lem1}` / `\label{eqn:lemma}` (`main.tex:1174-1218`).
- `\label{lem2}` / `\label{eq17}` (`main.tex:1240-1269`).
- `\label{lem3}` (`main.tex:1292-1352`, including `η_{t-1} ≤ 2 η_t` and `∑ γ_i ≤ Σ + 1` at `1350`).
- `\label{lem4}` (`main.tex:1436-1464`).

## Formalization Notes

In `\label{lem2}` (`main.tex:1245`), the right-hand side writes `∑_{i ∈ S} γ_i ‖x_i‖^2` with `S`
unbound outside `E`. This holds verbatim for deterministic `S` (`lem2_fixed_subset`), and holds
for random `S` when summed over all clients `1, ..., n` (`lem2_repaired`), whereas evaluating the
right-hand side at a realization of random `S` fails (`lem2_random_subset_counterexample`).
-/

public section

namespace Papers.arxiv_2505_05099

open MeasureTheory ProbabilityTheory Finset TauCeti
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Self-Bounding Smoothness Inequality -/

section SmoothGradBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `F_i : E → ℝ` has `L`-Lipschitz gradient `gradF_i` and attains its global minimum on `E`
at `θLocalStar`, then `‖gradF_i θ‖ ^ 2 ≤ 2 * L * (F_i θ - F_i θLocalStar)` for every `θ : E`. -/
theorem lem1_grad_sq_le {L : ℝ} {F_i : E → ℝ} {gradF_i : E → E}
    (hSmooth : HasLipschitzGrad L F_i gradF_i) {θLocalStar : E}
    (hMin : IsMinOn F_i Set.univ θLocalStar) (θ : E) :
    ‖gradF_i θ‖ ^ 2 ≤ 2 * L * (F_i θ - F_i θLocalStar) :=
  hSmooth.norm_grad_sq_le_two_mul_sub_of_isMin hMin θ

end SmoothGradBound

/-! ### Weighted Vector Sum Bounds and Random-Subset Repair -/

section WeightedVectorSums

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]

/-- Deterministic Cauchy–Schwarz inequality for weighted vector sums over a finite set `S`:
`‖∑ i ∈ S, w i • x i‖ ^ 2 ≤ S.card * ∑ i ∈ S, (w i) ^ 2 * ‖x i‖ ^ 2`. -/
theorem norm_sum_smul_sq_le_card_mul_sum {n : ℕ} (S : Finset (Fin n)) (w : Fin n → ℝ)
    (x : Fin n → E) :
    ‖∑ i ∈ S, w i • x i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (w i) ^ 2 * ‖x i‖ ^ 2 := by
  have hnorm : ‖∑ i ∈ S, w i • x i‖ ≤ ∑ i ∈ S, ‖w i • x i‖ := norm_sum_le S _
  have hsq : ‖∑ i ∈ S, w i • x i‖ ^ 2 ≤ (∑ i ∈ S, ‖w i • x i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcs : (∑ i ∈ S, ‖w i • x i‖) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖w i • x i‖ ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖w i • x i‖)
    simpa [nsmul_eq_mul] using h1
  refine hsq.trans (hcs.trans_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Convex-combination squared-norm inequality: if `0 ≤ w i` on `S` and `∑ i ∈ S, w i = 1`,
then `‖∑ i ∈ S, w i • v i‖ ^ 2 ≤ ∑ i ∈ S, w i * ‖v i‖ ^ 2`. -/
theorem norm_sum_smul_sq_le_sum_mul_norm_sq {n : ℕ} (S : Finset (Fin n)) {w : Fin n → ℝ}
    (hw_nonneg : ∀ i ∈ S, 0 ≤ w i) (hw_sum : ∑ i ∈ S, w i = 1) (v : Fin n → E) :
    ‖∑ i ∈ S, w i • v i‖ ^ 2 ≤ ∑ i ∈ S, w i * ‖v i‖ ^ 2 := by
  have hnorm : ‖∑ i ∈ S, w i • v i‖ ≤ ∑ i ∈ S, √(w i) * (√(w i) * ‖v i‖) := by
    refine (norm_sum_le S _).trans_eq ?_
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (hw_nonneg i hi), ← mul_assoc,
      Real.mul_self_sqrt (hw_nonneg i hi)]
  have hsq : ‖∑ i ∈ S, w i • v i‖ ^ 2 ≤ (∑ i ∈ S, √(w i) * (√(w i) * ‖v i‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcs :
      (∑ i ∈ S, √(w i) * (√(w i) * ‖v i‖)) ^ 2 ≤
        (∑ i ∈ S, (√(w i)) ^ 2) * ∑ i ∈ S, (√(w i) * ‖v i‖) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun i ↦ √(w i)) (fun i ↦ √(w i) * ‖v i‖)
  refine hsq.trans (hcs.trans_eq ?_)
  have h1 : ∑ i ∈ S, (√(w i)) ^ 2 = 1 := by
    rw [← hw_sum]
    refine Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw_nonneg i hi)
  have h2 : ∑ i ∈ S, (√(w i) * ‖v i‖) ^ 2 = ∑ i ∈ S, w i * ‖v i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw_nonneg i hi)]
  rw [h1, one_mul, h2]

/-- Second-moment sum bound `∑ i, γ_i ≤ Σ + 1` for nonnegative random weights summing almost
surely to `1`. -/
theorem sum_weightSecondMoment_le {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {w : Ω → Fin n → ℝ} (hw_mem : ∀ i, MemLp (fun ω ↦ w ω i) 2 P)
    (hw_nonneg : ∀ᵐ ω ∂P, ∀ i, 0 ≤ w ω i) (hw_sum : ∀ᵐ ω ∂P, ∑ i : Fin n, w ω i = 1) :
    ∑ i : Fin n, weightSecondMoment P (fun ω ↦ w ω i) ≤
      totalWeightVariance P (fun i ω ↦ w ω i) + 1 := by
  have h_decomp : ∀ i : Fin n,
      weightSecondMoment P (fun ω ↦ w ω i) =
        ProbabilityTheory.variance (fun ω ↦ w ω i) P + (∫ ω, w ω i ∂P) ^ 2 := by
    intro i
    rw [weightSecondMoment_def, ProbabilityTheory.variance_eq_sub (hw_mem i)]
    simp only [Pi.pow_apply]
    ring
  simp_rw [h_decomp, Finset.sum_add_distrib]
  rw [← totalWeightVariance_def]
  refine add_le_add le_rfl ?_
  have hmean_nonneg : ∀ i : Fin n, 0 ≤ ∫ ω, w ω i ∂P := by
    intro i
    refine integral_nonneg_of_ae ?_
    filter_upwards [hw_nonneg] with ω hω using hω i
  have hmean_sum : ∑ i : Fin n, ∫ ω, w ω i ∂P = 1 := by
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ (hw_mem i).integrable one_le_two)]
    calc
      ∫ ω, ∑ i : Fin n, w ω i ∂P = ∫ _ω : Ω, (1 : ℝ) ∂P := integral_congr_ae hw_sum
      _ = 1 := by simp
  have hsq_le : ∑ i : Fin n, (∫ ω, w ω i ∂P) ^ 2 ≤ (∑ i : Fin n, ∫ ω, w ω i ∂P) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ ↦ hmean_nonneg i)
  simpa [hmean_sum] using hsq_le

/-- When the selected client subset `S` of cardinality `m > 0` is deterministic,
`(1 / m) * E[‖∑_{i ∈ S} ω_i x_i‖^2] ≤ ∑_{i ∈ S} γ_i * ‖x_i‖^2`. -/
theorem lem2_fixed_subset {P : Measure Ω} {n m : ℕ} (hm : 0 < m)
    {S : Finset (Fin n)} (hScard : S.card = m) {w : Ω → Fin n → ℝ}
    (hw_mem : ∀ i ∈ S, MemLp (fun ω ↦ w ω i) 2 P) (x : Fin n → E) :
    (1 / (m : ℝ)) * ∫ ω, ‖∑ i ∈ S, w ω i • x i‖ ^ 2 ∂P ≤
      ∑ i ∈ S, weightSecondMoment P (fun ω ↦ w ω i) * ‖x i‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpt : ∀ ω, ‖∑ i ∈ S, w ω i • x i‖ ^ 2 ≤
      (m : ℝ) * ∑ i ∈ S, (w ω i) ^ 2 * ‖x i‖ ^ 2 := fun ω ↦ by
    simpa [hScard] using norm_sum_smul_sq_le_card_mul_sum S (w ω) x
  have hw_sq : ∀ i ∈ S, Integrable (fun ω ↦ (w ω i) ^ 2) P := fun i hi ↦
    (hw_mem i hi).integrable_sq
  have hrhs_int : Integrable (fun ω ↦ (m : ℝ) * ∑ i ∈ S, (w ω i) ^ 2 * ‖x i‖ ^ 2) P :=
    Integrable.const_mul (integrable_finsetSum S fun i hi ↦ (hw_sq i hi).mul_const _) _
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ S, w ω i • x i) P :=
    Finset.aestronglyMeasurable_fun_sum S fun i hi ↦
      (hw_mem i hi).aestronglyMeasurable.smul_const _
  have hint_sq : Integrable (fun ω ↦ ‖∑ i ∈ S, w ω i • x i‖ ^ 2) P := by
    refine Integrable.mono' hrhs_int (hmeas.norm.pow 2) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ω
  have hint_le := integral_mono hint_sq hrhs_int hpt
  rw [integral_const_mul,
    integral_finsetSum S (fun i hi ↦ (hw_sq i hi).mul_const _)] at hint_le
  have h_sum_eq :
      ∑ i ∈ S, ∫ ω, (w ω i) ^ 2 * ‖x i‖ ^ 2 ∂P =
        ∑ i ∈ S, weightSecondMoment P (fun ω ↦ w ω i) * ‖x i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_mul_const, weightSecondMoment_def]
  rw [h_sum_eq] at hint_le
  rw [one_div, inv_mul_le_iff₀ hm_pos]
  exact hint_le

/-- When `S` is random with `|S| = m > 0` and `ω_i = 0` outside `S` almost surely,
`(1 / m) * E[‖∑_{i ∈ S} ω_i x_i‖^2] ≤ ∑_{i=1}^n γ_i * ‖x_i‖^2` summed over all `n` clients. -/
theorem lem2_repaired {P : Measure Ω} {n m : ℕ} (hm : 0 < m)
    {S : Ω → Finset (Fin n)} {w : Ω → Fin n → ℝ}
    (hScard : ∀ᵐ ω ∂P, (S ω).card = m) (hw_zero : ∀ᵐ ω ∂P, ∀ i ∉ S ω, w ω i = 0)
    (hw_mem : ∀ i : Fin n, MemLp (fun ω ↦ w ω i) 2 P) (x : Fin n → E) :
    (1 / (m : ℝ)) * ∫ ω, ‖∑ i ∈ S ω, w ω i • x i‖ ^ 2 ∂P ≤
      ∑ i : Fin n, weightSecondMoment P (fun ω ↦ w ω i) * ‖x i‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hw_sq : ∀ i : Fin n, Integrable (fun ω ↦ (w ω i) ^ 2) P := fun i ↦
    (hw_mem i).integrable_sq
  have hrhs_int : Integrable (fun ω ↦ (m : ℝ) * ∑ i : Fin n, (w ω i) ^ 2 * ‖x i‖ ^ 2) P :=
    Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ (hw_sq i).mul_const _) _
  have h_sum_ae : (fun ω ↦ ‖∑ i ∈ S ω, w ω i • x i‖ ^ 2) =ᵐ[P]
      fun ω ↦ ‖∑ i : Fin n, w ω i • x i‖ ^ 2 := by
    filter_upwards [hw_zero] with ω hω
    congr 2
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp [hω i hi]
  have h_le_ae : (fun ω ↦ ‖∑ i ∈ S ω, w ω i • x i‖ ^ 2) ≤ᵐ[P]
      fun ω ↦ (m : ℝ) * ∑ i : Fin n, (w ω i) ^ 2 * ‖x i‖ ^ 2 := by
    filter_upwards [hScard] with ω hcard
    have h1 := norm_sum_smul_sq_le_card_mul_sum (S ω) (w ω) x
    rw [hcard] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m))
    refine Finset.sum_le_univ_sum_of_nonneg fun i ↦ by positivity
  have hmeas_full : AEStronglyMeasurable (fun ω ↦ ‖∑ i : Fin n, w ω i • x i‖ ^ 2) P :=
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (hw_mem i).aestronglyMeasurable.smul_const _).norm.pow 2
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖∑ i ∈ S ω, w ω i • x i‖ ^ 2) P :=
    hmeas_full.congr h_sum_ae.symm
  have hint_sq : Integrable (fun ω ↦ ‖∑ i ∈ S ω, w ω i • x i‖ ^ 2) P := by
    refine Integrable.mono' hrhs_int hmeas ?_
    filter_upwards [h_le_ae] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hω
  have hint_le := integral_mono_ae hint_sq hrhs_int h_le_ae
  rw [integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ ↦ (hw_sq i).mul_const _)] at hint_le
  have h_sum_eq :
      ∑ i : Fin n, ∫ ω, (w ω i) ^ 2 * ‖x i‖ ^ 2 ∂P =
        ∑ i : Fin n, weightSecondMoment P (fun ω ↦ w ω i) * ‖x i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_mul_const, weightSecondMoment_def]
  rw [h_sum_eq] at hint_le
  rw [one_div, inv_mul_le_iff₀ hm_pos]
  exact hint_le

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` showing that for a random subset `S`, evaluating
`∑_{i ∈ S(ω₀)} γ_i * ‖x_i‖^2` at a realization `ω₀` can be strictly smaller than
`(1 / m) * E[‖∑_{i ∈ S} ω_i x_i‖^2]`: for `n = 2`, `m = 1`, uniform selection over `{{0}, {1}}`,
and `x = (e₀, 0)`, at `S = {1}` the right-hand side is `0` while the left-hand side is `1 / 2`. -/
theorem lem2_random_subset_counterexample :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (S : Bool → Finset (Fin 2)) (w : Bool → Fin 2 → ℝ)
      (x : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ b, (S b).card = 1 ∧ (∀ i, 0 ≤ w b i) ∧ (∀ i ∉ S b, w b i = 0) ∧
        ∑ i ∈ S b, w b i = 1) ∧
      ∑ i ∈ S false, weightSecondMoment P (fun b ↦ w b i) * ‖x i‖ ^ 2 <
        (1 / (1 : ℝ)) * ∫ b, ‖∑ i ∈ S b, w b i • x i‖ ^ 2 ∂P := by
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simpa [P] using ENNReal.inv_two_add_inv_two
  let S : Bool → Finset (Fin 2) := fun b ↦ if b then {0} else {1}
  let w : Bool → Fin 2 → ℝ := fun b i ↦ if i ∈ S b then 1 else 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, 0]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨P, hP, S, w, x, ?_, ?_⟩
  · intro b
    cases b <;> simp [S, w]
  · have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    have h_true : ∫ b, ‖∑ i ∈ S b, w b i • x i‖ ^ 2 ∂((1 / 2 : ℝ≥0∞) • Measure.dirac true) =
        1 / 2 := by
      simp [S, w, x, he₀]
    have h_false : ∫ b, ‖∑ i ∈ S b, w b i • x i‖ ^ 2 ∂((1 / 2 : ℝ≥0∞) • Measure.dirac false) =
        0 := by
      simp [S, w, x]
    have hint : (1 / (1 : ℝ)) * ∫ b, ‖∑ i ∈ S b, w b i • x i‖ ^ 2 ∂P = 1 / 2 := by
      rw [one_div_one, one_mul]
      dsimp only [P]
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite, h_true, h_false,
        add_zero]
    have hrhs : ∑ i ∈ S false, weightSecondMoment P (fun b ↦ w b i) * ‖x i‖ ^ 2 = 0 := by
      simp [S, x]
    rw [hint, hrhs]
    norm_num

end WeightedVectorSums

/-! ### Expected Average Discrepancy Between Global and Local Models -/

section LocalDiscrepancy

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]

/-- For `0 < μ ≤ L` and `0 < K`, the decaying learning rate `decayStepsize μ L K` satisfies
`decayStepsize μ L K t ≤ 2 * decayStepsize μ L K (t + 1)` for every round `t : ℕ`. -/
theorem decayStepsize_le_two_mul_succ {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) {K : ℕ}
    (hK : 0 < K) (t : ℕ) :
    decayStepsize μ L K t ≤ 2 * decayStepsize μ L K (t + 1) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hγ_ge : (1 : ℝ) ≤ gammaConst μ L K := by
    rw [gammaConst_def, le_div_iff₀ hμ]
    have hK_prod : (1 : ℝ) ≤ 4 * (K : ℝ) * ((K : ℝ) + 1) := by nlinarith
    nlinarith
  have hγ_pos : 0 < gammaConst μ L K := by linarith
  have hden0 : 0 < μ * ((t : ℝ) + gammaConst μ L K) := by positivity
  have hden1 : 0 < μ * (((t + 1 : ℕ) : ℝ) + gammaConst μ L K) := by positivity
  rw [decayStepsize_def, decayStepsize_def]
  rw [show 2 * (1 / (μ * (((t + 1 : ℕ) : ℝ) + gammaConst μ L K))) =
      2 / (μ * (((t + 1 : ℕ) : ℝ) + gammaConst μ L K)) by ring]
  rw [div_le_div_iff₀ hden0 hden1]
  push_cast
  nlinarith [show (0 : ℝ) ≤ t by positivity]

/-- Under bounded gradient second moments `E[‖d_i‖^2] ≤ G^2`, independence of the selection
indicators and previous-round weights from the gradient differences, and `0 ≤ η_prev ≤ 2 * η_curr`,
the expected average squared discrepancy between `θ_global` and `θ_local` satisfies
`(1 / m) * E[∑_{k ∈ S_curr} ‖θ_global - θ_local k‖^2] ≤ 16 * G^2 * η_curr^2 * K^2 * m * (Σ + 1)`. -/
theorem lem3_local_discrepancy {P : Measure Ω} [IsProbabilityMeasure P] {n m K : ℕ}
    (hm : 0 < m) {η_prev η_curr G : ℝ} (hη_prev : 0 ≤ η_prev) (hη_le : η_prev ≤ 2 * η_curr)
    {S_prev S_curr : Ω → Finset (Fin n)} {w_prev : Ω → Fin n → ℝ}
    {θ_prev : Ω → E} {d : Ω → Fin n → E} {θ_local : Ω → Fin n → E} {θ_global : Ω → E}
    (hLocal : ∀ ω k, θ_local ω k = localModelUpdate (θ_prev ω) η_prev K (d ω k))
    (hGlobal : ∀ ω, θ_global ω = globalAggregate (S_prev ω) (w_prev ω) (θ_local ω))
    (hS_prev : ∀ᵐ ω ∂P, (S_prev ω).card = m)
    (hS_curr : ∀ᵐ ω ∂P, (S_curr ω).card = m)
    (hw_nonneg : ∀ᵐ ω ∂P, ∀ i, 0 ≤ w_prev ω i)
    (hw_zero : ∀ᵐ ω ∂P, ∀ i ∉ S_prev ω, w_prev ω i = 0)
    (hw_sum : ∀ᵐ ω ∂P, ∑ i ∈ S_prev ω, w_prev ω i = 1)
    (hw_mem : ∀ i, MemLp (fun ω ↦ w_prev ω i) 2 P)
    (hd_mem : ∀ i, MemLp (fun ω ↦ d ω i) 2 P)
    (hd_bound : ∀ i, ∫ ω, ‖d ω i‖ ^ 2 ∂P ≤ G ^ 2)
    (hSel_meas : ∀ k : Fin n, MeasurableSet {ω | k ∈ S_curr ω})
    (hIndep : ∀ i k : Fin n,
      (fun ω ↦ if k ∈ S_curr ω then (w_prev ω i) ^ 2 else 0) ⟂ᵢ[P]
        (fun ω ↦ ‖d ω i - d ω k‖ ^ 2)) :
    (1 / (m : ℝ)) * ∫ ω, ∑ k ∈ S_curr ω, ‖θ_global ω - θ_local ω k‖ ^ 2 ∂P ≤
      16 * G ^ 2 * η_curr ^ 2 * (K : ℝ) ^ 2 * (m : ℝ) *
        (totalWeightVariance P (fun i ω ↦ w_prev ω i) + 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hη_curr : 0 ≤ η_curr := by linarith
  have hw_full_sum : ∀ᵐ ω ∂P, ∑ i : Fin n, w_prev ω i = 1 := by
    filter_upwards [hw_zero, hw_sum] with ω hzero hsum
    rw [← hsum]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hzero i hi).symm
  have hd_diff_mem : ∀ i k : Fin n, MemLp (fun ω ↦ d ω i - d ω k) 2 P :=
    fun i k ↦ (hd_mem i).sub (hd_mem k)
  have hd_diff_int : ∀ i k : Fin n, Integrable (fun ω ↦ ‖d ω i - d ω k‖ ^ 2) P :=
    fun i k ↦ (memLp_two_iff_integrable_sq_norm (hd_diff_mem i k).aestronglyMeasurable).mp
      (hd_diff_mem i k)
  have hd_diff_bound : ∀ i k : Fin n, ∫ ω, ‖d ω i - d ω k‖ ^ 2 ∂P ≤ 4 * G ^ 2 := by
    intro i k
    have hpt : ∀ ω, ‖d ω i - d ω k‖ ^ 2 ≤ 2 * ‖d ω i‖ ^ 2 + 2 * ‖d ω k‖ ^ 2 := by
      intro ω
      have htri : ‖d ω i - d ω k‖ ≤ ‖d ω i‖ + ‖d ω k‖ := norm_sub_le _ _
      have hsq : ‖d ω i - d ω k‖ ^ 2 ≤ (‖d ω i‖ + ‖d ω k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖d ω i‖ - ‖d ω k‖)]
    have hi2 := (memLp_two_iff_integrable_sq_norm (hd_mem i).aestronglyMeasurable).mp (hd_mem i)
    have hk2 := (memLp_two_iff_integrable_sq_norm (hd_mem k).aestronglyMeasurable).mp (hd_mem k)
    have h1 := integral_mono (hd_diff_int i k) ((hi2.const_mul 2).add (hk2.const_mul 2)) hpt
    dsimp only [Pi.add_apply] at h1
    rw [integral_add (hi2.const_mul 2) (hk2.const_mul 2), integral_const_mul,
      integral_const_mul] at h1
    linarith [hd_bound i, hd_bound k]
  let fSel : Fin n → Fin n → Ω → ℝ := fun i k ω ↦
    if k ∈ S_curr ω then (w_prev ω i) ^ 2 else 0
  have hfSel_int : ∀ i k : Fin n, Integrable (fSel i k) P := by
    intro i k
    exact ((hw_mem i).integrable_sq.indicator (hSel_meas k)).congr (ae_of_all P fun ω ↦ by
      simp [fSel, Set.indicator])
  have hprod_int : ∀ i k : Fin n,
      Integrable (fun ω ↦ fSel i k ω * ‖d ω i - d ω k‖ ^ 2) P := by
    intro i k
    exact (hIndep i k).integrable_mul (hfSel_int i k) (hd_diff_int i k)
  have hRHS_int :
      Integrable (fun ω ↦ (η_prev * (K : ℝ)) ^ 2 * (m : ℝ) *
        ∑ k : Fin n, ∑ i : Fin n, fSel i k ω * ‖d ω i - d ω k‖ ^ 2) P := by
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
    exact integrable_finsetSum Finset.univ fun i _ ↦ hprod_int i k
  have hdiff_id : ∀ ω, ∑ i ∈ S_prev ω, w_prev ω i = 1 →
      ∀ k : Fin n,
        θ_global ω - θ_local ω k =
          (η_prev * (K : ℝ)) • ∑ i ∈ S_prev ω, w_prev ω i • (d ω k - d ω i) := by
    intro ω hsum k
    rw [hGlobal ω, globalAggregate_def, hLocal ω k, localModelUpdate_def]
    calc
      (∑ i ∈ S_prev ω, w_prev ω i • θ_local ω i) - (θ_prev ω - (η_prev * K) • d ω k)
        = (∑ i ∈ S_prev ω, w_prev ω i • θ_local ω i) -
            ∑ i ∈ S_prev ω, w_prev ω i • (θ_prev ω - (η_prev * K) • d ω k) := by
            rw [← Finset.sum_smul, hsum, one_smul]
      _ = ∑ i ∈ S_prev ω, (w_prev ω i • θ_local ω i -
            w_prev ω i • (θ_prev ω - (η_prev * K) • d ω k)) := by rw [Finset.sum_sub_distrib]
      _ = ∑ i ∈ S_prev ω, w_prev ω i • ((η_prev * K) • (d ω k - d ω i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hLocal ω i, localModelUpdate_def, ← smul_sub]
            congr 1
            rw [smul_sub]
            abel
      _ = (η_prev * K) • ∑ i ∈ S_prev ω, w_prev ω i • (d ω k - d ω i) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  have h_ae_eq :
      (fun ω ↦ ∑ k ∈ S_curr ω, ‖θ_global ω - θ_local ω k‖ ^ 2) =ᵐ[P]
        fun ω ↦ ∑ k : Fin n, (if k ∈ S_curr ω then (1 : ℝ) else 0) *
          ‖(η_prev * (K : ℝ)) • ∑ i : Fin n, w_prev ω i • (d ω k - d ω i)‖ ^ 2 := by
    filter_upwards [hw_zero, hw_sum] with ω hzero hsum
    calc
      ∑ k ∈ S_curr ω, ‖θ_global ω - θ_local ω k‖ ^ 2
        = ∑ k ∈ S_curr ω,
            ‖(η_prev * (K : ℝ)) • ∑ i ∈ S_prev ω, w_prev ω i • (d ω k - d ω i)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [hdiff_id ω hsum k]
      _ = ∑ k ∈ S_curr ω,
            ‖(η_prev * (K : ℝ)) • ∑ i : Fin n, w_prev ω i • (d ω k - d ω i)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            congr 3
            exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by simp [hzero i hi]
      _ = ∑ k : Fin n, (if k ∈ S_curr ω then (1 : ℝ) else 0) *
            ‖(η_prev * (K : ℝ)) • ∑ i : Fin n, w_prev ω i • (d ω k - d ω i)‖ ^ 2 := by
            simp [Finset.sum_ite_mem]
  have hmeas_lhs :
      AEStronglyMeasurable (fun ω ↦ ∑ k ∈ S_curr ω, ‖θ_global ω - θ_local ω k‖ ^ 2) P := by
    refine AEStronglyMeasurable.congr ?_ h_ae_eq.symm
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
    have hind : AEStronglyMeasurable (fun ω ↦ if k ∈ S_curr ω then (1 : ℝ) else 0) P :=
      (Measurable.ite (hSel_meas k) measurable_const measurable_const).aestronglyMeasurable
    have hvec : AEStronglyMeasurable
        (fun ω ↦ (η_prev * (K : ℝ)) • ∑ i : Fin n, w_prev ω i • (d ω k - d ω i)) P := by
      refine AEStronglyMeasurable.const_smul ?_ _
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      exact (hw_mem i).aestronglyMeasurable.smul
        ((hd_mem k).aestronglyMeasurable.sub (hd_mem i).aestronglyMeasurable)
    exact hind.mul (hvec.norm.pow 2)
  have hpt_bound : ∀ᵐ ω ∂P, ∑ k ∈ S_curr ω, ‖θ_global ω - θ_local ω k‖ ^ 2 ≤
      (η_prev * (K : ℝ)) ^ 2 * (m : ℝ) *
        ∑ k : Fin n, ∑ i : Fin n, fSel i k ω * ‖d ω i - d ω k‖ ^ 2 := by
    filter_upwards [hS_prev, hw_zero, hw_sum] with ω hSprev _ hsum
    calc
      ∑ k ∈ S_curr ω, ‖θ_global ω - θ_local ω k‖ ^ 2
        = ∑ k ∈ S_curr ω,
            (η_prev * (K : ℝ)) ^ 2 *
              ‖∑ i ∈ S_prev ω, w_prev ω i • (d ω k - d ω i)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hdiff_id ω hsum k, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      _ ≤ ∑ k ∈ S_curr ω,
            (η_prev * (K : ℝ)) ^ 2 *
              ((m : ℝ) * ∑ i ∈ S_prev ω, (w_prev ω i) ^ 2 * ‖d ω k - d ω i‖ ^ 2) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have hcs := norm_sum_smul_sq_le_card_mul_sum (S_prev ω) (w_prev ω)
              (fun i ↦ d ω k - d ω i)
            rwa [hSprev] at hcs
      _ ≤ ∑ k ∈ S_curr ω,
            (η_prev * (K : ℝ)) ^ 2 *
              ((m : ℝ) * ∑ i : Fin n, (w_prev ω i) ^ 2 * ‖d ω i - d ω k‖ ^ 2) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
            calc
              ∑ i ∈ S_prev ω, (w_prev ω i) ^ 2 * ‖d ω k - d ω i‖ ^ 2
                = ∑ i ∈ S_prev ω, (w_prev ω i) ^ 2 * ‖d ω i - d ω k‖ ^ 2 := by
                    refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
              _ ≤ ∑ i : Fin n, (w_prev ω i) ^ 2 * ‖d ω i - d ω k‖ ^ 2 :=
                    Finset.sum_le_univ_sum_of_nonneg fun i ↦ by positivity
      _ = (η_prev * (K : ℝ)) ^ 2 * (m : ℝ) *
            ∑ k : Fin n, ∑ i : Fin n, fSel i k ω * ‖d ω i - d ω k‖ ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
            congr 2
            have hfilt : Finset.univ.filter (· ∈ S_curr ω) = S_curr ω := by
              ext k; simp
            rw [← hfilt, Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hk : k ∈ S_curr ω
            · simp [fSel, hk]
            · simp [fSel, hk]
  have hint_lhs : Integrable (fun ω ↦ ∑ k ∈ S_curr ω, ‖θ_global ω - θ_local ω k‖ ^ 2) P := by
    refine Integrable.mono' hRHS_int hmeas_lhs ?_
    filter_upwards [hpt_bound] with ω hω
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact hω
  have hint_mono := integral_mono_ae hint_lhs hRHS_int hpt_bound
  rw [integral_const_mul,
    integral_finsetSum Finset.univ (fun k _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦ hprod_int i k)] at hint_mono
  have hindep_eval :
      ∑ k : Fin n, ∫ ω, ∑ i : Fin n, fSel i k ω * ‖d ω i - d ω k‖ ^ 2 ∂P =
        ∑ k : Fin n, ∑ i : Fin n,
          (∫ ω, fSel i k ω ∂P) * (∫ ω, ‖d ω i - d ω k‖ ^ 2 ∂P) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun i _ ↦ hprod_int i k]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (hIndep i k).integral_fun_mul_eq_mul_integral
      (hfSel_int i k).aestronglyMeasurable (hd_diff_int i k).aestronglyMeasurable
  have hsum_sel_bound :
      ∑ k : Fin n, ∑ i : Fin n,
          (∫ ω, fSel i k ω ∂P) * (∫ ω, ‖d ω i - d ω k‖ ^ 2 ∂P) ≤
        4 * G ^ 2 * (m : ℝ) * ∑ i : Fin n, weightSecondMoment P (fun ω ↦ w_prev ω i) := by
    calc
      ∑ k : Fin n, ∑ i : Fin n, (∫ ω, fSel i k ω ∂P) * (∫ ω, ‖d ω i - d ω k‖ ^ 2 ∂P)
        ≤ ∑ k : Fin n, ∑ i : Fin n, (∫ ω, fSel i k ω ∂P) * (4 * G ^ 2) := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
            refine mul_le_mul_of_nonneg_left (hd_diff_bound i k) ?_
            exact integral_nonneg fun ω ↦ by
              by_cases hk : k ∈ S_curr ω <;> simp [fSel, hk, sq_nonneg]
      _ = 4 * G ^ 2 * ∑ i : Fin n, ∑ k : Fin n, ∫ ω, fSel i k ω ∂P := by
            rw [Finset.sum_comm]
            simp_rw [← Finset.sum_mul]
            rw [mul_comm]
      _ = 4 * G ^ 2 * ∑ i : Fin n, ∫ ω, ∑ k : Fin n, fSel i k ω ∂P := by
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_finsetSum Finset.univ fun k _ ↦ hfSel_int i k]
      _ = 4 * G ^ 2 * ∑ i : Fin n, (m : ℝ) * weightSecondMoment P (fun ω ↦ w_prev ω i) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [weightSecondMoment_def, ← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [hS_curr] with ω hcard
            calc
              ∑ k : Fin n, fSel i k ω
                = ∑ k ∈ S_curr ω, (w_prev ω i) ^ 2 := by
                    simp [fSel, Finset.sum_ite_mem]
              _ = (S_curr ω).card * (w_prev ω i) ^ 2 := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ = (m : ℝ) * (w_prev ω i) ^ 2 := by rw [hcard]
      _ = 4 * G ^ 2 * (m : ℝ) * ∑ i : Fin n, weightSecondMoment P (fun ω ↦ w_prev ω i) := by
            rw [← Finset.mul_sum]; ring
  rw [hindep_eval] at hint_mono
  have h1 :
      ∫ ω, ∑ k ∈ S_curr ω, ‖θ_global ω - θ_local ω k‖ ^ 2 ∂P ≤
        (η_prev * (K : ℝ)) ^ 2 * (m : ℝ) *
          (4 * G ^ 2 * (m : ℝ) * (totalWeightVariance P (fun i ω ↦ w_prev ω i) + 1)) := by
    refine hint_mono.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine hsum_sel_bound.trans ?_
    exact mul_le_mul_of_nonneg_left
      (sum_weightSecondMoment_le hw_mem hw_nonneg hw_full_sum) (by positivity)
  have hη_sq : η_prev ^ 2 ≤ 4 * η_curr ^ 2 := by nlinarith
  have h2 :
      (1 / (m : ℝ)) * ∫ ω, ∑ k ∈ S_curr ω, ‖θ_global ω - θ_local ω k‖ ^ 2 ∂P ≤
        (1 / (m : ℝ)) *
          ((η_prev * (K : ℝ)) ^ 2 * (m : ℝ) *
            (4 * G ^ 2 * (m : ℝ) * (totalWeightVariance P (fun i ω ↦ w_prev ω i) + 1))) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  refine h2.trans ?_
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hsigma_nonneg : 0 ≤ totalWeightVariance P (fun i ω ↦ w_prev ω i) + 1 := by
    have hvar_nonneg : ∀ i : Fin n, 0 ≤ ProbabilityTheory.variance (fun ω ↦ w_prev ω i) P :=
      fun i ↦ variance_nonneg _ _
    have hsum_nonneg : 0 ≤ totalWeightVariance P (fun i ω ↦ w_prev ω i) := by
      rw [totalWeightVariance_def]
      exact Finset.sum_nonneg fun i _ ↦ hvar_nonneg i
    linarith
  calc
    (1 / (m : ℝ)) * ((η_prev * (K : ℝ)) ^ 2 * (m : ℝ) *
        (4 * G ^ 2 * (m : ℝ) * (totalWeightVariance P (fun i ω ↦ w_prev ω i) + 1)))
      = 4 * G ^ 2 * η_prev ^ 2 * (K : ℝ) ^ 2 * (m : ℝ) *
          (totalWeightVariance P (fun i ω ↦ w_prev ω i) + 1) := by
          field_simp [hm_ne]
    _ ≤ 4 * G ^ 2 * (4 * η_curr ^ 2) * (K : ℝ) ^ 2 * (m : ℝ) *
          (totalWeightVariance P (fun i ω ↦ w_prev ω i) + 1) := by
          gcongr
    _ = 16 * G ^ 2 * η_curr ^ 2 * (K : ℝ) ^ 2 * (m : ℝ) *
          (totalWeightVariance P (fun i ω ↦ w_prev ω i) + 1) := by ring

end LocalDiscrepancy

/-! ### Convexity Bound on Global Squared Error -/

section GlobalConvexityBound

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]

/-- If `θ_global = globalAggregate S w θ_local` with nonnegative weights summing almost surely
to `1` on `S`, then `E[‖θ_global - θStar‖^2] ≤ E[∑_{k ∈ S} ω_k * ‖θ_local k - θStar‖^2]`. -/
theorem lem4_global_sq_dist_le {P : Measure Ω} {n : ℕ}
    {S : Ω → Finset (Fin n)} {w : Ω → Fin n → ℝ}
    {θ_local : Ω → Fin n → E} {θ_global : Ω → E} (θStar : E)
    (hGlobal : ∀ ω, θ_global ω = globalAggregate (S ω) (w ω) (θ_local ω))
    (hw_nonneg : ∀ᵐ ω ∂P, ∀ k ∈ S ω, 0 ≤ w ω k)
    (hw_sum : ∀ᵐ ω ∂P, ∑ k ∈ S ω, w ω k = 1)
    (hInt_lhs : Integrable (fun ω ↦ ‖θ_global ω - θStar‖ ^ 2) P)
    (hInt_rhs : Integrable (fun ω ↦ ∑ k ∈ S ω, w ω k * ‖θ_local ω k - θStar‖ ^ 2) P) :
    ∫ ω, ‖θ_global ω - θStar‖ ^ 2 ∂P ≤
      ∫ ω, ∑ k ∈ S ω, w ω k * ‖θ_local ω k - θStar‖ ^ 2 ∂P := by
  refine integral_mono_ae hInt_lhs hInt_rhs ?_
  filter_upwards [hw_nonneg, hw_sum] with ω hnonneg hsum
  have hdiff : θ_global ω - θStar = ∑ k ∈ S ω, w ω k • (θ_local ω k - θStar) := by
    rw [hGlobal ω, globalAggregate_def]
    calc
      ∑ k ∈ S ω, w ω k • θ_local ω k - θStar
        = (∑ k ∈ S ω, w ω k • θ_local ω k) - ∑ k ∈ S ω, w ω k • θStar := by
            rw [← Finset.sum_smul, hsum, one_smul]
      _ = ∑ k ∈ S ω, (w ω k • θ_local ω k - w ω k • θStar) := by rw [Finset.sum_sub_distrib]
      _ = ∑ k ∈ S ω, w ω k • (θ_local ω k - θStar) := by
            refine Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
  rw [hdiff]
  exact norm_sum_smul_sq_le_sum_mul_norm_sq (S ω) hnonneg hsum (fun k ↦ θ_local ω k - θStar)

end GlobalConvexityBound

end Papers.arxiv_2505_05099
