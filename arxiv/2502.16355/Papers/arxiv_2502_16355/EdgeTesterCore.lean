module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Xi Chen,
   Simeon Ristic, C. Seshadhri, and Erik Waingarten, "Monotonicity Testing of High-Dimensional
   Distributions with Subcube Conditioning", arXiv:2502.16355 (v1),
   https://arxiv.org/abs/2502.16355v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16355.RealTalagrand
public import Papers.arxiv_2502_16355.QueryTree

import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Edge Tester Primitives, Hoeffding Tails, Sequential Composition, and Dyadic Helpers

Core probabilistic and combinatorial infrastructure for the monotonicity testing upper bound of
Chakrabarty, Chen, Ristic, Seshadhri, and Waingarten (*Monotonicity Testing of High-Dimensional
Distributions with Subcube Conditioning*, `arXiv:2502.16355v1`), proved under standard Lean axioms:

1. **Product-measure bridge & Hoeffding bounds**: connects `prodPMF` on `Fin m → α` to
   `MeasureTheory.Measure.pi` and proves one-sided Hoeffding tails via
   `ProbabilityTheory.HasBoundedDifferences` for `countPred` and `coordFalseCount`.
2. **Sequential randomized subcube combinator (`seqAndList`)**: composes independent randomized
   subcube algorithms, preserving `IsCoordOracleAlg` with exact multiplicative acceptance.
3. **Single-edge subcube query test (`edgeQueryTest`, `singleEdgeTest`)**: samples `x ~ p`,
   `i ~ Uniform(Fin n)`, and queries `Subcube.ofVertexFinset x {i}` `m` times.
4. **Dyadic pigeonhole helpers**: threshold pruning and dyadic interval pigeonhole bounds.
5. **Literal threshold counterexample**: constructs `edgeErratumWitnessPMF` (`n = 2`, `1/4`-far
   from monotone) refuting the literal `1 / 2 + √η` conditional probability bound and the
   `m * (1 / 2 + √η / 2)` threshold `≤ 0.01` claim (`testing-monotonicity.tex:28, 64`).

## Source correspondence

- `testing-monotonicity.tex` lines 19–85 (`\ref{fig:alg}`, Completeness Lemma). Uses the
  repaired symmetric rejection threshold
  `m * (1 / 2 + √η / 4)` (margin `δ = √η / 4`, Hoeffding exponent `m * η / 8`).

## Formalization notes

- `testing-monotonicity.tex` (lines 28, 64, `\ref{fig:alg}` and `\label{lem:far-case-reject}`):
  asserts conditional `-1` probability `≥ 1 / 2 + √η` (the sharp bound from
  `edgeRatio p x i ≥ η` is `1 / 2 + √η / 2`) and sets the rejection threshold to
  `m * (1 / 2 + √η / 2)` while claiming non-rejection probability `≤ 0.01`. For `n = 2`,
  `edgeErratumWitnessPMF` is `1 / 4`-far from monotone (`edgeErratumWitnessPMF`,
  `isEpsFarFromMonotone_edgeErratumWitnessPMF`) and has exact edge ratio `η = 1 / 4` with
  conditional `-1` probability `3 / 4 < 1 / 2 + √(1/4)`
  (`literalEdgeQueryTest_condProb_lt_half_add_sqrt`) and acceptance probability `175 / 256 > 0.01`
  at `m = 4` (`algAcceptProb_literalEdgeQueryTest_fin_two_four`), indeed `> 0.01` for every `m ≥ 1`
  (`zero_point_zero_one_lt_algAcceptProb_literalEdgeQueryTest_fin_two`). See `README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2502_16355

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### 1. Product-Measure Bridge, Empirical Frequency, and Hoeffding Bounds -/

/-- Number of sample indices `k : Fin m` satisfying `pred (samples k) = true`. -/
def countPred {α : Type*} (pred : α → Bool) {m : ℕ} (samples : Fin m → α) : ℕ :=
  (Finset.univ.filter (fun k : Fin m ↦ pred (samples k) = true)).card

/-- Definitional expansion of `countPred`. -/
lemma countPred_def {α : Type*} (pred : α → Bool) {m : ℕ} (samples : Fin m → α) :
    countPred pred samples =
      (Finset.univ.filter (fun k : Fin m ↦ pred (samples k) = true)).card := by rfl

/-- Evaluation lemma for `countPred`. -/
@[simp, grind =] lemma countPred_apply {α : Type*} (pred : α → Bool) {m : ℕ}
    (samples : Fin m → α) :
    countPred pred samples =
      (Finset.univ.filter (fun k : Fin m ↦ pred (samples k) = true)).card := by rfl

/-- Real cast of `countPred` written as a sum of `{0, 1}` indicators. -/
lemma natCast_countPred_eq_sum {α : Type*} (pred : α → Bool) {m : ℕ} (samples : Fin m → α) :
    (countPred pred samples : ℝ) =
      ∑ k : Fin m, if pred (samples k) = true then (1 : ℝ) else 0 := by
  rw [countPred_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by cases pred (samples k) <;> simp

/-- Number of sample indices `k : Fin m` whose `i`-th coordinate equals `false`. -/
def coordFalseCount {n m : ℕ} (i : Fin n) (samples : Fin m → Fin n → Bool) : ℕ :=
  countPred (fun z : Fin n → Bool ↦ !z i) samples

/-- Definitional expansion of `coordFalseCount`. -/
lemma coordFalseCount_def {n m : ℕ} (i : Fin n) (samples : Fin m → Fin n → Bool) :
    coordFalseCount i samples = countPred (fun z : Fin n → Bool ↦ !z i) samples := by rfl

/-- Evaluation lemma for `coordFalseCount`. -/
@[simp, grind =] lemma coordFalseCount_apply {n m : ℕ} (i : Fin n)
    (samples : Fin m → Fin n → Bool) :
    coordFalseCount i samples = countPred (fun z : Fin n → Bool ↦ !z i) samples := by rfl

private lemma toMeasure_prodPMF_fin {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {m : ℕ} (P : Fin m → PMF α) :
    (prodPMF P).toMeasure = Measure.pi (fun k ↦ (P k).toMeasure) := by
  refine Measure.ext fun s _ ↦ ?_
  have hs_fin : s.Finite := Set.toFinite s
  rw [← hs_fin.coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpi : ({x} : Set (Fin m → α)) = Set.pi Set.univ (fun k ↦ ({x k} : Set α)) := by
    ext y; simp [funext_iff]
  rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), prodPMF_apply, hpi,
    Measure.pi_pi]
  exact Finset.prod_congr rfl fun k _ ↦
    (PMF.toMeasure_apply_singleton (P k) (x k) (measurableSet_singleton (x k))).symm

private lemma integral_toMeasure_fintype {β : Type*} [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (Q : PMF β) (g : β → ℝ) :
    ∫ x, g x ∂Q.toMeasure = ∑ x : β, Q.toProbDist x * g x := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MeasureTheory.measureReal_def,
    PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x),
    ← PMF.toProbDist_apply, smul_eq_mul]

private lemma measureReal_toMeasure_eq_toProbDist_map {β : Type*} [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (Q : PMF β) (p : β → Bool) :
    Q.toMeasure.real {x | p x = true} = (Q.map p).toProbDist true := by
  classical
  cases nonempty_fintype β
  have hs_fin : ({x : β | p x = true}).Finite := Set.toFinite _
  rw [MeasureTheory.measureReal_def, ← hs_fin.coe_toFinset, ← sum_measure_singleton,
    ENNReal.toReal_sum (fun x _ ↦ measure_ne_top Q.toMeasure {x}), toProbDist_map_eq_sum_filter,
    show hs_fin.toFinset = Finset.univ.filter (fun x : β ↦ p x = true) by ext x; simp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x), PMF.toProbDist_apply]

private lemma toProbDist_map_not_coord_true {n : ℕ} (Q : PMF (Fin n → Bool)) (i : Fin n) :
    (Q.map (fun z ↦ !z i)).toProbDist true = (Q.map (fun z ↦ z i)).toProbDist false := by
  rw [toProbDist_map_eq_sum_filter, toProbDist_map_eq_sum_filter]; congr 1

private lemma integral_natCast_countPred {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (pred : α → Bool) (Q : PMF α) (m : ℕ) :
    ∫ S : Fin m → α, (countPred pred S : ℝ) ∂Measure.pi (fun _ : Fin m ↦ Q.toMeasure) =
      (m : ℝ) * (Q.map pred).toProbDist true := by
  classical
  cases nonempty_fintype α
  rw [← toMeasure_prodPMF_fin (fun _ : Fin m ↦ Q), integral_toMeasure_fintype]
  simp_rw [natCast_countPred_eq_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm (k : Fin m) :
      (∑ S : Fin m → α, (prodPMF (fun _ : Fin m ↦ Q)).toProbDist S *
        if pred (S k) = true then (1 : ℝ) else 0) = (Q.map pred).toProbDist true := by
    simp_rw [show ∀ S : Fin m → α, (prodPMF (fun _ : Fin m ↦ Q)).toProbDist S *
        (if pred (S k) = true then (1 : ℝ) else 0) =
        if pred (S k) = true then (prodPMF (fun _ : Fin m ↦ Q)).toProbDist S else 0 from
      fun S ↦ by cases pred (S k) <;> simp]
    rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun S : Fin m → α ↦ pred (S k) = true))
      (t := Finset.univ.filter (fun a : α ↦ pred a = true))
      (g := fun S : Fin m → α ↦ S k)
      (fun _ hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2⟩)
      (fun S ↦ (prodPMF (fun _ : Fin m ↦ Q)).toProbDist S), toProbDist_map_eq_sum_filter]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hfib : (Finset.univ.filter (fun S : Fin m → α ↦ pred (S k) = true)).filter
          (fun S ↦ S k = a) = Finset.univ.filter (fun S : Fin m → α ↦ S k = a) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa [h] using (Finset.mem_filter.mp ha).2, h⟩⟩
    rw [hfib]
    have hmap := toProbDist_map_eq_sum_filter (prodPMF (fun _ : Fin m ↦ Q)) (fun S ↦ S k) a
    rw [map_eval_prodPMF] at hmap
    convert hmap.symm
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma hasBoundedDifferences_natCast_countPred {α : Type*} (pred : α → Bool) (m : ℕ) :
    HasBoundedDifferences (fun S : Fin m → α ↦ (countPred pred S : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  rw [show (fun S : Fin m → α ↦ (countPred pred S : ℝ)) =
    fun S ↦ ∑ k : Fin m, if pred (S k) = true then (1 : ℝ) else 0 from
    funext (natCast_countPred_eq_sum pred)]
  exact hasBoundedDifferences_sum_coord (g := fun _ a ↦ if pred a = true then (1 : ℝ) else 0)
    (c := fun _ ↦ (1 : ℝ)) fun _ y y' ↦ by cases pred y <;> cases pred y' <;> norm_num

private lemma exp_tail_exponent_eq {m : ℕ} (hm : 0 < m) (δ : ℝ) :
    -2 * ((m : ℝ) * δ) ^ 2 / ∑ _ : Fin m, (1 : ℝ) ^ 2 = -2 * (m : ℝ) * δ ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hm_ne]

/-- One-sided upper Hoeffding tail for `countPred`: if `(Q.map pred).toProbDist true ≤ 1 / 2`,
then `Pr[countPred pred S > m * (1 / 2 + δ)] ≤ exp (-2 * m * δ ^ 2)`. -/
theorem prob_countPred_gt_le {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (pred : α → Bool) (Q : PMF α) (m : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hq : (Q.map pred).toProbDist true ≤ 1 / 2) :
    ((prodPMF (fun _ : Fin m ↦ Q)).map (fun S : Fin m → α ↦
        decide ((m : ℝ) * (1 / 2 + δ) < (countPred pred S : ℝ)))).toProbDist true ≤
      Real.exp (-2 * (m : ℝ) * δ ^ 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [countPred]
  · let μ : Fin m → Measure α := fun _ ↦ Q.toMeasure
    have htail := (hasBoundedDifferences_natCast_countPred pred m).measureReal_sub_integral_ge_le
      μ (measurable_of_finite _) (ε := (m : ℝ) * δ) (mul_nonneg (Nat.cast_nonneg m) hδ)
    have hsub : {S : Fin m → α | (m : ℝ) * (1 / 2 + δ) < (countPred pred S : ℝ)} ⊆
        {S : Fin m → α | (m : ℝ) * δ ≤ (countPred pred S : ℝ) -
          ∫ y, (countPred pred y : ℝ) ∂Measure.pi μ} := fun S hS ↦ by
      change (m : ℝ) * (1 / 2 + δ) < (countPred pred S : ℝ) at hS
      change (m : ℝ) * δ ≤ (countPred pred S : ℝ) - ∫ y, (countPred pred y : ℝ) ∂Measure.pi μ
      rw [integral_natCast_countPred]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hmeas : (prodPMF (fun _ : Fin m ↦ Q)).toMeasure.real
          {S : Fin m → α | decide ((m : ℝ) * (1 / 2 + δ) < (countPred pred S : ℝ)) = true} ≤
        Real.exp (-2 * (m : ℝ) * δ ^ 2) := by
      simp only [decide_eq_true_eq]; rw [toMeasure_prodPMF_fin (fun _ : Fin m ↦ Q)]
      exact (measureReal_mono hsub).trans (htail.trans_eq (by rw [exp_tail_exponent_eq hm δ]))
    rwa [measureReal_toMeasure_eq_toProbDist_map] at hmeas

/-- One-sided lower Hoeffding tail for `countPred`: if
`1 / 2 + 2 * δ ≤ (Q.map pred).toProbDist true`, then
`Pr[countPred pred S ≤ m * (1 / 2 + δ)] ≤ exp (-2 * m * δ ^ 2)`. -/
theorem prob_countPred_le_le {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (pred : α → Bool) (Q : PMF α) (m : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hq : 1 / 2 + 2 * δ ≤ (Q.map pred).toProbDist true) :
    ((prodPMF (fun _ : Fin m ↦ Q)).map (fun S : Fin m → α ↦
        decide ((countPred pred S : ℝ) ≤ (m : ℝ) * (1 / 2 + δ)))).toProbDist true ≤
      Real.exp (-2 * (m : ℝ) * δ ^ 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero]
    exact ((prodPMF (fun _ : Fin 0 ↦ Q)).map _).isProbDist_toProbDist.le_one true
  · let μ : Fin m → Measure α := fun _ ↦ Q.toMeasure
    have htail :=
      (hasBoundedDifferences_natCast_countPred pred m).measureReal_sub_integral_le_neg_le
        μ (measurable_of_finite _) (ε := (m : ℝ) * δ) (mul_nonneg (Nat.cast_nonneg m) hδ)
    have hsub : {S : Fin m → α | (countPred pred S : ℝ) ≤ (m : ℝ) * (1 / 2 + δ)} ⊆
        {S : Fin m → α | (countPred pred S : ℝ) -
          ∫ y, (countPred pred y : ℝ) ∂Measure.pi μ ≤ -((m : ℝ) * δ)} := fun S hS ↦ by
      change (countPred pred S : ℝ) ≤ (m : ℝ) * (1 / 2 + δ) at hS
      change (countPred pred S : ℝ) -
        ∫ y, (countPred pred y : ℝ) ∂Measure.pi μ ≤ -((m : ℝ) * δ)
      rw [integral_natCast_countPred]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hmeas : (prodPMF (fun _ : Fin m ↦ Q)).toMeasure.real
          {S : Fin m → α | decide ((countPred pred S : ℝ) ≤ (m : ℝ) * (1 / 2 + δ)) = true} ≤
        Real.exp (-2 * (m : ℝ) * δ ^ 2) := by
      simp only [decide_eq_true_eq]; rw [toMeasure_prodPMF_fin (fun _ : Fin m ↦ Q)]
      exact (measureReal_mono hsub).trans (htail.trans_eq (by rw [exp_tail_exponent_eq hm δ]))
    rwa [measureReal_toMeasure_eq_toProbDist_map] at hmeas

/-- Relative edge-violation lower bound (`ν(x, i) ≥ η > 0`) implies conditional `-1` (`false`)
probability on edge `Subcube.ofVertexFinset x {i}` is at least `1 / 2 + √η / 2`. -/
theorem toProbDist_map_eval_subcubeCondPMF_singleton_false_ge_of_sq_ratio_ge {n : ℕ}
    (p : PMF (Fin n → Bool)) (x : Fin n → Bool) (i : Fin n) {η : ℝ} (hη : 0 < η)
    (hsq : η ≤ (max (p.toProbDist (Function.update x i false) -
        p.toProbDist (Function.update x i true)) 0 /
        (p.toProbDist (Function.update x i false) +
          p.toProbDist (Function.update x i true))) ^ 2) :
    1 / 2 + Real.sqrt η / 2 ≤
      ((subcubeCondPMF p (Subcube.ofVertexFinset x {i})).map (fun y ↦ y i)).toProbDist false := by
  let a := p.toProbDist (Function.update x i false)
  let b := p.toProbDist (Function.update x i true)
  have hratio_pos : 0 < (max (a - b) 0 / (a + b)) ^ 2 := hη.trans_le hsq
  have hden_ne : a + b ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero, zero_pow two_ne_zero] at hratio_pos; exact lt_irrefl 0 hratio_pos
  have hden_pos : 0 < a + b :=
    lt_of_le_of_ne (add_nonneg (p.toProbDist_nonneg _) (p.toProbDist_nonneg _)) hden_ne.symm
  have hab : b < a := by
    by_contra hle; push Not at hle
    rw [max_eq_right (sub_nonpos.mpr hle), zero_div, zero_pow two_ne_zero] at hratio_pos
    exact lt_irrefl 0 hratio_pos
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [max_eq_left (sub_nonneg.mpr hab.le),
    Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hab.le) hden_pos.le)] at hsqrt
  rw [toProbDist_map_eval_subcubeCondPMF_singleton_false_of_pos p x i hden_pos]
  change 1 / 2 + Real.sqrt η / 2 ≤ a / (a + b)
  have hid : a / (a + b) = 1 / 2 + ((a - b) / (a + b)) / 2 := by field_simp [hden_pos.ne']; ring
  linarith

/-! ### 2. Sequential Randomized Subcube Testing Combinator -/

/-- Total query budget of a list of randomized subcube algorithms. -/
@[expose] def seqQueryBudget {n : ℕ} (algs : List (Σ q : ℕ, RandSubcubeAlg n q)) : ℕ :=
  (algs.map Sigma.fst).sum

/-- Definitional expansion of `seqQueryBudget`. -/
lemma seqQueryBudget_def {n : ℕ} (algs : List (Σ q : ℕ, RandSubcubeAlg n q)) :
    seqQueryBudget algs = (algs.map Sigma.fst).sum := by rfl

/-- Empty algorithm list has query budget `0`. -/
@[simp] lemma seqQueryBudget_nil (n : ℕ) : seqQueryBudget (n := n) [] = 0 := by rfl

/-- Query budget of a `cons` algorithm list adds the head budget. -/
@[simp] lemma seqQueryBudget_cons {n q : ℕ} (A : RandSubcubeAlg n q)
    (rest : List (Σ q' : ℕ, RandSubcubeAlg n q')) :
    seqQueryBudget (⟨q, A⟩ :: rest) = q + seqQueryBudget rest := by rfl

/-- Query budget of repeating a `q`-query algorithm `k` times is `k * q`. -/
lemma seqQueryBudget_replicate {n : ℕ} (k q : ℕ) (A : RandSubcubeAlg n q) :
    seqQueryBudget (List.replicate k ⟨q, A⟩) = k * q := by
  induction k with
  | zero => simp [seqQueryBudget_def]
  | succ k ih => rw [List.replicate_succ, seqQueryBudget_cons, ih]; ring

/-- Query budget distributes over `List.flatMap`. -/
lemma seqQueryBudget_flatMap {n : ℕ} {α : Type*} (l : List α)
    (f : α → List (Σ q : ℕ, RandSubcubeAlg n q)) :
    seqQueryBudget (l.flatMap f) = (l.map (fun a ↦ seqQueryBudget (f a))).sum := by
  induction l with
  | nil => simp [seqQueryBudget_def]
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [seqQueryBudget_def, List.map_append, List.sum_append, ← seqQueryBudget_def,
      ← seqQueryBudget_def, ih]

/-- Sequentially compose independent randomized subcube algorithms, accepting iff all accept. -/
noncomputable def seqAndList {n : ℕ} :
    (algs : List (Σ q : ℕ, RandSubcubeAlg n q)) → RandSubcubeAlg n (seqQueryBudget algs)
  | [] => PMF.pure (SubcubeProg.pure true)
  | ⟨_, A⟩ :: rest =>
    bindRandSubcubeProg A (fun b ↦ if b then seqAndList rest else PMF.pure (SubcubeProg.pure false))

/-- Definitional expansion of `seqAndList` on `[]`. -/
lemma seqAndList_nil (n : ℕ) :
    seqAndList (n := n) [] = PMF.pure (SubcubeProg.pure true) := by rfl

/-- Definitional expansion of `seqAndList` on `⟨q, A⟩ :: rest`. -/
lemma seqAndList_cons {n q : ℕ} (A : RandSubcubeAlg n q)
    (rest : List (Σ q' : ℕ, RandSubcubeAlg n q')) :
    seqAndList (⟨q, A⟩ :: rest) =
      bindRandSubcubeProg A
        (fun b ↦ if b then seqAndList rest else PMF.pure (SubcubeProg.pure false)) := by rfl

/-- `seqAndList` preserves `IsCoordOracleAlg` when every component does. -/
theorem isCoordOracleAlg_seqAndList {n : ℕ} :
    ∀ algs : List (Σ q : ℕ, RandSubcubeAlg n q),
      (∀ a ∈ algs, IsCoordOracleAlg a.2) → IsCoordOracleAlg (seqAndList algs)
  | [], _ => by
    rw [isCoordOracleAlg_iff]; intro T hT
    rw [seqAndList_nil, PMF.support_pure, Set.mem_singleton_iff] at hT; subst hT
    exact isCoordOracleProg_pure true
  | ⟨q, A⟩ :: rest, h => by
    rw [seqAndList_cons]
    refine isCoordOracleAlg_bindRandSubcubeProg
      (isCoordOracleAlg_iff.mp (h ⟨q, A⟩ List.mem_cons_self)) fun b ↦ ?_
    cases b
    · rw [isCoordOracleAlg_iff]; intro T hT
      rw [ite_eq_right Bool.false_ne_true, PMF.support_pure, Set.mem_singleton_iff] at hT
      subst hT; exact isCoordOracleProg_pure false
    · rw [ite_eq_left rfl]
      exact isCoordOracleAlg_seqAndList rest fun a ha ↦ h a (List.mem_cons_of_mem _ ha)

private lemma toProbDist_bind_if_true_eq {M₁ M₂ : PMF Bool} :
    (M₁.bind (fun b ↦ if b then M₂ else PMF.pure false)).toProbDist true =
      M₁.toProbDist true * M₂.toProbDist true := by
  rw [PMF.toProbDist_apply, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.toProbDist_apply, ENNReal.toReal_mul]

private lemma bind_eval_seqAndList_cons {n q : ℕ} (A : RandSubcubeAlg n q)
    (rest : List (Σ q' : ℕ, RandSubcubeAlg n q')) (p : PMF (Fin n → Bool)) :
    (seqAndList (⟨q, A⟩ :: rest)).bind (·.eval p) =
      (A.bind (·.eval p)).bind (fun b ↦
        if b then (seqAndList rest).bind (·.eval p) else PMF.pure false) := by
  change (bindRandSubcubeProg A (fun b ↦
    if b then seqAndList rest else PMF.pure (SubcubeProg.pure false))).bind (·.eval p) = _
  rw [bind_eval_bindRandSubcubeProg]; congr 1; ext b; cases b <;> simp

/-- Exact multiplicative acceptance probability of `seqAndList algs` on `p`. -/
theorem algAcceptProb_seqAndList {n : ℕ} (p : PMF (Fin n → Bool)) :
    ∀ algs : List (Σ q : ℕ, RandSubcubeAlg n q),
      algAcceptProb (seqAndList algs) p = (algs.map (fun a ↦ algAcceptProb a.2 p)).prod
  | [] => by simp [algAcceptProb_def, seqAndList_nil]
  | ⟨q, A⟩ :: rest => by
    rw [algAcceptProb_def, bind_eval_seqAndList_cons, toProbDist_bind_if_true_eq,
      ← algAcceptProb_def, ← algAcceptProb_def, algAcceptProb_seqAndList p rest,
      List.map_cons, List.prod_cons]

private lemma one_sub_sum_le_prod_one_sub :
    ∀ l : List ℝ, (∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) → 1 - l.sum ≤ (l.map (fun x ↦ 1 - x)).prod
  | [], _ => by simp
  | x :: xs, hl => by
    have hx := hl x List.mem_cons_self
    have hxs := one_sub_sum_le_prod_one_sub xs (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
    have hprod_nn : 0 ≤ (xs.map (fun y ↦ 1 - y)).prod := List.prod_nonneg fun z hz ↦ by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz; linarith [(hl y (List.mem_cons_of_mem _ hy)).2]
    have hsum_nn : 0 ≤ xs.sum := List.sum_nonneg fun y hy ↦ (hl y (List.mem_cons_of_mem _ hy)).1
    simp only [List.sum_cons, List.map_cons, List.prod_cons]; nlinarith

/-- Union bound for `seqAndList`: acceptance probability is at least `1 - ∑ algRejectProb`. -/
theorem one_sub_sum_algRejectProb_le_algAcceptProb_seqAndList {n : ℕ}
    (p : PMF (Fin n → Bool)) (algs : List (Σ q : ℕ, RandSubcubeAlg n q)) :
    1 - (algs.map (fun a ↦ algRejectProb a.2 p)).sum ≤ algAcceptProb (seqAndList algs) p := by
  rw [algAcceptProb_seqAndList, show algs.map (fun a ↦ algAcceptProb a.2 p) =
      (algs.map (fun a ↦ algRejectProb a.2 p)).map (fun r ↦ 1 - r) from by
    rw [List.map_map]; exact List.map_congr_left fun a _ ↦ by
      dsimp only [Function.comp_def]; rw [algRejectProb_eq_one_sub_algAcceptProb]; ring]
  refine one_sub_sum_le_prod_one_sub _ fun r hr ↦ ?_
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr; rw [algRejectProb_eq_one_sub_algAcceptProb]
  exact ⟨by linarith [algAcceptProb_le_one a.2 p], by linarith [algAcceptProb_nonneg a.2 p]⟩

private lemma prod_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).prod = (l.map (fun a ↦ ((f a).map g).prod)).prod := by
  induction l <;> simp [List.flatMap_cons, List.prod_append, *]

private lemma sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map (fun a ↦ ((f a).map g).sum)).sum := by
  induction l <;> simp [List.flatMap_cons, List.sum_append, *]

/-- Acceptance probability of `seqAndList` over a `flatMap` of `List.replicate` blocks over
`Fin K` factors as `∏ w : Fin K, (algAcceptProb (block w) p) ^ (t w)`. -/
theorem algAcceptProb_seqAndList_flatMap_replicate {n K : ℕ} (p : PMF (Fin n → Bool))
    (t q : Fin K → ℕ) (block : ∀ w : Fin K, RandSubcubeAlg n (q w)) :
    algAcceptProb (seqAndList ((List.finRange K).flatMap
        (fun w ↦ List.replicate (t w) (⟨q w, block w⟩ : Σ q' : ℕ, RandSubcubeAlg n q')))) p =
      ∏ w : Fin K, (algAcceptProb (block w) p) ^ (t w) := by
  rw [algAcceptProb_seqAndList, prod_map_flatMap,
    List.map_congr_left (g := fun w : Fin K ↦ (algAcceptProb (block w) p) ^ (t w)) fun w _ ↦ by
      rw [List.map_replicate, List.prod_replicate],
    ← List.ofFn_eq_map, Fin.prod_ofFn]

/-- Total rejection sum of `seqAndList` over a `flatMap` of `List.replicate` blocks over `Fin K`
equals `∑ w : Fin K, (t w : ℝ) * algRejectProb (block w) p`. -/
theorem sum_algRejectProb_flatMap_replicate {n K : ℕ} (p : PMF (Fin n → Bool))
    (t q : Fin K → ℕ) (block : ∀ w : Fin K, RandSubcubeAlg n (q w)) :
    (((List.finRange K).flatMap (fun w ↦ List.replicate (t w)
        (⟨q w, block w⟩ : Σ q' : ℕ, RandSubcubeAlg n q'))).map
        (fun a ↦ algRejectProb a.2 p)).sum =
      ∑ w : Fin K, (t w : ℝ) * algRejectProb (block w) p := by
  rw [sum_map_flatMap,
    List.map_congr_left (g := fun w : Fin K ↦ (t w : ℝ) * algRejectProb (block w) p) fun w _ ↦ by
      rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul],
    ← List.ofFn_eq_map, Fin.sum_ofFn]

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_mul (hf1 a (Finset.mem_insert_self a s))
      (ih (fun b hb ↦ hf0 b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hf1 b (Finset.mem_insert_of_mem hb)))
      (Finset.prod_nonneg fun b hb ↦ hf0 b (Finset.mem_insert_of_mem hb)) zero_le_one).trans_eq
      (mul_one 1)

/-- Soundness amplification for `seqAndList`: acceptance probability is at most
`(algAcceptProb (block w) p) ^ (t w)` for any single index `w : Fin K`. -/
theorem algAcceptProb_seqAndList_flatMap_replicate_le {n K : ℕ} (p : PMF (Fin n → Bool))
    (t q : Fin K → ℕ) (block : ∀ w : Fin K, RandSubcubeAlg n (q w)) (w : Fin K) :
    algAcceptProb (seqAndList ((List.finRange K).flatMap
        (fun w' ↦ List.replicate (t w') (⟨q w', block w'⟩ : Σ q' : ℕ, RandSubcubeAlg n q')))) p ≤
      (algAcceptProb (block w) p) ^ (t w) := by
  rw [algAcceptProb_seqAndList_flatMap_replicate,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
  exact mul_le_of_le_one_right (pow_nonneg (algAcceptProb_nonneg _ _) _)
    (finset_prod_le_one _ _ (fun _ _ ↦ pow_nonneg (algAcceptProb_nonneg _ _) _)
      (fun _ _ ↦ pow_le_one₀ (algAcceptProb_nonneg _ _) (algAcceptProb_le_one _ _)))

/-! ### 3. Edge Ratios, Single-Edge Query Test, and Dyadic Helpers -/

/-- Squared positive normalized edge violation `ν(x, i)` on edge `Subcube.ofVertexFinset x {i}`. -/
noncomputable def edgeRatio {n : ℕ} (p : PMF (Fin n → Bool)) (x : Fin n → Bool) (i : Fin n) : ℝ :=
  (max (p.toProbDist (Function.update x i false) - p.toProbDist (Function.update x i true)) 0 /
    (p.toProbDist (Function.update x i false) + p.toProbDist (Function.update x i true))) ^ 2

/-- Definitional expansion of `edgeRatio`. -/
lemma edgeRatio_def {n : ℕ} (p : PMF (Fin n → Bool)) (x : Fin n → Bool) (i : Fin n) :
    edgeRatio p x i =
      (max (p.toProbDist (Function.update x i false) - p.toProbDist (Function.update x i true)) 0 /
        (p.toProbDist (Function.update x i false) +
          p.toProbDist (Function.update x i true))) ^ 2 := by rfl

lemma edgeRatio_nonneg {n : ℕ} (p : PMF (Fin n → Bool)) (x : Fin n → Bool) (i : Fin n) :
    0 ≤ edgeRatio p x i := sq_nonneg _

lemma edgeRatio_le_one {n : ℕ} (p : PMF (Fin n → Bool)) (x : Fin n → Bool) (i : Fin n) :
    edgeRatio p x i ≤ 1 := by
  rw [edgeRatio_def]
  have ha := p.toProbDist_nonneg (Function.update x i false)
  have hb := p.toProbDist_nonneg (Function.update x i true)
  refine pow_le_one₀ (div_nonneg (le_max_right _ _) (add_nonneg ha hb)) ?_
  by_cases hsum : p.toProbDist (Function.update x i false) +
      p.toProbDist (Function.update x i true) = 0
  · rw [hsum, div_zero]; norm_num
  · rw [div_le_one (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hsum))]
    exact max_le (by linarith) (by linarith)

/-- Edge-tester $\ell_2$ gradient ratio `Y(x)` at `x : Fin n → Bool`. -/
noncomputable def edgeGrad {n : ℕ} (p : PMF (Fin n → Bool)) (x : Fin n → Bool) : ℝ :=
  Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = false), edgeRatio p x i)

/-- Definitional expansion of `edgeGrad`. -/
lemma edgeGrad_def {n : ℕ} (p : PMF (Fin n → Bool)) (x : Fin n → Bool) :
    edgeGrad p x =
      Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = false), edgeRatio p x i) :=
  by rfl

lemma edgeGrad_nonneg {n : ℕ} (p : PMF (Fin n → Bool)) (x : Fin n → Bool) :
    0 ≤ edgeGrad p x := Real.sqrt_nonneg _

lemma edgeGrad_le_sqrt_dim {n : ℕ} (p : PMF (Fin n → Bool)) (x : Fin n → Bool) :
    edgeGrad p x ≤ Real.sqrt n := by
  rw [edgeGrad_def]; refine Real.sqrt_le_sqrt ?_
  calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = false), edgeRatio p x i
      ≤ ∑ _ ∈ Finset.univ.filter (fun i : Fin n ↦ x i = false), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ edgeRatio_le_one p x i
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le_one
    _ = (n : ℝ) := by simp

/-- Uniform probability mass function on `Fin n` for `0 < n`, reusing `PMF.uniformFintype`. -/
noncomputable def uniformFinPMF (n : ℕ) (hn : 0 < n) : PMF (Fin n) :=
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  PMF.uniformFintype (Fin n)

/-- Definitional expansion of `uniformFinPMF`. -/
lemma uniformFinPMF_def (n : ℕ) (hn : 0 < n) :
    uniformFinPMF n hn =
      let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      PMF.uniformFintype (Fin n) := by rfl

/-- Evaluation of `uniformFinPMF` in `ℝ≥0∞`. -/
@[simp, grind =] lemma uniformFinPMF_apply (n : ℕ) (hn : 0 < n) (i : Fin n) :
    uniformFinPMF n hn i = ((n : ℝ≥0∞))⁻¹ := by
  simp [uniformFinPMF_def]

/-- Real probability mass of each index in `uniformFinPMF n hn` is `(n : ℝ)⁻¹`. -/
@[grind =] lemma toProbDist_uniformFinPMF (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (uniformFinPMF n hn).toProbDist i = (n : ℝ)⁻¹ := by
  rw [PMF.toProbDist_apply, uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Fixed-edge `m`-query test on `Subcube.ofVertexFinset x {i}`, accepting iff the number of
`false` (`-1`) observations in coordinate `i` is at most `m * (1 / 2 + √η / 4)`. -/
noncomputable def edgeQueryTest (n : ℕ) (x : Fin n → Bool) (i : Fin n) (η : ℝ) (m : ℕ) :
    RandSubcubeAlg n m :=
  PMF.pure ((replicateSubcubeQuery (Subcube.ofVertexFinset x {i}) m).map
    (fun samples ↦
      decide ((coordFalseCount i samples : ℝ) ≤ (m : ℝ) * (1 / 2 + Real.sqrt η / 4))))

/-- Definitional expansion of `edgeQueryTest`. -/
lemma edgeQueryTest_def (n : ℕ) (x : Fin n → Bool) (i : Fin n) (η : ℝ) (m : ℕ) :
    edgeQueryTest n x i η m =
      PMF.pure ((replicateSubcubeQuery (Subcube.ofVertexFinset x {i}) m).map
        (fun samples ↦
          decide ((coordFalseCount i samples : ℝ) ≤ (m : ℝ) * (1 / 2 + Real.sqrt η / 4)))) :=
  by rfl

/-- `edgeQueryTest` uses only `1`-dimensional edge subcubes (`IsCoordOracleAlg`). -/
theorem isCoordOracleAlg_edgeQueryTest (n : ℕ) (x : Fin n → Bool) (i : Fin n) (η : ℝ) (m : ℕ) :
    IsCoordOracleAlg (edgeQueryTest n x i η m) := by
  rw [isCoordOracleAlg_iff]; intro T hT
  rw [edgeQueryTest_def, PMF.support_pure, Set.mem_singleton_iff] at hT; subst hT
  rw [isCoordOracleProg_map]
  exact isCoordOracleProg_replicateSubcubeQuery (Or.inr (dim_ofVertexFinset_singleton x i)) m

/-- False-rejection bound for `edgeQueryTest` when conditional `false` mass is at most `1 / 2`. -/
theorem algRejectProb_edgeQueryTest_le_of_le_half {n : ℕ} (p : PMF (Fin n → Bool))
    (x : Fin n → Bool) (i : Fin n) {η : ℝ} (hη : 0 ≤ η) (m : ℕ)
    (hle : ((subcubeCondPMF p (Subcube.ofVertexFinset x {i})).map (fun y ↦ y i)).toProbDist
      false ≤ 1 / 2) :
    algRejectProb (edgeQueryTest n x i η m) p ≤ Real.exp (-(m : ℝ) * η / 8) := by
  let Q := subcubeCondPMF p (Subcube.ofVertexFinset x {i})
  let pred : (Fin n → Bool) → Bool := fun z ↦ !z i
  have hQ : (Q.map pred).toProbDist true ≤ 1 / 2 := by
    simpa [Q, pred, toProbDist_map_not_coord_true] using hle
  have hhoeff := prob_countPred_gt_le pred Q m (δ := Real.sqrt η / 4) (by positivity) hQ
  have hrej_eq : algRejectProb (edgeQueryTest n x i η m) p =
      ((prodPMF (fun _ : Fin m ↦ Q)).map (fun S ↦
        decide ((m : ℝ) * (1 / 2 + Real.sqrt η / 4) < (countPred pred S : ℝ)))).toProbDist
        true := by
    rw [algRejectProb_def, edgeQueryTest_def, PMF.pure_bind, SubcubeProg.eval_map,
      eval_replicateSubcubeQuery, toProbDist_map_eq_sum_filter, toProbDist_map_eq_sum_filter]
    congr 1; ext S; simp [coordFalseCount_apply, pred]
  rw [hrej_eq]; refine hhoeff.trans_eq ?_; congr 1; rw [div_pow, Real.sq_sqrt hη]; ring

/-- False-acceptance bound for `edgeQueryTest` when conditional `false` mass is at least
`1 / 2 + √η / 2`. -/
theorem algAcceptProb_edgeQueryTest_le_of_ge_half_add {n : ℕ} (p : PMF (Fin n → Bool))
    (x : Fin n → Bool) (i : Fin n) {η : ℝ} (hη : 0 ≤ η) (m : ℕ)
    (hge : 1 / 2 + Real.sqrt η / 2 ≤
      ((subcubeCondPMF p (Subcube.ofVertexFinset x {i})).map (fun y ↦ y i)).toProbDist false) :
    algAcceptProb (edgeQueryTest n x i η m) p ≤ Real.exp (-(m : ℝ) * η / 8) := by
  let Q := subcubeCondPMF p (Subcube.ofVertexFinset x {i})
  let pred : (Fin n → Bool) → Bool := fun z ↦ !z i
  have hQ : 1 / 2 + 2 * (Real.sqrt η / 4) ≤ (Q.map pred).toProbDist true := by
    rw [toProbDist_map_not_coord_true]; linarith
  have hhoeff := prob_countPred_le_le pred Q m (δ := Real.sqrt η / 4) (by positivity) hQ
  have hacc_eq : algAcceptProb (edgeQueryTest n x i η m) p =
      ((prodPMF (fun _ : Fin m ↦ Q)).map (fun S ↦
        decide ((countPred pred S : ℝ) ≤ (m : ℝ) * (1 / 2 + Real.sqrt η / 4)))).toProbDist
        true := by
    rw [algAcceptProb_def, edgeQueryTest_def, PMF.pure_bind, SubcubeProg.eval_map,
      eval_replicateSubcubeQuery]; congr 1
  rw [hacc_eq]; refine hhoeff.trans_eq ?_; congr 1; rw [div_pow, Real.sq_sqrt hη]; ring

/-- Single iteration of the edge tester: draws `x ~ p` via `⊤`, picks `i ~ Uniform(Fin n)`, and
runs `edgeQueryTest n x i η m`. -/
noncomputable def singleEdgeTest (n : ℕ) (hn : 0 < n) (η : ℝ) (m : ℕ) :
    RandSubcubeAlg n (1 + m) :=
  bindRandSubcubeProg (PMF.pure (replicateSubcubeQuery (⊤ : Subcube (Fin n)) 1))
    (fun s₁ ↦ (uniformFinPMF n hn).bind (fun i ↦ edgeQueryTest n (s₁ 0) i η m))

/-- Definitional expansion of `singleEdgeTest`. -/
lemma singleEdgeTest_def (n : ℕ) (hn : 0 < n) (η : ℝ) (m : ℕ) :
    singleEdgeTest n hn η m =
      bindRandSubcubeProg (PMF.pure (replicateSubcubeQuery (⊤ : Subcube (Fin n)) 1))
        (fun s₁ ↦ (uniformFinPMF n hn).bind (fun i ↦ edgeQueryTest n (s₁ 0) i η m)) := by rfl

/-- `singleEdgeTest` operates in the coordinate-oracle model. -/
theorem isCoordOracleAlg_singleEdgeTest (n : ℕ) (hn : 0 < n) (η : ℝ) (m : ℕ) :
    IsCoordOracleAlg (singleEdgeTest n hn η m) := by
  rw [singleEdgeTest_def]
  refine isCoordOracleAlg_bindRandSubcubeProg_replicateSubcubeQuery (Or.inl rfl) fun s₁ ↦ ?_
  rw [isCoordOracleAlg_iff]; intro T hT; rw [PMF.mem_support_bind_iff] at hT
  obtain ⟨i, _, hi⟩ := hT
  exact isCoordOracleAlg_iff.mp (isCoordOracleAlg_edgeQueryTest n (s₁ 0) i η m) T hi

/-- Exact rejection probability of `singleEdgeTest n hn η m` against oracle `p`. -/
theorem algRejectProb_singleEdgeTest_eq {n : ℕ} (hn : 0 < n) (η : ℝ) (m : ℕ)
    (p : PMF (Fin n → Bool)) :
    algRejectProb (singleEdgeTest n hn η m) p =
      ∑ x : Fin n → Bool, p.toProbDist x *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, algRejectProb (edgeQueryTest n x i η m) p) := by
  rw [algRejectProb_def, singleEdgeTest_def, bind_eval_bindRandSubcubeProg,
    PMF.pure_bind, eval_replicateSubcubeQuery, subcubeCondPMF_top]
  have hp_map : (prodPMF (fun _ : Fin 1 ↦ p)).bind
        (fun s₁ ↦ ((uniformFinPMF n hn).bind
          (fun i ↦ edgeQueryTest n (s₁ 0) i η m)).bind (·.eval p)) =
      p.bind (fun x ↦ ((uniformFinPMF n hn).bind
        (fun i ↦ edgeQueryTest n x i η m)).bind (·.eval p)) := by
    have hcomp : ((prodPMF (fun _ : Fin 1 ↦ p)).bind
          (fun s₁ ↦ ((uniformFinPMF n hn).bind
            (fun i ↦ edgeQueryTest n (s₁ 0) i η m)).bind (·.eval p))) =
        ((prodPMF (fun _ : Fin 1 ↦ p)).map (fun s₁ ↦ s₁ 0)).bind
          (fun x ↦ ((uniformFinPMF n hn).bind
            (fun i ↦ edgeQueryTest n x i η m)).bind (·.eval p)) := by rw [PMF.bind_map]; rfl
    rw [hcomp, map_eval_prodPMF]
  rw [hp_map, toProbDist_bind_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.bind_bind, toProbDist_bind_fintype]
  simp_rw [toProbDist_uniformFinPMF, ← algRejectProb_def, ← Finset.mul_sum]

/-- Completeness of `singleEdgeTest` on monotone distributions: rejection probability is at most
`exp (-m * η / 8)`. -/
theorem algRejectProb_singleEdgeTest_le_of_isMonotonePMF {n : ℕ} (hn : 0 < n) {η : ℝ}
    (hη : 0 ≤ η) (m : ℕ) {p : PMF (Fin n → Bool)} (hp : IsMonotonePMF p) :
    algRejectProb (singleEdgeTest n hn η m) p ≤ Real.exp (-(m : ℝ) * η / 8) := by
  rw [algRejectProb_singleEdgeTest_eq]
  have hinner (x : Fin n → Bool) :
      (n : ℝ)⁻¹ * ∑ i : Fin n, algRejectProb (edgeQueryTest n x i η m) p ≤
        Real.exp (-(m : ℝ) * η / 8) := by
    have hsum : ∑ i : Fin n, algRejectProb (edgeQueryTest n x i η m) p ≤
        (n : ℝ) * Real.exp (-(m : ℝ) * η / 8) :=
      (Finset.sum_le_sum fun i _ ↦ algRejectProb_edgeQueryTest_le_of_le_half p x i hη m
        (toProbDist_map_eval_subcubeCondPMF_singleton_false_le_half hp x i)).trans_eq (by simp)
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, algRejectProb (edgeQueryTest n x i η m) p
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * Real.exp (-(m : ℝ) * η / 8)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = Real.exp (-(m : ℝ) * η / 8) := by
          rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  calc ∑ x : Fin n → Bool, p.toProbDist x *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, algRejectProb (edgeQueryTest n x i η m) p)
      ≤ ∑ x : Fin n → Bool, p.toProbDist x * Real.exp (-(m : ℝ) * η / 8) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hinner x) (p.toProbDist_nonneg x)
    _ = Real.exp (-(m : ℝ) * η / 8) := by
        rw [← Finset.sum_mul, p.isProbDist_toProbDist.sum_eq_one, one_mul]

/-- Soundness lower bound for `singleEdgeTest` given a lower bound `ρ` on the probability of
sampling a negatively violated edge `(x, i)` with `x i = false` and `η ≤ edgeRatio p x i`. -/
theorem algRejectProb_singleEdgeTest_ge_of_good_prob {n : ℕ} (hn : 0 < n) {η : ℝ}
    (hη : 0 < η) (m : ℕ) {p : PMF (Fin n → Bool)} {ρ : ℝ}
    (hgood : ρ ≤ ∑ x : Fin n → Bool, p.toProbDist x *
      (((Finset.univ.filter (fun i : Fin n ↦ x i = false ∧ η ≤ edgeRatio p x i)).card : ℝ) /
        (n : ℝ))) :
    ρ * (1 - Real.exp (-(m : ℝ) * η / 8)) ≤ algRejectProb (singleEdgeTest n hn η m) p := by
  rw [algRejectProb_singleEdgeTest_eq]
  have h1m_nn : 0 ≤ 1 - Real.exp (-(m : ℝ) * η / 8) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m, hη.le]))
  have hterm (x : Fin n → Bool) :
      (((Finset.univ.filter (fun i : Fin n ↦ x i = false ∧ η ≤ edgeRatio p x i)).card : ℝ) /
          (n : ℝ)) * (1 - Real.exp (-(m : ℝ) * η / 8)) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, algRejectProb (edgeQueryTest n x i η m) p := by
    let S := Finset.univ.filter (fun i : Fin n ↦ x i = false ∧ η ≤ edgeRatio p x i)
    have hsub : (S.card : ℝ) * (1 - Real.exp (-(m : ℝ) * η / 8)) ≤
        ∑ i : Fin n, algRejectProb (edgeQueryTest n x i η m) p :=
      calc (S.card : ℝ) * (1 - Real.exp (-(m : ℝ) * η / 8))
          = ∑ _ ∈ S, (1 - Real.exp (-(m : ℝ) * η / 8)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, algRejectProb (edgeQueryTest n x i η m) p := Finset.sum_le_sum fun i hi ↦ by
            have hmarg := toProbDist_map_eval_subcubeCondPMF_singleton_false_ge_of_sq_ratio_ge
              p x i hη (Finset.mem_filter.mp hi).2.2
            have hacc := algAcceptProb_edgeQueryTest_le_of_ge_half_add p x i hη.le m hmarg
            rw [algRejectProb_eq_one_sub_algAcceptProb]; linarith
        _ ≤ ∑ i : Fin n, algRejectProb (edgeQueryTest n x i η m) p :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ by
              rw [algRejectProb_eq_one_sub_algAcceptProb]
              linarith [algAcceptProb_le_one (edgeQueryTest n x i η m) p]
    refine le_trans (le_of_eq (by rw [div_eq_mul_inv]; ring))
      (mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (Nat.cast_nonneg n)))
  calc ρ * (1 - Real.exp (-(m : ℝ) * η / 8))
      ≤ (∑ x : Fin n → Bool, p.toProbDist x * (((Finset.univ.filter
            (fun i : Fin n ↦ x i = false ∧ η ≤ edgeRatio p x i)).card : ℝ) / (n : ℝ))) *
          (1 - Real.exp (-(m : ℝ) * η / 8)) := mul_le_mul_of_nonneg_right hgood h1m_nn
    _ = ∑ x : Fin n → Bool, p.toProbDist x * ((((Finset.univ.filter
            (fun i : Fin n ↦ x i = false ∧ η ≤ edgeRatio p x i)).card : ℝ) / (n : ℝ)) *
            (1 - Real.exp (-(m : ℝ) * η / 8))) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ x : Fin n → Bool, p.toProbDist x *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, algRejectProb (edgeQueryTest n x i η m) p) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hterm x) (p.toProbDist_nonneg x)

/-! ### 4. Dyadic Pigeonhole Helpers -/

private lemma exists_dyadic_bucket {k : ℕ} {a v : ℝ} (hlo : a ≤ v)
    (hhi : v < (2 : ℝ) ^ (k + 1) * a) :
    ∃ j : Fin (k + 1), (2 : ℝ) ^ j.1 * a ≤ v ∧ v < (2 : ℝ) ^ (j.1 + 1) * a := by
  classical
  let S := Finset.univ.filter (fun j : Fin (k + 1) ↦ (2 : ℝ) ^ j.1 * a ≤ v)
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa using hlo⟩⟩
  let j₀ := S.max' hSne
  refine ⟨j₀, (Finset.mem_filter.mp (S.max'_mem hSne)).2, ?_⟩
  by_cases hj_last : j₀.1 = k
  · rwa [hj_last]
  · let j₁ : Fin (k + 1) := ⟨j₀.1 + 1, by omega⟩
    by_contra! hge
    exact Nat.not_succ_le_self j₀.1
      (S.le_max' j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hge⟩))

lemma exists_le_of_sum_ge_pigeonhole {K : ℕ} (hK : 0 < K) {f : Fin K → ℝ} {C : ℝ}
    (hsum : C ≤ ∑ j : Fin K, f j) : ∃ j : Fin K, C / (K : ℝ) ≤ f j := by
  by_contra! hlt
  have h1 := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun j _ ↦ hlt j
  have h2 : (∑ _ : Fin K, (C / (K : ℝ))) = C := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hK.ne')]
  linarith

lemma threshold_discard_sum_ge {α : Type*} (S : Finset α) (w v : α → ℝ)
    {a₀ C : ℝ} (ha₀ : 0 ≤ a₀) (hw : ∀ x ∈ S, 0 ≤ w x) (hsum : C ≤ ∑ x ∈ S, w x * v x)
    (hmass : (∑ x ∈ S, w x) * a₀ ≤ C / 2) :
    C / 2 ≤ ∑ x ∈ S.filter (fun x ↦ a₀ ≤ v x), w x * v x := by
  classical
  have hlo : ∑ x ∈ S.filter (fun x ↦ ¬ a₀ ≤ v x), w x * v x ≤ C / 2 :=
    calc ∑ x ∈ S.filter (fun x ↦ ¬ a₀ ≤ v x), w x * v x
        ≤ ∑ x ∈ S.filter (fun x ↦ ¬ a₀ ≤ v x), w x * a₀ := Finset.sum_le_sum fun x hx ↦
          mul_le_mul_of_nonneg_left (le_of_not_ge (Finset.mem_filter.mp hx).2)
            (hw x (Finset.mem_filter.mp hx).1)
      _ = (∑ x ∈ S.filter (fun x ↦ ¬ a₀ ≤ v x), w x) * a₀ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ x ∈ S, w x) * a₀ := mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x hx _ ↦ hw x hx)
          ha₀
      _ ≤ C / 2 := hmass
  have hpart := Finset.sum_filter_add_sum_filter_not S (fun x ↦ a₀ ≤ v x) (fun x ↦ w x * v x)
  linarith

lemma dyadic_bucket_pigeonhole {α : Type*} (S : Finset α) (w v : α → ℝ) (K : ℕ)
    {a₀ C : ℝ} (ha₀ : 0 < a₀) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hbound : ∀ x ∈ S, v x < (2 : ℝ) ^ (K + 1) * a₀)
    (hsum : C ≤ ∑ x ∈ S.filter (fun x ↦ a₀ ≤ v x), w x * v x) :
    ∃ j : Fin (K + 1),
      C / (2 * a₀ * ((K : ℝ) + 1) * (2 : ℝ) ^ j.1) ≤
        ∑ x ∈ S.filter (fun x ↦ (2 : ℝ) ^ j.1 * a₀ ≤ v x ∧ v x < (2 : ℝ) ^ (j.1 + 1) * a₀),
          w x := by
  classical
  let B (j : Fin (K + 1)) := S.filter (fun x ↦
    (2 : ℝ) ^ j.1 * a₀ ≤ v x ∧ v x < (2 : ℝ) ^ (j.1 + 1) * a₀)
  have hdisj : (Set.univ : Set (Fin (K + 1))).PairwiseDisjoint B := fun j₁ _ j₂ _ hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases (Finset.mem_filter.mp hx₁).2 with ⟨h1lo, h1hi⟩
      rcases (Finset.mem_filter.mp hx₂).2 with ⟨h2lo, h2hi⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : (2 : ℝ) ^ (j₁.1 + 1) ≤ (2 : ℝ) ^ j₂.1 := pow_le_pow_right₀ (by norm_num) hlt
        linarith [mul_le_mul_of_nonneg_right hle ha₀.le]
      · have hle : (2 : ℝ) ^ (j₂.1 + 1) ≤ (2 : ℝ) ^ j₁.1 := pow_le_pow_right₀ (by norm_num) hgt
        linarith [mul_le_mul_of_nonneg_right hle ha₀.le]
  have hpart : S.filter (fun x ↦ a₀ ≤ v x) = Finset.univ.biUnion B := by
    ext x; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, B]
    refine ⟨fun ⟨hxS, hlo⟩ ↦ ?_, fun ⟨j, hxS, hlo, _⟩ ↦
      ⟨hxS, le_trans (le_mul_of_one_le_left ha₀.le (one_le_pow₀ (by norm_num))) hlo⟩⟩
    obtain ⟨j, hj⟩ := exists_dyadic_bucket hlo (hbound x hxS); exact ⟨j, hxS, hj⟩
  have hupper : ∑ j : Fin (K + 1), ∑ x ∈ B j, w x * v x ≤
      (2 * a₀) * ∑ j : Fin (K + 1), (2 : ℝ) ^ j.1 * ∑ x ∈ B j, w x := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_assoc, mul_comm (2 * a₀), Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    calc w x * v x ≤ w x * ((2 : ℝ) ^ (j.1 + 1) * a₀) :=
          mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hx).2.2.le
            (hw x (Finset.mem_filter.mp hx).1)
      _ = (2 : ℝ) ^ j.1 * (2 * a₀) * w x := by rw [pow_succ]; ring
  have htot : C / (2 * a₀) ≤ ∑ j : Fin (K + 1), (2 : ℝ) ^ j.1 * ∑ x ∈ B j, w x := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    calc C ≤ ∑ x ∈ Finset.univ.biUnion B, w x * v x := hpart ▸ hsum
      _ = ∑ j : Fin (K + 1), ∑ x ∈ B j, w x * v x := Finset.sum_biUnion (by simpa using hdisj)
      _ ≤ 2 * a₀ * ∑ j : Fin (K + 1), (2 : ℝ) ^ j.1 * ∑ x ∈ B j, w x := hupper
  obtain ⟨j, hj⟩ := exists_le_of_sum_ge_pigeonhole (Nat.succ_pos K) htot
  refine ⟨j, ?_⟩; rw [div_le_iff₀ (by positivity)]
  have hj1 : C / (2 * a₀) ≤ ((K : ℝ) + 1) * ((2 : ℝ) ^ j.1 * ∑ x ∈ B j, w x) := by
    rw [← div_le_iff₀' (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
    simpa [Nat.cast_add, Nat.cast_one] using hj
  exact ((div_le_iff₀' (by positivity : (0 : ℝ) < 2 * a₀)).mp hj1).trans_eq (by ring)

/-! ### 5. Literal Threshold Counterexample (`testing-monotonicity.tex:28, 64`) -/

/-- Literal edge test from Figure `\ref{fig:alg}` (`testing-monotonicity.tex:28`): accepts iff the
observed `-1` (`false`) count is at most `m * (1 / 2 + √η / 2)`. -/
noncomputable def literalEdgeQueryTest (n : ℕ) (x : Fin n → Bool) (i : Fin n) (η : ℝ)
    (m : ℕ) : RandSubcubeAlg n m :=
  PMF.pure ((replicateSubcubeQuery (Subcube.ofVertexFinset x {i}) m).map (fun samples ↦
    decide ((coordFalseCount i samples : ℝ) ≤ (m : ℝ) * (1 / 2 + Real.sqrt η / 2))))

/-- Definitional expansion of `literalEdgeQueryTest`. -/
lemma literalEdgeQueryTest_def (n : ℕ) (x : Fin n → Bool) (i : Fin n) (η : ℝ) (m : ℕ) :
    literalEdgeQueryTest n x i η m =
      PMF.pure ((replicateSubcubeQuery (Subcube.ofVertexFinset x {i}) m).map (fun samples ↦
        decide ((coordFalseCount i samples : ℝ) ≤ (m : ℝ) * (1 / 2 + Real.sqrt η / 2)))) := by
  rfl

private noncomputable def edgeErratumWitnessBias : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (-1 / 2 : ℝ) else 0

private lemma edgeErratumWitnessBias_mem (i : Fin 2) :
    edgeErratumWitnessBias i ∈ Set.Icc (-1 : ℝ) 1 := by
  fin_cases i <;> norm_num [edgeErratumWitnessBias]

/-- Concrete 2-dimensional hypercube distribution (`3/8` when `x 0 = false`, `1/8` when
`x 0 = true`) witnessing the discrepancies in `testing-monotonicity.tex:28, 64`. -/
noncomputable def edgeErratumWitnessPMF : PMF (Fin 2 → Bool) :=
  rademacherProdPMF edgeErratumWitnessBias edgeErratumWitnessBias_mem

/-- Exact point masses of `edgeErratumWitnessPMF`. -/
theorem toProbDist_edgeErratumWitnessPMF (x : Fin 2 → Bool) :
    edgeErratumWitnessPMF.toProbDist x = if x 0 = false then 3 / 8 else 1 / 8 := by
  rw [edgeErratumWitnessPMF, toProbDist_rademacherProdPMF, Fin.prod_univ_two]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp [SignCube.vertex_apply, edgeErratumWitnessBias, hx0, hx1] <;> norm_num

/-- `edgeErratumWitnessPMF` is `1 / 4`-far from monotone (`n = 2`, `ε = 1 / 4 ∈ (0, 1)`). -/
theorem isEpsFarFromMonotone_edgeErratumWitnessPMF :
    IsEpsFarFromMonotone (1 / 4) edgeErratumWitnessPMF := by
  rw [isEpsFarFromMonotone_iff]; intro q hq
  let x₀ : Fin 2 → Bool := ![false, false]; let x₁ : Fin 2 → Bool := ![true, false]
  let y₀ : Fin 2 → Bool := ![false, true]; let y₁ : Fin 2 → Bool := ![true, true]
  have hmem : ∀ z : Fin 2 → Bool, z ∈ ({x₀, x₁, y₀, y₁} : Finset (Fin 2 → Bool)) := by decide
  have hx0_ne : x₀ ∉ ({x₁, y₀, y₁} : Finset (Fin 2 → Bool)) := by decide
  have hx1_ne : x₁ ∉ ({y₀, y₁} : Finset (Fin 2 → Bool)) := by decide
  have hy0_ne : y₀ ∉ ({y₁} : Finset (Fin 2 → Bool)) := by decide
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) = {x₀, x₁, y₀, y₁} := by
    ext z; simp [hmem z]
  have hle_x : x₀ ≤ x₁ := by decide
  have hle_y : y₀ ≤ y₁ := by decide
  have hqx : q.toProbDist x₀ ≤ q.toProbDist x₁ := (isMonotonePMF_iff.mp hq) hle_x
  have hqy : q.toProbDist y₀ ≤ q.toProbDist y₁ := (isMonotonePMF_iff.mp hq) hle_y
  rw [tvDistPMF_def, huniv, Finset.sum_insert hx0_ne, Finset.sum_insert hx1_ne,
    Finset.sum_insert hy0_ne, Finset.sum_singleton]
  have hp0 : edgeErratumWitnessPMF.toProbDist x₀ = 3 / 8 := by
    rw [toProbDist_edgeErratumWitnessPMF]; rfl
  have hp1 : edgeErratumWitnessPMF.toProbDist x₁ = 1 / 8 := by
    rw [toProbDist_edgeErratumWitnessPMF]; rfl
  have hq0 : edgeErratumWitnessPMF.toProbDist y₀ = 3 / 8 := by
    rw [toProbDist_edgeErratumWitnessPMF]; rfl
  have hq1 : edgeErratumWitnessPMF.toProbDist y₁ = 1 / 8 := by
    rw [toProbDist_edgeErratumWitnessPMF]; rfl
  rw [hp0, hp1, hq0, hq1]
  linarith [le_abs_self ((3 / 8 : ℝ) - q.toProbDist x₀),
    neg_le_abs ((1 / 8 : ℝ) - q.toProbDist x₁),
    le_abs_self ((3 / 8 : ℝ) - q.toProbDist y₀),
    neg_le_abs ((1 / 8 : ℝ) - q.toProbDist y₁)]

/-- On `(![false, false], 0)`, `edgeErratumWitnessPMF` has exact squared edge ratio `1 / 4`. -/
theorem edgeRatio_edgeErratumWitnessPMF :
    edgeRatio edgeErratumWitnessPMF ![false, false] 0 = 1 / 4 := by
  have h0 : Function.update (![false, false] : Fin 2 → Bool) 0 false = ![false, false] := by
    decide
  have h1 : Function.update (![false, false] : Fin 2 → Bool) 0 true = ![true, false] := by
    decide
  rw [edgeRatio_def, h0, h1, toProbDist_edgeErratumWitnessPMF, toProbDist_edgeErratumWitnessPMF]
  norm_num

/-- Conditional `-1` (`false`) probability on the tight `η = 1 / 4` edge equals `3 / 4`. -/
theorem condProb_false_edgeErratumWitnessPMF :
    ((subcubeCondPMF edgeErratumWitnessPMF
        (Subcube.ofVertexFinset ![false, false] {0})).map (fun y ↦ y 0)).toProbDist false =
      3 / 4 := by
  have h0 : Function.update (![false, false] : Fin 2 → Bool) 0 false = ![false, false] := by
    decide
  have h1 : Function.update (![false, false] : Fin 2 → Bool) 0 true = ![true, false] := by
    decide
  rw [toProbDist_map_eval_subcubeCondPMF_singleton_false_of_pos _ _ _ (by
    rw [h0, h1, toProbDist_edgeErratumWitnessPMF, toProbDist_edgeErratumWitnessPMF]; norm_num)]
  rw [h0, h1, toProbDist_edgeErratumWitnessPMF, toProbDist_edgeErratumWitnessPMF]; norm_num

/-- **Discrepancy Counterexample 1 (`testing-monotonicity.tex:64`)**: on the `1 / 4`-far
distribution `edgeErratumWitnessPMF`, the edge `(![false, false], 0)` satisfies
`edgeRatio p x i = 1 / 4` (`η = 1 / 4`), yet the conditional `-1` probability is
`3 / 4 < 1 / 2 + √η = 1`. -/
theorem literalEdgeQueryTest_condProb_lt_half_add_sqrt :
    edgeRatio edgeErratumWitnessPMF ![false, false] 0 = 1 / 4 ∧
      ((subcubeCondPMF edgeErratumWitnessPMF
          (Subcube.ofVertexFinset ![false, false] {0})).map (fun y ↦ y 0)).toProbDist false <
        1 / 2 + Real.sqrt (1 / 4) := by
  refine ⟨edgeRatio_edgeErratumWitnessPMF, ?_⟩
  rw [condProb_false_edgeErratumWitnessPMF,
    show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

private lemma half_mem_Icc_neg_one_one : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num

private noncomputable def bernThreeFourthsPMF : PMF Bool :=
  rademacherBitPMF (1 / 2) half_mem_Icc_neg_one_one

private lemma map_not_zero_subcube_edgeErratumWitnessPMF :
    (subcubeCondPMF edgeErratumWitnessPMF (Subcube.ofVertexFinset ![false, false] {0})).map
        (fun z : Fin 2 → Bool ↦ !z 0) = bernThreeFourthsPMF := by
  ext b
  have hfalse : ((subcubeCondPMF edgeErratumWitnessPMF
      (Subcube.ofVertexFinset ![false, false] {0})).map (fun z : Fin 2 → Bool ↦ z 0)).toProbDist
        false = 3 / 4 := condProb_false_edgeErratumWitnessPMF
  have hsum : ((subcubeCondPMF edgeErratumWitnessPMF
        (Subcube.ofVertexFinset ![false, false] {0})).map (fun z : Fin 2 → Bool ↦ !z 0)).toProbDist
          true +
      ((subcubeCondPMF edgeErratumWitnessPMF
        (Subcube.ofVertexFinset ![false, false] {0})).map (fun z : Fin 2 → Bool ↦ !z 0)).toProbDist
          false = 1 := by
    simpa [Fintype.sum_bool] using ((subcubeCondPMF edgeErratumWitnessPMF
      (Subcube.ofVertexFinset ![false, false] {0})).map
        (fun z : Fin 2 → Bool ↦ !z 0)).isProbDist_toProbDist.sum_eq_one
  have htrue : ((subcubeCondPMF edgeErratumWitnessPMF
      (Subcube.ofVertexFinset ![false, false] {0})).map (fun z : Fin 2 → Bool ↦ !z 0)).toProbDist
        true = 3 / 4 := by
    rw [toProbDist_map_not_coord_true, hfalse]
  rw [← ENNReal.ofReal_toReal ((PMF.apply_ne_top _ b)),
    ← ENNReal.ofReal_toReal ((PMF.apply_ne_top bernThreeFourthsPMF b)),
    ← PMF.toProbDist_apply, ← PMF.toProbDist_apply]
  congr 1; cases b
  · have hbt : bernThreeFourthsPMF.toProbDist false = 1 / 4 := by
      rw [bernThreeFourthsPMF, toProbDist_rademacherBitPMF_false]; norm_num
    linarith
  · rw [htrue, bernThreeFourthsPMF, toProbDist_rademacherBitPMF_true]; norm_num

private lemma map_eval_coord_prodPMF {α β : Type*} [Fintype α] [Fintype β]
    (Q : PMF α) (f : α → β) (m : ℕ) :
    (prodPMF (fun _ : Fin m ↦ Q)).map (fun S k ↦ f (S k)) = prodPMF (fun _ : Fin m ↦ Q.map f) := by
  classical
  ext v
  rw [PMF.map_apply, tsum_fintype, prodPMF_apply]
  have hstep : (∑ S : Fin m → α, @ite _ (v = fun k ↦ f (S k)) (Classical.propDecidable _)
        (prodPMF (fun _ ↦ Q) S) 0) =
      ∑ S : Fin m → α, ∏ k : Fin m, (if f (S k) = v k then Q (S k) else 0) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hSv : v = fun k ↦ f (S k)
    · rw [ite_eq_left hSv, prodPMF_apply]
      exact (Finset.prod_congr rfl fun k _ ↦ ite_eq_left (congr_fun hSv.symm k)).symm
    · rw [ite_eq_right hSv]
      have hex : ∃ k : Fin m, f (S k) ≠ v k := by
        by_contra hall; push Not at hall; exact hSv (funext fun k ↦ (hall k).symm)
      obtain ⟨k, hk⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)).symm
  rw [hstep, ← Fintype.prod_sum (fun (k : Fin m) (a : α) ↦ if f a = v k then Q a else 0)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hfa : f a = v k
  · rw [ite_eq_left hfa, ite_eq_left hfa.symm]
  · rw [ite_eq_right hfa, ite_eq_right (Ne.symm hfa)]

private lemma algAcceptProb_literalEdgeQueryTest_eq_prob_bern (m : ℕ) :
    algAcceptProb (literalEdgeQueryTest 2 ![false, false] 0 (1 / 4) m) edgeErratumWitnessPMF =
      ∑ v : Fin m → Bool, (prodPMF (fun _ : Fin m ↦ bernThreeFourthsPMF)).toProbDist v *
        (if (∑ k : Fin m, if v k then (1 : ℝ) else 0) ≤ (m : ℝ) * (3 / 4) then 1 else 0) := by
  let Q := subcubeCondPMF edgeErratumWitnessPMF (Subcube.ofVertexFinset ![false, false] {0})
  let pred : (Fin 2 → Bool) → Bool := fun z ↦ !z 0
  have hmap := map_eval_coord_prodPMF Q pred m
  have hR : Q.map pred = bernThreeFourthsPMF := map_not_zero_subcube_edgeErratumWitnessPMF
  have hsqrt : (1 / 2 + Real.sqrt (1 / 4) / 2 : ℝ) = 3 / 4 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hacc : algAcceptProb (literalEdgeQueryTest 2 ![false, false] 0 (1 / 4) m)
        edgeErratumWitnessPMF =
      ((prodPMF (fun _ : Fin m ↦ Q)).map (fun S ↦
        decide ((∑ k : Fin m, if pred (S k) then (1 : ℝ) else 0) ≤
          (m : ℝ) * (3 / 4)))).toProbDist true := by
    rw [algAcceptProb_def, literalEdgeQueryTest_def, PMF.pure_bind, SubcubeProg.eval_map,
      eval_replicateSubcubeQuery, toProbDist_map_eq_sum_filter, toProbDist_map_eq_sum_filter]
    congr 1; ext S
    simp only [coordFalseCount_apply, natCast_countPred_eq_sum, hsqrt]; rfl
  have hpush : ((prodPMF (fun _ : Fin m ↦ Q)).map (fun S ↦
        decide ((∑ k : Fin m, if pred (S k) then (1 : ℝ) else 0) ≤
          (m : ℝ) * (3 / 4)))) =
      (prodPMF (fun _ : Fin m ↦ bernThreeFourthsPMF)).map (fun v : Fin m → Bool ↦
        decide ((∑ k : Fin m, if v k then (1 : ℝ) else 0) ≤ (m : ℝ) * (3 / 4))) := by
    rw [← hR, ← hmap, PMF.map_comp]; rfl
  rw [hacc, hpush, toProbDist_map_eq_sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [decide_eq_true_eq]
  split_ifs <;> ring

/-- Concrete `m = 4` non-rejection evaluation of Figure `\ref{fig:alg}`'s literal threshold test on
the tight `η = 1 / 4` edge of `edgeErratumWitnessPMF`: fails to reject with probability
`175 / 256 > 0.01`. -/
theorem algAcceptProb_literalEdgeQueryTest_fin_two_four :
    algAcceptProb (literalEdgeQueryTest 2 ![false, false] 0 (1 / 4) 4) edgeErratumWitnessPMF =
      175 / 256 := by
  rw [algAcceptProb_literalEdgeQueryTest_eq_prob_bern 4]
  let μ := prodPMF (fun _ : Fin 4 ↦ bernThreeFourthsPMF)
  let v₁ : Fin 4 → Bool := fun _ ↦ true
  have hne : ∀ v : Fin 4 → Bool, v ≠ v₁ →
      (∑ k : Fin 4, if v k then (1 : ℝ) else 0) ≤ (4 : ℝ) * (3 / 4) := fun v hv ↦ by
    have hex : ∃ k : Fin 4, v k = false := by
      by_contra hall; push Not at hall
      exact hv (funext fun k ↦ Bool.eq_true_of_not_eq_false (hall k))
    obtain ⟨k₀, hk₀⟩ := hex
    have hcard : (Finset.univ.filter (fun k : Fin 4 ↦ v k = true)).card ≤ 3 := by
      have hsub : Finset.univ.filter (fun k : Fin 4 ↦ v k = true) ⊆ Finset.univ.erase k₀ :=
        fun k hk ↦ Finset.mem_erase.mpr
          ⟨fun hkk₀ ↦ by simp [hkk₀, hk₀] at hk, Finset.mem_univ k⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hsum_eq : (∑ k : Fin 4, if v k then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun k : Fin 4 ↦ v k = true)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        cases v k <;> simp
    rw [hsum_eq]; exact (Nat.cast_le.mpr hcard).trans_eq (by norm_num)
  have h1 : (∑ v : Fin 4 → Bool, μ.toProbDist v) = 1 := μ.isProbDist_toProbDist.sum_eq_one
  have hv₁ : μ.toProbDist v₁ = 81 / 256 := by
    change (prodPMF (fun _ : Fin 4 ↦ bernThreeFourthsPMF)).toProbDist v₁ = 81 / 256
    rw [toProbDist_prodPMF, prodTypeDist_apply]
    dsimp only [v₁]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have htrue : bernThreeFourthsPMF.toProbDist true = 3 / 4 := by
      rw [bernThreeFourthsPMF, toProbDist_rademacherBitPMF_true]; norm_num
    rw [htrue]; norm_num
  have hrew : (∑ v : Fin 4 → Bool, μ.toProbDist v *
        (if (∑ k : Fin 4, if v k then (1 : ℝ) else 0) ≤ (4 : ℝ) * (3 / 4) then 1 else 0)) =
      (∑ v : Fin 4 → Bool, μ.toProbDist v) - μ.toProbDist v₁ := by
    rw [← Finset.add_sum_erase Finset.univ μ.toProbDist (Finset.mem_univ v₁),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁)]
    have hnot : ¬ (∑ k : Fin 4, if v₁ k then (1 : ℝ) else 0) ≤ (4 : ℝ) * (3 / 4) := by
      simp [v₁]; norm_num
    rw [ite_eq_right hnot, mul_zero, zero_add]
    have hrest : (∑ v ∈ Finset.univ.erase v₁, μ.toProbDist v *
          (if (∑ k : Fin 4, if v k then (1 : ℝ) else 0) ≤ (4 : ℝ) * (3 / 4) then 1 else 0)) =
        ∑ v ∈ Finset.univ.erase v₁, μ.toProbDist v :=
      Finset.sum_congr rfl fun v hv ↦ by
        rw [ite_eq_left (hne v (Finset.ne_of_mem_erase hv)), mul_one]
    rw [hrest]; ring
  change (∑ v : Fin 4 → Bool, μ.toProbDist v *
      (if (∑ k : Fin 4, if v k then (1 : ℝ) else 0) ≤ (4 : ℝ) * (3 / 4) then 1 else 0)) = 175 / 256
  rw [hrew, h1, hv₁]; norm_num

private lemma weighted_cauchy_schwarz {α : Type*} [Fintype α] (w f g : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    (∑ x : α, w x * (f x * g x)) ^ 2 ≤
      (∑ x : α, w x * (f x) ^ 2) * (∑ x : α, w x * (g x) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x ↦ Real.sqrt (w x) * f x) (fun x ↦ Real.sqrt (w x) * g x)
  have h1 : (∑ x : α, (Real.sqrt (w x) * f x) * (Real.sqrt (w x) * g x)) =
      ∑ x : α, w x * (f x * g x) := Finset.sum_congr rfl fun x _ ↦ by
    rw [show (Real.sqrt (w x) * f x) * (Real.sqrt (w x) * g x) =
      (Real.sqrt (w x) * Real.sqrt (w x)) * (f x * g x) by ring, Real.mul_self_sqrt (hw x)]
  have h2 : (∑ x : α, (Real.sqrt (w x) * f x) ^ 2) = ∑ x : α, w x * (f x) ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ by rw [mul_pow, Real.sq_sqrt (hw x)]
  have h3 : (∑ x : α, (Real.sqrt (w x) * g x) ^ 2) = ∑ x : α, w x * (g x) ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ by rw [mul_pow, Real.sq_sqrt (hw x)]
  rwa [h1, h2, h3] at hcs

private noncomputable def centeredBernStep (b : Bool) : ℝ :=
  if b then (-1 / 4 : ℝ) else 3 / 4

private noncomputable def centeredBernSum (m : ℕ) (v : Fin m → Bool) : ℝ :=
  ∑ k : Fin m, centeredBernStep (v k)

private lemma centeredBernSum_moments (m : ℕ) :
    (∑ v : Fin m → Bool, (prodPMF (fun _ : Fin m ↦ bernThreeFourthsPMF)).toProbDist v *
        centeredBernSum m v) = 0 ∧
      (∑ v : Fin m → Bool, (prodPMF (fun _ : Fin m ↦ bernThreeFourthsPMF)).toProbDist v *
        (centeredBernSum m v) ^ 2) = 3 * (m : ℝ) / 16 ∧
      (∑ v : Fin m → Bool, (prodPMF (fun _ : Fin m ↦ bernThreeFourthsPMF)).toProbDist v *
        (centeredBernSum m v) ^ 4) = (27 * (m : ℝ) ^ 2 - 6 * (m : ℝ)) / 256 := by
  have hR_true : bernThreeFourthsPMF.toProbDist true = 3 / 4 := by
    rw [bernThreeFourthsPMF, toProbDist_rademacherBitPMF_true]; norm_num
  have hR_false : bernThreeFourthsPMF.toProbDist false = 1 / 4 := by
    rw [bernThreeFourthsPMF, toProbDist_rademacherBitPMF_false]; norm_num
  have hstep1 : (∑ b : Bool, bernThreeFourthsPMF.toProbDist b * centeredBernStep b) = 0 := by
    rw [Fintype.sum_bool, hR_true, hR_false]; norm_num [centeredBernStep]
  have hstep2 : (∑ b : Bool, bernThreeFourthsPMF.toProbDist b * (centeredBernStep b) ^ 2) =
      3 / 16 := by
    rw [Fintype.sum_bool, hR_true, hR_false]; norm_num [centeredBernStep]
  have hstep4 : (∑ b : Bool, bernThreeFourthsPMF.toProbDist b * (centeredBernStep b) ^ 4) =
      21 / 256 := by
    rw [Fintype.sum_bool, hR_true, hR_false]; norm_num [centeredBernStep]
  induction m with
  | zero =>
    have hsub : ∀ v : Fin 0 → Bool, centeredBernSum 0 v = 0 := fun _ ↦ by simp [centeredBernSum]
    simp [hsub]
  | succ m ih =>
    rcases ih with ⟨ih1, ih2, ih4⟩
    let μ := prodPMF (fun _ : Fin m ↦ bernThreeFourthsPMF)
    let μ' := prodPMF (fun _ : Fin (m + 1) ↦ bernThreeFourthsPMF)
    have ih1' : (∑ u : Fin m → Bool, μ.toProbDist u * centeredBernSum m u) = 0 := ih1
    have ih2' : (∑ u : Fin m → Bool, μ.toProbDist u * (centeredBernSum m u) ^ 2) =
        3 * (m : ℝ) / 16 := ih2
    have ih4' : (∑ u : Fin m → Bool, μ.toProbDist u * (centeredBernSum m u) ^ 4) =
        (27 * (m : ℝ) ^ 2 - 6 * (m : ℝ)) / 256 := ih4
    have hsplit (F : (Fin (m + 1) → Bool) → ℝ) :
        (∑ v : Fin (m + 1) → Bool, μ'.toProbDist v * F v) =
          ∑ b : Bool, bernThreeFourthsPMF.toProbDist b *
            ∑ u : Fin m → Bool, μ.toProbDist u * F (Fin.cons b u) := by
      have hsucc := prodPMF_fin_succ (m := m) bernThreeFourthsPMF
      have hrew : (∑ v : Fin (m + 1) → Bool, μ'.toProbDist v * F v) =
          ∑ v : Fin (m + 1) → Bool,
            (∑ b : Bool, bernThreeFourthsPMF.toProbDist b *
              ((μ.map (Fin.cons b)).toProbDist v)) * F v := by
        refine Finset.sum_congr rfl fun v _ ↦ congrArg (· * F v) ?_
        have h' : μ' = bernThreeFourthsPMF.bind (fun b ↦ μ.map (Fin.cons b)) := hsucc
        rw [h', PMF.toProbDist_apply, PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum fun b _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ b)
            (PMF.apply_ne_top _ v)]
        exact Finset.sum_congr rfl fun b _ ↦ by
          rw [ENNReal.toReal_mul, PMF.toProbDist_apply, PMF.toProbDist_apply]
      rw [hrew]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hinner : (∑ v : Fin (m + 1) → Bool, bernThreeFourthsPMF.toProbDist b *
            ((μ.map (Fin.cons b)).toProbDist v * F v)) =
          bernThreeFourthsPMF.toProbDist b *
            ∑ v : Fin (m + 1) → Bool, (μ.map (Fin.cons b)).toProbDist v * F v :=
        (Finset.mul_sum _ _ _).symm
      simp_rw [mul_assoc]; rw [hinner, ← Finset.mul_sum]; congr 1
      simp_rw [toProbDist_map_eq_sum_filter, Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := (Fin.cons (α := fun _ ↦ Bool) b : (Fin m → Bool) → Fin (m + 1) → Bool))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun u ↦ μ.toProbDist u * F (Fin.cons (α := fun _ ↦ Bool) b u))]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u hu ↦ by
        rw [(Finset.mem_filter.mp hu).2]
    have hZ (b : Bool) (u : Fin m → Bool) :
        centeredBernSum (m + 1) (Fin.cons b u) = centeredBernStep b + centeredBernSum m u := by
      simp [centeredBernSum, Fin.sum_univ_succ]
    have hμ1 : (∑ u : Fin m → Bool, μ.toProbDist u) = 1 := μ.isProbDist_toProbDist.sum_eq_one
    have h1 : (∑ v : Fin (m + 1) → Bool, μ'.toProbDist v * centeredBernSum (m + 1) v) = 0 := by
      rw [hsplit]
      have hinner1 (b : Bool) : (∑ u : Fin m → Bool, μ.toProbDist u *
            (centeredBernStep b + centeredBernSum m u)) = centeredBernStep b := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ1, ih1', one_mul, add_zero]
      simp_rw [hZ, hinner1]; exact hstep1
    have h2 : (∑ v : Fin (m + 1) → Bool, μ'.toProbDist v * (centeredBernSum (m + 1) v) ^ 2) =
        3 * ((m + 1 : ℕ) : ℝ) / 16 := by
      rw [hsplit]
      have hcross (b : Bool) : (∑ u : Fin m → Bool, μ.toProbDist u *
            (centeredBernStep b + centeredBernSum m u) ^ 2) =
          (centeredBernStep b) ^ 2 + 3 * (m : ℝ) / 16 := by
        simp_rw [add_sq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ1, one_mul,
          show ∀ u, μ.toProbDist u * (2 * centeredBernStep b * centeredBernSum m u) =
            (2 * centeredBernStep b) * (μ.toProbDist u * centeredBernSum m u) by intro; ring,
          ← Finset.mul_sum, ih1', mul_zero, add_zero, ih2']
      simp_rw [hZ, hcross, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        bernThreeFourthsPMF.isProbDist_toProbDist.sum_eq_one, one_mul, hstep2]
      push_cast; ring
    have h4 : (∑ v : Fin (m + 1) → Bool, μ'.toProbDist v * (centeredBernSum (m + 1) v) ^ 4) =
        (27 * ((m + 1 : ℕ) : ℝ) ^ 2 - 6 * ((m + 1 : ℕ) : ℝ)) / 256 := by
      rw [hsplit]
      let E3 := ∑ u : Fin m → Bool, μ.toProbDist u * (centeredBernSum m u) ^ 3
      have hpoly (a c : ℝ) : (a + c) ^ 4 =
          a ^ 4 + 4 * a ^ 3 * c + 6 * a ^ 2 * c ^ 2 + 4 * a * c ^ 3 + c ^ 4 := by ring
      have hinner4 (b : Bool) : (∑ u : Fin m → Bool, μ.toProbDist u *
            (centeredBernStep b + centeredBernSum m u) ^ 4) =
          (centeredBernStep b) ^ 4 + 6 * (centeredBernStep b) ^ 2 * (3 * (m : ℝ) / 16) +
            4 * centeredBernStep b * E3 + (27 * (m : ℝ) ^ 2 - 6 * (m : ℝ)) / 256 := by
        simp_rw [hpoly, mul_add, Finset.sum_add_distrib,
          show ∀ u, μ.toProbDist u * (centeredBernStep b) ^ 4 =
            (centeredBernStep b) ^ 4 * μ.toProbDist u by intro; ring,
          show ∀ u, μ.toProbDist u * (4 * (centeredBernStep b) ^ 3 * centeredBernSum m u) =
            (4 * (centeredBernStep b) ^ 3) * (μ.toProbDist u * centeredBernSum m u) by intro; ring,
          show ∀ u, μ.toProbDist u * (6 * (centeredBernStep b) ^ 2 * (centeredBernSum m u) ^ 2) =
            (6 * (centeredBernStep b) ^ 2) * (μ.toProbDist u * (centeredBernSum m u) ^ 2) by
              intro; ring,
          show ∀ u, μ.toProbDist u * (4 * centeredBernStep b * (centeredBernSum m u) ^ 3) =
            (4 * centeredBernStep b) * (μ.toProbDist u * (centeredBernSum m u) ^ 3) by intro; ring,
          ← Finset.mul_sum, hμ1, ih1', ih2', ih4']
        dsimp [E3]; ring
      simp_rw [hZ, hinner4, mul_add, Finset.sum_add_distrib]
      have hterm1 : (∑ b : Bool, bernThreeFourthsPMF.toProbDist b * (centeredBernStep b) ^ 4) =
          21 / 256 := hstep4
      have hterm2 : (∑ b : Bool, bernThreeFourthsPMF.toProbDist b *
            (6 * (centeredBernStep b) ^ 2 * (3 * (m : ℝ) / 16))) =
          6 * (3 * (m : ℝ) / 16) * (3 / 16) := by
        simp_rw [show ∀ b, bernThreeFourthsPMF.toProbDist b *
            (6 * (centeredBernStep b) ^ 2 * (3 * (m : ℝ) / 16)) =
          (6 * (3 * (m : ℝ) / 16)) *
            (bernThreeFourthsPMF.toProbDist b * (centeredBernStep b) ^ 2) by intro; ring,
          ← Finset.mul_sum, hstep2]
      have hterm3 : (∑ b : Bool, bernThreeFourthsPMF.toProbDist b * (4 * centeredBernStep b * E3)) =
          0 := by
        simp_rw [show ∀ b, bernThreeFourthsPMF.toProbDist b * (4 * centeredBernStep b * E3) =
            (4 * E3) * (bernThreeFourthsPMF.toProbDist b * centeredBernStep b) by intro; ring,
          ← Finset.mul_sum, hstep1, mul_zero]
      have hterm4 : (∑ b : Bool, bernThreeFourthsPMF.toProbDist b *
            ((27 * (m : ℝ) ^ 2 - 6 * (m : ℝ)) / 256)) =
          (27 * (m : ℝ) ^ 2 - 6 * (m : ℝ)) / 256 := by
        rw [← Finset.sum_mul, bernThreeFourthsPMF.isProbDist_toProbDist.sum_eq_one, one_mul]
      rw [hterm1, hterm2, hterm3, hterm4]; push_cast; ring
    exact ⟨h1, h2, h4⟩

/-- **Discrepancy Counterexample 2 (`testing-monotonicity.tex:28, 64`)**: for every positive
sample count `m ≥ 1`, running Figure `\ref{fig:alg}`'s literal threshold test
`m * (1 / 2 + √η / 2)` on the `1 / 4`-far distribution `edgeErratumWitnessPMF` along the
`η = 1 / 4` violated edge `(![false, false], 0)` fails to reject with probability strictly greater
than `0.01` (contradicting the `≤ 0.01` Hoeffding claim in `testing-monotonicity.tex:64`). -/
theorem zero_point_zero_one_lt_algAcceptProb_literalEdgeQueryTest_fin_two (m : ℕ) (hm : 1 ≤ m) :
    (0.01 : ℝ) <
      algAcceptProb (literalEdgeQueryTest 2 ![false, false] 0 (1 / 4) m)
        edgeErratumWitnessPMF := by
  rw [algAcceptProb_literalEdgeQueryTest_eq_prob_bern m]
  let w : (Fin m → Bool) → ℝ := fun v ↦
    (prodPMF (fun _ : Fin m ↦ bernThreeFourthsPMF)).toProbDist v
  let Z : (Fin m → Bool) → ℝ := centeredBernSum m
  have hw_nn : ∀ v, 0 ≤ w v := fun v ↦ (prodPMF _).toProbDist_nonneg v
  obtain ⟨hE1, hE2, hE4⟩ := centeredBernSum_moments m
  have hE1' : (∑ v : Fin m → Bool, w v * Z v) = 0 := hE1
  have hE2' : (∑ v : Fin m → Bool, w v * (Z v) ^ 2) = 3 * (m : ℝ) / 16 := hE2
  have hE4' : (∑ v : Fin m → Bool, w v * (Z v) ^ 4) =
      (27 * (m : ℝ) ^ 2 - 6 * (m : ℝ)) / 256 := hE4
  let E2 : ℝ := ∑ v : Fin m → Bool, w v * (Z v) ^ 2
  let E4 : ℝ := ∑ v : Fin m → Bool, w v * (Z v) ^ 4
  let Eabs : ℝ := ∑ v : Fin m → Bool, w v * |Z v|
  let Eabs3 : ℝ := ∑ v : Fin m → Bool, w v * |Z v| ^ 3
  let Ppos : ℝ := ∑ v : Fin m → Bool, w v * (if 0 < Z v then (1 : ℝ) else 0)
  have hE2_pos : 0 < E2 := by
    change 0 < ∑ v : Fin m → Bool, w v * (Z v) ^ 2
    rw [hE2']
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  have hE4_le : E4 ≤ 3 * E2 ^ 2 := by
    change ∑ v : Fin m → Bool, w v * (Z v) ^ 4 ≤ 3 * (∑ v : Fin m → Bool, w v * (Z v) ^ 2) ^ 2
    rw [hE4', hE2']
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hcs1 : E2 ^ 2 ≤ Eabs * Eabs3 := by
    have h := weighted_cauchy_schwarz w (fun v ↦ Real.sqrt |Z v|)
      (fun v ↦ Real.sqrt |Z v| * |Z v|) hw_nn
    have hl : (∑ v : Fin m → Bool, w v * (Real.sqrt |Z v| * (Real.sqrt |Z v| * |Z v|))) = E2 :=
      Finset.sum_congr rfl fun v _ ↦ by
        rw [show Real.sqrt |Z v| * (Real.sqrt |Z v| * |Z v|) =
          (Real.sqrt |Z v| * Real.sqrt |Z v|) * |Z v| by ring,
          Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
    have hr1 : (∑ v : Fin m → Bool, w v * (Real.sqrt |Z v|) ^ 2) = Eabs :=
      Finset.sum_congr rfl fun v _ ↦ by rw [Real.sq_sqrt (abs_nonneg _)]
    have hr2 : (∑ v : Fin m → Bool, w v * (Real.sqrt |Z v| * |Z v|) ^ 2) = Eabs3 :=
      Finset.sum_congr rfl fun v _ ↦ by
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
    rwa [hl, hr1, hr2] at h
  have hcs2 : Eabs3 ^ 2 ≤ E2 * E4 := by
    have h := weighted_cauchy_schwarz w (fun v ↦ |Z v|) (fun v ↦ (Z v) ^ 2) hw_nn
    have hl : (∑ v : Fin m → Bool, w v * (|Z v| * (Z v) ^ 2)) = Eabs3 :=
      Finset.sum_congr rfl fun v _ ↦ by rw [← sq_abs (Z v)]; ring
    have hr1 : (∑ v : Fin m → Bool, w v * |Z v| ^ 2) = E2 :=
      Finset.sum_congr rfl fun v _ ↦ by rw [sq_abs]
    have hr2 : (∑ v : Fin m → Bool, w v * ((Z v) ^ 2) ^ 2) = E4 :=
      Finset.sum_congr rfl fun v _ ↦ by ring
    rwa [hl, hr1, hr2] at h
  have hEabs_eq : Eabs = 2 * ∑ v : Fin m → Bool, w v * (Z v * if 0 < Z v then (1 : ℝ) else 0) := by
    have hsum_split : (∑ v : Fin m → Bool, w v * (Z v * if 0 < Z v then (1 : ℝ) else 0)) -
        (∑ v : Fin m → Bool, w v * ((-Z v) * if Z v ≤ 0 then (1 : ℝ) else 0)) = 0 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans hE1'
      by_cases hv : 0 < Z v
      · rw [ite_eq_left hv, ite_eq_right (not_le.mpr hv)]; ring
      · rw [ite_eq_right hv, ite_eq_left (le_of_not_gt hv)]; ring
    have hpos_part : Eabs =
        (∑ v : Fin m → Bool, w v * (Z v * if 0 < Z v then (1 : ℝ) else 0)) +
          (∑ v : Fin m → Bool, w v * ((-Z v) * if Z v ≤ 0 then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : 0 < Z v
      · rw [ite_eq_left hv, ite_eq_right (not_le.mpr hv), abs_of_pos hv]; ring
      · have hv' : Z v ≤ 0 := le_of_not_gt hv
        rw [ite_eq_right hv, ite_eq_left hv', abs_of_nonpos hv']; ring
    linarith
  have hcs3 : Eabs ^ 2 ≤ 4 * E2 * Ppos := by
    have h := weighted_cauchy_schwarz w Z (fun v ↦ if 0 < Z v then (1 : ℝ) else 0) hw_nn
    have hsq1 : (∑ v : Fin m → Bool, w v * (if 0 < Z v then (1 : ℝ) else 0) ^ 2) = Ppos :=
      Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    rw [hsq1] at h; rw [hEabs_eq]; linarith
  have hcube : E2 ^ 3 ≤ 12 * E2 ^ 3 * Ppos := by
    have h4pow : E2 ^ 4 ≤ Eabs ^ 2 * Eabs3 ^ 2 := by
      calc E2 ^ 4 = (E2 ^ 2) ^ 2 := by ring
        _ ≤ (Eabs * Eabs3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = Eabs ^ 2 * Eabs3 ^ 2 := by ring
    have hPpos_nn : 0 ≤ Ppos :=
      Finset.sum_nonneg fun v _ ↦ mul_nonneg (hw_nn v) (by split_ifs <;> norm_num)
    have hbound4 : E2 ^ 4 ≤ (4 * E2 * Ppos) * (E2 * E4) :=
      h4pow.trans (mul_le_mul hcs3 hcs2 (sq_nonneg _) (by positivity))
    have hbound4' : E2 ^ 4 ≤ (4 * E2 * Ppos) * (E2 * (3 * E2 ^ 2)) :=
      hbound4.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE4_le hE2_pos.le)
        (by positivity))
    have hpow_eq : E2 ^ 4 = E2 * E2 ^ 3 := by ring
    have hrhs_eq : (4 * E2 * Ppos) * (E2 * (3 * E2 ^ 2)) = E2 * (12 * E2 ^ 3 * Ppos) := by ring
    rw [hpow_eq, hrhs_eq] at hbound4'
    exact le_of_mul_le_mul_left hbound4' hE2_pos
  have hPpos : 1 / 12 ≤ Ppos := by
    have hE2_3 : 0 < E2 ^ 3 := pow_pos hE2_pos 3
    nlinarith
  have hPpos_le : Ppos ≤ ∑ v : Fin m → Bool, w v *
      (if (∑ k : Fin m, if v k then (1 : ℝ) else 0) ≤ (m : ℝ) * (3 / 4) then 1 else 0) := by
    refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn v)
    by_cases hv : 0 < Z v
    · have hsum_le : (∑ k : Fin m, if v k then (1 : ℝ) else 0) ≤ (m : ℝ) * (3 / 4) := by
        have hZ_eq : Z v = (m : ℝ) * (3 / 4) - ∑ k : Fin m, if v k then (1 : ℝ) else 0 := by
          simp only [Z, centeredBernSum, centeredBernStep]
          rw [show (m : ℝ) * (3 / 4) - ∑ k : Fin m, (if v k then (1 : ℝ) else 0) =
              ∑ k : Fin m, ((3 / 4 : ℝ) - if v k then 1 else 0) by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]]
          exact Finset.sum_congr rfl fun k _ ↦ by cases v k <;> norm_num
        linarith
      rw [ite_eq_left hv, ite_eq_left hsum_le]
    · rw [ite_eq_right hv]; split_ifs <;> norm_num
  change 0.01 < ∑ v : Fin m → Bool, w v *
    (if (∑ k : Fin m, if v k then (1 : ℝ) else 0) ≤ (m : ℝ) * (3 / 4) then 1 else 0)
  linarith

end Papers.arxiv_2502_16355
