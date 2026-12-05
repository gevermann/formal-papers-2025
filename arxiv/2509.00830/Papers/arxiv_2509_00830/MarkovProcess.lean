module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunghyun Lee, "Multispecies totally
   asymmetric simple exclusion process with long-range swap", arXiv:2509.00830 (v1),
   https://arxiv.org/abs/2509.00830v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00830.Dynamics
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Uniformized Continuous-Time Markov Process and Forward Master ODE Uniqueness

This module formalizes the uniformized continuous-time Markov process of the multispecies totally
asymmetric simple exclusion process with long-range swap of Eunghyun Lee, *Multispecies totally
asymmetric simple exclusion process with long-range swap* (`arXiv:2509.00830v1`), including
instantaneous jump rates, discrete jump path counts, uniformized transition probabilities and
matrices, mass conservation, the initial condition, the Chapman-Kolmogorov semigroup law, the
Kolmogorov forward master equation, and forward master ODE uniqueness, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00830.jumpRate`, `Papers.arxiv_2509_00830.stepCount`,
  `Papers.arxiv_2509_00830.predFinset`: instantaneous jump rates, $m$-step discrete path counts,
  and finite predecessor supersets.
* `Papers.arxiv_2509_00830.transitionProb`, `Papers.arxiv_2509_00830.transitionMatrix`:
  uniformized continuous-time transition probabilities $P_{c_0}(c_1; t)$ and word matrices
  $\mathbf{P}_Y(X; t)$.
* `Papers.arxiv_2509_00830.tsum_transitionProb_eq_one`,
  `Papers.arxiv_2509_00830.transitionProb_add`,
  `Papers.arxiv_2509_00830.hasDerivAt_transitionProb`,
  `Papers.arxiv_2509_00830.hasDerivAt_transitionMatrix`: probability conservation,
  Chapman-Kolmogorov semigroup law, and forward master equations.
* `Papers.arxiv_2509_00830.eq_of_masterODE`,
  `Papers.arxiv_2509_00830.transitionProb_eq_of_masterODE`,
  `Papers.arxiv_2509_00830.transitionMatrix_eq_of_masterODE`: forward master ODE uniqueness
  principles via lexicographic configuration-weight induction.

## Source correspondence

* Section 2.1
  (`Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:431-443`)
  and `\eqref{initial-condition}` (`line 1867`): `transitionProb`, `transitionMatrix`,
  `transitionMatrix_zero`.
* Section 2.2 (`lines 445-564`) and Section 3.3 (`lines 1850-1950`): `jumpRate`, `stepCount`,
  `hasDerivAt_transitionProb`, `transitionProb_eq_of_masterODE`,
  `transitionMatrix_eq_of_masterODE`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_00830

open BigOperators Finset Filter

/-! ### Instantaneous jump rates and discrete path counts -/

/-- Instantaneous jump rate from `c₀` to `c₁` ($1$ if `c₁ = jumpStep c₀ k` for some `k`,
else $0$). -/
def jumpRate {n N : ℕ} (c₀ c₁ : Config n N) : ℝ :=
  if ∃ k : Fin n, jumpStep c₀ k = c₁ then 1 else 0

theorem jumpRate_def {n N : ℕ} (c₀ c₁ : Config n N) :
    jumpRate c₀ c₁ = if ∃ k : Fin n, jumpStep c₀ k = c₁ then 1 else 0 := by
  rfl

theorem jumpRate_ne_zero_iff {n N : ℕ} (c₀ c₁ : Config n N) :
    jumpRate c₀ c₁ ≠ 0 ↔ ∃ k : Fin n, jumpStep c₀ k = c₁ := by
  rw [jumpRate_def]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem jumpRate_eq_card_filter {n N : ℕ} (c₀ c₁ : Config n N) :
    jumpRate c₀ c₁ = ((Finset.univ.filter fun k : Fin n ↦ jumpStep c₀ k = c₁).card : ℝ) := by
  rw [jumpRate_def]
  split_ifs with h
  · rcases h with ⟨k, rfl⟩
    have hc : (Finset.univ.filter fun j : Fin n ↦ jumpStep c₀ j = jumpStep c₀ k) = {k} := by
      ext j; simp [(jumpStep_injective c₀).eq_iff]
    rw [hc, Finset.card_singleton, Nat.cast_one]
  · have hc : (Finset.univ.filter fun j : Fin n ↦ jumpStep c₀ j = c₁) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ hj ↦ h ⟨j, hj⟩
    rw [hc, Finset.card_empty, Nat.cast_zero]

@[simp]
theorem jumpRate_jumpStep {n N : ℕ} (c₀ : Config n N) (k : Fin n) :
    jumpRate c₀ (jumpStep c₀ k) = 1 := by simp [jumpRate_def]

@[simp]
theorem jumpRate_self {n N : ℕ} (c₀ : Config n N) : jumpRate c₀ c₀ = 0 := by
  rw [jumpRate_def]
  exact ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦ absurd hk (jumpStep_ne c₀ k)

theorem jumpRate_nonneg {n N : ℕ} (c₀ c₁ : Config n N) : 0 ≤ jumpRate c₀ c₁ := by
  rw [jumpRate_def]; split_ifs <;> norm_num

/-- Total outgoing jump rate from any $n$-particle configuration equals $n$. -/
theorem tsum_jumpRate {n N : ℕ} (c₀ : Config n N) :
    ∑' c₁ : Config n N, jumpRate c₀ c₁ = (n : ℝ) := by
  rw [tsum_eq_sum (s := Finset.univ.image (jumpStep c₀)) fun c₁ hc₁ ↦ by
    rw [jumpRate_def]
    exact ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦
      absurd (hk ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)) hc₁]
  have h1 : ∀ c₁ ∈ Finset.univ.image (jumpStep c₀), jumpRate c₀ c₁ = (1 : ℝ) := fun c₁ hc₁ ↦ by
    rcases Finset.mem_image.mp hc₁ with ⟨k, _, rfl⟩; exact jumpRate_jumpStep c₀ k
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_image_of_injective _ (jumpStep_injective c₀), Finset.card_fin]

/-- Number of $m$-step discrete jump paths from `c₀` to `c₁`. -/
def stepCount {n N : ℕ} : ℕ → Config n N → Config n N → ℕ
  | 0, c₀, c₁ => if c₀ = c₁ then 1 else 0
  | m + 1, c₀, c₁ => ∑ k : Fin n, stepCount m (jumpStep c₀ k) c₁

@[simp]
theorem stepCount_zero {n N : ℕ} (c₀ c₁ : Config n N) :
    stepCount 0 c₀ c₁ = if c₀ = c₁ then 1 else 0 := by
  rfl

@[simp]
theorem stepCount_succ {n N : ℕ} (m : ℕ) (c₀ c₁ : Config n N) :
    stepCount (m + 1) c₀ c₁ = ∑ k : Fin n, stepCount m (jumpStep c₀ k) c₁ := by
  rfl

private def reachFinset {n N : ℕ} : ℕ → Config n N → Finset (Config n N)
  | 0, c₀ => {c₀}
  | m + 1, c₀ => Finset.univ.biUnion fun k : Fin n ↦ reachFinset m (jumpStep c₀ k)

private theorem stepCount_zero_of_not_mem {n N : ℕ} :
    ∀ (m : ℕ) (c₀ c₁ : Config n N), c₁ ∉ reachFinset m c₀ → stepCount m c₀ c₁ = 0
  | 0, c₀, c₁, h => by simp only [reachFinset, Finset.mem_singleton] at h; simp [Ne.symm h]
  | m + 1, c₀, c₁, h => Finset.sum_eq_zero fun k _ ↦
      stepCount_zero_of_not_mem m _ c₁ fun hm ↦
        h (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hm⟩)

theorem stepCount_finite_support {n N : ℕ} (m : ℕ) (c₀ : Config n N) :
    (Function.support (stepCount m c₀)).Finite :=
  (reachFinset m c₀).finite_toSet.subset fun c₁ hc₁ ↦ by
    by_contra hnot; exact hc₁ (stepCount_zero_of_not_mem m c₀ c₁ hnot)

private theorem sum_stepCount_reachFinset {n N : ℕ} :
    ∀ (m : ℕ) (c₀ : Config n N), ∑ c₁ ∈ reachFinset m c₀, stepCount m c₀ c₁ = n ^ m
  | 0, c₀ => by simp [reachFinset]
  | m + 1, c₀ => by
    simp only [stepCount_succ]; rw [Finset.sum_comm]
    have hterm : ∀ k : Fin n,
        ∑ c₁ ∈ reachFinset (m + 1) c₀, stepCount m (jumpStep c₀ k) c₁ = n ^ m := fun k ↦ by
      rw [← sum_stepCount_reachFinset m (jumpStep c₀ k)]
      exact (Finset.sum_subset (fun c₁ hc₁ ↦ Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hc₁⟩)
        fun c₁ _ hnot ↦ stepCount_zero_of_not_mem m _ c₁ hnot).symm
    simp [hterm, pow_succ']

theorem tsum_stepCount_eq_pow {n N : ℕ} (m : ℕ) (c₀ : Config n N) :
    ∑' c₁ : Config n N, (stepCount m c₀ c₁ : ℝ) = (n : ℝ) ^ m := by
  rw [tsum_eq_sum (s := reachFinset m c₀) fun c₁ hc₁ ↦ by
        rw [stepCount_zero_of_not_mem m c₀ c₁ hc₁, Nat.cast_zero],
    ← Nat.cast_sum, sum_stepCount_reachFinset, Nat.cast_pow]

theorem stepCount_le_pow {n N : ℕ} (m : ℕ) (c₀ c₁ : Config n N) :
    stepCount m c₀ c₁ ≤ n ^ m := by
  by_cases hm : c₁ ∈ reachFinset m c₀
  · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm).trans_eq
      (sum_stepCount_reachFinset m c₀)
  · rw [stepCount_zero_of_not_mem m c₀ c₁ hm]; exact Nat.zero_le _

theorem stepCount_eq_zero_of_lt {n N : ℕ} :
    ∀ (m : ℕ) (c₀ c₁ : Config n N), (∃ i : Fin n, c₁.1.1 i < c₀.1.1 i) → stepCount m c₀ c₁ = 0
  | 0, _c₀, _c₁, ⟨_i, hi⟩ => by
    rw [stepCount_zero]; exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hi) (lt_irrefl _)
  | m + 1, c₀, c₁, ⟨i, hi⟩ => Finset.sum_eq_zero fun k _ ↦
      stepCount_eq_zero_of_lt m _ c₁ ⟨i, lt_of_lt_of_le hi (pos_le_jumpStep_pos c₀ k i)⟩

private theorem stepCount_add_sum {n N : ℕ} :
    ∀ (m k : ℕ) (c₀ c₂ : Config n N),
      stepCount (m + k) c₀ c₂ =
        ∑ c₁ ∈ reachFinset m c₀, stepCount m c₀ c₁ * stepCount k c₁ c₂
  | 0, k, c₀, c₂ => by simp [reachFinset]
  | m + 1, k, c₀, c₂ => by
    rw [Nat.succ_add, stepCount_succ]; simp_rw [stepCount_add_sum m k _ c₂]
    have hex : ∀ i : Fin n,
        ∑ c₁ ∈ reachFinset m (jumpStep c₀ i),
            stepCount m (jumpStep c₀ i) c₁ * stepCount k c₁ c₂ =
          ∑ c₁ ∈ reachFinset (m + 1) c₀,
            stepCount m (jumpStep c₀ i) c₁ * stepCount k c₁ c₂ :=
      fun i ↦ Finset.sum_subset (fun c₁ hc₁ ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc₁⟩)
        fun c₁ _ hnot ↦ by rw [stepCount_zero_of_not_mem m _ c₁ hnot, zero_mul]
    simp_rw [hex]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c₁ _ ↦ by rw [← Finset.sum_mul, stepCount_succ]

theorem stepCount_add {n N : ℕ} (m k : ℕ) (c₀ c₂ : Config n N) :
    stepCount (m + k) c₀ c₂ =
      ∑' c₁ : Config n N, stepCount m c₀ c₁ * stepCount k c₁ c₂ := by
  rw [tsum_eq_sum (s := reachFinset m c₀) fun c₁ hc₁ ↦ by
    rw [stepCount_zero_of_not_mem m c₀ c₁ hc₁, zero_mul]]
  exact stepCount_add_sum m k c₀ c₂

private def predPosFinset {n : ℕ} (X₁ : OrderedPos n) : Finset (OrderedPos n) :=
  (Finset.univ : Finset (Finset (Fin n))).biUnion fun S ↦
    let f : Fin n → ℤ := fun i ↦ if i ∈ S then X₁.1 i - 1 else X₁.1 i
    if h : StrictMono f then {⟨f, h⟩} else ∅

/-- Finite superset of all predecessor configurations `c₀` reaching `c₁` in one jump step. -/
def predFinset {n N : ℕ} (c₁ : Config n N) : Finset (Config n N) :=
  predPosFinset c₁.1 ×ˢ (Finset.univ : Finset (Word n N))

theorem mem_predFinset_of_jumpStep {n N : ℕ} {c₀ c₁ : Config n N} {k : Fin n}
    (h : jumpStep c₀ k = c₁) : c₀ ∈ predFinset c₁ := by
  refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ c₀.2⟩
  dsimp only [predPosFinset]
  rw [Finset.mem_biUnion]
  cases hnw : nearestWeakerIdx c₀ k with
  | some j =>
    have hX : c₀.1 = c₁.1 := by rw [← h, jumpStep_of_some hnw]
    have hf : (fun i : Fin n ↦ if i ∈ (∅ : Finset (Fin n)) then c₁.1.1 i - 1 else c₁.1.1 i) =
        c₀.1.1 := funext fun i ↦ by simp [hX]
    refine ⟨∅, Finset.mem_univ _, ?_⟩
    rw [dite_eq_left (hf ▸ c₀.1.2), Finset.mem_singleton]
    exact Subtype.ext hf.symm
  | none =>
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ k ≤ i ∧ i ≤ blockEnd c₀.1 k
    have hf : (fun i : Fin n ↦ if i ∈ S then c₁.1.1 i - 1 else c₁.1.1 i) = c₀.1.1 :=
      funext fun i ↦ by
        have hi : c₁.1.1 i = if k ≤ i ∧ i ≤ blockEnd c₀.1 k then c₀.1.1 i + 1 else c₀.1.1 i := by
          rw [← h, jumpStep_of_none_pos hnw]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hi]; split_ifs <;> omega
    refine ⟨S, Finset.mem_univ _, ?_⟩
    rw [dite_eq_left (hf ▸ c₀.1.2), Finset.mem_singleton]
    exact Subtype.ext hf.symm

theorem stepCount_succ_right {n N : ℕ} (m : ℕ) (c₀ c₁ : Config n N) :
    (stepCount (m + 1) c₀ c₁ : ℝ) =
      ∑ c' ∈ predFinset c₁, jumpRate c' c₁ * (stepCount m c₀ c' : ℝ) := by
  have h1 : ∀ c' : Config n N, (stepCount 1 c' c₁ : ℝ) = jumpRate c' c₁ := fun c' ↦ by
    rw [jumpRate_eq_card_filter, Finset.card_filter]; simp [stepCount_succ]
  rw [stepCount_add_sum m 1 c₀ c₁, Nat.cast_sum]
  simp_rw [Nat.cast_mul, h1, mul_comm _ (jumpRate _ c₁)]
  rw [← Finset.sum_subset
      (Finset.inter_subset_left (s₁ := reachFinset m c₀) (s₂ := predFinset c₁))
      (fun c' hc' hnot ↦ by
        have hjr : jumpRate c' c₁ = 0 := by
          rw [jumpRate_def]
          exact ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦
            False.elim (hnot (Finset.mem_inter.mpr ⟨hc', mem_predFinset_of_jumpStep hk⟩))
        rw [hjr, zero_mul]),
    ← Finset.sum_subset
      (Finset.inter_subset_right (s₁ := reachFinset m c₀) (s₂ := predFinset c₁))
      (fun c' hc' hnot ↦ by
        rw [stepCount_zero_of_not_mem m c₀ c' (fun hr ↦ hnot (Finset.mem_inter.mpr ⟨hr, hc'⟩)),
          Nat.cast_zero, mul_zero])]

/-! ### Uniformized transition probabilities, semigroup law, and forward master equation -/

/-- Uniformized continuous-time transition probability $P_{c_0}(c_1; t)$ of the $n$-particle
long-range swap process. -/
noncomputable def transitionProb {n N : ℕ} (c₀ c₁ : Config n N) (t : ℝ) : ℝ :=
  Real.exp (-((n : ℝ) * t)) *
    ∑' m : ℕ, (t ^ m / (m.factorial : ℝ)) * (stepCount m c₀ c₁ : ℝ)

theorem transitionProb_def {n N : ℕ} (c₀ c₁ : Config n N) (t : ℝ) :
    transitionProb c₀ c₁ t =
      Real.exp (-((n : ℝ) * t)) *
        ∑' m : ℕ, (t ^ m / (m.factorial : ℝ)) * (stepCount m c₀ c₁ : ℝ) := by
  rfl

/-- $N^n \times N^n$ transition probability submatrix $\mathbf{P}_Y(X; t)$ whose
$(\pi, \nu)$-entry is $P_{(Y, \nu)}(X, \pi; t)$. -/
noncomputable def transitionMatrix {n N : ℕ} (Y X : OrderedPos n) (t : ℝ) :
    Matrix (Word n N) (Word n N) ℂ :=
  Matrix.of fun π ν ↦ (transitionProb (Y, ν) (X, π) t : ℂ)

theorem transitionMatrix_def {n N : ℕ} (Y X : OrderedPos n) (t : ℝ) :
    transitionMatrix (N := N) Y X t =
      Matrix.of fun π ν ↦ (transitionProb (Y, ν) (X, π) t : ℂ) := by
  rfl

@[simp]
theorem transitionMatrix_apply {n N : ℕ} (Y X : OrderedPos n) (t : ℝ) (π ν : Word n N) :
    transitionMatrix (N := N) Y X t π ν = (transitionProb (Y, ν) (X, π) t : ℂ) := by
  rfl

private theorem summable_norm_stepTerm {n N : ℕ} (c₀ c₁ : Config n N) (t : ℝ) :
    Summable fun m : ℕ ↦ ‖(t ^ m / (m.factorial : ℝ)) * (stepCount m c₀ c₁ : ℝ)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (Real.summable_pow_div_factorial (|t| * (n : ℝ)))
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
  have hle : (stepCount m c₀ c₁ : ℝ) ≤ (n : ℝ) ^ m := by exact_mod_cast stepCount_le_pow m c₀ c₁
  rw [mul_pow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle (pow_nonneg (abs_nonneg t) m)) (Nat.cast_nonneg _)

private theorem summable_stepTerm {n N : ℕ} (c₀ c₁ : Config n N) (t : ℝ) :
    Summable fun m : ℕ ↦ (t ^ m / (m.factorial : ℝ)) * (stepCount m c₀ c₁ : ℝ) :=
  (summable_norm_stepTerm c₀ c₁ t).of_norm

theorem transitionProb_nonneg {n N : ℕ} (c₀ c₁ : Config n N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ transitionProb c₀ c₁ t :=
  mul_nonneg (Real.exp_nonneg _) <| tsum_nonneg fun m ↦
    mul_nonneg (div_nonneg (pow_nonneg ht m) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

@[simp]
theorem transitionProb_zero {n N : ℕ} (c₀ c₁ : Config n N) :
    transitionProb c₀ c₁ 0 = if c₀ = c₁ then 1 else 0 := by
  rw [transitionProb_def, mul_zero, neg_zero, Real.exp_zero, one_mul, tsum_eq_single 0]
  · simp [stepCount_zero]
  · intro m hm; rw [zero_pow hm, zero_div, zero_mul]

/-- Initial condition `\eqref{initial-condition}` for the transition probability matrix. -/
@[simp]
theorem transitionMatrix_zero {n N : ℕ} (Y X : OrderedPos n) :
    transitionMatrix (N := N) Y X 0 = if X = Y then 1 else 0 := by
  ext π ν
  simp only [transitionMatrix_apply, transitionProb_zero]
  by_cases hXY : X = Y
  · subst hXY; simp [Matrix.one_apply, eq_comm]; split_ifs <;> simp
  · have hne : (Y, ν) ≠ (X, π) := fun h ↦ hXY (congrArg Prod.fst h).symm
    simp [hXY, hne]

theorem transitionProb_eq_zero_of_lt {n N : ℕ} {c₀ c₁ : Config n N}
    (h : ∃ i : Fin n, c₁.1.1 i < c₀.1.1 i) (t : ℝ) :
    transitionProb c₀ c₁ t = 0 := by
  rw [transitionProb_def]; simp [stepCount_eq_zero_of_lt _ c₀ c₁ h]

theorem transitionMatrix_eq_zero_of_lt {n N : ℕ} {Y X : OrderedPos n}
    (h : ∃ i : Fin n, X.1 i < Y.1 i) (t : ℝ) :
    transitionMatrix (N := N) Y X t = 0 := by
  ext π ν; simp [transitionProb_eq_zero_of_lt (c₀ := (Y, ν)) (c₁ := (X, π)) h t]

/-- Conservation of total probability mass: $\sum_{c_1} P_{c_0}(c_1; t) = 1$. -/
theorem tsum_transitionProb_eq_one {n N : ℕ} (c₀ : Config n N) {t : ℝ} (ht : 0 ≤ t) :
    ∑' c₁ : Config n N, transitionProb c₀ c₁ t = 1 := by
  simp_rw [transitionProb_def]; rw [tsum_mul_left]
  have hrow : ∀ m : ℕ, Summable fun c₁ : Config n N ↦
      (t ^ m / (m.factorial : ℝ)) * (stepCount m c₀ c₁ : ℝ) := fun m ↦
    summable_of_ne_finset_zero (s := reachFinset m c₀) fun c₁ hc₁ ↦ by
      rw [stepCount_zero_of_not_mem m c₀ c₁ hc₁, Nat.cast_zero, mul_zero]
  have hsum_row : ∀ m : ℕ,
      ∑' c₁ : Config n N, (t ^ m / (m.factorial : ℝ)) * (stepCount m c₀ c₁ : ℝ) =
        ((n : ℝ) * t) ^ m / (m.factorial : ℝ) := fun m ↦ by
    rw [tsum_mul_left, tsum_stepCount_eq_pow]; ring
  have hprod : Summable fun p : ℕ × Config n N ↦
      (t ^ p.1 / (p.1.factorial : ℝ)) * (stepCount p.1 c₀ p.2 : ℝ) :=
    (summable_prod_of_nonneg fun p ↦
      mul_nonneg (div_nonneg (pow_nonneg ht p.1) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).mpr
      ⟨hrow, by simp_rw [hsum_row]; exact Real.summable_pow_div_factorial ((n : ℝ) * t)⟩
  rw [Summable.tsum_comm' hprod hrow (fun c₁ ↦ summable_stepTerm c₀ c₁ t)]
  simp_rw [hsum_row]
  have hexp : ∑' m : ℕ, ((n : ℝ) * t) ^ m / (m.factorial : ℝ) = Real.exp ((n : ℝ) * t) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

private theorem add_pow_div_factorial (s t : ℝ) (k : ℕ) :
    (s + t) ^ k / (k.factorial : ℝ) =
      ∑ p ∈ Finset.antidiagonal k,
        (s ^ p.1 / (p.1.factorial : ℝ)) * (t ^ p.2 / (p.2.factorial : ℝ)) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (s ^ a / (a.factorial : ℝ)) * (t ^ b / (b.factorial : ℝ))),
    add_pow, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hch : (k.choose a : ℝ) * (a.factorial : ℝ) * ((k - a).factorial : ℝ) =
      (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (Nat.le_of_lt_succ (Finset.mem_range.mp ha))
  have hfa : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hfb : ((k - a).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - a))
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfa, hfb, hfk]
  have := congrArg (fun x ↦ s ^ a * t ^ (k - a) * x) hch
  linarith

private noncomputable def chapmanTerm {n N : ℕ} (c₀ c₂ : Config n N) (s t : ℝ)
    (k : ℕ) (c₁ : Config n N) : ℝ :=
  ∑ p ∈ Finset.antidiagonal k,
    ((s ^ p.1 / (p.1.factorial : ℝ)) * (t ^ p.2 / (p.2.factorial : ℝ))) *
      ((stepCount p.1 c₀ c₁ : ℝ) * (stepCount p.2 c₁ c₂ : ℝ))

private def chapmanSupp {n N : ℕ} (c₀ : Config n N) (k : ℕ) : Finset (Config n N) :=
  (Finset.antidiagonal k).biUnion fun p ↦ reachFinset p.1 c₀

private theorem chapmanTerm_eq_zero_of_not_mem {n N : ℕ} (c₀ c₂ : Config n N) (s t : ℝ)
    (k : ℕ) {c₁ : Config n N} (hc₁ : c₁ ∉ chapmanSupp c₀ k) :
    chapmanTerm c₀ c₂ s t k c₁ = 0 :=
  Finset.sum_eq_zero fun p hp ↦ by
    rw [stepCount_zero_of_not_mem p.1 c₀ c₁
        fun hm ↦ hc₁ (Finset.mem_biUnion.mpr ⟨p, hp, hm⟩),
      Nat.cast_zero, zero_mul, mul_zero]

private theorem sum_chapmanSupp_antidiagonal {n N : ℕ} (c₀ c₂ : Config n N) {k : ℕ}
    {p : ℕ × ℕ} (hp : p ∈ Finset.antidiagonal k) :
    ∑ c₁ ∈ chapmanSupp c₀ k, (stepCount p.1 c₀ c₁ : ℝ) * (stepCount p.2 c₁ c₂ : ℝ) =
      (stepCount k c₀ c₂ : ℝ) := by
  have hsub : reachFinset p.1 c₀ ⊆ chapmanSupp c₀ k := fun c₁ hc₁ ↦
    Finset.mem_biUnion.mpr ⟨p, hp, hc₁⟩
  rw [← Finset.sum_subset hsub fun c₁ _ hc₁ ↦ by
        rw [stepCount_zero_of_not_mem p.1 c₀ c₁ hc₁, Nat.cast_zero, zero_mul],
    ← Finset.mem_antidiagonal.mp hp, stepCount_add_sum p.1 p.2 c₀ c₂, Nat.cast_sum]
  simp_rw [Nat.cast_mul]

private theorem summable_norm_chapmanTerm_prod {n N : ℕ} (c₀ c₂ : Config n N) (s t : ℝ) :
    Summable fun q : ℕ × Config n N ↦ ‖chapmanTerm c₀ c₂ s t q.1 q.2‖ := by
  rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
  refine ⟨fun k ↦ summable_of_ne_finset_zero (s := chapmanSupp c₀ k) fun c₁ hc₁ ↦ by
    rw [chapmanTerm_eq_zero_of_not_mem c₀ c₂ s t k hc₁, norm_zero], ?_⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (Real.summable_pow_div_factorial ((|s| + |t|) * (n : ℝ)))
  rw [tsum_eq_sum (s := chapmanSupp c₀ k) fun c₁ hc₁ ↦ by
    rw [chapmanTerm_eq_zero_of_not_mem c₀ c₂ s t k hc₁, norm_zero]]
  have hle : ∀ c₁ ∈ chapmanSupp c₀ k, ‖chapmanTerm c₀ c₂ s t k c₁‖ ≤
      ∑ p ∈ Finset.antidiagonal k,
        ((|s| ^ p.1 / (p.1.factorial : ℝ)) * (|t| ^ p.2 / (p.2.factorial : ℝ))) *
          ((stepCount p.1 c₀ c₁ : ℝ) * (stepCount p.2 c₁ c₂ : ℝ)) := fun c₁ _ ↦
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun p _ ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]; exact le_rfl
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_comm]
  have hterm : ∀ p ∈ Finset.antidiagonal k,
      (∑ c₁ ∈ chapmanSupp c₀ k,
        ((|s| ^ p.1 / (p.1.factorial : ℝ)) * (|t| ^ p.2 / (p.2.factorial : ℝ))) *
          ((stepCount p.1 c₀ c₁ : ℝ) * (stepCount p.2 c₁ c₂ : ℝ))) ≤
        ((|s| ^ p.1 / (p.1.factorial : ℝ)) * (|t| ^ p.2 / (p.2.factorial : ℝ))) *
          (n : ℝ) ^ k := fun p hp ↦ by
    rw [← Finset.mul_sum, sum_chapmanSupp_antidiagonal c₀ c₂ hp]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast stepCount_le_pow k c₀ c₂)
      (mul_nonneg (div_nonneg (pow_nonneg (abs_nonneg s) _) (Nat.cast_nonneg _))
        (div_nonneg (pow_nonneg (abs_nonneg t) _) (Nat.cast_nonneg _)))
  exact (Finset.sum_le_sum hterm).trans_eq <| by
    rw [← Finset.sum_mul, ← add_pow_div_factorial, mul_pow, div_mul_eq_mul_div]

private theorem sum_chapmanTerm_eq {n N : ℕ} (c₀ c₂ : Config n N) (s t : ℝ) (k : ℕ) :
    ∑' c₁ : Config n N, chapmanTerm c₀ c₂ s t k c₁ =
      ((s + t) ^ k / (k.factorial : ℝ)) * (stepCount k c₀ c₂ : ℝ) := by
  rw [tsum_eq_sum (s := chapmanSupp c₀ k) fun _ hc₁ ↦
    chapmanTerm_eq_zero_of_not_mem c₀ c₂ s t k hc₁]
  simp only [chapmanTerm]
  rw [Finset.sum_comm]
  have hinner : ∀ p ∈ Finset.antidiagonal k,
      ∑ c₁ ∈ chapmanSupp c₀ k,
        ((s ^ p.1 / (p.1.factorial : ℝ)) * (t ^ p.2 / (p.2.factorial : ℝ))) *
          ((stepCount p.1 c₀ c₁ : ℝ) * (stepCount p.2 c₁ c₂ : ℝ)) =
        ((s ^ p.1 / (p.1.factorial : ℝ)) * (t ^ p.2 / (p.2.factorial : ℝ))) *
          (stepCount k c₀ c₂ : ℝ) := fun p hp ↦ by
    rw [← Finset.mul_sum, sum_chapmanSupp_antidiagonal c₀ c₂ hp]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← add_pow_div_factorial]

/-- Chapman-Kolmogorov semigroup law for the continuous-time transition probabilities. -/
theorem transitionProb_add {n N : ℕ} (c₀ c₂ : Config n N) (s t : ℝ) :
    transitionProb c₀ c₂ (s + t) =
      ∑' c₁ : Config n N, transitionProb c₀ c₁ s * transitionProb c₁ c₂ t := by
  have hmul : ∀ c₁ : Config n N,
      transitionProb c₀ c₁ s * transitionProb c₁ c₂ t =
        Real.exp (-((n : ℝ) * (s + t))) * ∑' k : ℕ, chapmanTerm c₀ c₂ s t k c₁ := fun c₁ ↦ by
    rw [transitionProb_def, transitionProb_def, mul_mul_mul_comm, ← Real.exp_add]
    have hexp : -((n : ℝ) * s) + -((n : ℝ) * t) = -((n : ℝ) * (s + t)) := by ring
    rw [hexp, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_stepTerm c₀ c₁ s) (summable_norm_stepTerm c₁ c₂ t)]
    congr 1; exact tsum_congr fun k ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  simp_rw [hmul]; rw [tsum_mul_left, transitionProb_def]; congr 1
  have hprod : Summable (Function.uncurry (chapmanTerm c₀ c₂ s t)) :=
    (summable_norm_chapmanTerm_prod c₀ c₂ s t).of_norm
  rw [hprod.tsum_comm]
  exact tsum_congr fun k ↦ (sum_chapmanTerm_eq c₀ c₂ s t k).symm

/-- Kolmogorov forward master equation for the continuous-time long-range swap process:
$\frac{d}{dt} P_{c_0}(c_1; t) = \sum_{c' \in \mathrm{pred}(c_1)} q(c', c_1) P_{c_0}(c'; t)
- n P_{c_0}(c_1; t)$. -/
theorem hasDerivAt_transitionProb {n N : ℕ} (c₀ c₁ : Config n N) (t : ℝ) :
    HasDerivAt (transitionProb c₀ c₁)
      ((∑ c' ∈ predFinset c₁, jumpRate c' c₁ * transitionProb c₀ c' t) -
        (n : ℝ) * transitionProb c₀ c₁ t) t := by
  let g : ℕ → ℝ → ℝ := fun m u ↦ (u ^ m / (m.factorial : ℝ)) * (stepCount m c₀ c₁ : ℝ)
  let g' : ℕ → ℝ → ℝ := fun m u ↦
    match m with
    | 0 => 0
    | k + 1 => (u ^ k / (k.factorial : ℝ)) * (stepCount (k + 1) c₀ c₁ : ℝ)
  let R : ℝ := |t| + 1
  let u : ℕ → ℝ := fun m ↦
    match m with | 0 => 0 | k + 1 => (n : ℝ) * ((R * (n : ℝ)) ^ k / (k.factorial : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial (R * (n : ℝ))).mul_left (n : ℝ)
  have hg : ∀ m y, y ∈ Set.Ioo (-R) R → HasDerivAt (g m) (g' m y) y := fun m y _ ↦ by
    cases m with
    | zero =>
      simp only [g, g', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      exact hasDerivAt_const y _
    | succ k =>
      have hd := (((hasDerivAt_pow (k + 1) y).div_const ((k + 1).factorial : ℝ)).mul_const
        (stepCount (k + 1) c₀ c₁ : ℝ))
      convert hd using 1
      have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      dsimp only [g']; rw [hfac, Nat.add_sub_cancel]; field_simp [hne]
  have hg' : ∀ m y, y ∈ Set.Ioo (-R) R → ‖g' m y‖ ≤ u m := fun m y hy ↦ by
    cases m with
    | zero => simp [g', u]
    | succ k =>
      dsimp only [g', u]
      simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
      have h1 : |y| ^ k / (k.factorial : ℝ) * (stepCount (k + 1) c₀ c₁ : ℝ) ≤
          R ^ k / (k.factorial : ℝ) * (n : ℝ) ^ (k + 1) :=
        mul_le_mul (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le k) (Nat.cast_nonneg _))
          (by exact_mod_cast stepCount_le_pow (k + 1) c₀ c₁) (Nat.cast_nonneg _)
          (div_nonneg (pow_nonneg (by positivity : 0 ≤ R) k) (Nat.cast_nonneg _))
      exact h1.trans_eq (by rw [pow_succ', mul_pow]; ring)
  have htmem : t ∈ Set.Ioo (-R) R :=
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hS : HasDerivAt (fun x ↦ ∑' m : ℕ, g m x) (∑' m : ℕ, g' m t) t :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' htmem
      (summable_stepTerm c₀ c₁ t) htmem
  have hderiv_sum : ∑' m : ℕ, g' m t =
      ∑ c' ∈ predFinset c₁, jumpRate c' c₁ *
        ∑' m : ℕ, (t ^ m / (m.factorial : ℝ)) * (stepCount m c₀ c' : ℝ) := by
    have hsg' : Summable fun m ↦ g' m t :=
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ hg' m t htmem) hu).of_norm
    rw [hsg'.tsum_eq_zero_add]; simp only [g', zero_add]
    simp_rw [stepCount_succ_right, Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun c' _ ↦
      ((summable_stepTerm c₀ c' t).mul_left (jumpRate c' c₁)).congr fun m ↦ by ring]
    exact Finset.sum_congr rfl fun c' _ ↦ by
      rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by ring
  rw [hderiv_sum] at hS
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-((n : ℝ) * x)))
      (-((n : ℝ)) * Real.exp (-((n : ℝ) * t))) t := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -((n : ℝ) * x)) (-((n : ℝ))) t := by
      simpa [neg_mul] using (hasDerivAt_id t).const_mul (-(n : ℝ))
    simpa [mul_comm] using hlin.exp
  have hprod := hexp.mul hS
  have hfun : transitionProb c₀ c₁ =
      (fun x : ℝ ↦ Real.exp (-((n : ℝ) * x)) * ∑' m : ℕ, g m x) := rfl
  rw [hfun]
  convert hprod using 1
  simp_rw [transitionProb_def, g]; rw [Finset.mul_sum]
  have hsum : ∑ c' ∈ predFinset c₁,
      Real.exp (-((n : ℝ) * t)) *
        (jumpRate c' c₁ * ∑' m : ℕ, t ^ m / (m.factorial : ℝ) * (stepCount m c₀ c' : ℝ)) =
      ∑ c' ∈ predFinset c₁,
        jumpRate c' c₁ *
          (Real.exp (-((n : ℝ) * t)) *
            ∑' m : ℕ, t ^ m / (m.factorial : ℝ) * (stepCount m c₀ c' : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Entrywise Kolmogorov forward master equation for the transition probability matrix
`transitionMatrix`. -/
theorem hasDerivAt_transitionMatrix {n N : ℕ} (Y X : OrderedPos n) (t : ℝ) (π ν : Word n N) :
    HasDerivAt (fun s ↦ transitionMatrix (N := N) Y X s π ν)
      ((∑ c' ∈ predFinset (X, π),
          (jumpRate c' (X, π) : ℂ) * transitionMatrix (N := N) Y c'.1 t c'.2 ν) -
        (n : ℂ) * transitionMatrix (N := N) Y X t π ν) t := by
  have hd := (hasDerivAt_transitionProb (Y, ν) (X, π) t).ofReal_comp
  simp only [transitionMatrix_apply]
  convert hd using 1
  push_cast
  rfl

/-! ### Forward master ODE uniqueness -/

private theorem scalar_exp_ode_zero {n : ℕ} {f : ℝ → ℝ}
    (hode : ∀ t : ℝ, HasDerivAt f (-(n : ℝ) * f t) t) (h0 : f 0 = 0) (t : ℝ) : f t = 0 := by
  let g : ℝ → ℝ := fun x ↦ Real.exp ((n : ℝ) * x) * f x
  have hg : ∀ x : ℝ, HasDerivAt g 0 x := fun x ↦ by
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp ((n : ℝ) * y))
        ((n : ℝ) * Real.exp ((n : ℝ) * x)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ (n : ℝ) * y) (n : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (n : ℝ)
      simpa [mul_comm] using hlin.exp
    convert hexp.mul (hode x) using 1
    ring
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero (fun x ↦ (hg x).differentiableAt)
    (fun x ↦ (hg x).deriv) t 0
  have hgt : g t = 0 := hconst.trans (by simp [g, h0])
  exact (mul_eq_zero.mp hgt).resolve_left (Real.exp_ne_zero _)

private def wordBound (n N : ℕ) : ℕ :=
  (∑ i : Fin n, (i.1 + 1) * N) + 1

private theorem configWeight_snd_lt_wordBound {n N : ℕ} (c : Config n N) :
    (configWeight c).2 < wordBound n N := by
  rw [configWeight_def]
  have hle : ∑ i : Fin n, (i.1 + 1) * (c.2 i).1 ≤ ∑ i : Fin n, (i.1 + 1) * N :=
    Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (c.2 i).2.le
  exact Nat.lt_succ_of_le hle

private def configRank {n N : ℕ} (Y : OrderedPos n) (c : Config n N) : ℕ :=
  (∑ i : Fin n, (c.1.1 i - Y.1 i)).toNat * wordBound n N + (configWeight c).2

private theorem configRank_lt_of_jumpStep {n N : ℕ} (Y : OrderedPos n) {c' c : Config n N}
    {k : Fin n} (hk : jumpStep c' k = c) (hY' : ∀ i : Fin n, Y.1 i ≤ c'.1.1 i) :
    configRank Y c' < configRank Y c := by
  have hc'pos : 0 ≤ ∑ i : Fin n, (c'.1.1 i - Y.1 i) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hY' i)
  have hwb := configWeight_snd_lt_wordBound c'
  rcases configWeight_lt_jumpStep c' k with h1 | ⟨h1, h2⟩
  · rw [hk] at h1
    have hsum_lt : ∑ i : Fin n, (c'.1.1 i - Y.1 i) < ∑ i : Fin n, (c.1.1 i - Y.1 i) := by
      simp only [Finset.sum_sub_distrib]; simp only [configWeight_def] at h1; omega
    have hnat_lt : (∑ i : Fin n, (c'.1.1 i - Y.1 i)).toNat <
        (∑ i : Fin n, (c.1.1 i - Y.1 i)).toNat := by omega
    dsimp only [configRank]
    have hmul : (∑ i : Fin n, (c'.1.1 i - Y.1 i)).toNat * wordBound n N + wordBound n N ≤
        (∑ i : Fin n, (c.1.1 i - Y.1 i)).toNat * wordBound n N := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hnat_lt
    omega
  · rw [hk] at h1 h2
    have heq : ∑ i : Fin n, (c'.1.1 i - Y.1 i) = ∑ i : Fin n, (c.1.1 i - Y.1 i) := by
      simp only [Finset.sum_sub_distrib]; simp only [configWeight_def] at h1; rw [h1]
    dsimp only [configRank]
    rw [heq]; omega

private theorem masterODE_zero_of_homog {n N : ℕ} (Y : OrderedPos n)
    (D : Config n N → ℝ → ℝ)
    (hzero : ∀ c t, (∃ i : Fin n, c.1.1 i < Y.1 i) → D c t = 0)
    (hode : ∀ c t, (∀ i : Fin n, Y.1 i ≤ c.1.1 i) →
      HasDerivAt (D c)
        ((∑ c' ∈ predFinset c, jumpRate c' c * D c' t) - (n : ℝ) * D c t) t)
    (hinit : ∀ c, (∀ i : Fin n, Y.1 i ≤ c.1.1 i) → D c 0 = 0)
    (c : Config n N) (t : ℝ) : D c t = 0 := by
  by_cases hc : ∀ i : Fin n, Y.1 i ≤ c.1.1 i
  · suffices ∀ (m : ℕ) (c : Config n N),
        (∀ i : Fin n, Y.1 i ≤ c.1.1 i) → configRank Y c = m → ∀ s : ℝ, D c s = 0 from
      this (configRank Y c) c hc rfl t
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro c hc hm s
      have hpred : ∀ t', ∑ c' ∈ predFinset c, jumpRate c' c * D c' t' = 0 := fun t' ↦
        Finset.sum_eq_zero fun c' _ ↦ by
          by_cases hj : jumpRate c' c = 0
          · rw [hj, zero_mul]
          · obtain ⟨k, hk⟩ := (jumpRate_ne_zero_iff c' c).mp hj
            by_cases hc' : ∀ i : Fin n, Y.1 i ≤ c'.1.1 i
            · have hlt := configRank_lt_of_jumpStep Y hk hc'
              rw [ih (configRank Y c') (hm ▸ hlt) c' hc' rfl t', mul_zero]
            · push Not at hc'
              rw [hzero c' t' hc', mul_zero]
      have hode_c : ∀ t', HasDerivAt (D c) (-(n : ℝ) * D c t') t' := fun t' ↦ by
        have h := hode c t' hc
        rwa [hpred t', zero_sub, ← neg_mul] at h
      exact scalar_exp_ode_zero hode_c (hinit c hc) s
  · push Not at hc
    exact hzero c t hc

/-- General uniqueness for the forward master ODE: any two solutions `F₁, F₂ : Config n N → ℝ → ℝ`
vanishing below `Y`, satisfying the forward master ODE for `∀ i, Y.1 i ≤ c.1.1 i`, and agreeing
at `t = 0` are equal everywhere. -/
theorem eq_of_masterODE {n N : ℕ} (Y : OrderedPos n) (F₁ F₂ : Config n N → ℝ → ℝ)
    (hzero₁ : ∀ c t, (∃ i : Fin n, c.1.1 i < Y.1 i) → F₁ c t = 0)
    (hzero₂ : ∀ c t, (∃ i : Fin n, c.1.1 i < Y.1 i) → F₂ c t = 0)
    (hode₁ : ∀ c t, (∀ i : Fin n, Y.1 i ≤ c.1.1 i) →
      HasDerivAt (F₁ c)
        ((∑ c' ∈ predFinset c, jumpRate c' c * F₁ c' t) - (n : ℝ) * F₁ c t) t)
    (hode₂ : ∀ c t, (∀ i : Fin n, Y.1 i ≤ c.1.1 i) →
      HasDerivAt (F₂ c)
        ((∑ c' ∈ predFinset c, jumpRate c' c * F₂ c' t) - (n : ℝ) * F₂ c t) t)
    (hinit : ∀ c, (∀ i : Fin n, Y.1 i ≤ c.1.1 i) → F₁ c 0 = F₂ c 0)
    (c : Config n N) (t : ℝ) : F₁ c t = F₂ c t := by
  let D : Config n N → ℝ → ℝ := fun c' s ↦ F₁ c' s - F₂ c' s
  have hD : D c t = 0 := masterODE_zero_of_homog Y D
    (fun c' s hlt ↦ by dsimp [D]; rw [hzero₁ c' s hlt, hzero₂ c' s hlt, sub_zero])
    (fun c' s hc' ↦ by
      convert (hode₁ c' s hc').sub (hode₂ c' s hc') using 1
      simp_rw [D, mul_sub, Finset.sum_sub_distrib]; ring)
    (fun c' hc' ↦ by dsimp [D]; rw [hinit c' hc', sub_self])
    c t
  exact sub_eq_zero.mp hD

/-- Uniqueness of solutions to the forward master ODE relative to `transitionProb (Y, ν)`. -/
theorem transitionProb_eq_of_masterODE {n N : ℕ} (Y : OrderedPos n) (ν : Word n N)
    (F : Config n N → ℝ → ℝ)
    (hzero : ∀ c t, (∃ i : Fin n, c.1.1 i < Y.1 i) → F c t = 0)
    (hode : ∀ c t, (∀ i : Fin n, Y.1 i ≤ c.1.1 i) →
      HasDerivAt (F c)
        ((∑ c' ∈ predFinset c, jumpRate c' c * F c' t) - (n : ℝ) * F c t) t)
    (hinit : ∀ c, (∀ i : Fin n, Y.1 i ≤ c.1.1 i) → F c 0 = transitionProb (Y, ν) c 0)
    (c : Config n N) (t : ℝ) :
    F c t = transitionProb (Y, ν) c t :=
  eq_of_masterODE Y F (transitionProb (Y, ν)) hzero
    (fun c s hlt ↦ transitionProb_eq_zero_of_lt (c₀ := (Y, ν)) (c₁ := c) hlt s)
    hode (fun c s _ ↦ hasDerivAt_transitionProb (Y, ν) c s) hinit c t

/-- Matrix uniqueness for the forward master ODE: any `Matrix (Word n N) (Word n N) ℂ`-valued
function `G` vanishing when some `X_i < Y_i`, satisfying the forward master ODE entrywise for
`Y_i ≤ X_i`, and matching the initial condition at `t = 0` equals `transitionMatrix (N := N) Y`.
-/
theorem transitionMatrix_eq_of_masterODE {n N : ℕ} (Y : OrderedPos n)
    (G : OrderedPos n → ℝ → Matrix (Word n N) (Word n N) ℂ)
    (hzero : ∀ X t, (∃ i : Fin n, X.1 i < Y.1 i) → G X t = 0)
    (hode : ∀ X t π ν, (∀ i : Fin n, Y.1 i ≤ X.1 i) →
      HasDerivAt (fun s ↦ G X s π ν)
        ((∑ c' ∈ predFinset (X, π),
            (jumpRate c' (X, π) : ℂ) * G c'.1 t c'.2 ν) -
          (n : ℂ) * G X t π ν) t)
    (hinit : ∀ X, (∀ i : Fin n, Y.1 i ≤ X.1 i) → G X 0 = if X = Y then 1 else 0)
    (X : OrderedPos n) (t : ℝ) :
    G X t = transitionMatrix (N := N) Y X t := by
  ext π ν
  let reF : Config n N → ℝ → ℝ := fun c s ↦ (G c.1 s c.2 ν).re
  let imF : Config n N → ℝ → ℝ := fun c s ↦ (G c.1 s c.2 ν).im
  have hre : reF (X, π) t = transitionProb (Y, ν) (X, π) t := by
    refine transitionProb_eq_of_masterODE Y ν reF
      (fun c s hlt ↦ by dsimp [reF]; rw [hzero c.1 s hlt]; simp)
      (fun c s hc ↦ ?_)
      (fun c hc ↦ by
        dsimp [reF]; rw [hinit c.1 hc, transitionProb_zero]
        by_cases hXY : c.1 = Y
        · by_cases hσν : c.2 = ν
          · have hceq : (Y, ν) = c := Prod.ext hXY.symm hσν.symm
            simp [hXY, hceq, Matrix.one_apply, hσν]
          · have hne : (Y, ν) ≠ c := fun h ↦ hσν (congrArg Prod.snd h).symm
            simp [hXY, hσν, hne]
        · have hne : (Y, ν) ≠ c := fun h ↦ hXY (congrArg Prod.fst h).symm
          simp [hXY, hne])
      (X, π) t
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hode c.1 s c.2 ν hc)
    convert hd using 1
    · ext x; simp [reF]
    · simp only [Complex.reCLM_apply, Complex.sub_re, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero]
      rfl
  have him : imF (X, π) t = 0 := by
    refine masterODE_zero_of_homog Y imF
      (fun c s hlt ↦ by dsimp [imF]; rw [hzero c.1 s hlt]; simp)
      (fun c s hc ↦ ?_)
      (fun c hc ↦ by
        dsimp [imF]; rw [hinit c.1 hc]
        split_ifs
        · simp only [Matrix.one_apply]; split_ifs <;> simp
        · simp)
      (X, π) t
    have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hode c.1 s c.2 ν hc)
    convert hd using 1
    · ext x; simp [imF]
    · simp only [Complex.imCLM_apply, Complex.sub_im, Complex.im_sum, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_im, Complex.natCast_re,
        zero_mul, add_zero]
      rfl
  exact Complex.ext hre him

end Papers.arxiv_2509_00830
