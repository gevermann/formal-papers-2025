module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Alcala, Yat Tin Chow, Mahesh Sunkula,
   "Stochastic Moving Anchor Algorithms and a Popov's Scheme with Moving Anchor",
   arXiv:2506.07290, https://arxiv.org/abs/2506.07290. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Step-Size, Lyapunov-Weight, and Anchor-Decay Analysis for EAG-V

This module formalizes the scalar step-size, Lyapunov-weight, and anchor-decay recurrence theory
used across the deterministic and stochastic moving-anchor extra-anchored gradient (EAG-V)
algorithms, using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_07290.eagvAlpha`, `Papers.arxiv_2506_07290.eagvB`,
  `Papers.arxiv_2506_07290.eagvGenAlpha`, `Papers.arxiv_2506_07290.eagvA`,
  `Papers.arxiv_2506_07290.stdBeta`: standard and general `β_k`-parameterized EAG-V step-size
  and Lyapunov weight sequences, together with their specialization identities at
  `β_k = 1 / (k + 2)`.
- `Papers.arxiv_2506_07290.eagvC`, `Papers.arxiv_2506_07290.eagvCInf`,
  `Papers.arxiv_2506_07290.eagvGamma`, `Papers.arxiv_2506_07290.stochEagvGamma`: anchor-decay
  weights `c_k`, positive infinite-product and exponential limit `c_∞`, and deterministic and
  `K_G`-scaled moving-anchor step sizes.
- `Papers.arxiv_2506_07290.eagvEta`, `Papers.arxiv_2506_07290.eagvAlphaInf`,
  `Papers.arxiv_2506_07290.normal_alpha_lemma`, `Papers.arxiv_2506_07290.funny_alpha_lemma`,
  `Papers.arxiv_2506_07290.one_sub_sq_mul_sq_sub_beta_pos`: strict monotonicity, quantitative
  positive lower bound, limit convergence, and positivity of `1 - α_k^2 R^2 - β_k`.
-/

@[expose] public section

noncomputable section

open scoped Topology BigOperators

namespace Papers.arxiv_2506_07290

/-! ### Step-size, Lyapunov weight, and anchor-decay sequences -/

/-- Standard EAG-V step-size sequence `α_k` defined by `α_0 = α₀` and
`α_{k+1} = α_k * (1 - 1 / ((k + 1) * (k + 3)) * (α_k^2 * R^2 / (1 - α_k^2 * R^2)))`. -/
def eagvAlpha (R α₀ : ℝ) : ℕ → ℝ
  | 0 => α₀
  | k + 1 =>
    eagvAlpha R α₀ k *
      (1 - 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3)) *
        ((eagvAlpha R α₀ k ^ 2 * R ^ 2) / (1 - eagvAlpha R α₀ k ^ 2 * R ^ 2)))

/-- Definitional unfolding of `eagvAlpha` at `0`. -/
@[simp, grind =]
theorem eagvAlpha_zero (R α₀ : ℝ) : eagvAlpha R α₀ 0 = α₀ := rfl

/-- Definitional recurrence for `eagvAlpha` at `k + 1`. -/
@[simp, grind =]
theorem eagvAlpha_succ (R α₀ : ℝ) (k : ℕ) :
    eagvAlpha R α₀ (k + 1) =
      eagvAlpha R α₀ k *
        (1 - 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3)) *
          ((eagvAlpha R α₀ k ^ 2 * R ^ 2) / (1 - eagvAlpha R α₀ k ^ 2 * R ^ 2))) := rfl

/-- Equivalent factored form of the EAG-V step-size update when `1 - α_k^2 * R^2 ≠ 0`. -/
theorem eagvAlpha_succ_alt (R α₀ : ℝ) (k : ℕ)
    (hden : 1 - eagvAlpha R α₀ k ^ 2 * R ^ 2 ≠ 0) :
    eagvAlpha R α₀ (k + 1) =
      (eagvAlpha R α₀ k / (1 - eagvAlpha R α₀ k ^ 2 * R ^ 2)) *
        (1 - (((k : ℝ) + 2) ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 3))) *
          eagvAlpha R α₀ k ^ 2 * R ^ 2) := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
  rw [eagvAlpha_succ]
  field_simp
  ring

/-- General `β_k`-parameterized Lyapunov inner-product weight sequence `B_k`, with `B_0 = 1` and
`B_{k+1} = B_k / (1 - β_k)`. -/
def eagvB (β : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => eagvB β k / (1 - β k)

/-- Initial value `eagvB β 0 = 1`. -/
@[simp, grind =]
theorem eagvB_zero (β : ℕ → ℝ) : eagvB β 0 = 1 := rfl

/-- Recurrence `eagvB β (k + 1) = eagvB β k / (1 - β k)`. -/
@[simp, grind =]
theorem eagvB_succ (β : ℕ → ℝ) (k : ℕ) : eagvB β (k + 1) = eagvB β k / (1 - β k) := rfl

/-- Positivity of `eagvB β k` when `β j < 1` for all `j`. -/
theorem eagvB_pos {β : ℕ → ℝ} (hβ : ∀ j, β j < 1) (k : ℕ) : 0 < eagvB β k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [eagvB_succ]
    exact div_pos ih (sub_pos.mpr (hβ k))

/-- General `β_k`-parameterized EAG-V step-size sequence `α_k` defined by `α_0 = α₀` and
`α_{k+1} = α_k * β_{k+1} * (1 - α_k^2 * R^2 - β_k^2) / (β_k * (1 - β_k) * (1 - α_k^2 * R^2))`. -/
def eagvGenAlpha (R α₀ : ℝ) (β : ℕ → ℝ) : ℕ → ℝ
  | 0 => α₀
  | k + 1 =>
    eagvGenAlpha R α₀ β k * β (k + 1) * (1 - eagvGenAlpha R α₀ β k ^ 2 * R ^ 2 - β k ^ 2) /
      (β k * (1 - β k) * (1 - eagvGenAlpha R α₀ β k ^ 2 * R ^ 2))

/-- Initial value `eagvGenAlpha R α₀ β 0 = α₀`. -/
@[simp, grind =]
theorem eagvGenAlpha_zero (R α₀ : ℝ) (β : ℕ → ℝ) : eagvGenAlpha R α₀ β 0 = α₀ := rfl

/-- Recurrence for `eagvGenAlpha` at `k + 1`. -/
@[simp, grind =]
theorem eagvGenAlpha_succ (R α₀ : ℝ) (β : ℕ → ℝ) (k : ℕ) :
    eagvGenAlpha R α₀ β (k + 1) =
      eagvGenAlpha R α₀ β k * β (k + 1) * (1 - eagvGenAlpha R α₀ β k ^ 2 * R ^ 2 - β k ^ 2) /
        (β k * (1 - β k) * (1 - eagvGenAlpha R α₀ β k ^ 2 * R ^ 2)) := rfl

/-- General `β_k`-parameterized Lyapunov squared-norm weight `A_k = (α_k / (2 * β_k)) * B_k`. -/
def eagvA (α β : ℕ → ℝ) (k : ℕ) : ℝ :=
  α k / (2 * β k) * eagvB β k

/-- Definitional unfolding of `eagvA`. -/
@[simp, grind =]
theorem eagvA_def (α β : ℕ → ℝ) (k : ℕ) :
    eagvA α β k = α k / (2 * β k) * eagvB β k := rfl

/-- Positivity of `eagvA α β k` when `0 < α k` and `β j ∈ (0, 1)` for all `j`. -/
theorem eagvA_pos {α β : ℕ → ℝ} {k : ℕ} (hα : 0 < α k) (hβ : ∀ j, β j ∈ Set.Ioo 0 1) :
    0 < eagvA α β k := by
  rw [eagvA_def]
  have hβk : 0 < β k := (hβ k).1
  exact mul_pos (div_pos hα (by positivity)) (eagvB_pos (fun j ↦ (hβ j).2) k)

/-- Standard Halpern-type anchoring parameter `β_k = 1 / (k + 2)`. -/
def stdBeta (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

/-- Definitional unfolding of `stdBeta`. -/
@[simp, grind =]
theorem stdBeta_def (k : ℕ) : stdBeta k = 1 / ((k : ℝ) + 2) := rfl

private lemma one_sub_stdBeta (k : ℕ) : 1 - stdBeta k = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [stdBeta_def]
  field_simp
  ring

/-- For every `k : ℕ`, `stdBeta k ∈ (0, 1)`. -/
theorem stdBeta_mem_Ioo (k : ℕ) : stdBeta k ∈ Set.Ioo 0 1 := by
  rw [stdBeta_def]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Positivity `0 < stdBeta k`. -/
theorem stdBeta_pos (k : ℕ) : 0 < stdBeta k := (stdBeta_mem_Ioo k).1

/-- Upper bound `stdBeta k ≤ 1 / 2`. -/
theorem stdBeta_le_half (k : ℕ) : stdBeta k ≤ 1 / 2 := by
  rw [stdBeta_def]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Under `stdBeta k = 1 / (k + 2)`, the weight sequence satisfies `eagvB stdBeta k = k + 1`. -/
@[simp, grind =]
theorem eagvB_stdBeta (k : ℕ) : eagvB stdBeta k = (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    rw [eagvB_succ, ih, one_sub_stdBeta]
    push_cast
    field_simp
    ring

/-- Under `stdBeta k = 1 / (k + 2)`, the Lyapunov weight satisfies
`eagvA α stdBeta k = α k * (k + 1) * (k + 2) / 2`. -/
@[grind =]
theorem eagvA_stdBeta (α : ℕ → ℝ) (k : ℕ) :
    eagvA α stdBeta k = α k * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 := by
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [eagvA_def, eagvB_stdBeta, stdBeta_def]
  field_simp

/-- When `1 - α_j^2 * R^2 ≠ 0` for all `j < k`, the general step-size recurrence at `stdBeta`
coincides with `eagvAlpha`. -/
theorem eagvGenAlpha_stdBeta_eq_eagvAlpha_of_ne_zero (R α₀ : ℝ) (k : ℕ)
    (hden : ∀ j < k, 1 - eagvAlpha R α₀ j ^ 2 * R ^ 2 ≠ 0) :
    eagvGenAlpha R α₀ stdBeta k = eagvAlpha R α₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ihk : eagvGenAlpha R α₀ stdBeta k = eagvAlpha R α₀ k :=
      ih fun j hj ↦ hden j (Nat.lt_succ_of_lt hj)
    have hden_k : 1 - eagvAlpha R α₀ k ^ 2 * R ^ 2 ≠ 0 := hden k (Nat.lt_succ_self k)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
    rw [eagvGenAlpha_succ, ihk, eagvAlpha_succ, one_sub_stdBeta, stdBeta_def, stdBeta_def]
    push_cast
    field_simp
    ring

/-- Anchor-decay weight sequence `c_k` defined by `c_0 = c₀` and `c_{k+1} = c_k / (1 + δ_k)`. -/
def eagvC (c₀ : ℝ) (δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => c₀
  | k + 1 => eagvC c₀ δ k / (1 + δ k)

/-- Initial value `eagvC c₀ δ 0 = c₀`. -/
@[simp, grind =]
theorem eagvC_zero (c₀ : ℝ) (δ : ℕ → ℝ) : eagvC c₀ δ 0 = c₀ := rfl

/-- Recurrence `eagvC c₀ δ (k + 1) = eagvC c₀ δ k / (1 + δ k)`. -/
@[simp, grind =]
theorem eagvC_succ (c₀ : ℝ) (δ : ℕ → ℝ) (k : ℕ) :
    eagvC c₀ δ (k + 1) = eagvC c₀ δ k / (1 + δ k) := rfl

/-- Closed-form product formula `eagvC c₀ δ k = c₀ / ∏ j ∈ Finset.range k, (1 + δ j)`. -/
theorem eagvC_eq_div_prod (c₀ : ℝ) (δ : ℕ → ℝ) (k : ℕ) :
    eagvC c₀ δ k = c₀ / ∏ j ∈ Finset.range k, (1 + δ j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [eagvC_succ, ih, Finset.prod_range_succ, div_div]

/-- Positivity of `eagvC c₀ δ k` when `0 < c₀` and `0 ≤ δ j` for all `j`. -/
theorem eagvC_pos {c₀ : ℝ} {δ : ℕ → ℝ} (hc₀ : 0 < c₀) (hδ : ∀ j, 0 ≤ δ j) (k : ℕ) :
    0 < eagvC c₀ δ k := by
  induction k with
  | zero => exact hc₀
  | succ k ih => rw [eagvC_succ]; exact div_pos ih (by linarith [hδ k])

/-- Nonnegativity of `eagvC c₀ δ k` when `0 ≤ c₀` and `0 ≤ δ j` for all `j`. -/
theorem eagvC_nonneg {c₀ : ℝ} {δ : ℕ → ℝ} (hc₀ : 0 ≤ c₀) (hδ : ∀ j, 0 ≤ δ j) (k : ℕ) :
    0 ≤ eagvC c₀ δ k := by
  induction k with
  | zero => exact hc₀
  | succ k ih => rw [eagvC_succ]; exact div_nonneg ih (by linarith [hδ k])

/-- Monotone decrease of `eagvC c₀ δ` when `0 ≤ c₀` and `0 ≤ δ k` for all `k`. -/
theorem eagvC_antitone {c₀ : ℝ} {δ : ℕ → ℝ} (hc₀ : 0 ≤ c₀) (hδ : ∀ k, 0 ≤ δ k) :
    Antitone (eagvC c₀ δ) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [eagvC_succ]
  exact div_le_self (eagvC_nonneg hc₀ hδ k) (by linarith [hδ k])

/-- Infimum `c_∞ = ⨅ k, eagvC c₀ δ k` of the anchor-decay sequence. -/
def eagvCInf (c₀ : ℝ) (δ : ℕ → ℝ) : ℝ :=
  ⨅ k, eagvC c₀ δ k

/-- Definitional unfolding of `eagvCInf`. -/
theorem eagvCInf_def (c₀ : ℝ) (δ : ℕ → ℝ) : eagvCInf c₀ δ = ⨅ k, eagvC c₀ δ k := rfl

/-- For `0 ≤ c₀` and `0 ≤ δ k`, `eagvCInf c₀ δ ≤ eagvC c₀ δ k` for every `k`. -/
theorem eagvCInf_le_eagvC {c₀ : ℝ} {δ : ℕ → ℝ} (hc₀ : 0 ≤ c₀) (hδ : ∀ k, 0 ≤ δ k) (k : ℕ) :
    eagvCInf c₀ δ ≤ eagvC c₀ δ k :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr (eagvC_nonneg hc₀ hδ)⟩ k

/-- For `0 ≤ c₀` and `0 ≤ δ k`, `eagvC c₀ δ` converges to `eagvCInf c₀ δ`. -/
theorem tendsto_eagvC {c₀ : ℝ} {δ : ℕ → ℝ} (hc₀ : 0 ≤ c₀) (hδ : ∀ k, 0 ≤ δ k) :
    Filter.Tendsto (eagvC c₀ δ) Filter.atTop (𝓝 (eagvCInf c₀ δ)) :=
  tendsto_atTop_ciInf (eagvC_antitone hc₀ hδ) ⟨0, Set.forall_mem_range.mpr (eagvC_nonneg hc₀ hδ)⟩

private lemma eagvC_eq_mul_exp_neg_sum (c₀ : ℝ) {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k) (k : ℕ) :
    eagvC c₀ δ k = c₀ * Real.exp (-∑ j ∈ Finset.range k, Real.log (1 + δ j)) := by
  have hprod :
      ∏ j ∈ Finset.range k, (1 + δ j) =
        Real.exp (∑ j ∈ Finset.range k, Real.log (1 + δ j)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦ (Real.exp_log (by linarith [hδ j])).symm
  rw [eagvC_eq_div_prod, hprod, Real.exp_neg, div_eq_mul_inv]

/-- Closed-form exponential limit `c_∞ = c₀ * exp(-∑' k, log(1 + δ_k))` when `0 ≤ c₀`,
`0 ≤ δ_k`, and `∑ log(1 + δ_k) < ∞`. -/
theorem eagvCInf_eq_mul_exp {c₀ : ℝ} {δ : ℕ → ℝ} (hc₀ : 0 ≤ c₀) (hδ : ∀ k, 0 ≤ δ k)
    (hsum : Summable fun k ↦ Real.log (1 + δ k)) :
    eagvCInf c₀ δ = c₀ * Real.exp (-∑' k, Real.log (1 + δ k)) := by
  have hexp_lim :
      Filter.Tendsto (fun k ↦ c₀ * Real.exp (-∑ j ∈ Finset.range k, Real.log (1 + δ j)))
        Filter.atTop (𝓝 (c₀ * Real.exp (-∑' k, Real.log (1 + δ k)))) :=
    tendsto_const_nhds.mul (Real.continuous_exp.tendsto _ |>.comp hsum.hasSum.tendsto_sum_nat.neg)
  have heq : (fun k ↦ c₀ * Real.exp (-∑ j ∈ Finset.range k, Real.log (1 + δ j))) = eagvC c₀ δ := by
    ext k; exact (eagvC_eq_mul_exp_neg_sum c₀ hδ k).symm
  rw [heq] at hexp_lim
  exact tendsto_nhds_unique (tendsto_eagvC hc₀ hδ) hexp_lim

/-- Positivity `0 < eagvCInf c₀ δ` when `0 < c₀`, `0 < δ_k`, and `∑ log(1 + δ_k) < ∞`. -/
theorem eagvCInf_pos {c₀ : ℝ} {δ : ℕ → ℝ} (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hsum : Summable fun k ↦ Real.log (1 + δ k)) :
    0 < eagvCInf c₀ δ := by
  rw [eagvCInf_eq_mul_exp hc₀.le (fun k ↦ (hδ k).le) hsum]
  exact mul_pos hc₀ (Real.exp_pos _)

/-- Infinite product `HasProd (fun k ↦ 1 / (1 + δ k)) (Real.exp (-∑' k, Real.log (1 + δ k)))` when
`0 ≤ δ k` and `∑ log(1 + δ k) < ∞`. -/
theorem hasProd_inv_one_add_of_summable_log {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hsum : Summable fun k ↦ Real.log (1 + δ k)) :
    HasProd (fun k ↦ 1 / (1 + δ k)) (Real.exp (-∑' k, Real.log (1 + δ k))) := by
  have hlog : (fun k ↦ Real.log (1 / (1 + δ k))) = fun k ↦ -Real.log (1 + δ k) := by
    ext k; rw [one_div, Real.log_inv]
  refine Real.hasProd_of_hasSum_log (fun k ↦ ?_) ?_
  · have hk := hδ k; positivity
  · rw [hlog]; exact hsum.hasSum.neg

/-- Infinite-product representation `c_∞ = c₀ * ∏' k, (1 / (1 + δ_k))` when `0 ≤ c₀`, `0 ≤ δ_k`,
and `∑ log(1 + δ_k) < ∞`. -/
theorem eagvCInf_eq_mul_tprod {c₀ : ℝ} {δ : ℕ → ℝ} (hc₀ : 0 ≤ c₀) (hδ : ∀ k, 0 ≤ δ k)
    (hsum : Summable fun k ↦ Real.log (1 + δ k)) :
    eagvCInf c₀ δ = c₀ * ∏' k, (1 / (1 + δ k)) := by
  rw [eagvCInf_eq_mul_exp hc₀ hδ hsum, (hasProd_inv_one_add_of_summable_log hδ hsum).tprod_eq]

/-- Converse summability of `log (1 + δ_k)` when `0 < c₀`, `0 ≤ δ_k`, and `0 < eagvCInf c₀ δ`. -/
theorem summable_log_one_add_of_eagvCInf_pos {c₀ : ℝ} {δ : ℕ → ℝ}
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 ≤ δ k) (hinf : 0 < eagvCInf c₀ δ) :
    Summable fun k ↦ Real.log (1 + δ k) := by
  refine summable_of_sum_range_le (c := Real.log (c₀ / eagvCInf c₀ δ))
    (fun k ↦ Real.log_nonneg (by linarith [hδ k])) fun m ↦ ?_
  have hle : eagvCInf c₀ δ ≤ c₀ / Real.exp (∑ j ∈ Finset.range m, Real.log (1 + δ j)) := by
    calc eagvCInf c₀ δ
        ≤ eagvC c₀ δ m := eagvCInf_le_eagvC hc₀.le hδ m
      _ = c₀ * Real.exp (-∑ j ∈ Finset.range m, Real.log (1 + δ j)) :=
          eagvC_eq_mul_exp_neg_sum c₀ hδ m
      _ = c₀ / Real.exp (∑ j ∈ Finset.range m, Real.log (1 + δ j)) := by
          rw [Real.exp_neg, div_eq_mul_inv]
  have hexp_le : Real.exp (∑ j ∈ Finset.range m, Real.log (1 + δ j)) ≤ c₀ / eagvCInf c₀ δ := by
    rw [le_div_iff₀ hinf, mul_comm]
    exact (le_div_iff₀ (Real.exp_pos _)).mp hle
  calc ∑ j ∈ Finset.range m, Real.log (1 + δ j)
      = Real.log (Real.exp (∑ j ∈ Finset.range m, Real.log (1 + δ j))) :=
        (Real.log_exp _).symm
    _ ≤ Real.log (c₀ / eagvCInf c₀ δ) := Real.log_le_log (Real.exp_pos _) hexp_le

/-- Deterministic moving-anchor step size `γ_{k+1} = B_{k+1} / (c_{k+1} * (1 + 1 / δ_k))`. -/
def eagvGamma (B c δ : ℕ → ℝ) (k : ℕ) : ℝ :=
  B (k + 1) / (c (k + 1) * (1 + 1 / δ k))

/-- Definitional unfolding of `eagvGamma`. -/
@[simp, grind =]
theorem eagvGamma_def (B c δ : ℕ → ℝ) (k : ℕ) :
    eagvGamma B c δ k = B (k + 1) / (c (k + 1) * (1 + 1 / δ k)) := rfl

/-- Stochastic `K_G`-scaled moving-anchor step size
`γ̃_{k+1} = B_{k+1} / (c_{k+1} * K_G * (1 + 1 / δ_k))`. -/
def stochEagvGamma (K_G : ℝ) (B c δ : ℕ → ℝ) (k : ℕ) : ℝ :=
  B (k + 1) / (c (k + 1) * K_G * (1 + 1 / δ k))

/-- Definitional unfolding of `stochEagvGamma`. -/
@[simp, grind =]
theorem stochEagvGamma_def (K_G : ℝ) (B c δ : ℕ → ℝ) (k : ℕ) :
    stochEagvGamma K_G B c δ k = B (k + 1) / (c (k + 1) * K_G * (1 + 1 / δ k)) := rfl

/-- At `K_G = 1`, `stochEagvGamma` reduces to the deterministic step size `eagvGamma`. -/
@[grind =]
theorem stochEagvGamma_one (B c δ : ℕ → ℝ) (k : ℕ) :
    stochEagvGamma 1 B c δ k = eagvGamma B c δ k := by
  simp [stochEagvGamma_def, eagvGamma_def]

/-! ### Step-size monotonicity and positive limit -/

/-- Initial step-size threshold `η = min (3 / (4 * R * √K_G)) (1 / (√2 * R))` for stochastic and
deterministic moving-anchor EAG-V. -/
def eagvEta (R K_G : ℝ) : ℝ :=
  min (3 / (4 * R * Real.sqrt K_G)) (1 / (Real.sqrt 2 * R))

/-- Definitional unfolding of `eagvEta`. -/
@[simp, grind =]
theorem eagvEta_def (R K_G : ℝ) :
    eagvEta R K_G = min (3 / (4 * R * Real.sqrt K_G)) (1 / (Real.sqrt 2 * R)) := rfl

/-- Positivity `0 < eagvEta R K_G` for `0 < R` and `0 < K_G`. -/
theorem eagvEta_pos {R K_G : ℝ} (hR : 0 < R) (hKG : 0 < K_G) : 0 < eagvEta R K_G := by
  rw [eagvEta_def, lt_min_iff]
  have hsqrt : 0 < Real.sqrt K_G := Real.sqrt_pos.mpr hKG
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨by positivity, by positivity⟩

/-- For `0 < R` and `1 ≤ K_G`, `eagvEta R K_G ≤ 3 / (4 * R)`. -/
theorem eagvEta_le_three_div_four_mul {R K_G : ℝ} (hR : 0 < R) (hKG : 1 ≤ K_G) :
    eagvEta R K_G ≤ 3 / (4 * R) := by
  have hsqrt : 1 ≤ Real.sqrt K_G := Real.one_le_sqrt.mpr hKG
  calc eagvEta R K_G
      ≤ 3 / (4 * R * Real.sqrt K_G) := min_le_left _ _
    _ ≤ 3 / (4 * R * 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hsqrt (by positivity))
    _ = 3 / (4 * R) := by ring

/-- At `K_G = 1` and `0 < R`, the threshold evaluates to `eagvEta R 1 = 1 / (√2 * R)`. -/
theorem eagvEta_one_eq {R : ℝ} (hR : 0 < R) :
    eagvEta R 1 = 1 / (Real.sqrt 2 * R) := by
  rw [eagvEta_def, Real.sqrt_one, mul_one, min_eq_right_iff]
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- At `K_G = 1` and `0 < R`, `eagvEta R 1 < 3 / (4 * R)`. -/
theorem eagvEta_one_lt_three_div_four {R : ℝ} (hR : 0 < R) :
    eagvEta R 1 < 3 / (4 * R) := by
  rw [eagvEta_one_eq hR]
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Limiting step size `α_∞ = ⨅ k, eagvAlpha R α₀ k`. -/
def eagvAlphaInf (R α₀ : ℝ) : ℝ :=
  ⨅ k, eagvAlpha R α₀ k

/-- Definitional unfolding of `eagvAlphaInf`. -/
theorem eagvAlphaInf_def (R α₀ : ℝ) : eagvAlphaInf R α₀ = ⨅ k, eagvAlpha R α₀ k := rfl

private lemma sum_inv_mul_add_one_add_three_eq (m : ℕ) :
    (∑ j ∈ Finset.range m, (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 3))) =
      (1 / 2) * (3 / 2 - 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
    rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring

private lemma sum_inv_mul_add_one_add_three_lt (m : ℕ) :
    (∑ j ∈ Finset.range m, (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 3))) < 3 / 4 := by
  rw [sum_inv_mul_add_one_add_three_eq]
  have h1 : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have h2 : 0 < 1 / ((m : ℝ) + 2) := by positivity
  linarith

private lemma eagvAlpha_step_setup {R α₀ : ℝ} (hR : 0 < R) (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) :
    0 < α₀ * R ∧ α₀ * R < 3 / 4 ∧ 0 < 1 - (α₀ * R) ^ 2 ∧
      0 < (1 - (3 / 4) * ((α₀ * R) ^ 2 / (1 - (α₀ * R) ^ 2))) * α₀ := by
  have hρ_pos : 0 < α₀ * R := mul_pos hα₀.1 hR
  have hρ_lt : α₀ * R < 3 / 4 := by
    calc α₀ * R < (3 / (4 * R)) * R := mul_lt_mul_of_pos_right hα₀.2 hR
      _ = 3 / 4 := by field_simp
  have hρ2_lt : (α₀ * R) ^ 2 < 9 / 16 := by nlinarith
  have h1_sub : 0 < 1 - (α₀ * R) ^ 2 := by linarith
  have hfrac_lt : (α₀ * R) ^ 2 / (1 - (α₀ * R) ^ 2) < 9 / 7 := by
    rw [div_lt_div_iff₀ h1_sub (by norm_num)]; linarith
  exact ⟨hρ_pos, hρ_lt, h1_sub, mul_pos (by linarith) hα₀.1⟩

private lemma eagvAlpha_bounds_of_lt_three_div_four_mul {R α₀ : ℝ} (hR : 0 < R)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) :
    ∀ k j, j ≤ k →
      (1 - (3 / 4) * ((α₀ * R) ^ 2 / (1 - (α₀ * R) ^ 2))) * α₀ < eagvAlpha R α₀ j ∧
        eagvAlpha R α₀ j ≤ α₀ := by
  set ρ := α₀ * R
  obtain ⟨hρ_pos, hρ_lt, h1_sub_ρ2, hlb_pos⟩ := eagvAlpha_step_setup hR hα₀
  set η₀ := (3 / 4) * (ρ ^ 2 / (1 - ρ ^ 2))
  have hη₀_pos : 0 < η₀ := by positivity
  intro k
  induction k with
  | zero =>
    intro j hj; obtain rfl := Nat.le_zero.mp hj
    simp only [eagvAlpha_zero, le_rfl, and_true]; nlinarith [hα₀.1]
  | succ k ih =>
    intro j hj
    rcases Nat.of_le_succ hj with hjk | rfl
    · exact ih j hjk
    · have hstep : ∀ i ≤ k,
          0 < eagvAlpha R α₀ i - eagvAlpha R α₀ (i + 1) ∧
            eagvAlpha R α₀ i - eagvAlpha R α₀ (i + 1) ≤
              α₀ * (ρ ^ 2 / (1 - ρ ^ 2)) * (1 / (((i : ℝ) + 1) * ((i : ℝ) + 3))) := by
        intro i hi
        obtain ⟨hi_lo, hi_hi⟩ := ih i hi
        have hαi_pos : 0 < eagvAlpha R α₀ i := lt_trans hlb_pos hi_lo
        have hαiR_le : eagvAlpha R α₀ i * R ≤ ρ := mul_le_mul_of_nonneg_right hi_hi hR.le
        have hsq_le : eagvAlpha R α₀ i ^ 2 * R ^ 2 ≤ ρ ^ 2 := by
          have h0 : 0 ≤ eagvAlpha R α₀ i * R := mul_nonneg hαi_pos.le hR.le
          nlinarith
        have hsq_pos : 0 < eagvAlpha R α₀ i ^ 2 * R ^ 2 := by positivity
        have hden_pos : 0 < 1 - eagvAlpha R α₀ i ^ 2 * R ^ 2 := by linarith [hρ_lt]
        have hfrac_le :
            (eagvAlpha R α₀ i ^ 2 * R ^ 2) / (1 - eagvAlpha R α₀ i ^ 2 * R ^ 2) ≤
              ρ ^ 2 / (1 - ρ ^ 2) := by
          rw [div_le_div_iff₀ hden_pos h1_sub_ρ2]; nlinarith
        have hdiff_eq :
            eagvAlpha R α₀ i - eagvAlpha R α₀ (i + 1) =
              eagvAlpha R α₀ i *
                ((eagvAlpha R α₀ i ^ 2 * R ^ 2) / (1 - eagvAlpha R α₀ i ^ 2 * R ^ 2)) *
                (1 / (((i : ℝ) + 1) * ((i : ℝ) + 3))) := by
          rw [eagvAlpha_succ]; ring
        rw [hdiff_eq]
        refine ⟨by positivity, mul_le_mul_of_nonneg_right ?_ (by positivity)⟩
        exact mul_le_mul hi_hi hfrac_le (by positivity) hα₀.1.le
      have htele :
          eagvAlpha R α₀ 0 - eagvAlpha R α₀ (k + 1) =
            ∑ i ∈ Finset.range (k + 1), (eagvAlpha R α₀ i - eagvAlpha R α₀ (i + 1)) := by
        simpa [sub_eq_neg_add, add_comm] using
          (Finset.sum_range_sub' (eagvAlpha R α₀) (k + 1)).symm
      have hsum_le :
          eagvAlpha R α₀ 0 - eagvAlpha R α₀ (k + 1) ≤
            (α₀ * (ρ ^ 2 / (1 - ρ ^ 2))) *
              ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 3)) := by
        rw [htele, Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi ↦ (hstep i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2
      have hsum_lt : eagvAlpha R α₀ 0 - eagvAlpha R α₀ (k + 1) < η₀ * α₀ := by
        calc eagvAlpha R α₀ 0 - eagvAlpha R α₀ (k + 1)
            ≤ (α₀ * (ρ ^ 2 / (1 - ρ ^ 2))) *
                ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 3)) := hsum_le
          _ < (α₀ * (ρ ^ 2 / (1 - ρ ^ 2))) * (3 / 4) :=
              mul_lt_mul_of_pos_left (sum_inv_mul_add_one_add_three_lt (k + 1))
                (mul_pos hα₀.1 (div_pos (sq_pos_of_pos hρ_pos) h1_sub_ρ2))
          _ = η₀ * α₀ := by dsimp only [η₀]; ring
      have hk_diff_pos : 0 < eagvAlpha R α₀ k - eagvAlpha R α₀ (k + 1) := (hstep k le_rfl).1
      have hk_hi : eagvAlpha R α₀ k ≤ α₀ := (ih k le_rfl).2
      rw [eagvAlpha_zero] at hsum_lt
      exact ⟨by linarith, by linarith⟩

/-- **Step-size monotonicity and positive limit (`normal_alpha_lemma`)**: for `0 < R` and
`α₀ ∈ (0, 3 / (4 * R))`, the sequence `eagvAlpha R α₀` strictly decreases to a strictly positive
limit `eagvAlphaInf R α₀` bounded below by
`(1 - (3 / 4) * ((α₀ * R) ^ 2 / (1 - (α₀ * R) ^ 2))) * α₀`. -/
theorem normal_alpha_lemma {R α₀ : ℝ} (hR : 0 < R) (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) :
    StrictAnti (eagvAlpha R α₀) ∧
      (1 - (3 / 4) * ((α₀ * R) ^ 2 / (1 - (α₀ * R) ^ 2))) * α₀ ≤ eagvAlphaInf R α₀ ∧
      0 < eagvAlphaInf R α₀ ∧
      Filter.Tendsto (eagvAlpha R α₀) Filter.atTop (𝓝 (eagvAlphaInf R α₀)) := by
  have hbounds := fun k ↦ eagvAlpha_bounds_of_lt_three_div_four_mul hR hα₀ k k le_rfl
  obtain ⟨_, hρ_lt, _, hlb_pos⟩ := eagvAlpha_step_setup hR hα₀
  set lb := (1 - (3 / 4) * ((α₀ * R) ^ 2 / (1 - (α₀ * R) ^ 2))) * α₀
  have hstrict : StrictAnti (eagvAlpha R α₀) := by
    refine strictAnti_nat_of_succ_lt fun k ↦ ?_
    obtain ⟨hk_lo, hk_hi⟩ := hbounds k
    have hαk_pos : 0 < eagvAlpha R α₀ k := lt_trans hlb_pos hk_lo
    have hαkR_lt : eagvAlpha R α₀ k * R < 3 / 4 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk_hi hR.le) hρ_lt
    have hsq_lt : eagvAlpha R α₀ k ^ 2 * R ^ 2 < 9 / 16 := by
      have h0 : 0 ≤ eagvAlpha R α₀ k * R := mul_nonneg hαk_pos.le hR.le; nlinarith
    have hden_pos : 0 < 1 - eagvAlpha R α₀ k ^ 2 * R ^ 2 := by linarith
    have hdiff_pos :
        0 < eagvAlpha R α₀ k *
            ((eagvAlpha R α₀ k ^ 2 * R ^ 2) / (1 - eagvAlpha R α₀ k ^ 2 * R ^ 2)) *
            (1 / (((k : ℝ) + 1) * ((k : ℝ) + 3))) := by positivity
    rw [eagvAlpha_succ]; linarith
  have hbdd : BddBelow (Set.range (eagvAlpha R α₀)) :=
    ⟨lb, Set.forall_mem_range.mpr fun k ↦ (hbounds k).1.le⟩
  have hle_inf : lb ≤ eagvAlphaInf R α₀ := le_ciInf fun k ↦ (hbounds k).1.le
  exact ⟨hstrict, hle_inf, lt_of_lt_of_le hlb_pos hle_inf,
    tendsto_atTop_ciInf hstrict.antitone hbdd⟩

/-- For `0 < R` and `α₀ ∈ (0, 3 / (4 * R))`, every iterate satisfies
`eagvAlphaInf R α₀ ≤ eagvAlpha R α₀ k` and `eagvAlpha R α₀ k ≤ α₀`. -/
theorem eagvAlpha_mem_Icc {R α₀ : ℝ} (hR : 0 < R) (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (k : ℕ) :
    eagvAlpha R α₀ k ∈ Set.Icc (eagvAlphaInf R α₀) α₀ := by
  have hb := fun j ↦ eagvAlpha_bounds_of_lt_three_div_four_mul hR hα₀ j j le_rfl
  exact ⟨ciInf_le ⟨_, Set.forall_mem_range.mpr fun j ↦ (hb j).1.le⟩ k, (hb k).2⟩

/-- For `0 < R` and `α₀ ∈ (0, 3 / (4 * R))`, every iterate satisfies
`eagvAlpha R α₀ k ∈ (0, 1 / R)`. -/
theorem eagvAlpha_mem_Ioo_inv {R α₀ : ℝ} (hR : 0 < R) (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R)))
    (k : ℕ) : eagvAlpha R α₀ k ∈ Set.Ioo 0 (1 / R) := by
  obtain ⟨_, _, hinf_pos, _⟩ := normal_alpha_lemma hR hα₀
  obtain ⟨hlo, hhi⟩ := eagvAlpha_mem_Icc hR hα₀ k
  refine ⟨lt_of_lt_of_le hinf_pos hlo, ?_⟩
  calc eagvAlpha R α₀ k ≤ α₀ := hhi
    _ < 3 / (4 * R) := hα₀.2
    _ < 1 / R := by rw [div_lt_div_iff₀ (by positivity) hR]; linarith

/-- Under `0 < R` and `α₀ ∈ (0, 3 / (4 * R))`, `eagvGenAlpha R α₀ stdBeta` agrees identically with
`eagvAlpha R α₀`. -/
theorem eagvGenAlpha_stdBeta_eq_eagvAlpha {R α₀ : ℝ} (hR : 0 < R)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (k : ℕ) :
    eagvGenAlpha R α₀ stdBeta k = eagvAlpha R α₀ k := by
  refine eagvGenAlpha_stdBeta_eq_eagvAlpha_of_ne_zero R α₀ k fun j _ ↦ ?_
  obtain ⟨hj_pos, hj_lt⟩ := eagvAlpha_mem_Ioo_inv hR hα₀ j
  have hmul : eagvAlpha R α₀ j * R < 1 := (lt_div_iff₀ hR).mp hj_lt
  have h0 : 0 ≤ eagvAlpha R α₀ j * R := mul_nonneg hj_pos.le hR.le
  nlinarith

/-- For a general anchoring sequence `β : ℕ → ℝ` bounded above by `βHat < 1`, if `0 < R`,
`α₀ ∈ (0, √(1 - βHat) / R)`, and `0 ≤ α k ≤ α₀`, then `0 < 1 - α k ^ 2 * R ^ 2 - β k`. -/
theorem one_sub_sq_mul_sq_sub_beta_pos {R α₀ βHat : ℝ} {α β : ℕ → ℝ}
    (hR : 0 < R) (hβHat : βHat < 1) (hβ : ∀ k, β k ≤ βHat)
    (hα₀ : α₀ ∈ Set.Ioo 0 (Real.sqrt (1 - βHat) / R)) (k : ℕ)
    (hα_nonneg : 0 ≤ α k) (hα_le : α k ≤ α₀) :
    0 < 1 - α k ^ 2 * R ^ 2 - β k := by
  have h1_sub : 0 < 1 - βHat := sub_pos.mpr hβHat
  have hsqrt_pos : 0 < Real.sqrt (1 - βHat) := Real.sqrt_pos.mpr h1_sub
  have hprod_lt : α k * R < Real.sqrt (1 - βHat) := by
    calc α k * R ≤ α₀ * R := mul_le_mul_of_nonneg_right hα_le hR.le
      _ < (Real.sqrt (1 - βHat) / R) * R := mul_lt_mul_of_pos_right hα₀.2 hR
      _ = Real.sqrt (1 - βHat) := by field_simp
  have hprod_nonneg : 0 ≤ α k * R := mul_nonneg hα_nonneg hR.le
  have hsq_lt : α k ^ 2 * R ^ 2 < 1 - βHat := by
    have hsq : (α k * R) ^ 2 < Real.sqrt (1 - βHat) ^ 2 := by nlinarith
    rwa [mul_pow, Real.sq_sqrt h1_sub.le] at hsq
  linarith [hβ k]

/-- **Stochastic step-size lemma (`funny_alpha_lemma`)**: for `0 < R`, `1 ≤ K_G`, and
`α₀ ∈ (0, eagvEta R K_G)`, the step-size sequence `eagvAlpha R α₀` strictly decreases to
`eagvAlphaInf R α₀ > 0`, satisfies the quantitative lower bound
`(1 - (3 / 4) * ((α₀ * R) ^ 2 / (1 - (α₀ * R) ^ 2))) * α₀ ≤ eagvAlphaInf R α₀`, and guarantees
`eagvAlpha R α₀ k ^ 2 * R ^ 2 * K_G < 9 / 16` and
`0 < 1 - eagvAlpha R α₀ k ^ 2 * R ^ 2 - stdBeta k` for every `k : ℕ`. -/
theorem funny_alpha_lemma {R α₀ K_G : ℝ} (hR : 0 < R) (hKG : 1 ≤ K_G)
    (hα₀ : α₀ ∈ Set.Ioo 0 (eagvEta R K_G)) :
    StrictAnti (eagvAlpha R α₀) ∧
      (1 - (3 / 4) * ((α₀ * R) ^ 2 / (1 - (α₀ * R) ^ 2))) * α₀ ≤ eagvAlphaInf R α₀ ∧
      0 < eagvAlphaInf R α₀ ∧
      Filter.Tendsto (eagvAlpha R α₀) Filter.atTop (𝓝 (eagvAlphaInf R α₀)) ∧
      (∀ k, eagvAlpha R α₀ k ^ 2 * R ^ 2 * K_G < 9 / 16) ∧
      (∀ k, 0 < 1 - eagvAlpha R α₀ k ^ 2 * R ^ 2 - stdBeta k) := by
  have hα₀_wide : α₀ ∈ Set.Ioo 0 (3 / (4 * R)) :=
    ⟨hα₀.1, lt_of_lt_of_le hα₀.2 (eagvEta_le_three_div_four_mul hR hKG)⟩
  obtain ⟨hstrict, hlb, hpos, htend⟩ := normal_alpha_lemma hR hα₀_wide
  refine ⟨hstrict, hlb, hpos, htend, fun k ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨hk_lo, hk_hi⟩ := eagvAlpha_mem_Icc hR hα₀_wide k
    have hk_pos : 0 < eagvAlpha R α₀ k := lt_of_lt_of_le hpos hk_lo
    have hsqrt_pos : 0 < Real.sqrt K_G := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos hKG)
    have hlt1 : α₀ < 3 / (4 * R * Real.sqrt K_G) := lt_of_lt_of_le hα₀.2 (min_le_left _ _)
    have hprod_lt : eagvAlpha R α₀ k * R * Real.sqrt K_G < 3 / 4 := by
      calc eagvAlpha R α₀ k * R * Real.sqrt K_G
          ≤ α₀ * R * Real.sqrt K_G :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_hi hR.le) hsqrt_pos.le
        _ < (3 / (4 * R * Real.sqrt K_G)) * R * Real.sqrt K_G :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt1 hR) hsqrt_pos
        _ = 3 / 4 := by field_simp
    have hsq_eq :
        (eagvAlpha R α₀ k * R * Real.sqrt K_G) ^ 2 = eagvAlpha R α₀ k ^ 2 * R ^ 2 * K_G := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_trans zero_le_one hKG)]
    have hprod_nonneg : 0 ≤ eagvAlpha R α₀ k * R * Real.sqrt K_G := by positivity
    nlinarith
  · obtain ⟨hk_lo, hk_hi⟩ := eagvAlpha_mem_Icc hR hα₀_wide k
    have hlt2 : α₀ < Real.sqrt (1 - (1 / 2 : ℝ)) / R := by
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hR0 : R ≠ 0 := hR.ne'
      have heq : 1 / (Real.sqrt 2 * R) = Real.sqrt (1 - (1 / 2 : ℝ)) / R := by
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]
        field_simp
      rw [← heq]
      exact lt_of_lt_of_le hα₀.2 (min_le_right _ _)
    exact one_sub_sq_mul_sq_sub_beta_pos hR (by norm_num) stdBeta_le_half
      ⟨hα₀.1, hlt2⟩ k (lt_of_lt_of_le hpos hk_lo).le hk_hi

end Papers.arxiv_2506_07290
