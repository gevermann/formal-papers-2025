module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosto V. Mitov, Nikolay M. Yanev, "On a
   class of critical Markov branching processes with non-homogeneous Poisson immigration",
   arXiv:2501.02277, https://arxiv.org/abs/2501.02277v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02277.BranchingCore
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Markov Branching Marginal Transition Laws via Picard Iteration

This module constructs the canonical single-particle transition probability measures
`markovBranchingLaw μ ν_ξ t` on $\mathbb{N}$ ($t \ge 0$) solving the Kolmogorov backward
equation of Kosto V. Mitov and Nikolay M. Yanev, *On a class of critical
Markov branching processes with non-homogeneous Poisson immigration* (`arXiv:2501.02277`,
Section 2):

- `convSeq`, `branchStepSeq`, `picardSeq`, `branchingLimitPMF`: explicit $L^1$-convergent Picard
  iteration for the nonlinear renewal-type integral form of the Kolmogorov backward equation.
- `markovBranchingLaw`: the resulting probability measure on $\mathbb{N}$
  (`isProbabilityMeasure_markovBranchingLaw`) whose probability generating function equals
  `branchingPgf μ ν_ξ t s` for all $t \ge 0$ and $s \in [0, 1]$ (`pgf_markovBranchingLaw`).
- `measurable_markovBranchingLaw_Iic`: measurability of cumulative distribution values
  $t \mapsto (\text{markovBranchingLaw}\,\mu\,\nu_\xi\,t\,[0, n]).\text{toReal}$ for all $n$.

## Main declarations

- `Papers.arxiv_2501_02277.markovBranchingLaw`: canonical branching marginal measure at lag $t$.
- `Papers.arxiv_2501_02277.isProbabilityMeasure_markovBranchingLaw`: probability normalization.
- `Papers.arxiv_2501_02277.pgf_markovBranchingLaw`: p.g.f. identification with `branchingPgf`.
- `Papers.arxiv_2501_02277.measurable_markovBranchingLaw_Iic`: measurability in time $t$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02277`, Section 2): existence of a genuine
$\mathbb{N}$-valued branching particle distribution
with p.g.f. $F(t; s)$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2501_02277

/-! ### 1. Discrete Convolutions and Branching Picard Sequence -/

/-- The $m$-fold discrete convolution of a sequence $p : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def convSeq (p : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | m + 1, k => ∑ i ∈ Finset.range (k + 1), convSeq p m i * p (k - i)

private lemma convSeq_nonneg {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) :
    ∀ m k, 0 ≤ convSeq p m k
  | 0, _ => by dsimp only [convSeq]; split_ifs <;> norm_num
  | m + 1, k => Finset.sum_nonneg fun i _ ↦ mul_nonneg (convSeq_nonneg hp m i) (hp (k - i))

private lemma summable_mul_pow {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k) (ha1 : Summable a)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Summable fun k ↦ a k * s ^ k :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (ha0 k) (pow_nonneg hs0 k))
    (fun k ↦ mul_le_of_le_one_right (ha0 k) (pow_le_one₀ hs0 hs1)) ha1

private lemma hasSum_single_ite (f : ℕ → ℝ) (i : ℕ) :
    HasSum (fun k : ℕ ↦ (if k = i then (1 : ℝ) else 0) * f k) (f i) := by
  have h : HasSum (fun k : ℕ ↦ (if k = i then (1 : ℝ) else 0) * f k)
      ((if i = i then (1 : ℝ) else 0) * f i) := hasSum_single i fun k hk ↦ by simp [hk]
  simpa using h

private lemma hasSum_sum_range_mul {a b : ℕ → ℝ} (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ j, 0 ≤ b j)
    (ha : Summable a) (hb : Summable b) :
    HasSum (fun k ↦ ∑ i ∈ Finset.range (k + 1), a i * b (k - i)) ((∑' i, a i) * (∑' j, b j)) := by
  have hprod := ha.mul_of_nonneg hb ha0 hb0
  have hhs := (summable_sum_mul_range_of_summable_mul (f := a) (g := b) hprod).hasSum
  rwa [(ha.tsum_mul_tsum_eq_tsum_sum_range (f := a) (g := b) hb hprod).symm] at hhs

private lemma hasSum_convSeq_pow {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (m : ℕ) :
    HasSum (fun k ↦ convSeq p m k * s ^ k) ((∑' k, p k * s ^ k) ^ m) := by
  induction m with
  | zero => simpa [convSeq] using hasSum_single_ite (fun k ↦ s ^ k) 0
  | succ m hih =>
    have h_eq (k : ℕ) :
        (∑ i ∈ Finset.range (k + 1), (convSeq p m i * s ^ i) * (p (k - i) * s ^ (k - i))) =
          convSeq p (m + 1) k * s ^ k := by
      rw [convSeq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc (convSeq p m i * s ^ i) * (p (k - i) * s ^ (k - i))
          = (convSeq p m i * p (k - i)) * (s ^ i * s ^ (k - i)) := by ring
        _ = (convSeq p m i * p (k - i)) * s ^ k := by rw [← pow_add, Nat.add_sub_cancel' hik]
    have h := (hasSum_sum_range_mul (fun k ↦ mul_nonneg (convSeq_nonneg hp0 m k) (pow_nonneg hs0 k))
      (fun k ↦ mul_nonneg (hp0 k) (pow_nonneg hs0 k)) hih.summable
      (summable_mul_pow hp0 hp1.summable hs0 hs1)).congr_fun fun k ↦ (h_eq k).symm
    rwa [hih.tsum_eq, ← pow_succ] at h

private lemma convSeq_le_one {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) (m k : ℕ) :
    convSeq p m k ≤ 1 := by
  have hs := hasSum_convSeq_pow hp0 hp1 zero_le_one le_rfl m
  simp only [one_pow, mul_one, hp1.tsum_eq] at hs
  exact (hs.summable.le_tsum k fun j _ ↦ convSeq_nonneg hp0 m j).trans_eq hs.tsum_eq

/-- One branching composition step $\sum_m \nu(\{m\})\, (p^{*m})_k$ corresponding to
$f(\text{pgf}(p))$. -/
noncomputable def branchStepSeq (ν : Measure ℕ) (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, ν.real {m} * convSeq p m k

private lemma hasSum_measureReal_one (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    HasSum (fun m : ℕ ↦ ν.real {m}) 1 := by
  simpa using TauCeti.Probability.hasSum_pgf ν (by norm_num : |(1 : ℝ)| ≤ 1)

private lemma branchStepSeq_nonneg (ν : Measure ℕ) {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (k : ℕ) :
    0 ≤ branchStepSeq ν p k :=
  tsum_nonneg fun m ↦ mul_nonneg measureReal_nonneg (convSeq_nonneg hp0 m k)

private lemma branchStepSeq_le_one (ν : Measure ℕ) [IsProbabilityMeasure ν] {p : ℕ → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) (k : ℕ) : branchStepSeq ν p k ≤ 1 := by
  have hν := hasSum_measureReal_one ν
  have hsum : Summable (fun m : ℕ ↦ ν.real {m} * convSeq p m k) :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg measureReal_nonneg (convSeq_nonneg hp0 m k))
      (fun m ↦ mul_le_of_le_one_right measureReal_nonneg (convSeq_le_one hp0 hp1 m k)) hν.summable
  exact (hsum.tsum_le_tsum (fun m ↦ mul_le_of_le_one_right measureReal_nonneg
    (convSeq_le_one hp0 hp1 m k)) hν.summable).trans_eq hν.tsum_eq

private lemma hasSum_branchStepSeq_pow (ν : Measure ℕ) [IsProbabilityMeasure ν] {p : ℕ → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    HasSum (fun k ↦ branchStepSeq ν p k * s ^ k)
      (TauCeti.Probability.pgf id ν (∑' k, p k * s ^ k)) := by
  let S := ∑' k, p k * s ^ k
  have hS0 : 0 ≤ S := tsum_nonneg fun k ↦ mul_nonneg (hp0 k) (pow_nonneg hs0 k)
  have hS1 : S ≤ 1 := ((summable_mul_pow hp0 hp1.summable hs0 hs1).tsum_le_tsum
    (fun k ↦ mul_le_of_le_one_right (hp0 k) (pow_le_one₀ hs0 hs1))
    hp1.summable).trans_eq hp1.tsum_eq
  have hνS := TauCeti.Probability.hasSum_pgf ν (abs_le.mpr ⟨by linarith, hS1⟩)
  let f : ℕ → ℕ → ℝ := fun m k ↦ ν.real {m} * (convSeq p m k * s ^ k)
  have hf_nn : ∀ m k, 0 ≤ f m k := fun m k ↦
    mul_nonneg measureReal_nonneg (mul_nonneg (convSeq_nonneg hp0 m k) (pow_nonneg hs0 k))
  have hf_row (m : ℕ) : HasSum (f m) (ν.real {m} * S ^ m) :=
    (hasSum_convSeq_pow hp0 hp1 hs0 hs1 m).mul_left (ν.real {m})
  have hf_col (k : ℕ) : HasSum (fun m ↦ f m k) (branchStepSeq ν p k * s ^ k) := by
    have hsum : Summable (fun m : ℕ ↦ ν.real {m} * convSeq p m k) :=
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg measureReal_nonneg (convSeq_nonneg hp0 m k))
        (fun m ↦ mul_le_of_le_one_right measureReal_nonneg (convSeq_le_one hp0 hp1 m k))
        (hasSum_measureReal_one ν).summable
    dsimp only [branchStepSeq]
    convert hsum.hasSum.mul_right (s ^ k) using 1; ext m; dsimp only [f]; ring
  have h_fin_le (F : Finset ℕ) :
      ∑ k ∈ F, branchStepSeq ν p k * s ^ k ≤ TauCeti.Probability.pgf id ν S := by
    have hsum_F := hasSum_sum (s := F) fun k _ ↦ hf_col k
    rw [← hsum_F.tsum_eq, ← hνS.tsum_eq]
    refine hsum_F.summable.tsum_le_tsum (fun m ↦ ?_) hνS.summable
    rw [← (hf_row m).tsum_eq]; exact (hf_row m).summable.sum_le_tsum F fun k _ ↦ hf_nn m k
  have hsumm_col := summable_of_sum_le
    (fun k ↦ mul_nonneg (branchStepSeq_nonneg ν hp0 k) (pow_nonneg hs0 k)) h_fin_le
  have h_ge : TauCeti.Probability.pgf id ν S ≤ ∑' k, branchStepSeq ν p k * s ^ k := by
    rw [← hνS.tsum_eq]
    refine hνS.summable.tsum_le_of_sum_le fun M ↦ ?_
    have hsum_M := hasSum_sum (s := M) fun m _ ↦ hf_row m
    rw [← hsum_M.tsum_eq]
    refine hsum_M.summable.tsum_le_tsum (fun k ↦ ?_) hsumm_col
    rw [← (hf_col k).tsum_eq]; exact (hf_col k).summable.sum_le_tsum M fun m _ ↦ hf_nn m k
  have hhs := hsumm_col.hasSum
  rwa [le_antisymm (hsumm_col.tsum_le_of_sum_le h_fin_le) h_ge] at hhs

/-- The Picard iteration sequence solving the integral form of `\label{kolmo0}` on $\mathbb{N}$. -/
noncomputable def picardSeq (μ : ℝ) (ν_ξ : Measure ℕ) : ℕ → ℝ → ℕ → ℝ
  | 0, _, k => if k = 1 then 1 else 0
  | n + 1, t, k =>
      Real.exp (-μ * max 0 t) * (if k = 1 then 1 else 0) +
        ∫ u in (0 : ℝ)..max 0 t, μ * Real.exp (-μ * u) *
          branchStepSeq ν_ξ (picardSeq μ ν_ξ n (max 0 t - u)) k

private lemma integral_mul_exp_eq (μ a b : ℝ) :
    ∫ v in a..b, μ * Real.exp (μ * v) = Real.exp (μ * b) - Real.exp (μ * a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ ↦ by simpa [mul_comm] using ((hasDerivAt_id v).const_mul μ).exp)
    ((by fun_prop : Continuous fun v ↦ μ * Real.exp (μ * v)).intervalIntegrable a b)

private lemma picardSeq_eq_exp_mul (μ : ℝ) (ν_ξ : Measure ℕ) (n : ℕ) (t : ℝ) (k : ℕ) :
    picardSeq μ ν_ξ (n + 1) t k =
      Real.exp (-μ * max 0 t) * ((if k = 1 then 1 else 0) +
        ∫ v in (0 : ℝ)..max 0 t, μ * Real.exp (μ * v) *
          branchStepSeq ν_ξ (picardSeq μ ν_ξ n v) k) := by
  rw [picardSeq]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun v ↦ μ * Real.exp (-μ * (max 0 t - v)) * branchStepSeq ν_ξ (picardSeq μ ν_ξ n v) k)
    (max 0 t) (a := 0) (b := max 0 t)
  simp only [sub_sub_cancel, sub_zero, sub_self] at hsub
  rw [hsub, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun v _ ↦ ?_
  have hexp : Real.exp (-μ * (max 0 t - v)) = Real.exp (-μ * max 0 t) * Real.exp (μ * v) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma measurable_convSeq {p : ℝ → ℕ → ℝ} (hp : ∀ k : ℕ, Measurable (fun τ ↦ p τ k)) :
    ∀ m k : ℕ, Measurable (fun τ ↦ convSeq (p τ) m k)
  | 0, _ => measurable_const
  | m + 1, k => Finset.measurable_sum _ fun i _ ↦ (measurable_convSeq hp m i).mul (hp (k - i))

private lemma measurable_branchStepSeq (ν : Measure ℕ) {p : ℝ → ℕ → ℝ}
    (hp : ∀ k : ℕ, Measurable (fun τ ↦ p τ k)) (k : ℕ) :
    Measurable (fun τ ↦ branchStepSeq ν (p τ) k) :=
  Measurable.tsum fun m ↦ measurable_const.mul (measurable_convSeq hp m k)

private lemma intervalIntegrable_of_measurable_bdd {f : ℝ → ℝ} (hf : Measurable f)
    (hbdd : ∀ a b, a ≤ b → ∃ C ≥ (0 : ℝ), ∀ x ∈ Ioc a b, ‖f x‖ ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  have h1 {x y : ℝ} (hxy : x ≤ y) : IntegrableOn f (Ioc x y) volume := by
    obtain ⟨C, _, hC⟩ := hbdd x y hxy
    exact IntegrableOn.of_bound measure_Ioc_lt_top hf.aestronglyMeasurable C
      (ae_restrict_of_forall_mem measurableSet_Ioc hC)
  by_cases hab : a ≤ b
  · exact ⟨h1 hab, by simp [Ioc_eq_empty_of_le hab]⟩
  · exact ⟨by simp [Ioc_eq_empty_of_le (le_of_not_ge hab)], h1 (le_of_not_ge hab)⟩

private lemma intervalIntegrable_exp_branchStepSeq {μ : ℝ} (hμ : 0 < μ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {p : ℝ → ℕ → ℝ} (hp0 : ∀ t k, 0 ≤ p t k)
    (hp1 : ∀ t, HasSum (p t) 1) (hpm : ∀ k, Measurable fun t ↦ p t k) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun w ↦ μ * Real.exp (μ * w) * branchStepSeq ν (p w) k) volume a b :=
  intervalIntegrable_of_measurable_bdd
    ((by fun_prop : Measurable fun w ↦ μ * Real.exp (μ * w)).mul
      (measurable_branchStepSeq ν hpm k))
    (fun _ y _ ↦ ⟨μ * Real.exp (μ * y), by positivity, fun w hw ↦ by
      simp only [Pi.mul_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (branchStepSeq_nonneg ν (hp0 w) k))]
      exact (mul_le_of_le_one_right (by positivity)
        (branchStepSeq_le_one ν (hp0 w) (hp1 w) k)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hw.2 hμ.le)) hμ.le)⟩) a b

private lemma hasSum_integral_Ioc_of_nonneg {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg_int : ∀ k, Integrable (g k) (volume.restrict (Ioc a b)))
    (hg_nn : ∀ k, ∀ v ∈ Ioc a b, 0 ≤ g k v)
    (h_sum : ∀ v ∈ Ioc a b, Summable (fun k ↦ g k v))
    (hf_int : Integrable f (volume.restrict (Ioc a b)))
    (h_ae : (fun v ↦ ∑' k, g k v) =ᵐ[volume.restrict (Ioc a b)] f) :
    HasSum (fun k ↦ ∫ v in a..b, g k v) (∫ v in a..b, f v) := by
  have h_rhs : ∫ v in Ioc a b, ∑' k, g k v = ∫ v in Ioc a b, f v := integral_congr_ae h_ae
  have h_fin_le (F : Finset ℕ) : ∑ k ∈ F, ∫ v in Ioc a b, ‖g k v‖ ≤ ∫ v in Ioc a b, f v := by
    have hint_F (S : Finset ℕ) :
        Integrable (fun v ↦ ∑ k ∈ S, ‖g k v‖) (volume.restrict (Ioc a b)) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert c s hc ih =>
          exact ((hg_int c).norm.add ih).congr (Filter.Eventually.of_forall fun v ↦
            by dsimp only [Pi.add_apply]; rw [Finset.sum_insert hc])
    have hsum_int : ∑ k ∈ F, ∫ v in Ioc a b, ‖g k v‖ = ∫ v in Ioc a b, ∑ k ∈ F, ‖g k v‖ := by
      induction F using Finset.induction_on with
      | empty => simp
      | insert c s hc ih =>
          rw [Finset.sum_insert hc, ih, ← integral_add (hg_int c).norm (hint_F s)]
          congr 1; ext v; rw [Finset.sum_insert hc]
    rw [hsum_int, ← h_rhs]
    refine integral_mono_ae (hint_F F) (hf_int.congr h_ae.symm)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_)
    dsimp only
    rw [Finset.sum_congr rfl fun k _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn k v hv)]]
    exact (h_sum v hv).sum_le_tsum F fun k _ ↦ hg_nn k v hv
  have h_ser := hasSum_integral_of_summable_integral_norm hg_int
    (summable_of_sum_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) h_fin_le)
  rw [h_rhs, ← intervalIntegral.integral_of_le hab] at h_ser
  simpa only [intervalIntegral.integral_of_le hab] using h_ser

private lemma picardSeq_props {μ : ℝ} (hμ : 0 < μ) {ν_ξ : Measure ℕ} [IsProbabilityMeasure ν_ξ] :
    ∀ n : ℕ,
      (∀ t : ℝ, ∀ k : ℕ, 0 ≤ picardSeq μ ν_ξ n t k) ∧
      (∀ t : ℝ, HasSum (picardSeq μ ν_ξ n t) 1) ∧
      (∀ k : ℕ, Measurable (fun t ↦ picardSeq μ ν_ξ n t k))
  | 0 => ⟨fun _ k ↦ by dsimp only [picardSeq]; split_ifs <;> norm_num,
      fun _ ↦ by simpa [picardSeq] using hasSum_single_ite (fun _ ↦ (1 : ℝ)) 1,
      fun _ ↦ measurable_const⟩
  | n + 1 => by
    obtain ⟨h0, h1, hmeas⟩ := picardSeq_props (ν_ξ := ν_ξ) hμ n
    have hint_step (k : ℕ) := intervalIntegrable_exp_branchStepSeq hμ ν_ξ h0 h1 hmeas k
    refine ⟨fun t k ↦ ?_, fun t ↦ ?_, fun k ↦ ?_⟩
    · rw [picardSeq_eq_exp_mul]
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg (by split_ifs <;> norm_num)
        (intervalIntegral.integral_nonneg (le_max_left 0 t) fun v _ ↦
          mul_nonneg (by positivity) (branchStepSeq_nonneg ν_ξ (h0 v) k)))
    · have h_step_sum (v : ℝ) : HasSum (branchStepSeq ν_ξ (picardSeq μ ν_ξ n v)) 1 := by
        have h := hasSum_branchStepSeq_pow ν_ξ (h0 v) (h1 v) zero_le_one le_rfl
        simpa only [one_pow, mul_one, (h1 v).tsum_eq, TauCeti.Probability.pgf_one, probReal_univ]
          using h
      have h_int_sum := hasSum_integral_Ioc_of_nonneg (le_max_left 0 t)
        (fun k ↦ (hint_step k 0 (max 0 t)).1)
        (fun k v _ ↦ mul_nonneg (by positivity) (branchStepSeq_nonneg ν_ξ (h0 v) k))
        (fun v _ ↦ (h_step_sum v).summable.mul_left _)
        (((by fun_prop : Continuous fun v ↦ μ * Real.exp (μ * v)).continuousOn.integrableOn_Icc
          ).mono_set Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v _ ↦ by
          dsimp only; rw [tsum_mul_left, (h_step_sum v).tsum_eq, mul_one])
      rw [integral_mul_exp_eq, mul_zero, Real.exp_zero] at h_int_sum
      have h_comb :=
        ((hasSum_single_ite (fun _ ↦ (1 : ℝ)) 1).add h_int_sum).mul_left (Real.exp (-μ * max 0 t))
      have h_val : Real.exp (-μ * max 0 t) * (1 + (Real.exp (μ * max 0 t) - 1)) = 1 := by
        rw [add_sub_cancel, ← Real.exp_add]; simp
      rw [h_val] at h_comb
      simpa only [mul_one] using h_comb.congr_fun fun k ↦ by
        rw [picardSeq_eq_exp_mul μ ν_ξ n t k]; simp
    · rw [show (fun t ↦ picardSeq μ ν_ξ (n + 1) t k) = fun t ↦
        Real.exp (-μ * max 0 t) * ((if k = 1 then 1 else 0) +
          ∫ v in (0 : ℝ)..max 0 t, μ * Real.exp (μ * v) *
            branchStepSeq ν_ξ (picardSeq μ ν_ξ n v) k) from
        funext fun t ↦ picardSeq_eq_exp_mul μ ν_ξ n t k]
      have hmax : Measurable (fun t : ℝ ↦ max (0 : ℝ) t) :=
        (continuous_const.max continuous_id).measurable
      have hint_meas :
          Measurable fun x ↦ ∫ v in (0 : ℝ)..x, μ * Real.exp (μ * v) *
            branchStepSeq ν_ξ (picardSeq μ ν_ξ n v) k :=
        (intervalIntegral.continuous_primitive (hint_step k) 0).measurable
      exact ((by fun_prop : Measurable fun x ↦ Real.exp (-μ * x)).comp hmax).mul
        (measurable_const.add (hint_meas.comp hmax))

private lemma critical_offspring_mean_le_one {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    Summable (fun m : ℕ ↦ (m : ℝ) * ν_ξ.real {m}) ∧
      ∑' m : ℕ, (m : ℝ) * ν_ξ.real {m} ≤ 1 := by
  have : IsProbabilityMeasure ν_ξ := hoff.1
  have h_fin (M : Finset ℕ) : ∑ m ∈ M, (m : ℝ) * ν_ξ.real {m} ≤ 1 := by
    have h_s (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
        ∑ m ∈ M, ν_ξ.real {m} * (∑ j ∈ Finset.range m, s ^ j) ≤ 1 := by
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      have h_le1 : 1 - offspringPgf ν_ξ s ≤ 1 - s := by
        rw [hoff.2.2.2.2.2 s ⟨hs.1.le, hs.2⟩]
        have hx : 1 ≤ 1 / (1 - s) := (one_le_div h1s).mpr (by linarith [hs.1])
        nlinarith [Real.rpow_pos_of_pos h1s (γ + 1), hoff.2.2.2.2.1 _ hx]
      have hν1 := hasSum_measureReal_one ν_ξ
      have hνs := TauCeti.Probability.hasSum_pgf ν_ξ (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
      have h_tsum : ∑' m : ℕ, ν_ξ.real {m} * (1 - s ^ m) = 1 - offspringPgf ν_ξ s := by
        simpa [mul_sub, offspringPgf_def] using (hν1.sub hνs).tsum_eq
      have h_mul : (1 - s) * ∑ m ∈ M, ν_ξ.real {m} * (∑ j ∈ Finset.range m, s ^ j) ≤ 1 - s := by
        calc (1 - s) * ∑ m ∈ M, ν_ξ.real {m} * (∑ j ∈ Finset.range m, s ^ j)
            = ∑ m ∈ M, ν_ξ.real {m} * ((1 - s) * ∑ j ∈ Finset.range m, s ^ j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
          _ = ∑ m ∈ M, ν_ξ.real {m} * (1 - s ^ m) :=
              Finset.sum_congr rfl fun m _ ↦ by rw [← geom_sum_mul_neg]; ring
          _ ≤ ∑' m : ℕ, ν_ξ.real {m} * (1 - s ^ m) :=
              ((hν1.sub hνs).summable.congr fun m ↦ by ring).sum_le_tsum M
                fun m _ ↦ mul_nonneg measureReal_nonneg
                  (sub_nonneg.mpr (pow_le_one₀ hs.1.le hs.2.le))
          _ ≤ 1 - s := by rw [h_tsum]; exact h_le1
      exact le_of_mul_le_mul_left (h_mul.trans_eq (mul_one _).symm) h1s
    have hcont : Continuous fun s : ℝ ↦ ∑ m ∈ M, ν_ξ.real {m} * (∑ j ∈ Finset.range m, s ^ j) := by
      fun_prop
    have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlim := le_of_tendsto ((hcont.tendsto 1).comp htend)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ h_s _ ⟨by
        have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
        rw [sub_pos, div_lt_one (by linarith)]; linarith,
        sub_lt_self 1 (by positivity)⟩⟩)
    simpa [mul_comm] using hlim
  have hsumm := summable_of_sum_le (fun m ↦ mul_nonneg (Nat.cast_nonneg m) measureReal_nonneg) h_fin
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le h_fin⟩

private lemma convSeq_diff_l1 {p q : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hq0 : ∀ k, 0 ≤ q k)
    (hp1 : HasSum p 1) (hq1 : HasSum q 1) (hpq : Summable fun k ↦ |p k - q k|) (m : ℕ) :
    Summable (fun k ↦ |convSeq p m k - convSeq q m k|) ∧
      ∑' k, |convSeq p m k - convSeq q m k| ≤ (m : ℝ) * ∑' k, |p k - q k| := by
  induction m with
  | zero =>
    exact ⟨(summable_zero (α := ℝ) (β := ℕ)).congr fun _ ↦ by simp [convSeq], by simp [convSeq]⟩
  | succ m ih =>
    have h1 := hasSum_sum_range_mul (fun _ ↦ abs_nonneg _) hp0 ih.1 hp1.summable
    have hq_hs := hasSum_convSeq_pow hq0 hq1 zero_le_one le_rfl m
    simp only [one_pow, mul_one, hq1.tsum_eq] at hq_hs
    have h2 := hasSum_sum_range_mul (convSeq_nonneg hq0 m) (fun _ ↦ abs_nonneg _) hq_hs.summable hpq
    have h_le (k : ℕ) : |convSeq p (m + 1) k - convSeq q (m + 1) k| ≤
        (∑ i ∈ Finset.range (k + 1), |convSeq p m i - convSeq q m i| * p (k - i)) +
        (∑ i ∈ Finset.range (k + 1), convSeq q m i * |p (k - i) - q (k - i)|) := by
      dsimp only [convSeq]; rw [← Finset.sum_sub_distrib]
      calc |∑ i ∈ Finset.range (k + 1), (convSeq p m i * p (k - i) - convSeq q m i * q (k - i))|
          ≤ ∑ i ∈ Finset.range (k + 1),
              |convSeq p m i * p (k - i) - convSeq q m i * q (k - i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (k + 1), (|convSeq p m i - convSeq q m i| * p (k - i) +
              convSeq q m i * |p (k - i) - q (k - i)|) := Finset.sum_le_sum fun i _ ↦ by
            rw [show convSeq p m i * p (k - i) - convSeq q m i * q (k - i) =
              (convSeq p m i - convSeq q m i) * p (k - i) +
                convSeq q m i * (p (k - i) - q (k - i)) by ring]
            exact (abs_add_le _ _).trans (by
              rw [abs_mul, abs_mul, abs_of_nonneg (hp0 _), abs_of_nonneg (convSeq_nonneg hq0 m i)])
        _ = _ := Finset.sum_add_distrib
    have hsum := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) h_le (h1.summable.add h2.summable)
    refine ⟨hsum, (hsum.tsum_le_tsum h_le (h1.summable.add h2.summable)).trans ?_⟩
    rw [(h1.add h2).tsum_eq, hp1.tsum_eq, hq_hs.tsum_eq, mul_one, one_mul, Nat.cast_succ]
    nlinarith [ih.2]

private lemma branchStepSeq_diff_l1 {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {p q : ℕ → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hq0 : ∀ k, 0 ≤ q k) (hp1 : HasSum p 1) (hq1 : HasSum q 1)
    (hpq : Summable fun k ↦ |p k - q k|) :
    Summable (fun k ↦ |branchStepSeq ν_ξ p k - branchStepSeq ν_ξ q k|) ∧
      ∑' k, |branchStepSeq ν_ξ p k - branchStepSeq ν_ξ q k| ≤ ∑' k, |p k - q k| := by
  have : IsProbabilityMeasure ν_ξ := hoff.1
  obtain ⟨hmean_sum, hmean_le⟩ := critical_offspring_mean_le_one hoff
  have hν := hasSum_measureReal_one ν_ξ
  have h_abs_s (k : ℕ) : Summable fun m ↦ ν_ξ.real {m} * |convSeq p m k - convSeq q m k| :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg measureReal_nonneg (abs_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
        rw [abs_of_nonneg (convSeq_nonneg hp0 m k), abs_of_nonneg (convSeq_nonneg hq0 m k)]
        linarith [convSeq_le_one hp0 hp1 m k, convSeq_le_one hq0 hq1 m k])) measureReal_nonneg)
      (hν.summable.mul_right 2)
  have h_step (k : ℕ) : |branchStepSeq ν_ξ p k - branchStepSeq ν_ξ q k| ≤
      ∑' m : ℕ, ν_ξ.real {m} * |convSeq p m k - convSeq q m k| := by
    have hp_s : Summable fun m ↦ ν_ξ.real {m} * convSeq p m k :=
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg measureReal_nonneg (convSeq_nonneg hp0 m k))
        (fun m ↦ mul_le_of_le_one_right measureReal_nonneg (convSeq_le_one hp0 hp1 m k)) hν.summable
    have hq_s : Summable fun m ↦ ν_ξ.real {m} * convSeq q m k :=
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg measureReal_nonneg (convSeq_nonneg hq0 m k))
        (fun m ↦ mul_le_of_le_one_right measureReal_nonneg (convSeq_le_one hq0 hq1 m k)) hν.summable
    dsimp only [branchStepSeq]; rw [← hp_s.tsum_sub hq_s]
    have h_norm := norm_tsum_le_tsum_norm (f := fun m ↦
      ν_ξ.real {m} * convSeq p m k - ν_ξ.real {m} * convSeq q m k)
      ((h_abs_s k).congr fun m ↦ by
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg])
    simpa only [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg] using h_norm
  have h_fin (F : Finset ℕ) :
      ∑ k ∈ F, |branchStepSeq ν_ξ p k - branchStepSeq ν_ξ q k| ≤ ∑' k, |p k - q k| := by
    have h_rhs_s : Summable fun m ↦ ν_ξ.real {m} * ((m : ℝ) * ∑' k, |p k - q k|) := by
      simpa [mul_assoc, mul_left_comm] using hmean_sum.mul_right (∑' k, |p k - q k|)
    have h_m (m : ℕ) : ∑ k ∈ F, ν_ξ.real {m} * |convSeq p m k - convSeq q m k| ≤
        ν_ξ.real {m} * ((m : ℝ) * ∑' k, |p k - q k|) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (((convSeq_diff_l1 hp0 hq0 hp1 hq1 hpq m).1.sum_le_tsum
        F fun _ _ ↦ abs_nonneg _).trans (convSeq_diff_l1 hp0 hq0 hp1 hq1 hpq m).2)
        measureReal_nonneg
    calc ∑ k ∈ F, |branchStepSeq ν_ξ p k - branchStepSeq ν_ξ q k|
        ≤ ∑ k ∈ F, ∑' m : ℕ, ν_ξ.real {m} * |convSeq p m k - convSeq q m k| :=
          Finset.sum_le_sum fun k _ ↦ h_step k
      _ = ∑' m : ℕ, ∑ k ∈ F, ν_ξ.real {m} * |convSeq p m k - convSeq q m k| :=
          (Summable.tsum_finsetSum fun k _ ↦ h_abs_s k).symm
      _ ≤ ∑' m : ℕ, ν_ξ.real {m} * ((m : ℝ) * ∑' k, |p k - q k|) :=
          (Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
            h_m h_rhs_s).tsum_le_tsum h_m h_rhs_s
      _ ≤ ∑' k, |p k - q k| := by
          rw [show (∑' m : ℕ, ν_ξ.real {m} * ((m : ℝ) * ∑' k, |p k - q k|)) =
              (∑' m : ℕ, (m : ℝ) * ν_ξ.real {m}) * ∑' k, |p k - q k| by
            rw [← hmean_sum.tsum_mul_right]; congr 1; ext m; ring]
          exact mul_le_of_le_one_left (tsum_nonneg fun _ ↦ abs_nonneg _) hmean_le
  have hsumm := summable_of_sum_le (fun _ ↦ abs_nonneg _) h_fin
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le h_fin⟩

private lemma picardSeq_diff_l1 {μ γ : ℝ} {ν_ξ : Measure ℕ} {L : ℝ → ℝ} (hμ : 0 < μ)
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (n : ℕ) (t : ℝ) :
    Summable (fun k ↦ |picardSeq μ ν_ξ (n + 1) t k - picardSeq μ ν_ξ n t k|) ∧
      ∑' k, |picardSeq μ ν_ξ (n + 1) t k - picardSeq μ ν_ξ n t k| ≤
        2 * (μ * max 0 t) ^ n / (n.factorial : ℝ) := by
  have : IsProbabilityMeasure ν_ξ := hoff.1
  induction n generalizing t with
  | zero =>
    obtain ⟨h0_0, h1_0, _⟩ := picardSeq_props (ν_ξ := ν_ξ) hμ 0
    obtain ⟨h0_1, h1_1, _⟩ := picardSeq_props (ν_ξ := ν_ξ) hμ 1
    have h_le (k : ℕ) : |picardSeq μ ν_ξ 1 t k - picardSeq μ ν_ξ 0 t k| ≤
        picardSeq μ ν_ξ 1 t k + picardSeq μ ν_ξ 0 t k :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (h0_1 t k), abs_of_nonneg (h0_0 t k)])
    have hsum := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) h_le
      ((h1_1 t).summable.add (h1_0 t).summable)
    refine ⟨hsum, (hsum.tsum_le_tsum h_le ((h1_1 t).summable.add (h1_0 t).summable)).trans ?_⟩
    rw [((h1_1 t).add (h1_0 t)).tsum_eq]; simp; norm_num
  | succ n ih =>
    obtain ⟨h0_n, h1_n, hmeas_n⟩ := picardSeq_props (ν_ξ := ν_ξ) hμ n
    obtain ⟨h0_n1, h1_n1, hmeas_n1⟩ := picardSeq_props (ν_ξ := ν_ξ) hμ (n + 1)
    let τ := max 0 t
    let δ : ℝ → ℕ → ℝ := fun u k ↦
      |branchStepSeq ν_ξ (picardSeq μ ν_ξ (n + 1) u) k - branchStepSeq ν_ξ (picardSeq μ ν_ξ n u) k|
    have hint_step (m : ℕ) (hm : m = n ∨ m = n + 1) (k : ℕ) : IntervalIntegrable
        (fun u ↦ μ * Real.exp (-μ * u) * branchStepSeq ν_ξ (picardSeq μ ν_ξ m (τ - u)) k)
        volume 0 τ :=
      intervalIntegrable_of_measurable_bdd
        ((by fun_prop : Measurable fun u ↦ μ * Real.exp (-μ * u)).mul
          ((measurable_branchStepSeq ν_ξ (hm.elim (fun h ↦ h ▸ hmeas_n) (fun h ↦ h ▸ hmeas_n1))
            k).comp (measurable_const.sub measurable_id)))
        (fun a _ _ ↦ ⟨μ * Real.exp (-μ * a), by positivity, fun u hu ↦ by
          obtain ⟨h0m, h1m, _⟩ := picardSeq_props (ν_ξ := ν_ξ) hμ m
          simp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply, id_eq]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
            (branchStepSeq_nonneg ν_ξ (h0m _) k))]
          exact (mul_le_of_le_one_right (by positivity)
            (branchStepSeq_le_one ν_ξ (h0m _) (h1m _) k)).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonpos_left hu.1.le (neg_nonpos.mpr hμ.le))) hμ.le)⟩) 0 τ
    have hint_g (k : ℕ) :
        IntervalIntegrable (fun u ↦ μ * Real.exp (-μ * u) * δ (τ - u) k) volume 0 τ := by
      refine ((hint_step (n + 1) (Or.inr rfl) k).sub
        (hint_step n (Or.inl rfl) k)).abs.congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only [δ]; rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    have h_abs_le (k : ℕ) : |picardSeq μ ν_ξ (n + 2) t k - picardSeq μ ν_ξ (n + 1) t k| ≤
        ∫ u in (0 : ℝ)..τ, μ * Real.exp (-μ * u) * δ (τ - u) k := by
      have h_eq : picardSeq μ ν_ξ (n + 2) t k - picardSeq μ ν_ξ (n + 1) t k =
          ∫ u in (0 : ℝ)..τ, μ * Real.exp (-μ * u) *
            (branchStepSeq ν_ξ (picardSeq μ ν_ξ (n + 1) (τ - u)) k -
              branchStepSeq ν_ξ (picardSeq μ ν_ξ n (τ - u)) k) := by
        rw [picardSeq, picardSeq, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub (hint_step (n + 1) (Or.inr rfl) k)
            (hint_step n (Or.inl rfl) k)]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [h_eq]
      refine (intervalIntegral.abs_integral_le_integral_abs (le_max_left 0 t)).trans_eq ?_
      exact intervalIntegral.integral_congr fun _ _ ↦ by rw [abs_mul, abs_of_nonneg (by positivity)]
    have h_bound {u : ℝ} (hu0 : 0 ≤ u) :
        μ * Real.exp (-μ * u) * ∑' k, δ (τ - u) k ≤
          μ * (2 * (μ * max 0 (τ - u)) ^ n / (n.factorial : ℝ)) := by
      have h_step_le := ((branchStepSeq_diff_l1 hoff (h0_n1 _) (h0_n _) (h1_n1 _) (h1_n _)
        (ih (τ - u)).1).2).trans (ih (τ - u)).2
      calc μ * Real.exp (-μ * u) * ∑' k, δ (τ - u) k
          ≤ μ * 1 * (2 * (μ * max 0 (τ - u)) ^ n / (n.factorial : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) hu0))
              hμ.le) h_step_le (tsum_nonneg fun _ ↦ abs_nonneg _) (by positivity)
        _ = μ * (2 * (μ * max 0 (τ - u)) ^ n / (n.factorial : ℝ)) := by ring
    have hf_aesm : AEStronglyMeasurable (fun u ↦ μ * Real.exp (-μ * u) * ∑' k, δ (τ - u) k)
        (volume.restrict (Ioc 0 τ)) :=
      aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
        (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N)
          fun k _ ↦ (hint_g k).1.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u _ ↦ by
          simpa only [tsum_mul_left] using ((branchStepSeq_diff_l1 hoff (h0_n1 _) (h0_n _)
            (h1_n1 _) (h1_n _) (ih (τ - u)).1).1.mul_left
            (μ * Real.exp (-μ * u))).hasSum.tendsto_sum_nat)
    have hf_int : Integrable (fun u ↦ μ * Real.exp (-μ * u) * ∑' k, δ (τ - u) k)
        (volume.restrict (Ioc 0 τ)) := by
      refine IntegrableOn.of_bound measure_Ioc_lt_top hf_aesm
        (μ * (2 * (μ * τ) ^ n / (n.factorial : ℝ)))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ abs_nonneg _))]
      have hmax_le : max 0 (τ - u) ≤ τ := max_le (le_max_left 0 t) (sub_le_self τ hu.1.le)
      exact (h_bound hu.1.le).trans (by gcongr)
    have h_int_sum := hasSum_integral_Ioc_of_nonneg (le_max_left 0 t)
      (fun k ↦ (hint_g k).1) (fun _ _ _ ↦ mul_nonneg (by positivity) (abs_nonneg _))
      (fun u _ ↦ ((branchStepSeq_diff_l1 hoff (h0_n1 _) (h0_n _) (h1_n1 _) (h1_n _)
        (ih (τ - u)).1).1.mul_left _))
      hf_int (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ by
        dsimp only [δ]; rw [tsum_mul_left])
    have hsum := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) h_abs_le h_int_sum.summable
    refine ⟨hsum, (hsum.tsum_le_tsum h_abs_le h_int_sum.summable).trans ?_⟩
    rw [h_int_sum.tsum_eq]
    have h_rhs_cont : Continuous fun u ↦ μ * (2 * (μ * (τ - u)) ^ n / (n.factorial : ℝ)) := by
      fun_prop
    refine (intervalIntegral.integral_mono_on (le_max_left 0 t) ⟨hf_int, by simp⟩
      (h_rhs_cont.intervalIntegrable 0 τ) fun u hu ↦
        (h_bound hu.1).trans_eq (by rw [max_eq_right (sub_nonneg.mpr hu.2)])).trans_eq ?_
    have h_fac : (fun u ↦ μ * (2 * (μ * (τ - u)) ^ n / (n.factorial : ℝ))) =
        fun u ↦ (μ * (2 * μ ^ n / (n.factorial : ℝ))) * (τ - u) ^ n := by ext u; rw [mul_pow]; ring
    rw [h_fac, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun v ↦ v ^ n) τ (a := 0) (b := τ)]
    simp only [sub_zero, sub_self, integral_pow, ne_eq, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, not_false_eq_true, zero_pow, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [Nat.factorial_ne_zero n]; ring

/-! ### 2. Limiting Branching PMF and `markovBranchingLaw` -/

/-- Limiting probability mass function at lag $t$ obtained from the Picard series of
`\label{kolmo0}`. -/
noncomputable def branchingLimitPMF (μ : ℝ) (ν_ξ : Measure ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  picardSeq μ ν_ξ 0 t k + ∑' n : ℕ, (picardSeq μ ν_ξ (n + 1) t k - picardSeq μ ν_ξ n t k)

private lemma intervalIntegrable_exp_offspringPgf {μ : ℝ} (hμ : 0 < μ) (ν_ξ : Measure ℕ)
    [IsProbabilityMeasure ν_ξ] {ψ : ℝ → ℝ} (hψm : Measurable ψ)
    (hψ01 : ∀ w, ψ w ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    IntervalIntegrable (fun w ↦ μ * Real.exp (μ * w) * offspringPgf ν_ξ (ψ w)) volume a b := by
  have heq : (fun w ↦ offspringPgf ν_ξ (ψ w)) = fun w ↦ ∑' k : ℕ, ν_ξ.real {k} * (ψ w) ^ k :=
    funext fun w ↦ TauCeti.Probability.pgf_eq_tsum ν_ξ
      (abs_le.mpr ⟨by linarith [(hψ01 w).1], (hψ01 w).2⟩)
  have hmeas : Measurable fun w ↦ offspringPgf ν_ξ (ψ w) := by
    rw [heq]; exact Measurable.tsum fun k ↦ measurable_const.mul (hψm.pow_const k)
  exact intervalIntegrable_of_measurable_bdd
    ((by fun_prop : Measurable fun w ↦ μ * Real.exp (μ * w)).mul hmeas)
    (fun _ y _ ↦ ⟨μ * Real.exp (μ * y), by positivity, fun w hw ↦ by
      simp only [Pi.mul_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (offspringPgf_nonneg ν_ξ (hψ01 w).1))]
      exact (mul_le_of_le_one_right (by positivity)
        (offspringPgf_le_one ν_ξ (hψ01 w).1 (hψ01 w).2)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hw.2 hμ.le)) hμ.le)⟩) a b

/-- Fundamental properties of `branchingLimitPMF μ ν_ξ`: nonnegativity, total mass $1$,
measurability in time, and exact agreement of its generating function with `branchingPgf`. -/
theorem branchingLimitPMF_props {μ γ : ℝ} {ν_ξ : Measure ℕ} {L : ℝ → ℝ} (hμ : 0 < μ)
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    let p := branchingLimitPMF μ ν_ξ
    (∀ t : ℝ, ∀ k : ℕ, 0 ≤ p t k) ∧
    (∀ t : ℝ, HasSum (p t) 1) ∧
    (∀ k : ℕ, Measurable (fun t ↦ p t k)) ∧
    (∀ t ≥ (0 : ℝ), ∀ s ∈ Ico (0 : ℝ) 1, ∑' k : ℕ, p t k * s ^ k = branchingPgf μ ν_ξ t s) := by
  have : IsProbabilityMeasure ν_ξ := hoff.1
  intro p
  let tailErr : ℝ → ℕ → ℝ := fun T N ↦ ∑' m : ℕ, 2 * (μ * T) ^ (N + m) / ((N + m).factorial : ℝ)
  have h_maj_sum (T : ℝ) : Summable fun n : ℕ ↦ 2 * (μ * T) ^ n / (n.factorial : ℝ) :=
    ((Real.summable_pow_div_factorial (μ * T)).mul_left 2).congr fun n ↦ by ring
  have h_tail_tendsto (T : ℝ) : Tendsto (fun N ↦ tailErr T N) atTop (𝓝 0) := by
    have h_eq (N : ℕ) : tailErr T N = (∑' n : ℕ, 2 * (μ * T) ^ n / (n.factorial : ℝ)) -
        ∑ n ∈ Finset.range N, 2 * (μ * T) ^ n / (n.factorial : ℝ) := by
      have h := (h_maj_sum T).sum_add_tsum_nat_add N
      have h_idx : tailErr T N = ∑' i : ℕ, 2 * (μ * T) ^ (i + N) / ((i + N).factorial : ℝ) := by
        dsimp only [tailErr]; congr 1; ext m; simp only [Nat.add_comm N m]
      linarith
    simp_rw [h_eq]
    simpa using (tendsto_const_nhds (x := ∑' n : ℕ, 2 * (μ * T) ^ n / (n.factorial : ℝ))).sub
      (h_maj_sum T).hasSum.tendsto_sum_nat
  have h_diff_sum (t : ℝ) (k : ℕ) :
      Summable fun n : ℕ ↦ picardSeq μ ν_ξ (n + 1) t k - picardSeq μ ν_ξ n t k :=
    Summable.of_norm_bounded (h_maj_sum (max 0 t)) fun n ↦
      ((picardSeq_diff_l1 hμ hoff n t).1.le_tsum k fun _ _ ↦ abs_nonneg _).trans
        (picardSeq_diff_l1 hμ hoff n t).2
  have h_lim (t : ℝ) (k : ℕ) : Tendsto (fun N ↦ picardSeq μ ν_ξ N t k) atTop (𝓝 (p t k)) := by
    have h1 := ((h_diff_sum t k).hasSum.tendsto_sum_nat).const_add (picardSeq μ ν_ξ 0 t k)
    have h_part (N : ℕ) : picardSeq μ ν_ξ 0 t k +
        ∑ n ∈ Finset.range N, (picardSeq μ ν_ξ (n + 1) t k - picardSeq μ ν_ξ n t k) =
        picardSeq μ ν_ξ N t k := by
      rw [Finset.sum_range_sub (fun n ↦ picardSeq μ ν_ξ n t k) N]; ring
    simp only [h_part] at h1; exact h1
  have h_tail_l1 {T t : ℝ} (htT : max 0 t ≤ T) (N : ℕ) :
      Summable (fun k ↦ |p t k - picardSeq μ ν_ξ N t k|) ∧
        ∑' k, |p t k - picardSeq μ ν_ξ N t k| ≤ tailErr T N := by
    have h_abs_k (k : ℕ) : |p t k - picardSeq μ ν_ξ N t k| ≤
        ∑' m : ℕ, |picardSeq μ ν_ξ (N + m + 1) t k - picardSeq μ ν_ξ (N + m) t k| := by
      have h_eq_k : p t k - picardSeq μ ν_ξ N t k =
          ∑' m : ℕ, (picardSeq μ ν_ξ (N + m + 1) t k - picardSeq μ ν_ξ (N + m) t k) := by
        have h := (h_diff_sum t k).sum_add_tsum_nat_add N
        rw [Finset.sum_range_sub (fun n ↦ picardSeq μ ν_ξ n t k) N] at h
        have h_idx : ∑' m : ℕ, (picardSeq μ ν_ξ (N + m + 1) t k - picardSeq μ ν_ξ (N + m) t k) =
            ∑' i : ℕ, (picardSeq μ ν_ξ (i + N + 1) t k - picardSeq μ ν_ξ (i + N) t k) := by
          congr 1; ext m; simp only [Nat.add_comm N m]
        dsimp only [p, branchingLimitPMF]; linarith
      rw [h_eq_k]
      have hs : Summable fun m : ℕ ↦
          ‖picardSeq μ ν_ξ (N + m + 1) t k - picardSeq μ ν_ξ (N + m) t k‖ := by
        simpa [Real.norm_eq_abs] using ((h_diff_sum t k).comp_injective (add_right_injective N)).abs
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs
    have h_fin (F : Finset ℕ) : ∑ k ∈ F, |p t k - picardSeq μ ν_ξ N t k| ≤ tailErr T N := by
      have h_m (m : ℕ) : ∑ k ∈ F, |picardSeq μ ν_ξ (N + m + 1) t k - picardSeq μ ν_ξ (N + m) t k| ≤
          2 * (μ * T) ^ (N + m) / ((N + m).factorial : ℝ) := by
        refine (((picardSeq_diff_l1 hμ hoff (N + m) t).1.sum_le_tsum F fun _ _ ↦ abs_nonneg _).trans
          ((picardSeq_diff_l1 hμ hoff (N + m) t).2.trans ?_))
        gcongr
      calc ∑ k ∈ F, |p t k - picardSeq μ ν_ξ N t k|
          ≤ ∑ k ∈ F, ∑' m : ℕ, |picardSeq μ ν_ξ (N + m + 1) t k - picardSeq μ ν_ξ (N + m) t k| :=
            Finset.sum_le_sum fun k _ ↦ h_abs_k k
        _ = ∑' m : ℕ, ∑ k ∈ F, |picardSeq μ ν_ξ (N + m + 1) t k - picardSeq μ ν_ξ (N + m) t k| :=
            (Summable.tsum_finsetSum fun k _ ↦
              ((h_diff_sum t k).comp_injective (add_right_injective N)).abs).symm
        _ ≤ tailErr T N := (Summable.of_nonneg_of_le
              (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              h_m ((h_maj_sum T).comp_injective (add_right_injective N))).tsum_le_tsum
              h_m ((h_maj_sum T).comp_injective (add_right_injective N))
    have hsumm := summable_of_sum_le (fun _ ↦ abs_nonneg _) h_fin
    exact ⟨hsumm, hsumm.tsum_le_of_sum_le h_fin⟩
  have hp0 (t : ℝ) (k : ℕ) : 0 ≤ p t k :=
    ge_of_tendsto' (h_lim t k) fun N ↦ (picardSeq_props hμ N).1 t k
  have hp1 (t : ℝ) : HasSum (p t) 1 := by
    have h0_s := (picardSeq_props (ν_ξ := ν_ξ) hμ 0).2.1 t
    have hsumm : Summable (p t) := Summable.of_nonneg_of_le (hp0 t)
      (fun k ↦ by linarith [le_abs_self (p t k - picardSeq μ ν_ξ 0 t k)])
      (h0_s.summable.add (h_tail_l1 le_rfl 0).1)
    have h_tsum_eq : ∑' k, p t k = 1 := by
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h_tail_tendsto (max 0 t)) ε hε
      have hN' := hN N le_rfl; dsimp only [tailErr] at hN'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hN'
      have hN_s := (picardSeq_props (ν_ξ := ν_ξ) hμ N).2.1 t
      rw [Real.dist_eq, ← hN_s.tsum_eq, ← hsumm.tsum_sub hN_s.summable]
      have h_norm := norm_tsum_le_tsum_norm (f := fun k ↦ p t k - picardSeq μ ν_ξ N t k)
        (h_tail_l1 le_rfl N).1
      simpa only [Real.norm_eq_abs] using h_norm.trans ((h_tail_l1 le_rfl N).2.trans hN'.le)
    have hhs := hsumm.hasSum; rwa [h_tsum_eq] at hhs
  have hp_meas (k : ℕ) : Measurable (fun t ↦ p t k) :=
    measurable_of_tendsto_metrizable (fun N ↦ (picardSeq_props hμ N).2.2 k)
      (tendsto_pi_nhds.mpr fun t ↦ h_lim t k)
  refine ⟨hp0, hp1, hp_meas, fun t ht s hs ↦ ?_⟩
  let G : ℝ → ℝ := fun τ ↦ ∑' k : ℕ, p τ k * s ^ k
  let G_N : ℕ → ℝ → ℝ := fun N τ ↦ ∑' k : ℕ, picardSeq μ ν_ξ N τ k * s ^ k
  have hG_unif {T : ℝ} (hT : 0 ≤ T) : TendstoUniformlyOn G_N G atTop {τ : ℝ | max 0 τ ≤ T} := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (h_tail_tendsto T) ε hε
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN τ hτ ↦ ?_⟩
    have hN' := hN₀ N hN; dsimp only [tailErr] at hN'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hN'
    have hp_s := summable_mul_pow (hp0 τ) (hp1 τ).summable hs.1 hs.2.le
    have hN_s := summable_mul_pow ((picardSeq_props hμ N).1 τ)
      ((picardSeq_props (ν_ξ := ν_ξ) hμ N).2.1 τ).summable hs.1 hs.2.le
    have h_abs_s := summable_mul_pow (fun _ ↦ abs_nonneg _) (h_tail_l1 hτ N).1 hs.1 hs.2.le
    rw [Real.dist_eq]; dsimp only [G, G_N]; rw [← hp_s.tsum_sub hN_s]
    have h1 : |∑' k, (p τ k * s ^ k - picardSeq μ ν_ξ N τ k * s ^ k)| ≤
        ∑' k, |p τ k - picardSeq μ ν_ξ N τ k| * s ^ k := by
      have h1' := norm_tsum_le_tsum_norm
        (f := fun k ↦ p τ k * s ^ k - picardSeq μ ν_ξ N τ k * s ^ k)
        (h_abs_s.congr fun k ↦ by
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg hs.1 k)])
      rw [Real.norm_eq_abs] at h1'
      refine h1'.trans_eq (tsum_congr fun k ↦ ?_)
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg hs.1 k)]
    exact (h1.trans (h_abs_s.tsum_le_tsum (fun k ↦ mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ hs.1 hs.2.le)) (h_tail_l1 hτ N).1)).trans_lt
      ((h_tail_l1 hτ N).2.trans_lt hN')
  have hGN_mem (N : ℕ) (v : ℝ) : G_N N v ∈ Icc (0 : ℝ) 1 := by
    have hN_s := summable_mul_pow ((picardSeq_props hμ N).1 v)
      ((picardSeq_props (ν_ξ := ν_ξ) hμ N).2.1 v).summable hs.1 hs.2.le
    exact ⟨tsum_nonneg fun k ↦ mul_nonneg ((picardSeq_props hμ N).1 v k) (pow_nonneg hs.1 k),
      (hN_s.tsum_le_tsum (fun k ↦ mul_le_of_le_one_right ((picardSeq_props hμ N).1 v k)
        (pow_le_one₀ hs.1 hs.2.le))
        ((picardSeq_props (ν_ξ := ν_ξ) hμ N).2.1 v).summable).trans_eq
        ((picardSeq_props (ν_ξ := ν_ξ) hμ N).2.1 v).tsum_eq⟩
  have hGN_meas (N : ℕ) : Measurable (G_N N) :=
    Measurable.tsum fun k ↦ ((picardSeq_props hμ N).2.2 k).mul measurable_const
  have hG_meas : Measurable G :=
    measurable_of_tendsto_metrizable hGN_meas (tendsto_pi_nhds.mpr fun v ↦
      (hG_unif (le_max_left 0 v)).tendsto_at (x := v) (Set.mem_ofPred_eq.mpr le_rfl))
  have hGN_step (N : ℕ) {v : ℝ} (hv : 0 ≤ v) :
      G_N (N + 1) v = Real.exp (-μ * v) *
        (s + ∫ w in (0 : ℝ)..v, μ * Real.exp (μ * w) * offspringPgf ν_ξ (G_N N w)) := by
    obtain ⟨h0N, h1N, hmeasN⟩ := picardSeq_props (ν_ξ := ν_ξ) hμ N
    have hint_step (k : ℕ) := intervalIntegrable_exp_branchStepSeq hμ ν_ξ h0N h1N hmeasN k 0 v
    have h_off_int := intervalIntegrable_exp_offspringPgf hμ ν_ξ (hGN_meas N) (hGN_mem N) 0 v
    have h_int_sum := hasSum_integral_Ioc_of_nonneg hv
      (fun k ↦ ((hint_step k).mul_const (s ^ k)).1)
      (fun k w _ ↦ mul_nonneg (mul_nonneg (by positivity) (branchStepSeq_nonneg ν_ξ (h0N w) k))
        (pow_nonneg hs.1 k))
      (fun w _ ↦ ((hasSum_branchStepSeq_pow ν_ξ (h0N w) (h1N w)
        hs.1 hs.2.le).mul_left (μ * Real.exp (μ * w))).summable.congr fun k ↦ by ring)
      h_off_int.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun w _ ↦ by
        have hws := (hasSum_branchStepSeq_pow ν_ξ (h0N w) (h1N w)
          hs.1 hs.2.le).mul_left (μ * Real.exp (μ * w))
        simpa only [mul_assoc, offspringPgf_def, G_N] using hws.tsum_eq)
    have h_comb :=
      ((hasSum_single_ite (fun k ↦ s ^ k) 1).add h_int_sum).mul_left (Real.exp (-μ * v))
    have h_eq_k (k : ℕ) : Real.exp (-μ * v) * ((if k = 1 then (1 : ℝ) else 0) * s ^ k +
        ∫ w in (0 : ℝ)..v, (μ * Real.exp (μ * w) *
          branchStepSeq ν_ξ (picardSeq μ ν_ξ N w) k) * s ^ k) =
        picardSeq μ ν_ξ (N + 1) v k * s ^ k := by
      rw [picardSeq_eq_exp_mul, max_eq_right hv, intervalIntegral.integral_mul_const]; ring
    simpa only [pow_one] using (h_comb.congr_fun fun k ↦ (h_eq_k k).symm).tsum_eq
  have hGN_ub (N : ℕ) {v : ℝ} (hv : 0 ≤ v) :
      G_N N v ≤ 1 - Real.exp (-μ * v) * (1 - s) := by
    cases N with
    | zero =>
        have h0 : G_N 0 v = s := by
          dsimp only [G_N, picardSeq]
          rw [tsum_eq_single 1 (fun k hk ↦ by simp [hk])]; simp
        rw [h0]
        have hexp : Real.exp (-μ * v) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) hv)
        nlinarith [sub_nonneg.mpr hs.2.le]
    | succ M =>
        rw [hGN_step M hv]
        have h_int_le : ∫ w in (0 : ℝ)..v, μ * Real.exp (μ * w) * offspringPgf ν_ξ (G_N M w) ≤
            Real.exp (μ * v) - 1 := by
          rw [show Real.exp (μ * v) - 1 = ∫ w in (0 : ℝ)..v, μ * Real.exp (μ * w) by
            rw [integral_mul_exp_eq]; simp]
          exact intervalIntegral.integral_mono_on hv
            (intervalIntegrable_exp_offspringPgf hμ ν_ξ (hGN_meas M) (hGN_mem M) 0 v)
            ((by fun_prop : Continuous fun w ↦ μ * Real.exp (μ * w)).intervalIntegrable 0 v)
            fun w _ ↦ mul_le_of_le_one_right (by positivity)
              (offspringPgf_le_one ν_ξ (hGN_mem M w).1 (hGN_mem M w).2)
        calc Real.exp (-μ * v) *
              (s + ∫ w in (0 : ℝ)..v, μ * Real.exp (μ * w) * offspringPgf ν_ξ (G_N M w))
            ≤ Real.exp (-μ * v) * (s + (Real.exp (μ * v) - 1)) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = 1 - Real.exp (-μ * v) * (1 - s) := by
              rw [mul_add, mul_sub, mul_one, ← Real.exp_add]; simp; ring
  have hG_ico (v : ℝ) (hv : 0 ≤ v) : G v ∈ Ico (0 : ℝ) 1 := by
    have h_lim_v : Tendsto (fun N ↦ G_N N v) atTop (𝓝 (G v)) :=
      (hG_unif (le_max_left 0 v)).tendsto_at (x := v) (Set.mem_ofPred_eq.mpr le_rfl)
    refine ⟨ge_of_tendsto' h_lim_v fun N ↦ (hGN_mem N v).1, ?_⟩
    have h_ub := le_of_tendsto' h_lim_v fun N ↦ hGN_ub N hv
    linarith [mul_pos (Real.exp_pos (-μ * v)) (sub_pos.mpr hs.2)]
  have hG_int_eq (v : ℝ) (hv : 0 ≤ v) : G v = Real.exp (-μ * v) *
      (s + ∫ w in (0 : ℝ)..v, μ * Real.exp (μ * w) * offspringPgf ν_ξ (G w)) := by
    have h_lhs : Tendsto (fun N ↦ G_N (N + 1) v) atTop (𝓝 (G v)) :=
      ((hG_unif (le_max_left 0 v)).tendsto_at (x := v) (Set.mem_ofPred_eq.mpr le_rfl)).comp
        (tendsto_add_atTop_nat 1)
    have h_int_tendsto : Tendsto
        (fun N ↦ ∫ w in (0 : ℝ)..v, μ * Real.exp (μ * w) * offspringPgf ν_ξ (G_N N w))
        atTop (𝓝 (∫ w in (0 : ℝ)..v, μ * Real.exp (μ * w) * offspringPgf ν_ξ (G w))) := by
      simp_rw [intervalIntegral.integral_of_le hv]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ μ * Real.exp (μ * v))
        (fun N ↦ (intervalIntegrable_exp_offspringPgf hμ ν_ξ
          (hGN_meas N) (hGN_mem N) 0 v).1.aestronglyMeasurable)
        (integrable_const (μ * Real.exp (μ * v)))
        (fun N ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦ ?_)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
          (offspringPgf_nonneg ν_ξ (hGN_mem N w).1))]
        exact (mul_le_of_le_one_right (by positivity)
          (offspringPgf_le_one ν_ξ (hGN_mem N w).1 (hGN_mem N w).2)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hw.2 hμ.le)) hμ.le)
      · exact ((continuous_const.mul continuous_id).continuousAt.tendsto).comp
          (((continuousOn_offspringPgf_Ico ν_ξ).continuousWithinAt (hG_ico w hw.1.le)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              ((hG_unif (le_max_left 0 w)).tendsto_at (x := w) (Set.mem_ofPred_eq.mpr le_rfl))
              (Filter.Eventually.of_forall fun N ↦ ⟨(hGN_mem N w).1,
                (hGN_ub N hw.1.le).trans_lt (by
                  linarith [mul_pos (Real.exp_pos (-μ * w)) (sub_pos.mpr hs.2)])⟩)))
    simp_rw [hGN_step _ hv] at h_lhs
    exact tendsto_nhds_unique h_lhs ((h_int_tendsto.const_add s).const_mul (Real.exp (-μ * v)))
  let F_int : ℝ → ℝ := fun τ ↦ Real.exp (-μ * τ) *
    (s + ∫ w in (0 : ℝ)..τ, μ * Real.exp (μ * w) * offspringPgf ν_ξ (G (max 0 w)))
  have hG_eq_F {τ : ℝ} (hτ : 0 ≤ τ) : G τ = F_int τ := by
    rw [hG_int_eq τ hτ]; dsimp only [F_int]; congr 2
    refine intervalIntegral.integral_congr fun w hw ↦ ?_
    rw [uIcc_of_le hτ] at hw; rw [max_eq_right hw.1]
  have h_int_max := intervalIntegrable_exp_offspringPgf hμ ν_ξ
    (hG_meas.comp (continuous_const.max continuous_id).measurable)
    (fun w ↦ ⟨(hG_ico _ (le_max_left 0 w)).1, (hG_ico _ (le_max_left 0 w)).2.le⟩)
  have hF_cont : Continuous F_int :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.add (intervalIntegral.continuous_primitive h_int_max 0))
  have hG_cont : ContinuousOn G (Ici 0) :=
    hF_cont.continuousOn.congr fun τ hτ ↦ hG_eq_F hτ
  have h_integrand_cont : Continuous
      (fun w ↦ μ * Real.exp (μ * w) * offspringPgf ν_ξ (G (max 0 w))) := by
    refine (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul ?_
    exact (continuousOn_offspringPgf_Ico ν_ξ).comp_continuous
      (hG_cont.comp_continuous (continuous_const.max continuous_id) fun w ↦ le_max_left 0 w)
      fun w ↦ hG_ico _ (le_max_left 0 w)
  have hG_deriv : ∀ τ > (0 : ℝ),
      HasDerivAt G (μ * (offspringPgf ν_ξ (G τ) - G τ)) τ := by
    intro τ hτ
    have hd1 : HasDerivAt (fun x ↦ Real.exp (-μ * x)) (-μ * Real.exp (-μ * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-μ)).exp
    have hd2 : HasDerivAt
        (fun x ↦ s + ∫ w in (0 : ℝ)..x, μ * Real.exp (μ * w) * offspringPgf ν_ξ (G (max 0 w)))
        (μ * Real.exp (μ * τ) * offspringPgf ν_ξ (G (max 0 τ))) τ :=
      (intervalIntegral.integral_hasDerivAt_right
        (h_integrand_cont.intervalIntegrable 0 τ)
        (h_integrand_cont.stronglyMeasurableAtFilter _ _)
        h_integrand_cont.continuousAt).const_add s
    have hprod := hd1.mul hd2
    have hval : (-μ * Real.exp (-μ * τ)) *
        (s + ∫ w in (0 : ℝ)..τ, μ * Real.exp (μ * w) * offspringPgf ν_ξ (G (max 0 w))) +
        Real.exp (-μ * τ) * (μ * Real.exp (μ * τ) * offspringPgf ν_ξ (G (max 0 τ))) =
        μ * (offspringPgf ν_ξ (G τ) - G τ) := by
      have h1 : Real.exp (-μ * τ) * (μ * Real.exp (μ * τ) * offspringPgf ν_ξ (G (max 0 τ))) =
          μ * offspringPgf ν_ξ (G τ) := by
        rw [max_eq_right hτ.le, ← mul_assoc, mul_left_comm (Real.exp (-μ * τ)) μ,
          ← Real.exp_add]; simp
      have h2 : (-μ * Real.exp (-μ * τ)) *
          (s + ∫ w in (0 : ℝ)..τ, μ * Real.exp (μ * w) * offspringPgf ν_ξ (G (max 0 w))) =
          -μ * G τ := by rw [hG_eq_F hτ.le]; dsimp only [F_int]; ring
      rw [h1, h2]; ring
    rw [hval] at hprod
    exact hprod.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hτ)
      fun x hx ↦ hG_eq_F (le_of_lt hx))
  have hG0 : G 0 = s := by simp [hG_int_eq 0 le_rfl]
  exact branchingPgf_unique hμ hoff hs hG0 hG_ico hG_cont hG_deriv ht

/-- Canonical Markov branching marginal distribution on $\mathbb{N}$ at lag $t \ge 0$ with
branching rate $\mu$ and offspring law $\nu_\xi$, constructed from `branchingLimitPMF`. -/
noncomputable def markovBranchingLaw (μ : ℝ) (ν_ξ : Measure ℕ) (t : ℝ) : Measure ℕ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (branchingLimitPMF μ ν_ξ t k) • Measure.dirac k

/-- Definitional unfolding of `markovBranchingLaw`. -/
lemma markovBranchingLaw_def (μ : ℝ) (ν_ξ : Measure ℕ) (t : ℝ) :
    markovBranchingLaw μ ν_ξ t =
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (branchingLimitPMF μ ν_ξ t k) • Measure.dirac k :=
  rfl

/-- Under criticality and positivity of $\mu$, `markovBranchingLaw μ ν_ξ t` is a probability
measure on $\mathbb{N}$ for every $t \in \mathbb{R}$. -/
theorem isProbabilityMeasure_markovBranchingLaw {μ γ : ℝ} {ν_ξ : Measure ℕ} {L : ℝ → ℝ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (t : ℝ) :
    IsProbabilityMeasure (markovBranchingLaw μ ν_ξ t) := by
  obtain ⟨hp0, hp1, _, _⟩ := branchingLimitPMF_props hμ hoff
  refine ⟨?_⟩
  rw [markovBranchingLaw_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (hp0 t) (hp1 t).summable, (hp1 t).tsum_eq,
    ENNReal.ofReal_one]

/-- Exact p.g.f. of `markovBranchingLaw μ ν_ξ t`: for all $t \ge 0$ and $s \in [0, 1]$,
$\mathbf{E}[s^{Z(t)}] = F(t; s)$ (`branchingPgf μ ν_ξ t s`). -/
theorem pgf_markovBranchingLaw {μ γ : ℝ} {ν_ξ : Measure ℕ} {L : ℝ → ℝ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf id (markovBranchingLaw μ ν_ξ t) s = branchingPgf μ ν_ξ t s := by
  have : IsProbabilityMeasure (markovBranchingLaw μ ν_ξ t) :=
    isProbabilityMeasure_markovBranchingLaw hμ hoff t
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · simp [TauCeti.Probability.pgf_one, branchingPgf_one_right]
  obtain ⟨hp0, _, _, hp_pgf⟩ := branchingLimitPMF_props hμ hoff
  rw [TauCeti.Probability.pgf_eq_tsum (markovBranchingLaw μ ν_ξ t)
    (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)]
  have hcoef (k : ℕ) :
      (markovBranchingLaw μ ν_ξ t).real {k} = branchingLimitPMF μ ν_ξ t k := by
    simp only [markovBranchingLaw_def, Measure.real,
      Measure.sum_apply _ (measurableSet_singleton k), smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton k), Set.indicator_singleton, smul_eq_mul]
    rw [tsum_eq_single k (fun j hj ↦ by simp [hj])]
    simp [ENNReal.toReal_ofReal (hp0 t k)]
  simp_rw [hcoef]
  exact hp_pgf t ht s ⟨hs.1, hlt⟩

/-- Measurability in $t$ of $(\text{markovBranchingLaw}\,\mu\,\nu_\xi\,t\,(Iic\,n)).\text{toReal}$
for every threshold $n : \mathbb{N}$. -/
theorem measurable_markovBranchingLaw_Iic {μ γ : ℝ} {ν_ξ : Measure ℕ} {L : ℝ → ℝ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (n : ℕ) :
    Measurable fun t : ℝ ↦ (markovBranchingLaw μ ν_ξ t (Iic n)).toReal := by
  obtain ⟨hp0, _, hp_meas, _⟩ := branchingLimitPMF_props hμ hoff
  have heq (t : ℝ) : (markovBranchingLaw μ ν_ξ t (Iic n)).toReal =
      ∑ k ∈ Finset.Iic n, branchingLimitPMF μ ν_ξ t k := by
    rw [markovBranchingLaw_def, Measure.sum_apply _ measurableSet_Iic]
    have hterm (k : ℕ) :
        (ENNReal.ofReal (branchingLimitPMF μ ν_ξ t k) • Measure.dirac k) (Iic n) =
          if k ∈ Finset.Iic n then ENNReal.ofReal (branchingLimitPMF μ ν_ξ t k) else 0 := by
      rw [smul_apply, Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
      by_cases hk : k ≤ n
      · simp [hk, Finset.mem_Iic]
      · simp [hk, Finset.mem_Iic]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := Finset.Iic n) (fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk),
      show (∑ k ∈ Finset.Iic n,
          if k ∈ Finset.Iic n then ENNReal.ofReal (branchingLimitPMF μ ν_ξ t k) else 0) =
        ∑ k ∈ Finset.Iic n, ENNReal.ofReal (branchingLimitPMF μ ν_ξ t k) from
        Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun k _ ↦ ENNReal.toReal_ofReal (hp0 t k)
  simp_rw [heq]
  exact Finset.measurable_sum _ fun k _ ↦ hp_meas k

end Papers.arxiv_2501_02277
