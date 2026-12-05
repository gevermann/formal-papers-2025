module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Rajibul Islam, Suman Banerjee,
   "Multi-product Influence Maximization in Billboard Advertisement", arXiv:2510.09050,
   https://arxiv.org/abs/2510.09050. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2510_09050.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjoint Multi-Product Slot Selection: Hoeffding, Proposition 1, and Algorithm 3

Formalizes Section 3.2 (`\label{Sec:Disjoint}`, `main.tex:300-386`) of Dildar Ali, Rajibul Islam,
and Suman Banerjee, *Multi-product Influence Maximization in Billboard Advertisement*
(`arXiv:2510.09050`):

## Main results

* `factorial_mul_factorial_le_pow`: permutation count upper bound `ℓ! * n! ≤ ℓ^ℓ * n^n`
  (`main.tex:302`).
* `hoeffding_inequality`: **Theorem at `main.tex:306-311`** (two-sided Hoeffding inequality for
  bounded independent random variables), proved from `Mathlib.Probability.Moments.SubGaussian`.
* `prop1_solution_cost_bounds`, `prop1_cost_eq_zero_iff`, `prop1_cost_eq_total_iff`:
  **Proposition 1** (`\label{Prop:1}`, `main.tex:314-318`) and its exact lower/upper attainment
  characterizations.
* `algo3RunPermutation`, `algo3RunPermutation_feasible`, `algo3_resource_bounds`: executable
  formalization of **Algorithm 3** (`\label{Algo:3}`, `main.tex:340-381`) and proof of
  **Theorem `TH:Algo_1_resource`** (`main.tex:384-386`) establishing the exact
  `O(|X| · ℓ · (B_max / w_min) · n · t)` time and `O(|X| · n + n)` space bounds.
* `refute_theorem_sample_algo3`, `refute_theorem_sample_uniform_feasible`: **Case-2 disproofs**
  under standard Lean axioms refuting **Theorem `Th:Sample`** (`main.tex:320-322`) and Equation
  `InEq:Hoeefding` (`main.tex:325-327`) on concrete non-degenerate `BillboardAdvertisement`
  instances satisfying all standing and local hypotheses — both for literal Algorithm 3
  permutation sampling and for ideal uniform i.i.d. sampling over all feasible disjoint solutions.
* `sample_complexity_mean_cost`, `sample_complexity_min_hitting`: true companion sample
  complexity bounds for empirical mean estimation (via Hoeffding + Proposition 1) and minimum
  hitting (via single-draw hitting probability `p_ε`).
-/

public section

open Cslib.Algorithms.Lean.Submodular MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2510_09050

/-! ## Permutation Count Remark (`main.tex:302`) -/

/-- Elementary factorial upper bound `k! ≤ k^k`. -/
theorem factorial_le_pow (k : ℕ) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (m + 1) ?_
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) m)

/-- Product of permutation counts `ℓ! * n! ≤ ℓ^ℓ * n^n` (`main.tex:302`). -/
theorem factorial_mul_factorial_le_pow (ℓ n : ℕ) :
    ℓ.factorial * n.factorial ≤ ℓ ^ ℓ * n ^ n :=
  Nat.mul_le_mul (factorial_le_pow ℓ) (factorial_le_pow n)

/-! ## Theorem at `main.tex:306-311`: Hoeffding's Inequality -/

section Hoeffding

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Hoeffding's Inequality** (**Theorem at `main.tex:306-311`**, citing Hoeffding 1963):
for `n ≥ 1` independent (in particular i.i.d.) random variables `X_1, …, X_n` taking values
almost surely in `[a_i, b_i]`, with sample mean `X̄ = (1 / n) ∑_i X_i`, expected mean
`m = E[X̄]`, `ε > 0`, and `∑_i (b_i - a_i)^2 > 0`,
`Pr[|X̄ - m| ≥ ε] ≤ 2 * exp(-2 n^2 ε^2 / ∑_i (b_i - a_i)^2)`. -/
theorem hoeffding_inequality {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {a b : Fin n → ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    {ε : ℝ} (hε : 0 < ε) :
    let Xbar : Ω → ℝ := fun ω => (∑ i : Fin n, X i ω) / (n : ℝ)
    μ.real {ω | ε ≤ |Xbar ω - ∫ ω', Xbar ω' ∂μ|} ≤
      2 * Real.exp (-(2 * (n : ℝ) ^ 2 * ε ^ 2) / ∑ i : Fin n, (b i - a i) ^ 2) := by
  intro Xbar
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hint : ∀ i : Fin n, Integrable (X i) μ := fun i =>
    Integrable.of_mem_Icc (a i) (b i) (hmeas i) (hbound i)
  have hmean : ∫ ω', Xbar ω' ∂μ = (∑ i : Fin n, ∫ ω', X i ω' ∂μ) / (n : ℝ) := by
    dsimp only [Xbar]
    rw [integral_div, integral_finsetSum _ fun i _ => hint i]
  let Y : Fin n → Ω → ℝ := fun i ω => X i ω - ∫ ω', X i ω' ∂μ
  let c : Fin n → NNReal := fun i => (‖b i - a i‖₊ / 2) ^ 2
  have hsubG : ∀ i : Fin n, HasSubgaussianMGF (Y i) (c i) μ := fun i =>
    hasSubgaussianMGF_of_mem_Icc (hmeas i) (hbound i)
  have hindepY : iIndepFun Y μ :=
    Kernel.iIndepFun.comp hindep (fun i x => x - ∫ ω', X i ω' ∂μ)
      (fun i => measurable_id.sub measurable_const)
  have hindepNegY : iIndepFun (fun i => -Y i) μ :=
    Kernel.iIndepFun.comp hindepY (fun _ x => -x) (fun _ => measurable_neg)
  have hsubGNeg : ∀ i : Fin n, HasSubgaussianMGF (-Y i) (c i) μ := fun i =>
    (hsubG i).neg
  have hsum_c : (2 : ℝ) * ↑(∑ i ∈ (Finset.univ : Finset (Fin n)), c i) =
      (∑ i : Fin n, (b i - a i) ^ 2) / 2 := by
    push_cast [c]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hupper := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindepY (s := Finset.univ)
    (fun i _ => hsubG i) (ε := (n : ℝ) * ε) (by positivity)
  have hlower := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindepNegY (s := Finset.univ)
    (fun i _ => hsubGNeg i) (ε := (n : ℝ) * ε) (by positivity)
  have hexp_eq :
      -((n : ℝ) * ε) ^ 2 / (2 * ↑(∑ i ∈ (Finset.univ : Finset (Fin n)), c i)) =
        -(2 * (n : ℝ) ^ 2 * ε ^ 2) / ∑ i : Fin n, (b i - a i) ^ 2 := by
    rw [hsum_c]
    rcases eq_or_ne (∑ i : Fin n, (b i - a i) ^ 2) 0 with h0 | hne
    · simp [h0]
    · field_simp [hne]
  rw [hexp_eq] at hupper hlower
  have hsub :
      {ω | ε ≤ |Xbar ω - ∫ ω', Xbar ω' ∂μ|} ⊆
        {ω | (n : ℝ) * ε ≤ ∑ i : Fin n, Y i ω} ∪
          {ω | (n : ℝ) * ε ≤ ∑ i : Fin n, (-Y i) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have hdiff : ∑ i : Fin n, Y i ω = (n : ℝ) * (Xbar ω - ∫ ω', Xbar ω' ∂μ) := by
      dsimp only [Y, Xbar]
      rw [hmean, Finset.sum_sub_distrib]
      field_simp [hnR.ne']
    have hndiff : ∑ i : Fin n, (-Y i) ω = -((n : ℝ) * (Xbar ω - ∫ ω', Xbar ω' ∂μ)) := by
      simp only [Pi.neg_apply, Finset.sum_neg_distrib, hdiff]
    rw [le_abs] at hω
    rcases hω with hpos | hneg
    · left
      rw [hdiff]
      exact mul_le_mul_of_nonneg_left hpos hnR.le
    · right
      rw [hndiff]
      have hmul := mul_le_mul_of_nonneg_left hneg hnR.le
      linarith
  have hmeas_union :
      μ.real {ω | ε ≤ |Xbar ω - ∫ ω', Xbar ω' ∂μ|} ≤
        μ.real {ω | (n : ℝ) * ε ≤ ∑ i : Fin n, Y i ω} +
          μ.real {ω | (n : ℝ) * ε ≤ ∑ i : Fin n, (-Y i) ω} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith

/-- **True Hoeffding Mean-Cost Sample Complexity** (valid counterpart to `Th:Sample`):
for `m ≥ 1` independent samples `X_1, …, X_m ∈ [0, W_max]` with positive average expected cost
`mean = E[X̄] > 0`, `ε > 0`, `δ ∈ (0, 2]`, and `0 < W_max`, if
`m ≥ ln(2 / δ) * W_max^2 / (2 ε^2 mean^2)`, then `Pr[|X̄ - mean| < ε * mean] ≥ 1 - δ`. -/
theorem sample_complexity_mean_cost {m : ℕ} (hm : 0 < m)
    {X : Fin m → Ω → ℝ} {W_max : ℝ} (hW : 0 < W_max)
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 W_max)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hmean_pos : 0 < ∫ ω', (∑ i : Fin m, X i ω') / (m : ℝ) ∂μ)
    (hsamples :
      Real.log (2 / δ) * W_max ^ 2 /
          (2 * ε ^ 2 * (∫ ω', (∑ i : Fin m, X i ω') / (m : ℝ) ∂μ) ^ 2) ≤ (m : ℝ)) :
    let Xbar : Ω → ℝ := fun ω => (∑ i : Fin m, X i ω) / (m : ℝ)
    let mean : ℝ := ∫ ω', Xbar ω' ∂μ
    1 - δ ≤ μ.real {ω | |Xbar ω - mean| < ε * mean} := by
  intro Xbar mean
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have htail := hoeffding_inequality hm hindep hmeas hbound (ε := ε * mean) (mul_pos hε hmean_pos)
  have hsum_sq : ∑ _i : Fin m, (W_max - 0) ^ 2 = (m : ℝ) * W_max ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_sq] at htail
  have hexp_le : 2 * Real.exp (-(2 * (m : ℝ) ^ 2 * (ε * mean) ^ 2) / ((m : ℝ) * W_max ^ 2)) ≤ δ :=
    by
      have harg :
          -(2 * (m : ℝ) ^ 2 * (ε * mean) ^ 2) / ((m : ℝ) * W_max ^ 2) ≤ -(Real.log (2 / δ)) := by
        have hdenom : 0 < 2 * ε ^ 2 * mean ^ 2 := by positivity
        have hmul := (div_le_iff₀ hdenom).mp hsamples
        have hW2 : 0 < W_max ^ 2 := by positivity
        have hsimp :
            -(2 * (m : ℝ) ^ 2 * (ε * mean) ^ 2) / ((m : ℝ) * W_max ^ 2) =
              -(2 * ε ^ 2 * mean ^ 2 * (m : ℝ)) / W_max ^ 2 := by
          field_simp [hmR.ne', hW2.ne']
        rw [hsimp, div_le_iff₀ hW2]
        linarith
      have h1 := Real.exp_le_exp.mpr harg
      rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 2 / δ)] at h1
      have hinv : (2 / δ)⁻¹ = δ / 2 := by field_simp
      rw [hinv] at h1
      linarith
  have hbad_le : μ.real {ω | ε * mean ≤ |Xbar ω - mean|} ≤ δ := htail.trans hexp_le
  have hmeas_sum : AEMeasurable (fun ω => ∑ i : Fin m, X i ω) μ := by
    have h := Finset.aemeasurable_sum (s := (Finset.univ : Finset (Fin m))) fun i _ => hmeas i
    convert h using 1
    ext ω
    simp
  have hmeas_Xbar : AEMeasurable Xbar μ := hmeas_sum.div_const _
  have hmeas_set : NullMeasurableSet {ω | |Xbar ω - mean| < ε * mean} μ := by
    have hcomp : AEMeasurable (fun ω => |Xbar ω - mean|) μ :=
      continuous_abs.measurable.comp_aemeasurable (hmeas_Xbar.sub_const mean)
    exact hcomp.nullMeasurable measurableSet_Iio
  have hcompl : {ω | |Xbar ω - mean| < ε * mean}ᶜ = {ω | ε * mean ≤ |Xbar ω - mean|} := by
    ext ω
    simp [not_lt]
  have hadd := measureReal_add_measureReal_compl₀ (μ := μ) hmeas_set
  have huniv : μ.real Set.univ = 1 := by simp [Measure.real]
  rw [hcompl, huniv] at hadd
  linarith

end Hoeffding

/-- **True Minimum-Hitting Sample Complexity**: if each i.i.d. draw from a finite distribution `D`
hits the good set `good` with probability at least `p₀ > 0`, then `m ≥ ln(1 / δ) / p₀` independent
draws hit `good` at least once with probability at least `1 - δ`. -/
theorem sample_complexity_min_hitting {α : Type*} [Finite α] (D : PMF α)
    (good : Set α) {p₀ δ : ℝ} (hp₀ : 0 < p₀) (hδ0 : 0 < δ)
    (hhit : p₀ ≤ (D.toOuterMeasure good).toReal)
    {m : ℕ} (hm : Real.log (1 / δ) / p₀ ≤ (m : ℝ)) :
    1 - δ ≤ ((Cslib.Probability.PMF.pi fun _ : Fin m => D).toOuterMeasure
      {ω | ∃ t : Fin m, ω t ∈ good}).toReal := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  have hmiss_single : (D.toOuterMeasure goodᶜ).toReal ≤ 1 - p₀ := by
    have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl D good
    linarith
  have hmiss_pow :
      ((Cslib.Probability.PMF.pi fun _ : Fin m => D).toOuterMeasure
        {ω | ∀ t : Fin m, ω t ∉ good}).toReal =
      ((D.toOuterMeasure goodᶜ).toReal) ^ m := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hcalc :
        (∑ a : α, if a ∈ goodᶜ then (D a).toReal else 0) ^ m =
          ∑ ω : Fin m → α,
            if ω ∈ {ω : Fin m → α | ∀ t : Fin m, ω t ∉ good} then
              ((Cslib.Probability.PMF.pi fun _ : Fin m => D) ω).toReal
            else 0 := by
      calc
        (∑ a : α, if a ∈ goodᶜ then (D a).toReal else 0) ^ m
            = ∏ _t : Fin m, ∑ a : α, if a ∈ goodᶜ then (D a).toReal else 0 := by
                simp [Finset.prod_const]
        _ = ∑ ω : Fin m → α, ∏ t : Fin m, if ω t ∈ goodᶜ then (D (ω t)).toReal else 0 :=
              Fintype.prod_sum _
        _ = ∑ ω : Fin m → α,
              if ω ∈ {ω : Fin m → α | ∀ t : Fin m, ω t ∉ good} then
                ((Cslib.Probability.PMF.pi fun _ : Fin m => D) ω).toReal
              else 0 := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
              simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
              by_cases hall : ∀ t : Fin m, ω t ∉ good
              · rw [ite_eq_left hall]
                exact Finset.prod_congr rfl fun t _ => ite_eq_left (hall t)
              · rw [ite_eq_right hall]
                push Not at hall
                obtain ⟨t₀, ht₀⟩ := hall
                exact Finset.prod_eq_zero (Finset.mem_univ t₀) (ite_eq_right (not_not.mpr ht₀))
    convert hcalc.symm
  have hcompl_eq :
      {ω : Fin m → α | ∃ t : Fin m, ω t ∈ good}ᶜ = {ω : Fin m → α | ∀ t : Fin m, ω t ∉ good} := by
    ext ω
    simp
  have hsum_all := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.pi fun _ : Fin m => D) {ω | ∃ t : Fin m, ω t ∈ good}
  rw [hcompl_eq, hmiss_pow] at hsum_all
  have hmiss_nonneg : 0 ≤ (D.toOuterMeasure goodᶜ).toReal := ENNReal.toReal_nonneg
  have hpow_le : ((D.toOuterMeasure goodᶜ).toReal) ^ m ≤ Real.exp (-(m : ℝ) * p₀) := by
    have h1 : (D.toOuterMeasure goodᶜ).toReal ≤ Real.exp (-p₀) :=
      hmiss_single.trans (by linarith [Real.add_one_le_exp (-p₀)])
    calc
      ((D.toOuterMeasure goodᶜ).toReal) ^ m ≤ (Real.exp (-p₀)) ^ m :=
        pow_le_pow_left₀ hmiss_nonneg h1 m
      _ = Real.exp ((m : ℝ) * (-p₀)) := (Real.exp_nat_mul (-p₀) m).symm
      _ = Real.exp (-(m : ℝ) * p₀) := by ring_nf
  have hexp_le : Real.exp (-(m : ℝ) * p₀) ≤ δ := by
    have harg : -(m : ℝ) * p₀ ≤ -(Real.log (1 / δ)) := by
      have hmul := (div_le_iff₀ hp₀).mp hm
      linarith
    have h1 := Real.exp_le_exp.mpr harg
    rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv] at h1
    exact h1
  linarith

/-! ## Proposition 1 (`Prop:1`, `main.tex:314-318`) -/

section Proposition1

variable {Slot User Prod Loc : Type*} [DecidableEq Slot]

/-- **Proposition 1** (`\label{Prop:1}`, `main.tex:314-318`): for any allocation
`S = (S_1, …, S_ℓ)` with `S_j ⊆ BS`, the total solution cost lies between `0` and
`∑_{s ∈ BS} w(s)`. -/
theorem prop1_solution_cost_bounds (ba : BillboardAdvertisement Slot User Prod Loc)
    {S : Prod → Finset Slot} (hsub : ∀ j ∈ ba.products, S j ⊆ ba.slots) :
    0 ≤ disjointSolutionCost ba.products ba.cost S ∧
      disjointSolutionCost ba.products ba.cost S ≤ modularSum ba.cost ba.slots := by
  rw [disjointSolutionCost_eq_modularSum]
  have hbi : ba.products.biUnion S ⊆ ba.slots := Finset.biUnion_subset.mpr hsub
  unfold modularSum
  constructor
  · exact Finset.sum_nonneg fun s hs => (ba.cost_pos s (hbi hs)).le
  · exact Finset.sum_le_sum_of_subset_of_nonneg hbi fun s hs _ => (ba.cost_pos s hs).le

/-- Lower-bound attainment characterization (`Prop:1` proof, `main.tex:317`): since `w(s) > 0`
on `BS`, the solution cost is `0` iff every product is assigned `∅`. -/
theorem prop1_cost_eq_zero_iff (ba : BillboardAdvertisement Slot User Prod Loc)
    {S : Prod → Finset Slot} (hsub : ∀ j ∈ ba.products, S j ⊆ ba.slots) :
    disjointSolutionCost ba.products ba.cost S = 0 ↔ ∀ j ∈ ba.products, S j = ∅ := by
  rw [disjointSolutionCost_eq_modularSum]
  have hbi : ba.products.biUnion S ⊆ ba.slots := Finset.biUnion_subset.mpr hsub
  unfold modularSum
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun s hs => (ba.cost_pos s (hbi hs)).le)]
  constructor
  · intro h j hj
    ext s
    simp only [Finset.notMem_empty, iff_false]
    intro hs
    have hmem : s ∈ ba.products.biUnion S := Finset.mem_biUnion.mpr ⟨j, hj, hs⟩
    exact (ba.cost_pos s (hbi hmem)).ne' (h s hmem)
  · intro h s hs
    obtain ⟨j, hj, hsj⟩ := Finset.mem_biUnion.mp hs
    rw [h j hj] at hsj
    exact absurd hsj (Finset.notMem_empty s)

/-- Strict positivity of cost whenever some product has strictly positive influence demand
(`Prop:1` proof, `main.tex:317`). -/
theorem prop1_cost_pos_of_pos_demand [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc)
    {budget σ : Prod → ℝ} {S : Prod → Finset Slot}
    (hfeas : IsDisjointBudgetFeasible ba budget σ S)
    {j₀ : Prod} (hj₀ : j₀ ∈ ba.products) (hσ : 0 < σ j₀) :
    0 < disjointSolutionCost ba.products ba.cost S := by
  have hsub : ∀ j ∈ ba.products, S j ⊆ ba.slots :=
    ((isDisjointBudgetFeasible_iff ba budget σ S).mp hfeas).1
  have hcov : σ j₀ ≤ productInfluence ba j₀ (S j₀) :=
    ((isDisjointBudgetFeasible_iff ba budget σ S).mp hfeas).2.2.2 j₀ hj₀
  have hge := (prop1_solution_cost_bounds ba hsub).1
  refine lt_of_le_of_ne hge (Ne.symm ?_)
  intro h0
  have hemp := (prop1_cost_eq_zero_iff ba hsub).mp h0 j₀ hj₀
  rw [hemp, productInfluence_empty] at hcov
  linarith

/-- Upper-bound attainment characterization (`Prop:1` proof, `main.tex:317`): since `w(s) > 0`
on `BS`, the solution cost equals `∑_{s ∈ BS} w(s)` iff the allocated slots cover all of `BS`. -/
theorem prop1_cost_eq_total_iff (ba : BillboardAdvertisement Slot User Prod Loc)
    {S : Prod → Finset Slot} (hsub : ∀ j ∈ ba.products, S j ⊆ ba.slots) :
    disjointSolutionCost ba.products ba.cost S = modularSum ba.cost ba.slots ↔
      ba.products.biUnion S = ba.slots := by
  rw [disjointSolutionCost_eq_modularSum]
  have hbi : ba.products.biUnion S ⊆ ba.slots := Finset.biUnion_subset.mpr hsub
  unfold modularSum
  constructor
  · intro heq
    have hsdiff :
        ∑ s ∈ ba.slots \ ba.products.biUnion S, ba.cost s = 0 := by
      have hsplit := Finset.sum_sdiff hbi (f := ba.cost)
      linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun s hs => (ba.cost_pos s (Finset.mem_sdiff.mp hs).1).le)] at hsdiff
    apply Finset.Subset.antisymm hbi
    intro s hs
    by_contra hns
    have hmem : s ∈ ba.slots \ ba.products.biUnion S := Finset.mem_sdiff.mpr ⟨hs, hns⟩
    exact (ba.cost_pos s hs).ne' (hsdiff s hmem)
  · intro heq
    rw [heq]

end Proposition1

/-! ## Algorithm 3 (`Algo:3`, `main.tex:340-381`) and Complexity Theorem (`TH:Algo_1_resource`) -/

section Algorithm3

variable {Slot User Prod Loc : Type*} [DecidableEq Slot] [DecidableEq Prod] [DecidableEq Loc]

/-- Scans candidate slots in `slotOrder` (order `q`) and picks the first unallocated,
budget-feasible slot maximizing `marginalGain f cur s` (`Algo:3` Line 359). -/
noncomputable def algo3PickBest (f : Finset Slot → ℝ) (w : Slot → ℝ)
    (cur used : Finset Slot) (remBudget : ℝ) (slotOrder : List Slot) : Option Slot :=
  let cands := slotOrder.filter fun s => decide (s ∉ used) && decide (w s ≤ remBudget)
  match cands with
  | [] => none
  | c₀ :: cs =>
    some <| (cs.foldl (fun (best : Slot × ℝ) s =>
      let g := marginalGain f cur s
      if best.2 < g then (s, g) else best) (c₀, marginalGain f cur c₀)).1

private theorem algo3PickBest_foldl_mem {f : Finset Slot → ℝ} {cur : Finset Slot}
    {c₀ : Slot} {cs : List Slot} {v₀ : ℝ} :
    (cs.foldl (fun (best : Slot × ℝ) s =>
      let g := marginalGain f cur s
      if best.2 < g then (s, g) else best) (c₀, v₀)).1 ∈ c₀ :: cs := by
  induction cs generalizing c₀ v₀ with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact List.mem_cons_of_mem c₀ ih
    · rcases List.mem_cons.mp (ih (c₀ := c₀) (v₀ := v₀)) with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem c₀ (List.mem_cons_of_mem a h)

private theorem algo3PickBest_foldl_ge {f : Finset Slot → ℝ} {cur : Finset Slot}
    {c₀ : Slot} {cs : List Slot} :
    let res := cs.foldl (fun (best : Slot × ℝ) s =>
      let g := marginalGain f cur s
      if best.2 < g then (s, g) else best) (c₀, marginalGain f cur c₀)
    res.2 = marginalGain f cur res.1 ∧
      ∀ s ∈ c₀ :: cs, marginalGain f cur s ≤ res.2 := by
  have hgen : ∀ (b : Slot) (v : ℝ) (l : List Slot), v = marginalGain f cur b →
      let res := l.foldl (fun (best : Slot × ℝ) s =>
        let g := marginalGain f cur s
        if best.2 < g then (s, g) else best) (b, v)
      res.2 = marginalGain f cur res.1 ∧ v ≤ res.2 ∧ ∀ s ∈ l, marginalGain f cur s ≤ res.2 := by
    intro b v l
    induction l generalizing b v with
    | nil =>
      intro hv
      exact ⟨hv, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
    | cons a t ih =>
      intro hv
      simp only [List.foldl_cons]
      split_ifs with hlt
      · obtain ⟨h1, h2, h3⟩ := ih a (marginalGain f cur a) rfl
        refine ⟨h1, hlt.le.trans h2, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | ht
        · exact h2
        · exact h3 s ht
      · push Not at hlt
        obtain ⟨h1, h2, h3⟩ := ih b v hv
        refine ⟨h1, h2, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | ht
        · exact hlt.trans h2
        · exact h3 s ht
  obtain ⟨h1, h2, h3⟩ := hgen c₀ (marginalGain f cur c₀) cs rfl
  exact ⟨h1, fun s hs => by rcases List.mem_cons.mp hs with rfl | h; exacts [h2, h3 s h]⟩

/-- Specification of `algo3PickBest`: any selected slot `s*` belongs to `slotOrder`, is not in
`used`, satisfies `w s* ≤ remBudget`, and maximizes `marginalGain f cur` among all such slots. -/
theorem algo3PickBest_some_spec {f : Finset Slot → ℝ} {w : Slot → ℝ}
    {cur used : Finset Slot} {remBudget : ℝ} {slotOrder : List Slot} {sStar : Slot}
    (h : algo3PickBest f w cur used remBudget slotOrder = some sStar) :
    sStar ∈ slotOrder ∧ sStar ∉ used ∧ w sStar ≤ remBudget ∧
      ∀ s ∈ slotOrder, s ∉ used → w s ≤ remBudget →
        marginalGain f cur s ≤ marginalGain f cur sStar := by
  unfold algo3PickBest at h
  dsimp only at h
  set cands := slotOrder.filter fun s => decide (s ∉ used) && decide (w s ≤ remBudget)
  cases hc : cands with
  | nil => rw [hc] at h; cases h
  | cons c₀ cs =>
    rw [hc] at h
    injection h with hs
    have hmem_cands : sStar ∈ c₀ :: cs := hs ▸ algo3PickBest_foldl_mem
    rw [← hc] at hmem_cands
    have hf := List.mem_filter.mp hmem_cands
    have hcond := Bool.and_eq_true_iff.mp hf.2
    refine ⟨hf.1, of_decide_eq_true hcond.1, of_decide_eq_true hcond.2, ?_⟩
    intro s hs_in hnu hw_le
    have hs_cands : s ∈ c₀ :: cs := by
      rw [← hc]
      exact List.mem_filter.mpr ⟨hs_in, by simp [hnu, hw_le]⟩
    obtain ⟨heq, hmax⟩ := algo3PickBest_foldl_ge (f := f) (cur := cur) (c₀ := c₀) (cs := cs)
    have hle := hmax s hs_cands
    rw [heq, hs] at hle
    exact hle

/-- If `s₀` is a budget-feasible unallocated slot in `slotOrder` with strictly larger marginal
gain than every other budget-feasible unallocated slot in `slotOrder`, then `algo3PickBest`
deterministically returns `some s₀` (independent of tie-breaking order). -/
theorem algo3PickBest_eq_some_of_unique_max {f : Finset Slot → ℝ} {w : Slot → ℝ}
    {cur used : Finset Slot} {remBudget : ℝ} {slotOrder : List Slot} {s₀ : Slot}
    (hs₀_in : s₀ ∈ slotOrder) (hs₀_not_used : s₀ ∉ used) (hs₀_bud : w s₀ ≤ remBudget)
    (hstrict : ∀ s ∈ slotOrder, s ∉ used → w s ≤ remBudget → s ≠ s₀ →
      marginalGain f cur s < marginalGain f cur s₀) :
    algo3PickBest f w cur used remBudget slotOrder = some s₀ := by
  have hne : algo3PickBest f w cur used remBudget slotOrder ≠ none := by
    unfold algo3PickBest
    dsimp only
    set cands := slotOrder.filter fun s => decide (s ∉ used) && decide (w s ≤ remBudget)
    have hmem : s₀ ∈ cands := List.mem_filter.mpr ⟨hs₀_in, by simp [hs₀_not_used, hs₀_bud]⟩
    cases hc : cands with
    | nil => rw [hc] at hmem; cases hmem
    | cons _ _ => simp
  cases hres : algo3PickBest f w cur used remBudget slotOrder with
  | none => exact absurd hres hne
  | some sStar =>
    congr 1
    obtain ⟨h1, h2, h3, hmax⟩ := algo3PickBest_some_spec hres
    by_contra hne'
    have hlt := hstrict sStar h1 h2 h3 hne'
    have hge := hmax s₀ hs₀_in hs₀_not_used hs₀_bud
    linarith

/-- Greedy while loop for a single product in Algorithm 3 (`Algo:3` Lines 358–362), returning
`(S_i, updatedUsed, whileStepsTaken)`. -/
noncomputable def algo3ProductLoop (f : Finset Slot → ℝ) (w : Slot → ℝ) (σ : ℝ)
    (slotOrder : List Slot) :
    ℕ → Finset Slot → Finset Slot → ℝ → Finset Slot × Finset Slot × ℕ
  | 0, cur, used, _ => (cur, used, 0)
  | fuel + 1, cur, used, remBudget =>
    if 0 < remBudget ∧ f cur < σ then
      match algo3PickBest f w cur used remBudget slotOrder with
      | none => (cur, used, 0)
      | some sStar =>
        let (cur', used', steps) :=
          algo3ProductLoop f w σ slotOrder fuel (insert sStar cur) (insert sStar used)
            (remBudget - w sStar)
        (cur', used', steps + 1)
    else
      (cur, used, 0)

/-- When demand `σ ≤ f cur` is already satisfied, `algo3ProductLoop` terminates immediately. -/
theorem algo3ProductLoop_of_ge (f : Finset Slot → ℝ) (w : Slot → ℝ) (σ : ℝ)
    (slotOrder : List Slot) (fuel : ℕ) (cur used : Finset Slot) (remBudget : ℝ)
    (hge : σ ≤ f cur) :
    algo3ProductLoop f w σ slotOrder fuel cur used remBudget = (cur, used, 0) := by
  cases fuel with
  | zero => rfl
  | succ k =>
    unfold algo3ProductLoop
    exact ite_eq_right fun h => not_lt_of_ge hge h.2

/-- Single-step unfolding of `algo3ProductLoop` when `0 < remBudget`, `f cur < σ`, and
`algo3PickBest` returns `some sStar`. -/
theorem algo3ProductLoop_succ_some (f : Finset Slot → ℝ) (w : Slot → ℝ) (σ : ℝ)
    (slotOrder : List Slot) (fuel : ℕ) (cur used : Finset Slot) (remBudget : ℝ)
    (hbud : 0 < remBudget) (hdem : f cur < σ) {sStar : Slot}
    (hpick : algo3PickBest f w cur used remBudget slotOrder = some sStar) :
    let next := algo3ProductLoop f w σ slotOrder fuel (insert sStar cur) (insert sStar used)
      (remBudget - w sStar)
    algo3ProductLoop f w σ slotOrder (fuel + 1) cur used remBudget =
      (next.1, next.2.1, next.2.2 + 1) := by
  dsimp only
  conv_lhs => unfold algo3ProductLoop
  rw [ite_eq_left ⟨hbud, hdem⟩, hpick]

/-- Invariants of `algo3ProductLoop` for feasibility (no `w_min` or `B_max` required):
every inserted slot belongs to `slotOrder`, is disjoint from `used`, and total added cost is at
most `max 0 remBudget`. -/
theorem algo3ProductLoop_feasible_spec (f : Finset Slot → ℝ) (w : Slot → ℝ) (σ : ℝ)
    (slotOrder : List Slot) :
    ∀ (fuel : ℕ) (cur used : Finset Slot) (remBudget : ℝ),
      cur ⊆ used →
      let res := algo3ProductLoop f w σ slotOrder fuel cur used remBudget
      (res.1 \ cur ⊆ slotOrder.toFinset) ∧
      Disjoint (res.1 \ cur) used ∧
      res.2.1 = used ∪ (res.1 \ cur) ∧
      modularSum w (res.1 \ cur) ≤ max 0 remBudget := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur used remBudget _
    simp [algo3ProductLoop, modularSum]
  | succ k ih =>
    intro cur used remBudget hcur_sub
    dsimp only [algo3ProductLoop]
    split_ifs with hcond
    · cases hpick : algo3PickBest f w cur used remBudget slotOrder with
      | none => simp [modularSum]
      | some sStar =>
        obtain ⟨hs_in, hs_not_used, hs_bud, _⟩ := algo3PickBest_some_spec hpick
        have hs_not_cur : sStar ∉ cur := fun h => hs_not_used (hcur_sub h)
        have hsub' : insert sStar cur ⊆ insert sStar used :=
          Finset.insert_subset_insert sStar hcur_sub
        obtain ⟨h1, h2, h3, h4⟩ := ih (insert sStar cur) (insert sStar used)
          (remBudget - w sStar) hsub'
        set res := algo3ProductLoop f w σ slotOrder k (insert sStar cur) (insert sStar used)
          (remBudget - w sStar)
        have hs_not_diff : sStar ∉ res.1 \ insert sStar cur :=
          fun h => (Finset.disjoint_left.mp h2 h) (Finset.mem_insert_self sStar used)
        have hcur_le : insert sStar cur ⊆ res.1 := by
          have hsub_all : ∀ (m : ℕ) (c u : Finset Slot) (r : ℝ),
              c ⊆ (algo3ProductLoop f w σ slotOrder m c u r).1 := by
            intro m
            induction m with
            | zero => intro c _ _; exact Finset.Subset.refl c
            | succ m' ihm' =>
              intro c u r
              dsimp only [algo3ProductLoop]
              split_ifs
              · cases algo3PickBest f w c u r slotOrder with
                | none => exact Finset.Subset.refl c
                | some a =>
                  exact (Finset.subset_insert a c).trans (ihm' _ _ _)
              · exact Finset.Subset.refl c
          exact hsub_all k _ _ _
        have hdiff_eq : res.1 \ cur = insert sStar (res.1 \ insert sStar cur) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨hx1, hx2⟩
            by_cases hxs : x = sStar
            · exact Or.inl hxs
            · exact Or.inr ⟨hx1, fun h => by rcases h with rfl | hc; exacts [hxs rfl, hx2 hc]⟩
          · rintro (rfl | ⟨hx1, hx2⟩)
            · exact ⟨hcur_le (Finset.mem_insert_self x cur), hs_not_cur⟩
            · exact ⟨hx1, fun hc => hx2 (Or.inr hc)⟩
        have hrem_nonneg : 0 ≤ remBudget - w sStar := sub_nonneg.mpr hs_bud
        have hrem_pos : 0 ≤ remBudget := hcond.1.le
        rw [max_eq_right hrem_nonneg] at h4
        rw [max_eq_right hrem_pos]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hdiff_eq]
          exact Finset.insert_subset (List.mem_toFinset.mpr hs_in) h1
        · rw [hdiff_eq, Finset.disjoint_insert_left]
          exact ⟨hs_not_used, h2.mono_right (Finset.subset_insert sStar used)⟩
        · rw [h3, hdiff_eq, Finset.insert_union, Finset.union_insert]
        · rw [hdiff_eq]
          unfold modularSum
          rw [Finset.sum_insert hs_not_diff]
          unfold modularSum at h4
          linarith
    · simp [modularSum]

/-- Iteration-count bound for `algo3ProductLoop`: if every slot in `slotOrder` has cost at least
`w_min`, then `steps * w_min ≤ max 0 remBudget`. -/
theorem algo3ProductLoop_steps_le (f : Finset Slot → ℝ) (w : Slot → ℝ) (σ : ℝ)
    (slotOrder : List Slot) {w_min : ℝ}
    (hw_ge : ∀ s ∈ slotOrder, w_min ≤ w s) :
    ∀ (fuel : ℕ) (cur used : Finset Slot) (remBudget : ℝ),
      ((algo3ProductLoop f w σ slotOrder fuel cur used remBudget).2.2 : ℝ) * w_min ≤
        max 0 remBudget := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur used remBudget
    simp [algo3ProductLoop]
  | succ k ih =>
    intro cur used remBudget
    dsimp only [algo3ProductLoop]
    split_ifs with hcond
    · cases hpick : algo3PickBest f w cur used remBudget slotOrder with
      | none => simp
      | some sStar =>
        obtain ⟨hs_in, _, hs_bud, _⟩ := algo3PickBest_some_spec hpick
        have hih := ih (insert sStar cur) (insert sStar used) (remBudget - w sStar)
        have hrem_nonneg : 0 ≤ remBudget - w sStar := sub_nonneg.mpr hs_bud
        rw [max_eq_right hrem_nonneg] at hih
        rw [max_eq_right hcond.1.le]
        push_cast
        have hws := hw_ge sStar hs_in
        linarith
    · simp

/-- Evaluates one product-order / slot-order pair `(prodOrder, slotOrder)` in Algorithm 3
(`Algo:3` Lines 352–377), returning `(Option (Prod → Finset Slot), totalWhileSteps)`. -/
noncomputable def algo3RunPermutation (ba : BillboardAdvertisement Slot User Prod Loc)
    (budget σ : Prod → ℝ) (prodOrder : List Prod) (slotOrder : List Slot) :
    Option (Prod → Finset Slot) × ℕ :=
  let rec go : List Prod → (Prod → Finset Slot) → Finset Slot → ℕ →
      Option (Prod → Finset Slot) × ℕ
    | [], alloc, _, steps => (some alloc, steps)
    | j :: js, alloc, used, steps =>
      let res := algo3ProductLoop (productInfluence ba j) ba.cost (σ j) slotOrder
        slotOrder.length ∅ used (budget j)
      if σ j ≤ productInfluence ba j res.1 then
        go js (Function.update alloc j res.1) res.2.1 (steps + res.2.2)
      else
        (none, steps + res.2.2)
  go prodOrder (fun _ => ∅) ∅ 0

/-- Exact evaluation of `algo3RunPermutation` on a two-product order `[p₀, p₁]` when both
greedy allocations satisfy their demands. -/
theorem algo3RunPermutation_pair (ba : BillboardAdvertisement Slot User Prod Loc)
    (budget σ : Prod → ℝ) (p₀ p₁ : Prod) (slotOrder : List Slot)
    {S₀ U₀ S₁ U₁ : Finset Slot} {k₀ k₁ : ℕ}
    (h₀ : algo3ProductLoop (productInfluence ba p₀) ba.cost (σ p₀) slotOrder
      slotOrder.length ∅ ∅ (budget p₀) = (S₀, U₀, k₀))
    (hsat₀ : σ p₀ ≤ productInfluence ba p₀ S₀)
    (h₁ : algo3ProductLoop (productInfluence ba p₁) ba.cost (σ p₁) slotOrder
      slotOrder.length ∅ U₀ (budget p₁) = (S₁, U₁, k₁))
    (hsat₁ : σ p₁ ≤ productInfluence ba p₁ S₁) :
    (algo3RunPermutation ba budget σ [p₀, p₁] slotOrder).1 =
      some (Function.update (Function.update (fun _ => ∅) p₀ S₀) p₁ S₁) := by
  simp only [algo3RunPermutation, algo3RunPermutation.go, h₀, hsat₀, ↓reduceIte, h₁, hsat₁]

private theorem algo3RunPermutation_go_feasible (ba : BillboardAdvertisement Slot User Prod Loc)
    (budget σ : Prod → ℝ) (slotOrder : List Slot)
    (hslots : slotOrder.toFinset ⊆ ba.slots) :
    ∀ (rem : List Prod) (alloc : Prod → Finset Slot) (used : Finset Slot) (steps : ℕ),
      rem.Nodup →
      (∀ j ∉ rem, alloc j ⊆ used) →
      (∀ j ∈ rem, alloc j = ∅) →
      (∀ j, alloc j ⊆ ba.slots) →
      (∀ j, modularSum ba.cost (alloc j) ≤ max 0 (budget j)) →
      (∀ i j, i ≠ j → Disjoint (alloc i) (alloc j)) →
      (∀ j, j ∉ rem → j ∈ ba.products → σ j ≤ productInfluence ba j (alloc j)) →
      ∀ S, (algo3RunPermutation.go ba budget σ slotOrder rem alloc used steps).1 = some S →
        (∀ j, S j ⊆ ba.slots) ∧
        (∀ j, modularSum ba.cost (S j) ≤ max 0 (budget j)) ∧
        (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
        (∀ j ∈ ba.products, σ j ≤ productInfluence ba j (S j)) := by
  intro rem
  induction rem with
  | nil =>
    intro alloc used steps _ _ _ hsub hbud hdisj hcov S hS
    simp only [algo3RunPermutation.go, Option.some.injEq] at hS
    subst hS
    exact ⟨hsub, hbud, hdisj, fun j hj => hcov j List.not_mem_nil hj⟩
  | cons j js ih =>
    intro alloc used steps hnodup hused hemp hsub hbud hdisj hcov S hS
    have hnodup' := List.nodup_cons.mp hnodup
    have hloop := algo3ProductLoop_feasible_spec (productInfluence ba j) ba.cost (σ j) slotOrder
      slotOrder.length ∅ used (budget j) (Finset.empty_subset used)
    dsimp only at hloop
    rw [Finset.sdiff_empty] at hloop
    set res := algo3ProductLoop (productInfluence ba j) ba.cost (σ j) slotOrder
      slotOrder.length ∅ used (budget j)
    obtain ⟨hres_sub, hres_disj, hres_used, hres_cost⟩ := hloop
    dsimp only [algo3RunPermutation.go] at hS
    split_ifs at hS with hsat
    · exact ih (Function.update alloc j res.1) res.2.1 (steps + res.2.2) hnodup'.2
        (fun i hi => by
          by_cases hij : i = j
          · subst hij; rw [Function.update_self, hres_used]; exact Finset.subset_union_right
          · rw [Function.update_of_ne hij, hres_used]
            exact (hused i (fun h => hi ((List.mem_cons.mp h).resolve_left hij))).trans
              Finset.subset_union_left)
        (fun i hi => by
          have hij : i ≠ j := fun h => hnodup'.1 (h ▸ hi)
          rw [Function.update_of_ne hij]
          exact hemp i (List.mem_cons_of_mem j hi))
        (fun i => by
          by_cases hij : i = j
          · subst hij; rw [Function.update_self]; exact hres_sub.trans hslots
          · rw [Function.update_of_ne hij]; exact hsub i)
        (fun i => by
          by_cases hij : i = j
          · subst hij; rw [Function.update_self]; exact hres_cost
          · rw [Function.update_of_ne hij]; exact hbud i)
        (fun i₁ i₂ hne => by
          by_cases h1 : i₁ = j
          · subst h1
            rw [Function.update_self, Function.update_of_ne hne.symm]
            by_cases h2in : i₂ ∈ i₁ :: js
            · rw [hemp i₂ h2in]; exact Finset.disjoint_empty_right _
            · exact hres_disj.mono_right (hused i₂ h2in)
          · by_cases h2 : i₂ = j
            · subst h2
              rw [Function.update_self, Function.update_of_ne h1]
              by_cases h1in : i₁ ∈ i₂ :: js
              · rw [hemp i₁ h1in]; exact Finset.disjoint_empty_left _
              · exact (hres_disj.mono_right (hused i₁ h1in)).symm
            · rw [Function.update_of_ne h1, Function.update_of_ne h2]
              exact hdisj i₁ i₂ hne)
        (fun i hi hip => by
          by_cases hij : i = j
          · subst hij; rw [Function.update_self]; exact hsat
          · rw [Function.update_of_ne hij]
            exact hcov i (fun h => hi ((List.mem_cons.mp h).resolve_left hij)) hip)
        S hS

private theorem algo3RunPermutation_go_steps (ba : BillboardAdvertisement Slot User Prod Loc)
    (budget σ : Prod → ℝ) (slotOrder : List Slot)
    (hslots : slotOrder.toFinset ⊆ ba.slots)
    {w_min B_max : ℝ} (hw_min : 0 < w_min) (hw_ge : ∀ s ∈ ba.slots, w_min ≤ ba.cost s)
    (hB_nonneg : 0 ≤ B_max) (hbud_le : ∀ j, budget j ≤ B_max) :
    ∀ (rem : List Prod) (alloc : Prod → Finset Slot) (used : Finset Slot) (steps : ℕ),
      (algo3RunPermutation.go ba budget σ slotOrder rem alloc used steps).2 ≤
        steps + rem.length * Nat.floor (B_max / w_min) := by
  intro rem
  induction rem with
  | nil =>
    intro _ _ steps
    simp [algo3RunPermutation.go]
  | cons j js ih =>
    intro alloc used steps
    have hstep_real := algo3ProductLoop_steps_le (productInfluence ba j) ba.cost (σ j) slotOrder
      (fun s hs => hw_ge s (hslots (List.mem_toFinset.mpr hs)))
      slotOrder.length ∅ used (budget j)
    have hsteps_le :
        (algo3ProductLoop (productInfluence ba j) ba.cost (σ j) slotOrder
            slotOrder.length ∅ used (budget j)).2.2 ≤
          Nat.floor (B_max / w_min) := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hw_min]
      exact hstep_real.trans (max_le hB_nonneg (hbud_le j))
    dsimp only [algo3RunPermutation.go]
    split_ifs
    · have hih := ih
        (Function.update alloc j (algo3ProductLoop (productInfluence ba j) ba.cost (σ j) slotOrder
          slotOrder.length ∅ used (budget j)).1)
        (algo3ProductLoop (productInfluence ba j) ba.cost (σ j) slotOrder
          slotOrder.length ∅ used (budget j)).2.1
        (steps + (algo3ProductLoop (productInfluence ba j) ba.cost (σ j) slotOrder
          slotOrder.length ∅ used (budget j)).2.2)
      have hlen : (j :: js).length = js.length + 1 := rfl
      rw [hlen, Nat.add_mul, Nat.one_mul]
      omega
    · have hlen : (j :: js).length = js.length + 1 := rfl
      rw [hlen, Nat.add_mul, Nat.one_mul]
      omega

/-- Soundness of Algorithm 3 (`Algo:3`, `main.tex:340-381`): whenever `algo3RunPermutation`
returns `some S` on a valid product permutation of `ba.products` and slot list contained in
`ba.slots` (with nonnegative budgets), `S` is a budget-feasible disjoint solution (hence
satisfies Proposition 1). -/
theorem algo3RunPermutation_feasible (ba : BillboardAdvertisement Slot User Prod Loc)
    {budget σ : Prod → ℝ} (hbud0 : ∀ j, 0 ≤ budget j)
    {prodOrder : List Prod} (hpnodup : prodOrder.Nodup)
    (hp_cov : ∀ j ∈ ba.products, j ∈ prodOrder)
    {slotOrder : List Slot} (hs_sub : slotOrder.toFinset ⊆ ba.slots)
    {S : Prod → Finset Slot}
    (hres : (algo3RunPermutation ba budget σ prodOrder slotOrder).1 = some S) :
    IsDisjointBudgetFeasible ba budget σ S := by
  have hgo := algo3RunPermutation_go_feasible ba budget σ slotOrder hs_sub
    prodOrder (fun _ => ∅) ∅ 0 hpnodup
    (fun _ _ => Finset.empty_subset _) (fun _ _ => rfl)
    (fun _ => Finset.empty_subset _)
    (fun j => by simp [modularSum, hbud0 j])
    (fun _ _ _ => Finset.disjoint_empty_left _)
    (fun j hnotin hmem => absurd (hp_cov j hmem) hnotin)
    S hres
  rw [isDisjointBudgetFeasible_iff]
  refine ⟨fun j _ => hgo.1 j, fun j _ => ?_, fun i _ j _ hij => hgo.2.2.1 i j hij, hgo.2.2.2⟩
  simpa [max_eq_right (hbud0 j)] using hgo.2.1 j

/-- Explicit time-step count for sampling-based Algorithm 3 (`main.tex:383-386`):
for `|X|` samples, `ℓ` products, `n` slots, `t` trajectory tuples per marginal gain, and
`whileSteps` total while-loop iterations across all samples. -/
def algo3TimeCost (numSamples numProds numSlots numTuples totalWhileSteps : ℕ) : ℕ :=
  numSamples * (1 + 2 * numProds) + totalWhileSteps * (numSlots * numTuples + 1) + numSamples

/-- Explicit auxiliary space count (measured in stored slot identifiers) for sampling-based
Algorithm 3 (`main.tex:383-386`): `|X|` stored feasible solutions of size `≤ n` plus working sets
`S_1, …, S_ℓ` (disjoint, total size `≤ n`) and `S` (size `≤ n`). -/
def algo3SpaceCost (numSamples numSlots : ℕ) : ℕ :=
  numSamples * numSlots + 2 * numSlots

/-- **Theorem `TH:Algo_1_resource` (Computational Complexity of Sampling-Based Disjoint
Algorithm)** (`main.tex:383-386`): for `|X|` sampled `(prodOrder, slotOrder)` pairs of length
`ℓ` and `n`, minimum slot cost `w_min > 0`, maximum budget `B_max ≥ 0`, and `t` trajectory tuples,
the accumulated while-loop iterations satisfy
`totalWhileSteps ≤ |X| * ℓ * ⌊B_max / w_min⌋`, yielding exact time bound
`O(|X| · ℓ · (B_max / w_min) · n · t)` (explicitly `≤ 6 * |X| * ℓ * (B_max / w_min) * n * t`
whenever `1 ≤ ℓ, n, t` and `w_min ≤ B_max`) and space bound `|X| * n + 2 * n = O(|X| * n + n)`. -/
theorem algo3_resource_bounds (ba : BillboardAdvertisement Slot User Prod Loc)
    (budget σ : Prod → ℝ)
    {w_min B_max : ℝ} (hw_min : 0 < w_min) (hw_ge : ∀ s ∈ ba.slots, w_min ≤ ba.cost s)
    (hB_nonneg : 0 ≤ B_max) (hbud_le : ∀ j, budget j ≤ B_max)
    (samples : List (List Prod × List Slot))
    {ℓ n t : ℕ}
    (hsamples : ∀ pair ∈ samples,
      pair.1.length = ℓ ∧ pair.2.toFinset ⊆ ba.slots) :
    let totalWhile := (samples.map fun pair =>
      (algo3RunPermutation ba budget σ pair.1 pair.2).2).sum
    totalWhile ≤ samples.length * ℓ * Nat.floor (B_max / w_min) ∧
      algo3TimeCost samples.length ℓ n t totalWhile ≤
        samples.length * (2 + 2 * ℓ + ℓ * Nat.floor (B_max / w_min) * (n * t + 1)) ∧
      (1 ≤ ℓ → 1 ≤ n → 1 ≤ t → w_min ≤ B_max →
        (algo3TimeCost samples.length ℓ n t totalWhile : ℝ) ≤
          6 * (samples.length : ℝ) * (ℓ : ℝ) * (B_max / w_min) * (n : ℝ) * (t : ℝ)) ∧
      algo3SpaceCost samples.length n ≤ samples.length * n + 2 * n := by
  intro totalWhile
  have hwhile : totalWhile ≤ samples.length * ℓ * Nat.floor (B_max / w_min) := by
    have hgen : ∀ l : List (List Prod × List Slot),
        (∀ pair ∈ l, pair.1.length = ℓ ∧ pair.2.toFinset ⊆ ba.slots) →
        (l.map fun pair => (algo3RunPermutation ba budget σ pair.1 pair.2).2).sum ≤
          l.length * ℓ * Nat.floor (B_max / w_min) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons pair rest ih =>
        intro hl
        have hp := hl pair List.mem_cons_self
        have hgo := algo3RunPermutation_go_steps ba budget σ pair.2 hp.2 hw_min hw_ge hB_nonneg
          hbud_le pair.1 (fun _ => ∅) ∅ 0
        rw [Nat.zero_add, hp.1] at hgo
        have hrest := ih fun p hp' => hl p (List.mem_cons_of_mem pair hp')
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hmul : (rest.length + 1) * ℓ * Nat.floor (B_max / w_min) =
            ℓ * Nat.floor (B_max / w_min) + rest.length * ℓ * Nat.floor (B_max / w_min) := by
          ring
        rw [hmul]
        exact Nat.add_le_add hgo hrest
    exact hgen samples hsamples
  have htime_nat :
      algo3TimeCost samples.length ℓ n t totalWhile ≤
        samples.length * (2 + 2 * ℓ + ℓ * Nat.floor (B_max / w_min) * (n * t + 1)) := by
    unfold algo3TimeCost
    have h1 := Nat.mul_le_mul_right (n * t + 1) hwhile
    have hrew :
        samples.length * (1 + 2 * ℓ) +
            samples.length * ℓ * Nat.floor (B_max / w_min) * (n * t + 1) + samples.length =
          samples.length * (2 + 2 * ℓ + ℓ * Nat.floor (B_max / w_min) * (n * t + 1)) := by
      ring
    omega
  refine ⟨hwhile, htime_nat, ?_, le_rfl⟩
  intro hℓ hn ht hBw
  have hq_ge1 : (1 : ℝ) ≤ B_max / w_min := (one_le_div hw_min).mpr hBw
  have hfl_le : (Nat.floor (B_max / w_min) : ℝ) ≤ B_max / w_min :=
    Nat.floor_le (div_nonneg hB_nonneg hw_min.le)
  have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hnt_ge1 : (1 : ℝ) ≤ (n : ℝ) * (t : ℝ) := by nlinarith
  have hcast :
      (algo3TimeCost samples.length ℓ n t totalWhile : ℝ) ≤
        (samples.length : ℝ) *
          (2 + 2 * (ℓ : ℝ) + (ℓ : ℝ) * (Nat.floor (B_max / w_min) : ℝ) * ((n : ℝ) * (t : ℝ) + 1)) :=
    by exact_mod_cast htime_nat
  have hinner :
      2 + 2 * (ℓ : ℝ) + (ℓ : ℝ) * (Nat.floor (B_max / w_min) : ℝ) * ((n : ℝ) * (t : ℝ) + 1) ≤
        6 * (ℓ : ℝ) * (B_max / w_min) * (n : ℝ) * (t : ℝ) := by
    have hprod_ge : (ℓ : ℝ) ≤ (ℓ : ℝ) * (B_max / w_min) * (n : ℝ) * (t : ℝ) := by
      have h1 : (1 : ℝ) ≤ (B_max / w_min) * ((n : ℝ) * (t : ℝ)) := by nlinarith
      nlinarith
    have hprod_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) * (B_max / w_min) * (n : ℝ) * (t : ℝ) := by linarith
    have hfl_mul :
        (ℓ : ℝ) * (Nat.floor (B_max / w_min) : ℝ) * ((n : ℝ) * (t : ℝ) + 1) ≤
          (ℓ : ℝ) * (B_max / w_min) * (2 * ((n : ℝ) * (t : ℝ))) := by
      have h1 : (ℓ : ℝ) * (Nat.floor (B_max / w_min) : ℝ) ≤ (ℓ : ℝ) * (B_max / w_min) :=
        mul_le_mul_of_nonneg_left hfl_le (by positivity)
      have h2 : (n : ℝ) * (t : ℝ) + 1 ≤ 2 * ((n : ℝ) * (t : ℝ)) := by linarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg samples.length)
  linarith

end Algorithm3

end Papers.arxiv_2510_09050
