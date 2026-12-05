module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth O. Roberts, Jeffrey S. Rosenthal,
   "Quantifying the Speed-Up from Non-Reversibility in MCMC Tempering Algorithms",
   arXiv:2501.16506, https://arxiv.org/abs/2501.16506. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.Comp
public import TauCeti.Probability.HasLaw
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Double-Birth-Death Markov Chain, Lifting, and Diffusion Volatility

This module formalizes the double-birth-death Markov chain on `ℤ × Bool` (`true` for `+`, `false`
for `-`) from Section 2 (`\label{sec-model}`) of Roberts and Rosenthal (`arXiv:2501.16506`), its
lumping/lifting relation to a symmetric lazy random walk on `ℤ` in the reversible regime `A = B`,
its failure of multi-step lumping when `A ≠ B`, its vertical-horizontal sign-flip symmetry, and
its diffusion volatility parameter `v = (A - B) ^ 2 / C + (A + B)`.

## Main declarations

* `Papers.«arxiv-2501.16506».dbdKernel`: Markov transition kernel of the double-birth-death chain
  on `ℤ × Bool` with parameters `A, B, C : ℝ≥0` (`A + B + C = 1`).
* `Papers.«arxiv-2501.16506».symLazyWalkKernel` and `Papers.«arxiv-2501.16506».fairSignMeasure`:
  lumped symmetric lazy random walk on `ℤ` and fair sign distribution on `Bool`.
* `Papers.«arxiv-2501.16506».map_fst_dbdKernel_comp_prod_fairSignMeasure`,
  `Papers.«arxiv-2501.16506».dbdKernel_comp_prod_fairSignMeasure`,
  `Papers.«arxiv-2501.16506».dbdKernel_pow_comp_prod_fairSignMeasure`,
  `Papers.«arxiv-2501.16506».hasLaw_fst_markovChainLaw_prod_fairSignMeasure`: one-step and
  multi-step trajectory lumping theorems.
* `Papers.«arxiv-2501.16506».not_hasLaw_fst_markovChainLaw_prod_fairSignMeasure_of_ne`:
  counterexample to trajectory lumping when `A ≠ B`.
* `Papers.«arxiv-2501.16506».dbdFlip`, `Papers.«arxiv-2501.16506».markovChainLaw_map_dbdFlip`:
  exact measure-preserving reflection `(i, b) ↦ (-i, !b)` of the double-birth-death chain.
* `Papers.«arxiv-2501.16506».dbdVolatility`, `Papers.«arxiv-2501.16506».dbdVolatility_nonneg`,
  `Papers.«arxiv-2501.16506».dbdVolatility_rev`, `Papers.«arxiv-2501.16506».dbdVolatility_nonrev`:
  diffusion volatility formula and its reversible (`2 * A`) and non-reversible (`A / (1 - A)`)
  specializations.

## Source correspondence

* `nonrevtemp.tex`, Section 2 (`\label{sec-model}`, lines
  152–296): Markov chain transition kernel, lumping remark, and equations `\eqref{vformula}`,
  `\eqref{volrev}`, and `\eqref{volnonrev}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_16506

/-! ### Double-birth-death kernel and symmetric lazy walk lumping -/

private def threeWeight (p₀ p₁ p₂ : ℝ≥0) (k : Fin 3) : ℝ≥0∞ :=
  match k with | 0 => p₀ | 1 => p₁ | 2 => p₂

private def threePMF (p₀ p₁ p₂ : ℝ≥0) (h : p₀ + p₁ + p₂ = 1) : PMF (Fin 3) :=
  PMF.ofFintype (threeWeight p₀ p₁ p₂)
    (by rw [Fin.sum_univ_three]; simp only [threeWeight]; exact_mod_cast h)

private def dbdStep (s : ℤ × Bool) (k : Fin 3) : ℤ × Bool :=
  match s.2, k with
  | true, 0 => (s.1 + 1, true)
  | true, 1 => (s.1 - 1, true)
  | true, 2 => (s.1, false)
  | false, 0 => (s.1 - 1, false)
  | false, 1 => (s.1 + 1, false)
  | false, 2 => (s.1, true)

/-- The double-birth-death Markov transition kernel on `ℤ × Bool` (`true` for `+`, `false` for
`-`) with horizontal step probabilities `A`, `B` and vertical flip probability `C`. -/
def dbdKernel (A B C : ℝ≥0) (hABC : A + B + C = 1) :
    ProbabilityTheory.Kernel (ℤ × Bool) (ℤ × Bool) :=
  ProbabilityTheory.Kernel.ofPMF (fun s ↦ (threePMF A B C hABC).map (dbdStep s))

/-- `dbdKernel` is a Markov kernel whenever `A + B + C = 1`. -/
instance instIsMarkovKernelDbdKernel (A B C : ℝ≥0) (hABC : A + B + C = 1) :
    ProbabilityTheory.IsMarkovKernel (dbdKernel A B C hABC) := by
  unfold dbdKernel; infer_instance

/-- Singleton transition probability of `dbdKernel A B C hABC`. -/
theorem dbdKernel_apply_singleton (A B C : ℝ≥0) (hABC : A + B + C = 1) (s t : ℤ × Bool) :
    dbdKernel A B C hABC s {t} =
      if t.2 = s.2 then
        if t.1 = s.1 + 1 then (if s.2 then (A : ℝ≥0∞) else B)
        else if t.1 = s.1 - 1 then (if s.2 then (B : ℝ≥0∞) else A) else 0
      else if t.1 = s.1 then (C : ℝ≥0∞) else 0 := by
  rcases s with ⟨i, sb⟩; rcases t with ⟨j, tb⟩
  rw [dbdKernel, ProbabilityTheory.Kernel.ofPMF_apply_singleton, PMF.map_apply, tsum_fintype,
    Fin.sum_univ_three]
  simp only [threePMF, PMF.ofFintype_apply]
  rcases eq_or_ne j (i + 1) with hy | h1
  · rw [hy]
    have hn1 : i + 1 ≠ i - 1 := by omega
    have hn2 : i + 1 ≠ i := by omega
    cases sb <;> cases tb <;> simp [dbdStep, threeWeight, hn1, hn2]
  · rcases eq_or_ne j (i - 1) with hy | h2
    · rw [hy]
      have hn1 : i - 1 ≠ i + 1 := by omega
      have hn2 : i - 1 ≠ i := by omega
      cases sb <;> cases tb <;> simp [dbdStep, threeWeight, hn1, hn2]
    · rcases eq_or_ne j i with hy | h3
      · rw [hy]
        have hn1 : i + 1 ≠ i := by omega
        have hn2 : i - 1 ≠ i := by omega
        cases sb <;> cases tb <;> simp [dbdStep, threeWeight, hn1.symm, hn2.symm]
      · cases sb <;> cases tb <;> simp [dbdStep, h1, h2, h3]

@[simp] theorem dbdKernel_apply_true_add_one (A B C : ℝ≥0) (hABC : A + B + C = 1) (i : ℤ) :
    dbdKernel A B C hABC (i, true) {(i + 1, true)} = A := by simp [dbdKernel_apply_singleton]

@[simp] theorem dbdKernel_apply_true_sub_one (A B C : ℝ≥0) (hABC : A + B + C = 1) (i : ℤ) :
    dbdKernel A B C hABC (i, true) {(i - 1, true)} = B := by
  simp [dbdKernel_apply_singleton, show ¬ (i - 1 = i + 1) by omega]

@[simp] theorem dbdKernel_apply_true_false (A B C : ℝ≥0) (hABC : A + B + C = 1) (i : ℤ) :
    dbdKernel A B C hABC (i, true) {(i, false)} = C := by simp [dbdKernel_apply_singleton]

@[simp] theorem dbdKernel_apply_false_sub_one (A B C : ℝ≥0) (hABC : A + B + C = 1) (i : ℤ) :
    dbdKernel A B C hABC (i, false) {(i - 1, false)} = A := by
  simp [dbdKernel_apply_singleton, show ¬ (i - 1 = i + 1) by omega]

@[simp] theorem dbdKernel_apply_false_add_one (A B C : ℝ≥0) (hABC : A + B + C = 1) (i : ℤ) :
    dbdKernel A B C hABC (i, false) {(i + 1, false)} = B := by simp [dbdKernel_apply_singleton]

@[simp] theorem dbdKernel_apply_false_true (A B C : ℝ≥0) (hABC : A + B + C = 1) (i : ℤ) :
    dbdKernel A B C hABC (i, false) {(i, true)} = C := by simp [dbdKernel_apply_singleton]

private def symLazyStep (i : ℤ) (k : Fin 3) : ℤ :=
  match k with | 0 => i + 1 | 1 => i - 1 | 2 => i

/-- The symmetric lazy random walk transition kernel on `ℤ` with step probabilities `(A + B) / 2`
to `i ± 1` and holding probability `C` at `i`. -/
def symLazyWalkKernel (A B C : ℝ≥0) (hABC : A + B + C = 1) : ProbabilityTheory.Kernel ℤ ℤ :=
  ProbabilityTheory.Kernel.ofPMF
    (fun i ↦ (threePMF ((A + B) / 2) ((A + B) / 2) C (by rw [add_halves, hABC])).map
      (symLazyStep i))

/-- `symLazyWalkKernel` is a Markov kernel whenever `A + B + C = 1`. -/
instance instIsMarkovKernelSymLazyWalkKernel (A B C : ℝ≥0) (hABC : A + B + C = 1) :
    ProbabilityTheory.IsMarkovKernel (symLazyWalkKernel A B C hABC) := by
  unfold symLazyWalkKernel; infer_instance

/-- Singleton transition probability of `symLazyWalkKernel A B C hABC`. -/
theorem symLazyWalkKernel_apply_singleton (A B C : ℝ≥0) (hABC : A + B + C = 1) (i j : ℤ) :
    symLazyWalkKernel A B C hABC i {j} =
      if j = i + 1 then (((A + B) / 2 : ℝ≥0) : ℝ≥0∞)
      else if j = i - 1 then (((A + B) / 2 : ℝ≥0) : ℝ≥0∞)
      else if j = i then (C : ℝ≥0∞) else 0 := by
  rw [symLazyWalkKernel, ProbabilityTheory.Kernel.ofPMF_apply_singleton, PMF.map_apply,
    tsum_fintype, Fin.sum_univ_three]
  simp only [threePMF, PMF.ofFintype_apply]
  rcases eq_or_ne j (i + 1) with rfl | h1
  · simp [symLazyStep, threeWeight, show ¬ (i + 1 = i - 1) by omega]
  · rcases eq_or_ne j (i - 1) with rfl | h2
    · simp [symLazyStep, threeWeight, h1]
    · rcases eq_or_ne j i with rfl | h3 <;> simp [symLazyStep, threeWeight, *]

@[simp] theorem symLazyWalkKernel_apply_add_one (A B C : ℝ≥0) (hABC : A + B + C = 1) (i : ℤ) :
    symLazyWalkKernel A B C hABC i {i + 1} = (((A + B) / 2 : ℝ≥0) : ℝ≥0∞) := by
  simp [symLazyWalkKernel_apply_singleton]

@[simp] theorem symLazyWalkKernel_apply_sub_one (A B C : ℝ≥0) (hABC : A + B + C = 1) (i : ℤ) :
    symLazyWalkKernel A B C hABC i {i - 1} = (((A + B) / 2 : ℝ≥0) : ℝ≥0∞) := by
  simp [symLazyWalkKernel_apply_singleton, show ¬ (i - 1 = i + 1) by omega]

@[simp] theorem symLazyWalkKernel_apply_self (A B C : ℝ≥0) (hABC : A + B + C = 1) (i : ℤ) :
    symLazyWalkKernel A B C hABC i {i} = C := by
  simp [symLazyWalkKernel_apply_singleton, show ¬ (i = i + 1) by omega,
    show ¬ (i = i - 1) by omega]

/-- The fair `(1 / 2, 1 / 2)` probability measure on `Bool`. -/
def fairSignMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- `fairSignMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairSignMeasure : IsProbabilityMeasure fairSignMeasure :=
  ⟨by simp [fairSignMeasure, ENNReal.inv_two_add_inv_two]⟩

@[simp] theorem fairSignMeasure_apply_singleton (b : Bool) : fairSignMeasure {b} = 1 / 2 := by
  cases b <;> simp [fairSignMeasure]

private theorem comp_prod_fairSignMeasure_apply_singleton (A B C : ℝ≥0) (hABC : A + B + C = 1)
    (ν : Measure ℤ) (j : ℤ) (b : Bool) :
    (dbdKernel A B C hABC ∘ₘ (ν.prod fairSignMeasure)) {(j, b)} =
      ν {j - 1} * (1 / 2) * (if b then (A : ℝ≥0∞) else B) +
        ν {j + 1} * (1 / 2) * (if b then (B : ℝ≥0∞) else A) +
        ν {j} * (1 / 2) * C := by
  rw [Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _), lintegral_countable']
  simp_rw [mul_comm (dbdKernel A B C hABC _ _)]
  have hsupp : ∀ p : ℤ × Bool, p ∉ ({(j - 1, b), (j + 1, b), (j, !b)} : Finset (ℤ × Bool)) →
      (ν.prod fairSignMeasure) {p} * dbdKernel A B C hABC p {(j, b)} = 0 := by
    rintro ⟨i, sb⟩ hp; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      not_or, not_and] at hp
    rw [dbdKernel_apply_singleton]
    by_cases hsb : b = sb
    · simp [hsb, show ¬ (j = i + 1) from fun h ↦ hp.1 (by omega) hsb.symm,
        show ¬ (j = i - 1) from fun h ↦ hp.2.1 (by omega) hsb.symm]
    · simp [hsb, show ¬ (j = i) from fun h ↦ hp.2.2 h.symm (by cases b <;> cases sb <;> simp_all)]
  rw [tsum_eq_sum hsupp, Finset.sum_insert (by intro h; simp at h; omega),
    Finset.sum_insert (by intro h; simp at h), Finset.sum_singleton]
  have hp : ∀ i s, (ν.prod fairSignMeasure) {(i, s)} = ν {i} * (1 / 2) := fun i s ↦ by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, fairSignMeasure_apply_singleton]
  rw [hp, hp, hp]
  have hj1 : j - 1 + 1 = j := by omega
  have hj2 : j + 1 - 1 = j := by omega
  cases b
  · have hA1 : dbdKernel A B C hABC (j - 1, false) {(j, false)} = B := by
      calc dbdKernel A B C hABC (j - 1, false) {(j, false)}
          = dbdKernel A B C hABC (j - 1, false) {(j - 1 + 1, false)} := by rw [hj1]
        _ = B := dbdKernel_apply_false_add_one A B C hABC (j - 1)
    have hA2 : dbdKernel A B C hABC (j + 1, false) {(j, false)} = A := by
      calc dbdKernel A B C hABC (j + 1, false) {(j, false)}
          = dbdKernel A B C hABC (j + 1, false) {(j + 1 - 1, false)} := by rw [hj2]
        _ = A := dbdKernel_apply_false_sub_one A B C hABC (j + 1)
    rw [hA1, hA2, Bool.not_false, dbdKernel_apply_true_false]; simp; ring
  · have hA1 : dbdKernel A B C hABC (j - 1, true) {(j, true)} = A := by
      calc dbdKernel A B C hABC (j - 1, true) {(j, true)}
          = dbdKernel A B C hABC (j - 1, true) {(j - 1 + 1, true)} := by rw [hj1]
        _ = A := dbdKernel_apply_true_add_one A B C hABC (j - 1)
    have hA2 : dbdKernel A B C hABC (j + 1, true) {(j, true)} = B := by
      calc dbdKernel A B C hABC (j + 1, true) {(j, true)}
          = dbdKernel A B C hABC (j + 1, true) {(j + 1 - 1, true)} := by rw [hj2]
        _ = B := dbdKernel_apply_true_sub_one A B C hABC (j + 1)
    rw [hA1, hA2, Bool.not_true, dbdKernel_apply_false_true]; simp; ring

private theorem symLazyWalkKernel_comp_apply_singleton (A B C : ℝ≥0) (hABC : A + B + C = 1)
    (ν : Measure ℤ) (j : ℤ) :
    (symLazyWalkKernel A B C hABC ∘ₘ ν) {j} =
      ν {j - 1} * (((A + B) / 2 : ℝ≥0) : ℝ≥0∞) +
        ν {j + 1} * (((A + B) / 2 : ℝ≥0) : ℝ≥0∞) + ν {j} * C := by
  rw [Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _), lintegral_countable']
  simp_rw [mul_comm (symLazyWalkKernel A B C hABC _ _)]
  have hsupp : ∀ i : ℤ, i ∉ ({j - 1, j + 1, j} : Finset ℤ) →
      ν {i} * symLazyWalkKernel A B C hABC i {j} = 0 := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [symLazyWalkKernel_apply_singleton, show ¬ (j = i + 1) from fun h ↦ hi.1 (by omega),
      show ¬ (j = i - 1) from fun h ↦ hi.2.1 (by omega),
      show ¬ (j = i) from fun h ↦ hi.2.2 h.symm]
  have hj1 : j - 1 + 1 = j := by omega
  have hj2 : j + 1 - 1 = j := by omega
  rw [tsum_eq_sum hsupp, Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp), Finset.sum_singleton,
    show symLazyWalkKernel A B C hABC (j - 1) {j} = (((A + B) / 2 : ℝ≥0) : ℝ≥0∞) from by
      calc symLazyWalkKernel A B C hABC (j - 1) {j}
          = symLazyWalkKernel A B C hABC (j - 1) {j - 1 + 1} := by rw [hj1]
        _ = _ := symLazyWalkKernel_apply_add_one A B C hABC (j - 1),
    show symLazyWalkKernel A B C hABC (j + 1) {j} = (((A + B) / 2 : ℝ≥0) : ℝ≥0∞) from by
      calc symLazyWalkKernel A B C hABC (j + 1) {j}
          = symLazyWalkKernel A B C hABC (j + 1) {j + 1 - 1} := by rw [hj2]
        _ = _ := symLazyWalkKernel_apply_sub_one A B C hABC (j + 1),
    symLazyWalkKernel_apply_self]
  ring

/-- **One-step horizontal lumping**: starting from `ν₀ × fairSignMeasure`, the first coordinate
after one double-birth-death step has law `symLazyWalkKernel A B C hABC ∘ₘ ν₀`. -/
theorem map_fst_dbdKernel_comp_prod_fairSignMeasure
    (A B C : ℝ≥0) (hABC : A + B + C = 1) (ν₀ : Measure ℤ) :
    ((dbdKernel A B C hABC) ∘ₘ (ν₀.prod fairSignMeasure)).map Prod.fst =
      symLazyWalkKernel A B C hABC ∘ₘ ν₀ := by
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [Measure.map_apply measurable_fst (measurableSet_singleton j),
    show Prod.fst ⁻¹' ({j} : Set ℤ) = {(j, true), (j, false)} from by
      ext ⟨i, b⟩; cases b <;> simp [eq_comm],
    ← Set.singleton_union, measure_union (by simp) (measurableSet_singleton _),
    comp_prod_fairSignMeasure_apply_singleton, comp_prod_fairSignMeasure_apply_singleton,
    symLazyWalkKernel_comp_apply_singleton]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hhalf : (1 / 2 : ℝ≥0∞) * A + (1 / 2 : ℝ≥0∞) * B = (((A + B) / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_add, ENNReal.coe_ofNat,
      one_div, ← mul_add, ENNReal.div_eq_inv_mul]
  have htwo : (1 / 2 : ℝ≥0∞) * ν₀ {j} * C + (1 / 2 : ℝ≥0∞) * ν₀ {j} * C = ν₀ {j} * C := by
    calc _ = ((1 / 2 : ℝ≥0∞) + 1 / 2) * (ν₀ {j} * C) := by ring
      _ = ν₀ {j} * C := by rw [ENNReal.add_halves, one_mul]
  calc ν₀ {j - 1} * (1 / 2) * A + ν₀ {j + 1} * (1 / 2) * B + ν₀ {j} * (1 / 2) * C +
      (ν₀ {j - 1} * (1 / 2) * B + ν₀ {j + 1} * (1 / 2) * A + ν₀ {j} * (1 / 2) * C)
      = ν₀ {j - 1} * ((1 / 2 : ℝ≥0∞) * A + (1 / 2 : ℝ≥0∞) * B) +
          ν₀ {j + 1} * ((1 / 2 : ℝ≥0∞) * A + (1 / 2 : ℝ≥0∞) * B) +
          ((1 / 2 : ℝ≥0∞) * ν₀ {j} * C + (1 / 2 : ℝ≥0∞) * ν₀ {j} * C) := by ring
    _ = _ := by rw [hhalf, htwo]

/-- **One-step product preservation in the reversible case (`A = B`)**: `dbdKernel` preserves
product measures with second marginal `fairSignMeasure`. -/
theorem dbdKernel_comp_prod_fairSignMeasure
    (A B C : ℝ≥0) (hABC : A + B + C = 1) (hAB : A = B)
    (ν₀ : Measure ℤ) :
    dbdKernel A B C hABC ∘ₘ (ν₀.prod fairSignMeasure) =
      (symLazyWalkKernel A B C hABC ∘ₘ ν₀).prod fairSignMeasure := by
  subst hAB; refine Measure.ext_of_singleton fun ⟨j, b⟩ ↦ ?_
  rw [comp_prod_fairSignMeasure_apply_singleton, ← Set.singleton_prod_singleton,
    Measure.prod_prod, fairSignMeasure_apply_singleton, symLazyWalkKernel_comp_apply_singleton,
    show (((A + A) / 2 : ℝ≥0) : ℝ≥0∞) = A from by
      congr 1; rw [← two_mul, mul_div_cancel_left₀ _ (by norm_num)]]
  cases b <;> simp <;> ring

/-- **Multi-step product preservation in the reversible case (`A = B`)**. -/
theorem dbdKernel_pow_comp_prod_fairSignMeasure
    (A B C : ℝ≥0) (hABC : A + B + C = 1) (hAB : A = B)
    (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀] (n : ℕ) :
    (dbdKernel A B C hABC ^ n) ∘ₘ (ν₀.prod fairSignMeasure) =
      ((symLazyWalkKernel A B C hABC ^ n) ∘ₘ ν₀).prod fairSignMeasure := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    change Kernel.id ∘ₘ (ν₀.prod fairSignMeasure) = (Kernel.id ∘ₘ ν₀).prod fairSignMeasure
    rw [Measure.id_comp, Measure.id_comp]
  | succ n ih =>
    have hcomp : ∀ {α : Type} [MeasurableSpace α] (η κ : ProbabilityTheory.Kernel α α)
        (μ : Measure α), (η * κ) ∘ₘ μ = η ∘ₘ (κ ∘ₘ μ) := fun η κ μ ↦ by
      change (η ∘ₖ κ) ∘ₘ μ = η ∘ₘ (κ ∘ₘ μ)
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.lintegral_bind (Kernel.aemeasurable _) (Kernel.measurable_coe _ hs).aemeasurable]
      exact lintegral_congr fun a ↦ by
        rw [Kernel.comp_apply' _ _ _ hs]
    have hmk_pow : ∀ (κ : ProbabilityTheory.Kernel ℤ ℤ) [ProbabilityTheory.IsMarkovKernel κ]
        (k : ℕ), ProbabilityTheory.IsMarkovKernel (κ ^ k) := fun κ _ k ↦ by
      induction k with
      | zero => rw [pow_zero]; exact inferInstanceAs (ProbabilityTheory.IsMarkovKernel Kernel.id)
      | succ k ihk =>
        rw [Nat.add_comm k 1, ProbabilityTheory.Kernel.pow_add, pow_one]
        infer_instance
    have hmk1 : ProbabilityTheory.IsMarkovKernel (symLazyWalkKernel A B C hABC ^ n) :=
      hmk_pow _ n
    have hprob : IsProbabilityMeasure ((symLazyWalkKernel A B C hABC ^ n) ∘ₘ ν₀) :=
      inferInstance
    rw [pow_succ', hcomp (dbdKernel A B C hABC) (dbdKernel A B C hABC ^ n), ih,
      dbdKernel_comp_prod_fairSignMeasure A B C hABC hAB,
      ← hcomp (symLazyWalkKernel A B C hABC) (symLazyWalkKernel A B C hABC ^ n),
      ← pow_succ']

/-- **Full trajectory lumping in the reversible case (`A = B`)**: when started from
`ν₀ × fairSignMeasure`, the horizontal coordinate process `n ↦ (ω n).1` of the double-birth-death
chain is a Markov chain with transition kernel `symLazyWalkKernel A B C hABC` and initial law `ν₀`.
-/
theorem hasLaw_fst_markovChainLaw_prod_fairSignMeasure
    (A B C : ℝ≥0) (hABC : A + B + C = 1) (hAB : A = B)
    (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀] :
    HasLaw (fun ω n ↦ (ω n).1) (markovChainLaw ν₀ (symLazyWalkKernel A B C hABC))
      (markovChainLaw (ν₀.prod fairSignMeasure) (dbdKernel A B C hABC)) := by
  subst hAB
  let P := markovChainLaw (ν₀.prod fairSignMeasure) (dbdKernel A A C hABC)
  have hAA : (((A + A) / 2 : ℝ≥0) : ℝ≥0∞) = A := by
    congr 1; rw [← two_mul, mul_div_cancel_left₀ _ (by norm_num)]
  have hinv : ∀ (n : ℕ) (w : Fin (n + 1) → ℤ) (b : Bool),
      P {ω | (∀ i : Fin (n + 1), (ω i).1 = w i) ∧ (ω n).2 = b} =
        (ν₀ {w 0} * ∏ i : Fin n, symLazyWalkKernel A A C hABC (w i.castSucc) {w i.succ}) *
          fairSignMeasure {b} := by
    intro n
    induction n with
    | zero =>
      intro w b
      rw [show {ω : ℕ → ℤ × Bool | (∀ i : Fin 1, (ω i).1 = w i) ∧ (ω 0).2 = b} =
          (fun ω : ℕ → ℤ × Bool ↦ ω 0) ⁻¹' {(w 0, b)} from by
          ext ω; simp [Fin.forall_fin_one, Prod.ext_iff],
        ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
        markovChainLaw_map_eval_zero, ← Set.singleton_prod_singleton, Measure.prod_prod]
      simp
    | succ n ih =>
      intro w b
      let pre : (ℕ → ℤ × Bool) → (Fin (n + 1) → ℤ × Bool) := fun ω i ↦ ω i.1
      have hpre : Measurable pre := by fun_prop
      let Aset : Set (Fin (n + 1) → ℤ × Bool) := ⋂ i : Fin (n + 1), {p | (p i).1 = w i.castSucc}
      have hAmeas : MeasurableSet Aset := MeasurableSet.iInter fun i ↦
        (measurableSet_singleton (w i.castSucc)).preimage
          (measurable_fst.comp (measurable_pi_apply i))
      have hev : {ω : ℕ → ℤ × Bool | (∀ i : Fin (n + 2), (ω i).1 = w i) ∧ (ω (n + 1)).2 = b} =
          (fun ω ↦ (pre ω, ω (n + 1))) ⁻¹' (Aset ×ˢ {(w (Fin.last (n + 1)), b)}) := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Aset, Set.mem_iInter,
          Set.mem_singleton_iff, Prod.ext_iff, pre]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 i.castSucc, h1 (Fin.last (n + 1)), h2⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨Fin.lastCases h2 (fun i ↦ h1 i), h3⟩⟩
      rw [hev, ← Measure.map_apply (hpre.prodMk (measurable_pi_apply (n + 1)))
        (hAmeas.prod (measurableSet_singleton _)),
        markovChainLaw_map_prefix_succ_eq_compProd,
        Measure.compProd_apply_prod hAmeas (measurableSet_singleton _)]
      simp only [Kernel.comap_apply]
      let Aslice : Bool → Set (Fin (n + 1) → ℤ × Bool) :=
        fun s ↦ Aset ∩ {p | (p (Fin.last n)).2 = s}
      have hAsm : ∀ s, MeasurableSet (Aslice s) := fun s ↦
        hAmeas.inter ((measurableSet_singleton s).preimage
          (measurable_snd.comp (measurable_pi_apply _)))
      have hdisj : Disjoint (Aslice true) (Aslice false) := by
        rw [Set.disjoint_left]; intro p h1 h2
        simp only [Aslice, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
        exact absurd (h1.2.symm.trans h2.2) (by decide)
      have hpiece : ∀ s : Bool, ∫⁻ p in Aslice s,
          dbdKernel A A C hABC (p (Fin.last n)) {(w (Fin.last (n + 1)), b)} ∂(P.map pre) =
          dbdKernel A A C hABC (w (Fin.last n).castSucc, s) {(w (Fin.last (n + 1)), b)} *
            ((ν₀ {w 0} * ∏ i : Fin n,
              symLazyWalkKernel A A C hABC (w i.castSucc.castSucc) {w i.succ.castSucc}) *
              (1 / 2)) := fun s ↦ by
        have hcongr : ∫⁻ p in Aslice s,
            dbdKernel A A C hABC (p (Fin.last n)) {(w (Fin.last (n + 1)), b)} ∂(P.map pre) =
            ∫⁻ _ in Aslice s,
              dbdKernel A A C hABC (w (Fin.last n).castSucc, s) {(w (Fin.last (n + 1)), b)}
              ∂(P.map pre) :=
          setLIntegral_congr_fun (hAsm s) fun p hp ↦ by
            have h1 : (p (Fin.last n)).1 = w (Fin.last n).castSucc := by
              simpa [Aset] using Set.mem_iInter.mp hp.1 (Fin.last n)
            have h2 : (p (Fin.last n)).2 = s := hp.2
            have hp_eq : p (Fin.last n) = (w (Fin.last n).castSucc, s) := Prod.ext h1 h2
            rw [hp_eq]
        rw [hcongr, setLIntegral_const, Measure.map_apply hpre (hAsm s),
          show pre ⁻¹' Aslice s =
            {ω | (∀ i : Fin (n + 1), (ω i).1 = w i.castSucc) ∧ (ω n).2 = s} from by
            ext ω; simp [Aslice, Aset, pre],
          ih (fun i : Fin (n + 1) ↦ w i.castSucc) s, fairSignMeasure_apply_singleton]
        simp
      rw [show Aset = Aslice true ∪ Aslice false from by
          ext p; cases h : (p (Fin.last n)).2 <;> simp [Aslice, h],
        lintegral_union (hAsm false) hdisj, hpiece true, hpiece false,
        Fin.prod_univ_castSucc]
      simp only [Fin.succ_castSucc, Fin.succ_last]
      have hstep :
          dbdKernel A A C hABC (w (Fin.last n).castSucc, true) {(w (Fin.last (n + 1)), b)} *
            (1 / 2) +
          dbdKernel A A C hABC (w (Fin.last n).castSucc, false) {(w (Fin.last (n + 1)), b)} *
            (1 / 2) =
          symLazyWalkKernel A A C hABC (w (Fin.last n).castSucc) {w (Fin.last (n + 1))} *
            fairSignMeasure {b} := by
        let x := w (Fin.last n).castSucc
        let y := w (Fin.last (n + 1))
        change dbdKernel A A C hABC (x, true) {(y, b)} * (1 / 2) +
            dbdKernel A A C hABC (x, false) {(y, b)} * (1 / 2) =
          symLazyWalkKernel A A C hABC x {y} * fairSignMeasure {b}
        have hne2 : ¬ (x + 1 = x) := by omega
        have hne3 : ¬ (x - 1 = x + 1) := by omega
        have hne4 : ¬ (x - 1 = x) := by omega
        have hne5 : ¬ (x = x + 1) := by omega
        have hne6 : ¬ (x = x - 1) := by omega
        rcases eq_or_ne y (x + 1) with hy | h1
        · rw [hy]
          cases b <;> simp [dbdKernel_apply_singleton, symLazyWalkKernel_apply_singleton,
            fairSignMeasure_apply_singleton, hne2]
        · rcases eq_or_ne y (x - 1) with hy | h2
          · rw [hy]
            cases b <;> simp [dbdKernel_apply_singleton, symLazyWalkKernel_apply_singleton,
              fairSignMeasure_apply_singleton, hne3, hne4]
          · rcases eq_or_ne y x with hy | h3
            · rw [hy]
              cases b <;> simp [dbdKernel_apply_singleton,
                fairSignMeasure_apply_singleton, hne5, hne6]
            · cases b <;> simp [dbdKernel_apply_singleton, symLazyWalkKernel_apply_singleton,
                h1, h2, h3]
      calc
        _ = (ν₀ {w 0} * ∏ i : Fin n,
              symLazyWalkKernel A A C hABC (w i.castSucc.castSucc) {w i.succ.castSucc}) *
            (dbdKernel A A C hABC (w (Fin.last n).castSucc, true) {(w (Fin.last (n + 1)), b)} *
              (1 / 2) +
            dbdKernel A A C hABC (w (Fin.last n).castSucc, false) {(w (Fin.last (n + 1)), b)} *
              (1 / 2)) := by ring
        _ = _ := by rw [hstep]; ring
  refine (hasLaw_markovChainLaw_iff_prefixLaw_singleton ν₀ (symLazyWalkKernel A A C hABC)
    (X := fun n (ω : ℕ → ℤ × Bool) ↦ (ω n).1) ?_).2 ?_
  · intro n; exact (measurable_fst.comp (measurable_pi_apply n)).aemeasurable
  · intro n w
    rw [prefixLaw_def, blockLaw_def, Measure.map_apply (by fun_prop) (measurableSet_singleton w)]
    have hmF : MeasurableSet
        {ω : ℕ → ℤ × Bool | (∀ i : Fin (n + 1), (ω i).1 = w i) ∧ (ω n).2 = false} := by
      rw [show {ω : ℕ → ℤ × Bool | (∀ i : Fin (n + 1), (ω i).1 = w i) ∧ (ω n).2 = false} =
          (⋂ i : Fin (n + 1), (fun ω : ℕ → ℤ × Bool ↦ (ω i.1).1) ⁻¹' {w i}) ∩
          ((fun ω : ℕ → ℤ × Bool ↦ (ω n).2) ⁻¹' {false}) from by ext ω; simp]
      exact (MeasurableSet.iInter fun i ↦
        (measurableSet_singleton (w i)).preimage
          (measurable_fst.comp (measurable_pi_apply i.1))).inter
        ((measurableSet_singleton false).preimage (measurable_snd.comp (measurable_pi_apply n)))
    rw [show (fun (ω : ℕ → ℤ × Bool) (i : Fin (n + 1)) ↦ (ω i.1).1) ⁻¹' {w} =
        {ω | (∀ i : Fin (n + 1), (ω i).1 = w i) ∧ (ω n).2 = true} ∪
        {ω | (∀ i : Fin (n + 1), (ω i).1 = w i) ∧ (ω n).2 = false} from by
        ext ω; cases h : (ω n).2 <;> simp [funext_iff, h],
      measure_union (by
        rw [Set.disjoint_left]; rintro ω ⟨_, h1b⟩ ⟨_, h2b⟩
        exact Bool.false_ne_true (h2b.symm.trans h1b)) hmF]
    change P {ω | (∀ i : Fin (n + 1), (ω i).1 = w i) ∧ (ω n).2 = true} +
        P {ω | (∀ i : Fin (n + 1), (ω i).1 = w i) ∧ (ω n).2 = false} = _
    rw [hinv n w true, hinv n w false, fairSignMeasure_apply_singleton,
      fairSignMeasure_apply_singleton, ← mul_add, ENNReal.add_halves, mul_one]

/-- **Counterexample to multi-step horizontal lumping when `A ≠ B`**: for `A = 1 / 2`, `B = 0`,
`C = 1 / 2`, the horizontal projection of the double-birth-death chain does not follow
`symLazyWalkKernel A B C hABC`. -/
theorem not_hasLaw_fst_markovChainLaw_prod_fairSignMeasure_of_ne :
    let A : ℝ≥0 := 1 / 2
    let B : ℝ≥0 := 0
    let C : ℝ≥0 := 1 / 2
    let hABC : A + B + C = 1 := by norm_num
    ¬ HasLaw (fun ω n ↦ (ω n).1)
        (markovChainLaw (Measure.dirac (0 : ℤ)) (symLazyWalkKernel A B C hABC))
        (markovChainLaw ((Measure.dirac (0 : ℤ)).prod fairSignMeasure) (dbdKernel A B C hABC)) := by
  intro A B C hABC hlaw
  let P := markovChainLaw ((Measure.dirac (0 : ℤ)).prod fairSignMeasure) (dbdKernel A B C hABC)
  let Q := markovChainLaw (Measure.dirac (0 : ℤ)) (symLazyWalkKernel A B C hABC)
  let w : Fin 3 → ℤ := ![0, 1, 2]
  let vT : Fin 3 → ℤ × Bool := ![(0, true), (1, true), (2, true)]
  have hQ : (Q.map fun x (i : Fin 3) ↦ x i.1) {w} = 1 / 16 := by
    rw [markovChainLaw_map_prefix_apply_singleton]
    simp only [Fin.prod_univ_two, Fin.isValue, w, Matrix.cons_val_zero,
      symLazyWalkKernel_apply_singleton, A, B]
    norm_num
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  have hP : (P.map fun x (i : Fin 3) ↦ x i.1) {vT} = 1 / 8 := by
    rw [markovChainLaw_map_prefix_apply_singleton, ← Set.singleton_prod_singleton,
      Measure.prod_prod]
    simp only [vT, Matrix.cons_val_zero, fairSignMeasure_apply_singleton, Fin.prod_univ_two,
      Fin.isValue, dbdKernel_apply_singleton, A]
    norm_num
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  have hmap : P.map (fun x (i : Fin 3) ↦ (x i.1).1) = Q.map (fun x (i : Fin 3) ↦ x i.1) := by
    have h1 : Measurable (fun (y : ℕ → ℤ) (i : Fin 3) ↦ y i.1) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
    rw [show (fun (x : ℕ → ℤ × Bool) (i : Fin 3) ↦ (x i.1).1) =
        (fun (y : ℕ → ℤ) (i : Fin 3) ↦ y i.1) ∘ (fun ω n ↦ (ω n).1) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable h1.aemeasurable hlaw.aemeasurable, hlaw.map_eq]
  have hle : (P.map fun x (i : Fin 3) ↦ x i.1) {vT} ≤
      (Q.map fun x (i : Fin 3) ↦ x i.1) {w} := by
    rw [← hmap, Measure.map_apply (by fun_prop) (measurableSet_singleton vT),
      Measure.map_apply (by fun_prop) (measurableSet_singleton w)]
    refine measure_mono fun x hx ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
    ext i; have hxi := congr_fun hx i; fin_cases i <;> exact congrArg Prod.fst hxi
  rw [hP, hQ] at hle
  norm_num [ENNReal.div_eq_inv_mul] at hle

/-! ### Vertical-horizontal sign-flip symmetry -/

/-- Simultaneous reflection `(i, b) ↦ (-i, !b)` of the horizontal coordinate and vertical layer.
-/
def dbdFlip (s : ℤ × Bool) : ℤ × Bool :=
  (-s.1, !s.2)

theorem dbdFlip_def (s : ℤ × Bool) : dbdFlip s = (-s.1, !s.2) := by
  rw [dbdFlip]

@[simp, grind =]
theorem dbdFlip_apply (s : ℤ × Bool) : dbdFlip s = (-s.1, !s.2) := by
  rw [dbdFlip]

theorem dbdFlip_involutive (s : ℤ × Bool) : dbdFlip (dbdFlip s) = s := by
  ext <;> simp [dbdFlip]

theorem measurable_dbdFlip : Measurable dbdFlip :=
  Measurable.of_discrete

/-- `dbdKernel` is equivariant under `dbdFlip`. -/
theorem map_dbdFlip_dbdKernel (A B C : ℝ≥0) (hABC : A + B + C = 1) (s : ℤ × Bool) :
    (dbdKernel A B C hABC s).map dbdFlip = dbdKernel A B C hABC (dbdFlip s) := by
  refine Measure.ext_of_singleton fun t ↦ ?_
  have hpre : dbdFlip ⁻¹' ({t} : Set (ℤ × Bool)) = {dbdFlip t} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, dbdFlip_involutive], fun h ↦ by rw [h, dbdFlip_involutive]⟩
  rw [Measure.map_apply measurable_dbdFlip (measurableSet_singleton t), hpre,
    dbdKernel_apply_singleton, dbdKernel_apply_singleton]
  rcases s with ⟨i, sb⟩; rcases t with ⟨j, tb⟩
  simp only [dbdFlip_apply]
  have hn12 : -i + 1 ≠ -i - 1 := by omega
  have hn21 : -i - 1 ≠ -i + 1 := by omega
  have hn31 : -i ≠ -i + 1 := by omega
  have hn32 : -i ≠ -i - 1 := by omega
  have hp31 : i ≠ i + 1 := by omega
  have hp32 : i ≠ i - 1 := by omega
  by_cases h1 : j = -i + 1 <;> by_cases h2 : j = -i - 1 <;> by_cases h3 : j = -i
  · omega
  · omega
  · omega
  · have hni : -j = i - 1 := by omega
    have hni1 : ¬ (i - 1 = i + 1) := by omega
    rw [hni]
    cases sb <;> cases tb <;> simp [h1, hni1]
  · omega
  · have hni : -j = i + 1 := by omega
    have hni2 : ¬ (-i - 1 = -i + 1) := by omega
    rw [hni]
    cases sb <;> cases tb <;> simp [h2, hni2]
  · have hni : -j = i := by omega
    have hni2 : ¬ (-i = -i - 1) := by omega
    rw [hni]
    cases sb <;> cases tb <;> simp [h3, hni2, hp31, hp32]
  · have hnj1 : ¬ (-j = i + 1) := fun h ↦ h2 (by omega)
    have hnj2 : ¬ (-j = i - 1) := fun h ↦ h1 (by omega)
    have hnj3 : ¬ (-j = i) := fun h ↦ h3 (by omega)
    cases sb <;> cases tb <;> simp [h1, h2, h3, hnj1, hnj2, hnj3]

/-- Pushing forward the double-birth-death Markov chain law along `dbdFlip` yields the
double-birth-death Markov chain law started from `ν.map dbdFlip`. -/
theorem markovChainLaw_map_dbdFlip (A B C : ℝ≥0) (hABC : A + B + C = 1)
    (ν : Measure (ℤ × Bool)) [IsProbabilityMeasure ν] :
    (markovChainLaw ν (dbdKernel A B C hABC)).map (fun ω n ↦ dbdFlip (ω n)) =
      markovChainLaw (ν.map dbdFlip) (dbdKernel A B C hABC) :=
  Measure.markovChainLaw_map_comp ν (dbdKernel A B C hABC) (dbdKernel A B C hABC)
    measurable_dbdFlip (map_dbdFlip_dbdKernel A B C hABC)

/-! ### Diffusion volatility parameter -/

/-- Diffusion volatility parameter `v = (A - B) ^ 2 / C + (A + B)` of the double-birth-death
chain (`\eqref{vformula}`). -/
def dbdVolatility (A B C : ℝ) : ℝ :=
  (A - B) ^ 2 / C + (A + B)

theorem dbdVolatility_def (A B C : ℝ) :
    dbdVolatility A B C = (A - B) ^ 2 / C + (A + B) := by
  rw [dbdVolatility]

@[simp, grind =]
theorem dbdVolatility_apply (A B C : ℝ) :
    dbdVolatility A B C = (A - B) ^ 2 / C + (A + B) := by
  rw [dbdVolatility]

/-- `dbdVolatility A B C` is non-negative when `0 ≤ A`, `0 ≤ B`, and `0 < C`. -/
theorem dbdVolatility_nonneg {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 < C) :
    0 ≤ dbdVolatility A B C := by
  rw [dbdVolatility_apply]
  positivity

/-- In the reversible case `A = B`, `dbdVolatility A B C` simplifies to `2 * A` (`\eqref{volrev}`).
-/
theorem dbdVolatility_rev {A B C : ℝ} (hAB : A = B) :
    dbdVolatility A B C = 2 * A := by
  subst hAB
  simp [dbdVolatility_apply]
  ring

/-- In the maximally non-reversible case `B = 0` and `A + C = 1` with `C ≠ 0`,
`dbdVolatility A B C` simplifies to `A / (1 - A)` (`\eqref{volnonrev}`). -/
theorem dbdVolatility_nonrev {A B C : ℝ} (hB : B = 0) (hAC : A + C = 1) (hC : C ≠ 0) :
    dbdVolatility A B C = A / (1 - A) := by
  subst hB
  have hCA : C = 1 - A := by linarith
  rw [dbdVolatility_apply, hCA]
  have h1A : 1 - A ≠ 0 := hCA ▸ hC
  field_simp
  ring

/-- Strict-positivity variant of `dbdVolatility_nonrev`. -/
theorem dbdVolatility_nonrev_of_pos {A B C : ℝ} (hB : B = 0) (hAC : A + C = 1) (hC : 0 < C) :
    dbdVolatility A B C = A / (1 - A) :=
  dbdVolatility_nonrev hB hAC hC.ne'

end Papers.arxiv_2501_16506

end
