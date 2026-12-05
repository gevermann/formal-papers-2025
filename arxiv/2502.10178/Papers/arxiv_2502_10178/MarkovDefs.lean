module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Nived Rajaraman, Xiuying
   Wei, Kannan Ramchandran, Razvan Pascanu, Caglar Gulcehre, Michael Gastpar, Ashok Vardhan
   Makkuva, "From Markov to Laplace: How Mamba In-Context Learns Markov Chains",
   arXiv:2502.10178 (v2), https://arxiv.org/abs/2502.10178v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Combinatorics.SubsetSumEntropy
public import PaperLib.Statistics.Sequential.InformationBound
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Process.MarkovChain

/-!
# Markov Chain Priors, Counts, and Laplacian Smoothing

Formalizes the data-generating model and Laplacian smoothing estimator from *From Markov to
Laplace: How Mamba In-Context Learns Markov Chains* (`arXiv:2502.10178v2`): binary contexts,
transition/context counts, the add-`β` Laplacian smoothing estimator, the product Dirichlet prior
`Dir(β · 1)`, the infinite-path Markov law via `TauCeti.Probability.markovChainLaw`, and
finite-horizon sequence probability mass functions.

## Main declarations

- Binary contexts, transition/context counts, and Laplacian smoothing: `contextAt`, `lastContext`,
  `firstContext`, `transitionCount`, `contextCount`, `contextCount_eq_card`, `laplacianProb`,
  `laplacianProb_pos`, `laplacianProb_sum`, `laplacianProb_lt_one`, `laplacianProb_false_eq`,
  `binaryKLDiv_eq_discreteKLDiv`.
- Random Markov chain priors and sequence laws: `dirichletKernelPrior`,
  `isProbabilityMeasure_dirichletKernelPrior`, `shiftContext`, `boolWeight`,
  `boolWeight_eq_of_mem_Icc`, `bernoulliPMF_apply_eq`, `markovOrderKernel`, `orderKChainLaw`,
  `extractPrefix`, `markovSeqWeight`, `sum_markovSeqWeight`, `markovSeqPMF`.

## Source correspondence

From `arXiv:2502.10178`:
- `background.tex`: order-`k` binary Markov chain model and
  product Dirichlet prior `Dir(β · 1)`.
- `background.tex`: add-`β` Laplacian
  smoothing estimator.

## Formalization notes

None in this module; see `Papers/arxiv_2502_10178/README.md` (`## Formalization Notes`) for
notes on `theory.tex` and `appendix.tex`.
-/

public section

namespace Papers.arxiv_2502_10178

open MeasureTheory ProbabilityTheory

/-! ### Binary contexts, transition counts, and Laplacian smoothing -/

/-- Length-`k` binary context immediately preceding index `i` in `x : Fin t → Bool`. -/
def contextAt (k t : ℕ) (x : Fin t → Bool) (i : ℕ) (hik : k ≤ i) (hit : i < t) :
    Fin k → Bool :=
  fun j ↦ x ⟨i - k + j.1, by omega⟩

lemma contextAt_def (k t : ℕ) (x : Fin t → Bool) (i : ℕ) (hik : k ≤ i) (hit : i < t) :
    contextAt k t x i hik hit = fun j ↦ x ⟨i - k + j.1, by omega⟩ := by rfl

@[simp]
lemma contextAt_apply (k t : ℕ) (x : Fin t → Bool) (i : ℕ) (hik : k ≤ i) (hit : i < t)
    (j : Fin k) :
    contextAt k t x i hik hit j = x ⟨i - k + j.1, by omega⟩ := by rfl

/-- Trailing length-`k` context of `x : Fin t → Bool` when `k ≤ t`. -/
def lastContext (k t : ℕ) (hk : k ≤ t) (x : Fin t → Bool) : Fin k → Bool :=
  fun j ↦ x ⟨t - k + j.1, by omega⟩

lemma lastContext_def (k t : ℕ) (hk : k ≤ t) (x : Fin t → Bool) :
    lastContext k t hk x = fun j ↦ x ⟨t - k + j.1, by omega⟩ := by rfl

@[simp]
lemma lastContext_apply (k t : ℕ) (hk : k ≤ t) (x : Fin t → Bool) (j : Fin k) :
    lastContext k t hk x j = x ⟨t - k + j.1, by omega⟩ := by rfl

/-- Initial length-`k` context of `x : Fin t → Bool` when `k ≤ t`. -/
def firstContext (k t : ℕ) (hk : k ≤ t) (x : Fin t → Bool) : Fin k → Bool :=
  fun j ↦ x ⟨j.1, by omega⟩

lemma firstContext_def (k t : ℕ) (hk : k ≤ t) (x : Fin t → Bool) :
    firstContext k t hk x = fun j ↦ x ⟨j.1, by omega⟩ := by rfl

@[simp]
lemma firstContext_apply (k t : ℕ) (hk : k ≤ t) (x : Fin t → Bool) (j : Fin k) :
    firstContext k t hk x j = x ⟨j.1, by omega⟩ := by rfl

/-- Number of transitions in `x : Fin t → Bool` from context `u : Fin k → Bool` to bit `b`. -/
def transitionCount (k t : ℕ) (x : Fin t → Bool) (u : Fin k → Bool) (b : Bool) : ℕ :=
  Finset.card (Finset.univ.filter fun i : Fin t ↦
    ∃ h : k ≤ i.1, contextAt k t x i.1 h i.2 = u ∧ x i = b)

lemma transitionCount_def (k t : ℕ) (x : Fin t → Bool) (u : Fin k → Bool) (b : Bool) :
    transitionCount k t x u b =
      Finset.card (Finset.univ.filter fun i : Fin t ↦
        ∃ h : k ≤ i.1, contextAt k t x i.1 h i.2 = u ∧ x i = b) := by rfl

/-- Total number of transitions in `x : Fin t → Bool` out of context `u : Fin k → Bool`. -/
def contextCount (k t : ℕ) (x : Fin t → Bool) (u : Fin k → Bool) : ℕ :=
  transitionCount k t x u false + transitionCount k t x u true

lemma contextCount_def (k t : ℕ) (x : Fin t → Bool) (u : Fin k → Bool) :
    contextCount k t x u = transitionCount k t x u false + transitionCount k t x u true := by rfl

/-- The `contextCount` equals the cardinality of indices `i ≥ k` whose preceding context is `u`. -/
lemma contextCount_eq_card (k t : ℕ) (x : Fin t → Bool) (u : Fin k → Bool) :
    contextCount k t x u = Finset.card (Finset.univ.filter fun i : Fin t ↦
      ∃ h : k ≤ i.1, contextAt k t x i.1 h i.2 = u) := by
  classical
  rw [contextCount_def, transitionCount_def, transitionCount_def]
  set s := Finset.univ.filter fun i : Fin t ↦ ∃ h : k ≤ i.1, contextAt k t x i.1 h i.2 = u
  have hpart :
      s = (s.filter fun i : Fin t ↦ x i = false) ∪ (s.filter fun i : Fin t ↦ x i = true) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter]
    cases x i <;> simp
  have hdisj : Disjoint (s.filter fun i : Fin t ↦ x i = false)
      (s.filter fun i : Fin t ↦ x i = true) := by
    rw [Finset.disjoint_left]
    intro i hi0 hi1
    simp only [Finset.mem_filter] at hi0 hi1
    rw [hi0.2] at hi1
    exact Bool.false_ne_true hi1.2
  have hs0 : (Finset.univ.filter fun i : Fin t ↦
      ∃ h : k ≤ i.1, contextAt k t x i.1 h i.2 = u ∧ x i = false) =
      s.filter fun i : Fin t ↦ x i = false := by
    ext i
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h, hc, hb⟩ ↦ ⟨⟨h, hc⟩, hb⟩, fun ⟨⟨h, hc⟩, hb⟩ ↦ ⟨h, hc, hb⟩⟩
  have hs1 : (Finset.univ.filter fun i : Fin t ↦
      ∃ h : k ≤ i.1, contextAt k t x i.1 h i.2 = u ∧ x i = true) =
      s.filter fun i : Fin t ↦ x i = true := by
    ext i
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h, hc, hb⟩ ↦ ⟨⟨h, hc⟩, hb⟩, fun ⟨⟨h, hc⟩, hb⟩ ↦ ⟨h, hc, hb⟩⟩
  rw [hs0, hs1, ← Finset.card_union_of_disjoint hdisj, ← hpart]

/-- Add-`β` Laplacian smoothing next-token probability `ℙ_β^{(k)}(x_{t+1} = b | x_1^t)`
(`eq:laplace_smooth`, `background.tex:119` and `eq:add-beta`, `appendix.tex:11`). -/
noncomputable def laplacianProb (k t : ℕ) (hk : k ≤ t) (β : ℝ) (x : Fin t → Bool) (b : Bool) :
    ℝ :=
  ((transitionCount k t x (lastContext k t hk x) b : ℝ) + β) /
    ((contextCount k t x (lastContext k t hk x) : ℝ) + 2 * β)

lemma laplacianProb_def (k t : ℕ) (hk : k ≤ t) (β : ℝ) (x : Fin t → Bool) (b : Bool) :
    laplacianProb k t hk β x b =
      ((transitionCount k t x (lastContext k t hk x) b : ℝ) + β) /
        ((contextCount k t x (lastContext k t hk x) : ℝ) + 2 * β) := by rfl

/-- Positivity of `laplacianProb` when `0 < β`. -/
lemma laplacianProb_pos {k t : ℕ} (hk : k ≤ t) {β : ℝ} (hβ : 0 < β)
    (x : Fin t → Bool) (b : Bool) :
    0 < laplacianProb k t hk β x b := by
  rw [laplacianProb_def]
  have hnum : 0 < (transitionCount k t x (lastContext k t hk x) b : ℝ) + β := by positivity
  have hden : 0 < (contextCount k t x (lastContext k t hk x) : ℝ) + 2 * β := by positivity
  exact div_pos hnum hden

/-- Normalization of `laplacianProb` over `Bool` when `0 < β`. -/
lemma laplacianProb_sum {k t : ℕ} (hk : k ≤ t) {β : ℝ} (hβ : 0 < β) (x : Fin t → Bool) :
    laplacianProb k t hk β x false + laplacianProb k t hk β x true = 1 := by
  rw [laplacianProb_def, laplacianProb_def, ← add_div]
  have hden : (contextCount k t x (lastContext k t hk x) : ℝ) + 2 * β ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hden, contextCount_def]
  push_cast
  ring

/-- Upper bound `laplacianProb < 1` when `0 < β`. -/
lemma laplacianProb_lt_one {k t : ℕ} (hk : k ≤ t) {β : ℝ} (hβ : 0 < β)
    (x : Fin t → Bool) (b : Bool) :
    laplacianProb k t hk β x b < 1 := by
  have hsum := laplacianProb_sum hk hβ x
  have h0 := laplacianProb_pos hk hβ x false
  have h1 := laplacianProb_pos hk hβ x true
  cases b <;> linarith

/-- Complement identity `laplacianProb ... false = 1 - laplacianProb ... true`. -/
lemma laplacianProb_false_eq {k t : ℕ} (hk : k ≤ t) {β : ℝ} (hβ : 0 < β) (x : Fin t → Bool) :
    laplacianProb k t hk β x false = 1 - laplacianProb k t hk β x true := by
  linarith [laplacianProb_sum hk hβ x]

/-- Equivalence between `InformationTheory.binaryKLDiv` and
`InformationTheory.discreteKLDiv` on `Bool`. -/
lemma binaryKLDiv_eq_discreteKLDiv {p q : Bool → ℝ}
    (hp : p false = 1 - p true) (hq : q false = 1 - q true) :
    InformationTheory.binaryKLDiv (p true) (q true) = InformationTheory.discreteKLDiv p q := by
  rw [InformationTheory.binaryKLDiv_def, InformationTheory.discreteKLDiv_eq_sum,
    Fintype.sum_bool, hp, hq]

/-! ### Random Markov chains: Dirichlet prior and `TauCeti` chain law -/

/-- Product `Dir(β · 1)` prior over the `2^k` binary rows of an order-`k` Markov kernel
(`background.tex:13-30`). -/
noncomputable def dirichletKernelPrior (k : ℕ) (β : ℝ) :
    Measure ((Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) :=
  Measure.pi fun _ : Fin k → Bool ↦ TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ β)

lemma dirichletKernelPrior_def (k : ℕ) (β : ℝ) :
    dirichletKernelPrior k β =
      Measure.pi fun _ : Fin k → Bool ↦ TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ β) :=
  by rfl

lemma isProbabilityMeasure_dirichletKernelPrior (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (dirichletKernelPrior k β) := by
  have : ∀ _ : Fin k → Bool,
      IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ β)) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ hβ
  rw [dirichletKernelPrior_def]
  infer_instance

/-- Shift a length-`k` context left by one token and append `b` at the rightmost entry. -/
def shiftContext {k : ℕ} (u : Fin k → Bool) (b : Bool) : Fin k → Bool :=
  fun j ↦ if h : j.1 + 1 < k then u ⟨j.1 + 1, h⟩ else b

lemma shiftContext_def {k : ℕ} (u : Fin k → Bool) (b : Bool) :
    shiftContext u b = fun j ↦ if h : j.1 + 1 < k then u ⟨j.1 + 1, h⟩ else b := by rfl

@[simp]
lemma shiftContext_apply {k : ℕ} (u : Fin k → Bool) (b : Bool) (j : Fin k) :
    shiftContext u b j = if h : j.1 + 1 < k then u ⟨j.1 + 1, h⟩ else b := by rfl

/-- Bernoulli weight of `b : Bool` with parameter `p` clamped to `[0, 1]`, matching
`InformationTheory.bernoulliPMF`. -/
def boolWeight (p : ℝ) (b : Bool) : ℝ :=
  if b then min (max p 0) 1 else 1 - min (max p 0) 1

lemma boolWeight_def (p : ℝ) (b : Bool) :
    boolWeight p b = if b then min (max p 0) 1 else 1 - min (max p 0) 1 := by rfl

lemma boolWeight_eq_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    boolWeight p b = if b then p else 1 - p := by
  rw [boolWeight_def, max_eq_left hp.1, min_eq_left hp.2]

lemma boolWeight_nonneg (p : ℝ) (b : Bool) : 0 ≤ boolWeight p b := by
  have h0 : 0 ≤ min (max p 0) 1 := le_min (le_max_right _ _) zero_le_one
  have h1 : min (max p 0) 1 ≤ 1 := min_le_right _ _
  rw [boolWeight_def]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

lemma boolWeight_sum (p : ℝ) : boolWeight p false + boolWeight p true = 1 := by
  rw [boolWeight_def, boolWeight_def]
  simp

lemma bernoulliPMF_apply_eq (p : ℝ) (b : Bool) :
    InformationTheory.bernoulliPMF p b = ENNReal.ofReal (boolWeight p b) := by
  rw [InformationTheory.bernoulliPMF_def, PMF.ofFintype_apply, boolWeight_def]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : 0 ≤ min (max p 0) 1 := le_min (le_max_right _ _) zero_le_one
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 h0]
  · simp only [↓reduceIte]

/-- Single-step transition kernel on length-`k` contexts induced by `P`. -/
noncomputable def markovOrderKernel (k : ℕ)
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) :
    ProbabilityTheory.Kernel (Fin k → Bool) (Fin k → Bool) where
  toFun u := (InformationTheory.bernoulliPMF (P u 1)).toMeasure.map (shiftContext u)
  measurable' := Measurable.of_discrete

lemma markovOrderKernel_apply (k : ℕ) (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2))
    (u : Fin k → Bool) :
    markovOrderKernel k P u =
      (InformationTheory.bernoulliPMF (P u 1)).toMeasure.map (shiftContext u) := by
  rfl

instance instIsMarkovKernel_markovOrderKernel (k : ℕ)
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) :
    ProbabilityTheory.IsMarkovKernel (markovOrderKernel k P) := by
  refine ⟨fun u ↦ ?_⟩
  rw [markovOrderKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
    inferInstance

/-- Infinite path law of the order-`k` Markov chain on context states via
`TauCeti.Probability.markovChainLaw`. -/
noncomputable def orderKChainLaw (k : ℕ) (ν : Measure (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) : Measure (ℕ → Fin k → Bool) :=
  TauCeti.Probability.markovChainLaw ν (markovOrderKernel k P)

lemma orderKChainLaw_def (k : ℕ) (ν : Measure (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) :
    orderKChainLaw k ν P = TauCeti.Probability.markovChainLaw ν (markovOrderKernel k P) := by
  rfl

/-- Extract the length-`t` binary token prefix from a context-path `z : ℕ → (Fin k → Bool)`. -/
def extractPrefix (k : ℕ) (hk : 0 < k) (t : ℕ) (z : ℕ → Fin k → Bool) (i : Fin t) : Bool :=
  if hi : i.1 < k then z 0 ⟨i.1, hi⟩ else z (i.1 - k + 1) ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩

lemma extractPrefix_def (k : ℕ) (hk : 0 < k) (t : ℕ) (z : ℕ → Fin k → Bool) :
    extractPrefix k hk t z = fun i : Fin t ↦
      if hi : i.1 < k then z 0 ⟨i.1, hi⟩
      else z (i.1 - k + 1) ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by rfl

@[simp]
lemma extractPrefix_apply (k : ℕ) (hk : 0 < k) (t : ℕ) (z : ℕ → Fin k → Bool) (i : Fin t) :
    extractPrefix k hk t z i =
      if hi : i.1 < k then z 0 ⟨i.1, hi⟩
      else z (i.1 - k + 1) ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by rfl

/-- Explicit finite-horizon sequence probability weight for an order-`k` chain with initial
distribution `ν : PMF (Fin k → Bool)` and kernel parameters `P`. -/
noncomputable def markovSeqWeight (k : ℕ) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (t : ℕ) (x : Fin t → Bool) : ℝ :=
  if hkt : k ≤ t then
    (ν (firstContext k t hkt x)).toReal *
      ∏ i : Fin (t - k), boolWeight (P (contextAt k t x (k + i.1) (by omega) (by omega)) 1)
        (x ⟨k + i.1, by omega⟩)
  else
    ∑ u : Fin k → Bool, if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then (ν u).toReal else 0

lemma markovSeqWeight_ge {k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (x : Fin t → Bool) :
    markovSeqWeight k ν P t x =
      (ν (firstContext k t hkt x)).toReal *
        ∏ i : Fin (t - k), boolWeight (P (contextAt k t x (k + i.1) (by omega) (by omega)) 1)
          (x ⟨k + i.1, by omega⟩) := by
  dsimp only [markovSeqWeight]
  split_ifs
  rfl

lemma markovSeqWeight_lt {k t : ℕ} (hkt : t < k) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (x : Fin t → Bool) :
    markovSeqWeight k ν P t x =
      ∑ u : Fin k → Bool, if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then (ν u).toReal else 0 := by
  dsimp only [markovSeqWeight]
  split_ifs with h
  · exact absurd hkt (not_lt.mpr h)
  · rfl

/-- Nonnegativity of `markovSeqWeight`. -/
lemma markovSeqWeight_nonneg (k : ℕ) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (t : ℕ) (x : Fin t → Bool) :
    0 ≤ markovSeqWeight k ν P t x := by
  by_cases hkt : k ≤ t
  · rw [markovSeqWeight_ge hkt]
    exact mul_nonneg ENNReal.toReal_nonneg
      (Finset.prod_nonneg fun _ _ ↦ boolWeight_nonneg _ _)
  · rw [markovSeqWeight_lt (lt_of_not_ge hkt)]
    refine Finset.sum_nonneg fun _ _ ↦ ?_
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Total mass of `markovSeqWeight` over `Fin t → Bool` equals `1`. -/
lemma sum_markovSeqWeight (k : ℕ) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    ∑ x : Fin t → Bool, markovSeqWeight k ν P t x = 1 := by
  have hν_fin : ∑ u : Fin k → Bool, (ν u).toReal = 1 := by
    have hts := ν.tsum_coe
    rw [tsum_fintype] at hts
    have hne : ∀ u : Fin k → Bool, ν u ≠ ⊤ := fun u ↦ ν.apply_ne_top u
    have hsum := congrArg ENNReal.toReal hts
    rw [ENNReal.toReal_sum (fun u _ ↦ hne u), ENNReal.toReal_one] at hsum
    exact hsum
  by_cases hkt : k ≤ t
  · simp_rw [markovSeqWeight_ge hkt]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkt
    induction m with
    | zero =>
      have hprod : ∀ x : Fin (k + 0) → Bool,
          (∏ i : Fin (k + 0 - k),
            boolWeight (P (contextAt k (k + 0) x (k + i.1) (by omega) (by omega)) 1)
              (x ⟨k + i.1, by omega⟩)) = 1 :=
        fun _ ↦ Finset.prod_eq_one fun i _ ↦ absurd i.2 (by omega)
      let e0 : (Fin (k + 0) → Bool) ≃ (Fin k → Bool) :=
        { toFun := firstContext k (k + 0) hkt
          invFun := fun u j ↦ u ⟨j.1, by omega⟩
          left_inv := fun x ↦ funext fun j ↦ congrArg x (Fin.ext rfl)
          right_inv := fun u ↦ funext fun j ↦ congrArg u (Fin.ext rfl) }
      simp_rw [hprod, mul_one]
      rw [← Equiv.sum_comp e0.symm]
      have he0 : ∀ u : Fin k → Bool, firstContext k (k + 0) hkt (e0.symm u) = u :=
        fun u ↦ e0.apply_symm_apply u
      simp_rw [he0]
      exact hν_fin
    | succ m ih =>
      have hk1 : k ≤ k + m := by omega
      let split : (Fin (k + (m + 1)) → Bool) ≃ (Fin (k + m) → Bool) × Bool :=
        { toFun := fun x ↦ (fun i ↦ x ⟨i.1, by omega⟩, x ⟨k + m, by omega⟩)
          invFun := fun p i ↦ if hi : i.1 < k + m then p.1 ⟨i.1, hi⟩ else p.2
          left_inv := by
            intro x; ext i
            dsimp only
            split_ifs with hi
            · rfl
            · have hi' : i.1 = k + m := by omega
              exact congrArg x (Fin.ext hi'.symm)
          right_inv := by
            intro p
            refine Prod.ext (funext fun i ↦ ?_) ?_
            · dsimp only
              split_ifs with hi
              · rfl
              · exact absurd i.2 hi
            · dsimp only
              split_ifs with hi
              · exact absurd hi (Nat.lt_irrefl _)
              · rfl }
      rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type]
      have hterm : ∀ (y : Fin (k + m) → Bool) (b : Bool),
          (ν (firstContext k (k + (m + 1)) hkt (split.symm (y, b)))).toReal *
            ∏ i : Fin (k + (m + 1) - k),
              boolWeight (P (contextAt k (k + (m + 1)) (split.symm (y, b))
                (k + i.1) (by omega) (by omega)) 1)
                (split.symm (y, b) ⟨k + i.1, by omega⟩) =
          ((ν (firstContext k (k + m) hk1 y)).toReal *
            ∏ i : Fin (k + m - k),
              boolWeight (P (contextAt k (k + m) y (k + i.1) (by omega) (by omega)) 1)
                (y ⟨k + i.1, by omega⟩)) *
            boolWeight (P (lastContext k (k + m) hk1 y) 1) b := by
        intro y b
        have hf : firstContext k (k + (m + 1)) hkt (split.symm (y, b)) =
            firstContext k (k + m) hk1 y := by
          ext j
          have hj : j.1 < k + m := by omega
          rw [firstContext_apply, firstContext_apply]
          dsimp only [split, Equiv.coe_fn_symm_mk]
          split_ifs
          rfl
        rw [hf]
        have hlen1 : k + (m + 1) - k = m + 1 := by omega
        have hlen0 : k + m - k = m := by omega
        let e1 : Fin (k + (m + 1) - k) ≃ Fin (m + 1) := finCongr hlen1
        let e0 : Fin (k + m - k) ≃ Fin m := finCongr hlen0
        rw [← Equiv.prod_comp e1.symm, Fin.prod_univ_castSucc, ← Equiv.prod_comp e0.symm]
        have hhead : ∏ i : Fin m,
            boolWeight (P (contextAt k (k + (m + 1)) (split.symm (y, b))
              (k + (e1.symm i.castSucc).1) (by omega) (by omega)) 1)
              (split.symm (y, b) ⟨k + (e1.symm i.castSucc).1, by omega⟩) =
            ∏ i : Fin m,
              boolWeight (P (contextAt k (k + m) y (k + (e0.symm i).1)
                (by omega) (by omega)) 1)
                (y ⟨k + (e0.symm i).1, by omega⟩) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hi1 : (e1.symm i.castSucc).1 = i.1 := by simp [e1]
          have hi0 : (e0.symm i).1 = i.1 := by simp [e0]
          have hctx : contextAt k (k + (m + 1)) (split.symm (y, b))
              (k + (e1.symm i.castSucc).1) (by omega) (by omega) =
              contextAt k (k + m) y (k + (e0.symm i).1) (by omega) (by omega) := by
            ext j
            have hlt : k + (e1.symm i.castSucc).1 - k + j.1 < k + m := by
              rw [hi1]; omega
            rw [contextAt_apply, contextAt_apply]
            dsimp only [split, Equiv.coe_fn_symm_mk]
            split_ifs
            rfl
          have hbit : split.symm (y, b) ⟨k + (e1.symm i.castSucc).1, by omega⟩ =
              y ⟨k + (e0.symm i).1, by omega⟩ := by
            have hlt : k + (e1.symm i.castSucc).1 < k + m := by rw [hi1]; omega
            dsimp only [split, Equiv.coe_fn_symm_mk]
            split_ifs
            rfl
          rw [hctx, hbit]
        have hlast :
            boolWeight (P (contextAt k (k + (m + 1)) (split.symm (y, b))
              (k + (e1.symm (Fin.last m)).1) (by omega) (by omega)) 1)
              (split.symm (y, b) ⟨k + (e1.symm (Fin.last m)).1, by omega⟩) =
            boolWeight (P (lastContext k (k + m) hk1 y) 1) b := by
          have hil : (e1.symm (Fin.last m)).1 = m := by simp [e1]
          have hctx : contextAt k (k + (m + 1)) (split.symm (y, b))
              (k + (e1.symm (Fin.last m)).1) (by omega) (by omega) =
              lastContext k (k + m) hk1 y := by
            ext j
            have hlt : k + (e1.symm (Fin.last m)).1 - k + j.1 < k + m := by
              rw [hil]; omega
            rw [contextAt_apply, lastContext_apply]
            dsimp only [split, Equiv.coe_fn_symm_mk]
            split_ifs
            rfl
          have hbit : split.symm (y, b) ⟨k + (e1.symm (Fin.last m)).1, by omega⟩ = b := by
            have hnlt : ¬ (k + (e1.symm (Fin.last m)).1 < k + m) := by rw [hil]; omega
            dsimp only [split, Equiv.coe_fn_symm_mk]
            split_ifs
            rfl
          rw [hctx, hbit]
        rw [hhead, hlast]
        ring
      simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_bool, add_comm (boolWeight _ true),
        boolWeight_sum, mul_one]
      exact ih hk1
  · have hlt : t < k := lt_of_not_ge hkt
    simp_rw [markovSeqWeight_lt hlt]
    rw [Finset.sum_comm]
    have hinner : ∀ u : Fin k → Bool,
        (∑ x : Fin t → Bool,
          if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then (ν u).toReal else 0) =
        (ν u).toReal := by
      intro u
      rw [Finset.sum_eq_single (fun i : Fin t ↦ u ⟨i.1, by omega⟩)]
      · simp
      · intro x _ hx
        split_ifs with h
        · exact absurd (funext fun i ↦ (h i).symm) hx
        · rfl
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    simp_rw [hinner]
    exact hν_fin

/-- Finite-horizon sequence `PMF` induced by `ν` and `P`. -/
noncomputable def markovSeqPMF (k : ℕ) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (t : ℕ) : PMF (Fin t → Bool) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (markovSeqWeight k ν P t x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ markovSeqWeight_nonneg k ν P t x),
      sum_markovSeqWeight, ENNReal.ofReal_one])

@[simp]
lemma markovSeqPMF_apply (k : ℕ) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (t : ℕ) (x : Fin t → Bool) :
    markovSeqPMF k ν P t x = ENNReal.ofReal (markovSeqWeight k ν P t x) := by
  simp [markovSeqPMF]

end Papers.arxiv_2502_10178
