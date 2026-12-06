module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Michael Gastpar, "The
   Conditional Regret-Capacity Theorem for Batch Universal Prediction", arXiv:2508.10282 (v1),
   https://arxiv.org/abs/2508.10282. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2508_10282.ConditionalRegretCapacity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section IV (Part 1): Binary IID Sources, Count-Grouped Batch Regret, and Add-$\beta$ Predictors

This module formalizes the binary i.i.d. model definitions, combinatorial count grouping,
conditional add-$\beta$ sequential predictor, and Dirichlet/Laplace mixture identities from
Section IV (lines 160–210) of Marco Bondaschi and Michael Gastpar, *"The Conditional
Regret-Capacity Theorem for Batch Universal Prediction"* (`arXiv:2508.10282v1`):

* Binary ones/zeros counts (`onesCount`, `zerosCount`, `batchOnesCount`, `batchZerosCount`) and the
  class of memoryless binary i.i.d. batch distributions $p_\theta(x^i) = \theta^{n_1}
  (1-\theta)^{n_0}$ (`clampedBernoulliPMF`, `binaryBatchPMF`, `binaryIIDFamily`, Eq. (22)).
* Combinatorial fiber cardinalities $\binom{m}{k}$ and $\binom{n\ell}{t_1}$, and the count-grouped
  batch regret representation (Eq. (23)).
* Conditional add-$\beta$ online sequential predictor $\hat{p}_\beta(y^\ell \mid x^n)$ (Eqs.
  (24)–(25)), its Pochhammer closed form depending
  only on batch counts, symmetric Dirichlet($\beta$) / $\mathrm{Beta}(\beta, \beta)$ density and
  prior `ProbabilityTheory.betaMeasure β β` (Eq. (26)), general Euler Beta integral identity
  `intervalIntegral_rpow_mul_one_sub_rpow`, and exact equivalence
  `condMixturePredictor_betaMeasure_eq_condAddBetaPredictor` between the Bayesian
  Dirichlet($\beta$) mixture predictor and $\hat{p}_\beta$ for all $\beta > 0$.
* Uniform Dirichlet($1$) priors `uniformUnitPrior` and `uniformIccPrior` on $[0, 1]$, the
  Beta/Laplace marginal identity (Eq. (32)), and exact transfer of `condMutualInfo` and
  `condMutualInfoENN` to the $[0, 1]$-indexed family `binaryIIDFamily`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set intervalIntegral
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2508_10282

/-! ### Section IV, Eq. (22): Binary counts and memoryless binary i.i.d. sources -/

/-- Number of ones (`true` entries) in a binary tuple $x \in \{0, 1\}^m$. -/
def onesCount {m : ℕ} (x : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ x i = true).card

/-- Number of zeros (`false` entries) in a binary tuple $x \in \{0, 1\}^m$. -/
def zerosCount {m : ℕ} (x : Fin m → Bool) : ℕ :=
  m - onesCount x
theorem zerosCount_def {m : ℕ} (x : Fin m → Bool) : zerosCount x = m - onesCount x := by rfl

theorem onesCount_le {m : ℕ} (x : Fin m → Bool) : onesCount x ≤ m := by
  simpa [onesCount] using Finset.card_le_univ (Finset.univ.filter fun i : Fin m ↦ x i = true)

theorem onesCount_add_zerosCount {m : ℕ} (x : Fin m → Bool) :
    onesCount x + zerosCount x = m :=
  Nat.add_sub_of_le (onesCount_le x)

theorem zerosCount_eq_card_filter_false {m : ℕ} (x : Fin m → Bool) :
    zerosCount x = (Finset.univ.filter fun i : Fin m ↦ x i = false).card := by
  have hcard : (Finset.univ.filter fun i : Fin m ↦ x i = true).card +
      (Finset.univ.filter fun i : Fin m ↦ ¬(x i = true)).card = m := by
    simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin m ↦ x i = true)
  have hneg : (Finset.univ.filter fun i : Fin m ↦ ¬(x i = true)) =
      (Finset.univ.filter fun i : Fin m ↦ x i = false) := by
    ext i
    simp
  rw [hneg] at hcard
  dsimp [zerosCount, onesCount]
  omega

@[simp]
theorem onesCount_zero (x : Fin 0 → Bool) : onesCount x = 0 := by
  simp [onesCount]

@[simp]
theorem zerosCount_zero (x : Fin 0 → Bool) : zerosCount x = 0 := by
  simp [zerosCount]

theorem onesCount_snoc {m : ℕ} (y : Fin m → Bool) (b : Bool) :
    onesCount (Fin.snoc y b) = onesCount y + (if b then 1 else 0) := by
  dsimp [onesCount]
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem zerosCount_snoc {m : ℕ} (y : Fin m → Bool) (b : Bool) :
    zerosCount (Fin.snoc y b) = zerosCount y + (if b then 0 else 1) := by
  have h1 := onesCount_add_zerosCount (Fin.snoc y b)
  have h2 := onesCount_add_zerosCount y
  rw [onesCount_snoc] at h1
  cases b <;> simp at h1 ⊢ <;> omega

/-- Total number of ones $t_1$ across $n$ binary batches $x^n = (x_1, \dots, x_n) \in
(\{0, 1\}^\ell)^n$. -/
def batchOnesCount {n ℓ : ℕ} (x : Fin n → (Fin ℓ → Bool)) : ℕ :=
  ∑ i : Fin n, onesCount (x i)

/-- Total number of zeros $t_0 = n\ell - t_1$ across $n$ binary batches $x^n \in
(\{0, 1\}^\ell)^n$. -/
def batchZerosCount {n ℓ : ℕ} (x : Fin n → (Fin ℓ → Bool)) : ℕ :=
  n * ℓ - batchOnesCount x
theorem batchZerosCount_def {n ℓ : ℕ} (x : Fin n → (Fin ℓ → Bool)) :
    batchZerosCount x = n * ℓ - batchOnesCount x := by rfl

theorem batchOnesCount_le {n ℓ : ℕ} (x : Fin n → (Fin ℓ → Bool)) :
    batchOnesCount x ≤ n * ℓ := by
  calc batchOnesCount x
      = ∑ i : Fin n, onesCount (x i) := by rfl
    _ ≤ ∑ _ : Fin n, ℓ := Finset.sum_le_sum fun i _ ↦ onesCount_le (x i)
    _ = n * ℓ := by simp

theorem batchOnesCount_add_batchZerosCount {n ℓ : ℕ} (x : Fin n → (Fin ℓ → Bool)) :
    batchOnesCount x + batchZerosCount x = n * ℓ :=
  Nat.add_sub_of_le (batchOnesCount_le x)

theorem batchZerosCount_eq_sum_zerosCount {n ℓ : ℕ} (x : Fin n → (Fin ℓ → Bool)) :
    batchZerosCount x = ∑ i : Fin n, zerosCount (x i) := by
  have hsum : batchOnesCount x + ∑ i : Fin n, zerosCount (x i) = n * ℓ := by
    dsimp [batchOnesCount]
    rw [← Finset.sum_add_distrib]
    simp_rw [onesCount_add_zerosCount]
    simp
  have htot := batchOnesCount_add_batchZerosCount x
  omega

/-- Flattening equivalence identifying $n$ batches of length $\ell$ with a single sequence of
length $n\ell$. -/
def flattenBatchEquiv (n ℓ : ℕ) : (Fin n → (Fin ℓ → Bool)) ≃ (Fin (n * ℓ) → Bool) :=
  (Equiv.curry (Fin n) (Fin ℓ) Bool).symm.trans
    (Equiv.piCongrLeft' (fun _ ↦ Bool) finProdFinEquiv)

theorem onesCount_flattenBatchEquiv {n ℓ : ℕ} (x : Fin n → (Fin ℓ → Bool)) :
    onesCount (flattenBatchEquiv n ℓ x) = batchOnesCount x := by
  dsimp [onesCount, batchOnesCount]
  simp_rw [Finset.card_filter]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [flattenBatchEquiv]
  simp

/-- Clamped Bernoulli distribution on `Bool` for $\theta \in \mathbb{R}$, assigning probability
$\max(0, \min(1, \theta))$ to `true` and $1 - \max(0, \min(1, \theta))$ to `false`. For
$\theta \in [0, 1]$, this is the standard $\mathrm{Bernoulli}(\theta)$ distribution. -/
def clampedBernoulliPMF (θ : ℝ) : PMF Bool :=
  bernoulliBoolPMF (max 0 (min 1 θ)) (by positivity)
    (max_le zero_le_one (min_le_left 1 θ))

theorem clampedBernoulliPMF_toReal (θ : ℝ) (b : Bool) :
    (clampedBernoulliPMF θ b).toReal =
      if b then max 0 (min 1 θ) else 1 - max 0 (min 1 θ) :=
  bernoulliBoolPMF_toReal _ _ _ b

theorem clampedBernoulliPMF_toReal_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    (clampedBernoulliPMF θ b).toReal = if b then θ else 1 - θ := by
  have hclamp : max 0 (min 1 θ) = θ := by
    rw [min_eq_right hθ.2, max_eq_right hθ.1]
  rw [clampedBernoulliPMF_toReal, hclamp]

theorem measurable_clampedBernoulliPMF_toReal (b : Bool) :
    Measurable fun θ ↦ (clampedBernoulliPMF θ b).toReal := by
  simp_rw [clampedBernoulliPMF_toReal]
  have hm : Measurable fun θ : ℝ ↦ max 0 (min 1 θ) :=
    measurable_const.max (measurable_const.min measurable_id)
  cases b
  · exact measurable_const.sub hm
  · exact hm

theorem clampedBernoulliPMF_toReal_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (b : Bool) :
    0 < (clampedBernoulliPMF θ b).toReal := by
  rw [clampedBernoulliPMF_toReal_of_mem_Icc ⟨hθ.1.le, hθ.2.le⟩]
  cases b <;> simp <;> linarith [hθ.1, hθ.2]

/-- **Memoryless binary i.i.d. batch source** $p_\theta \in \mathcal{P}_{\mathrm{iid}}$ on
batches of length $\ell$ (Eq. (22)). -/
def binaryBatchPMF (ℓ : ℕ) (θ : ℝ) : PMF (Fin ℓ → Bool) :=
  iidBatchPMF ℓ (clampedBernoulliPMF θ)

theorem measurable_binaryBatchPMF_toReal (ℓ : ℕ) (y : Fin ℓ → Bool) :
    Measurable fun θ ↦ (binaryBatchPMF ℓ θ y).toReal :=
  measurable_iidBatchPMF_toReal measurable_clampedBernoulliPMF_toReal y

/-- **Equation (22)**:
For $\theta \in [0, 1]$ and $y \in \{0, 1\}^\ell$,
$p_\theta(y^\ell) = \theta^{\ell_1} (1 - \theta)^{\ell_0}$. -/
theorem binaryBatchPMF_toReal_eq_pow {ℓ : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (y : Fin ℓ → Bool) :
    (binaryBatchPMF ℓ θ y).toReal = θ ^ onesCount y * (1 - θ) ^ zerosCount y := by
  rw [binaryBatchPMF, iidBatchPMF_toReal]
  simp_rw [clampedBernoulliPMF_toReal_of_mem_Icc hθ]
  have hite : (∏ i : Fin ℓ, (if y i = true then θ else 1 - θ)) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ y i = true), θ) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ ¬(y i = true)), (1 - θ)) :=
    Finset.prod_ite _ _
  have hneg : (Finset.univ.filter fun i : Fin ℓ ↦ ¬(y i = true)) =
      (Finset.univ.filter fun i : Fin ℓ ↦ y i = false) := by
    ext i; simp
  rw [hite, hneg, Finset.prod_const, Finset.prod_const, ← onesCount,
    ← zerosCount_eq_card_filter_false]

theorem binaryBatchPMF_toReal_pos {ℓ : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (y : Fin ℓ → Bool) :
    0 < (binaryBatchPMF ℓ θ y).toReal :=
  iidBatchPMF_toReal_pos (clampedBernoulliPMF_toReal_pos hθ) y

/-- Multi-batch product distribution formula for $n$ i.i.d. binary batches $x^n \in
(\{0, 1\}^\ell)^n$: $p_\theta(x^n) = \theta^{t_1} (1 - \theta)^{t_0}$. -/
theorem iidBatchPMF_binaryBatchPMF_toReal_eq_pow {n ℓ : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → (Fin ℓ → Bool)) :
    (iidBatchPMF n (binaryBatchPMF ℓ θ) x).toReal =
      θ ^ batchOnesCount x * (1 - θ) ^ batchZerosCount x := by
  rw [iidBatchPMF_toReal]
  simp_rw [binaryBatchPMF_toReal_eq_pow hθ]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    ← batchOnesCount, ← batchZerosCount_eq_sum_zerosCount]

/-! ### Section IV, Eq. (23): Combinatorial fiber cardinalities and count-grouped batch regret -/

/-- Equivalence between binary sequences `Fin m → Bool` and subsets `Finset (Fin m)` matching the
set of positions where the sequence is `true`. -/
def boolSeqFinsetEquiv (m : ℕ) : (Fin m → Bool) ≃ Finset (Fin m) where
  toFun z := Finset.univ.filter fun i : Fin m ↦ z i = true
  invFun s i := decide (i ∈ s)
  left_inv z := by
    ext i
    cases h : z i <;> simp [h]
  right_inv s := by
    ext i
    simp

/-- The number of binary sequences $z \in \{0, 1\}^m$ with exactly $k$ ones is $\binom{m}{k}$. -/
theorem card_filter_onesCount_eq (m k : ℕ) :
    (Finset.univ.filter fun z : Fin m → Bool ↦ onesCount z = k).card = Nat.choose m k := by
  have himg : Finset.map (boolSeqFinsetEquiv m).toEmbedding
      (Finset.univ.filter fun z : Fin m → Bool ↦ onesCount z = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin m)) := by
    ext s
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, Finset.mem_powersetCard, Finset.subset_univ]
    refine ⟨?_, fun hs ↦ ⟨(boolSeqFinsetEquiv m).symm s, ?_,
      (boolSeqFinsetEquiv m).apply_symm_apply s⟩⟩
    · rintro ⟨z, rfl, rfl⟩
      rfl
    · change ((boolSeqFinsetEquiv m) ((boolSeqFinsetEquiv m).symm s)).card = k
      rw [(boolSeqFinsetEquiv m).apply_symm_apply]
      exact hs
  rw [← Finset.card_map (boolSeqFinsetEquiv m).toEmbedding, himg, Finset.card_powersetCard,
    Finset.card_fin]

/-- The number of $n$-batch sequences $x^n \in (\{0, 1\}^\ell)^n$ with total ones count
$t_1 = \mathrm{batchOnesCount}\ x$ is $\binom{n\ell}{t_1}$. -/
theorem card_filter_batchOnesCount_eq (n ℓ t₁ : ℕ) :
    (Finset.univ.filter fun x : Fin n → (Fin ℓ → Bool) ↦ batchOnesCount x = t₁).card =
      Nat.choose (n * ℓ) t₁ := by
  have himg : Finset.map (flattenBatchEquiv n ℓ).toEmbedding
      (Finset.univ.filter fun x : Fin n → (Fin ℓ → Bool) ↦ batchOnesCount x = t₁) =
      (Finset.univ.filter fun z : Fin (n * ℓ) → Bool ↦ onesCount z = t₁) := by
    ext z
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    refine ⟨?_, fun hz ↦ ⟨(flattenBatchEquiv n ℓ).symm z, ?_,
      (flattenBatchEquiv n ℓ).apply_symm_apply z⟩⟩
    · rintro ⟨x, rfl, rfl⟩
      exact onesCount_flattenBatchEquiv x
    · rw [← onesCount_flattenBatchEquiv, (flattenBatchEquiv n ℓ).apply_symm_apply]
      exact hz
  rw [← Finset.card_map (flattenBatchEquiv n ℓ).toEmbedding, himg, card_filter_onesCount_eq]

/-- Summing a function of `onesCount y` over all $y \in \{0, 1\}^\ell$ collapses to a weighted sum
over $\ell_1 \in \{0, \dots, \ell\}$ with binomial weights $\binom{\ell}{\ell_1}$. -/
theorem sum_by_onesCount {ℓ : ℕ} (F : ℕ → ℝ) :
    (∑ y : Fin ℓ → Bool, F (onesCount y)) =
      ∑ ℓ₁ ∈ Finset.range (ℓ + 1), (Nat.choose ℓ ℓ₁ : ℝ) * F ℓ₁ := by
  have hmaps : ∀ y ∈ (Finset.univ : Finset (Fin ℓ → Bool)),
      onesCount y ∈ Finset.range (ℓ + 1) := fun y _ ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (onesCount_le y))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
  have hcongr : (∑ y ∈ Finset.univ.filter (fun y : Fin ℓ → Bool ↦ onesCount y = ℓ₁),
      F (onesCount y)) =
      ∑ _ ∈ Finset.univ.filter (fun y : Fin ℓ → Bool ↦ onesCount y = ℓ₁), F ℓ₁ := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [(Finset.mem_filter.1 hy).2]
  rw [hcongr, Finset.sum_const, card_filter_onesCount_eq, nsmul_eq_mul]

/-- Summing a function of `batchOnesCount x` over all $x \in (\{0, 1\}^\ell)^n$ collapses to a
weighted sum over $t_1 \in \{0, \dots, n\ell\}$ with binomial weights $\binom{n\ell}{t_1}$. -/
theorem sum_by_batchOnesCount {n ℓ : ℕ} (F : ℕ → ℝ) :
    (∑ x : Fin n → (Fin ℓ → Bool), F (batchOnesCount x)) =
      ∑ t₁ ∈ Finset.range (n * ℓ + 1), (Nat.choose (n * ℓ) t₁ : ℝ) * F t₁ := by
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin n → (Fin ℓ → Bool))),
      batchOnesCount x ∈ Finset.range (n * ℓ + 1) := fun x _ ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (batchOnesCount_le x))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
  have hcongr : (∑ x ∈ Finset.univ.filter (fun x : Fin n → (Fin ℓ → Bool) ↦
      batchOnesCount x = t₁), F (batchOnesCount x)) =
      ∑ _ ∈ Finset.univ.filter (fun x : Fin n → (Fin ℓ → Bool) ↦ batchOnesCount x = t₁),
        F t₁ := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.1 hx).2]
  rw [hcongr, Finset.sum_const, card_filter_batchOnesCount_eq, nsmul_eq_mul]

/-- **Equation (23): Count-grouped batch regret for binary i.i.d. sources**:
For any conditional predictor $\hat{p}(y^\ell \mid x^n)$ whose probability mass depends only on
the ones counts $t_1 = \mathrm{batchOnesCount}\ x$ and $\ell_1 = \mathrm{onesCount}\ y$, i.e.,
$\hat{p}(y^\ell \mid x^n) = \hat{q}(t_1, \ell_1)$, and any $\theta \in [0, 1]$,
$$R(\hat{p}, \theta) = \sum_{t_1 = 0}^{n\ell} \binom{n\ell}{t_1} \theta^{t_1} (1-\theta)^{n\ell-t_1}
  \sum_{\ell_1 = 0}^\ell \binom{\ell}{\ell_1} \theta^{\ell_1} (1-\theta)^{\ell-\ell_1}
  \log \frac{\theta^{\ell_1}(1-\theta)^{\ell-\ell_1}}{\hat{q}(t_1, \ell_1)}.$$ -/
theorem batchRegret_binaryBatchPMF_eq_sum_counts {n ℓ : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (pHat : (Fin n → (Fin ℓ → Bool)) → PMF (Fin ℓ → Bool))
    (qHat : ℕ → ℕ → ℝ)
    (hqHat : ∀ x y, (pHat x y).toReal = qHat (batchOnesCount x) (onesCount y)) :
    batchRegret (binaryBatchPMF ℓ) pHat θ =
      ∑ t₁ ∈ Finset.range (n * ℓ + 1),
        (Nat.choose (n * ℓ) t₁ : ℝ) * θ ^ t₁ * (1 - θ) ^ (n * ℓ - t₁) *
          ∑ ℓ₁ ∈ Finset.range (ℓ + 1),
            (Nat.choose ℓ ℓ₁ : ℝ) * θ ^ ℓ₁ * (1 - θ) ^ (ℓ - ℓ₁) *
              Real.log ((θ ^ ℓ₁ * (1 - θ) ^ (ℓ - ℓ₁)) / qHat t₁ ℓ₁) := by
  rw [batchRegret_def]
  have houter : ∀ x : Fin n → (Fin ℓ → Bool),
      (iidBatchPMF n (binaryBatchPMF ℓ θ) x).toReal *
        (∑ y : Fin ℓ → Bool, (binaryBatchPMF ℓ θ y).toReal *
          Real.log ((binaryBatchPMF ℓ θ y).toReal / (pHat x y).toReal)) =
      (θ ^ batchOnesCount x * (1 - θ) ^ (n * ℓ - batchOnesCount x)) *
        ∑ ℓ₁ ∈ Finset.range (ℓ + 1),
          (Nat.choose ℓ ℓ₁ : ℝ) * θ ^ ℓ₁ * (1 - θ) ^ (ℓ - ℓ₁) *
            Real.log ((θ ^ ℓ₁ * (1 - θ) ^ (ℓ - ℓ₁)) / qHat (batchOnesCount x) ℓ₁) := by
    intro x
    rw [iidBatchPMF_binaryBatchPMF_toReal_eq_pow hθ x]
    dsimp [batchZerosCount]
    congr 1
    have hinner : ∀ y : Fin ℓ → Bool,
        (binaryBatchPMF ℓ θ y).toReal *
          Real.log ((binaryBatchPMF ℓ θ y).toReal / (pHat x y).toReal) =
        (θ ^ onesCount y * (1 - θ) ^ (ℓ - onesCount y)) *
          Real.log ((θ ^ onesCount y * (1 - θ) ^ (ℓ - onesCount y)) /
            qHat (batchOnesCount x) (onesCount y)) := fun y ↦ by
      rw [binaryBatchPMF_toReal_eq_pow hθ y, hqHat x y, zerosCount]
    simp_rw [hinner]
    rw [sum_by_onesCount (fun ℓ₁ ↦ (θ ^ ℓ₁ * (1 - θ) ^ (ℓ - ℓ₁)) *
      Real.log ((θ ^ ℓ₁ * (1 - θ) ^ (ℓ - ℓ₁)) / qHat (batchOnesCount x) ℓ₁))]
    refine Finset.sum_congr rfl fun ℓ₁ _ ↦ by ring
  simp_rw [houter]
  rw [sum_by_batchOnesCount (fun t₁ ↦ (θ ^ t₁ * (1 - θ) ^ (n * ℓ - t₁)) *
    ∑ ℓ₁ ∈ Finset.range (ℓ + 1),
      (Nat.choose ℓ ℓ₁ : ℝ) * θ ^ ℓ₁ * (1 - θ) ^ (ℓ - ℓ₁) *
        Real.log ((θ ^ ℓ₁ * (1 - θ) ^ (ℓ - ℓ₁)) / qHat t₁ ℓ₁))]
  refine Finset.sum_congr rfl fun t₁ _ ↦ by ring

/-! ### Section IV, Eqs. (24)–(26): Conditional add-$\beta$ predictor and Dirichlet prior -/

/-- **Conditional add-$\beta$ single-step probability** of predicting $y_j = 1$ (`true`) given
past batches $x^n$ and prefix $y^{j-1}$ (Eq. (25)):
$$\hat{p}_\beta(y_j = 1 \mid x^n, y^{j-1}) = \frac{t_1 + \ell_1^{(j-1)} + \beta}{t + j + 2\beta}$$
(with $0$-indexed step $j \in \{0, \dots, \ell - 1\}$ corresponding to $i - 1$ in Eq. (25)). -/
def addBetaStepProb (n ℓ : ℕ) (β : ℝ) (j : Fin ℓ)
    (x : Fin n → (Fin ℓ → Bool)) (yPref : Fin j.1 → Bool) : ℝ :=
  ((batchOnesCount x : ℝ) + (onesCount yPref : ℝ) + β) /
    ((n * ℓ : ℝ) + (j.1 : ℝ) + 2 * β)

theorem one_sub_addBetaStepProb (n ℓ : ℕ) {β : ℝ} (hβ : 0 < β) (j : Fin ℓ)
    (x : Fin n → (Fin ℓ → Bool)) (yPref : Fin j.1 → Bool) :
    1 - addBetaStepProb n ℓ β j x yPref =
      ((batchZerosCount x : ℝ) + (zerosCount yPref : ℝ) + β) /
        ((n * ℓ : ℝ) + (j.1 : ℝ) + 2 * β) := by
  have hden : (0 : ℝ) < (n * ℓ : ℝ) + (j.1 : ℝ) + 2 * β := by positivity
  have ht : (batchOnesCount x : ℝ) + (batchZerosCount x : ℝ) = (n * ℓ : ℝ) := by
    exact_mod_cast batchOnesCount_add_batchZerosCount x
  have hj : (onesCount yPref : ℝ) + (zerosCount yPref : ℝ) = (j.1 : ℝ) := by
    exact_mod_cast onesCount_add_zerosCount yPref
  dsimp [addBetaStepProb]
  rw [one_sub_div hden.ne']
  congr 1
  linarith

theorem addBetaStepProb_pos (n ℓ : ℕ) {β : ℝ} (hβ : 0 < β) (j : Fin ℓ)
    (x : Fin n → (Fin ℓ → Bool)) (yPref : Fin j.1 → Bool) :
    0 < addBetaStepProb n ℓ β j x yPref := by
  dsimp [addBetaStepProb]
  positivity

theorem addBetaStepProb_lt_one (n ℓ : ℕ) {β : ℝ} (hβ : 0 < β) (j : Fin ℓ)
    (x : Fin n → (Fin ℓ → Bool)) (yPref : Fin j.1 → Bool) :
    addBetaStepProb n ℓ β j x yPref < 1 := by
  have hsub : 0 < 1 - addBetaStepProb n ℓ β j x yPref := by
    rw [one_sub_addBetaStepProb n ℓ hβ j x yPref]
    positivity
  linarith

/-- Single-step conditional add-$\beta$ distribution on `Bool` (Eq. (25)). -/
def addBetaStepPMF (n ℓ : ℕ) (β : ℝ) (hβ : 0 < β) (j : Fin ℓ)
    (x : Fin n → (Fin ℓ → Bool)) (yPref : Fin j.1 → Bool) : PMF Bool :=
  bernoulliBoolPMF (addBetaStepProb n ℓ β j x yPref)
    (addBetaStepProb_pos n ℓ hβ j x yPref).le
    (addBetaStepProb_lt_one n ℓ hβ j x yPref).le

theorem addBetaStepPMF_toReal (n ℓ : ℕ) (β : ℝ) (hβ : 0 < β) (j : Fin ℓ)
    (x : Fin n → (Fin ℓ → Bool)) (yPref : Fin j.1 → Bool) (b : Bool) :
    (addBetaStepPMF n ℓ β hβ j x yPref b).toReal =
      if b then addBetaStepProb n ℓ β j x yPref else 1 - addBetaStepProb n ℓ β j x yPref :=
  bernoulliBoolPMF_toReal _ _ _ b

/-- **Conditional add-$\beta$ batch predictor** (Eq. (24)):
$\hat{p}_\beta(y^\ell \mid x^n) = \prod_{j=1}^\ell \hat{p}_\beta(y_j \mid x^n, y^{j-1})$. -/
def condAddBetaPredictor (n ℓ : ℕ) (β : ℝ) (hβ : 0 < β)
    (x : Fin n → (Fin ℓ → Bool)) : PMF (Fin ℓ → Bool) :=
  sequentialPredictor (fun j (_ : Fin 0 → Bool) yPref ↦ addBetaStepPMF n ℓ β hβ j x yPref)
    Fin.elim0

/-- Pochhammer product identity for the numerator of the add-$\beta$ sequential product over any
binary sequence $y \in \{0, 1\}^\ell$: the product of $(t_1 + \ell_1^{(j)} + \beta)$ over `true`
steps and $(t_0 + \ell_0^{(j)} + \beta)$ over `false` steps depends only on the total counts
$\mathrm{onesCount}\ y$ and $\mathrm{zerosCount}\ y$. -/
theorem prod_addBeta_numerators (ℓ : ℕ) (t₁ t₀ : ℝ) (β : ℝ) (y : Fin ℓ → Bool) :
    (∏ j : Fin ℓ,
      (if y j then t₁ + (onesCount (seqPrefix y j) : ℝ) + β
       else t₀ + (zerosCount (seqPrefix y j) : ℝ) + β)) =
      (∏ k ∈ Finset.range (onesCount y), (t₁ + (k : ℝ) + β)) *
        (∏ k ∈ Finset.range (zerosCount y), (t₀ + (k : ℝ) + β)) := by
  induction ℓ with
  | zero =>
    simp [onesCount_zero, zerosCount_zero]
  | succ ℓ ih =>
    let y₀ : Fin ℓ → Bool := fun j ↦ y j.castSucc
    let b : Bool := y (Fin.last ℓ)
    have hy : y = Fin.snoc y₀ b := by
      ext j
      cases j using Fin.lastCases with
      | last => simp [y₀, b, Fin.snoc_last]
      | cast k => simp [y₀, b, Fin.snoc_castSucc]
    rw [Fin.prod_univ_castSucc]
    have hinit : (∏ j : Fin ℓ,
        (if y j.castSucc then t₁ + (onesCount (seqPrefix y j.castSucc) : ℝ) + β
         else t₀ + (zerosCount (seqPrefix y j.castSucc) : ℝ) + β)) =
        (∏ k ∈ Finset.range (onesCount y₀), (t₁ + (k : ℝ) + β)) *
          (∏ k ∈ Finset.range (zerosCount y₀), (t₀ + (k : ℝ) + β)) := by
      rw [← ih y₀]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hpref : seqPrefix y j.castSucc = seqPrefix y₀ j := by
        ext k
        simp [seqPrefix_apply, y₀]
        rfl
      rw [hpref]
    have hlast_pref : seqPrefix y (Fin.last ℓ) = y₀ := by
      ext k
      simp [seqPrefix_apply, y₀]
      rfl
    have hones : onesCount y = onesCount y₀ + (if b then 1 else 0) := by
      rw [hy, onesCount_snoc]
    have hzeros : zerosCount y = zerosCount y₀ + (if b then 0 else 1) := by
      rw [hy, zerosCount_snoc]
    rw [hinit, hlast_pref, hones, hzeros]
    change ((∏ k ∈ Finset.range (onesCount y₀), (t₁ + (k : ℝ) + β)) *
        (∏ k ∈ Finset.range (zerosCount y₀), (t₀ + (k : ℝ) + β))) *
      (if b then t₁ + (onesCount y₀ : ℝ) + β else t₀ + (zerosCount y₀ : ℝ) + β) = _
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [Finset.prod_range_succ, mul_assoc]
    · simp only [↓reduceIte, add_zero]
      rw [Finset.prod_range_succ]
      ring

/-- Closed-form Pochhammer representation of the conditional add-$\beta$ predictor
$\hat{p}_\beta(y^\ell \mid x^n)$ (Eqs. (24)–(25)), showing that $\hat{p}_\beta(y^\ell \mid x^n)$
depends only on $t_1 = \mathrm{batchOnesCount}\ x$ and $\ell_1 = \mathrm{onesCount}\ y$. -/
theorem condAddBetaPredictor_toReal_eq_prod_range (n ℓ : ℕ) (β : ℝ) (hβ : 0 < β)
    (x : Fin n → (Fin ℓ → Bool)) (y : Fin ℓ → Bool) :
    (condAddBetaPredictor n ℓ β hβ x y).toReal =
      ((∏ k ∈ Finset.range (onesCount y), ((batchOnesCount x : ℝ) + (k : ℝ) + β)) *
        (∏ k ∈ Finset.range (zerosCount y), ((batchZerosCount x : ℝ) + (k : ℝ) + β))) /
      (∏ j ∈ Finset.range ℓ, ((n * ℓ : ℝ) + (j : ℝ) + 2 * β)) := by
  rw [condAddBetaPredictor, sequentialPredictor_toReal]
  have hstep : ∀ j : Fin ℓ,
      (addBetaStepPMF n ℓ β hβ j x (seqPrefix y j) (y j)).toReal =
      (if y j then (batchOnesCount x : ℝ) + (onesCount (seqPrefix y j) : ℝ) + β
       else (batchZerosCount x : ℝ) + (zerosCount (seqPrefix y j) : ℝ) + β) /
      ((n * ℓ : ℝ) + (j.1 : ℝ) + 2 * β) := by
    intro j
    rw [addBetaStepPMF_toReal, one_sub_addBetaStepProb n ℓ hβ, addBetaStepProb]
    cases y j <;> simp
  simp_rw [hstep]
  rw [Finset.prod_div_distrib, prod_addBeta_numerators,
    Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ (n * ℓ : ℝ) + (j : ℝ) + 2 * β)]

/-- **Symmetric Dirichlet / $\mathrm{Beta}(\beta, \beta)$ prior density formula** on $(0, 1)$
(Eq. (26)): for $\theta \in (0, 1)$,
$w(\theta) = \frac{\Gamma(2\beta)}{\Gamma(\beta)^2} \theta^{\beta - 1} (1 - \theta)^{\beta - 1}$. -/
theorem betaPDFReal_symm_eq {β θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.betaPDFReal β β θ =
      (Real.Gamma (2 * β) / (Real.Gamma β) ^ 2) * θ ^ (β - 1) * (1 - θ) ^ (β - 1) := by
  rw [ProbabilityTheory.betaPDFReal, ite_eq_left_iff.mpr (fun h ↦ (h ⟨hθ.1, hθ.2⟩).elim),
    ProbabilityTheory.beta, one_div_div, ← two_mul, ← sq]

/-- At $\beta = 1$, the symmetric Dirichlet / $\mathrm{Beta}(1, 1)$ density (Eq. (26)) equals $1$
on $(0, 1)$, corresponding to the uniform distribution on $[0, 1]$. -/
theorem betaPDFReal_one_eq_one {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.betaPDFReal 1 1 θ = 1 := by
  rw [betaPDFReal_symm_eq hθ]
  norm_num [Real.Gamma_one, Real.Gamma_two]

/-! ### General symmetric Dirichlet($\beta$) prior and equivalence with add-$\beta$ predictors -/

/-- **Real Euler Beta integral identity** for natural counts $a, b \in \mathbb{N}$ and $\beta > 0$:
$$\int_0^1 \theta^{a + \beta - 1} (1 - \theta)^{b + \beta - 1}\,d\theta
  = \frac{\Gamma(a + \beta)\,\Gamma(b + \beta)}{\Gamma(a + b + 2\beta)}.$$ -/
theorem intervalIntegral_rpow_mul_one_sub_rpow {β : ℝ} (hβ : 0 < β) (a b : ℕ) :
    (∫ θ in (0 : ℝ)..1, θ ^ ((a : ℝ) + β - 1) * (1 - θ) ^ ((b : ℝ) + β - 1)) =
      Real.Gamma ((a : ℝ) + β) * Real.Gamma ((b : ℝ) + β) /
        Real.Gamma ((a : ℝ) + (b : ℝ) + 2 * β) := by
  let u : ℝ := (a : ℝ) + β; let v : ℝ := (b : ℝ) + β
  have hu : 0 < u := (by positivity); have hv : 0 < v := (by positivity)
  have hc := Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ) (by simpa) (by simpa)
  have hcongr : (∫ θ in (0 : ℝ)..1, ((θ ^ (u - 1) * (1 - θ) ^ (v - 1) : ℝ) : ℂ)) =
      Complex.betaIntegral (u : ℂ) (v : ℂ) := by
    dsimp [Complex.betaIntegral]; refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hθ
    push_cast; rw [Complex.ofReal_cpow hθ.1, Complex.ofReal_cpow (sub_nonneg.2 hθ.2)]
    push_cast; rfl
  have hreal_c : ((∫ θ in (0 : ℝ)..1, θ ^ (u - 1) * (1 - θ) ^ (v - 1) : ℝ) : ℂ) =
      ((Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, hcongr, hc, ← Complex.ofReal_add,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast; rfl
  have hval := Complex.ofReal_injective hreal_c
  have huv : u + v = (a : ℝ) + (b : ℝ) + 2 * β := by dsimp [u, v]; ring
  simpa [u, v, huv] using hval

private theorem integral_betaMeasure_symm_of_eq_pow {β : ℝ} (hβ : 0 < β) (a b : ℕ)
    (f : ℝ → ℝ) (hf : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, f θ = θ ^ a * (1 - θ) ^ b) :
    (∫ θ, f θ ∂ProbabilityTheory.betaMeasure β β) =
      (Real.Gamma (2 * β) / (Real.Gamma β) ^ 2) *
        (Real.Gamma ((a : ℝ) + β) * Real.Gamma ((b : ℝ) + β) /
          Real.Gamma ((a : ℝ) + (b : ℝ) + 2 * β)) := by
  have hm : Measurable (ProbabilityTheory.betaPDF β β) :=
    (ProbabilityTheory.measurable_betaPDFReal β β).ennreal_ofReal
  rw [ProbabilityTheory.betaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo (0 : ℝ) 1) fun θ hθ ↦ by
    simp only [ProbabilityTheory.betaPDF, ProbabilityTheory.betaPDFReal, Set.mem_Ioo] at hθ ⊢
    rw [ite_eq_right_iff.mpr (fun h ↦ (hθ h).elim), ENNReal.ofReal_zero, ENNReal.toReal_zero,
      zero_smul]]
  have hcongr : (∫ θ in Set.Ioo (0 : ℝ) 1,
      (ProbabilityTheory.betaPDF β β θ).toReal • f θ) =
      ∫ θ in Set.Ioo (0 : ℝ) 1, (Real.Gamma (2 * β) / (Real.Gamma β) ^ 2) *
        (θ ^ ((a : ℝ) + β - 1) * (1 - θ) ^ ((b : ℝ) + β - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    rw [smul_eq_mul, ProbabilityTheory.betaPDF,
      ENNReal.toReal_ofReal (ProbabilityTheory.betaPDFReal_pos hθ.1 hθ.2 hβ hβ).le,
      betaPDFReal_symm_eq hθ, hf θ hθ]
    have h1 : θ ^ (β - 1) * θ ^ a = θ ^ ((a : ℝ) + β - 1) := by
      rw [← Real.rpow_natCast θ a, ← Real.rpow_add hθ.1]; congr 1; ring
    have h2 : (1 - θ) ^ (β - 1) * (1 - θ) ^ b = (1 - θ) ^ ((b : ℝ) + β - 1) := by
      rw [← Real.rpow_natCast (1 - θ) b, ← Real.rpow_add (sub_pos.2 hθ.2)]; congr 1; ring
    calc (Real.Gamma (2 * β) / (Real.Gamma β) ^ 2) * θ ^ (β - 1) * (1 - θ) ^ (β - 1) *
          (θ ^ a * (1 - θ) ^ b)
        = (Real.Gamma (2 * β) / (Real.Gamma β) ^ 2) *
            ((θ ^ (β - 1) * θ ^ a) * ((1 - θ) ^ (β - 1) * (1 - θ) ^ b)) := by ring
      _ = (Real.Gamma (2 * β) / (Real.Gamma β) ^ 2) *
            (θ ^ ((a : ℝ) + β - 1) * (1 - θ) ^ ((b : ℝ) + β - 1)) := by rw [h1, h2]
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral_rpow_mul_one_sub_rpow hβ a b]

private theorem prod_range_add_eq_Gamma_div {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (∏ k ∈ Finset.range m, (x + (k : ℝ))) = Real.Gamma (x + (m : ℝ)) / Real.Gamma x := by
  induction m with
  | zero => simp [(Real.Gamma_pos_of_pos hx).ne']
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]; have hxm : 0 < x + (m : ℝ) := (by positivity)
    rw [show x + ((m + 1 : ℕ) : ℝ) = (x + (m : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one hxm.ne']; ring

/-- **General equivalence of the symmetric Dirichlet($\beta$) conditional mixture predictor and the
conditional add-$\beta$ sequential predictor** (Section IV, Eqs. (24)–(26)):
For every $\beta > 0$, the Bayesian conditional mixture predictor under
`ProbabilityTheory.betaMeasure β β` equals `condAddBetaPredictor n ℓ β hβ`. -/
theorem condMixturePredictor_betaMeasure_eq_condAddBetaPredictor (n ℓ : ℕ)
    {β : ℝ} (hβ : 0 < β) :
    condMixturePredictor n (binaryBatchPMF ℓ) (ProbabilityTheory.betaMeasure β β) =
      condAddBetaPredictor n ℓ β hβ := by
  have _ := ProbabilityTheory.isProbabilityMeasureBeta hβ hβ
  funext x; refine PMF.ext fun y ↦ ?_
  have hbatch := integral_betaMeasure_symm_of_eq_pow hβ (batchOnesCount x)
    (batchZerosCount x) (fun θ ↦ (iidBatchPMF n (binaryBatchPMF ℓ θ) x).toReal)
    fun θ hθ ↦ iidBatchPMF_binaryBatchPMF_toReal_eq_pow ⟨hθ.1.le, hθ.2.le⟩ x
  have hjoint := integral_betaMeasure_symm_of_eq_pow hβ
    (batchOnesCount x + onesCount y) (batchZerosCount x + zerosCount y)
    (fun θ ↦ (iidBatchPMF n (binaryBatchPMF ℓ θ) x).toReal * (binaryBatchPMF ℓ θ y).toReal)
    fun θ hθ ↦ by
      rw [iidBatchPMF_binaryBatchPMF_toReal_eq_pow ⟨hθ.1.le, hθ.2.le⟩ x,
        binaryBatchPMF_toReal_eq_pow ⟨hθ.1.le, hθ.2.le⟩ y, pow_add, pow_add]; ring
  have hGβ := Real.Gamma_pos_of_pos hβ
  have hG2β := Real.Gamma_pos_of_pos (show 0 < 2 * β by positivity)
  have hG1 := Real.Gamma_pos_of_pos (show 0 < (batchOnesCount x : ℝ) + β by positivity)
  have hG0 := Real.Gamma_pos_of_pos (show 0 < (batchZerosCount x : ℝ) + β by positivity)
  have hGtot := Real.Gamma_pos_of_pos (show 0 < (n * ℓ : ℝ) + 2 * β by positivity)
  have hGtot2 := Real.Gamma_pos_of_pos (show 0 < (n * ℓ : ℝ) + 2 * β + (ℓ : ℝ) by positivity)
  have ht : (batchOnesCount x : ℝ) + (batchZerosCount x : ℝ) = (n * ℓ : ℝ) := by
    exact_mod_cast batchOnesCount_add_batchZerosCount x
  have hy : (onesCount y : ℝ) + (zerosCount y : ℝ) = (ℓ : ℝ) := by
    exact_mod_cast onesCount_add_zerosCount y
  have hbatch_pos :
      0 < priorBatchProb n (binaryBatchPMF ℓ) (ProbabilityTheory.betaMeasure β β) x := by
    rw [priorBatchProb_def, hbatch, ht]; positivity
  have htr :
      (condMixturePredictor n (binaryBatchPMF ℓ) (ProbabilityTheory.betaMeasure β β) x y).toReal =
        (condAddBetaPredictor n ℓ β hβ x y).toReal := by
    rw [condMixturePredictor_toReal_of_pos (measurable_binaryBatchPMF_toReal ℓ)
        (ProbabilityTheory.betaMeasure β β) x y hbatch_pos,
      priorJointProb_def, priorBatchProb_def, hjoint, hbatch,
      condAddBetaPredictor_toReal_eq_prod_range]
    have hp1 : (∏ k ∈ Finset.range (onesCount y), ((batchOnesCount x : ℝ) + (k : ℝ) + β)) =
        Real.Gamma (((batchOnesCount x + onesCount y : ℕ) : ℝ) + β) /
          Real.Gamma ((batchOnesCount x : ℝ) + β) := by
      convert prod_range_add_eq_Gamma_div (x := (batchOnesCount x : ℝ) + β) (by positivity)
        (onesCount y) using 1
      · refine Finset.prod_congr rfl fun k _ ↦ by ring
      · congr 1; push_cast; ring
    have hp0 : (∏ k ∈ Finset.range (zerosCount y), ((batchZerosCount x : ℝ) + (k : ℝ) + β)) =
        Real.Gamma (((batchZerosCount x + zerosCount y : ℕ) : ℝ) + β) /
          Real.Gamma ((batchZerosCount x : ℝ) + β) := by
      convert prod_range_add_eq_Gamma_div (x := (batchZerosCount x : ℝ) + β) (by positivity)
        (zerosCount y) using 1
      · refine Finset.prod_congr rfl fun k _ ↦ by ring
      · congr 1; push_cast; ring
    have hpd : (∏ j ∈ Finset.range ℓ, ((n * ℓ : ℝ) + (j : ℝ) + 2 * β)) =
        Real.Gamma ((n * ℓ : ℝ) + 2 * β + (ℓ : ℝ)) / Real.Gamma ((n * ℓ : ℝ) + 2 * β) := by
      convert prod_range_add_eq_Gamma_div (x := (n * ℓ : ℝ) + 2 * β) (by positivity) ℓ using 1
      refine Finset.prod_congr rfl fun j _ ↦ by ring
    have hsum_cast : ((batchOnesCount x + onesCount y : ℕ) : ℝ) +
        ((batchZerosCount x + zerosCount y : ℕ) : ℝ) + 2 * β = (n * ℓ : ℝ) + 2 * β + (ℓ : ℝ) := by
      push_cast; linarith
    rw [hp1, hp0, hpd, hsum_cast, ht]
    field_simp [hGβ.ne', hG2β.ne', hG1.ne', hG0.ne', hGtot.ne', hGtot2.ne']
  exact (ENNReal.toReal_eq_toReal_iff'
    ((condMixturePredictor n (binaryBatchPMF ℓ)
      (ProbabilityTheory.betaMeasure β β) x).apply_ne_top y)
    ((condAddBetaPredictor n ℓ β hβ x).apply_ne_top y)).1 htr

/-! ### Section IV, Eq. (32): Uniform Dirichlet($1$) prior and Laplace mixture identity -/

/-- The uniform prior probability measure on $\Theta = [0, 1]$ (Dirichlet distribution with
parameter $\beta = 1$): Lebesgue measure restricted to $[0, 1]$. -/
def uniformUnitPrior : Measure ℝ :=
  volume.restrict (Set.Icc 0 1)

theorem uniformUnitPrior_def : uniformUnitPrior = volume.restrict (Set.Icc 0 1) := by rfl

instance isProbabilityMeasure_uniformUnitPrior : IsProbabilityMeasure uniformUnitPrior := by
  constructor; simp [uniformUnitPrior, Real.volume_Icc]

theorem integral_uniformUnitPrior_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ θ, f θ ∂uniformUnitPrior) = ∫ θ in (0 : ℝ)..1, f θ := by
  rw [uniformUnitPrior, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Rising-factorial identity $\prod_{k=0}^{m-1} (a + k + 1) = \frac{(a + m)!}{a!}$. -/
theorem prod_range_add_one_eq_factorial_div (a m : ℕ) :
    (∏ k ∈ Finset.range m, ((a : ℝ) + (k : ℝ) + 1)) =
      (Nat.factorial (a + m) : ℝ) / (Nat.factorial a : ℝ) := by
  have h := prod_range_add_eq_Gamma_div (x := (a : ℝ) + 1) (by positivity) m
  have hsum : (a : ℝ) + 1 + (m : ℝ) = ((a + m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hsum, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial] at h
  convert h using 1; refine Finset.prod_congr rfl fun k _ ↦ by ring

/-- **Euler Beta / Laplace integral identity** for natural exponents $a, b \in \mathbb{N}$:
$$\int_0^1 \theta^a (1 - \theta)^b\,d\theta = \frac{a!\,b!}{(a + b + 1)!}.$$ -/
theorem intervalIntegral_pow_mul_one_sub_pow (a b : ℕ) :
    (∫ θ in (0 : ℝ)..1, θ ^ a * (1 - θ) ^ b) =
      ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) /
        (Nat.factorial (a + b + 1) : ℝ) := by
  have h := intervalIntegral_rpow_mul_one_sub_rpow zero_lt_one a b
  have hcongr : (∫ θ in (0 : ℝ)..1, θ ^ a * (1 - θ) ^ b) =
      ∫ θ in (0 : ℝ)..1, θ ^ ((a : ℝ) + 1 - 1) * (1 - θ) ^ ((b : ℝ) + 1 - 1) :=
    intervalIntegral.integral_congr fun θ _ ↦ by simp [Real.rpow_natCast]
  have hsum : (a : ℝ) + (b : ℝ) + 2 * 1 = ((a + b + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hcongr, h, hsum, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial]

/-- Factorial-to-binomial-coefficient form of the Beta/Laplace integral:
$$\frac{a!\,b!}{(a + b + 1)!} = \frac{1}{(a + b + 1)\binom{a + b}{a}}.$$ -/
theorem factorial_mul_div_factorial_succ_eq_inv_choose (a b : ℕ) :
    ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) / (Nat.factorial (a + b + 1) : ℝ) =
      (((a + b + 1 : ℝ) * (Nat.choose (a + b) a : ℝ)))⁻¹ := by
  have hchoose_nat : Nat.choose (a + b) a * (Nat.factorial a * Nat.factorial b) =
      Nat.factorial (a + b) := by
    rw [← mul_assoc]
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  have hchoose : (Nat.choose (a + b) a : ℝ) *
      ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) = (Nat.factorial (a + b) : ℝ) := by
    exact_mod_cast hchoose_nat
  have hfac_succ : (Nat.factorial (a + b + 1) : ℝ) =
      (a + b + 1 : ℝ) * (Nat.factorial (a + b) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hfa : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)
  have hfb : (Nat.factorial b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero b)
  rw [hfac_succ, ← hchoose]; field_simp [hfa, hfb]

/-- **Marginal Laplace mixture probability** $\hat{p}_w(y^z) = \int_0^1 \theta^{a}(1-\theta)^b
d\theta$ under the uniform prior $w = \mathrm{uniformUnitPrior}$ (Eq. (32)):
$$\mathrm{laplaceMarginalProb}(a, b) = \frac{a!\,b!}{(a + b + 1)!}
  = \frac{1}{(a + b + 1)\binom{a + b}{a}}.$$ -/
def laplaceMarginalProb (a b : ℕ) : ℝ :=
  ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) / (Nat.factorial (a + b + 1) : ℝ)

theorem laplaceMarginalProb_eq_inv_choose (a b : ℕ) :
    laplaceMarginalProb a b = (((a + b + 1 : ℝ) * (Nat.choose (a + b) a : ℝ)))⁻¹ :=
  factorial_mul_div_factorial_succ_eq_inv_choose a b

theorem laplaceMarginalProb_pos (a b : ℕ) : 0 < laplaceMarginalProb a b := by
  dsimp [laplaceMarginalProb]; positivity

/-- **Equation (32): Integral representation of the Laplace marginal mixture**:
For any sequence $y \in \{0, 1\}^m$ with $a = \mathrm{onesCount}\ y$ and
$b = \mathrm{zerosCount}\ y$,
$$\int_\Theta p_\theta(y^m)\,dw(\theta) = \int_0^1 \theta^a (1 - \theta)^b\,d\theta
  = \frac{a!\,b!}{(m + 1)!} = \frac{1}{(m + 1)\binom{m}{a}}.$$ -/
theorem integral_uniformUnitPrior_binaryBatchPMF (m : ℕ) (y : Fin m → Bool) :
    (∫ θ, (binaryBatchPMF m θ y).toReal ∂uniformUnitPrior) =
      laplaceMarginalProb (onesCount y) (zerosCount y) := by
  rw [integral_uniformUnitPrior_eq_intervalIntegral]
  have hcongr : (∫ θ in (0 : ℝ)..1, (binaryBatchPMF m θ y).toReal) =
      ∫ θ in (0 : ℝ)..1, θ ^ onesCount y * (1 - θ) ^ zerosCount y :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hθ; exact binaryBatchPMF_toReal_eq_pow hθ y
  rw [hcongr, intervalIntegral_pow_mul_one_sub_pow, laplaceMarginalProb]

/-- Prior training batch marginal $p_w(x^n)$ under the uniform prior $w = \mathrm{uniformUnitPrior}$
for $n$ binary batches of length $\ell$. -/
theorem priorBatchProb_binaryBatchPMF_uniformUnitPrior {n ℓ : ℕ}
    (x : Fin n → (Fin ℓ → Bool)) :
    priorBatchProb n (binaryBatchPMF ℓ) uniformUnitPrior x =
      laplaceMarginalProb (batchOnesCount x) (batchZerosCount x) := by
  rw [priorBatchProb_def, integral_uniformUnitPrior_eq_intervalIntegral]
  have hcongr : (∫ θ in (0 : ℝ)..1, (iidBatchPMF n (binaryBatchPMF ℓ θ) x).toReal) =
      ∫ θ in (0 : ℝ)..1, θ ^ batchOnesCount x * (1 - θ) ^ batchZerosCount x :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hθ; exact iidBatchPMF_binaryBatchPMF_toReal_eq_pow hθ x
  rw [hcongr, intervalIntegral_pow_mul_one_sub_pow, laplaceMarginalProb]

/-- Prior joint batch-test marginal $p_w(x^n, y^\ell)$ under the uniform prior
$w = \mathrm{uniformUnitPrior}$. -/
theorem priorJointProb_binaryBatchPMF_uniformUnitPrior {n ℓ : ℕ}
    (x : Fin n → (Fin ℓ → Bool)) (y : Fin ℓ → Bool) :
    priorJointProb n (binaryBatchPMF ℓ) uniformUnitPrior x y =
      laplaceMarginalProb (batchOnesCount x + onesCount y)
        (batchZerosCount x + zerosCount y) := by
  rw [priorJointProb_def, integral_uniformUnitPrior_eq_intervalIntegral]
  have hcongr : (∫ θ in (0 : ℝ)..1,
      (iidBatchPMF n (binaryBatchPMF ℓ θ) x).toReal * (binaryBatchPMF ℓ θ y).toReal) =
      ∫ θ in (0 : ℝ)..1, θ ^ (batchOnesCount x + onesCount y) *
          (1 - θ) ^ (batchZerosCount x + zerosCount y) :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hθ
      rw [iidBatchPMF_binaryBatchPMF_toReal_eq_pow hθ x,
        binaryBatchPMF_toReal_eq_pow hθ y, pow_add, pow_add]; ring
  rw [hcongr, intervalIntegral_pow_mul_one_sub_pow, laplaceMarginalProb]

/-- Ratio form of the conditional mixture predictor $\hat{p}_w(y^\ell \mid x^n)$ under the uniform
prior $w = \mathrm{uniformUnitPrior}$ in terms of `laplaceMarginalProb`. -/
theorem condMixturePredictor_uniformUnitPrior_toReal_eq_div {n ℓ : ℕ}
    (x : Fin n → (Fin ℓ → Bool)) (y : Fin ℓ → Bool) :
    (condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior x y).toReal =
      laplaceMarginalProb (batchOnesCount x + onesCount y)
        (batchZerosCount x + zerosCount y) /
      laplaceMarginalProb (batchOnesCount x) (batchZerosCount x) := by
  have hpos : 0 < priorBatchProb n (binaryBatchPMF ℓ) uniformUnitPrior x := by
    rw [priorBatchProb_binaryBatchPMF_uniformUnitPrior]; exact laplaceMarginalProb_pos _ _
  rw [condMixturePredictor_toReal_of_pos (measurable_binaryBatchPMF_toReal ℓ)
    uniformUnitPrior x y hpos, priorJointProb_binaryBatchPMF_uniformUnitPrior,
    priorBatchProb_binaryBatchPMF_uniformUnitPrior]

/-- Closed-form binomial-coefficient formula for the uniform conditional mixture predictor
$\hat{p}_w(y^\ell \mid x^n)$ with $t = n\ell$, $t_1 = \mathrm{batchOnesCount}\ x$, and
$\ell_1 = \mathrm{onesCount}\ y$:
$$\hat{p}_w(y^\ell \mid x^n) =
  \frac{(t + 1)\binom{t}{t_1}}{(t + \ell + 1)\binom{t + \ell}{t_1 + \ell_1}}.$$ -/
theorem condMixturePredictor_uniformUnitPrior_toReal_eq_choose {n ℓ : ℕ}
    (x : Fin n → (Fin ℓ → Bool)) (y : Fin ℓ → Bool) :
    (condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior x y).toReal =
      ((Nat.choose (n * ℓ) (batchOnesCount x) : ℝ) * (n * ℓ + 1 : ℝ)) /
        ((Nat.choose (n * ℓ + ℓ) (batchOnesCount x + onesCount y) : ℝ) *
          (n * ℓ + ℓ + 1 : ℝ)) := by
  rw [condMixturePredictor_uniformUnitPrior_toReal_eq_div,
    laplaceMarginalProb_eq_inv_choose, laplaceMarginalProb_eq_inv_choose]
  have ht : batchOnesCount x + batchZerosCount x = n * ℓ := batchOnesCount_add_batchZerosCount x
  have hty : (batchOnesCount x + onesCount y) + (batchZerosCount x + zerosCount y) = n * ℓ + ℓ := by
    have hy := onesCount_add_zerosCount y; omega
  have htR : (batchOnesCount x : ℝ) + (batchZerosCount x : ℝ) = (n * ℓ : ℝ) := by exact_mod_cast ht
  have htyR : ((batchOnesCount x + onesCount y : ℕ) : ℝ) +
      ((batchZerosCount x + zerosCount y : ℕ) : ℝ) = (n * ℓ : ℝ) + (ℓ : ℝ) := by
    exact_mod_cast hty
  rw [ht, hty, htR, htyR, inv_div_inv]; ring

/-- The conditional add-$1$ (Laplace) sequential predictor evaluates to the exact ratio of
Laplace marginal probabilities. -/
theorem condAddBetaPredictor_one_toReal_eq_div {n ℓ : ℕ}
    (x : Fin n → (Fin ℓ → Bool)) (y : Fin ℓ → Bool) :
    (condAddBetaPredictor n ℓ 1 zero_lt_one x y).toReal =
      laplaceMarginalProb (batchOnesCount x + onesCount y)
        (batchZerosCount x + zerosCount y) /
      laplaceMarginalProb (batchOnesCount x) (batchZerosCount x) := by
  rw [condAddBetaPredictor_toReal_eq_prod_range, prod_range_add_one_eq_factorial_div,
    prod_range_add_one_eq_factorial_div]
  have hden : (∏ j ∈ Finset.range ℓ, ((n * ℓ : ℝ) + (j : ℝ) + 2 * 1)) =
      (Nat.factorial (n * ℓ + 1 + ℓ) : ℝ) / (Nat.factorial (n * ℓ + 1) : ℝ) := by
    convert prod_range_add_one_eq_factorial_div (n * ℓ + 1) ℓ using 2 with j; push_cast; ring
  have ht : batchOnesCount x + batchZerosCount x = n * ℓ := batchOnesCount_add_batchZerosCount x
  have hty : (batchOnesCount x + onesCount y) + (batchZerosCount x + zerosCount y) + 1 =
      n * ℓ + 1 + ℓ := by have hy := onesCount_add_zerosCount y; omega
  dsimp [laplaceMarginalProb]; rw [hden, ht, hty]
  have hf1 : (Nat.factorial (batchOnesCount x) : ℝ) ≠ 0 := by positivity
  have hf2 : (Nat.factorial (batchZerosCount x) : ℝ) ≠ 0 := by positivity
  have hf3 : (Nat.factorial (n * ℓ + 1) : ℝ) ≠ 0 := by positivity
  have hf4 : (Nat.factorial (n * ℓ + 1 + ℓ) : ℝ) ≠ 0 := by positivity
  field_simp [hf1, hf2, hf3, hf4]

/-- **Equivalence of the Bayesian uniform mixture predictor and the conditional add-$1$ (Laplace)
sequential predictor** (Section IV, Eqs. (24)–(26) and (32)):
For the uniform Dirichlet($1$) prior $w = \mathrm{uniformUnitPrior}$, the conditional mixture
predictor $\hat{p}_w(y^\ell \mid x^n)$ coincides identically with the online conditional add-$1$
predictor $\hat{p}_1(y^\ell \mid x^n)$. -/
theorem condMixturePredictor_uniformUnitPrior_eq_condAddBetaPredictor (n ℓ : ℕ) :
    condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior =
      condAddBetaPredictor n ℓ 1 zero_lt_one := by
  funext x; refine PMF.ext fun y ↦ ?_
  have htr : (condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior x y).toReal =
      (condAddBetaPredictor n ℓ 1 zero_lt_one x y).toReal := by
    rw [condMixturePredictor_uniformUnitPrior_toReal_eq_div, condAddBetaPredictor_one_toReal_eq_div]
  exact (ENNReal.toReal_eq_toReal_iff'
    ((condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior x).apply_ne_top y)
    ((condAddBetaPredictor n ℓ 1 zero_lt_one x).apply_ne_top y)).1 htr

theorem condMixturePredictor_uniformUnitPrior_toReal_pos {n ℓ : ℕ}
    (x : Fin n → (Fin ℓ → Bool)) (y : Fin ℓ → Bool) :
    0 < (condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior x y).toReal := by
  rw [condMixturePredictor_uniformUnitPrior_toReal_eq_div]
  exact div_pos (laplaceMarginalProb_pos _ _) (laplaceMarginalProb_pos _ _)

/-! ### Domain-exact $[0, 1]$-indexed binary i.i.d. family and uniform prior for Theorem 2 -/

/-- **Memoryless binary i.i.d. batch family** indexed by $\Theta = [0, 1]$ (Section IV). -/
def binaryIIDFamily (ℓ : ℕ) (θ : Set.Icc (0 : ℝ) 1) : PMF (Fin ℓ → Bool) :=
  binaryBatchPMF ℓ θ.1

@[simp]
theorem binaryIIDFamily_apply (ℓ : ℕ) (θ : Set.Icc (0 : ℝ) 1) :
    binaryIIDFamily ℓ θ = binaryBatchPMF ℓ θ.1 := by rfl

theorem measurable_binaryIIDFamily_toReal (ℓ : ℕ) (y : Fin ℓ → Bool) :
    Measurable fun θ : Set.Icc (0 : ℝ) 1 ↦ (binaryIIDFamily ℓ θ y).toReal :=
  (measurable_binaryBatchPMF_toReal ℓ y).comp measurable_subtype_coe

/-- Uniform prior probability measure on $\Theta = [0, 1]$, obtained by pulling back
`uniformUnitPrior` along `Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ`. -/
def uniformIccPrior : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap Subtype.val uniformUnitPrior

instance isProbabilityMeasure_uniformIccPrior : IsProbabilityMeasure uniformIccPrior := by
  constructor
  rw [uniformIccPrior, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.2 hs)
      uniformUnitPrior MeasurableSet.univ,
    Set.image_univ, Subtype.range_coe]
  simp [uniformUnitPrior, Real.volume_Icc]

theorem integral_uniformIccPrior (f : ℝ → ℝ) :
    (∫ θ : Set.Icc (0 : ℝ) 1, f θ.1 ∂uniformIccPrior) = ∫ θ, f θ ∂uniformUnitPrior := by
  rw [uniformIccPrior, MeasureTheory.integral_subtype_comap measurableSet_Icc f,
    uniformUnitPrior, Measure.restrict_restrict measurableSet_Icc, Set.inter_self]

theorem condMutualInfo_binaryIIDFamily_uniformIccPrior (n ℓ : ℕ) :
    condMutualInfo n (binaryIIDFamily ℓ) uniformIccPrior =
      condMutualInfo n (binaryBatchPMF ℓ) uniformUnitPrior := by
  have hbatch : ∀ x, priorBatchProb n (binaryIIDFamily ℓ) uniformIccPrior x =
      priorBatchProb n (binaryBatchPMF ℓ) uniformUnitPrior x := fun x ↦ by
    rw [priorBatchProb_def, priorBatchProb_def]
    simp_rw [binaryIIDFamily_apply]
    exact integral_uniformIccPrior (fun θ ↦ (iidBatchPMF n (binaryBatchPMF ℓ θ) x).toReal)
  have hjoint : ∀ x y, priorJointProb n (binaryIIDFamily ℓ) uniformIccPrior x y =
      priorJointProb n (binaryBatchPMF ℓ) uniformUnitPrior x y := fun x y ↦ by
    rw [priorJointProb_def, priorJointProb_def]
    simp_rw [binaryIIDFamily_apply]
    exact integral_uniformIccPrior
      (fun θ ↦ (iidBatchPMF n (binaryBatchPMF ℓ θ) x).toReal * (binaryBatchPMF ℓ θ y).toReal)
  have hmix : condMixturePredictor n (binaryIIDFamily ℓ) uniformIccPrior =
      condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior := by
    funext x; refine PMF.ext fun y ↦ ?_
    have hposU : 0 < priorBatchProb n (binaryBatchPMF ℓ) uniformUnitPrior x := by
      rw [priorBatchProb_binaryBatchPMF_uniformUnitPrior]; exact laplaceMarginalProb_pos _ _
    have hposI : 0 < priorBatchProb n (binaryIIDFamily ℓ) uniformIccPrior x := by
      rwa [hbatch x]
    have htr : (condMixturePredictor n (binaryIIDFamily ℓ) uniformIccPrior x y).toReal =
        (condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior x y).toReal := by
      rw [condMixturePredictor_toReal_of_pos (measurable_binaryIIDFamily_toReal ℓ)
          uniformIccPrior x y hposI,
        condMixturePredictor_toReal_of_pos (measurable_binaryBatchPMF_toReal ℓ)
          uniformUnitPrior x y hposU, hjoint x y, hbatch x]
    exact (ENNReal.toReal_eq_toReal_iff'
      ((condMixturePredictor n (binaryIIDFamily ℓ) uniformIccPrior x).apply_ne_top y)
      ((condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior x).apply_ne_top y)).1 htr
  rw [condMutualInfo_def, condMutualInfo_def, hmix]
  simp_rw [batchRegret_def, binaryIIDFamily_apply]
  exact integral_uniformIccPrior (fun θ ↦
    ∑ x : Fin n → (Fin ℓ → Bool), (iidBatchPMF n (binaryBatchPMF ℓ θ) x).toReal *
      ∑ y : Fin ℓ → Bool, (binaryBatchPMF ℓ θ y).toReal *
        Real.log ((binaryBatchPMF ℓ θ y).toReal /
          (condMixturePredictor n (binaryBatchPMF ℓ) uniformUnitPrior x y).toReal))

theorem condMutualInfoENN_binaryIIDFamily_uniformIccPrior (n ℓ : ℕ) :
    condMutualInfoENN n (binaryIIDFamily ℓ) uniformIccPrior =
      ENNReal.ofReal (condMutualInfo n (binaryBatchPMF ℓ) uniformUnitPrior) := by
  rw [condMutualInfoENN_eq_ofReal_condMutualInfo (measurable_binaryIIDFamily_toReal ℓ)
      uniformIccPrior,
    condMutualInfo_binaryIIDFamily_uniformIccPrior]

end Papers.arxiv_2508_10282
