module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Chornomaz, Yonatan Koren, Shay
   Moran, Tom Waknine, "Agnostic Learning under Targeted Poisoning: Optimal Rates and the Role
   of Randomness", arXiv:2506.03075 (v1), https://arxiv.org/abs/2506.03075. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Preliminaries for Agnostic Learning under Targeted Poisoning

Foundational definitions and preliminary lemmas for agnostic binary classification under
instance-targeted data poisoning with private and public learner randomness, proved under
standard Lean axioms:
- Binary labels (`Bool`), real embedding `labelToReal`, pointwise $0$-$1$ loss `labelLoss`, and
  empirical sample loss `sampleLoss` ($L_S(h)$).
- Discrete probability distributions (`PMF`), expectation `pmfExpect`, i.i.d. $n$-sample product
  distributions `samplePMF` ($\mathcal{D}^n$) with coordinate and embedding projection laws,
  population loss `popLoss` ($L_{\mathcal{D}}(h)$), and optimal concept-class loss `optLoss`
  ($\inf_{h \in \mathcal{H}} L_{\mathcal{D}}(h)$).
- Internal randomness measure `seedMeasure` ($\mathcal{U}(0, 1)$), seed expectation `seedExpect`,
  randomized learning rules `RandomizedLearner` with marginal predictors
  `RandomizedLearner.marginal` and threshold-coupled representations `RandomizedLearner.ofMarginal`.
- Normalized Hamming distance `normHammingDist` ($\mathtt{d}_H(S, S')$), Hamming balls
  `hammingBall` ($B_\eta(S)$), private-randomness $\eta$-adversarial loss `advLoss`
  ($L_{\mathcal{D}, \eta}(\mathcal{A}, n)$), public-randomness $\eta$-adversarial loss
  `pubAdvLoss` ($L_{\mathcal{D}, \eta}^{\mathtt{pub}}(\mathcal{A}, n)$), excess errors
  `excessError`, `pubExcessError`, `cleanExcessError`, and $\eta$-prediction stability
  `predStability` ($\lambda_n(\mathcal{A} \mid \mathcal{D}, \eta)$) with its decomposition bound.
- Binary concept shattering `Shatters`, Vapnik–Chervonenkis dimension predicates `HasVCDimLe`,
  `HasVCDim`, and extended-valued dimension `vcDim` ($\mathtt{VC}(\mathcal{H})$), finite-set
  equivalence `AgreeOn` ($\sim_X$), representative sets `IsRepSetOn`, `repSetOn`, `sampleRepSet`,
  and the Sauer–Shelah binomial and exponential-polynomial bounds.

## Main declarations

- `Papers.arxiv-2506.03075.labelToReal`, `Papers.arxiv-2506.03075.labelLoss`,
  `Papers.arxiv-2506.03075.sampleLoss`: binary label embedding, pointwise loss, and empirical loss.
- `Papers.arxiv-2506.03075.pmfExpect`, `Papers.arxiv-2506.03075.samplePMF`,
  `Papers.arxiv-2506.03075.samplePMF_apply`, `Papers.arxiv-2506.03075.samplePMF_map_eval`,
  `Papers.arxiv-2506.03075.samplePMF_map_emb`, `Papers.arxiv-2506.03075.popLoss`,
  `Papers.arxiv-2506.03075.optLoss`: discrete expectations, product sample distributions, and
  population/optimal losses.
- `Papers.arxiv-2506.03075.seedMeasure`, `Papers.arxiv-2506.03075.seedExpect`,
  `Papers.arxiv-2506.03075.RandomizedLearner`, `Papers.arxiv-2506.03075.learnerLoss`,
  `Papers.arxiv-2506.03075.normHammingDist`, `Papers.arxiv-2506.03075.hammingBall`,
  `Papers.arxiv-2506.03075.advLoss`, `Papers.arxiv-2506.03075.pubAdvLoss`,
  `Papers.arxiv-2506.03075.excessError`, `Papers.arxiv-2506.03075.pubExcessError`,
  `Papers.arxiv-2506.03075.cleanExcessError`, `Papers.arxiv-2506.03075.predStability`,
  `Papers.arxiv-2506.03075.advLoss_le_predStability_add_learnerLoss`,
  `Papers.arxiv-2506.03075.excessError_le_predStability_add_cleanExcessError`: randomized learners,
  Hamming balls, adversarial losses, excess error, and prediction stability decomposition.
- `Papers.arxiv-2506.03075.Shatters`, `Papers.arxiv-2506.03075.HasVCDimLe`,
  `Papers.arxiv-2506.03075.HasVCDim`, `Papers.arxiv-2506.03075.vcDim`,
  `Papers.arxiv-2506.03075.AgreeOn`, `Papers.arxiv-2506.03075.IsRepSetOn`,
  `Papers.arxiv-2506.03075.repSetOn`, `Papers.arxiv-2506.03075.sampleRepSet`,
  `Papers.arxiv-2506.03075.card_repSetOn_le_sum_choose`,
  `Papers.arxiv-2506.03075.card_repSetOn_le_exp_mul_div_pow`,
  `Papers.arxiv-2506.03075.card_sampleRepSet_le_exp_mul_div_pow`: Vapnik–Chervonenkis dimension,
  representative sets, and Sauer–Shelah bounds.

## Source correspondence

Corresponds to `arXiv-version.tex` (`arXiv:2506.03075v1`):
- Section 4 (`\label{sec:preliminaries}`, lines 710–770): `\label{Def:Adv-risk}`, Definition 3,
  and line 997.
- Section 5.1.1 (`\label{Def:Stable}`, lines 845–862, and `\eqref{eq-stability}`).

## Formalization Notes

- In Lemma 4 (`\label{Lem:Sauer}`, line 764 of `arXiv:2506.03075v1`), the upper binomial index in
  $\sum_{i=0}^d \binom{n}{d}$ is a typographical slip for $\sum_{i=0}^d \binom{n}{i}$ (proved in
  `card_repSetOn_le_sum_choose`; see `README.md#formalization-notes`).
- In the inline remark following Definition 5 (line 856 of `arXiv:2506.03075v1`),
  $\lambda_n(\mathcal{A} \mid \mathcal{D}, \eta) \le L_{\mathcal{D}, \eta}(\mathcal{A}, n)$ holds
  for threshold-coupled learners (`predStability_ofMarginal_le_advLoss`) while general
  seed-dependent learners satisfy $\lambda_n \le 2 L_{\mathcal{D}, \eta}$
  (`predStability_le_two_mul_advLoss`; see `README.md#formalization-notes`).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2506_03075

/-! ### 1. Binary Labels, Pointwise Loss, and Empirical Sample Loss -/

/-- Embedding of binary labels `Bool` into `ℝ`, mapping `true` to $1$ and `false` to $0$. -/
def labelToReal (y : Bool) : ℝ := if y then 1 else 0

/-- Definitional expansion of `labelToReal`. -/
lemma labelToReal_def (y : Bool) : labelToReal y = if y then 1 else 0 := rfl

/-- `labelToReal` maps `true` to $1$. -/
@[simp, grind =] theorem labelToReal_true : labelToReal true = 1 := rfl

/-- `labelToReal` maps `false` to $0$. -/
@[simp, grind =] theorem labelToReal_false : labelToReal false = 0 := rfl

/-- `labelToReal y` is non-negative for every binary label $y$. -/
theorem labelToReal_nonneg (y : Bool) : 0 ≤ labelToReal y := by cases y <;> simp

/-- `labelToReal y` is at most $1$ for every binary label $y$. -/
theorem labelToReal_le_one (y : Bool) : labelToReal y ≤ 1 := by cases y <;> simp

/-- `labelToReal y` lies in $[0, 1]$ for every binary label $y$. -/
theorem labelToReal_mem_Icc (y : Bool) : labelToReal y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨labelToReal_nonneg y, labelToReal_le_one y⟩

/-- Pointwise $0$-$1$ loss $|y_1 - y_2|$ on binary labels $y_1, y_2 \in \{0, 1\}$. -/
def labelLoss (y₁ y₂ : Bool) : ℝ := |labelToReal y₁ - labelToReal y₂|

/-- Definitional expansion of `labelLoss`. -/
lemma labelLoss_def (y₁ y₂ : Bool) : labelLoss y₁ y₂ = |labelToReal y₁ - labelToReal y₂| := rfl

/-- The pointwise loss between identical labels vanishes. -/
@[simp, grind =] theorem labelLoss_self (y : Bool) : labelLoss y y = 0 := by simp [labelLoss]

/-- Symmetry of `labelLoss`. -/
theorem labelLoss_comm (y₁ y₂ : Bool) : labelLoss y₁ y₂ = labelLoss y₂ y₁ :=
  abs_sub_comm (labelToReal y₁) (labelToReal y₂)

/-- Indicator characterization of `labelLoss`: $0$ when $y_1 = y_2$ and $1$ otherwise. -/
theorem labelLoss_eq_ite (y₁ y₂ : Bool) : labelLoss y₁ y₂ = if y₁ = y₂ then 0 else 1 := by
  cases y₁ <;> cases y₂ <;> simp [labelLoss]

/-- Non-negativity of `labelLoss`. -/
theorem labelLoss_nonneg (y₁ y₂ : Bool) : 0 ≤ labelLoss y₁ y₂ := abs_nonneg _

/-- Upper bound `labelLoss y₁ y₂ ≤ 1`. -/
theorem labelLoss_le_one (y₁ y₂ : Bool) : labelLoss y₁ y₂ ≤ 1 := by
  rw [labelLoss_eq_ite]; split_ifs <;> norm_num

/-- `labelLoss y₁ y₂` lies in $[0, 1]$. -/
theorem labelLoss_mem_Icc (y₁ y₂ : Bool) : labelLoss y₁ y₂ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨labelLoss_nonneg y₁ y₂, labelLoss_le_one y₁ y₂⟩

/-- Triangle inequality for `labelLoss`. -/
theorem labelLoss_triangle (y₁ y₂ y₃ : Bool) :
    labelLoss y₁ y₃ ≤ labelLoss y₁ y₂ + labelLoss y₂ y₃ :=
  abs_sub_le (labelToReal y₁) (labelToReal y₂) (labelToReal y₃)

/-- Evaluating `labelLoss` against `false` yields `labelToReal y`. -/
@[simp, grind =] theorem labelLoss_false_right (y : Bool) :
    labelLoss y false = labelToReal y := by cases y <;> simp [labelLoss]

/-- Evaluating `labelLoss` against `true` yields $1 - \mathrm{labelToReal}(y)$. -/
@[simp, grind =] theorem labelLoss_true_right (y : Bool) :
    labelLoss y true = 1 - labelToReal y := by cases y <;> simp [labelLoss]

/-- Empirical sample loss $L_S(h) := \frac{1}{n} \sum_{i=1}^n |h(x_i) - y_i|$. -/
def sampleLoss {X : Type*} {n : ℕ} (S : Fin n → X × Bool) (h : X → Bool) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, labelLoss (h (S i).1) (S i).2

/-- Definitional expansion of `sampleLoss`. -/
lemma sampleLoss_def {X : Type*} {n : ℕ} (S : Fin n → X × Bool) (h : X → Bool) :
    sampleLoss S h = (n : ℝ)⁻¹ * ∑ i : Fin n, labelLoss (h (S i).1) (S i).2 := rfl

/-- Non-negativity of `sampleLoss`. -/
theorem sampleLoss_nonneg {X : Type*} {n : ℕ} (S : Fin n → X × Bool) (h : X → Bool) :
    0 ≤ sampleLoss S h :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ labelLoss_nonneg (h (S i).1) (S i).2)

/-- Upper bound `sampleLoss S h ≤ 1` for every sample size $n \in \mathbb{N}$. -/
theorem sampleLoss_le_one {X : Type*} {n : ℕ} (S : Fin n → X × Bool) (h : X → Bool) :
    sampleLoss S h ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sampleLoss]
  · have hsum : (∑ i : Fin n, labelLoss (h (S i).1) (S i).2) ≤ (n : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ labelLoss_le_one (h (S i).1) (S i).2).trans_eq (by simp)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq
      (inv_mul_cancel₀ hn_pos.ne')

/-- `sampleLoss S h` lies in $[0, 1]$. -/
theorem sampleLoss_mem_Icc {X : Type*} {n : ℕ} (S : Fin n → X × Bool) (h : X → Bool) :
    sampleLoss S h ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sampleLoss_nonneg S h, sampleLoss_le_one S h⟩

/-! ### 2. Discrete Probability Distributions (`PMF`), $n$-Samples, and Expectations -/

/-- Expectation $\mathbb{E}_{a \sim D}[f(a)] := \sum_a D(a) f(a)$ under `D : PMF α`. -/
def pmfExpect {α : Type*} (D : PMF α) (f : α → ℝ) : ℝ := ∑' a : α, (D a).toReal * f a

/-- Definitional expansion of `pmfExpect`. -/
lemma pmfExpect_def {α : Type*} (D : PMF α) (f : α → ℝ) :
    pmfExpect D f = ∑' a : α, (D a).toReal * f a := rfl

private lemma summable_pmf_toReal {α : Type*} (D : PMF α) : Summable (fun a : α ↦ (D a).toReal) :=
  ENNReal.summable_toReal (by rw [D.tsum_coe]; exact ENNReal.one_ne_top)

/-- The real probability weights of a `PMF` sum to $1$. -/
@[scoped simp] theorem tsum_pmf_toReal {α : Type*} (D : PMF α) : (∑' a : α, (D a).toReal) = 1 := by
  have hne : ∀ a : α, D a ≠ ⊤ := fun a ↦
    ne_top_of_tsum_ne_top (by rw [D.tsum_coe]; exact ENNReal.one_ne_top) a
  rw [← ENNReal.tsum_toReal_eq hne, D.tsum_coe, ENNReal.toReal_one]

/-- A bounded real function is summable against any `D : PMF α`. -/
theorem summable_pmf_mul_of_bdd {α : Type*} {D : PMF α} {f : α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ a, |f a| ≤ C) : Summable (fun a : α ↦ (D a).toReal * f a) := by
  refine Summable.of_norm_bounded ((summable_pmf_toReal D).mul_right C) fun a ↦ ?_
  have hnn : 0 ≤ (D a).toReal * C := mul_nonneg ENNReal.toReal_nonneg hC
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg).trans
    (le_abs_self ((D a).toReal * C) |>.trans_eq (abs_of_nonneg hnn))

/-- Expectation of a constant function under a `PMF` equals the constant. -/
@[simp] theorem pmfExpect_const {α : Type*} (D : PMF α) (c : ℝ) :
    pmfExpect D (fun _ ↦ c) = c := by simp [pmfExpect, tsum_mul_right]

/-- Non-negativity of `pmfExpect` for non-negative functions. -/
theorem pmfExpect_nonneg {α : Type*} {D : PMF α} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ pmfExpect D f :=
  tsum_nonneg fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hf a)

/-- Monotonicity of `pmfExpect` for bounded functions $f \le g$. -/
theorem pmfExpect_mono {α : Type*} {D : PMF α} {f g : α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ a, |f a| ≤ C) (hg : ∀ a, |g a| ≤ C) (hle : ∀ a, f a ≤ g a) :
    pmfExpect D f ≤ pmfExpect D g :=
  (summable_pmf_mul_of_bdd hC hf).tsum_le_tsum
    (fun a ↦ mul_le_mul_of_nonneg_left (hle a) ENNReal.toReal_nonneg)
    (summable_pmf_mul_of_bdd hC hg)

/-- Monotonicity of `pmfExpect` for non-negative functions $0 \le f \le g \le C$. -/
theorem pmfExpect_mono_of_nonneg_le {α : Type*} {D : PMF α} {f g : α → ℝ} {C : ℝ}
    (hf_nn : ∀ a, 0 ≤ f a) (hg_le : ∀ a, g a ≤ C) (hle : ∀ a, f a ≤ g a) :
    pmfExpect D f ≤ pmfExpect D g := by
  obtain ⟨a₀⟩ : Nonempty α := D.support_nonempty.nonempty
  have hC : 0 ≤ C := (hf_nn a₀).trans ((hle a₀).trans (hg_le a₀))
  exact pmfExpect_mono hC
    (fun a ↦ by rw [abs_of_nonneg (hf_nn a)]; exact (hle a).trans (hg_le a))
    (fun a ↦ by rw [abs_of_nonneg ((hf_nn a).trans (hle a))]; exact hg_le a) hle

/-- Upper bound `pmfExpect D f ≤ C` when $0 \le f(a) \le C$ for all $a$. -/
theorem pmfExpect_le_of_le_const {α : Type*} {D : PMF α} {f : α → ℝ} {C : ℝ}
    (hf_nn : ∀ a, 0 ≤ f a) (hf_le : ∀ a, f a ≤ C) : pmfExpect D f ≤ C :=
  (pmfExpect_mono_of_nonneg_le hf_nn (fun _ ↦ le_rfl) hf_le).trans_eq (pmfExpect_const D C)

/-- Linearity of `pmfExpect` over addition of bounded functions. -/
theorem pmfExpect_add {α : Type*} {D : PMF α} {f g : α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ a, |f a| ≤ C) (hg : ∀ a, |g a| ≤ C) :
    pmfExpect D (fun a ↦ f a + g a) = pmfExpect D f + pmfExpect D g := by
  simp only [pmfExpect, mul_add]
  exact (summable_pmf_mul_of_bdd hC hf).tsum_add (summable_pmf_mul_of_bdd hC hg)

/-- Linearity of `pmfExpect` over subtraction of bounded functions. -/
theorem pmfExpect_sub {α : Type*} {D : PMF α} {f g : α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ a, |f a| ≤ C) (hg : ∀ a, |g a| ≤ C) :
    pmfExpect D (fun a ↦ f a - g a) = pmfExpect D f - pmfExpect D g := by
  simp only [pmfExpect, mul_sub]
  exact (summable_pmf_mul_of_bdd hC hf).tsum_sub (summable_pmf_mul_of_bdd hC hg)

/-- Scalar multiplication pulls out of `pmfExpect` on the left. -/
theorem pmfExpect_const_mul {α : Type*} (D : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect D (fun a ↦ c * f a) = c * pmfExpect D f := by
  simp only [pmfExpect]; rw [← tsum_mul_left]; congr 1; ext a; ring

/-- Scalar multiplication pulls out of `pmfExpect` on the right. -/
theorem pmfExpect_mul_const {α : Type*} (D : PMF α) (f : α → ℝ) (c : ℝ) :
    pmfExpect D (fun a ↦ f a * c) = pmfExpect D f * c := by
  simp only [pmfExpect, ← mul_assoc]; exact tsum_mul_right

/-- Finite-sum linearity of `pmfExpect` for uniformly bounded summands. -/
theorem pmfExpect_finset_sum {α ι : Type*} (D : PMF α) (s : Finset ι) {f : ι → α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i ∈ s, ∀ a, |f i a| ≤ C) :
    pmfExpect D (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, pmfExpect D (fun a ↦ f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, pmfExpect_const]
  | @insert j s hj ih =>
    have hsum_bdd : ∀ a, |∑ i ∈ s, f i a| ≤ s.card * C := fun a ↦
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) a).trans_eq (by simp))
    have hC' : 0 ≤ max C (s.card * C) := le_max_of_le_left hC
    simp only [Finset.sum_insert hj]
    rw [pmfExpect_add hC'
      (fun a ↦ (hf j (Finset.mem_insert_self j s) a).trans (le_max_left _ _))
      (fun a ↦ (hsum_bdd a).trans (le_max_right _ _)),
      ih fun i hi a ↦ hf i (Finset.mem_insert_of_mem hi) a]

/-- Expectation under `PMF.pure a` evaluates the function at $a$. -/
@[simp] theorem pmfExpect_pure {α : Type*} (a : α) (f : α → ℝ) :
    pmfExpect (PMF.pure a) f = f a := by
  classical
  have h : (fun x : α ↦ ((PMF.pure a) x).toReal * f x) =
      fun x : α ↦ if x = a then f a else 0 := by
    ext x; by_cases hx : x = a <;> simp [PMF.pure_apply, hx]
  rw [pmfExpect, h, tsum_ite_eq]

private lemma summable_prod_pmf_bind_mul {α β : Type*} (D : PMF α) (K : α → PMF β)
    {f : α → β → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ a b, |f a b| ≤ C) :
    Summable (Function.uncurry fun a b ↦ (D a).toReal * ((K a b).toReal * f a b)) := by
  have htsum_ne_top : (∑' p : α × β, D p.1 * K p.1 p.2) ≠ ⊤ := by
    rw [tsum_prod']; simp [ENNReal.tsum_mul_left, PMF.tsum_coe]
  have hsum_toReal : Summable (fun p : α × β ↦ (D p.1 * K p.1 p.2).toReal) :=
    ENNReal.summable_toReal htsum_ne_top
  refine Summable.of_norm_bounded (hsum_toReal.mul_right C) fun p ↦ ?_
  have hnn : 0 ≤ (D p.1 * K p.1 p.2).toReal * C := mul_nonneg ENNReal.toReal_nonneg hC
  change |(D p.1).toReal * ((K p.1 p.2).toReal * f p.1 p.2)| ≤ (D p.1 * K p.1 p.2).toReal * C
  rw [abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
    abs_of_nonneg ENNReal.toReal_nonneg, ← mul_assoc, ← ENNReal.toReal_mul]
  exact (mul_le_mul_of_nonneg_left (hf p.1 p.2) ENNReal.toReal_nonneg).trans
    (le_abs_self _ |>.trans_eq (abs_of_nonneg hnn))

/-- Law of total expectation for `PMF.bind` and bounded real functions. -/
theorem pmfExpect_bind {α β : Type*} (D : PMF α) (K : α → PMF β) {f : β → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ b, |f b| ≤ C) :
    pmfExpect (D.bind K) f = pmfExpect D (fun a ↦ pmfExpect (K a) f) := by
  have hprod := summable_prod_pmf_bind_mul D K hC (fun _ b ↦ hf b)
  have h_inner : ∀ b : β,
      ((D.bind K) b).toReal * f b = ∑' a : α, (D a).toReal * ((K a b).toReal * f b) := fun b ↦ by
    have hbind_sum : (∑' y : β, (D.bind K) y) ≠ ⊤ := by
      rw [(D.bind K).tsum_coe]; exact ENNReal.one_ne_top
    have hne : (∑' a : α, D a * K a b) ≠ ⊤ := by
      rw [← PMF.bind_apply]; exact ne_top_of_tsum_ne_top hbind_sum b
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun a ↦
      ne_top_of_tsum_ne_top hne a, ← tsum_mul_right]
    congr 1; ext a; rw [ENNReal.toReal_mul, mul_assoc]
  simp only [pmfExpect, h_inner]
  rw [hprod.tsum_comm]
  congr 1; ext a; exact tsum_mul_left

/-- Change-of-variables formula for `pmfExpect` under `PMF.map`. -/
theorem pmfExpect_map {α β : Type*} (D : PMF α) (g : α → β) {f : β → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ b, |f b| ≤ C) :
    pmfExpect (D.map g) f = pmfExpect D (f ∘ g) := by
  rw [← PMF.bind_pure_comp, pmfExpect_bind D (PMF.pure ∘ g) hC hf]
  congr 1; ext a; simp [Function.comp]

/-- Fubini expectation swap for independent discrete distributions `D₁ : PMF α` and `D₂ : PMF β`. -/
theorem pmfExpect_comm {α β : Type*} (D₁ : PMF α) (D₂ : PMF β) {f : α → β → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ a b, |f a b| ≤ C) :
    pmfExpect D₁ (fun a ↦ pmfExpect D₂ (fun b ↦ f a b)) =
      pmfExpect D₂ (fun b ↦ pmfExpect D₁ (fun a ↦ f a b)) := by
  have hprod := summable_prod_pmf_bind_mul D₁ (fun _ ↦ D₂) hC hf
  simp only [pmfExpect]
  calc (∑' a : α, (D₁ a).toReal * ∑' b : β, (D₂ b).toReal * f a b)
    _ = ∑' a : α, ∑' b : β, (D₁ a).toReal * ((D₂ b).toReal * f a b) := by
        congr 1; ext a; rw [tsum_mul_left]
    _ = ∑' b : β, ∑' a : α, (D₁ a).toReal * ((D₂ b).toReal * f a b) := hprod.tsum_comm.symm
    _ = ∑' b : β, (D₂ b).toReal * ∑' a : α, (D₁ a).toReal * f a b := by
        congr 1; ext b; rw [← tsum_mul_left]; congr 1; ext a; ring

/-- Product distribution $\mathcal{D}^n$ on $n$-tuples `Fin n → α` drawn i.i.d. from `D : PMF α`. -/
def samplePMF {α : Type*} (D : PMF α) : (n : ℕ) → PMF (Fin n → α)
  | 0 => PMF.pure Fin.elim0
  | n + 1 => D.bind (fun a ↦ (samplePMF D n).map (Fin.cons a))

/-- At $n = 0$, `samplePMF D 0` is the point mass on `Fin.elim0`. -/
@[simp] theorem samplePMF_zero {α : Type*} (D : PMF α) :
    samplePMF D 0 = PMF.pure Fin.elim0 := rfl

/-- Recursive step for `samplePMF D (n + 1)`. -/
@[simp] theorem samplePMF_succ {α : Type*} (D : PMF α) (n : ℕ) :
    samplePMF D (n + 1) = D.bind (fun a ↦ (samplePMF D n).map (Fin.cons a)) := rfl

/-- Pointwise product formula `(samplePMF D n) S = ∏ i : Fin n, D (S i)`. -/
@[simp] theorem samplePMF_apply {α : Type*} (D : PMF α) (n : ℕ) (S : Fin n → α) :
    samplePMF D n S = ∏ i : Fin n, D (S i) := by
  induction n with
  | zero =>
    have hS : S = Fin.elim0 := Subsingleton.elim S Fin.elim0
    subst hS; simp [samplePMF]
  | succ n ih =>
    rw [samplePMF_succ, PMF.bind_apply, tsum_eq_single (S 0)]
    · rw [PMF.map_apply, tsum_eq_single (Fin.tail S)]
      · simp [Fin.cons_self_tail, ih (Fin.tail S), Fin.prod_univ_succ]; rfl
      · intro S' hS'
        have hne : S ≠ Fin.cons (S 0) S' := fun h ↦
          hS' (by simpa [Fin.tail_cons] using (congrArg Fin.tail h).symm)
        simp [hne]
    · intro a ha
      have hne : ∀ S' : Fin n → α, S ≠ Fin.cons a S' := fun S' h ↦
        ha (by simpa using (congrFun h 0).symm)
      simp [PMF.map_apply, hne]

/-- Permutation invariance of `samplePMF D m` under $\sigma : \mathrm{Fin}\,m \simeq
\mathrm{Fin}\,m$. -/
theorem samplePMF_map_equiv {α : Type*} (D : PMF α) {m : ℕ} (σ : Fin m ≃ Fin m) :
    (samplePMF D m).map (fun S (i : Fin m) ↦ S (σ i)) = samplePMF D m := by
  ext S
  rw [PMF.map_apply, tsum_eq_single (fun i ↦ S (σ.symm i))]
  · have heq : (fun i ↦ S (σ.symm (σ i))) = S := by ext i; simp
    simp only [heq, ↓reduceIte, samplePMF_apply]
    exact Equiv.prod_comp σ.symm (fun i ↦ D (S i))
  · intro S' hS'
    have hne : S ≠ (fun i ↦ S' (σ i)) := fun h ↦ hS' (by ext i; simp [h])
    simp [hne]

/-- Coordinate projection of `samplePMF D n` at any index $i \in \mathrm{Fin}\,n$ recovers $D$. -/
@[simp] theorem samplePMF_map_eval {α : Type*} (D : PMF α) {n : ℕ} (i : Fin n) :
    (samplePMF D n).map (fun S ↦ S i) = D := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine i.cases ?_ (fun j ↦ ?_)
    · rw [samplePMF_succ, PMF.map_bind]
      have h0 : ∀ a : α,
          ((samplePMF D n).map (Fin.cons a)).map (fun S : Fin (n + 1) → α ↦ S 0) =
            PMF.pure a := fun a ↦ by
        rw [PMF.map_comp]; exact PMF.map_const (samplePMF D n) a
      simp_rw [h0, PMF.bind_pure]
    · rw [samplePMF_succ, PMF.map_bind]
      have hj : ∀ a : α,
          ((samplePMF D n).map (Fin.cons a)).map (fun S : Fin (n + 1) → α ↦ S j.succ) =
            D := fun a ↦ by
        rw [PMF.map_comp]; exact ih j
      simp_rw [hj, PMF.bind_const]

/-- Reindexing invariance of `samplePMF`: projecting an $m$-sample along any injection
$e : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,m$ yields `samplePMF D k`. -/
@[simp] theorem samplePMF_map_emb {α : Type*} (D : PMF α) {k m : ℕ} (e : Fin k ↪ Fin m) :
    (samplePMF D m).map (fun S (j : Fin k) ↦ S (e j)) = samplePMF D k := by
  induction k generalizing m with
  | zero =>
    have hfun : (fun S : Fin m → α ↦ fun j : Fin 0 ↦ S (e j)) = fun _ ↦ Fin.elim0 := by
      ext _ j; exact Fin.elim0 j
    rw [hfun, samplePMF_zero]
    exact PMF.map_const (samplePMF D m) Fin.elim0
  | succ k ih =>
    rcases m with _ | m'
    · exact Fin.elim0 (e 0)
    · let σ : Fin (m' + 1) ≃ Fin (m' + 1) := Equiv.swap 0 (e 0)
      let e₁ : Fin (k + 1) ↪ Fin (m' + 1) := e.trans σ.toEmbedding
      have he₁_zero : e₁ 0 = 0 := by simp [e₁, σ]
      have he₁_succ_ne : ∀ j : Fin k, e₁ j.succ ≠ 0 := fun j h ↦
        Fin.succ_ne_zero j (e₁.injective (h.trans he₁_zero.symm))
      let e' : Fin k ↪ Fin m' :=
        ⟨fun j ↦ (e₁ j.succ).pred (he₁_succ_ne j), fun j₁ j₂ h ↦ by
          have h1 := congrArg Fin.succ h
          rw [Fin.succ_pred, Fin.succ_pred] at h1
          exact Fin.succ_injective _ (e₁.injective h1)⟩
      have he'_succ : ∀ j : Fin k, (e' j).succ = e₁ j.succ := fun j ↦
        Fin.succ_pred (e₁ j.succ) (he₁_succ_ne j)
      have h_factor : (fun S : Fin (m' + 1) → α ↦ fun j : Fin (k + 1) ↦ S (e j)) =
          (fun S : Fin (m' + 1) → α ↦ fun j : Fin (k + 1) ↦ S (e₁ j)) ∘
            (fun S : Fin (m' + 1) → α ↦ fun i : Fin (m' + 1) ↦ S (σ i)) := by
        ext S j; simp [e₁, σ]
      rw [h_factor, ← PMF.map_comp, samplePMF_map_equiv D σ, samplePMF_succ, samplePMF_succ,
        PMF.map_bind]
      congr 1; ext a
      rw [PMF.map_comp]
      have h_cons : ((fun S : Fin (m' + 1) → α ↦ fun j : Fin (k + 1) ↦ S (e₁ j)) ∘ Fin.cons a) =
          Fin.cons a ∘ (fun S' : Fin m' → α ↦ fun j : Fin k ↦ S' (e' j)) := by
        ext S' j
        refine j.cases ?_ (fun l ↦ ?_)
        · simp [he₁_zero]
        · simp [← he'_succ l]
      rw [h_cons, ← PMF.map_comp, ih e']

/-- Population loss $L_{\mathcal{D}}(h) := \mathbb{E}_{(x, y) \sim \mathcal{D}}[|h(x) - y|]$. -/
def popLoss {X : Type*} (D : PMF (X × Bool)) (h : X → Bool) : ℝ :=
  pmfExpect D (fun z ↦ labelLoss (h z.1) z.2)

/-- Definitional expansion of `popLoss`. -/
lemma popLoss_def {X : Type*} (D : PMF (X × Bool)) (h : X → Bool) :
    popLoss D h = pmfExpect D (fun z ↦ labelLoss (h z.1) z.2) := rfl

/-- Non-negativity of `popLoss`. -/
theorem popLoss_nonneg {X : Type*} (D : PMF (X × Bool)) (h : X → Bool) : 0 ≤ popLoss D h :=
  pmfExpect_nonneg fun z ↦ labelLoss_nonneg (h z.1) z.2

/-- Upper bound `popLoss D h ≤ 1`. -/
theorem popLoss_le_one {X : Type*} (D : PMF (X × Bool)) (h : X → Bool) : popLoss D h ≤ 1 :=
  pmfExpect_le_of_le_const (fun z ↦ labelLoss_nonneg (h z.1) z.2)
    (fun z ↦ labelLoss_le_one (h z.1) z.2)

/-- `popLoss D h` lies in $[0, 1]$. -/
theorem popLoss_mem_Icc {X : Type*} (D : PMF (X × Bool)) (h : X → Bool) :
    popLoss D h ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨popLoss_nonneg D h, popLoss_le_one D h⟩

/-- Unbiasedness of empirical sample loss: for $n > 0$,
$\mathbb{E}_{S \sim \mathcal{D}^n}[L_S(h)] = L_{\mathcal{D}}(h)$. -/
theorem pmfExpect_sampleLoss_eq_popLoss {X : Type*} {n : ℕ} (hn : 0 < n)
    (D : PMF (X × Bool)) (h : X → Bool) :
    pmfExpect (samplePMF D n) (fun S ↦ sampleLoss S h) = popLoss D h := by
  simp only [sampleLoss_def]
  rw [pmfExpect_const_mul,
    pmfExpect_finset_sum (samplePMF D n) Finset.univ zero_le_one (fun i _ S ↦ by
      rw [abs_of_nonneg (labelLoss_nonneg _ _)]; exact labelLoss_le_one _ _)]
  have h_coord : ∀ i : Fin n,
      pmfExpect (samplePMF D n) (fun S ↦ labelLoss (h (S i).1) (S i).2) = popLoss D h := fun i ↦ by
    have hmap := pmfExpect_map (samplePMF D n) (fun S ↦ S i)
      (f := fun z : X × Bool ↦ labelLoss (h z.1) z.2) zero_le_one (fun z ↦ by
        rw [abs_of_nonneg (labelLoss_nonneg _ _)]; exact labelLoss_le_one _ _)
    rw [samplePMF_map_eval D i] at hmap
    exact hmap.symm
  simp only [h_coord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]

/-- Optimal concept-class loss $\inf_{h \in \mathcal{H}} L_{\mathcal{D}}(h)$. -/
def optLoss {X : Type*} (H : Set (X → Bool)) (D : PMF (X × Bool)) : ℝ := sInf (popLoss D '' H)

/-- Definitional expansion of `optLoss`. -/
lemma optLoss_def {X : Type*} (H : Set (X → Bool)) (D : PMF (X × Bool)) :
    optLoss H D = sInf (popLoss D '' H) := rfl

/-- Non-negativity of `optLoss`. -/
theorem optLoss_nonneg {X : Type*} (H : Set (X → Bool)) (D : PMF (X × Bool)) :
    0 ≤ optLoss H D := by
  rw [optLoss_def]; refine Real.sInf_nonneg ?_; rintro _ ⟨h, _, rfl⟩; exact popLoss_nonneg D h

/-- Every $h \in \mathcal{H}$ has population loss at least `optLoss H D`. -/
theorem optLoss_le_popLoss {X : Type*} {H : Set (X → Bool)} (D : PMF (X × Bool))
    {h : X → Bool} (hh : h ∈ H) : optLoss H D ≤ popLoss D h :=
  csInf_le ⟨0, by rintro _ ⟨h', _, rfl⟩; exact popLoss_nonneg D h'⟩ ⟨h, hh, rfl⟩

/-- When $\mathcal{H}$ is nonempty, `optLoss H D ≤ 1`. -/
theorem optLoss_le_one {X : Type*} {H : Set (X → Bool)} (D : PMF (X × Bool))
    (hH : H.Nonempty) : optLoss H D ≤ 1 := by
  obtain ⟨h, hh⟩ := hH; exact (optLoss_le_popLoss D hh).trans (popLoss_le_one D h)

/-- Lower-bound characterization of `optLoss H D` for nonempty $\mathcal{H}$. -/
theorem le_optLoss_iff {X : Type*} {H : Set (X → Bool)} {D : PMF (X × Bool)}
    (hH : H.Nonempty) {c : ℝ} :
    c ≤ optLoss H D ↔ ∀ h ∈ H, c ≤ popLoss D h := by
  have hbdd : BddBelow (popLoss D '' H) :=
    ⟨0, by rintro _ ⟨h', _, rfl⟩; exact popLoss_nonneg D h'⟩
  rw [optLoss_def, le_csInf_iff hbdd (hH.image (popLoss D))]
  refine ⟨fun hc h hh ↦ hc (popLoss D h) ⟨h, hh, rfl⟩, ?_⟩
  rintro hc _ ⟨h, hh, rfl⟩; exact hc h hh

/-! ### 3. Seed Expectation, Randomized Learners, Hamming Balls, and Stability -/

/-- Uniform internal randomness measure $\mathcal{U}(0, 1)$ on $\mathbb{R}$. -/
def seedMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

/-- `seedMeasure` is a probability measure on $\mathbb{R}$. -/
instance : MeasureTheory.IsProbabilityMeasure seedMeasure :=
  ⟨by simp [seedMeasure, Real.volume_Icc]⟩

/-- Expectation $\mathbb{E}_{r \sim \mathcal{U}(0, 1)}[g(r)]$ over the learner's random seed. -/
def seedExpect (g : ℝ → ℝ) : ℝ := (∫⁻ r, ENNReal.ofReal (g r) ∂seedMeasure).toReal

/-- Definitional expansion of `seedExpect`. -/
lemma seedExpect_def (g : ℝ → ℝ) :
    seedExpect g = (∫⁻ r, ENNReal.ofReal (g r) ∂seedMeasure).toReal := rfl

/-- Non-negativity of `seedExpect`. -/
theorem seedExpect_nonneg (g : ℝ → ℝ) : 0 ≤ seedExpect g := ENNReal.toReal_nonneg

/-- `seedExpect` of a non-negative constant $c \ge 0$ equals $c$. -/
@[simp] theorem seedExpect_const {c : ℝ} (hc : 0 ≤ c) : seedExpect (fun _ ↦ c) = c := by
  simp [seedExpect, ENNReal.toReal_ofReal hc]

private lemma lintegral_seedMeasure_le_of_le {f₁ f₂ : ℝ → ℝ≥0∞}
    (hle : ∀ r ∈ Set.Icc (0 : ℝ) 1, f₁ r ≤ f₂ r) :
    (∫⁻ r, f₁ r ∂seedMeasure) ≤ ∫⁻ r, f₂ r ∂seedMeasure :=
  lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hle))

private lemma lintegral_seedMeasure_ofReal_ne_top {g : ℝ → ℝ} {C : ℝ}
    (hg : ∀ r ∈ Set.Icc (0 : ℝ) 1, g r ≤ C) :
    (∫⁻ r, ENNReal.ofReal (g r) ∂seedMeasure) ≠ ⊤ := by
  have hle : (∫⁻ r, ENNReal.ofReal (g r) ∂seedMeasure) ≤ ∫⁻ _r, ENNReal.ofReal C ∂seedMeasure :=
    lintegral_seedMeasure_le_of_le fun r hr ↦ ENNReal.ofReal_le_ofReal (hg r hr)
  exact ne_of_lt (lt_of_le_of_lt hle (by simp))

/-- Monotonicity of `seedExpect` for functions bounded above on $[0, 1]$. -/
theorem seedExpect_mono {g₁ g₂ : ℝ → ℝ} {C : ℝ}
    (hg₂ : ∀ r ∈ Set.Icc (0 : ℝ) 1, g₂ r ≤ C) (hle : ∀ r ∈ Set.Icc (0 : ℝ) 1, g₁ r ≤ g₂ r) :
    seedExpect g₁ ≤ seedExpect g₂ :=
  ENNReal.toReal_mono (lintegral_seedMeasure_ofReal_ne_top hg₂)
    (lintegral_seedMeasure_le_of_le fun r hr ↦ ENNReal.ofReal_le_ofReal (hle r hr))

/-- Upper bound `seedExpect g ≤ C` when $g(r) \le C$ on $[0, 1]$ and $C \ge 0$. -/
theorem seedExpect_le_of_le_const {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ r ∈ Set.Icc (0 : ℝ) 1, g r ≤ C) : seedExpect g ≤ C :=
  (seedExpect_mono (fun _ _ ↦ le_rfl) hg).trans_eq (seedExpect_const hC)

/-- Upper bound `seedExpect g ≤ 1` when $g(r) \le 1$ on $[0, 1]$. -/
theorem seedExpect_le_one {g : ℝ → ℝ} (hg : ∀ r ∈ Set.Icc (0 : ℝ) 1, g r ≤ 1) :
    seedExpect g ≤ 1 :=
  seedExpect_le_of_le_const zero_le_one hg

/-- Agreement of `seedExpect` with the Bochner integral for non-negative bounded measurable
functions on $[0, 1]$. -/
theorem seedExpect_eq_integral {g : ℝ → ℝ}
    (hg_nn : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g r) (hg_bdd : ∃ C, ∀ r ∈ Set.Icc (0 : ℝ) 1, g r ≤ C)
    (hg_meas : Measurable g) :
    seedExpect g = ∫ r, g r ∂seedMeasure := by
  obtain ⟨C, hC⟩ := hg_bdd
  have _hne : (∫⁻ r, ENNReal.ofReal (g r) ∂seedMeasure) ≠ ⊤ :=
    lintegral_seedMeasure_ofReal_ne_top hC
  have hae_nn : 0 ≤ᵐ[seedMeasure] g :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hg_nn)
  rw [integral_eq_lintegral_of_nonneg_ae hae_nn hg_meas.aestronglyMeasurable, seedExpect_def]

/-- Additivity of `seedExpect` for non-negative bounded measurable functions on $[0, 1]$. -/
theorem seedExpect_add {g₁ g₂ : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hg₁_nn : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g₁ r) (hg₂_nn : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g₂ r)
    (hg₁_bdd : ∀ r ∈ Set.Icc (0 : ℝ) 1, g₁ r ≤ C₁) (hg₂_bdd : ∀ r ∈ Set.Icc (0 : ℝ) 1, g₂ r ≤ C₂)
    (hg₁_meas : Measurable g₁) :
    seedExpect (fun r ↦ g₁ r + g₂ r) = seedExpect g₁ + seedExpect g₂ := by
  have hcongr : (∫⁻ r, ENNReal.ofReal (g₁ r + g₂ r) ∂seedMeasure) =
      ∫⁻ r, (ENNReal.ofReal (g₁ r) + ENNReal.ofReal (g₂ r)) ∂seedMeasure :=
    lintegral_congr_ae ((ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun r hr ↦ ENNReal.ofReal_add (hg₁_nn r hr) (hg₂_nn r hr)))
  rw [seedExpect_def, hcongr, lintegral_add_left hg₁_meas.ennreal_ofReal,
    ENNReal.toReal_add (lintegral_seedMeasure_ofReal_ne_top hg₁_bdd)
      (lintegral_seedMeasure_ofReal_ne_top hg₂_bdd)]
  rfl

/-- Complementation law `seedExpect (fun r ↦ 1 - g r) = 1 - seedExpect g` for measurable
$[0, 1]$-valued functions. -/
theorem seedExpect_one_sub {g : ℝ → ℝ}
    (hg_nn : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g r) (hg_le : ∀ r ∈ Set.Icc (0 : ℝ) 1, g r ≤ 1)
    (hg_meas : Measurable g) :
    seedExpect (fun r ↦ 1 - g r) = 1 - seedExpect g := by
  have hsum : seedExpect g + seedExpect (fun r ↦ 1 - g r) = 1 := by
    rw [← seedExpect_add hg_nn (fun r hr ↦ sub_nonneg.mpr (hg_le r hr)) hg_le
      (fun r hr ↦ sub_le_self 1 (hg_nn r hr)) hg_meas]
    simp [add_sub_cancel]
  linarith

/-- Threshold expectation identity $\mathbb{E}_{r \sim \mathcal{U}(0, 1)}[\mathbf{1}_{r \le p}] = p$
for $p \in [0, 1]$. -/
theorem seedExpect_ite_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    seedExpect (fun r ↦ if r ≤ p then (1 : ℝ) else 0) = p := by
  have hind : (fun r : ℝ ↦ ENNReal.ofReal (if r ≤ p then (1 : ℝ) else 0)) =
      (Set.Iic p).indicator (1 : ℝ → ℝ≥0∞) := by
    ext r; by_cases hr : r ≤ p <;> simp [hr]
  have hinter : Set.Iic p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 p := by
    ext r; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hp.2⟩⟩
  rw [seedExpect_def, congrArg (lintegral seedMeasure) hind,
    lintegral_indicator_one measurableSet_Iic, seedMeasure,
    Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hp.1]

/-- Coupled threshold discrepancy identity
$\mathbb{E}_{r \sim \mathcal{U}(0, 1)}[|\mathbf{1}_{r \le p_1} - \mathbf{1}_{r \le p_2}|] =
|p_1 - p_2|$ for $p_1, p_2 \in [0, 1]$. -/
theorem seedExpect_abs_ite_le_sub_ite_le {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    seedExpect (fun r ↦
      |(if r ≤ p₁ then (1 : ℝ) else 0) - (if r ≤ p₂ then (1 : ℝ) else 0)|) = |p₁ - p₂| := by
  have hmeas : ∀ p : ℝ, Measurable (fun r : ℝ ↦ if r ≤ p then (1 : ℝ) else 0) := fun p ↦ by
    have heq : (fun r : ℝ ↦ if r ≤ p then (1 : ℝ) else 0) =
        (Set.Iic p).indicator (fun _ ↦ (1 : ℝ)) := by
      ext r; by_cases hr : r ≤ p <;> simp [hr]
    rw [heq]; exact measurable_const.indicator measurableSet_Iic
  have haux : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
      seedExpect (fun r ↦
        |(if r ≤ a then (1 : ℝ) else 0) - (if r ≤ b then (1 : ℝ) else 0)|) = b - a := by
    intro a b ha hb hab
    have hpt : ∀ r : ℝ,
        |(if r ≤ a then (1 : ℝ) else 0) - (if r ≤ b then (1 : ℝ) else 0)| =
          (if r ≤ b then (1 : ℝ) else 0) - (if r ≤ a then (1 : ℝ) else 0) := fun r ↦ by
      by_cases hra : r ≤ a
      · simp [hra, hra.trans hab]
      · by_cases hrb : r ≤ b <;> simp [hra, hrb]
    have hle_diff : ∀ r : ℝ,
        (if r ≤ b then (1 : ℝ) else 0) - (if r ≤ a then (1 : ℝ) else 0) ≤ 1 := fun r ↦ by
      by_cases hra : r ≤ a <;> by_cases hrb : r ≤ b <;> simp [hra, hrb]
    have hsum := seedExpect_add
      (g₁ := fun r ↦ if r ≤ a then (1 : ℝ) else 0)
      (g₂ := fun r ↦ |(if r ≤ a then (1 : ℝ) else 0) - (if r ≤ b then (1 : ℝ) else 0)|)
      (C₁ := 1) (C₂ := 1)
      (fun _ _ ↦ by split_ifs <;> norm_num) (fun _ _ ↦ abs_nonneg _)
      (fun _ _ ↦ by split_ifs <;> norm_num) (fun r _ ↦ by rw [hpt r]; exact hle_diff r) (hmeas a)
    have hsum_eq : (fun r : ℝ ↦ (if r ≤ a then (1 : ℝ) else 0) +
        |(if r ≤ a then (1 : ℝ) else 0) - (if r ≤ b then (1 : ℝ) else 0)|) =
        fun r : ℝ ↦ if r ≤ b then (1 : ℝ) else 0 := by ext r; rw [hpt r]; ring
    rw [hsum_eq, seedExpect_ite_le ha, seedExpect_ite_le hb] at hsum
    linarith
  rcases le_total p₁ p₂ with hle | hle
  · rw [haux hp₁ hp₂ hle, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  · have hcomm : (fun r : ℝ ↦
        |(if r ≤ p₁ then (1 : ℝ) else 0) - (if r ≤ p₂ then (1 : ℝ) else 0)|) =
        fun r : ℝ ↦ |(if r ≤ p₂ then (1 : ℝ) else 0) - (if r ≤ p₁ then (1 : ℝ) else 0)| := by
      ext r; exact abs_sub_comm _ _
    rw [hcomm, haux hp₂ hp₁ hle, abs_of_nonneg (sub_nonneg.mpr hle)]

/-- A randomized binary classification learning rule $\mathcal{A}$ with measurable seed
dependence. -/
structure RandomizedLearner (X : Type*) where
  /-- Pointwise binary prediction $\mathcal{A}_r(S)(x) \in \mathrm{Bool}$. -/
  predict : {n : ℕ} → ℝ → (Fin n → X × Bool) → X → Bool
  /-- Measurability of the seed map $r \mapsto \mathcal{A}_r(S)(x)$ for every fixed $(S, x)$. -/
  measurable_predict :
    ∀ {n : ℕ} (S : Fin n → X × Bool) (x : X), Measurable (fun r : ℝ ↦ predict r S x)

/-- Embed a deterministic learning rule as a seed-independent `RandomizedLearner`. -/
def RandomizedLearner.ofDeterministic {X : Type*}
    (f : {n : ℕ} → (Fin n → X × Bool) → X → Bool) : RandomizedLearner X where
  predict := fun _ S x ↦ f S x
  measurable_predict := by intro _ _ _; exact measurable_const

/-- Threshold-coupled randomized learner $\mathcal{B}_r(S)(x) := \mathbf{1}_{[r \le A(S)(x)]}$
associated with a marginal prediction map $A : (X \times \mathrm{Bool})^n \to X \to \mathbb{R}$. -/
def RandomizedLearner.ofMarginal {X : Type*}
    (A : {n : ℕ} → (Fin n → X × Bool) → X → ℝ) : RandomizedLearner X where
  predict := fun r S x ↦ decide (r ≤ A S x)
  measurable_predict := by
    intro _ S x
    have heq : (fun r : ℝ ↦ decide (r ≤ A S x)) =
        fun r : ℝ ↦ if r ∈ Set.Iic (A S x) then true else false := by
      ext r; by_cases hr : r ≤ A S x <;> simp [hr]
    rw [heq]; exact Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- Marginal positive-prediction probability
$\mathcal{A}(S)(x) := \mathbb{E}_r[\mathcal{A}_r(S)(x)]$ of a randomized learner. -/
def RandomizedLearner.marginal {X : Type*} (A : RandomizedLearner X) {n : ℕ}
    (S : Fin n → X × Bool) (x : X) : ℝ :=
  seedExpect (fun r ↦ labelToReal (A.predict r S x))

/-- Definitional expansion of `RandomizedLearner.marginal`. -/
lemma RandomizedLearner.marginal_def {X : Type*} (A : RandomizedLearner X) {n : ℕ}
    (S : Fin n → X × Bool) (x : X) :
    A.marginal S x = seedExpect (fun r ↦ labelToReal (A.predict r S x)) := rfl

/-- Measurability of $r \mapsto \mathrm{labelToReal}(\mathcal{A}_r(S)(x))$. -/
theorem RandomizedLearner.measurable_labelToReal_predict {X : Type*} (A : RandomizedLearner X)
    {n : ℕ} (S : Fin n → X × Bool) (x : X) :
    Measurable (fun r : ℝ ↦ labelToReal (A.predict r S x)) :=
  measurable_of_countable (fun y : Bool ↦ labelToReal y) |>.comp (A.measurable_predict S x)

/-- Measurability of $r \mapsto \mathrm{labelLoss}(\mathcal{A}_r(S)(x), \mathcal{A}_r(S')(x'))$. -/
theorem RandomizedLearner.measurable_labelLoss_predict {X : Type*} (A B : RandomizedLearner X)
    {n m : ℕ} (S : Fin n → X × Bool) (S' : Fin m → X × Bool) (x x' : X) :
    Measurable (fun r : ℝ ↦ labelLoss (A.predict r S x) (B.predict r S' x')) :=
  continuous_abs.measurable.comp
    ((A.measurable_labelToReal_predict S x).sub (B.measurable_labelToReal_predict S' x'))

/-- Measurability of $r \mapsto \mathrm{labelLoss}(\mathcal{A}_r(S)(x), y)$. -/
theorem RandomizedLearner.measurable_labelLoss_const {X : Type*} (A : RandomizedLearner X)
    {n : ℕ} (S : Fin n → X × Bool) (x : X) (y : Bool) :
    Measurable (fun r : ℝ ↦ labelLoss (A.predict r S x) y) :=
  continuous_abs.measurable.comp ((A.measurable_labelToReal_predict S x).sub measurable_const)

/-- `A.marginal S x` lies in $[0, 1]$. -/
theorem marginal_mem_Icc {X : Type*} {n : ℕ} (A : RandomizedLearner X)
    (S : Fin n → X × Bool) (x : X) : A.marginal S x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨seedExpect_nonneg _, seedExpect_le_one fun r _ ↦ labelToReal_le_one (A.predict r S x)⟩

/-- For any binary label $y \in \mathrm{Bool}$, the seed-expected pointwise loss of a randomized
learner equals $|\mathcal{A}(S)(x) - y|$. -/
theorem seedExpect_labelLoss_eq_abs_marginal_sub {X : Type*} {n : ℕ}
    (A : RandomizedLearner X) (S : Fin n → X × Bool) (x : X) (y : Bool) :
    seedExpect (fun r ↦ labelLoss (A.predict r S x) y) = |A.marginal S x - labelToReal y| := by
  obtain ⟨h0, h1⟩ := marginal_mem_Icc A S x
  cases y with
  | false =>
    simp only [labelLoss_false_right, labelToReal_false, sub_zero, abs_of_nonneg h0]; rfl
  | true =>
    simp only [labelLoss_true_right, labelToReal_true]
    rw [seedExpect_one_sub (fun _ _ ↦ labelToReal_nonneg _) (fun _ _ ↦ labelToReal_le_one _)
      (A.measurable_labelToReal_predict S x), abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
    rfl

/-- The marginal prediction probability of `RandomizedLearner.ofMarginal A` equals $A(S)(x)$
whenever $A$ takes values in $[0, 1]$. -/
@[simp] theorem marginal_ofMarginal {X : Type*} {n : ℕ}
    {A : {n : ℕ} → (Fin n → X × Bool) → X → ℝ}
    (hA : ∀ {n} (S : Fin n → X × Bool) (x : X), A S x ∈ Set.Icc (0 : ℝ) 1)
    (S : Fin n → X × Bool) (x : X) :
    (RandomizedLearner.ofMarginal A).marginal S x = A S x := by
  have heq : (fun r : ℝ ↦ labelToReal ((RandomizedLearner.ofMarginal A).predict r S x)) =
      fun r : ℝ ↦ if r ≤ A S x then (1 : ℝ) else 0 := by
    ext r; by_cases hr : r ≤ A S x <;> simp [RandomizedLearner.ofMarginal, labelToReal, hr]
  rw [RandomizedLearner.marginal_def, heq, seedExpect_ite_le (hA S x)]

/-- Coupled disagreement identity for `RandomizedLearner.ofMarginal A`:
$\mathbb{E}_r[|\mathcal{B}_r(S')(x) - \mathcal{B}_r(S)(x)|] = |A(S')(x) - A(S)(x)|$ when
$A(S')(x), A(S)(x) \in [0, 1]$. -/
theorem seedExpect_labelLoss_ofMarginal_eq_abs_sub {X : Type*} {n : ℕ}
    {A : {n : ℕ} → (Fin n → X × Bool) → X → ℝ} {S S' : Fin n → X × Bool} {x : X}
    (hS' : A S' x ∈ Set.Icc (0 : ℝ) 1) (hS : A S x ∈ Set.Icc (0 : ℝ) 1) :
    seedExpect (fun r ↦
      labelLoss ((RandomizedLearner.ofMarginal A).predict r S' x)
        ((RandomizedLearner.ofMarginal A).predict r S x)) = |A S' x - A S x| := by
  have heq : (fun r : ℝ ↦
      labelLoss ((RandomizedLearner.ofMarginal A).predict r S' x)
        ((RandomizedLearner.ofMarginal A).predict r S x)) =
      fun r : ℝ ↦ |(if r ≤ A S' x then (1 : ℝ) else 0) - (if r ≤ A S x then (1 : ℝ) else 0)| := by
    ext r
    by_cases h1 : r ≤ A S' x <;> by_cases h2 : r ≤ A S x <;>
      simp [RandomizedLearner.ofMarginal, labelLoss, labelToReal, h1, h2]
  rw [heq, seedExpect_abs_ite_le_sub_ite_le hS' hS]

/-- Clean expected loss $L_{\mathcal{D}}(\mathcal{A}, n)$ of a randomized learner $\mathcal{A}$. -/
def learnerLoss {X : Type*} (D : PMF (X × Bool)) (A : RandomizedLearner X) (n : ℕ) : ℝ :=
  pmfExpect (samplePMF D n) (fun S ↦
    pmfExpect D (fun z ↦ seedExpect (fun r ↦ labelLoss (A.predict r S z.1) z.2)))

/-- Definitional expansion of `learnerLoss`. -/
lemma learnerLoss_def {X : Type*} (D : PMF (X × Bool)) (A : RandomizedLearner X) (n : ℕ) :
    learnerLoss D A n = pmfExpect (samplePMF D n) (fun S ↦
      pmfExpect D (fun z ↦ seedExpect (fun r ↦ labelLoss (A.predict r S z.1) z.2))) := rfl

/-- Non-negativity of `learnerLoss`. -/
theorem learnerLoss_nonneg {X : Type*} (D : PMF (X × Bool)) (A : RandomizedLearner X) (n : ℕ) :
    0 ≤ learnerLoss D A n :=
  pmfExpect_nonneg fun _ ↦ pmfExpect_nonneg fun _ ↦ seedExpect_nonneg _

/-- Upper bound `learnerLoss D A n ≤ 1`. -/
theorem learnerLoss_le_one {X : Type*} (D : PMF (X × Bool)) (A : RandomizedLearner X) (n : ℕ) :
    learnerLoss D A n ≤ 1 :=
  pmfExpect_le_of_le_const (fun _ ↦ pmfExpect_nonneg fun _ ↦ seedExpect_nonneg _) fun _ ↦
    pmfExpect_le_of_le_const (fun _ ↦ seedExpect_nonneg _) fun _ ↦
      seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _

/-- Normalized Hamming distance $\mathtt{d}_H(S, S') := \frac{1}{n} |\{i \in [n] : S_i \ne S'_i\}|$
between two $n$-samples $S, S' : \mathrm{Fin}\,n \to Z$. -/
def normHammingDist {Z : Type*} {n : ℕ} (S S' : Fin n → Z) : ℝ :=
  let _ := Classical.propDecidable
  (n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ ¬(S i = S' i)).card : ℝ)

/-- Definitional expansion of `normHammingDist`. -/
lemma normHammingDist_def {Z : Type*} {n : ℕ} (S S' : Fin n → Z) :
    let _ := Classical.propDecidable
    normHammingDist S S' =
      (n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ ¬(S i = S' i)).card : ℝ) := rfl

/-- The normalized Hamming distance from a sample to itself is $0$. -/
@[simp] theorem normHammingDist_self {Z : Type*} {n : ℕ} (S : Fin n → Z) :
    normHammingDist S S = 0 := by
  let _ := Classical.propDecidable; simp [normHammingDist]

/-- Symmetry of `normHammingDist`. -/
theorem normHammingDist_comm {Z : Type*} {n : ℕ} (S S' : Fin n → Z) :
    normHammingDist S S' = normHammingDist S' S := by
  let _ := Classical.propDecidable
  simp only [normHammingDist]; congr 3; ext i; simp [eq_comm]

/-- Non-negativity of `normHammingDist`. -/
theorem normHammingDist_nonneg {Z : Type*} {n : ℕ} (S S' : Fin n → Z) :
    0 ≤ normHammingDist S S' := by
  let _ := Classical.propDecidable
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Nat.cast_nonneg _)

/-- Upper bound `normHammingDist S S' ≤ 1`. -/
theorem normHammingDist_le_one {Z : Type*} {n : ℕ} (S S' : Fin n → Z) :
    normHammingDist S S' ≤ 1 := by
  let _ := Classical.propDecidable
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normHammingDist]
  · have hcard : ((Finset.univ.filter fun i : Fin n ↦ ¬(S i = S' i)).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (mul_le_mul_of_nonneg_left hcard (inv_nonneg.mpr hn_pos.le)).trans_eq
      (inv_mul_cancel₀ hn_pos.ne')

/-- Lipschitz continuity of empirical sample loss with respect to normalized Hamming distance:
$|L_S(h) - L_{S'}(h)| \le \mathtt{d}_H(S, S')$. -/
theorem abs_sampleLoss_sub_le_normHammingDist {X : Type*} {n : ℕ}
    (S S' : Fin n → X × Bool) (h : X → Bool) :
    |sampleLoss S h - sampleLoss S' h| ≤ normHammingDist S S' := by
  let _ := Classical.propDecidable
  simp only [sampleLoss_def, normHammingDist_def, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  calc |∑ i : Fin n, (labelLoss (h (S i).1) (S i).2 - labelLoss (h (S' i).1) (S' i).2)|
    _ ≤ ∑ i : Fin n, |labelLoss (h (S i).1) (S i).2 - labelLoss (h (S' i).1) (S' i).2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, if ¬(S i = S' i) then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : S i = S' i
        · simp [hi]
        · simp only [hi, not_false_eq_true, ↓reduceIte]
          have h1 := labelLoss_mem_Icc (h (S i).1) (S i).2
          have h2 := labelLoss_mem_Icc (h (S' i).1) (S' i).2
          exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    _ = ((Finset.univ.filter fun i : Fin n ↦ ¬(S i = S' i)).card : ℝ) := by
        simp only [Finset.sum_boole]

/-- Closed $\eta$-Hamming ball $B_\eta(S) := \{S' \in Z^n : \mathtt{d}_H(S, S') \le \eta\}$. -/
def hammingBall {Z : Type*} {n : ℕ} (η : ℝ) (S : Fin n → Z) : Set (Fin n → Z) :=
  {S' | normHammingDist S S' ≤ η}

/-- Definitional expansion of `hammingBall`. -/
lemma hammingBall_def {Z : Type*} {n : ℕ} (η : ℝ) (S : Fin n → Z) :
    hammingBall η S = {S' | normHammingDist S S' ≤ η} := rfl

/-- Membership characterization for `hammingBall`. -/
@[simp, grind =] theorem mem_hammingBall_iff {Z : Type*} {n : ℕ} {η : ℝ} {S S' : Fin n → Z} :
    S' ∈ hammingBall η S ↔ normHammingDist S S' ≤ η := Iff.rfl

/-- The center sample $S$ belongs to `hammingBall η S` whenever $\eta \ge 0$. -/
theorem self_mem_hammingBall {Z : Type*} {n : ℕ} {η : ℝ} (hη : 0 ≤ η) (S : Fin n → Z) :
    S ∈ hammingBall η S := by simpa using hη

/-- `hammingBall η S` is nonempty whenever $\eta \ge 0$. -/
theorem hammingBall_nonempty {Z : Type*} {n : ℕ} {η : ℝ} (hη : 0 ≤ η) (S : Fin n → Z) :
    (hammingBall η S).Nonempty := ⟨S, self_mem_hammingBall hη S⟩

/-- Monotonicity of `hammingBall` in the radius $\eta$. -/
theorem hammingBall_mono {Z : Type*} {n : ℕ} {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) (S : Fin n → Z) :
    hammingBall η₁ S ⊆ hammingBall η₂ S := fun _ hS' ↦ hS'.trans h

/-- Private-randomness $\eta$-adversarial loss $L_{\mathcal{D}, \eta}(\mathcal{A}, n)$. -/
def advLoss {X : Type*} (D : PMF (X × Bool)) (η : ℝ) (A : RandomizedLearner X) (n : ℕ) : ℝ :=
  pmfExpect (samplePMF D n) (fun S ↦
    pmfExpect D (fun z ↦
      sSup ((fun S' ↦ seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) z.2)) '' hammingBall η S)))

/-- Definitional expansion of `advLoss`. -/
lemma advLoss_def {X : Type*} (D : PMF (X × Bool)) (η : ℝ) (A : RandomizedLearner X) (n : ℕ) :
    advLoss D η A n = pmfExpect (samplePMF D n) (fun S ↦
      pmfExpect D (fun z ↦
        sSup ((fun S' ↦ seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) z.2)) ''
          hammingBall η S))) := rfl

/-- Public-randomness $\eta$-adversarial loss
$L_{\mathcal{D}, \eta}^{\mathtt{pub}}(\mathcal{A}, n)$. -/
def pubAdvLoss {X : Type*} (D : PMF (X × Bool)) (η : ℝ) (A : RandomizedLearner X) (n : ℕ) : ℝ :=
  pmfExpect (samplePMF D n) (fun S ↦
    pmfExpect D (fun z ↦
      seedExpect (fun r ↦ sSup ((fun S' ↦ labelLoss (A.predict r S' z.1) z.2) '' hammingBall η S))))

/-- Definitional expansion of `pubAdvLoss`. -/
lemma pubAdvLoss_def {X : Type*} (D : PMF (X × Bool)) (η : ℝ) (A : RandomizedLearner X) (n : ℕ) :
    pubAdvLoss D η A n = pmfExpect (samplePMF D n) (fun S ↦
      pmfExpect D (fun z ↦
        seedExpect (fun r ↦
          sSup ((fun S' ↦ labelLoss (A.predict r S' z.1) z.2) '' hammingBall η S)))) := rfl

private lemma sSup_seedExpect_hammingBall_nonneg {X : Type*} {n : ℕ} (η : ℝ)
    (S : Fin n → X × Bool) (g : (Fin n → X × Bool) → ℝ → ℝ) :
    0 ≤ sSup ((fun S' ↦ seedExpect (g S')) '' hammingBall η S) := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨S', _, rfl⟩; exact seedExpect_nonneg (g S')

private lemma sSup_seedExpect_hammingBall_le_one {X : Type*} {n : ℕ} (η : ℝ)
    (S : Fin n → X × Bool) (g : (Fin n → X × Bool) → ℝ → ℝ) (hg : ∀ S' r, g S' r ≤ 1) :
    sSup ((fun S' ↦ seedExpect (g S')) '' hammingBall η S) ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨S', _, rfl⟩; exact seedExpect_le_one fun r _ ↦ hg S' r

private lemma bddAbove_hammingBall_image_one {Z : Type*} {n : ℕ} (η : ℝ) (S : Fin n → Z)
    (f : (Fin n → Z) → ℝ) (hf : ∀ S', f S' ≤ 1) : BddAbove (f '' hammingBall η S) :=
  ⟨1, by rintro _ ⟨S', _, rfl⟩; exact hf S'⟩

/-- Non-negativity of `advLoss`. -/
theorem advLoss_nonneg {X : Type*} (D : PMF (X × Bool)) (η : ℝ)
    (A : RandomizedLearner X) (n : ℕ) : 0 ≤ advLoss D η A n :=
  pmfExpect_nonneg fun S ↦ pmfExpect_nonneg fun z ↦
    sSup_seedExpect_hammingBall_nonneg η S fun S' r ↦ labelLoss (A.predict r S' z.1) z.2

/-- Upper bound `advLoss D η A n ≤ 1`. -/
theorem advLoss_le_one {X : Type*} (D : PMF (X × Bool)) (η : ℝ)
    (A : RandomizedLearner X) (n : ℕ) : advLoss D η A n ≤ 1 :=
  pmfExpect_le_of_le_const
    (fun S ↦ pmfExpect_nonneg fun _ ↦ sSup_seedExpect_hammingBall_nonneg η S _)
    fun S ↦ pmfExpect_le_of_le_const (fun _ ↦ sSup_seedExpect_hammingBall_nonneg η S _)
      fun _ ↦ sSup_seedExpect_hammingBall_le_one η S _ fun _ _ ↦ labelLoss_le_one _ _

/-- Non-negativity of `pubAdvLoss`. -/
theorem pubAdvLoss_nonneg {X : Type*} (D : PMF (X × Bool)) (η : ℝ)
    (A : RandomizedLearner X) (n : ℕ) : 0 ≤ pubAdvLoss D η A n :=
  pmfExpect_nonneg fun _ ↦ pmfExpect_nonneg fun _ ↦ seedExpect_nonneg _

/-- Upper bound `pubAdvLoss D η A n ≤ 1`. -/
theorem pubAdvLoss_le_one {X : Type*} (D : PMF (X × Bool)) (η : ℝ)
    (A : RandomizedLearner X) (n : ℕ) : pubAdvLoss D η A n ≤ 1 :=
  pmfExpect_le_of_le_const (fun _ ↦ pmfExpect_nonneg fun _ ↦ seedExpect_nonneg _) fun _ ↦
    pmfExpect_le_of_le_const (fun _ ↦ seedExpect_nonneg _) fun z ↦
      seedExpect_le_one fun _ _ ↦ by
        refine Real.sSup_le ?_ zero_le_one
        rintro _ ⟨S', _, rfl⟩; exact labelLoss_le_one (A.predict _ S' z.1) z.2

/-- Monotonicity of `advLoss` in the poisoning budget $0 \le \eta_1 \le \eta_2$. -/
theorem advLoss_mono_budget {X : Type*} (D : PMF (X × Bool)) {η₁ η₂ : ℝ}
    (hη₁ : 0 ≤ η₁) (h : η₁ ≤ η₂) (A : RandomizedLearner X) (n : ℕ) :
    advLoss D η₁ A n ≤ advLoss D η₂ A n :=
  pmfExpect_mono_of_nonneg_le
    (fun S ↦ pmfExpect_nonneg fun _ ↦ sSup_seedExpect_hammingBall_nonneg η₁ S _)
    (fun S ↦ pmfExpect_le_of_le_const (fun _ ↦ sSup_seedExpect_hammingBall_nonneg η₂ S _)
      fun _ ↦ sSup_seedExpect_hammingBall_le_one η₂ S _ fun _ _ ↦ labelLoss_le_one _ _)
    fun S ↦ pmfExpect_mono_of_nonneg_le
      (fun _ ↦ sSup_seedExpect_hammingBall_nonneg η₁ S _)
      (fun _ ↦ sSup_seedExpect_hammingBall_le_one η₂ S _ fun _ _ ↦ labelLoss_le_one _ _)
      fun _ ↦ csSup_le_csSup
        (bddAbove_hammingBall_image_one η₂ S _ fun _ ↦
          seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _)
        ((hammingBall_nonempty hη₁ S).image _) (Set.image_mono (hammingBall_mono h S))

/-- Monotonicity of `pubAdvLoss` in the poisoning budget $0 \le \eta_1 \le \eta_2$. -/
theorem pubAdvLoss_mono_budget {X : Type*} (D : PMF (X × Bool)) {η₁ η₂ : ℝ}
    (hη₁ : 0 ≤ η₁) (h : η₁ ≤ η₂) (A : RandomizedLearner X) (n : ℕ) :
    pubAdvLoss D η₁ A n ≤ pubAdvLoss D η₂ A n := by
  have h_pt : ∀ (η : ℝ) (S : Fin n → X × Bool) (z : X × Bool) (r : ℝ),
      sSup ((fun S' ↦ labelLoss (A.predict r S' z.1) z.2) '' hammingBall η S) ≤ 1 :=
    fun _ _ _ _ ↦ Real.sSup_le (by rintro _ ⟨S', _, rfl⟩; exact labelLoss_le_one _ _) zero_le_one
  refine pmfExpect_mono_of_nonneg_le
    (fun _ ↦ pmfExpect_nonneg fun _ ↦ seedExpect_nonneg _)
    (fun S ↦ pmfExpect_le_of_le_const (fun _ ↦ seedExpect_nonneg _) fun z ↦
      seedExpect_le_one fun r _ ↦ h_pt η₂ S z r)
    fun S ↦ pmfExpect_mono_of_nonneg_le
      (fun _ ↦ seedExpect_nonneg _) (fun z ↦ seedExpect_le_one fun r _ ↦ h_pt η₂ S z r)
      fun z ↦ seedExpect_mono (fun r _ ↦ h_pt η₂ S z r) fun _ _ ↦
        csSup_le_csSup (bddAbove_hammingBall_image_one η₂ S _ fun _ ↦ labelLoss_le_one _ _)
          ((hammingBall_nonempty hη₁ S).image _) (Set.image_mono (hammingBall_mono h S))

/-- Private-randomness adversarial loss is at most public-randomness adversarial loss for
$\eta \ge 0$. -/
theorem advLoss_le_pubAdvLoss {X : Type*} (D : PMF (X × Bool)) {η : ℝ} (hη : 0 ≤ η)
    (A : RandomizedLearner X) (n : ℕ) : advLoss D η A n ≤ pubAdvLoss D η A n := by
  have h_pt : ∀ (S : Fin n → X × Bool) (z : X × Bool) (r : ℝ),
      sSup ((fun S' ↦ labelLoss (A.predict r S' z.1) z.2) '' hammingBall η S) ≤ 1 :=
    fun _ _ _ ↦ Real.sSup_le (by rintro _ ⟨S', _, rfl⟩; exact labelLoss_le_one _ _) zero_le_one
  refine pmfExpect_mono_of_nonneg_le
    (fun S ↦ pmfExpect_nonneg fun _ ↦ sSup_seedExpect_hammingBall_nonneg η S _)
    (fun S ↦ pmfExpect_le_of_le_const (fun _ ↦ seedExpect_nonneg _) fun z ↦
      seedExpect_le_one fun r _ ↦ h_pt S z r)
    fun S ↦ pmfExpect_mono_of_nonneg_le
      (fun _ ↦ sSup_seedExpect_hammingBall_nonneg η S _)
      (fun z ↦ seedExpect_le_one fun r _ ↦ h_pt S z r)
      fun z ↦ by
        refine csSup_le ((hammingBall_nonempty hη S).image _) ?_
        rintro _ ⟨S', hS', rfl⟩
        exact seedExpect_mono (fun r _ ↦ h_pt S z r) fun _ _ ↦
          le_csSup (bddAbove_hammingBall_image_one η S _ fun _ ↦ labelLoss_le_one _ _)
            ⟨S', hS', rfl⟩

/-- Private-randomness excess error
$\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) :=
L_{\mathcal{D}, \eta}(\mathcal{A}, n) - \inf_{h \in \mathcal{H}} L_{\mathcal{D}}(h)$. -/
def excessError {X : Type*} (H : Set (X → Bool)) (D : PMF (X × Bool)) (η : ℝ)
    (A : RandomizedLearner X) (n : ℕ) : ℝ := advLoss D η A n - optLoss H D

/-- Definitional expansion of `excessError`. -/
lemma excessError_def {X : Type*} (H : Set (X → Bool)) (D : PMF (X × Bool)) (η : ℝ)
    (A : RandomizedLearner X) (n : ℕ) :
    excessError H D η A n = advLoss D η A n - optLoss H D := rfl

/-- Public-randomness excess error
$\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}^{\mathtt{pub}}(\mathcal{A}, n)$. -/
def pubExcessError {X : Type*} (H : Set (X → Bool)) (D : PMF (X × Bool)) (η : ℝ)
    (A : RandomizedLearner X) (n : ℕ) : ℝ := pubAdvLoss D η A n - optLoss H D

/-- Definitional expansion of `pubExcessError`. -/
lemma pubExcessError_def {X : Type*} (H : Set (X → Bool)) (D : PMF (X × Bool)) (η : ℝ)
    (A : RandomizedLearner X) (n : ℕ) :
    pubExcessError H D η A n = pubAdvLoss D η A n - optLoss H D := rfl

/-- Clean (unpoisoned) excess error
$\mathtt{excess}_{\mathcal{H}, \mathcal{D}}(\mathcal{A}, n) :=
L_{\mathcal{D}}(\mathcal{A}, n) - \inf_{h \in \mathcal{H}} L_{\mathcal{D}}(h)$. -/
def cleanExcessError {X : Type*} (H : Set (X → Bool)) (D : PMF (X × Bool))
    (A : RandomizedLearner X) (n : ℕ) : ℝ := learnerLoss D A n - optLoss H D

/-- Definitional expansion of `cleanExcessError`. -/
lemma cleanExcessError_def {X : Type*} (H : Set (X → Bool)) (D : PMF (X × Bool))
    (A : RandomizedLearner X) (n : ℕ) :
    cleanExcessError H D A n = learnerLoss D A n - optLoss H D := rfl

/-- Upper bound `excessError H D η A n ≤ 1`. -/
theorem excessError_le_one {X : Type*} (H : Set (X → Bool)) (D : PMF (X × Bool)) (η : ℝ)
    (A : RandomizedLearner X) (n : ℕ) : excessError H D η A n ≤ 1 :=
  (sub_le_self _ (optLoss_nonneg H D)).trans (advLoss_le_one D η A n)

/-- Upper bound `cleanExcessError H D A n ≤ 1`. -/
theorem cleanExcessError_le_one {X : Type*} (H : Set (X → Bool)) (D : PMF (X × Bool))
    (A : RandomizedLearner X) (n : ℕ) : cleanExcessError H D A n ≤ 1 :=
  (sub_le_self _ (optLoss_nonneg H D)).trans (learnerLoss_le_one D A n)

/-- Monotonicity of `excessError` in the poisoning budget $0 \le \eta_1 \le \eta_2$. -/
theorem excessError_mono_budget {X : Type*} (H : Set (X → Bool)) (D : PMF (X × Bool))
    {η₁ η₂ : ℝ} (hη₁ : 0 ≤ η₁) (h : η₁ ≤ η₂) (A : RandomizedLearner X) (n : ℕ) :
    excessError H D η₁ A n ≤ excessError H D η₂ A n :=
  sub_le_sub_right (advLoss_mono_budget D hη₁ h A n) (optLoss H D)

/-- $\eta$-prediction stability $\lambda_n(\mathcal{A} \mid \mathcal{D}, \eta)$. -/
def predStability {X : Type*} (A : RandomizedLearner X) (D : PMF (X × Bool))
    (η : ℝ) (n : ℕ) : ℝ :=
  pmfExpect (samplePMF D n) (fun S ↦
    pmfExpect D (fun z ↦
      sSup ((fun S' ↦ seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) (A.predict r S z.1))) ''
        hammingBall η S)))

/-- Definitional expansion of `predStability`. -/
lemma predStability_def {X : Type*} (A : RandomizedLearner X) (D : PMF (X × Bool))
    (η : ℝ) (n : ℕ) :
    predStability A D η n = pmfExpect (samplePMF D n) (fun S ↦
      pmfExpect D (fun z ↦
        sSup ((fun S' ↦ seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) (A.predict r S z.1))) ''
          hammingBall η S))) := rfl

/-- Non-negativity of `predStability`. -/
theorem predStability_nonneg {X : Type*} (A : RandomizedLearner X) (D : PMF (X × Bool))
    (η : ℝ) (n : ℕ) : 0 ≤ predStability A D η n :=
  pmfExpect_nonneg fun S ↦ pmfExpect_nonneg fun z ↦
    sSup_seedExpect_hammingBall_nonneg η S fun S' r ↦
      labelLoss (A.predict r S' z.1) (A.predict r S z.1)

/-- Upper bound `predStability A D η n ≤ 1`. -/
theorem predStability_le_one {X : Type*} (A : RandomizedLearner X) (D : PMF (X × Bool))
    (η : ℝ) (n : ℕ) : predStability A D η n ≤ 1 :=
  pmfExpect_le_of_le_const
    (fun S ↦ pmfExpect_nonneg fun _ ↦ sSup_seedExpect_hammingBall_nonneg η S _)
    fun S ↦ pmfExpect_le_of_le_const (fun _ ↦ sSup_seedExpect_hammingBall_nonneg η S _)
      fun _ ↦ sSup_seedExpect_hammingBall_le_one η S _ fun _ _ ↦ labelLoss_le_one _ _

/-- Clean learner loss is bounded above by adversarial loss when $\eta \ge 0$. -/
theorem learnerLoss_le_advLoss {X : Type*} (D : PMF (X × Bool)) {η : ℝ} (hη : 0 ≤ η)
    (A : RandomizedLearner X) (n : ℕ) : learnerLoss D A n ≤ advLoss D η A n :=
  pmfExpect_mono_of_nonneg_le
    (fun _ ↦ pmfExpect_nonneg fun _ ↦ seedExpect_nonneg _)
    (fun S ↦ pmfExpect_le_of_le_const (fun _ ↦ sSup_seedExpect_hammingBall_nonneg η S _)
      fun _ ↦ sSup_seedExpect_hammingBall_le_one η S _ fun _ _ ↦ labelLoss_le_one _ _)
    fun S ↦ pmfExpect_mono_of_nonneg_le
      (fun _ ↦ seedExpect_nonneg _)
      (fun _ ↦ sSup_seedExpect_hammingBall_le_one η S _ fun _ _ ↦ labelLoss_le_one _ _)
      fun _ ↦ le_csSup
        (bddAbove_hammingBall_image_one η S _ fun _ ↦
          seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _)
        ⟨S, self_mem_hammingBall hη S, rfl⟩

/-- Decomposition of $\eta$-adversarial loss into prediction stability and clean learner loss:
$L_{\mathcal{D}, \eta}(\mathcal{A}, n) \le \lambda_n(\mathcal{A} \mid \mathcal{D}, \eta) +
L_{\mathcal{D}}(\mathcal{A}, n)$ for $\eta \ge 0$. -/
theorem advLoss_le_predStability_add_learnerLoss {X : Type*} (D : PMF (X × Bool)) {η : ℝ}
    (hη : 0 ≤ η) (A : RandomizedLearner X) (n : ℕ) :
    advLoss D η A n ≤ predStability A D η n + learnerLoss D A n := by
  let stabPt (S : Fin n → X × Bool) (z : X × Bool) : ℝ :=
    sSup ((fun S' ↦ seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) (A.predict r S z.1))) ''
      hammingBall η S)
  let cleanPt (S : Fin n → X × Bool) (z : X × Bool) : ℝ :=
    seedExpect (fun r ↦ labelLoss (A.predict r S z.1) z.2)
  let advPt (S : Fin n → X × Bool) (z : X × Bool) : ℝ :=
    sSup ((fun S' ↦ seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) z.2)) '' hammingBall η S)
  have hstab_nn : ∀ S z, 0 ≤ stabPt S z := fun S _ ↦ sSup_seedExpect_hammingBall_nonneg η S _
  have hstab_le : ∀ S z, stabPt S z ≤ 1 := fun S _ ↦
    sSup_seedExpect_hammingBall_le_one η S _ fun _ _ ↦ labelLoss_le_one _ _
  have hclean_nn : ∀ S z, 0 ≤ cleanPt S z := fun _ _ ↦ seedExpect_nonneg _
  have hclean_le : ∀ S z, cleanPt S z ≤ 1 := fun _ _ ↦
    seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _
  have hadv_nn : ∀ S z, 0 ≤ advPt S z := fun S _ ↦ sSup_seedExpect_hammingBall_nonneg η S _
  have hpt : ∀ S z, advPt S z ≤ stabPt S z + cleanPt S z := fun S z ↦ by
    refine csSup_le ((hammingBall_nonempty hη S).image _) ?_
    rintro _ ⟨S', hS', rfl⟩
    have htri : seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) z.2) ≤
        seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) (A.predict r S z.1) +
          labelLoss (A.predict r S z.1) z.2) :=
      seedExpect_mono
        (fun _ _ ↦ add_le_add (labelLoss_le_one _ _) (labelLoss_le_one _ _))
        (fun r _ ↦ labelLoss_triangle (A.predict r S' z.1) (A.predict r S z.1) z.2)
    rw [seedExpect_add
      (fun _ _ ↦ labelLoss_nonneg _ _) (fun _ _ ↦ labelLoss_nonneg _ _)
      (fun _ _ ↦ labelLoss_le_one _ _) (fun _ _ ↦ labelLoss_le_one _ _)
      (A.measurable_labelLoss_predict A S' S z.1 z.1)] at htri
    refine htri.trans (add_le_add ?_ le_rfl)
    exact le_csSup
      (bddAbove_hammingBall_image_one η S _ fun _ ↦
        seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _)
      ⟨S', hS', rfl⟩
  calc advLoss D η A n
    _ ≤ pmfExpect (samplePMF D n) (fun S ↦ pmfExpect D (fun z ↦ stabPt S z + cleanPt S z)) :=
        pmfExpect_mono_of_nonneg_le
          (fun S ↦ pmfExpect_nonneg (hadv_nn S))
          (fun S ↦ pmfExpect_le_of_le_const
            (fun z ↦ add_nonneg (hstab_nn S z) (hclean_nn S z))
            (fun z ↦ add_le_add (hstab_le S z) (hclean_le S z)))
          fun S ↦ pmfExpect_mono_of_nonneg_le (hadv_nn S)
            (fun z ↦ add_le_add (hstab_le S z) (hclean_le S z)) (hpt S)
    _ = predStability A D η n + learnerLoss D A n := by
        have h_inner : ∀ S, pmfExpect D (fun z ↦ stabPt S z + cleanPt S z) =
            pmfExpect D (stabPt S) + pmfExpect D (cleanPt S) := fun S ↦
          pmfExpect_add zero_le_one
            (fun z ↦ by rw [abs_of_nonneg (hstab_nn S z)]; exact hstab_le S z)
            (fun z ↦ by rw [abs_of_nonneg (hclean_nn S z)]; exact hclean_le S z)
        simp only [h_inner]
        exact pmfExpect_add zero_le_one
          (fun S ↦ by
            rw [abs_of_nonneg (pmfExpect_nonneg (hstab_nn S))]
            exact pmfExpect_le_of_le_const (hstab_nn S) (hstab_le S))
          (fun S ↦ by
            rw [abs_of_nonneg (pmfExpect_nonneg (hclean_nn S))]
            exact pmfExpect_le_of_le_const (hclean_nn S) (hclean_le S))

/-- Excess error stability decomposition:
$\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) \le
\lambda_n(\mathcal{A} \mid \mathcal{D}, \eta) +
\mathtt{excess}_{\mathcal{H}, \mathcal{D}}(\mathcal{A}, n)$ for $\eta \ge 0$. -/
theorem excessError_le_predStability_add_cleanExcessError {X : Type*}
    (H : Set (X → Bool)) (D : PMF (X × Bool)) {η : ℝ} (hη : 0 ≤ η)
    (A : RandomizedLearner X) (n : ℕ) :
    excessError H D η A n ≤ predStability A D η n + cleanExcessError H D A n := by
  have h := advLoss_le_predStability_add_learnerLoss D hη A n
  simp only [excessError_def, cleanExcessError_def]; linarith

/-! ### 4. Shattering, VC Dimension, Representatives, and the Sauer–Shelah Lemma -/

/-- A binary concept class $\mathcal{H} \subseteq (X \to \mathrm{Bool})$ shatters a subset
$s \subseteq X$ if every labeling $f : s \to \mathrm{Bool}$ is realized by some
$h \in \mathcal{H}$. -/
def Shatters {X : Type*} (H : Set (X → Bool)) (s : Set X) : Prop :=
  ∀ f : s → Bool, ∃ h ∈ H, ∀ x : s, h x = f x

/-- Definitional expansion of `Shatters`. -/
lemma shatters_def {X : Type*} (H : Set (X → Bool)) (s : Set X) :
    Shatters H s = (∀ f : s → Bool, ∃ h ∈ H, ∀ x : s, h x = f x) := rfl

/-- Conversion of a binary concept class $\mathcal{H} \subseteq (X \to \mathrm{Bool})$ into its
family of positive support sets $\{\{x \in X : h(x) = \mathrm{true}\} : h \in \mathcal{H}\}$. -/
def toSetFamily {X : Type*} (H : Set (X → Bool)) : Set (Set X) :=
  (fun h : X → Bool ↦ {x : X | h x = true}) '' H

/-- Equivalence between `ProbabilityTheory.ShattersSet (toSetFamily H) s` and `Shatters H s`. -/
theorem shattersSet_toSetFamily_iff {X : Type*} {H : Set (X → Bool)} {s : Set X} :
    ProbabilityTheory.ShattersSet (toSetFamily H) s ↔ Shatters H s := by
  refine ⟨fun hshat f ↦ ?_, fun hshat T hT ↦ ?_⟩
  · let T : Set X := {x : X | ∃ hx : x ∈ s, f ⟨x, hx⟩ = true}
    obtain ⟨_, ⟨h, hh, rfl⟩, hEq⟩ := hshat (fun _ ⟨hx, _⟩ ↦ hx : T ⊆ s)
    refine ⟨h, hh, fun x ↦ ?_⟩
    have hx_mem : (x : X) ∈ s ∩ {y : X | h y = true} ↔ (x : X) ∈ T :=
      iff_of_eq (congrArg ((x : X) ∈ ·) hEq)
    have hx_iff : h x = true ↔ f x = true := by simpa [T, x.2] using hx_mem
    exact Bool.eq_iff_iff.mpr hx_iff
  · let _ := Classical.propDecidable
    obtain ⟨h, hh, hEq⟩ := hshat (fun x : s ↦ decide ((x : X) ∈ T))
    refine ⟨{x : X | h x = true}, ⟨h, hh, rfl⟩, Set.Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hxs, hxh⟩
      have hx := hEq ⟨x, hxs⟩
      rw [hxh] at hx; exact of_decide_eq_true hx.symm
    · intro x hxT
      have hxs : x ∈ s := hT hxT
      exact ⟨hxs, by simpa [hxT] using hEq ⟨x, hxs⟩⟩

/-- Bounded Vapnik–Chervonenkis dimension: every finite subset $s \subseteq X$ shattered by
$\mathcal{H}$ has cardinality $|s| \le d$. -/
def HasVCDimLe {X : Type*} (H : Set (X → Bool)) (d : ℕ) : Prop :=
  ∀ s : Finset X, Shatters H (s : Set X) → s.card ≤ d

/-- Definitional expansion of `HasVCDimLe`. -/
lemma hasVCDimLe_def {X : Type*} (H : Set (X → Bool)) (d : ℕ) :
    HasVCDimLe H d = (∀ s : Finset X, Shatters H (s : Set X) → s.card ≤ d) := rfl

/-- Equivalence between `HasVCDimLe H d` and `ProbabilityTheory.HasVCDimLe (toSetFamily H) d`. -/
theorem hasVCDimLe_iff_toSetFamily {X : Type*} {H : Set (X → Bool)} {d : ℕ} :
    HasVCDimLe H d ↔ ProbabilityTheory.HasVCDimLe (toSetFamily H) d := by
  rw [ProbabilityTheory.hasVCDimLe_iff_forall_card_gt, hasVCDimLe_def]
  simp only [shattersSet_toSetFamily_iff]
  exact ⟨fun h s hgt hshat ↦ not_le_of_gt hgt (h s hshat),
    fun h s hshat ↦ not_lt.mp fun hgt ↦ h s hgt hshat⟩

/-- Exact Vapnik–Chervonenkis dimension $d \in \mathbb{N}$ of a binary concept class
$\mathcal{H}$. -/
def HasVCDim {X : Type*} (H : Set (X → Bool)) (d : ℕ) : Prop :=
  (∃ s : Finset X, s.card = d ∧ Shatters H (s : Set X)) ∧ HasVCDimLe H d

/-- Definitional expansion of `HasVCDim`. -/
lemma hasVCDim_def {X : Type*} (H : Set (X → Bool)) (d : ℕ) :
    HasVCDim H d = ((∃ s : Finset X, s.card = d ∧ Shatters H (s : Set X)) ∧ HasVCDimLe H d) :=
  rfl

/-- Extract the shattered $d$-element subset witness from `HasVCDim H d`. -/
theorem HasVCDim.exists_shatters {X : Type*} {H : Set (X → Bool)} {d : ℕ} (h : HasVCDim H d) :
    ∃ s : Finset X, s.card = d ∧ Shatters H (s : Set X) := h.1

/-- Extract the upper bound `HasVCDimLe H d` from `HasVCDim H d`. -/
theorem HasVCDim.hasVCDimLe {X : Type*} {H : Set (X → Bool)} {d : ℕ} (h : HasVCDim H d) :
    HasVCDimLe H d := h.2

/-- Every concept class with a finite VC dimension $d$ is nonempty. -/
theorem HasVCDim.nonempty {X : Type*} {H : Set (X → Bool)} {d : ℕ} (h : HasVCDim H d) :
    H.Nonempty := by
  obtain ⟨s, _, hshat⟩ := h.1; obtain ⟨h₀, hh₀, _⟩ := hshat (fun _ ↦ false); exact ⟨h₀, hh₀⟩

/-- Extended-valued Vapnik–Chervonenkis dimension
$\mathtt{VC}(\mathcal{H}) \in \mathbb{N} \cup \{\infty\}$. -/
def vcDim {X : Type*} (H : Set (X → Bool)) : ℕ∞ :=
  sSup {n : ℕ∞ | ∃ s : Finset X, (s.card : ℕ∞) = n ∧ Shatters H (s : Set X)}

/-- Definitional expansion of `vcDim`. -/
lemma vcDim_def {X : Type*} (H : Set (X → Bool)) :
    vcDim H = sSup {n : ℕ∞ | ∃ s : Finset X, (s.card : ℕ∞) = n ∧ Shatters H (s : Set X)} := rfl

/-- For any nonempty concept class $\mathcal{H}$, `vcDim H = (d : ℕ∞)` iff `HasVCDim H d`. -/
theorem vcDim_eq_coe_iff_hasVCDim {X : Type*} {H : Set (X → Bool)}
    (hH : H.Nonempty) (d : ℕ) : vcDim H = (d : ℕ∞) ↔ HasVCDim H d := by
  let S : Set ℕ∞ := {n : ℕ∞ | ∃ s : Finset X, (s.card : ℕ∞) = n ∧ Shatters H (s : Set X)}
  refine ⟨fun hvc ↦ ?_, fun ⟨⟨s₀, hcard₀, hshat₀⟩, hle⟩ ↦ ?_⟩
  · have hle : HasVCDimLe H d := fun s hshat ↦ by
      have h_le_sup : (s.card : ℕ∞) ≤ sSup S := le_sSup ⟨s, rfl, hshat⟩
      rw [← vcDim_def, hvc] at h_le_sup; exact_mod_cast h_le_sup
    refine ⟨?_, hle⟩
    by_contra hno; push Not at hno
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · obtain ⟨h₀, hh₀⟩ := hH
      exact hno ∅ Finset.card_empty
        (fun f ↦ ⟨h₀, hh₀, fun x ↦ (Finset.notMem_empty x.1 x.2).elim⟩)
    · have hsup_le : sSup S ≤ ((d - 1 : ℕ) : ℕ∞) := by
        refine sSup_le ?_; rintro _ ⟨s, rfl, hshat⟩
        have hlt : s.card < d := lt_of_le_of_ne (hle s hshat) (hno s · hshat)
        exact_mod_cast Nat.le_sub_one_of_lt hlt
      rw [← vcDim_def, hvc] at hsup_le
      have hlt : d ≤ d - 1 := by exact_mod_cast hsup_le
      omega
  · refine le_antisymm ?_ (le_sSup ⟨s₀, by exact_mod_cast hcard₀, hshat₀⟩)
    refine sSup_le ?_; rintro _ ⟨s, rfl, hshat⟩; exact_mod_cast hle s hshat

/-- Pointwise agreement relation $h \sim_s h'$ of two hypotheses $h, h' : X \to \mathrm{Bool}$ on
$s \subseteq X$. -/
def AgreeOn {X : Type*} (s : Set X) (h h' : X → Bool) : Prop := ∀ x ∈ s, h x = h' x

/-- Definitional expansion of `AgreeOn`. -/
lemma agreeOn_def {X : Type*} (s : Set X) (h h' : X → Bool) :
    AgreeOn s h h' = (∀ x ∈ s, h x = h' x) := rfl

/-- Reflexivity of `AgreeOn`. -/
theorem AgreeOn.refl {X : Type*} (s : Set X) (h : X → Bool) : AgreeOn s h h := fun _ _ ↦ rfl

/-- Symmetry of `AgreeOn`. -/
theorem AgreeOn.symm {X : Type*} {s : Set X} {h h' : X → Bool} (hEq : AgreeOn s h h') :
    AgreeOn s h' h := fun x hx ↦ (hEq x hx).symm

/-- Transitivity of `AgreeOn`. -/
theorem AgreeOn.trans {X : Type*} {s : Set X} {h₁ h₂ h₃ : X → Bool}
    (h12 : AgreeOn s h₁ h₂) (h23 : AgreeOn s h₂ h₃) :
    AgreeOn s h₁ h₃ := fun x hx ↦ (h12 x hx).trans (h23 x hx)

/-- Predicate stating that a finite set $\mathcal{H}_s \subseteq \mathcal{H}$ is a complete,
irredundant system of representatives of $\mathcal{H}$ under `AgreeOn s`. -/
def IsRepSetOn {X : Type*} (H : Set (X → Bool)) (s : Set X) (H_s : Finset (X → Bool)) : Prop :=
  (H_s : Set (X → Bool)) ⊆ H ∧
    (∀ h₁ ∈ H_s, ∀ h₂ ∈ H_s, AgreeOn s h₁ h₂ → h₁ = h₂) ∧
    ∀ h ∈ H, ∃ h' ∈ H_s, AgreeOn s h h'

/-- Definitional expansion of `IsRepSetOn`. -/
lemma isRepSetOn_def {X : Type*} (H : Set (X → Bool)) (s : Set X) (H_s : Finset (X → Bool)) :
    IsRepSetOn H s H_s =
      ((H_s : Set (X → Bool)) ⊆ H ∧
        (∀ h₁ ∈ H_s, ∀ h₂ ∈ H_s, AgreeOn s h₁ h₂ → h₁ = h₂) ∧
        ∀ h ∈ H, ∃ h' ∈ H_s, AgreeOn s h h') := rfl

/-- Auxiliary witness extraction from `ProbabilityTheory.tupleTrace (toSetFamily H)`. -/
lemma exists_mem_of_mem_tupleTrace_toSetFamily {X : Type*} {H : Set (X → Bool)}
    {s : Finset X} {t : Finset s}
    (ht : t ∈ ProbabilityTheory.tupleTrace (toSetFamily H) (fun x : s ↦ (x : X))) :
    ∃ h ∈ H, ∀ x : s, x ∈ t ↔ h x = true := by
  obtain ⟨_, ⟨h, hh, rfl⟩, hEq⟩ := ProbabilityTheory.mem_tupleTrace_iff.mp ht
  exact ⟨h, hh, hEq⟩

/-- Canonical finite representative set $\mathcal{H}_s \subseteq \mathcal{H}$ on a finite set of
points $s : \mathrm{Finset}\,X$. -/
def repSetOn {X : Type*} (H : Set (X → Bool)) (s : Finset X) : Finset (X → Bool) :=
  let _ := Classical.decEq (X → Bool)
  (ProbabilityTheory.tupleTrace (toSetFamily H) (fun x : s ↦ (x : X))).attach.image
    fun t ↦ Classical.choose (exists_mem_of_mem_tupleTrace_toSetFamily t.2)

/-- `repSetOn H s` is a valid representative set for $\mathcal{H}$ on $s$. -/
theorem isRepSetOn_repSetOn {X : Type*} (H : Set (X → Bool)) (s : Finset X) :
    IsRepSetOn H (s : Set X) (repSetOn H s) := by
  let _ := Classical.decEq (X → Bool)
  refine ⟨?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hh)
    exact (Classical.choose_spec (exists_mem_of_mem_tupleTrace_toSetFamily t.2)).1
  · intro h₁ hh₁ h₂ hh₂ hagree
    obtain ⟨⟨t₁, ht₁⟩, _, rfl⟩ := Finset.mem_image.mp hh₁
    obtain ⟨⟨t₂, ht₂⟩, _, rfl⟩ := Finset.mem_image.mp hh₂
    have hspec₁ := (Classical.choose_spec (exists_mem_of_mem_tupleTrace_toSetFamily ht₁)).2
    have hspec₂ := (Classical.choose_spec (exists_mem_of_mem_tupleTrace_toSetFamily ht₂)).2
    have ht_eq : t₁ = t₂ := by ext x; rw [hspec₁ x, hspec₂ x, hagree x.1 x.2]
    subst ht_eq; rfl
  · intro h hh
    let t : Finset s := Finset.univ.filter fun x : s ↦ h x = true
    have ht : t ∈ ProbabilityTheory.tupleTrace (toSetFamily H) (fun x : s ↦ (x : X)) :=
      ProbabilityTheory.mem_tupleTrace_iff.mpr
        ⟨{y : X | h y = true}, ⟨h, hh, rfl⟩, fun x ↦ by simp [t]⟩
    have hh' : Classical.choose (exists_mem_of_mem_tupleTrace_toSetFamily ht) ∈ repSetOn H s :=
      Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩
    have hspec := (Classical.choose_spec (exists_mem_of_mem_tupleTrace_toSetFamily ht)).2
    refine ⟨Classical.choose (exists_mem_of_mem_tupleTrace_toSetFamily ht), hh', fun x hx ↦ ?_⟩
    have hx_iff := hspec ⟨x, hx⟩
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hx_iff
    exact Bool.eq_iff_iff.mpr hx_iff

/-- Every element of `repSetOn H s` belongs to $\mathcal{H}$. -/
theorem repSetOn_subset {X : Type*} (H : Set (X → Bool)) (s : Finset X) :
    (repSetOn H s : Set (X → Bool)) ⊆ H := (isRepSetOn_repSetOn H s).1

/-- `repSetOn H s` is nonempty whenever $\mathcal{H}$ is nonempty. -/
theorem repSetOn_nonempty {X : Type*} {H : Set (X → Bool)} (hH : H.Nonempty) (s : Finset X) :
    (repSetOn H s).Nonempty := by
  obtain ⟨h, hh⟩ := hH; obtain ⟨h', hh', _⟩ := (isRepSetOn_repSetOn H s).2.2 h hh; exact ⟨h', hh'⟩

/-- Set of unlabeled feature points $\{x_1, \dots, x_n\}$ underlying a labeled sample $S$. -/
def samplePoints {X : Type*} {n : ℕ} (S : Fin n → X × Bool) : Finset X :=
  let _ := Classical.decEq X
  Finset.univ.image (fun i : Fin n ↦ (S i).1)

/-- The cardinality of `samplePoints S` is at most the sample length $n$. -/
theorem card_samplePoints_le {X : Type*} {n : ℕ} (S : Fin n → X × Bool) :
    (samplePoints S).card ≤ n := by
  let _ := Classical.decEq X
  exact Finset.card_image_le.trans_eq (by simp)

/-- Representative concept set $\mathcal{H}_S := \mathcal{H}_{\{x_1, \dots, x_n\}}$ associated
with a labeled sample $S \in (X \times \mathrm{Bool})^n$. -/
def sampleRepSet {X : Type*} {n : ℕ} (H : Set (X → Bool)) (S : Fin n → X × Bool) :
    Finset (X → Bool) := repSetOn H (samplePoints S)

/-- `sampleRepSet H S` is a valid representative set for $\mathcal{H}$ on `samplePoints S`. -/
theorem isRepSetOn_sampleRepSet {X : Type*} {n : ℕ} (H : Set (X → Bool))
    (S : Fin n → X × Bool) : IsRepSetOn H (samplePoints S : Set X) (sampleRepSet H S) :=
  isRepSetOn_repSetOn H (samplePoints S)

/-- Every element of `sampleRepSet H S` belongs to $\mathcal{H}$. -/
theorem sampleRepSet_subset {X : Type*} {n : ℕ} (H : Set (X → Bool)) (S : Fin n → X × Bool) :
    (sampleRepSet H S : Set (X → Bool)) ⊆ H := repSetOn_subset H (samplePoints S)

/-- `sampleRepSet H S` is nonempty whenever $\mathcal{H}$ is nonempty. -/
theorem sampleRepSet_nonempty {X : Type*} {n : ℕ} {H : Set (X → Bool)} (hH : H.Nonempty)
    (S : Fin n → X × Bool) : (sampleRepSet H S).Nonempty :=
  repSetOn_nonempty hH (samplePoints S)

/-- **Sauer–Shelah binomial bound**: for any concept class $\mathcal{H}$ with
`HasVCDimLe H d`, any finite set $s \subseteq X$, and any representative set $\mathcal{H}_s$ of
$\mathcal{H}$ on $s$, $|\mathcal{H}_s| \le \sum_{i=0}^d \binom{|s|}{i}$. -/
theorem card_repSetOn_le_sum_choose {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimLe H d) (s : Finset X) {H_s : Finset (X → Bool)}
    (hrep : IsRepSetOn H (s : Set X) H_s) :
    H_s.card ≤ ∑ i ∈ Finset.range (d + 1), s.card.choose i := by
  classical
  let pat : (X → Bool) → Finset s := fun h ↦ Finset.univ.filter fun x : s ↦ h x = true
  have hmaps : ∀ h ∈ H_s,
      pat h ∈ ProbabilityTheory.tupleTrace (toSetFamily H) (fun x : s ↦ (x : X)) := fun h hh ↦
    ProbabilityTheory.mem_tupleTrace_iff.mpr
      ⟨{y : X | h y = true}, ⟨h, hrep.1 hh, rfl⟩, fun x ↦ by simp [pat]⟩
  have hinj : Set.InjOn pat (H_s : Set (X → Bool)) := fun h₁ hh₁ h₂ hh₂ hpat ↦ by
    refine hrep.2.1 h₁ hh₁ h₂ hh₂ fun x hx ↦ ?_
    have hiff : (⟨x, hx⟩ : s) ∈ pat h₁ ↔ (⟨x, hx⟩ : s) ∈ pat h₂ :=
      iff_of_eq (congrArg ((⟨x, hx⟩ : s) ∈ ·) hpat)
    simp only [pat, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
    exact Bool.eq_iff_iff.mpr hiff
  have hcard_le : H_s.card ≤
      (ProbabilityTheory.tupleTrace (toSetFamily H) (fun x : s ↦ (x : X))).card :=
    Finset.card_le_card_of_injOn pat hmaps hinj
  have hsauer :=
    (hasVCDimLe_iff_toSetFamily.mp hvc).card_tupleTrace_le_sum_choose (fun x : s ↦ (x : X))
  rw [Fintype.card_coe] at hsauer
  exact hcard_le.trans hsauer

/-- **Sauer–Shelah polynomial bound**: for any concept class $\mathcal{H}$ with `HasVCDimLe H d`,
$1 \le d \le |s|$, and any representative set $\mathcal{H}_s$ of $\mathcal{H}$ on $s$,
$|\mathcal{H}_s| \le (e |s| / d)^d$. -/
theorem card_repSetOn_le_exp_mul_div_pow {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimLe H d) (hd : 1 ≤ d) {s : Finset X} (hds : d ≤ s.card)
    {H_s : Finset (X → Bool)} (hrep : IsRepSetOn H (s : Set X) H_s) :
    (H_s.card : ℝ) ≤ (Real.exp 1 * (s.card : ℝ) / (d : ℝ)) ^ d := by
  have h1 : (H_s.card : ℝ) ≤ ∑ i ∈ Finset.range (d + 1), (s.card.choose i : ℝ) := by
    exact_mod_cast card_repSetOn_le_sum_choose hvc s hrep
  exact h1.trans (ProbabilityTheory.sum_choose_le_exp_mul_div_pow hd hds)

/-- **Sauer–Shelah bound for sample representative sets**: for any concept class $\mathcal{H}$
with `HasVCDimLe H d`, $1 \le d \le k$, and any sample $S \in (X \times \mathrm{Bool})^k$,
$|\mathcal{H}_S| \le (e k / d)^d$. -/
theorem card_sampleRepSet_le_exp_mul_div_pow {X : Type*} {H : Set (X → Bool)} {d k : ℕ}
    (hvc : HasVCDimLe H d) (hd : 1 ≤ d) (hdk : d ≤ k) (S : Fin k → X × Bool) :
    ((sampleRepSet H S).card : ℝ) ≤ (Real.exp 1 * (k : ℝ) / (d : ℝ)) ^ d := by
  have h1 : (sampleRepSet H S).card ≤
      ∑ i ∈ Finset.range (d + 1), (samplePoints S).card.choose i :=
    card_repSetOn_le_sum_choose hvc (samplePoints S) (isRepSetOn_sampleRepSet H S)
  have h2 : (∑ i ∈ Finset.range (d + 1), (samplePoints S).card.choose i) ≤
      ∑ i ∈ Finset.range (d + 1), k.choose i :=
    Finset.sum_le_sum fun i _ ↦ Nat.choose_le_choose i (card_samplePoints_le S)
  have hcast : ((sampleRepSet H S).card : ℝ) ≤ ∑ i ∈ Finset.range (d + 1), (k.choose i : ℝ) := by
    exact_mod_cast h1.trans h2
  exact hcast.trans (ProbabilityTheory.sum_choose_le_exp_mul_div_pow hd hdk)

end Papers.arxiv_2506_03075
