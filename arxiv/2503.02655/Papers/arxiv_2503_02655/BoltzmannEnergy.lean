module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noémie C. Combe, "Quantum Geometry insights
   in Deep Learning", arXiv:2503.02655 (v1), https://arxiv.org/abs/2503.02655. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Boltzmann Machines, Energy-Based Models, and Free Energy

Formalizes the Boltzmann machine and energy-based model foundations from Sections 2 and 3.1 of
Combe, *Quantum Geometry insights in Deep Learning* (`arXiv:2503.02655v1`), under standard Lean
axioms:

* Partition functions `partitionFunction`, Boltzmann probability distributions `boltzmannProb`, and
  probability measures `boltzmannMeasure` on finite state spaces.
* Variational free energy `variationalFreeEnergy` and the Gibbs variational inequality establishing
  that `boltzmannProb E` uniquely minimizes free energy with minimum
  `-Real.log (partitionFunction E)`.
* Latent-variable (visible-hidden) Boltzmann machines, marginal visible probabilities
  `marginalBoltzmannProb`, and marginal free energy `marginalFreeEnergy`.

## Main declarations

* `Papers.arxiv_2503_02655.partitionFunction`: Partition function $Z(E) = \sum_x \exp(-E(x))$.
* `Papers.arxiv_2503_02655.boltzmannProb`: Boltzmann probability
  $p_E(x) = \exp(-E(x)) / Z(E)$.
* `Papers.arxiv_2503_02655.boltzmannMeasure`: Probability measure induced by `boltzmannProb`.
* `Papers.arxiv_2503_02655.variationalFreeEnergy`: Variational free energy functional.
* `Papers.arxiv_2503_02655.variationalFreeEnergy_ge_neg_log_partitionFunction`: Gibbs free energy
  lower bound $\mathcal{F}(q, E) \ge -\log Z(E)$.
* `Papers.arxiv_2503_02655.variationalFreeEnergy_eq_iff`: Equality holds iff $q = p_E$.
* `Papers.arxiv_2503_02655.marginalBoltzmannProb`: Visible marginal probability
  $P(x) = Z^{-1} \sum_h \exp(-E(x, h))$.
* `Papers.arxiv_2503_02655.exp_neg_marginalFreeEnergy_eq_sum`: Marginal free energy identity
  $\exp(-F(x)) = \sum_h \exp(-E(x, h))$.

## Source correspondence

* `main.tex`, Section 2 (`Boltzmann Machines and Energy-Based
  Models`, lines 143–170) and Section 3.1.5 (`The Role in Boltzmann Machines and Energy-Based
  Models`, lines 250–258, Eq. (5)).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_02655

section SingleLayer

variable {X : Type*} [Fintype X]

/-- Partition function $Z(E) = \sum_{x \in X} \exp(-E(x))$ of an energy function `E : X → ℝ`. -/
@[expose] noncomputable def partitionFunction (E : X → ℝ) : ℝ :=
  ∑ x : X, Real.exp (-E x)

lemma partitionFunction_def (E : X → ℝ) :
    partitionFunction E = ∑ x : X, Real.exp (-E x) := rfl

lemma partitionFunction_nonneg (E : X → ℝ) : 0 ≤ partitionFunction E :=
  Finset.sum_nonneg fun x _ ↦ (Real.exp_pos (-E x)).le

/-- On a nonempty finite state space, the partition function is strictly positive. -/
lemma partitionFunction_pos [Nonempty X] (E : X → ℝ) : 0 < partitionFunction E :=
  Finset.sum_pos (fun x _ ↦ Real.exp_pos (-E x)) Finset.univ_nonempty

/-- Boltzmann probability distribution $p_E(x) = \exp(-E(x)) / Z(E)$. -/
@[expose] noncomputable def boltzmannProb (E : X → ℝ) (x : X) : ℝ :=
  Real.exp (-E x) / partitionFunction E

lemma boltzmannProb_def (E : X → ℝ) (x : X) :
    boltzmannProb E x = Real.exp (-E x) / partitionFunction E := rfl

lemma boltzmannProb_nonneg (E : X → ℝ) (x : X) : 0 ≤ boltzmannProb E x :=
  div_nonneg (Real.exp_pos (-E x)).le (partitionFunction_nonneg E)

/-- Every configuration has strictly positive probability under the Boltzmann distribution. -/
lemma boltzmannProb_pos [Nonempty X] (E : X → ℝ) (x : X) : 0 < boltzmannProb E x :=
  div_pos (Real.exp_pos (-E x)) (partitionFunction_pos E)

/-- The Boltzmann probabilities sum to `1` over a nonempty finite state space. -/
@[simp]
lemma sum_boltzmannProb [Nonempty X] (E : X → ℝ) :
    ∑ x : X, boltzmannProb E x = 1 := by
  simp only [boltzmannProb, ← Finset.sum_div]
  exact div_self (partitionFunction_pos E).ne'

/-- The Boltzmann probability mass function `PMF X` associated with an energy function `E`. -/
noncomputable def boltzmannPMF [Nonempty X] (E : X → ℝ) : PMF X :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (boltzmannProb E x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ boltzmannProb_nonneg E x),
      sum_boltzmannProb, ENNReal.ofReal_one])

/-- The Boltzmann probability measure on `X` induced by `E`. -/
noncomputable def boltzmannMeasure [Nonempty X] [MeasurableSpace X] (E : X → ℝ) : Measure X :=
  (boltzmannPMF E).toMeasure

instance isProbabilityMeasure_boltzmannMeasure [Nonempty X] [MeasurableSpace X]
    (E : X → ℝ) :
    IsProbabilityMeasure (boltzmannMeasure E) :=
  PMF.toMeasure.isProbabilityMeasure (boltzmannPMF E)

/-! ### Variational Free Energy and Gibbs Inequality -/

/-- Variational free energy $\mathcal{F}(q, E) = \sum_x q(x) E(x) + \sum_x q(x) \log q(x)$
for a probability distribution `q : X → ℝ` (with convention `0 * log 0 = 0`). -/
@[expose] noncomputable def variationalFreeEnergy (q E : X → ℝ) : ℝ :=
  ∑ x : X, q x * E x + ∑ x : X, q x * Real.log (q x)

lemma variationalFreeEnergy_def (q E : X → ℝ) :
    variationalFreeEnergy q E = ∑ x : X, q x * E x + ∑ x : X, q x * Real.log (q x) := rfl

/-- At the Boltzmann distribution $q = p_E$, the variational free energy equals $-\log Z(E)$. -/
theorem variationalFreeEnergy_boltzmannProb [Nonempty X] (E : X → ℝ) :
    variationalFreeEnergy (boltzmannProb E) E = -Real.log (partitionFunction E) := by
  have hZ : 0 < partitionFunction E := partitionFunction_pos E
  have hterm : ∀ x : X,
      boltzmannProb E x * E x + boltzmannProb E x * Real.log (boltzmannProb E x) =
        -(boltzmannProb E x * Real.log (partitionFunction E)) := by
    intro x
    rw [boltzmannProb_def, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    ring
  rw [variationalFreeEnergy_def, ← Finset.sum_add_distrib]
  simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_mul, sum_boltzmannProb, one_mul]

private lemma mul_log_div_ge_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_sub, zero_div, log_zero, mul_zero, Left.neg_nonpos_iff]
    exact hb.le
  · have hpos : 0 < b / a := div_pos hb ha_pos
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div hb.ne' ha_pos.ne'] at hlog
    have h1 : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) :=
      mul_le_mul_of_nonneg_left hlog ha_pos.le
    have h2 : a * (b / a - 1) = b - a := by field_simp
    rw [Real.log_div ha_pos.ne' hb.ne']
    linarith

private lemma mul_log_div_eq_sub_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log (a / b) = a - b ↔ a = b := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, zero_sub, zero_eq_neg] at heq
    linarith
  · have hpos : 0 < b / a := div_pos hb ha_pos
    have hlog : Real.log (b / a) = b / a - 1 := by
      rw [Real.log_div ha_pos.ne' hb.ne'] at heq
      rw [Real.log_div hb.ne' ha_pos.ne']
      have hmul : a * Real.log b - a * Real.log a = b - a := by linarith
      have : a * (Real.log b - Real.log a) = a * (b / a - 1) := by
        calc a * (Real.log b - Real.log a) = a * Real.log b - a * Real.log a := by ring
          _ = b - a := hmul
          _ = a * (b / a - 1) := by field_simp
      exact mul_left_cancel₀ ha_pos.ne' this
    have hdiv : b / a = 1 := by
      by_contra hne
      have hsub_ne : b / a - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hlt := Real.add_one_lt_exp hsub_ne
      rw [← hlog, Real.exp_log hpos] at hlt
      linarith
    exact (div_eq_one_iff_eq ha_pos.ne').mp hdiv |>.symm

private lemma kl_identity [Nonempty X] (q E : X → ℝ) (hq_nonneg : ∀ x, 0 ≤ q x)
    (hq_sum : ∑ x : X, q x = 1) :
    variationalFreeEnergy q E + Real.log (partitionFunction E) =
      ∑ x : X, q x * Real.log (q x / boltzmannProb E x) := by
  have hZ : 0 < partitionFunction E := partitionFunction_pos E
  rw [variationalFreeEnergy_def, ← Finset.sum_add_distrib]
  have hlogZ : Real.log (partitionFunction E) =
      ∑ x : X, q x * Real.log (partitionFunction E) := by
    rw [← Finset.sum_mul, hq_sum, one_mul]
  rw [hlogZ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases eq_or_lt_of_le (hq_nonneg x) with hqx0 | hqx_pos
  · simp [← hqx0]
  · have hp_pos : 0 < boltzmannProb E x := boltzmannProb_pos E x
    rw [Real.log_div hqx_pos.ne' hp_pos.ne', boltzmannProb_def,
      Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    ring

/-- **Gibbs variational principle**: for any probability distribution `q` on `X`, the variational
free energy satisfies $\mathcal{F}(q, E) \ge -\log Z(E)$. -/
theorem variationalFreeEnergy_ge_neg_log_partitionFunction [Nonempty X] {q E : X → ℝ}
    (hq_nonneg : ∀ x, 0 ≤ q x) (hq_sum : ∑ x : X, q x = 1) :
    -Real.log (partitionFunction E) ≤ variationalFreeEnergy q E := by
  have hkl := kl_identity q E hq_nonneg hq_sum
  have hsum : 0 ≤ ∑ x : X, q x * Real.log (q x / boltzmannProb E x) := by
    calc (0 : ℝ) = ∑ x : X, (q x - boltzmannProb E x) := by
          rw [Finset.sum_sub_distrib, hq_sum, sum_boltzmannProb, sub_self]
      _ ≤ ∑ x : X, q x * Real.log (q x / boltzmannProb E x) :=
          Finset.sum_le_sum fun x _ ↦
            mul_log_div_ge_sub (hq_nonneg x) (boltzmannProb_pos E x)
  linarith

/-- Equality in the Gibbs variational inequality holds if and only if $q = p_E$. -/
theorem variationalFreeEnergy_eq_iff [Nonempty X] {q E : X → ℝ}
    (hq_nonneg : ∀ x, 0 ≤ q x) (hq_sum : ∑ x : X, q x = 1) :
    variationalFreeEnergy q E = -Real.log (partitionFunction E) ↔ q = boltzmannProb E := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ variationalFreeEnergy_boltzmannProb E⟩
  have hkl : ∑ x : X, q x * Real.log (q x / boltzmannProb E x) = 0 := by
    linarith [kl_identity q E hq_nonneg hq_sum]
  have hdiff :
      ∑ x : X, (q x * Real.log (q x / boltzmannProb E x) - (q x - boltzmannProb E x)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hkl, hq_sum, sum_boltzmannProb]
    ring
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    sub_nonneg.mpr (mul_log_div_ge_sub (hq_nonneg x) (boltzmannProb_pos E x))).mp hdiff
  ext x
  have hx := sub_eq_zero.mp (hterm0 x (Finset.mem_univ x))
  exact (mul_log_div_eq_sub_iff (hq_nonneg x) (boltzmannProb_pos E x)).mp hx

end SingleLayer

/-! ### Latent-Variable Boltzmann Machines and Marginal Free Energy -/

section LatentLayer

variable {X H : Type*} [Fintype X] [Fintype H]

/-- Visible-layer marginal Boltzmann probability
$P(x) = Z(E)^{-1} \sum_{h \in H} \exp(-E(x, h))$ for a joint energy `E : X × H → ℝ`. -/
@[expose] noncomputable def marginalBoltzmannProb (E : X × H → ℝ) (x : X) : ℝ :=
  (∑ h : H, Real.exp (-E (x, h))) / partitionFunction E

lemma marginalBoltzmannProb_def (E : X × H → ℝ) (x : X) :
    marginalBoltzmannProb E x = (∑ h : H, Real.exp (-E (x, h))) / partitionFunction E := rfl

/-- Marginalizing the joint Boltzmann distribution over hidden variables yields `P(x)`. -/
lemma sum_boltzmannProb_snd (E : X × H → ℝ) (x : X) :
    ∑ h : H, boltzmannProb E (x, h) = marginalBoltzmannProb E x := by
  simp only [boltzmannProb_def, marginalBoltzmannProb_def, ← Finset.sum_div]

/-- The visible marginal probabilities sum to `1`. -/
@[simp]
lemma sum_marginalBoltzmannProb [Nonempty X] [Nonempty H] (E : X × H → ℝ) :
    ∑ x : X, marginalBoltzmannProb E x = 1 := by
  simp_rw [← sum_boltzmannProb_snd]
  rw [← Fintype.sum_prod_type', sum_boltzmannProb]

/-- Free energy $F(x) = -\log \sum_{h \in H} \exp(-E(x, h))$ of a visible configuration `x`. -/
@[expose] noncomputable def marginalFreeEnergy (E : X × H → ℝ) (x : X) : ℝ :=
  -Real.log (∑ h : H, Real.exp (-E (x, h)))

omit [Fintype X] in
lemma marginalFreeEnergy_def (E : X × H → ℝ) (x : X) :
    marginalFreeEnergy E x = -Real.log (∑ h : H, Real.exp (-E (x, h))) := rfl

omit [Fintype X] in
/-- Fundamental free energy identity $\exp(-F(x)) = \sum_{h \in H} \exp(-E(x, h))$. -/
theorem exp_neg_marginalFreeEnergy_eq_sum [Nonempty H] (E : X × H → ℝ) (x : X) :
    Real.exp (-marginalFreeEnergy E x) = ∑ h : H, Real.exp (-E (x, h)) := by
  rw [marginalFreeEnergy_def, neg_neg]
  exact Real.exp_log (Finset.sum_pos (fun h _ ↦ Real.exp_pos (-E (x, h))) Finset.univ_nonempty)

/-- The joint partition function coincides with the partition function of the marginal free
energy: $Z(E) = Z(F)$. -/
theorem partitionFunction_marginalFreeEnergy [Nonempty H] (E : X × H → ℝ) :
    partitionFunction (marginalFreeEnergy E) = partitionFunction E := by
  simp only [partitionFunction_def, exp_neg_marginalFreeEnergy_eq_sum]
  exact (Fintype.sum_prod_type' (fun x h ↦ Real.exp (-E (x, h)))).symm

/-- The visible marginal distribution is the Boltzmann distribution of the free energy $F$. -/
theorem marginalBoltzmannProb_eq_boltzmannProb_freeEnergy [Nonempty H] (E : X × H → ℝ) (x : X) :
    marginalBoltzmannProb E x = boltzmannProb (marginalFreeEnergy E) x := by
  rw [marginalBoltzmannProb_def, boltzmannProb_def, exp_neg_marginalFreeEnergy_eq_sum,
    partitionFunction_marginalFreeEnergy]

end LatentLayer

end Papers.arxiv_2503_02655
