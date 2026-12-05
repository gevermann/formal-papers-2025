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

public import Papers.arxiv_2506_03075.Preliminaries
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Finite-Class Exponential Weights and VC Cover Bounds

Exponential-weights randomized learning for finite concept classes and sample-representative
$\varepsilon$-cover bounds for Vapnik–Chervonenkis classes under instance-targeted data poisoning,
proved under standard Lean axioms:
- **Finite concept classes**: the threshold-coupled exponential-weights learner `finiteExpLearner`
  with temperature `expTemp`, normalizing partition function `expWeightDenom`, Gibbs weights
  `expWeightProb`, and marginal prediction probability `expMarginal`, together with its empirical
  risk bound, uniform convergence bound, multiplicative Hamming-ball stability bound, prediction
  stability bound, and clean excess error bound.
- **$\varepsilon$-covers and VC representative nets**: disagreement probability `disagreeProb`,
  $\varepsilon$-cover predicate `IsEpsCover`, cover radius `coverRadius`, optimal-loss comparison
  `optLoss_le_optLoss_add_coverRadius`, and the expected cover-radius bounds
  `pmfExpect_coverRadius_le_of_isRepSetOn` and `pmfExpect_coverRadius_sampleRepSet_le` for sample
  representative sets of Vapnik–Chervonenkis classes via ghost-sample symmetrization and the
  Sauer–Shelah lemma.

## Main declarations

- `Papers.arxiv-2506.03075.expTemp`, `Papers.arxiv-2506.03075.expWeightDenom`,
  `Papers.arxiv-2506.03075.expWeightProb`, `Papers.arxiv-2506.03075.expMarginal`,
  `Papers.arxiv-2506.03075.finiteExpLearner`: exponential-weights randomized learner for a finite
  concept class.
- `Papers.arxiv-2506.03075.expWeightProb_sum_sampleLoss_le`,
  `Papers.arxiv-2506.03075.pmfExpect_sup_abs_popLoss_sub_sampleLoss_le`,
  `Papers.arxiv-2506.03075.expWeightProb_le_mul_exp_of_mem_hammingBall`,
  `Papers.arxiv-2506.03075.predStability_finiteExpLearner_le`,
  `Papers.arxiv-2506.03075.cleanExcessError_finiteExpLearner_le`,
  `Papers.arxiv-2506.03075.exists_learner_finite_concept_class`: finite-class empirical risk,
  uniform convergence, multiplicative stability, prediction stability, and clean excess error
  bounds.
- `Papers.arxiv-2506.03075.disagreeProb`, `Papers.arxiv-2506.03075.IsEpsCover`,
  `Papers.arxiv-2506.03075.coverRadius`,
  `Papers.arxiv-2506.03075.optLoss_le_optLoss_add_coverRadius`,
  `Papers.arxiv-2506.03075.pmfExpect_coverRadius_le_of_isRepSetOn`,
  `Papers.arxiv-2506.03075.pmfExpect_coverRadius_sampleRepSet_le`: $\varepsilon$-covers, cover
  radius, and expected cover radius of VC sample representative sets.

## Source correspondence

Corresponds to `arXiv-version.tex` (`arXiv:2506.03075v1`)
Section 5.1.1:
- `\label{Prop:Finite-Algo}` (lines 868–985): exponential-weights learner for finite concept
  classes, Claims 1–3, prediction stability, and clean excess error bounds.
- Definition 7 and `\label{Lem:Nets}` (lines 988–1046): $\varepsilon$-covers, cover radius
  $\mathcal{E}_{\mathcal{D}}(H)$, and expected cover radius of $\mathcal{H}_S$ for VC classes.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2506_03075

/-! ### 1. Finite-Class Exponential-Weights Learner -/

/-- Inverse temperature parameter $t := \sqrt{\frac{\log m}{\eta}}$ for the exponential-weights
learner on a finite concept class of size $m$ under poisoning budget $\eta$. -/
def expTemp (m : ℕ) (η : ℝ) : ℝ := √(Real.log (m : ℝ) / η)

/-- Definitional expansion of `expTemp`. -/
lemma expTemp_def (m : ℕ) (η : ℝ) : expTemp m η = √(Real.log (m : ℝ) / η) := rfl

/-- Non-negativity of `expTemp`. -/
theorem expTemp_nonneg (m : ℕ) (η : ℝ) : 0 ≤ expTemp m η := Real.sqrt_nonneg _

/-- Partition function $W(S) := \sum_{h \in \mathcal{H}} \exp(-t L_S(h))$ of the
exponential-weights learner on a finite concept class $\mathcal{H}$. -/
def expWeightDenom {X : Type*} {n : ℕ} (H : Finset (X → Bool)) (η : ℝ)
    (S : Fin n → X × Bool) : ℝ :=
  ∑ h ∈ H, Real.exp (-expTemp H.card η * sampleLoss S h)

/-- Definitional expansion of `expWeightDenom`. -/
lemma expWeightDenom_def {X : Type*} {n : ℕ} (H : Finset (X → Bool)) (η : ℝ)
    (S : Fin n → X × Bool) :
    expWeightDenom H η S = ∑ h ∈ H, Real.exp (-expTemp H.card η * sampleLoss S h) := rfl

/-- `expWeightDenom` is strictly positive whenever $\mathcal{H}$ is nonempty. -/
theorem expWeightDenom_pos {X : Type*} {n : ℕ} {H : Finset (X → Bool)} (hH : H.Nonempty)
    (η : ℝ) (S : Fin n → X × Bool) : 0 < expWeightDenom H η S :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hH

/-- Non-negativity of `expWeightDenom`. -/
theorem expWeightDenom_nonneg {X : Type*} {n : ℕ} (H : Finset (X → Bool)) (η : ℝ)
    (S : Fin n → X × Bool) : 0 ≤ expWeightDenom H η S :=
  Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- Exponential-weights sampling probability $\Pr(\mathcal{A}(S) = h) :=
\frac{\exp(-t L_S(h))}{W(S)}$ for $h \in \mathcal{H}$ (and $0$ outside $\mathcal{H}$). -/
def expWeightProb {X : Type*} {n : ℕ} (H : Finset (X → Bool)) (η : ℝ)
    (S : Fin n → X × Bool) (h : X → Bool) : ℝ :=
  let _ := Classical.decEq (X → Bool)
  if h ∈ H then Real.exp (-expTemp H.card η * sampleLoss S h) / expWeightDenom H η S else 0

/-- Definitional expansion of `expWeightProb`. -/
lemma expWeightProb_def {X : Type*} {n : ℕ} (H : Finset (X → Bool)) (η : ℝ)
    (S : Fin n → X × Bool) (h : X → Bool) :
    let _ := Classical.decEq (X → Bool)
    expWeightProb H η S h =
      if h ∈ H then Real.exp (-expTemp H.card η * sampleLoss S h) / expWeightDenom H η S
      else 0 := rfl

/-- Evaluation of `expWeightProb` on a member $h \in \mathcal{H}$. -/
@[simp, grind =] theorem expWeightProb_of_mem {X : Type*} {n : ℕ} {H : Finset (X → Bool)}
    (η : ℝ) (S : Fin n → X × Bool) {h : X → Bool} (hh : h ∈ H) :
    expWeightProb H η S h =
      Real.exp (-expTemp H.card η * sampleLoss S h) / expWeightDenom H η S := by
  let _ := Classical.decEq (X → Bool); simp [expWeightProb, hh]

/-- Non-negativity of `expWeightProb`. -/
theorem expWeightProb_nonneg {X : Type*} {n : ℕ} (H : Finset (X → Bool)) (η : ℝ)
    (S : Fin n → X × Bool) (h : X → Bool) : 0 ≤ expWeightProb H η S h := by
  let _ := Classical.decEq (X → Bool); rw [expWeightProb_def]; split_ifs
  · exact div_nonneg (Real.exp_pos _).le (expWeightDenom_nonneg H η S)
  · exact le_rfl

/-- The Gibbs probabilities `expWeightProb H η S` sum to $1$ over any nonempty finite class
$\mathcal{H}$. -/
@[simp] theorem sum_expWeightProb_eq_one {X : Type*} {n : ℕ} {H : Finset (X → Bool)}
    (hH : H.Nonempty) (η : ℝ) (S : Fin n → X × Bool) :
    ∑ h ∈ H, expWeightProb H η S h = 1 := by
  have hsum : (∑ h ∈ H, expWeightProb H η S h) =
      (∑ h ∈ H, Real.exp (-expTemp H.card η * sampleLoss S h)) / expWeightDenom H η S := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun h hh ↦ expWeightProb_of_mem η S hh
  rw [hsum, ← expWeightDenom_def, div_self (expWeightDenom_pos hH η S).ne']

/-- Upper bound `expWeightProb H η S h ≤ 1`. -/
theorem expWeightProb_le_one {X : Type*} {n : ℕ} (H : Finset (X → Bool)) (η : ℝ)
    (S : Fin n → X × Bool) (h : X → Bool) : expWeightProb H η S h ≤ 1 := by
  let _ := Classical.decEq (X → Bool); by_cases hh : h ∈ H
  · exact (Finset.single_le_sum (fun h' _ ↦ expWeightProb_nonneg H η S h') hh).trans_eq
      (sum_expWeightProb_eq_one ⟨h, hh⟩ η S)
  · simp [expWeightProb, hh]

/-- Marginal positive-prediction probability $\Pr_{h \sim \mathcal{A}(S)}[h(x) = 1] =
\sum_{h \in \mathcal{H} : h(x) = 1} \Pr(\mathcal{A}(S) = h)$ of the exponential-weights learner. -/
def expMarginal {X : Type*} (H : Finset (X → Bool)) (η : ℝ) {n : ℕ}
    (S : Fin n → X × Bool) (x : X) : ℝ :=
  if H.Nonempty then ∑ h ∈ H with h x = true, expWeightProb H η S h else 0

/-- Definitional expansion of `expMarginal`. -/
lemma expMarginal_def {X : Type*} (H : Finset (X → Bool)) (η : ℝ) {n : ℕ}
    (S : Fin n → X × Bool) (x : X) :
    expMarginal H η S x =
      if H.Nonempty then ∑ h ∈ H with h x = true, expWeightProb H η S h else 0 := rfl

/-- Non-negativity of `expMarginal`. -/
theorem expMarginal_nonneg {X : Type*} (H : Finset (X → Bool)) (η : ℝ) {n : ℕ}
    (S : Fin n → X × Bool) (x : X) : 0 ≤ expMarginal H η S x := by
  rw [expMarginal_def]; split_ifs
  · exact Finset.sum_nonneg fun h _ ↦ expWeightProb_nonneg H η S h
  · exact le_rfl

/-- Upper bound `expMarginal H η S x ≤ 1`. -/
theorem expMarginal_le_one {X : Type*} (H : Finset (X → Bool)) (η : ℝ) {n : ℕ}
    (S : Fin n → X × Bool) (x : X) : expMarginal H η S x ≤ 1 := by
  rw [expMarginal_def]; split_ifs with hH
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun h _ _ ↦ expWeightProb_nonneg H η S h).trans_eq (sum_expWeightProb_eq_one hH η S)
  · exact zero_le_one

/-- `expMarginal H η S x` lies in $[0, 1]$. -/
theorem expMarginal_mem_Icc {X : Type*} (H : Finset (X → Bool)) (η : ℝ) {n : ℕ}
    (S : Fin n → X × Bool) (x : X) : expMarginal H η S x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨expMarginal_nonneg H η S x, expMarginal_le_one H η S x⟩

/-- Threshold-coupled exponential-weights learner $\mathcal{B}$ for a finite concept class
$\mathcal{H}$ and poisoning budget $\eta$. -/
def finiteExpLearner {X : Type*} (H : Finset (X → Bool)) (η : ℝ) : RandomizedLearner X :=
  RandomizedLearner.ofMarginal (expMarginal H η)

/-- Definitional expansion of `finiteExpLearner`. -/
lemma finiteExpLearner_def {X : Type*} (H : Finset (X → Bool)) (η : ℝ) :
    finiteExpLearner H η = RandomizedLearner.ofMarginal (expMarginal H η) := rfl

/-- Marginal prediction probability of `finiteExpLearner`. -/
@[simp] theorem marginal_finiteExpLearner {X : Type*} (H : Finset (X → Bool)) (η : ℝ) {n : ℕ}
    (S : Fin n → X × Bool) (x : X) :
    (finiteExpLearner H η).marginal S x = expMarginal H η S x :=
  marginal_ofMarginal (fun S' x' ↦ expMarginal_mem_Icc H η S' x') S x

/-- Pointwise loss identity for `expMarginal`: for nonempty $\mathcal{H}$,
$|\mathrm{expMarginal}(S, x) - y| = \sum_{h \in \mathcal{H}} \Pr(\mathcal{A}(S) = h) |h(x) - y|$. -/
theorem abs_expMarginal_sub_labelToReal_eq_sum {X : Type*} {n : ℕ} {H : Finset (X → Bool)}
    (hH : H.Nonempty) (η : ℝ) (S : Fin n → X × Bool) (x : X) (y : Bool) :
    |expMarginal H η S x - labelToReal y| =
      ∑ h ∈ H, expWeightProb H η S h * labelLoss (h x) y := by
  obtain ⟨h0, h1⟩ := expMarginal_mem_Icc H η S x
  have hsplit : (∑ h ∈ H with h x = true, expWeightProb H η S h) +
      (∑ h ∈ H with ¬(h x = true), expWeightProb H η S h) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, sum_expWeightProb_eq_one hH η S]
  cases y with
  | false =>
    rw [labelToReal_false, sub_zero, abs_of_nonneg h0, expMarginal_def]
    simp only [hH, ↓reduceIte, Finset.sum_filter]
    exact Finset.sum_congr rfl fun h _ ↦ by cases h x <;> simp
  | true =>
    rw [labelToReal_true, abs_of_nonpos (sub_nonpos.mpr h1), neg_sub, expMarginal_def]
    simp only [hH, ↓reduceIte]
    rw [show 1 - (∑ h ∈ H with h x = true, expWeightProb H η S h) =
      ∑ h ∈ H with ¬(h x = true), expWeightProb H η S h by linarith, Finset.sum_filter]
    exact Finset.sum_congr rfl fun h _ ↦ by cases h x <;> simp

/-- Expected empirical loss bound for exponential weights at inverse temperature $t > 0$:
$\sum_{h \in \mathcal{H}} \frac{e^{-t L_S(h)}}{\sum_{h'} e^{-t L_S(h')}} L_S(h) \le
\inf_{h \in \mathcal{H}} L_S(h) + \frac{\log |\mathcal{H}|}{t}$. -/
theorem expWeightProb_sum_sampleLoss_le {X : Type*} {n : ℕ} {H : Finset (X → Bool)}
    (hH : H.Nonempty) {t : ℝ} (ht : 0 < t) (S : Fin n → X × Bool) :
    (∑ h ∈ H, (Real.exp (-t * sampleLoss S h) /
        ∑ h' ∈ H, Real.exp (-t * sampleLoss S h')) * sampleLoss S h) ≤
      sInf (sampleLoss S '' (H : Set (X → Bool))) + Real.log (H.card : ℝ) / t := by
  let W : ℝ := ∑ h' ∈ H, Real.exp (-t * sampleLoss S h')
  have hW_pos : 0 < W := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hH
  let p : (X → Bool) → ℝ := fun h ↦ Real.exp (-t * sampleLoss S h) / W
  let L : ℝ := ∑ h ∈ H, p h * sampleLoss S h
  have hp_nn : ∀ h ∈ H, 0 ≤ p h := fun h _ ↦ div_nonneg (Real.exp_pos _).le hW_pos.le
  have hp_sum : ∑ h ∈ H, p h = 1 := by dsimp [p]; rw [← Finset.sum_div, div_self hW_pos.ne']
  have hjensen : 1 ≤ Real.exp (-t * L) * ((H.card : ℝ) / W) := by
    have h1 : (∑ h ∈ H, p h * (t * (sampleLoss S h - L) + 1)) = 1 := by
      have hrew : ∀ h : X → Bool, p h * (t * (sampleLoss S h - L) + 1) =
          t * (p h * sampleLoss S h) - (t * L) * p h + p h := fun _ ↦ by ring
      simp only [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp [L]; rw [hp_sum]; ring
    have h2 : (∑ h ∈ H, p h * (t * (sampleLoss S h - L) + 1)) ≤
        ∑ h ∈ H, p h * Real.exp (t * (sampleLoss S h - L)) :=
      Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hp_nn h hh)
    have h3 : (∑ h ∈ H, p h * Real.exp (t * (sampleLoss S h - L))) =
        Real.exp (-t * L) * ((H.card : ℝ) / W) := by
      have hterm : ∀ h ∈ H, p h * Real.exp (t * (sampleLoss S h - L)) =
          Real.exp (-t * L) * (1 / W) := fun h _ ↦ by
        dsimp [p]
        rw [show t * (sampleLoss S h - L) = t * sampleLoss S h + (-t * L) by ring,
          Real.exp_add, div_eq_mul_inv]
        have hcancel : Real.exp (-t * sampleLoss S h) * Real.exp (t * sampleLoss S h) = 1 := by
          rw [← Real.exp_add]; simp
        exact ( by ring : Real.exp (-t * sampleLoss S h) * W⁻¹ *
          (Real.exp (t * sampleLoss S h) * Real.exp (-t * L)) =
          (Real.exp (-t * sampleLoss S h) * Real.exp (t * sampleLoss S h)) *
          (Real.exp (-t * L) * W⁻¹)).trans (by rw [hcancel, one_mul, one_div])
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        mul_comm (H.card : ℝ), mul_assoc, mul_one_div]
    linarith
  have hcard_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr hH.card_pos
  have h_le_of_mem : ∀ h₀ ∈ H, L - Real.log (H.card : ℝ) / t ≤ sampleLoss S h₀ := fun h₀ hh₀ ↦ by
    have hW_ge : Real.exp (-t * sampleLoss S h₀) ≤ W :=
      Finset.single_le_sum (f := fun h' ↦ Real.exp (-t * sampleLoss S h'))
        (fun _ _ ↦ (Real.exp_pos _).le) hh₀
    have hexp_le : Real.exp (t * L) ≤ Real.exp (t * sampleLoss S h₀ + Real.log (H.card : ℝ)) := by
      have hdiv : (H.card : ℝ) / W ≤ (H.card : ℝ) / Real.exp (-t * sampleLoss S h₀) :=
        div_le_div_of_nonneg_left hcard_pos.le (Real.exp_pos _) hW_ge
      have hmul := (mul_le_mul_of_nonneg_left hdiv (Real.exp_pos (-t * L)).le).trans' hjensen
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (t * L)).le
      have hL_cancel : Real.exp (t * L) * (Real.exp (-t * L) *
          ((H.card : ℝ) / Real.exp (-t * sampleLoss S h₀))) =
          Real.exp (t * sampleLoss S h₀ + Real.log (H.card : ℝ)) := by
        rw [← mul_assoc, ← Real.exp_add, show t * L + -t * L = 0 by ring, Real.exp_zero,
          one_mul, show -t * sampleLoss S h₀ = -(t * sampleLoss S h₀) by ring,
          Real.exp_neg, div_inv_eq_mul, Real.exp_add, Real.exp_log hcard_pos, mul_comm]
      rw [mul_one] at hmul2; rwa [hL_cancel] at hmul2
    have hdiv := div_le_div_of_nonneg_right (Real.exp_le_exp.mp hexp_le) ht.le
    rw [mul_div_cancel_left₀ _ ht.ne', add_div, mul_div_cancel_left₀ _ ht.ne'] at hdiv; linarith
  have hinf : L - Real.log (H.card : ℝ) / t ≤ sInf (sampleLoss S '' (H : Set (X → Bool))) := by
    refine le_csInf (hH.to_set.image (sampleLoss S)) ?_
    rintro _ ⟨h₀, hh₀, rfl⟩; exact h_le_of_mem h₀ (Finset.mem_coe.mp hh₀)
  linarith

/-- Empirical loss bound for `expWeightProb H η S` when $\eta > 0$:
$\sum_{h \in \mathcal{H}} \Pr(\mathcal{A}(S) = h) L_S(h) \le
\inf_{h \in \mathcal{H}} L_S(h) + \sqrt{\eta \log |\mathcal{H}|}$. -/
theorem sum_expWeightProb_mul_sampleLoss_le {X : Type*} {n : ℕ} {H : Finset (X → Bool)}
    (hH : H.Nonempty) {η : ℝ} (hη : 0 < η) (S : Fin n → X × Bool) :
    (∑ h ∈ H, expWeightProb H η S h * sampleLoss S h) ≤
      sInf (sampleLoss S '' (H : Set (X → Bool))) + √(η * Real.log (H.card : ℝ)) := by
  have hcard_ge : 1 ≤ H.card := hH.card_pos
  rcases eq_or_lt_of_le hcard_ge with hcard1 | hcard2
  · obtain ⟨h₀, hh₀⟩ := Finset.card_eq_one.mp hcard1.symm; subst hh₀
    have hprob : expWeightProb {h₀} η S h₀ = 1 := by
      simpa using sum_expWeightProb_eq_one (Finset.singleton_nonempty h₀) η S
    rw [Finset.sum_singleton, hprob, one_mul]; simp
  · have hlog_pos : 0 < Real.log (H.card : ℝ) := Real.log_pos (by exact_mod_cast hcard2)
    have ht_pos : 0 < expTemp H.card η := Real.sqrt_pos.mpr (div_pos hlog_pos hη)
    have hsum_eq : (∑ h ∈ H, expWeightProb H η S h * sampleLoss S h) =
        ∑ h ∈ H, (Real.exp (-expTemp H.card η * sampleLoss S h) /
          ∑ h' ∈ H, Real.exp (-expTemp H.card η * sampleLoss S h')) * sampleLoss S h :=
      Finset.sum_congr rfl fun h hh ↦ by rw [expWeightProb_of_mem η S hh, expWeightDenom_def]
    rw [hsum_eq]; refine (expWeightProb_sum_sampleLoss_le hH ht_pos S).trans ?_
    have hdiv_eq : Real.log (H.card : ℝ) / expTemp H.card η = √(η * Real.log (H.card : ℝ)) := by
      calc Real.log (H.card : ℝ) / expTemp H.card η
        _ = √(Real.log (H.card : ℝ) ^ 2) / √(Real.log (H.card : ℝ) / η) := by
            rw [expTemp_def, Real.sqrt_sq hlog_pos.le]
        _ = √(η * Real.log (H.card : ℝ)) := by
            rw [← Real.sqrt_div (sq_nonneg _)]; congr 1; have := hlog_pos.ne'; field_simp
    rw [hdiv_eq]

/-- Product-moment identity for i.i.d. draws under `samplePMF D n`: for any bounded function
$g : \alpha \to \mathbb{R}$,
$\mathbb{E}_{S \sim \mathcal{D}^n}[\prod_{i=1}^n g(S_i)] =
(\mathbb{E}_{a \sim \mathcal{D}}[g(a)])^n$. -/
theorem pmfExpect_samplePMF_prod {α : Type*} (D : PMF α) {g : α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hg : ∀ a, |g a| ≤ C) (n : ℕ) :
    pmfExpect (samplePMF D n) (fun S ↦ ∏ i : Fin n, g (S i)) = (pmfExpect D g) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprod_bdd : ∀ S : Fin (n + 1) → α, |∏ i : Fin (n + 1), g (S i)| ≤ C ^ (n + 1) :=
      fun S ↦ by
        have hle : (∏ i : Fin (n + 1), |g (S i)|) ≤ ∏ _i : Fin (n + 1), C := by
          gcongr with i _; exact hg (S i)
        rw [Finset.abs_prod]; exact hle.trans_eq (by simp)
    have hC_pow : 0 ≤ C ^ (n + 1) := pow_nonneg hC (n + 1)
    rw [samplePMF_succ, pmfExpect_bind D _ hC_pow hprod_bdd]
    have h_inner : ∀ a : α,
        pmfExpect ((samplePMF D n).map (Fin.cons a)) (fun S ↦ ∏ i : Fin (n + 1), g (S i)) =
          g a * (pmfExpect D g) ^ n := fun a ↦ by
      have hmap := pmfExpect_map (samplePMF D n) (@Fin.cons n (fun _ ↦ α) a)
        (f := fun S : Fin (n + 1) → α ↦ ∏ i : Fin (n + 1), g (S i)) hC_pow hprod_bdd
      have hcons : ((fun S : Fin (n + 1) → α ↦ ∏ i : Fin (n + 1), g (S i)) ∘
          (@Fin.cons n (fun _ ↦ α) a)) = fun S : Fin n → α ↦ g a * ∏ i : Fin n, g (S i) := by
        ext S; simp [Fin.prod_univ_succ]
      exact hmap.trans (by rw [hcons, pmfExpect_const_mul, ih])
    simp_rw [h_inner, pmfExpect_mul_const, pow_succ']

/-- Elementary hyperbolic cosine sub-Gaussian bound: for $|c| \le 1 / 2$,
$\frac{e^c + e^{-c}}{2} \le e^{c^2}$. -/
private lemma half_exp_add_exp_neg_le_exp_sq {c : ℝ} (hc : |c| ≤ 1 / 2) :
    (Real.exp c + Real.exp (-c)) / 2 ≤ Real.exp (c ^ 2) := by
  let u : ℝ := c / 2
  have hu_abs : |u| ≤ 1 / 4 := by
    dsimp [u]; rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; linarith
  obtain ⟨hu_low, hu_high⟩ := abs_le.mp hu_abs
  have h1_sub_pos : 0 < 1 - u := by linarith
  have h1_add_pos : 0 < 1 + u := by linarith
  have hexp_u : Real.exp u ≤ 1 / (1 - u) := by
    rw [le_div_iff₀ h1_sub_pos]
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith
  have hexp_neg_u : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [le_div_iff₀ h1_add_pos]
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) (Real.exp_pos (-u)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith
  have hexp_c : Real.exp c ≤ ((1 - u) ^ 2)⁻¹ := by
    rw [show Real.exp c = Real.exp u ^ 2 by rw [sq, ← Real.exp_add]; dsimp [u]; ring_nf,
      ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (Real.exp_pos u).le hexp_u 2
  have hexp_neg_c : Real.exp (-c) ≤ ((1 + u) ^ 2)⁻¹ := by
    rw [show Real.exp (-c) = Real.exp (-u) ^ 2 by rw [sq, ← Real.exp_add]; dsimp [u]; ring_nf,
      ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (Real.exp_pos (-u)).le hexp_neg_u 2
  have hpoly : ((1 - u) ^ 2 + (1 + u) ^ 2) ≤
      2 * (1 + 4 * u ^ 2) * ((1 - u) ^ 2 * (1 + u) ^ 2) := by
    have hu_sq : u ^ 2 ≤ 1 / 16 := by nlinarith
    have hid : 2 * (1 + 4 * u ^ 2) * ((1 - u) ^ 2 * (1 + u) ^ 2) - ((1 - u) ^ 2 + (1 + u) ^ 2) =
        2 * u ^ 2 * (1 - 7 * u ^ 2 + 4 * u ^ 4) := by ring
    have h4 : 0 ≤ 4 * (u ^ 2) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg (u ^ 2))
    have h_nonneg : 0 ≤ 2 * u ^ 2 * (1 - 7 * u ^ 2 + 4 * u ^ 4) :=
      mul_nonneg (mul_nonneg zero_le_two (sq_nonneg u)) (by nlinarith)
    linarith
  have hdenom_pos : 0 < (1 - u) ^ 2 * (1 + u) ^ 2 :=
    mul_pos (sq_pos_of_pos h1_sub_pos) (sq_pos_of_pos h1_add_pos)
  have h_avg : (((1 - u) ^ 2)⁻¹ + ((1 + u) ^ 2)⁻¹) / 2 ≤ 1 + c ^ 2 := by
    rw [inv_add_inv (sq_pos_of_pos h1_sub_pos).ne' (sq_pos_of_pos h1_add_pos).ne',
      div_div, div_le_iff₀ (mul_pos hdenom_pos zero_lt_two),
      show 1 + c ^ 2 = 1 + 4 * u ^ 2 by dsimp [u]; ring]
    linarith
  exact (div_le_div_of_nonneg_right (add_le_add hexp_c hexp_neg_c) zero_le_two).trans
    (h_avg.trans (by linarith [Real.add_one_le_exp (c ^ 2)]))

/-- Single-draw centered moment-generating function bound: for any concept
$h : X \to \mathrm{Bool}$, distribution $D : \mathrm{PMF}\,(X \times \mathrm{Bool})$, and
$|c| \le 1 / 2$,
$\mathbb{E}_{z \sim D}[\exp(c (\mathrm{labelLoss}(h(z_1), z_2) - L_D(h)))] \le e^{c^2}$. -/
private lemma pmfExpect_exp_centered_labelLoss_le {X : Type*} (D : PMF (X × Bool))
    (h : X → Bool) {c : ℝ} (hc : |c| ≤ 1 / 2) :
    pmfExpect D (fun z ↦ Real.exp (c * (labelLoss (h z.1) z.2 - popLoss D h))) ≤
      Real.exp (c ^ 2) := by
  let Y : X × Bool → ℝ := fun z ↦ labelLoss (h z.1) z.2 - popLoss D h
  have hY_abs : ∀ z, |Y z| ≤ 1 := fun z ↦ by
    obtain ⟨h1, h2⟩ := labelLoss_mem_Icc (h z.1) z.2; obtain ⟨h3, h4⟩ := popLoss_mem_Icc D h
    exact abs_le.mpr ⟨by dsimp [Y]; linarith, by dsimp [Y]; linarith⟩
  have hpt : ∀ z, Real.exp (c * Y z) ≤
      (Real.exp c + Real.exp (-c)) / 2 + ((Real.exp c - Real.exp (-c)) / 2) * Y z := fun z ↦ by
    obtain ⟨hlow, hhigh⟩ := abs_le.mp (hY_abs z)
    have hconv := convexOn_exp.2 (Set.mem_univ (-c)) (Set.mem_univ c)
      (show 0 ≤ (1 - Y z) / 2 by linarith) (show 0 ≤ (1 + Y z) / 2 by linarith)
      (show (1 - Y z) / 2 + (1 + Y z) / 2 = 1 by ring)
    simp only [smul_eq_mul] at hconv
    rwa [show (1 - Y z) / 2 * (-c) + (1 + Y z) / 2 * c = c * Y z by ring,
      show (1 - Y z) / 2 * Real.exp (-c) + (1 + Y z) / 2 * Real.exp c =
        (Real.exp c + Real.exp (-c)) / 2 + ((Real.exp c - Real.exp (-c)) / 2) * Y z by
        ring] at hconv
  have hlin_bdd : ∀ z,
      |(Real.exp c + Real.exp (-c)) / 2 + ((Real.exp c - Real.exp (-c)) / 2) * Y z| ≤
        Real.exp c + Real.exp (-c) := fun z ↦ by
    obtain ⟨hlow, hhigh⟩ := abs_le.mp (hY_abs z)
    have hpos1 : 0 < Real.exp c := Real.exp_pos c
    have hpos2 : 0 < Real.exp (-c) := Real.exp_pos (-c)
    rw [show (Real.exp c + Real.exp (-c)) / 2 + ((Real.exp c - Real.exp (-c)) / 2) * Y z =
      ((1 + Y z) / 2) * Real.exp c + ((1 - Y z) / 2) * Real.exp (-c) by ring,
      abs_of_nonneg (add_nonneg (mul_nonneg (by linarith) hpos1.le)
        (mul_nonneg (by linarith) hpos2.le))]
    nlinarith
  have hY_expect : pmfExpect D Y = 0 := by
    dsimp [Y]
    rw [pmfExpect_sub zero_le_one
      (fun z ↦ by rw [abs_of_nonneg (labelLoss_nonneg _ _)]; exact labelLoss_le_one _ _)
      (fun _ ↦ by rw [abs_of_nonneg (popLoss_nonneg D h)]; exact popLoss_le_one D h)]
    simp [popLoss_def]
  have h_expect_lin : pmfExpect D (fun z ↦
      (Real.exp c + Real.exp (-c)) / 2 + ((Real.exp c - Real.exp (-c)) / 2) * Y z) =
      (Real.exp c + Real.exp (-c)) / 2 := by
    let M : ℝ := Real.exp c + Real.exp (-c)
    have hM : 0 ≤ M := add_nonneg (Real.exp_pos c).le (Real.exp_pos (-c)).le
    rw [pmfExpect_add hM
      (fun _ ↦ by
        rw [abs_of_nonneg (div_nonneg hM zero_le_two)]; dsimp [M]
        linarith [Real.exp_pos c, Real.exp_pos (-c)])
      (fun z ↦ by
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_left (hY_abs z) (abs_nonneg _)).trans ?_
        rw [mul_one, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        have habs : |Real.exp c - Real.exp (-c)| ≤ M := (abs_sub _ _).trans
          (by rw [abs_of_pos (Real.exp_pos c), abs_of_pos (Real.exp_pos (-c))])
        linarith),
      pmfExpect_const, pmfExpect_const_mul, hY_expect, mul_zero, add_zero]
  exact ((pmfExpect_mono_of_nonneg_le (fun _ ↦ (Real.exp_pos _).le)
    (fun z ↦ (le_abs_self _).trans (hlin_bdd z)) hpt).trans_eq h_expect_lin).trans
    (half_exp_add_exp_neg_le_exp_sq hc)

/-- $n$-sample centered moment-generating function bound: for any concept $h : X \to \mathrm{Bool}$,
distribution $D : \mathrm{PMF}\,(X \times \mathrm{Bool})$, $n \in \mathbb{N}$, and $|c| \le 1 / 2$,
$\mathbb{E}_{S \sim \mathcal{D}^n}[\exp(n c (L_S(h) - L_D(h)))] \le e^{n c^2}$. -/
private lemma pmfExpect_exp_sampleLoss_sub_popLoss_le {X : Type*} (D : PMF (X × Bool))
    (h : X → Bool) (n : ℕ) {c : ℝ} (hc : |c| ≤ 1 / 2) :
    pmfExpect (samplePMF D n) (fun S ↦ Real.exp ((n : ℝ) * c * (sampleLoss S h - popLoss D h))) ≤
      Real.exp ((n : ℝ) * c ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let g : X × Bool → ℝ := fun z ↦ Real.exp (c * (labelLoss (h z.1) z.2 - popLoss D h))
    have hg_bdd : ∀ z, |g z| ≤ Real.exp 1 := fun z ↦ by
      dsimp [g]; rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      obtain ⟨h1, h2⟩ := labelLoss_mem_Icc (h z.1) z.2; obtain ⟨h3, h4⟩ := popLoss_mem_Icc D h
      obtain ⟨hc1, hc2⟩ := abs_le.mp hc; nlinarith
    have hprod_eq : (fun S : Fin n → X × Bool ↦
        Real.exp ((n : ℝ) * c * (sampleLoss S h - popLoss D h))) =
        fun S : Fin n → X × Bool ↦ ∏ i : Fin n, g (S i) := by
      ext S; dsimp [g]; rw [← Real.exp_sum, sampleLoss_def]; congr 1
      have hcancel : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
      calc (n : ℝ) * c * ((n : ℝ)⁻¹ * ∑ i : Fin n, labelLoss (h (S i).1) (S i).2 - popLoss D h)
        _ = c * ((n : ℝ) * (n : ℝ)⁻¹) * (∑ i : Fin n, labelLoss (h (S i).1) (S i).2) -
            (n : ℝ) * (c * popLoss D h) := by ring
        _ = c * (∑ i : Fin n, labelLoss (h (S i).1) (S i).2) - (n : ℝ) * (c * popLoss D h) := by
            rw [hcancel, mul_one]
        _ = ∑ i : Fin n, (c * (labelLoss (h (S i).1) (S i).2 - popLoss D h)) := by
            simp [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hprod_eq, pmfExpect_samplePMF_prod D (Real.exp_pos 1).le hg_bdd n]
    exact (pow_le_pow_left₀ (pmfExpect_nonneg fun _ ↦ (Real.exp_pos _).le)
      (pmfExpect_exp_centered_labelLoss_le D h hc) n).trans_eq (by rw [← Real.exp_nat_mul])

/-- Uniform convergence bound for a nonempty finite concept class $\mathcal{H}$:
$\mathbb{E}_{S \sim \mathcal{D}^n}[\sup_{h \in \mathcal{H}} |L_{\mathcal{D}}(h) - L_S(h)|] \le
2 \sqrt{\frac{\log(2 |\mathcal{H}|)}{n}}$. -/
theorem pmfExpect_sup_abs_popLoss_sub_sampleLoss_le {X : Type*} {n : ℕ}
    {H : Finset (X → Bool)} (hH : H.Nonempty) (D : PMF (X × Bool)) (hn : 0 < n) :
    pmfExpect (samplePMF D n)
      (fun S ↦ sSup ((fun h ↦ |popLoss D h - sampleLoss S h|) '' (H : Set (X → Bool)))) ≤
      2 * √(Real.log (2 * (H.card : ℝ)) / (n : ℝ)) := by
  let M : (Fin n → X × Bool) → ℝ :=
    fun S ↦ sSup ((fun h ↦ |popLoss D h - sampleLoss S h|) '' (H : Set (X → Bool)))
  have hM_nn : ∀ S, 0 ≤ M S := fun S ↦ by
    refine Real.sSup_nonneg ?_; rintro _ ⟨h, _, rfl⟩; exact abs_nonneg _
  have hM_le_one : ∀ S, M S ≤ 1 := fun S ↦ by
    refine Real.sSup_le ?_ zero_le_one; rintro _ ⟨h, _, rfl⟩
    obtain ⟨h1, h2⟩ := popLoss_mem_Icc D h; obtain ⟨h3, h4⟩ := sampleLoss_mem_Icc S h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let c : ℝ := √(Real.log (2 * (H.card : ℝ)) / (n : ℝ))
  by_cases hc_half : 1 / 2 < c
  · exact (pmfExpect_le_of_le_const hM_nn hM_le_one).trans (by linarith)
  · push Not at hc_half
    have hcard_ge : (1 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hH.card_pos
    have hlog_pos : 0 < Real.log (2 * (H.card : ℝ)) := Real.log_pos (by linarith)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hlog_pos hn_pos)
    have hc_abs : |c| ≤ 1 / 2 := by rw [abs_of_pos hc_pos]; exact hc_half
    have hc_neg_abs : |-c| ≤ 1 / 2 := by rw [abs_neg]; exact hc_abs
    let t : ℝ := (n : ℝ) * c
    have ht_pos : 0 < t := mul_pos hn_pos hc_pos
    let F : (Fin n → X × Bool) → ℝ := fun S ↦
      ∑ h ∈ H, (Real.exp (t * (sampleLoss S h - popLoss D h)) +
        Real.exp (-t * (sampleLoss S h - popLoss D h)))
    have hpt_exp : ∀ S, Real.exp (t * M S) ≤ F S := fun S ↦ by
      obtain ⟨h₀, hh₀, hmax⟩ :=
        Finset.exists_max_image H (fun h ↦ |popLoss D h - sampleLoss S h|) hH
      have hle : M S ≤ |popLoss D h₀ - sampleLoss S h₀| := by
        refine csSup_le (hH.to_set.image _) ?_
        rintro _ ⟨h, hh, rfl⟩; exact hmax h (Finset.mem_coe.mp hh)
      have h_mono : Real.exp (t * M S) ≤ Real.exp (t * |popLoss D h₀ - sampleLoss S h₀|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle ht_pos.le)
      have h_single : Real.exp (t * |popLoss D h₀ - sampleLoss S h₀|) ≤
          Real.exp (t * (sampleLoss S h₀ - popLoss D h₀)) +
            Real.exp (-t * (sampleLoss S h₀ - popLoss D h₀)) := by
        rw [abs_sub_comm]
        rcases le_total 0 (sampleLoss S h₀ - popLoss D h₀) with hsign | hsign
        · rw [abs_of_nonneg hsign]; linarith [Real.exp_pos (-t * (sampleLoss S h₀ - popLoss D h₀))]
        · rw [abs_of_nonpos hsign, mul_neg, ← neg_mul]
          linarith [Real.exp_pos (t * (sampleLoss S h₀ - popLoss D h₀))]
      exact (h_mono.trans h_single).trans (Finset.single_le_sum
        (f := fun h ↦ Real.exp (t * (sampleLoss S h - popLoss D h)) +
          Real.exp (-t * (sampleLoss S h - popLoss D h)))
        (fun _ _ ↦ add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hh₀)
    have hterm_bdd : ∀ (h : X → Bool) (S : Fin n → X × Bool),
        |Real.exp (t * (sampleLoss S h - popLoss D h)) +
          Real.exp (-t * (sampleLoss S h - popLoss D h))| ≤ 2 * Real.exp t := fun h S ↦ by
      obtain ⟨h1, h2⟩ := sampleLoss_mem_Icc S h; obtain ⟨h3, h4⟩ := popLoss_mem_Icc D h
      rw [abs_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))]
      have he1 : Real.exp (t * (sampleLoss S h - popLoss D h)) ≤ Real.exp t :=
        Real.exp_le_exp.mpr (by nlinarith)
      have he2 : Real.exp (-t * (sampleLoss S h - popLoss D h)) ≤ Real.exp t :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
    have hF_bdd : ∀ S, |F S| ≤ (H.card : ℝ) * (2 * Real.exp t) := fun S ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
        add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      exact (Finset.sum_le_sum fun h _ ↦ (le_abs_self _).trans (hterm_bdd h S)).trans_eq (by simp)
    have hF_expect : pmfExpect (samplePMF D n) F ≤
        2 * (H.card : ℝ) * Real.exp ((n : ℝ) * c ^ 2) := by
      dsimp [F]
      rw [pmfExpect_finset_sum (samplePMF D n) H
        (mul_nonneg zero_le_two (Real.exp_pos t).le) (fun h _ S ↦ hterm_bdd h S)]
      have h_each : ∀ h ∈ H,
          pmfExpect (samplePMF D n) (fun S ↦
            Real.exp (t * (sampleLoss S h - popLoss D h)) +
              Real.exp (-t * (sampleLoss S h - popLoss D h))) ≤
            2 * Real.exp ((n : ℝ) * c ^ 2) := fun h _ ↦ by
        rw [pmfExpect_add (Real.exp_pos t).le
          (fun S ↦ by
            rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
            obtain ⟨_, h2⟩ := sampleLoss_mem_Icc S h; obtain ⟨h3, _⟩ := popLoss_mem_Icc D h
            nlinarith)
          (fun S ↦ by
            rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
            obtain ⟨h1, _⟩ := sampleLoss_mem_Icc S h; obtain ⟨_, h4⟩ := popLoss_mem_Icc D h
            nlinarith)]
        have hpos_c := pmfExpect_exp_sampleLoss_sub_popLoss_le D h n hc_abs
        have hneg_c := pmfExpect_exp_sampleLoss_sub_popLoss_le D h n hc_neg_abs
        have hneg_eq : (fun S : Fin n → X × Bool ↦
            Real.exp (-t * (sampleLoss S h - popLoss D h))) =
            fun S ↦ Real.exp ((n : ℝ) * (-c) * (sampleLoss S h - popLoss D h)) := by
          ext S; dsimp [t]; ring_nf
        rw [hneg_eq]; rw [neg_sq] at hneg_c; linarith
      exact (Finset.sum_le_sum h_each).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
    let μ : ℝ := pmfExpect (samplePMF D n) M
    have hjensen : Real.exp (t * μ) ≤ pmfExpect (samplePMF D n) (fun S ↦ Real.exp (t * M S)) := by
      have hpt_j : ∀ S, Real.exp (t * μ) * (1 + t * M S - t * μ) ≤ Real.exp (t * M S) := fun S ↦ by
        have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t * (M S - μ)))
          (Real.exp_pos (t * μ)).le
        have h3 : Real.exp (t * μ) * Real.exp (t * (M S - μ)) = Real.exp (t * M S) := by
          rw [← Real.exp_add]; congr 1; ring
        rwa [h3, show t * (M S - μ) + 1 = 1 + t * M S - t * μ by ring] at h2
      have hμ_nn : 0 ≤ μ := pmfExpect_nonneg hM_nn
      have hμ_le : μ ≤ 1 := pmfExpect_le_of_le_const hM_nn hM_le_one
      have hlin_expect :
          pmfExpect (samplePMF D n) (fun S ↦ Real.exp (t * μ) * (1 + t * M S - t * μ)) =
            Real.exp (t * μ) := by
        rw [pmfExpect_const_mul]
        have h1t : 0 ≤ 1 + t := by linarith
        have h1_expect : pmfExpect (samplePMF D n) (fun S ↦ (1 + t * M S) - t * μ) = 1 := by
          rw [pmfExpect_sub (C := 1 + t) h1t
            (fun S ↦ by
              rw [abs_of_nonneg (add_nonneg zero_le_one (mul_nonneg ht_pos.le (hM_nn S)))]
              nlinarith [hM_le_one S])
            (fun _ ↦ by rw [abs_of_nonneg (mul_nonneg ht_pos.le hμ_nn)]; nlinarith),
            pmfExpect_add (C := 1 + t) h1t
            (fun _ ↦ by rw [abs_of_pos zero_lt_one]; linarith)
            (fun S ↦ by
              rw [abs_of_nonneg (mul_nonneg ht_pos.le (hM_nn S))]
              nlinarith [hM_le_one S])]
          simp [pmfExpect_const_mul, μ]
        rw [h1_expect, mul_one]
      rw [← hlin_expect]
      exact pmfExpect_mono (C := max (Real.exp (t * μ) * (1 + t)) (Real.exp t))
        (le_max_of_le_right (Real.exp_pos t).le)
        (fun S ↦ by
          have htm1 : 0 ≤ t * M S := mul_nonneg ht_pos.le (hM_nn S)
          have htm2 : t * M S ≤ t := mul_le_of_le_one_right ht_pos.le (hM_le_one S)
          have htμ1 : 0 ≤ t * μ := mul_nonneg ht_pos.le hμ_nn
          have htμ2 : t * μ ≤ t := mul_le_of_le_one_right ht_pos.le hμ_le
          rw [abs_mul, abs_of_pos (Real.exp_pos (t * μ))]
          exact (mul_le_mul_of_nonneg_left
            (abs_le.mpr ⟨by linarith, by linarith⟩) (Real.exp_pos (t * μ)).le).trans
            (le_max_left _ _))
        (fun S ↦ by
          rw [abs_of_pos (Real.exp_pos _)]
          exact (Real.exp_le_exp.mpr (by nlinarith [hM_le_one S])).trans (le_max_right _ _))
        hpt_j
    have hexp_bound : Real.exp (t * μ) ≤
        Real.exp (Real.log (2 * (H.card : ℝ)) + (n : ℝ) * c ^ 2) := by
      have h1 : pmfExpect (samplePMF D n) (fun S ↦ Real.exp (t * M S)) ≤
          pmfExpect (samplePMF D n) F :=
        pmfExpect_mono_of_nonneg_le (fun _ ↦ (Real.exp_pos _).le)
          (fun S ↦ (le_abs_self _).trans (hF_bdd S)) hpt_exp
      refine (hjensen.trans (h1.trans hF_expect)).trans_eq ?_
      rw [Real.exp_add, Real.exp_log (by linarith)]
    have hlog_bound : t * μ ≤ Real.log (2 * (H.card : ℝ)) + (n : ℝ) * c ^ 2 :=
      Real.exp_le_exp.mp hexp_bound
    have hrhs_eq : Real.log (2 * (H.card : ℝ)) + (n : ℝ) * c ^ 2 = t * (2 * c) := by
      have hcsq : (n : ℝ) * c ^ 2 = Real.log (2 * (H.card : ℝ)) := by
        dsimp [c]
        rw [Real.sq_sqrt (div_nonneg hlog_pos.le hn_pos.le), mul_div_cancel₀ _ hn_pos.ne']
      have htc : t * c = Real.log (2 * (H.card : ℝ)) := by dsimp [t]; rw [mul_assoc, ← sq, hcsq]
      linarith
    rw [hrhs_eq] at hlog_bound
    exact le_of_mul_le_mul_left hlog_bound ht_pos

/-- Multiplicative stability of `expWeightProb` on an $\eta'$-Hamming ball: for
$S' \in B_{\eta'}(S)$,
$e^{-2 t \eta'} \Pr(\mathcal{A}(S') = h) \le \Pr(\mathcal{A}(S) = h) \le
e^{2 t \eta'} \Pr(\mathcal{A}(S') = h)$. -/
theorem expWeightProb_le_mul_exp_of_mem_hammingBall {X : Type*} {n : ℕ}
    (H : Finset (X → Bool)) (η η' : ℝ)
    {S S' : Fin n → X × Bool} (hS' : S' ∈ hammingBall η' S) (h : X → Bool) :
    Real.exp (-2 * expTemp H.card η * η') * expWeightProb H η S' h ≤ expWeightProb H η S h ∧
      expWeightProb H η S h ≤ Real.exp (2 * expTemp H.card η * η') * expWeightProb H η S' h := by
  let _ := Classical.decEq (X → Bool)
  let t : ℝ := expTemp H.card η
  have ht : 0 ≤ t := expTemp_nonneg H.card η
  have hdist : normHammingDist S S' ≤ η' := mem_hammingBall_iff.mp hS'
  have hnum_le : ∀ (A B : Fin n → X × Bool) (h₀ : X → Bool),
      normHammingDist A B ≤ η' →
        Real.exp (-t * sampleLoss A h₀) ≤
          Real.exp (t * η') * Real.exp (-t * sampleLoss B h₀) := fun A B h₀ hAB ↦ by
    rw [← Real.exp_add, Real.exp_le_exp]
    obtain ⟨h1, _⟩ := abs_le.mp ((abs_sampleLoss_sub_le_normHammingDist A B h₀).trans hAB)
    nlinarith
  have hdenom_le : ∀ A B : Fin n → X × Bool,
      normHammingDist A B ≤ η' →
        expWeightDenom H η A ≤ Real.exp (t * η') * expWeightDenom H η B := fun A B hAB ↦ by
    simp only [expWeightDenom_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun h₀ _ ↦ hnum_le A B h₀ hAB
  have hprob_le : ∀ A B : Fin n → X × Bool,
      normHammingDist A B ≤ η' →
        expWeightProb H η A h ≤ Real.exp (2 * t * η') * expWeightProb H η B h := fun A B hAB ↦ by
    by_cases hh : h ∈ H
    · have hW_A : 0 < expWeightDenom H η A := expWeightDenom_pos ⟨h, hh⟩ η A
      have hW_B : 0 < expWeightDenom H η B := expWeightDenom_pos ⟨h, hh⟩ η B
      rw [expWeightProb_of_mem η A hh, expWeightProb_of_mem η B hh]
      have h1 : Real.exp (-t * sampleLoss A h) / expWeightDenom H η A ≤
          (Real.exp (t * η') * Real.exp (-t * sampleLoss B h)) / expWeightDenom H η A :=
        div_le_div_of_nonneg_right (hnum_le A B h hAB) hW_A.le
      have h2 : expWeightDenom H η B ≤ Real.exp (t * η') * expWeightDenom H η A :=
        hdenom_le B A (by rwa [normHammingDist_comm])
      have h3 : (Real.exp (t * η') * Real.exp (-t * sampleLoss B h)) / expWeightDenom H η A ≤
          Real.exp (2 * t * η') *
            (Real.exp (-t * sampleLoss B h) / expWeightDenom H η B) := by
        rw [mul_div_assoc', div_le_div_iff₀ hW_A hW_B,
          show Real.exp (2 * t * η') = Real.exp (t * η') * Real.exp (t * η') by
            rw [← Real.exp_add]; congr 1; ring]
        have hpos : 0 ≤ Real.exp (t * η') * Real.exp (-t * sampleLoss B h) :=
          mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        exact (mul_le_mul_of_nonneg_left h2 hpos).trans_eq (by ring)
      exact h1.trans h3
    · simp [expWeightProb, hh]
  refine ⟨?_, hprob_le S S' hdist⟩
  have hmul := mul_le_mul_of_nonneg_left (hprob_le S' S (by rwa [normHammingDist_comm]))
    (Real.exp_pos (-2 * t * η')).le
  rwa [← mul_assoc, ← Real.exp_add, show -2 * t * η' + 2 * t * η' = 0 by ring,
    Real.exp_zero, one_mul] at hmul

/-- Pointwise Lipschitz bound for `expMarginal` on an $\eta'$-Hamming ball ($\eta' \ge 0$):
$|\mathrm{expMarginal}(S', x) - \mathrm{expMarginal}(S, x)| \le 2 t \eta'$. -/
theorem abs_expMarginal_sub_le_of_mem_hammingBall {X : Type*} {n : ℕ}
    (H : Finset (X → Bool)) (η : ℝ) {η' : ℝ} (hη' : 0 ≤ η')
    {S S' : Fin n → X × Bool} (hS' : S' ∈ hammingBall η' S) (x : X) :
    |expMarginal H η S' x - expMarginal H η S x| ≤ 2 * expTemp H.card η * η' := by
  let t : ℝ := expTemp H.card η
  have ht : 0 ≤ t := expTemp_nonneg H.card η
  by_cases hH : H.Nonempty
  · have h_one_sub : 1 - Real.exp (-2 * t * η') ≤ 2 * t * η' := by
      linarith [Real.add_one_le_exp (-2 * t * η')]
    have h_one_sub_nn : 0 ≤ 1 - Real.exp (-2 * t * η') := by
      have hle : Real.exp (-2 * t * η') ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
      rw [Real.exp_zero] at hle; linarith
    have h_dir : ∀ A B : Fin n → X × Bool,
        B ∈ hammingBall η' A → expMarginal H η B x - expMarginal H η A x ≤ 2 * t * η' :=
      fun A B hAB ↦ by
        have hterm : ∀ h ∈ H.filter (fun h ↦ h x = true),
            expWeightProb H η B h - expWeightProb H η A h ≤
              (1 - Real.exp (-2 * t * η')) * expWeightProb H η B h := fun h _ ↦ by
          have hlow := (expWeightProb_le_mul_exp_of_mem_hammingBall H η η' hAB h).1
          dsimp [t]; linarith
        have hsum_le : expMarginal H η B x - expMarginal H η A x ≤
            (1 - Real.exp (-2 * t * η')) * expMarginal H η B x := by
          simp only [expMarginal_def, hH, ↓reduceIte, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_le_sum hterm
        exact (hsum_le.trans (mul_le_mul_of_nonneg_left
          (expMarginal_le_one H η B x) h_one_sub_nn)).trans (by linarith)
    have hS_mem : S ∈ hammingBall η' S' := by
      rw [mem_hammingBall_iff, normHammingDist_comm]; exact mem_hammingBall_iff.mp hS'
    exact abs_le.mpr ⟨by linarith [h_dir S' S hS_mem], h_dir S S' hS'⟩
  · simp only [expMarginal_def, hH, ↓reduceIte, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two ht) hη'

/-- General prediction stability bound for `finiteExpLearner H η` at radius $\eta' \ge 0$:
$\lambda_n(\mathrm{finiteExpLearner}\,\mathcal{H}\,\eta \mid \mathcal{D}, \eta') \le
2 \cdot \mathrm{expTemp}\,|\mathcal{H}|\,\eta \cdot \eta'$. -/
theorem predStability_finiteExpLearner_le_mul {X : Type*} (H : Finset (X → Bool))
    (η : ℝ) {η' : ℝ} (hη' : 0 ≤ η') (D : PMF (X × Bool)) (n : ℕ) :
    predStability (finiteExpLearner H η) D η' n ≤ 2 * expTemp H.card η * η' := by
  refine pmfExpect_le_of_le_const
    (fun S ↦ pmfExpect_nonneg fun _ ↦ by
      refine Real.sSup_nonneg ?_; rintro _ ⟨S', _, rfl⟩; exact seedExpect_nonneg _)
    fun S ↦ pmfExpect_le_of_le_const
      (fun _ ↦ by refine Real.sSup_nonneg ?_; rintro _ ⟨S', _, rfl⟩; exact seedExpect_nonneg _)
      fun z ↦ ?_
  refine csSup_le ((hammingBall_nonempty hη' S).image _) ?_
  rintro _ ⟨S', hS', rfl⟩
  dsimp only
  rw [finiteExpLearner_def,
    seedExpect_labelLoss_ofMarginal_eq_abs_sub
      (expMarginal_mem_Icc H η S' z.1) (expMarginal_mem_Icc H η S z.1)]
  exact abs_expMarginal_sub_le_of_mem_hammingBall H η hη' hS' z.1

/-- Prediction stability bound for `finiteExpLearner H η` at radius $\eta > 0$:
$\lambda_n(\mathrm{finiteExpLearner}\,\mathcal{H}\,\eta \mid \mathcal{D}, \eta) \le
4 \sqrt{\eta \log |\mathcal{H}|}$. -/
theorem predStability_finiteExpLearner_le {X : Type*} (H : Finset (X → Bool))
    {η : ℝ} (hη : 0 < η) (D : PMF (X × Bool)) (n : ℕ) :
    predStability (finiteExpLearner H η) D η n ≤ 4 * √(η * Real.log (H.card : ℝ)) := by
  refine (predStability_finiteExpLearner_le_mul H η hη.le D n).trans ?_
  have h_eq : expTemp H.card η * η = √(η * Real.log (H.card : ℝ)) := by
    calc expTemp H.card η * η
      _ = √(Real.log (H.card : ℝ) / η) * √(η ^ 2) := by rw [expTemp_def, Real.sqrt_sq hη.le]
      _ = √(η * Real.log (H.card : ℝ)) := by
          rw [← Real.sqrt_mul (div_nonneg (Real.log_natCast_nonneg H.card) hη.le)]
          congr 1; have := hη.ne'; field_simp
  have h_nn : 0 ≤ √(η * Real.log (H.card : ℝ)) := Real.sqrt_nonneg _
  linarith

/-- Prediction stability bound for `finiteExpLearner H η` at doubled radius $2\eta$:
$\lambda_n(\mathrm{finiteExpLearner}\,\mathcal{H}\,\eta \mid \mathcal{D}, 2\eta) \le
4 \sqrt{\eta \log |\mathcal{H}|}$. -/
theorem predStability_finiteExpLearner_two_mul_le {X : Type*} (H : Finset (X → Bool))
    {η : ℝ} (hη : 0 < η) (D : PMF (X × Bool)) (n : ℕ) :
    predStability (finiteExpLearner H η) D (2 * η) n ≤ 4 * √(η * Real.log (H.card : ℝ)) := by
  refine (predStability_finiteExpLearner_le_mul H η (by linarith) D n).trans_eq ?_
  have h_eq : expTemp H.card η * η = √(η * Real.log (H.card : ℝ)) := by
    calc expTemp H.card η * η
      _ = √(Real.log (H.card : ℝ) / η) * √(η ^ 2) := by rw [expTemp_def, Real.sqrt_sq hη.le]
      _ = √(η * Real.log (H.card : ℝ)) := by
          rw [← Real.sqrt_mul (div_nonneg (Real.log_natCast_nonneg H.card) hη.le)]
          congr 1; have := hη.ne'; field_simp
  linarith

/-- Clean excess error bound for `finiteExpLearner`: for any nonempty finite concept class
$\mathcal{H}$, $\eta > 0$, distribution $\mathcal{D}$, and $n > 0$,
$\mathtt{excess}_{\mathcal{H}, \mathcal{D}}(\mathrm{finiteExpLearner}\,\mathcal{H}\,\eta, n) \le
\sqrt{\eta \log |\mathcal{H}|} + 4 \sqrt{\frac{\log(2 |\mathcal{H}|)}{n}}$. -/
theorem cleanExcessError_finiteExpLearner_le {X : Type*} {H : Finset (X → Bool)}
    (hH : H.Nonempty) {η : ℝ} (hη : 0 < η) (D : PMF (X × Bool)) {n : ℕ} (hn : 0 < n) :
    cleanExcessError (H : Set (X → Bool)) D (finiteExpLearner H η) n ≤
      √(η * Real.log (H.card : ℝ)) + 4 * √(Real.log (2 * (H.card : ℝ)) / (n : ℝ)) := by
  let M : (Fin n → X × Bool) → ℝ :=
    fun S ↦ sSup ((fun h ↦ |popLoss D h - sampleLoss S h|) '' (H : Set (X → Bool)))
  have hM_nn : ∀ S, 0 ≤ M S := fun S ↦ by
    refine Real.sSup_nonneg ?_; rintro _ ⟨h, _, rfl⟩; exact abs_nonneg _
  have hM_le_one : ∀ S, M S ≤ 1 := fun S ↦ by
    refine Real.sSup_le ?_ zero_le_one; rintro _ ⟨h, _, rfl⟩
    obtain ⟨h1, h2⟩ := popLoss_mem_Icc D h; obtain ⟨h3, h4⟩ := sampleLoss_mem_Icc S h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hM_ge : ∀ (S : Fin n → X × Bool), ∀ h ∈ H, |popLoss D h - sampleLoss S h| ≤ M S :=
    fun S h hh ↦ le_csSup
      ⟨1, by
        rintro _ ⟨h', _, rfl⟩
        obtain ⟨h1, h2⟩ := popLoss_mem_Icc D h'; obtain ⟨h3, h4⟩ := sampleLoss_mem_Icc S h'
        exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
      ⟨h, Finset.mem_coe.mpr hh, rfl⟩
  have hpt_S : ∀ S : Fin n → X × Bool,
      pmfExpect D (fun z ↦
        seedExpect (fun r ↦ labelLoss ((finiteExpLearner H η).predict r S z.1) z.2)) ≤
        (optLoss (H : Set (X → Bool)) D + √(η * Real.log (H.card : ℝ))) + 2 * M S := fun S ↦ by
    have h_seed : ∀ z : X × Bool,
        seedExpect (fun r ↦ labelLoss ((finiteExpLearner H η).predict r S z.1) z.2) =
          ∑ h ∈ H, expWeightProb H η S h * labelLoss (h z.1) z.2 := fun z ↦ by
      rw [seedExpect_labelLoss_eq_abs_marginal_sub, marginal_finiteExpLearner,
        abs_expMarginal_sub_labelToReal_eq_sum hH η S z.1 z.2]
    simp_rw [h_seed]
    rw [pmfExpect_finset_sum D H zero_le_one (fun h _ z ↦ by
      rw [abs_of_nonneg (mul_nonneg (expWeightProb_nonneg H η S h) (labelLoss_nonneg _ _))]
      exact (mul_le_mul (expWeightProb_le_one H η S h) (labelLoss_le_one _ _)
        (labelLoss_nonneg _ _) zero_le_one).trans_eq (one_mul 1))]
    simp_rw [pmfExpect_const_mul, ← popLoss_def]
    have h1 : (∑ h ∈ H, expWeightProb H η S h * popLoss D h) ≤
        (∑ h ∈ H, expWeightProb H η S h * sampleLoss S h) + M S := by
      have h2 : (∑ h ∈ H, expWeightProb H η S h * popLoss D h) ≤
          ∑ h ∈ H, expWeightProb H η S h * (sampleLoss S h + M S) :=
        Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left
          (by linarith [(le_abs_self _).trans (hM_ge S h hh)]) (expWeightProb_nonneg H η S h)
      exact h2.trans_eq (by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          sum_expWeightProb_eq_one hH η S, one_mul])
    have h4 : sInf (sampleLoss S '' (H : Set (X → Bool))) ≤
        optLoss (H : Set (X → Bool)) D + M S := by
      rw [← sub_le_iff_le_add, le_optLoss_iff hH.to_set]
      intro h hh
      have h_inf_le : sInf (sampleLoss S '' (H : Set (X → Bool))) ≤ sampleLoss S h :=
        csInf_le ⟨0, by rintro _ ⟨h', _, rfl⟩; exact sampleLoss_nonneg S h'⟩ ⟨h, hh, rfl⟩
      have h_abs := hM_ge S h (Finset.mem_coe.mp hh)
      rw [abs_sub_comm] at h_abs
      linarith [(le_abs_self _).trans h_abs]
    linarith [sum_expWeightProb_mul_sampleLoss_le hH hη S]
  let C₀ : ℝ := optLoss (H : Set (X → Bool)) D + √(η * Real.log (H.card : ℝ))
  have hC₀_nn : 0 ≤ C₀ := add_nonneg (optLoss_nonneg _ D) (Real.sqrt_nonneg _)
  have h_expect : learnerLoss D (finiteExpLearner H η) n ≤
      C₀ + 2 * pmfExpect (samplePMF D n) M := by
    refine (pmfExpect_mono_of_nonneg_le
      (fun _ ↦ pmfExpect_nonneg fun _ ↦ seedExpect_nonneg _)
      (fun S ↦ add_le_add le_rfl (mul_le_mul_of_nonneg_left (hM_le_one S) zero_le_two))
      hpt_S).trans_eq ?_
    rw [pmfExpect_add (C := max C₀ 2) (le_max_of_le_left hC₀_nn)
      (fun _ ↦ by rw [abs_of_nonneg hC₀_nn]; exact le_max_left _ _)
      (fun S ↦ by
        rw [abs_of_nonneg (mul_nonneg zero_le_two (hM_nn S))]
        exact (mul_le_of_le_one_right zero_le_two (hM_le_one S)).trans (le_max_right _ _)),
      pmfExpect_const, pmfExpect_const_mul]
  have h_claim2 := pmfExpect_sup_abs_popLoss_sub_sampleLoss_le hH D hn
  rw [cleanExcessError_def]; dsimp [C₀, M] at h_expect; linarith

/-- **Finite-class exponential-weights learner guarantee**: for any nonempty finite concept class
$\mathcal{H}$ of cardinality $m = |\mathcal{H}|$ and any poisoning budget $\eta > 0$, there exists
a randomized learner $\mathcal{A}_{\mathcal{H}}$ whose prediction stability is at most
$4 \sqrt{\eta \log m}$ and whose clean excess error is at most
$\sqrt{\eta \log m} + 4 \sqrt{\frac{\log(2m)}{n}}$ for every distribution $\mathcal{D}$ and sample
size $n > 0$. -/
theorem exists_learner_finite_concept_class {X : Type*} {H : Finset (X → Bool)}
    (hH : H.Nonempty) {m : ℕ} (hm : H.card = m) {η : ℝ} (hη : 0 < η) :
    ∃ A : RandomizedLearner X, ∀ (D : PMF (X × Bool)) (n : ℕ), 0 < n →
      predStability A D η n ≤ 4 * √(η * Real.log (m : ℝ)) ∧
        cleanExcessError (H : Set (X → Bool)) D A n ≤
          √(η * Real.log (m : ℝ)) + 4 * √(Real.log (2 * (m : ℝ)) / (n : ℝ)) := by
  subst hm
  exact ⟨finiteExpLearner H η, fun D n hn ↦
    ⟨predStability_finiteExpLearner_le H hη D n,
      cleanExcessError_finiteExpLearner_le hH hη D hn⟩⟩

/-! ### 2. $\varepsilon$-Covers and the VC Sample Representative Cover Lemma -/

/-- Disagreement probability $\Pr_{(x, y) \sim \mathcal{D}}[h(x) \ne h'(x)] :=
\mathbb{E}_{(x, y) \sim \mathcal{D}}[|h(x) - h'(x)|]$ between two binary hypotheses. -/
def disagreeProb {X : Type*} (D : PMF (X × Bool)) (h h' : X → Bool) : ℝ :=
  pmfExpect D (fun z ↦ labelLoss (h z.1) (h' z.1))

/-- Definitional expansion of `disagreeProb`. -/
lemma disagreeProb_def {X : Type*} (D : PMF (X × Bool)) (h h' : X → Bool) :
    disagreeProb D h h' = pmfExpect D (fun z ↦ labelLoss (h z.1) (h' z.1)) := rfl

/-- The disagreement probability of a hypothesis with itself is $0$. -/
@[simp, grind =] theorem disagreeProb_self {X : Type*} (D : PMF (X × Bool)) (h : X → Bool) :
    disagreeProb D h h = 0 := by simp [disagreeProb]

/-- Symmetry of `disagreeProb`. -/
theorem disagreeProb_comm {X : Type*} (D : PMF (X × Bool)) (h h' : X → Bool) :
    disagreeProb D h h' = disagreeProb D h' h := by
  simp only [disagreeProb_def, labelLoss_comm]

/-- Non-negativity of `disagreeProb`. -/
theorem disagreeProb_nonneg {X : Type*} (D : PMF (X × Bool)) (h h' : X → Bool) :
    0 ≤ disagreeProb D h h' :=
  pmfExpect_nonneg fun z ↦ labelLoss_nonneg (h z.1) (h' z.1)

/-- Upper bound `disagreeProb D h h' ≤ 1`. -/
theorem disagreeProb_le_one {X : Type*} (D : PMF (X × Bool)) (h h' : X → Bool) :
    disagreeProb D h h' ≤ 1 :=
  pmfExpect_le_of_le_const (fun z ↦ labelLoss_nonneg (h z.1) (h' z.1))
    (fun z ↦ labelLoss_le_one (h z.1) (h' z.1))

/-- Population loss is $1$-Lipschitz with respect to `disagreeProb`:
$|L_{\mathcal{D}}(h) - L_{\mathcal{D}}(h')| \le \Pr_{(x, y) \sim \mathcal{D}}[h(x) \ne h'(x)]$. -/
theorem abs_popLoss_sub_le_disagreeProb {X : Type*} (D : PMF (X × Bool)) (h h' : X → Bool) :
    |popLoss D h - popLoss D h'| ≤ disagreeProb D h h' := by
  have hdir : ∀ f g : X → Bool, popLoss D f - popLoss D g ≤ disagreeProb D f g := fun f g ↦ by
    rw [sub_le_iff_le_add, popLoss_def, popLoss_def, disagreeProb_def]
    refine (pmfExpect_mono_of_nonneg_le
      (g := fun z : X × Bool ↦ labelLoss (f z.1) (g z.1) + labelLoss (g z.1) z.2) (C := 1 + 1)
      (fun z ↦ labelLoss_nonneg (f z.1) z.2)
      (fun z ↦ add_le_add (labelLoss_le_one _ _) (labelLoss_le_one _ _))
      (fun z ↦ labelLoss_triangle (f z.1) (g z.1) z.2)).trans_eq ?_
    exact pmfExpect_add (C := 1) zero_le_one
      (fun z ↦ by rw [abs_of_nonneg (labelLoss_nonneg _ _)]; exact labelLoss_le_one _ _)
      (fun z ↦ by rw [abs_of_nonneg (labelLoss_nonneg _ _)]; exact labelLoss_le_one _ _)
  refine abs_le.mpr ⟨?_, hdir h h'⟩
  have hrev := hdir h' h; rw [disagreeProb_comm] at hrev; linarith

/-- Predicate stating that $\mathcal{H}' \subseteq \mathcal{H}$ is an $\varepsilon$-cover of
$\mathcal{H}$ with respect to $\mathcal{D}$. -/
def IsEpsCover {X : Type*} (H H' : Set (X → Bool)) (D : PMF (X × Bool)) (ε : ℝ) : Prop :=
  H' ⊆ H ∧ ∀ h ∈ H, ∃ h' ∈ H', disagreeProb D h h' ≤ ε

/-- Definitional expansion of `IsEpsCover`. -/
lemma isEpsCover_def {X : Type*} (H H' : Set (X → Bool)) (D : PMF (X × Bool)) (ε : ℝ) :
    IsEpsCover H H' D ε = (H' ⊆ H ∧ ∀ h ∈ H, ∃ h' ∈ H', disagreeProb D h h' ≤ ε) := rfl

/-- Cover radius $\mathcal{E}_{\mathcal{D}}(\mathcal{H}') :=
\sup_{h \in \mathcal{H}} \inf_{h' \in \mathcal{H}'}
\Pr_{(x, y) \sim \mathcal{D}}[h(x) \ne h'(x)]$. -/
def coverRadius {X : Type*} (H H' : Set (X → Bool)) (D : PMF (X × Bool)) : ℝ :=
  sSup ((fun h ↦ sInf ((fun h' ↦ disagreeProb D h h') '' H')) '' H)

/-- Definitional expansion of `coverRadius`. -/
lemma coverRadius_def {X : Type*} (H H' : Set (X → Bool)) (D : PMF (X × Bool)) :
    coverRadius H H' D =
      sSup ((fun h ↦ sInf ((fun h' ↦ disagreeProb D h h') '' H')) '' H) := rfl

/-- Non-negativity of `coverRadius`. -/
theorem coverRadius_nonneg {X : Type*} (H H' : Set (X → Bool)) (D : PMF (X × Bool)) :
    0 ≤ coverRadius H H' D := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨h, _, rfl⟩
  refine Real.sInf_nonneg ?_; rintro _ ⟨h', _, rfl⟩; exact disagreeProb_nonneg D h h'

/-- Upper bound `coverRadius H H' D ≤ 1` when $\mathcal{H}'$ is nonempty. -/
theorem coverRadius_le_one {X : Type*} {H H' : Set (X → Bool)} (hH' : H'.Nonempty)
    (D : PMF (X × Bool)) : coverRadius H H' D ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one; rintro _ ⟨h, _, rfl⟩
  obtain ⟨h', hh'⟩ := hH'
  have hbdd : BddBelow ((fun h' ↦ disagreeProb D h h') '' H') :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact disagreeProb_nonneg D _ _⟩
  exact (csInf_le hbdd ⟨h', hh', rfl⟩).trans (disagreeProb_le_one D h h')

/-- Optimal-loss comparison under covering: for nonempty concept classes $\mathcal{H}$ and
$\mathcal{H}'$,
$\inf_{h' \in \mathcal{H}'} L_{\mathcal{D}}(h') \le \inf_{h \in \mathcal{H}} L_{\mathcal{D}}(h) +
\mathcal{E}_{\mathcal{D}}(\mathcal{H}')$. -/
theorem optLoss_le_optLoss_add_coverRadius {X : Type*} {H H' : Set (X → Bool)}
    (hH : H.Nonempty) (hH' : H'.Nonempty) (D : PMF (X × Bool)) :
    optLoss H' D ≤ optLoss H D + coverRadius H H' D := by
  rw [← sub_le_iff_le_add, le_optLoss_iff hH]
  intro h hh
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  have hbdd_sup : BddAbove ((fun h ↦ sInf ((fun h' ↦ disagreeProb D h h') '' H')) '' H) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨h₀, _, rfl⟩
    obtain ⟨h₀', hh₀'⟩ := hH'
    have hbdd_inf : BddBelow ((fun h' ↦ disagreeProb D h₀ h') '' H') :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact disagreeProb_nonneg D _ _⟩
    exact (csInf_le hbdd_inf ⟨h₀', hh₀', rfl⟩).trans (disagreeProb_le_one D h₀ h₀')
  have h_le_sup : sInf ((fun h' ↦ disagreeProb D h h') '' H') ≤ coverRadius H H' D :=
    le_csSup hbdd_sup ⟨h, hh, rfl⟩
  refine (le_csInf (hH'.image _) ?_).trans h_le_sup
  rintro _ ⟨h', hh', rfl⟩
  have hopt : optLoss H' D ≤ popLoss D h' := optLoss_le_popLoss D hh'
  have habs := abs_popLoss_sub_le_disagreeProb D h' h
  rw [disagreeProb_comm] at habs
  linarith [(le_abs_self _).trans habs]

/-- Empirical disagreement rate $\frac{1}{n} \sum_{i=1}^n |h_1(x_i) - h_2(x_i)|$ of two hypotheses
on an $n$-sample $S$. -/
private def sampleDisagree {X : Type*} {n : ℕ} (S : Fin n → X × Bool) (h₁ h₂ : X → Bool) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, labelLoss (h₁ (S i).1) (h₂ (S i).1)

private lemma sampleDisagree_nonneg {X : Type*} {n : ℕ} (S : Fin n → X × Bool)
    (h₁ h₂ : X → Bool) : 0 ≤ sampleDisagree S h₁ h₂ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ labelLoss_nonneg (h₁ (S i).1) (h₂ (S i).1))

private lemma sampleDisagree_le_one {X : Type*} {n : ℕ} (S : Fin n → X × Bool)
    (h₁ h₂ : X → Bool) : sampleDisagree S h₁ h₂ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sampleDisagree]
  · have hsum : (∑ i : Fin n, labelLoss (h₁ (S i).1) (h₂ (S i).1)) ≤ (n : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ labelLoss_le_one (h₁ (S i).1) (h₂ (S i).1)).trans_eq (by simp)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq
      (inv_mul_cancel₀ hn_pos.ne')

private lemma pmfExpect_sampleDisagree_eq_disagreeProb {X : Type*} {n : ℕ} (hn : 0 < n)
    (D : PMF (X × Bool)) (h₁ h₂ : X → Bool) :
    pmfExpect (samplePMF D n) (fun S ↦ sampleDisagree S h₁ h₂) = disagreeProb D h₁ h₂ := by
  dsimp [sampleDisagree]
  rw [pmfExpect_const_mul,
    pmfExpect_finset_sum (samplePMF D n) Finset.univ zero_le_one (fun i _ S ↦ by
      rw [abs_of_nonneg (labelLoss_nonneg _ _)]; exact labelLoss_le_one _ _)]
  have h_coord : ∀ i : Fin n,
      pmfExpect (samplePMF D n) (fun S ↦ labelLoss (h₁ (S i).1) (h₂ (S i).1)) =
        disagreeProb D h₁ h₂ := fun i ↦ by
    have hmap := pmfExpect_map (samplePMF D n) (fun S ↦ S i)
      (f := fun z : X × Bool ↦ labelLoss (h₁ z.1) (h₂ z.1)) zero_le_one (fun z ↦ by
        rw [abs_of_nonneg (labelLoss_nonneg _ _)]; exact labelLoss_le_one _ _)
    rw [samplePMF_map_eval D i] at hmap; exact hmap.symm
  simp only [h_coord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Ghost-sample disagreement contribution for a pair $p = (h_1, h_2)$ that agrees on $S$. -/
private def zeroErrGhostTerm {X : Type*} {n : ℕ} (S S' : Fin n → X × Bool)
    (p : (X → Bool) × (X → Bool)) : ℝ :=
  if ∀ i : Fin n, p.1 (S i).1 = p.2 (S i).1 then sampleDisagree S' p.1 p.2 else 0

/-- Supremum of `zeroErrGhostTerm S S'` over all pairs $p \in \mathcal{H} \times \mathcal{H}$. -/
private def zeroErrGhostSup {X : Type*} {n : ℕ} (H : Set (X → Bool))
    (S S' : Fin n → X × Bool) : ℝ :=
  sSup (zeroErrGhostTerm S S' '' (H ×ˢ H))

private lemma zeroErrGhostTerm_nonneg {X : Type*} {n : ℕ} (S S' : Fin n → X × Bool)
    (p : (X → Bool) × (X → Bool)) : 0 ≤ zeroErrGhostTerm S S' p := by
  dsimp [zeroErrGhostTerm]; split_ifs
  · exact sampleDisagree_nonneg S' p.1 p.2
  · exact le_rfl

private lemma zeroErrGhostTerm_le_one {X : Type*} {n : ℕ} (S S' : Fin n → X × Bool)
    (p : (X → Bool) × (X → Bool)) : zeroErrGhostTerm S S' p ≤ 1 := by
  dsimp [zeroErrGhostTerm]; split_ifs
  · exact sampleDisagree_le_one S' p.1 p.2
  · exact zero_le_one

private lemma zeroErrGhostSup_nonneg {X : Type*} {n : ℕ} (H : Set (X → Bool))
    (S S' : Fin n → X × Bool) : 0 ≤ zeroErrGhostSup H S S' := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨p, _, rfl⟩; exact zeroErrGhostTerm_nonneg S S' p

private lemma zeroErrGhostSup_le_one {X : Type*} {n : ℕ} (H : Set (X → Bool))
    (S S' : Fin n → X × Bool) : zeroErrGhostSup H S S' ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one; rintro _ ⟨p, _, rfl⟩; exact zeroErrGhostTerm_le_one S S' p

private lemma coverRadius_le_pmfExpect_zeroErrGhostSup {X : Type*} {n : ℕ}
    {H : Set (X → Bool)} (hH : H.Nonempty) (hn : 0 < n) (D : PMF (X × Bool))
    (S : Fin n → X × Bool) {H_S : Finset (X → Bool)}
    (hrep : IsRepSetOn H (samplePoints S : Set X) H_S) :
    coverRadius H (H_S : Set (X → Bool)) D ≤
      pmfExpect (samplePMF D n) (fun S' ↦ zeroErrGhostSup H S S') := by
  classical
  refine csSup_le (hH.image _) ?_
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨h', hh'_mem, hagree⟩ := hrep.2.2 h hh
  have hh'_H : h' ∈ H := hrep.1 hh'_mem
  have hagree_idx : ∀ i : Fin n, h (S i).1 = h' (S i).1 := fun i ↦
    hagree (S i).1 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hbdd_inf :
      BddBelow ((fun h' ↦ disagreeProb D h h') '' (H_S : Set (X → Bool))) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact disagreeProb_nonneg D _ _⟩
  have h_inf_le : sInf ((fun h' ↦ disagreeProb D h h') '' (H_S : Set (X → Bool))) ≤
      disagreeProb D h h' := csInf_le hbdd_inf ⟨h', Finset.mem_coe.mpr hh'_mem, rfl⟩
  refine h_inf_le.trans ?_
  rw [← pmfExpect_sampleDisagree_eq_disagreeProb hn D h h']
  refine pmfExpect_mono_of_nonneg_le
    (fun S' ↦ sampleDisagree_nonneg S' h h')
    (fun S' ↦ zeroErrGhostSup_le_one H S S')
    fun S' ↦ ?_
  have h_eq : sampleDisagree S' h h' = zeroErrGhostTerm S S' (h, h') := by
    dsimp [zeroErrGhostTerm]; simp [hagree_idx]
  rw [h_eq]
  have hbdd_sup : BddAbove (zeroErrGhostTerm S S' '' (H ×ˢ H)) :=
    ⟨1, by rintro _ ⟨p, _, rfl⟩; exact zeroErrGhostTerm_le_one S S' p⟩
  exact le_csSup hbdd_sup ⟨(h, h'), ⟨hh, hh'_H⟩, rfl⟩

/-- Product-sum representation for iterated `pmfExpect` over independent discrete distributions. -/
private lemma pmfExpect_pmfExpect_eq_tsum_prod {α₁ α₂ : Type*} (D₁ : PMF α₁) (D₂ : PMF α₂)
    {F : α₁ → α₂ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hF : ∀ a b, |F a b| ≤ C) :
    pmfExpect D₁ (fun a ↦ pmfExpect D₂ (fun b ↦ F a b)) =
      ∑' p : α₁ × α₂, (D₁ p.1).toReal * ((D₂ p.2).toReal * F p.1 p.2) := by
  have htsum_ne_top : (∑' p : α₁ × α₂, D₁ p.1 * D₂ p.2) ≠ ⊤ := by
    rw [tsum_prod']; simp [ENNReal.tsum_mul_left, PMF.tsum_coe]
  have hsum_toReal : Summable (fun p : α₁ × α₂ ↦ (D₁ p.1 * D₂ p.2).toReal) :=
    ENNReal.summable_toReal htsum_ne_top
  have hsum : Summable (fun p : α₁ × α₂ ↦ (D₁ p.1).toReal * ((D₂ p.2).toReal * F p.1 p.2)) := by
    refine Summable.of_norm_bounded (hsum_toReal.mul_right C) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg, ← mul_assoc, ← ENNReal.toReal_mul]
    exact mul_le_mul_of_nonneg_left (hF p.1 p.2) ENNReal.toReal_nonneg
  simp only [pmfExpect_def, ← tsum_mul_left]
  exact (hsum.tsum_prod' (fun a ↦
    (summable_pmf_mul_of_bdd hC (fun b ↦ hF a b)).mul_left (D₁ a).toReal)).symm

/-- Left coordinate-swapped sample: chooses $S'_i$ when $\sigma_i = \mathrm{true}$ and $S_i$
otherwise. -/
private def swapLeft {α : Type*} {n : ℕ} (σ : Fin n → Bool) (S S' : Fin n → α) (i : Fin n) : α :=
  if σ i then S' i else S i

/-- Right coordinate-swapped sample: chooses $S_i$ when $\sigma_i = \mathrm{true}$ and $S'_i$
otherwise. -/
private def swapRight {α : Type*} {n : ℕ} (σ : Fin n → Bool) (S S' : Fin n → α) (i : Fin n) : α :=
  if σ i then S i else S' i

/-- Coordinate-swap involution on pairs of $n$-samples. -/
private def swapEquiv {α : Type*} {n : ℕ} (σ : Fin n → Bool) :
    ((Fin n → α) × (Fin n → α)) ≃ ((Fin n → α) × (Fin n → α)) where
  toFun p := (swapLeft σ p.1 p.2, swapRight σ p.1 p.2)
  invFun p := (swapLeft σ p.1 p.2, swapRight σ p.1 p.2)
  left_inv p := by ext i <;> dsimp [swapLeft, swapRight] <;> cases σ i <;> rfl
  right_inv p := by ext i <;> dsimp [swapLeft, swapRight] <;> cases σ i <;> rfl

/-- Exchangeability of `(samplePMF D n, samplePMF D n)` under coordinate swaps
$(\mathrm{swapLeft}\,\sigma, \mathrm{swapRight}\,\sigma)$. -/
private lemma pmfExpect_swap_samplePMF {α : Type*} (D : PMF α) {n : ℕ} (σ : Fin n → Bool)
    {F : (Fin n → α) → (Fin n → α) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hF : ∀ S S', |F S S'| ≤ C) :
    pmfExpect (samplePMF D n) (fun S ↦
      pmfExpect (samplePMF D n) (fun S' ↦ F (swapLeft σ S S') (swapRight σ S S'))) =
      pmfExpect (samplePMF D n) (fun S ↦ pmfExpect (samplePMF D n) (fun S' ↦ F S S')) := by
  rw [pmfExpect_pmfExpect_eq_tsum_prod (samplePMF D n) (samplePMF D n) hC
      (fun S S' ↦ hF (swapLeft σ S S') (swapRight σ S S')),
    pmfExpect_pmfExpect_eq_tsum_prod (samplePMF D n) (samplePMF D n) hC hF,
    ← (swapEquiv σ).tsum_eq
      (fun p ↦ (samplePMF D n p.1).toReal * ((samplePMF D n p.2).toReal * F p.1 p.2))]
  congr 1; ext p
  have h_pmf : samplePMF D n (swapLeft σ p.1 p.2) * samplePMF D n (swapRight σ p.1 p.2) =
      samplePMF D n p.1 * samplePMF D n p.2 := by
    simp only [samplePMF_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [swapLeft, swapRight]; cases σ i <;> simp [mul_comm]
  have h_toReal : (samplePMF D n (swapLeft σ p.1 p.2)).toReal *
      (samplePMF D n (swapRight σ p.1 p.2)).toReal =
      (samplePMF D n p.1).toReal * (samplePMF D n p.2).toReal := by
    rw [← ENNReal.toReal_mul, h_pmf, ENNReal.toReal_mul]
  dsimp [swapEquiv]
  rw [← mul_assoc, ← mul_assoc, h_toReal]

/-- Per-coordinate exponential moment factor for ghost-sample symmetrization. -/
private def coordFactor {X : Type*} {n : ℕ} (S S' : Fin n → X × Bool)
    (p : (X → Bool) × (X → Bool)) (i : Fin n) (b : Bool) : ℝ :=
  if p.1 (if b then S' i else S i).1 = p.2 (if b then S' i else S i).1 then
    Real.exp (Real.log 2 *
      labelLoss (p.1 (if b then S i else S' i).1) (p.2 (if b then S i else S' i).1))
  else 0

private lemma coordFactor_nonneg {X : Type*} {n : ℕ} (S S' : Fin n → X × Bool)
    (p : (X → Bool) × (X → Bool)) (i : Fin n) (b : Bool) :
    0 ≤ coordFactor S S' p i b := by
  by_cases h : p.1 (if b then S' i else S i).1 = p.2 (if b then S' i else S i).1 <;>
    simp [coordFactor, h, (Real.exp_pos _).le]

private lemma sum_coordFactor_le_two {X : Type*} {n : ℕ} (S S' : Fin n → X × Bool)
    (p : (X → Bool) × (X → Bool)) (i : Fin n) :
    (∑ b : Bool, coordFactor S S' p i b) ≤ 2 := by
  rw [Fintype.sum_bool]
  dsimp [coordFactor]
  by_cases h1 : p.1 (S i).1 = p.2 (S i).1 <;>
    by_cases h2 : p.1 (S' i).1 = p.2 (S' i).1
  · simp [h1, h2, labelLoss_self]; norm_num
  · simp [h1, h2, labelLoss_eq_ite, Real.exp_log zero_lt_two]
  · simp [h1, h2, labelLoss_eq_ite, Real.exp_log zero_lt_two]
  · simp [h1, h2]

private lemma exp_zeroErrGhostTerm_sub_one_le_prod_coordFactor {X : Type*} {n : ℕ} (hn : 0 < n)
    (S S' : Fin n → X × Bool) (p : (X → Bool) × (X → Bool)) (σ : Fin n → Bool) :
    Real.exp ((n : ℝ) * Real.log 2 *
        zeroErrGhostTerm (swapLeft σ S S') (swapRight σ S S') p) - 1 ≤
      ∏ i : Fin n, coordFactor S S' p i (σ i) := by
  dsimp [zeroErrGhostTerm]
  split_ifs with hall
  · have hprod_eq : (∏ i : Fin n, coordFactor S S' p i (σ i)) =
        Real.exp ((n : ℝ) * Real.log 2 *
          sampleDisagree (swapRight σ S S') p.1 p.2) := by
      have hterm : ∀ i : Fin n, coordFactor S S' p i (σ i) =
          Real.exp (Real.log 2 *
            labelLoss (p.1 (swapRight σ S S' i).1) (p.2 (swapRight σ S S' i).1)) := fun i ↦ by
        have hi := hall i
        dsimp [coordFactor, swapLeft, swapRight] at hi ⊢
        simp [hi]
      rw [Finset.prod_congr rfl fun i _ ↦ hterm i, ← Real.exp_sum, sampleDisagree]
      congr 1
      have hcancel : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
      calc ∑ i : Fin n, Real.log 2 *
              labelLoss (p.1 (swapRight σ S S' i).1) (p.2 (swapRight σ S S' i).1)
        _ = Real.log 2 * ((n : ℝ) * (n : ℝ)⁻¹) *
            ∑ i : Fin n, labelLoss (p.1 (swapRight σ S S' i).1) (p.2 (swapRight σ S S' i).1) := by
            rw [hcancel, mul_one, ← Finset.mul_sum]
        _ = (n : ℝ) * Real.log 2 *
            ((n : ℝ)⁻¹ * ∑ i : Fin n,
              labelLoss (p.1 (swapRight σ S S' i).1) (p.2 (swapRight σ S S' i).1)) := by ring
    rw [hprod_eq]; linarith
  · rw [mul_zero, Real.exp_zero, sub_self]
    exact Finset.prod_nonneg fun i _ ↦ coordFactor_nonneg S S' p i (σ i)

private lemma prod_fin_le_pow {n : ℕ} {f : Fin n → ℝ} {C : ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hfC : ∀ i, f i ≤ C) : (∏ i : Fin n, f i) ≤ C ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact mul_le_mul (hfC 0) (ih (fun i ↦ hf0 i.succ) (fun i ↦ hfC i.succ))
      (Finset.prod_nonneg fun i _ ↦ hf0 i.succ) ((hf0 0).trans (hfC 0))

private lemma sum_exp_zeroErrGhostTerm_sub_one_le {X : Type*} {n : ℕ} (hn : 0 < n)
    (S S' : Fin n → X × Bool) (p : (X → Bool) × (X → Bool)) :
    (∑ σ : Fin n → Bool,
      (Real.exp ((n : ℝ) * Real.log 2 *
        zeroErrGhostTerm (swapLeft σ S S') (swapRight σ S S') p) - 1)) ≤ (2 : ℝ) ^ n := by
  refine (Finset.sum_le_sum fun σ _ ↦
    exp_zeroErrGhostTerm_sub_one_le_prod_coordFactor hn S S' p σ).trans ?_
  rw [← Fintype.prod_sum (fun i b ↦ coordFactor S S' p i b)]
  exact prod_fin_le_pow
    (fun i ↦ Finset.sum_nonneg fun b _ ↦ coordFactor_nonneg S S' p i b)
    (fun i ↦ sum_coordFactor_le_two S S' p i)

/-- Finite-index exponential moment union bound via Jensen's inequality. -/
private lemma exp_avg_le_one_add_card {α ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Finset α) (Z : ι → ℝ) (W : α → ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hW_nn : ∀ p ∈ P, ∀ σ, 0 ≤ W p σ) (hZ_le : ∀ σ, ∃ p ∈ P, Z σ ≤ W p σ)
    (hW_sum : ∀ p ∈ P, (∑ σ : ι, (Real.exp (t * W p σ) - 1)) ≤ (Fintype.card ι : ℝ)) :
    Real.exp (t * ((Fintype.card ι : ℝ)⁻¹ * ∑ σ : ι, Z σ)) ≤ 1 + (P.card : ℝ) := by
  let N : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let Zbar : ℝ := N⁻¹ * ∑ σ : ι, Z σ
  have hNZbar : N * Zbar = ∑ σ : ι, Z σ := by
    dsimp [Zbar]; rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
  have hjensen : Real.exp (t * Zbar) ≤ N⁻¹ * ∑ σ : ι, Real.exp (t * Z σ) := by
    have hpt : ∀ σ : ι, Real.exp (t * Zbar) * (t * (Z σ - Zbar) + 1) ≤ Real.exp (t * Z σ) :=
      fun σ ↦ by
        have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t * (Z σ - Zbar)))
          (Real.exp_pos (t * Zbar)).le
        have h3 : Real.exp (t * Zbar) * Real.exp (t * (Z σ - Zbar)) = Real.exp (t * Z σ) := by
          rw [← Real.exp_add]; congr 1; ring
        rwa [h3] at h2
    have hsum_lhs : N⁻¹ * (∑ σ : ι, Real.exp (t * Zbar) * (t * (Z σ - Zbar) + 1)) =
        Real.exp (t * Zbar) := by
      rw [← Finset.mul_sum]
      have hinner : (∑ x : ι, (t * (Z x - Zbar) + 1)) = N := by
        simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change t * (∑ x : ι, Z x) - t * (N * Zbar) + N * 1 = N
        rw [hNZbar]; ring
      rw [hinner, mul_comm (Real.exp (t * Zbar)), ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    rw [← hsum_lhs]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hpt σ)
      (inv_nonneg.mpr hN_pos.le)
  have h_exp_le_sum : ∀ σ : ι, Real.exp (t * Z σ) - 1 ≤ ∑ p ∈ P, (Real.exp (t * W p σ) - 1) :=
    fun σ ↦ by
      obtain ⟨p₀, hp₀, hle⟩ := hZ_le σ
      have hmono : Real.exp (t * Z σ) - 1 ≤ Real.exp (t * W p₀ σ) - 1 :=
        sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle ht)) 1
      refine hmono.trans (Finset.single_le_sum
        (f := fun p ↦ Real.exp (t * W p σ) - 1) (fun p hp ↦ ?_) hp₀)
      have hexp1 : 1 ≤ Real.exp (t * W p σ) := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (mul_nonneg ht (hW_nn p hp σ))
      linarith
  have h1 : N⁻¹ * (∑ σ : ι, Real.exp (t * Z σ)) =
      1 + N⁻¹ * ∑ σ : ι, (Real.exp (t * Z σ) - 1) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [mul_sub, inv_mul_cancel₀ hN_pos.ne']; ring
  have h2 : (∑ σ : ι, (Real.exp (t * Z σ) - 1)) ≤ (P.card : ℝ) * N := by
    refine (Finset.sum_le_sum fun σ _ ↦ h_exp_le_sum σ).trans ?_
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun p hp ↦ hW_sum p hp).trans_eq (by simp [N])
  have h3 : N⁻¹ * (∑ σ : ι, (Real.exp (t * Z σ) - 1)) ≤ (P.card : ℝ) := by
    refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
    rw [mul_comm (P.card : ℝ), ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  linarith

/-- Pointwise swap-average bound for `zeroErrGhostSup` on a fixed pair of samples $(S, S')$:
for `HasVCDimLe H d`, `H.Nonempty`, and $1 \le d \le n$,
$\frac{1}{2^n} \sum_{\sigma} \mathrm{zeroErrGhostSup}(\mathrm{swapLeft}\,\sigma\,S\,S',
\mathrm{swapRight}\,\sigma\,S\,S') \le \frac{13 d}{n} \log \frac{2 e n}{d}$. -/
private lemma avg_swap_zeroErrGhostSup_le {X : Type*} {n d : ℕ} {H : Set (X → Bool)}
    (hvc : HasVCDimLe H d) (hH : H.Nonempty) (hd : 1 ≤ d) (hdn : d ≤ n)
    (S S' : Fin n → X × Bool) :
    ((2 : ℝ) ^ n)⁻¹ * (∑ σ : Fin n → Bool,
        zeroErrGhostSup H (swapLeft σ S S') (swapRight σ S S')) ≤
      13 * (d : ℝ) / (n : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) := by
  classical
  have hn : 0 < n := lt_of_lt_of_le hd hdn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let U : Finset X := samplePoints S ∪ samplePoints S'
  have hU_card : U.card ≤ 2 * n := by
    rw [Nat.two_mul]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (card_samplePoints_le S) (card_samplePoints_le S'))
  obtain ⟨H_U, hrep_U, hH_U_card⟩ : ∃ H_U : Finset (X → Bool),
      IsRepSetOn H (U : Set X) H_U ∧
        (H_U.card : ℝ) ≤ (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
    refine ⟨repSetOn H U, isRepSetOn_repSetOn H U, ?_⟩
    have h1 := card_repSetOn_le_sum_choose hvc U (isRepSetOn_repSetOn H U)
    have h2 : (∑ i ∈ Finset.range (d + 1), U.card.choose i) ≤
        ∑ i ∈ Finset.range (d + 1), (2 * n).choose i :=
      Finset.sum_le_sum fun i _ ↦ Nat.choose_le_choose i hU_card
    have hcast : ((repSetOn H U).card : ℝ) ≤
        ∑ i ∈ Finset.range (d + 1), ((2 * n).choose i : ℝ) := by
      exact_mod_cast h1.trans h2
    refine hcast.trans ((ProbabilityTheory.sum_choose_le_exp_mul_div_pow hd
      (hdn.trans (Nat.le_mul_of_pos_left n zero_lt_two))).trans_eq ?_)
    push_cast; ring_nf
  have hH_U_ne : H_U.Nonempty := by
    obtain ⟨h₀, hh₀⟩ := hH; obtain ⟨h₀', hh₀', _⟩ := hrep_U.2.2 h₀ hh₀; exact ⟨h₀', hh₀'⟩
  have h_swap_mem_U : ∀ (σ : Fin n → Bool) (i : Fin n),
      (swapLeft σ S S' i).1 ∈ U ∧ (swapRight σ S S' i).1 ∈ U := fun σ i ↦ by
    have hS : (S i).1 ∈ U := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hS' : (S' i).1 ∈ U := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    dsimp [swapLeft, swapRight]; cases σ i <;> simp [hS, hS']
  have h_sup_attained : ∀ σ : Fin n → Bool, ∃ p₀ ∈ H_U ×ˢ H_U,
      zeroErrGhostSup H (swapLeft σ S S') (swapRight σ S S') ≤
        zeroErrGhostTerm (swapLeft σ S S') (swapRight σ S S') p₀ := fun σ ↦ by
    obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image (H_U ×ˢ H_U)
      (fun p ↦ zeroErrGhostTerm (swapLeft σ S S') (swapRight σ S S') p)
      (hH_U_ne.product hH_U_ne)
    refine ⟨p₀, hp₀, csSup_le ((hH.prod hH).image _) ?_⟩
    rintro _ ⟨⟨h₁, h₂⟩, ⟨hh₁, hh₂⟩, rfl⟩
    obtain ⟨h₁', hh₁'_mem, hagree₁⟩ := hrep_U.2.2 h₁ hh₁
    obtain ⟨h₂', hh₂'_mem, hagree₂⟩ := hrep_U.2.2 h₂ hh₂
    have heq : zeroErrGhostTerm (swapLeft σ S S') (swapRight σ S S') (h₁, h₂) =
        zeroErrGhostTerm (swapLeft σ S S') (swapRight σ S S') (h₁', h₂') := by
      have hL : ∀ i : Fin n,
          (h₁ (swapLeft σ S S' i).1 = h₂ (swapLeft σ S S' i).1) ↔
            (h₁' (swapLeft σ S S' i).1 = h₂' (swapLeft σ S S' i).1) := fun i ↦ by
        rw [hagree₁ _ (h_swap_mem_U σ i).1, hagree₂ _ (h_swap_mem_U σ i).1]
      have hR : ∀ i : Fin n,
          labelLoss (h₁ (swapRight σ S S' i).1) (h₂ (swapRight σ S S' i).1) =
            labelLoss (h₁' (swapRight σ S S' i).1) (h₂' (swapRight σ S S' i).1) := fun i ↦ by
        rw [hagree₁ _ (h_swap_mem_U σ i).2, hagree₂ _ (h_swap_mem_U σ i).2]
      dsimp [zeroErrGhostTerm, sampleDisagree]; simp only [hL, hR]
    rw [heq]; exact hmax (h₁', h₂') (Finset.mem_product.mpr ⟨hh₁'_mem, hh₂'_mem⟩)
  have hlog2_ge : 1 / 2 ≤ Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-1 / 2)) (Real.exp_pos (1 / 2)).le
    rw [← Real.exp_add, show (1 / 2 : ℝ) + -1 / 2 = 0 by ring, Real.exp_zero] at hmul
    exact Real.exp_le_exp.mp (by rw [Real.exp_log zero_lt_two]; linarith)
  have ht_pos : 0 < (n : ℝ) * Real.log 2 := mul_pos hn_pos (by linarith)
  have hcard_ι : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by simp
  have h_avg_exp_le :
      Real.exp ((n : ℝ) * Real.log 2 *
        (((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
          zeroErrGhostSup H (swapLeft σ S S') (swapRight σ S S'))) ≤
        1 + ((H_U ×ˢ H_U).card : ℝ) := by
    rw [← hcard_ι]
    exact exp_avg_le_one_add_card (H_U ×ˢ H_U)
      (fun σ ↦ zeroErrGhostSup H (swapLeft σ S S') (swapRight σ S S'))
      (fun p σ ↦ zeroErrGhostTerm (swapLeft σ S S') (swapRight σ S S') p) ht_pos.le
      (fun p _ σ ↦ zeroErrGhostTerm_nonneg _ _ p) h_sup_attained
      (fun p _ ↦ by rw [hcard_ι]; exact sum_exp_zeroErrGhostTerm_sub_one_le hn S S' p)
  let B : ℝ := 2 * Real.exp 1 * (n : ℝ) / (d : ℝ)
  have h_nd_ge_one : 1 ≤ (n : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr (by exact_mod_cast hdn)
  have hexp1_ge_two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hB_ge_four : 4 ≤ B := by
    have : B = 2 * Real.exp 1 * ((n : ℝ) / (d : ℝ)) := by dsimp [B]; ring
    rw [this]; nlinarith
  have hB_pos : 0 < B := by linarith
  have hBd_ge_four : 4 ≤ B ^ d := by
    have h1 : B ^ 1 ≤ B ^ d := pow_le_pow_right₀ (by linarith) hd
    rw [pow_one] at h1; exact hB_ge_four.trans h1
  have hP_bound : 1 + ((H_U ×ˢ H_U).card : ℝ) ≤ (B ^ d) ^ 3 := by
    rw [Finset.card_product, Nat.cast_mul, ← sq]
    have hsq : (H_U.card : ℝ) ^ 2 ≤ (B ^ d) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hH_U_card 2
    nlinarith
  have h_exp_3d : (B ^ d) ^ 3 = Real.exp (3 * (d : ℝ) * Real.log B) := by
    calc (B ^ d) ^ 3
      _ = ((Real.exp (Real.log B)) ^ d) ^ (3 : ℕ) := by rw [Real.exp_log hB_pos]
      _ = Real.exp (3 * (d : ℝ) * Real.log B) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h_t_Zbar : (n : ℝ) * Real.log 2 *
      (((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
        zeroErrGhostSup H (swapLeft σ S S') (swapRight σ S S')) ≤
      3 * (d : ℝ) * Real.log B :=
    Real.exp_le_exp.mp ((h_avg_exp_le.trans hP_bound).trans_eq h_exp_3d)
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have h_13 : 3 * (d : ℝ) * Real.log B ≤
      ((n : ℝ) * Real.log 2) * (13 * (d : ℝ) / (n : ℝ) * Real.log B) := by
    have h_rhs : ((n : ℝ) * Real.log 2) * (13 * (d : ℝ) / (n : ℝ) * Real.log B) =
        (13 * Real.log 2) * (d : ℝ) * Real.log B := by
      have := hn_pos.ne'; field_simp
    rw [h_rhs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hd_pos.le) hlogB_nn
  exact le_of_mul_le_mul_left (h_t_Zbar.trans h_13) ht_pos

/-- **VC cover-radius bound under `HasVCDimLe` for arbitrary sample representative sets**: for any
nonempty concept class $\mathcal{H}$ with `HasVCDimLe H d`, $1 \le d \le n$, distribution
$\mathcal{D}$, and choice of representative sets $\mathcal{H}_S$,
$\mathbb{E}_{S \sim \mathcal{D}^n}[\mathcal{E}_{\mathcal{D}}(\mathcal{H}_S)] \le
\frac{13 d}{n} \log \frac{2 e n}{d}$. -/
theorem pmfExpect_coverRadius_le_of_hasVCDimLe {X : Type*} {H : Set (X → Bool)}
    {d n : ℕ} (hvc : HasVCDimLe H d) (hH : H.Nonempty) (hd : 1 ≤ d) (hdn : d ≤ n)
    (D : PMF (X × Bool)) {H_S : (Fin n → X × Bool) → Finset (X → Bool)}
    (hrep : ∀ S, IsRepSetOn H (samplePoints S : Set X) (H_S S)) :
    pmfExpect (samplePMF D n)
      (fun S ↦ coverRadius H (H_S S : Set (X → Bool)) D) ≤
      13 * (d : ℝ) / (n : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) := by
  have hn : 0 < n := lt_of_lt_of_le hd hdn
  have h1 : pmfExpect (samplePMF D n)
      (fun S ↦ coverRadius H (H_S S : Set (X → Bool)) D) ≤
      pmfExpect (samplePMF D n) (fun S ↦
        pmfExpect (samplePMF D n) (fun S' ↦ zeroErrGhostSup H S S')) :=
    pmfExpect_mono_of_nonneg_le
      (fun S ↦ coverRadius_nonneg H _ D)
      (fun S ↦ pmfExpect_le_of_le_const (fun S' ↦ zeroErrGhostSup_nonneg H S S')
        (fun S' ↦ zeroErrGhostSup_le_one H S S'))
      (fun S ↦ coverRadius_le_pmfExpect_zeroErrGhostSup hH hn D S (hrep S))
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
  have h_swap_id : pmfExpect (samplePMF D n) (fun S ↦
      pmfExpect (samplePMF D n) (fun S' ↦ zeroErrGhostSup H S S')) =
      pmfExpect (samplePMF D n) (fun S ↦
        pmfExpect (samplePMF D n) (fun S' ↦
          ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
            zeroErrGhostSup H (swapLeft σ S S') (swapRight σ S S'))) := by
    have h_inner : ∀ S : Fin n → X × Bool,
        pmfExpect (samplePMF D n) (fun S' ↦
          ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
            zeroErrGhostSup H (swapLeft σ S S') (swapRight σ S S')) =
          ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
            pmfExpect (samplePMF D n) (fun S' ↦
              zeroErrGhostSup H (swapLeft σ S S') (swapRight σ S S')) := fun S ↦ by
      rw [pmfExpect_const_mul,
        pmfExpect_finset_sum (samplePMF D n) Finset.univ zero_le_one (fun σ _ S' ↦ by
          rw [abs_of_nonneg (zeroErrGhostSup_nonneg H _ _)]
          exact zeroErrGhostSup_le_one H _ _)]
    simp_rw [h_inner]
    rw [pmfExpect_const_mul,
      pmfExpect_finset_sum (samplePMF D n) Finset.univ zero_le_one (fun σ _ S ↦ by
        rw [abs_of_nonneg (pmfExpect_nonneg fun S' ↦ zeroErrGhostSup_nonneg H _ _)]
        exact pmfExpect_le_of_le_const (fun S' ↦ zeroErrGhostSup_nonneg H _ _)
          (fun S' ↦ zeroErrGhostSup_le_one H _ _))]
    have h_each : ∀ σ : Fin n → Bool,
        pmfExpect (samplePMF D n) (fun S ↦
          pmfExpect (samplePMF D n) (fun S' ↦
            zeroErrGhostSup H (swapLeft σ S S') (swapRight σ S S'))) =
          pmfExpect (samplePMF D n) (fun S ↦
            pmfExpect (samplePMF D n) (fun S' ↦ zeroErrGhostSup H S S')) := fun σ ↦
      pmfExpect_swap_samplePMF D σ zero_le_one (fun S S' ↦ by
        rw [abs_of_nonneg (zeroErrGhostSup_nonneg H S S')]
        exact zeroErrGhostSup_le_one H S S')
    simp only [h_each, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_assoc, inv_mul_cancel₀ h2pow_pos.ne', one_mul]
  rw [h_swap_id] at h1
  refine h1.trans ?_
  have h_avg_nn : ∀ S S' : Fin n → X × Bool,
      0 ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
        zeroErrGhostSup H (swapLeft σ S S') (swapRight σ S S') := fun S S' ↦
    mul_nonneg (inv_nonneg.mpr h2pow_pos.le)
      (Finset.sum_nonneg fun σ _ ↦ zeroErrGhostSup_nonneg H _ _)
  refine pmfExpect_le_of_le_const
    (fun S ↦ pmfExpect_nonneg (h_avg_nn S))
    (fun S ↦ pmfExpect_le_of_le_const (h_avg_nn S)
      (fun S' ↦ avg_swap_zeroErrGhostSup_le hvc hH hd hdn S S'))

/-- **Expected cover-radius bound for arbitrary sample representative sets of VC classes**: for any
concept class $\mathcal{H}$ of VC dimension $d$ with $1 \le d \le n$, distribution $\mathcal{D}$,
and choice of sample representative sets $\mathcal{H}_S$,
$\mathbb{E}_{S \sim \mathcal{D}^n}[\mathcal{E}_{\mathcal{D}}(\mathcal{H}_S)] \le
\frac{13 d}{n} \log \frac{2 e n}{d}$. -/
theorem pmfExpect_coverRadius_le_of_isRepSetOn {X : Type*} {H : Set (X → Bool)} {d n : ℕ}
    (hvc : HasVCDim H d) (hd : 1 ≤ d) (hdn : d ≤ n) (D : PMF (X × Bool))
    {H_S : (Fin n → X × Bool) → Finset (X → Bool)}
    (hrep : ∀ S, IsRepSetOn H (samplePoints S : Set X) (H_S S)) :
    pmfExpect (samplePMF D n)
      (fun S ↦ coverRadius H (H_S S : Set (X → Bool)) D) ≤
      13 * (d : ℝ) / (n : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) :=
  pmfExpect_coverRadius_le_of_hasVCDimLe hvc.hasVCDimLe hvc.nonempty hd hdn D hrep

/-- **Expected cover-radius bound for canonical VC sample representative sets**: for any concept
class $\mathcal{H}$ of VC dimension $d$ with $1 \le d \le n$ and any distribution $\mathcal{D}$,
$\mathbb{E}_{S \sim \mathcal{D}^n}[\mathcal{E}_{\mathcal{D}}(\mathcal{H}_S)] \le
\frac{13 d}{n} \log \frac{2 e n}{d}$. -/
theorem pmfExpect_coverRadius_sampleRepSet_le {X : Type*} {H : Set (X → Bool)} {d n : ℕ}
    (hvc : HasVCDim H d) (hd : 1 ≤ d) (hdn : d ≤ n) (D : PMF (X × Bool)) :
    pmfExpect (samplePMF D n)
      (fun S ↦ coverRadius H (sampleRepSet H S : Set (X → Bool)) D) ≤
      13 * (d : ℝ) / (n : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) :=
  pmfExpect_coverRadius_le_of_isRepSetOn hvc hd hdn D (fun S ↦ isRepSetOn_sampleRepSet H S)

end Papers.arxiv_2506_03075
