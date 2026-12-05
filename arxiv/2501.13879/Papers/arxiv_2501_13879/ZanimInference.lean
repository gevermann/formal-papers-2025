module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André F. B. Menezes, Andrew C. Parnell,
   Keefe Murphy, "Finite mixture representations of zero-and-$N$-inflated distributions for
   count-compositional data", arXiv:2501.13879 (v2), https://arxiv.org/abs/2501.13879, DOI:
   https://doi.org/10.1016/j.jmva.2025.105492. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Beta.Basic
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Papers.arxiv_2501_13879.Defs

/-!
# Bernoulli-Gamma Data Augmentation and Conjugate Bayesian Inference for $\mathrm{ZANIM}$

This module formalizes the Bernoulli-Gamma data-augmentation scheme and conjugate Gibbs
full conditional distributions for the zero-and-$N$-inflated multinomial ($\mathrm{ZANIM}$)
model from `arXiv:2501.13879v2`, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13879.zanimAugmentedJointFourGroup`,
  `Papers.arxiv_2501_13879.zanimAugmentedJointFactored`, and
  `Papers.arxiv_2501_13879.activeSubset_multinomial_gamma_cancel` — four-group and factored
  joint densities $p(\mathbf{y}, \phi, \mathbf{z})$, equality
  `zanimAugmentedJointFourGroup_eq_factored`, and marginalization
  `sum_zanimAugmentedJointFactored_eq`.
* `Papers.arxiv_2501_13879.activeCountStat`, `Papers.arxiv_2501_13879.weightedCountStat`,
  and `Papers.arxiv_2501_13879.weightedPhiStat` — sufficient statistics $(t_j, r_j, s_j)$ and
  sample factorization `zanimSampleLikelihood_eq_prod_stats`.
* `Papers.arxiv_2501_13879.normalizedDensityMeasure_betaMeasure_pow_mul_one_sub_pow`,
  `Papers.arxiv_2501_13879.normalizedDensityMeasure_gammaMeasure_pow_mul_exp_neg`,
  `Papers.arxiv_2501_13879.zanimLatentZProb`,
  `Papers.arxiv_2501_13879.normalizedDensityMeasure_zanimLatentZ_eq_ite`, and
  `Papers.arxiv_2501_13879.normalizedDensityMeasure_Ioi_rpow_mul_exp_neg` — full conditionals
  for $\zeta_j$, $\lambda_j$, $z_{ij}$, and $\phi_i$ via `normalizedDensityMeasure`.

## Source correspondence

* Sample likelihood and $(t_j, r_j, s_j)$: Section 4.1 (`00__main_arXiv.tex` L768–786).
* Posteriors for $\zeta_j$ and $\lambda_j$: `\label{eq:posterior_zeta}` and
  `\label{eq:posterior_lambda}` (`00__main_arXiv.tex` L788–794).
* Full conditional of $z_{ij}$: `\label{eq:bernoulli_augmented}` (`00__main_arXiv.tex`
  L795–800, L1498–1509).
* Single-observation derivation and marginalization: `\label{app:bernoulli_gamma_da}` and
  `\label{eq:augmented_likelihood_zanim_phi_z_y}` (`00__main_arXiv.tex` L1412–1517).
* Full conditional of $\phi_i$: `\label{alg:bernoulli_gamma_data_augmentation}`
  (`00__main_arXiv.tex` L1522–1540).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13879

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal unitInterval

/-! ### Single-observation Bernoulli-Gamma augmented likelihood -/

/-- Four-group expansion of the single-observation Bernoulli-Gamma augmented joint density
$p(\mathbf{y}, \phi, \mathbf{z})$ over the four mixture-component regimes. -/
def zanimAugmentedJointFourGroup {d : ℕ} (N : ℕ) (lam ζ : Fin d → ℝ) (y : Fin d → ℕ)
    (φ : ℝ) (z : Fin d → Bool) : ℝ :=
  let c' : ℝ := (Nat.multinomial Finset.univ y : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma N
  c' * (∏ j : Fin d, if z j then (1 - ζ j) * (lam j) ^ (y j) * Real.exp (-(φ * lam j)) else 0) +
    c' * (∏ j : Fin d, if y j = 0 ∧ z j = false then ζ j else 0) +
    c' * (∑ j : Fin d, (∏ k ∈ Finset.univ.erase j, if y k = 0 ∧ z k = false then ζ k else 0) *
      (if z j then (1 - ζ j) * (lam j) ^ (y j) * Real.exp (-(φ * lam j)) else 0)) +
    c' * (∑ K ∈ zeroInflationSubsets d,
      (∏ k ∈ K, if y k = 0 ∧ z k = false then ζ k else 0) *
        (∏ j ∈ Kᶜ, if z j then (1 - ζ j) * (lam j) ^ (y j) * Real.exp (-(φ * lam j)) else 0))

/-- Definitional unfolding of `zanimAugmentedJointFourGroup`. -/
theorem zanimAugmentedJointFourGroup_def {d : ℕ} (N : ℕ) (lam ζ : Fin d → ℝ) (y : Fin d → ℕ)
    (φ : ℝ) (z : Fin d → Bool) :
    zanimAugmentedJointFourGroup N lam ζ y φ z =
      let c' : ℝ := (Nat.multinomial Finset.univ y : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma N
      c' * (∏ j : Fin d,
          if z j then (1 - ζ j) * (lam j) ^ (y j) * Real.exp (-(φ * lam j)) else 0) +
        c' * (∏ j : Fin d, if y j = 0 ∧ z j = false then ζ j else 0) +
        c' * (∑ j : Fin d,
          (∏ k ∈ Finset.univ.erase j, if y k = 0 ∧ z k = false then ζ k else 0) *
            (if z j then (1 - ζ j) * (lam j) ^ (y j) * Real.exp (-(φ * lam j)) else 0)) +
        c' * (∑ K ∈ zeroInflationSubsets d,
          (∏ k ∈ K, if y k = 0 ∧ z k = false then ζ k else 0) *
            (∏ j ∈ Kᶜ, if z j then
              (1 - ζ j) * (lam j) ^ (y j) * Real.exp (-(φ * lam j)) else 0)) := (rfl)

/-- Category-factored single-observation augmented density $p(\mathbf{y}, \phi, \mathbf{z})$. -/
def zanimAugmentedJointFactored {d : ℕ} (N : ℕ) (lam ζ : Fin d → ℝ) (y : Fin d → ℕ)
    (φ : ℝ) (z : Fin d → Bool) : ℝ :=
  ((Nat.multinomial Finset.univ y : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma N) *
    ∏ j : Fin d,
      if y j = 0 then (if z j then (1 - ζ j) * Real.exp (-(φ * lam j)) else ζ j)
      else (if z j then (1 - ζ j) * (lam j) ^ (y j) * Real.exp (-(φ * lam j)) else 0)

/-- Definitional unfolding of `zanimAugmentedJointFactored`. -/
theorem zanimAugmentedJointFactored_def {d : ℕ} (N : ℕ) (lam ζ : Fin d → ℝ) (y : Fin d → ℕ)
    (φ : ℝ) (z : Fin d → Bool) :
    zanimAugmentedJointFactored N lam ζ y φ z =
      ((Nat.multinomial Finset.univ y : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma N) *
        ∏ j : Fin d,
          if y j = 0 then (if z j then (1 - ζ j) * Real.exp (-(φ * lam j)) else ζ j)
          else (if z j then (1 - ζ j) * (lam j) ^ (y j) * Real.exp (-(φ * lam j)) else 0) :=
  (rfl)

/-- Equivalence of `zanimAugmentedJointFactored` with the indicator-exponent product
$\prod_{j=1}^d [(1 - z_j)\zeta_j + z_j(1 - \zeta_j)e^{-\phi\lambda_j}]^{\mathbf{1}_0(y_j)}
[z_j(1 - \zeta_j)\lambda_j^{y_j}e^{-\phi\lambda_j}]^{1 - \mathbf{1}_0(y_j)}$. -/
theorem zanimAugmentedJointFactored_eq_indicator_pow {d : ℕ} (N : ℕ) (lam ζ : Fin d → ℝ)
    (y : Fin d → ℕ) (φ : ℝ) (z : Fin d → Bool) :
    zanimAugmentedJointFactored N lam ζ y φ z =
      ((Nat.multinomial Finset.univ y : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma N) *
        ∏ j : Fin d,
          (((1 - if z j then (1 : ℝ) else 0) * ζ j +
              (if z j then (1 : ℝ) else 0) * (1 - ζ j) * Real.exp (-(φ * lam j))) ^
              (if y j = 0 then 1 else 0) *
            ((if z j then (1 : ℝ) else 0) * (1 - ζ j) * (lam j) ^ (y j) *
              Real.exp (-(φ * lam j))) ^ (1 - if y j = 0 then 1 else 0)) := by
  rw [zanimAugmentedJointFactored_def]; congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by by_cases hy : y j = 0 <;> cases z j <;> simp [hy]

/-- Cancellation of the active-subset rate sum $(\sum_{\ell \notin \mathcal{K}} \lambda_\ell)^N$
against the reduced multinomial probabilities $(\lambda_j / \sum_{\ell \notin \mathcal{K}}
\lambda_\ell)^{y_j}$ when $\sum_{j=1}^d y_j = N$ and $y_k = 0$ for all $k \in \mathcal{K}$. -/
theorem activeSubset_multinomial_gamma_cancel {d : ℕ} {N : ℕ} (lam ζ : Fin d → ℝ)
    {y : Fin d → ℕ} (hy : ∑ j, y j = N) (φ : ℝ) (K : Finset (Fin d))
    (hyK : ∀ k ∈ K, y k = 0) (hsum : ∑ l ∈ Kᶜ, lam l ≠ 0) :
    (∏ j ∈ Kᶜ, (lam j / ∑ l ∈ Kᶜ, lam l) ^ (y j)) *
        Real.exp (-(φ * ∑ j ∈ Kᶜ, lam j)) * (∑ l ∈ Kᶜ, lam l) ^ N *
        (∏ k ∈ K, ζ k) * (∏ j ∈ Kᶜ, (1 - ζ j)) =
      (∏ k ∈ K, ζ k) *
        (∏ j ∈ Kᶜ, (1 - ζ j) * (lam j) ^ (y j) * Real.exp (-(φ * lam j))) := by
  have hy_compl : ∑ j ∈ Kᶜ, y j = N := by
    have hsplit := Finset.sum_add_sum_compl K y
    rwa [Finset.sum_eq_zero hyK, zero_add, hy] at hsplit
  have hdiv : (∏ j ∈ Kᶜ, (lam j / ∑ l ∈ Kᶜ, lam l) ^ (y j)) * (∑ l ∈ Kᶜ, lam l) ^ N =
      ∏ j ∈ Kᶜ, (lam j) ^ (y j) := by
    rw [Finset.prod_congr rfl (fun j _ ↦ div_pow (lam j) (∑ l ∈ Kᶜ, lam l) (y j)),
      Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hy_compl,
      div_mul_cancel₀ _ (pow_ne_zero N hsum)]
  have hexp : Real.exp (-(φ * ∑ j ∈ Kᶜ, lam j)) = ∏ j ∈ Kᶜ, Real.exp (-(φ * lam j)) := by
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  simp only [Finset.prod_mul_distrib, ← hdiv, ← hexp]; ring

private lemma sum_subsets_fourGroup_eq {d : ℕ} (hd : 2 ≤ d) (F : Finset (Fin d) → ℝ) :
    (∑ S : Finset (Fin d), F S) =
      F ∅ + F Finset.univ + (∑ j : Fin d, F ({j} : Finset (Fin d))ᶜ) +
        (∑ K ∈ zeroInflationSubsets d, F K) := by
  let S₁ : Finset (Finset (Fin d)) := Finset.univ.image fun j : Fin d ↦ ({j} : Finset (Fin d))ᶜ
  have hpart : (Finset.univ : Finset (Finset (Fin d))) =
      insert ∅ (insert Finset.univ (S₁ ∪ zeroInflationSubsets d)) := by
    ext K
    simp only [S₁, Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      mem_zeroInflationSubsets_iff, true_and, true_iff]
    by_cases h0 : K.card = 0
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    by_cases hfull : K.card = d
    · exact Or.inr (Or.inl
        (Finset.eq_of_subset_of_card_le (Finset.subset_univ K) (by simp [hfull])))
    by_cases hm1 : K.card + 1 = d
    · have hadd := Finset.card_add_card_compl K; rw [Fintype.card_fin] at hadd
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show Kᶜ.card = 1 by omega)
      exact Or.inr (Or.inr (Or.inl ⟨j, by rw [← hj, compl_compl]⟩))
    · have hle : K.card ≤ d := by simpa [Fintype.card_fin] using K.card_le_univ
      exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  have hemp : (∅ : Finset (Fin d)) ∉ insert Finset.univ (S₁ ∪ zeroInflationSubsets d) := by
    simp only [S₁, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, mem_zeroInflationSubsets_iff, Finset.card_empty]
    rintro (h | ⟨j, h⟩ | ⟨h1, _⟩)
    · have hc := congrArg Finset.card h; simp at hc; omega
    · have hadd := Finset.card_add_card_compl ({j} : Finset (Fin d))
      rw [Finset.card_singleton, Fintype.card_fin, h, Finset.card_empty] at hadd; omega
    · omega
  have huniv : (Finset.univ : Finset (Fin d)) ∉ S₁ ∪ zeroInflationSubsets d := by
    simp only [S₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      mem_zeroInflationSubsets_iff, Finset.card_univ, Fintype.card_fin]
    rintro (⟨j, h⟩ | ⟨_, h2⟩)
    · have hadd := Finset.card_add_card_compl ({j} : Finset (Fin d))
      rw [h, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hadd; omega
    · omega
  have hdisj : Disjoint S₁ (zeroInflationSubsets d) := by
    rw [Finset.disjoint_left]; rintro K h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
    rcases mem_zeroInflationSubsets_iff.mp h2 with ⟨_, hcard⟩
    have hadd := Finset.card_add_card_compl ({j} : Finset (Fin d))
    rw [Finset.card_singleton, Fintype.card_fin] at hadd; omega
  have hinj : Function.Injective (fun j : Fin d ↦ ({j} : Finset (Fin d))ᶜ) := fun _ _ hij ↦
    Finset.singleton_injective (by simpa using compl_inj_iff.mp hij)
  change ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))), F S = _
  rw [hpart, Finset.sum_insert hemp, Finset.sum_insert huniv, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ hab ↦ hinj hab)]; ring

/-- For $d \ge 2$, the four-group expansion `zanimAugmentedJointFourGroup` equals the
category-factored density `zanimAugmentedJointFactored`. -/
theorem zanimAugmentedJointFourGroup_eq_factored {d : ℕ} (hd : 2 ≤ d) (N : ℕ)
    (lam ζ : Fin d → ℝ) (y : Fin d → ℕ) (φ : ℝ) (z : Fin d → Bool) :
    zanimAugmentedJointFourGroup N lam ζ y φ z =
      zanimAugmentedJointFactored N lam ζ y φ z := by
  rw [zanimAugmentedJointFourGroup_def, zanimAugmentedJointFactored_def]
  let A : Fin d → ℝ := fun k ↦ if y k = 0 ∧ z k = false then ζ k else 0
  let B : Fin d → ℝ := fun j ↦
    if z j then (1 - ζ j) * (lam j) ^ (y j) * Real.exp (-(φ * lam j)) else 0
  have hAB : ∀ j : Fin d, A j + B j =
      if y j = 0 then (if z j then (1 - ζ j) * Real.exp (-(φ * lam j)) else ζ j)
      else (if z j then (1 - ζ j) * (lam j) ^ (y j) * Real.exp (-(φ * lam j)) else 0) := by
    intro j; dsimp only [A, B]; by_cases hy : y j = 0 <;> cases z j <;> simp [hy]
  have hprod : ∏ j : Fin d, (A j + B j) =
      ∑ S : Finset (Fin d), (∏ k ∈ S, A k) * (∏ j ∈ Sᶜ, B j) := by
    simpa [Finset.compl_eq_univ_sdiff] using Fintype.prod_add A B
  rw [Finset.prod_congr rfl (fun j _ ↦ (hAB j).symm), hprod, sum_subsets_fourGroup_eq hd]
  have hsingle : ∀ j : Fin d,
      (∏ k ∈ ({j} : Finset (Fin d))ᶜ, A k) * (∏ m ∈ (({j} : Finset (Fin d))ᶜ)ᶜ, B m) =
        (∏ k ∈ Finset.univ.erase j, A k) * B j := fun j ↦ by
    have he : ({j} : Finset (Fin d))ᶜ = Finset.univ.erase j := by
      ext k; simp [Finset.mem_erase, eq_comm]
    rw [compl_compl, Finset.prod_singleton, he]
  simp only [Finset.prod_empty, Finset.compl_empty, one_mul, Finset.compl_univ, mul_one,
    hsingle]; ring

/-- Marginalizing `zanimAugmentedJointFactored` over $\mathbf{z} \in \{0, 1\}^d$ when
$\sum_{j=1}^d y_j = N$ recovers the $\phi$-augmented $\mathrm{ZANIM}$ joint density
$\frac{N!\,\phi^{N-1}}{\Gamma(N)} \prod_{j=1}^d [\zeta_j \mathbf{1}_0(y_j) +
(1 - \zeta_j) \lambda_j^{y_j} e^{-\phi\lambda_j} / y_j!]$. -/
theorem sum_zanimAugmentedJointFactored_eq {d : ℕ} {N : ℕ} (lam ζ : Fin d → ℝ)
    {y : Fin d → ℕ} (hy : ∑ j, y j = N) (φ : ℝ) :
    ∑ z : Fin d → Bool, zanimAugmentedJointFactored N lam ζ y φ z =
      ((N.factorial : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma N) *
        ∏ j : Fin d,
          ((if y j = 0 then ζ j else 0) +
            (1 - ζ j) * (lam j) ^ (y j) * Real.exp (-(φ * lam j)) / ((y j).factorial : ℝ)) := by
  simp only [zanimAugmentedJointFactored_def, ← Finset.mul_sum]
  let g : Fin d → Bool → ℝ := fun j b ↦
    if y j = 0 then (if b then (1 - ζ j) * Real.exp (-(φ * lam j)) else ζ j)
    else (if b then (1 - ζ j) * (lam j) ^ (y j) * Real.exp (-(φ * lam j)) else 0)
  have hsum_prod : (∑ z : Fin d → Bool, ∏ j : Fin d, g j (z j)) =
      ∏ j : Fin d, ∑ b : Bool, g j b := by simpa using (Fintype.prod_sum g).symm
  change ((Nat.multinomial Finset.univ y : ℝ) * φ ^ ((N : ℝ) - 1) / Real.Gamma N) *
      (∑ z : Fin d → Bool, ∏ j : Fin d, g j (z j)) = _
  rw [hsum_prod]
  have hbool : ∀ j : Fin d, (∑ b : Bool, g j b) =
      ((y j).factorial : ℝ) *
        ((if y j = 0 then ζ j else 0) +
          (1 - ζ j) * (lam j) ^ (y j) * Real.exp (-(φ * lam j)) / ((y j).factorial : ℝ)) := by
    intro j
    have hfac : ((y j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (y j))
    rw [Fintype.sum_bool]
    by_cases hy0 : y j = 0
    · simp [g, hy0]; ring
    · simp [g, hy0, mul_div_cancel₀ _ hfac]
  rw [Finset.prod_congr rfl (fun j _ ↦ hbool j), Finset.prod_mul_distrib]
  have hmult : (∏ j : Fin d, ((y j).factorial : ℝ)) * (Nat.multinomial Finset.univ y : ℝ) =
      (N.factorial : ℝ) := by
    have hnat := Nat.multinomial_spec Finset.univ y; rw [hy] at hnat; exact_mod_cast hnat
  rw [← hmult]; ring

/-! ### Sample augmented likelihood factorization and sufficient statistics -/

/-- Sufficient statistic $t_j = \sum_{i=1}^n z_{ij}$ counting observations in which category $j$
is in the active sampling state. -/
def activeCountStat {n d : ℕ} (z : Fin n → Fin d → Bool) (j : Fin d) : ℕ :=
  ∑ i : Fin n, if z i j then 1 else 0

/-- Definitional unfolding of `activeCountStat`. -/
theorem activeCountStat_def {n d : ℕ} (z : Fin n → Fin d → Bool) (j : Fin d) :
    activeCountStat z j = ∑ i : Fin n, if z i j then 1 else 0 := (rfl)

private lemma activeCountStat_eq_card_filter {n d : ℕ} (z : Fin n → Fin d → Bool) (j : Fin d) :
    activeCountStat z j = (Finset.univ.filter fun i : Fin n ↦ z i j = true).card := by
  rw [activeCountStat_def, Finset.card_filter]

/-- The active-category count $t_j$ never exceeds the sample size $n$. -/
theorem activeCountStat_le {n d : ℕ} (z : Fin n → Fin d → Bool) (j : Fin d) :
    activeCountStat z j ≤ n := by
  rw [activeCountStat_eq_card_filter]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Sufficient statistic $r_j = \sum_{i=1}^n y_{ij} z_{ij}$ summing observed counts across
active observations in category $j$. -/
def weightedCountStat {n d : ℕ} (y : Fin n → Fin d → ℕ) (z : Fin n → Fin d → Bool) (j : Fin d) :
    ℕ :=
  ∑ i : Fin n, if z i j then y i j else 0

/-- Definitional unfolding of `weightedCountStat`. -/
theorem weightedCountStat_def {n d : ℕ} (y : Fin n → Fin d → ℕ) (z : Fin n → Fin d → Bool)
    (j : Fin d) :
    weightedCountStat y z j = ∑ i : Fin n, if z i j then y i j else 0 := (rfl)

/-- Under structural-zero compatibility ($y_{ij} \neq 0 \Rightarrow z_{ij} = \mathrm{true}$),
$r_j$ equals the total category count $\sum_{i=1}^n y_{ij}$. -/
theorem weightedCountStat_eq_sum_of_compatible {n d : ℕ} (y : Fin n → Fin d → ℕ)
    (z : Fin n → Fin d → Bool) (hcompat : ∀ i j, y i j ≠ 0 → z i j = true) (j : Fin d) :
    weightedCountStat y z j = ∑ i : Fin n, y i j := by
  rw [weightedCountStat_def]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hy : y i j = 0 <;> simp [hy, hcompat i j]

/-- Sufficient statistic $s_j = \sum_{i=1}^n \phi_i z_{ij}$ summing latent scaling variables
across active observations in category $j$. -/
def weightedPhiStat {n d : ℕ} (φ : Fin n → ℝ) (z : Fin n → Fin d → Bool) (j : Fin d) : ℝ :=
  ∑ i : Fin n, if z i j then φ i else 0

/-- Definitional unfolding of `weightedPhiStat`. -/
theorem weightedPhiStat_def {n d : ℕ} (φ : Fin n → ℝ) (z : Fin n → Fin d → Bool) (j : Fin d) :
    weightedPhiStat φ z j = ∑ i : Fin n, if z i j then φ i else 0 := (rfl)

/-- Nonnegativity of $s_j$ whenever all $\phi_i \ge 0$. -/
theorem weightedPhiStat_nonneg {n d : ℕ} {φ : Fin n → ℝ} (hφ : ∀ i, 0 ≤ φ i)
    (z : Fin n → Fin d → Bool) (j : Fin d) :
    0 ≤ weightedPhiStat φ z j := by
  rw [weightedPhiStat_def]
  exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hφ i; exact le_rfl]

/-- Sample augmented likelihood factorization: whenever $(\mathbf{y}, \mathbf{z})$ is
structural-zero compatible ($y_{ij} \neq 0 \Rightarrow z_{ij} = \mathrm{true}$), the $n$-sample
augmented likelihood factors across categories as
$\prod_{j=1}^d \zeta_j^{n - t_j} (1 - \zeta_j)^{t_j} \lambda_j^{r_j} e^{-s_j \lambda_j}$. -/
theorem zanimSampleLikelihood_eq_prod_stats {n d : ℕ} (lam ζ : Fin d → ℝ)
    (y : Fin n → Fin d → ℕ) (φ : Fin n → ℝ) (z : Fin n → Fin d → Bool)
    (hcompat : ∀ i j, y i j ≠ 0 → z i j = true) :
    (∏ i : Fin n, ∏ j : Fin d,
      (if y i j = 0 then (if z i j then (1 - ζ j) * Real.exp (-(φ i * lam j)) else ζ j)
      else (if z i j then (1 - ζ j) * (lam j) ^ (y i j) * Real.exp (-(φ i * lam j)) else 0))) =
      ∏ j : Fin d,
        ((ζ j) ^ (n - activeCountStat z j) * (1 - ζ j) ^ (activeCountStat z j) *
          (lam j) ^ (weightedCountStat y z j) *
            Real.exp (-(weightedPhiStat φ z j * lam j))) := by
  have hcell : ∀ (i : Fin n) (j : Fin d),
      (if y i j = 0 then (if z i j then (1 - ζ j) * Real.exp (-(φ i * lam j)) else ζ j)
      else (if z i j then (1 - ζ j) * (lam j) ^ (y i j) * Real.exp (-(φ i * lam j)) else 0)) =
      (if z i j then 1 - ζ j else ζ j) * (lam j) ^ (if z i j then y i j else 0) *
        Real.exp (-((if z i j then φ i else 0) * lam j)) := fun i j ↦ by
    by_cases hy : y i j = 0 <;> [cases z i j <;> simp [hy]; (rw [hcompat i j hy]; simp [hy])]
  simp_rw [hcell]; rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Finset.prod_mul_distrib]
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ z i j = true
  have hbern : (∏ i : Fin n, if z i j then 1 - ζ j else ζ j) =
      (ζ j) ^ (n - activeCountStat z j) * (1 - ζ j) ^ (activeCountStat z j) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ z i j = true)]
    have htrue : (∏ i ∈ S, if z i j then 1 - ζ j else ζ j) =
        (1 - ζ j) ^ (activeCountStat z j) :=
      (Finset.prod_congr (g := fun _ ↦ 1 - ζ j) rfl fun i hi ↦ by
        simp [(Finset.mem_filter.mp hi).2]).trans
        (by rw [Finset.prod_const, ← activeCountStat_eq_card_filter])
    have hSc : Finset.univ.filter (fun i : Fin n ↦ ¬z i j = true) = Sᶜ := by ext i; simp [S]
    have hcard : Sᶜ.card = n - activeCountStat z j := by
      have hadd := Finset.card_add_card_compl S
      rw [Fintype.card_fin, ← activeCountStat_eq_card_filter] at hadd; omega
    have hfalse : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬z i j = true),
        if z i j then 1 - ζ j else ζ j) = (ζ j) ^ (n - activeCountStat z j) := by
      rw [hSc]
      exact (Finset.prod_congr (g := fun _ ↦ ζ j) rfl fun i hi ↦ by
        have hni : ¬z i j = true := by simpa [S] using hi
        simp [hni]).trans (by rw [Finset.prod_const, hcard])
    change (∏ i ∈ S, if z i j then 1 - ζ j else ζ j) * _ = _
    rw [htrue, hfalse, mul_comm]
  rw [hbern, Finset.prod_pow_eq_pow_sum, ← weightedCountStat_def,
    ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul, ← weightedPhiStat_def]

/-! ### Full conditional posterior distributions -/

private lemma normalizedDensityMeasure_eq_of_withDensity_eq_smul {α : Type*}
    [MeasurableSpace α] {μ ν : Measure α} [IsProbabilityMeasure ν] {p : α → ℝ≥0∞}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (hwd : μ.withDensity p = c • ν) :
    normalizedDensityMeasure μ p = ν := by
  have hlint : ∫⁻ x, p x ∂μ = c := by
    rw [← setLIntegral_univ, ← withDensity_apply p MeasurableSet.univ, hwd]; simp
  rw [normalizedDensityMeasure_def, hlint, hwd, smul_smul,
    ENNReal.inv_mul_cancel hc0 hctop, one_smul]

/-- Conjugate Beta update for general natural exponents $m, t \in \mathbb{N}$: normalizing
$x^m (1 - x)^t \mathbf{1}_{(0, 1)}(x)$ against $\mathrm{Beta}[a, b]$ yields
$\mathrm{Beta}[m + a, t + b]$. -/
theorem normalizedDensityMeasure_betaMeasure_pow_mul_one_sub_pow_nat {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (m t : ℕ) :
    normalizedDensityMeasure (betaMeasure a b)
        (fun x ↦ ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then x ^ m * (1 - x) ^ t else 0)) =
      betaMeasure ((m : ℝ) + a) ((t : ℝ) + b) := by
  let a' : ℝ := (m : ℝ) + a
  let b' : ℝ := (t : ℝ) + b
  have ha' : 0 < a' := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ha
  have hb' : 0 < b' := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hb
  have _ : IsProbabilityMeasure (betaMeasure a' b') := isProbabilityMeasureBeta ha' hb'
  let p : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then x ^ m * (1 - x) ^ t else 0)
  have hp_meas : Measurable p := ENNReal.measurable_ofReal.comp
    (Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const)
  have hpdf_meas : Measurable (betaPDF a b) := by
    have heq : betaPDF a b = fun x ↦ ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then
        1 / beta a b * x ^ (a - 1) * (1 - x) ^ (b - 1) else 0) := by ext x; rw [betaPDF_eq]; rfl
    rw [heq]; exact ENNReal.measurable_ofReal.comp
      (Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const)
  let cReal : ℝ := beta a' b' / beta a b
  have hcReal_pos : 0 < cReal := div_pos (beta_pos ha' hb') (beta_pos ha hb)
  refine normalizedDensityMeasure_eq_of_withDensity_eq_smul
    (ENNReal.ofReal_pos.mpr hcReal_pos).ne' ENNReal.ofReal_ne_top ?_
  rw [betaMeasure_eq_withDensity_restrict_Ioo a b,
    betaMeasure_eq_withDensity_restrict_Ioo a' b', ← withDensity_mul _ hpdf_meas hp_meas,
    ← withDensity_smul' (ENNReal.ofReal cReal) (betaPDF a' b') ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, p, hx, ↓reduceIte,
    betaPDF_of_pos_lt_one hx.1 hx.2]
  rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (div_nonneg zero_le_one (beta_pos ha hb).le)
      (Real.rpow_nonneg hx.1.le _)) (Real.rpow_nonneg h1x.le _)),
    ← ENNReal.ofReal_mul hcReal_pos.le]; congr 1
  have hxa : x ^ (a - 1) * x ^ m = x ^ (a' - 1) := by
    rw [← Real.rpow_natCast x m, ← Real.rpow_add hx.1]; congr 1; dsimp [a']; ring
  have hxb : (1 - x) ^ (b - 1) * (1 - x) ^ t = (1 - x) ^ (b' - 1) := by
    rw [← Real.rpow_natCast (1 - x) t, ← Real.rpow_add h1x]; congr 1; dsimp [b']; ring
  rw [show 1 / beta a b * x ^ (a - 1) * (1 - x) ^ (b - 1) * (x ^ m * (1 - x) ^ t) =
      (1 / beta a b) * (x ^ (a - 1) * x ^ m) * ((1 - x) ^ (b - 1) * (1 - x) ^ t) by ring,
    hxa, hxb]
  dsimp [cReal]; field_simp [(beta_pos ha' hb').ne']

/-- Conjugate Beta posterior update for $\zeta_j$: normalizing the likelihood kernel
$x^{n - t} (1 - x)^t \mathbf{1}_{(0, 1)}(x)$ against $\mathrm{Beta}[a, b]$ for $a, b > 0$ and
$t \le n$ yields $\mathrm{Beta}[n - t + a, t + b]$. -/
theorem normalizedDensityMeasure_betaMeasure_pow_mul_one_sub_pow {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {t n : ℕ} (ht : t ≤ n) :
    normalizedDensityMeasure (betaMeasure a b)
        (fun x ↦ ENNReal.ofReal
          (if x ∈ Set.Ioo (0 : ℝ) 1 then x ^ (n - t) * (1 - x) ^ t else 0)) =
      betaMeasure ((n : ℝ) - (t : ℝ) + a) ((t : ℝ) + b) := by
  rw [normalizedDensityMeasure_betaMeasure_pow_mul_one_sub_pow_nat ha hb (n - t) t,
    Nat.cast_sub ht]

/-- Category-$j$ full conditional posterior of $\zeta_j$ given
$(\mathbf{y}, \bm{\phi}, \mathbf{z})$ under prior $\mathrm{Beta}[a_j, b_j]$. -/
theorem zanimPosteriorZeta_eq_betaMeasure {n d : ℕ} {a b : Fin d → ℝ} (j : Fin d)
    (ha : 0 < a j) (hb : 0 < b j) (z : Fin n → Fin d → Bool) :
    normalizedDensityMeasure (betaMeasure (a j) (b j))
        (fun x ↦ ENNReal.ofReal
          (if x ∈ Set.Ioo (0 : ℝ) 1 then
            x ^ (n - activeCountStat z j) * (1 - x) ^ (activeCountStat z j)
          else 0)) =
      betaMeasure ((n : ℝ) - (activeCountStat z j : ℝ) + a j)
        ((activeCountStat z j : ℝ) + b j) :=
  normalizedDensityMeasure_betaMeasure_pow_mul_one_sub_pow ha hb (activeCountStat_le z j)

/-- Conjugate Gamma posterior update for $\lambda_j$: normalizing the likelihood kernel
$x^r e^{-s x} \mathbf{1}_{(0, \infty)}(x)$ against $\mathrm{Gamma}[c, d_{\mathrm{rate}}]$ for
$c, d_{\mathrm{rate}} > 0$ and $s \ge 0$ yields
$\mathrm{Gamma}[r + c, s + d_{\mathrm{rate}}]$. -/
theorem normalizedDensityMeasure_gammaMeasure_pow_mul_exp_neg {c d_rate : ℝ} (hc : 0 < c)
    (hd : 0 < d_rate) (r : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    normalizedDensityMeasure (gammaMeasure c d_rate)
        (fun x ↦ ENNReal.ofReal (if 0 < x then x ^ r * Real.exp (-(s * x)) else 0)) =
      gammaMeasure ((r : ℝ) + c) (s + d_rate) := by
  let c' : ℝ := (r : ℝ) + c
  let d' : ℝ := s + d_rate
  have hc' : 0 < c' := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hc
  have hd' : 0 < d' := add_pos_of_nonneg_of_pos hs hd
  have _ : IsProbabilityMeasure (gammaMeasure c' d') :=
    isProbabilityMeasure_gammaMeasure hc' hd'
  let p : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (if 0 < x then x ^ r * Real.exp (-(s * x)) else 0)
  have hp_meas : Measurable p := ENNReal.measurable_ofReal.comp
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const)
  have hpdf_meas : Measurable (gammaPDF c d_rate) := by
    have heq : gammaPDF c d_rate = fun x ↦ ENNReal.ofReal
        (if x ∈ Set.Ici (0 : ℝ) then
          d_rate ^ c / Real.Gamma c * x ^ (c - 1) * Real.exp (-(d_rate * x)) else 0) := by
      ext x; rw [gammaPDF_eq]; rfl
    rw [heq]; exact ENNReal.measurable_ofReal.comp
      (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)
  let kReal : ℝ := (d_rate ^ c / Real.Gamma c) / (d' ^ c' / Real.Gamma c')
  have hk_num : 0 < d_rate ^ c / Real.Gamma c :=
    div_pos (Real.rpow_pos_of_pos hd _) (Real.Gamma_pos_of_pos hc)
  have hk_den : 0 < d' ^ c' / Real.Gamma c' :=
    div_pos (Real.rpow_pos_of_pos hd' _) (Real.Gamma_pos_of_pos hc')
  have hk_pos : 0 < kReal := div_pos hk_num hk_den
  refine normalizedDensityMeasure_eq_of_withDensity_eq_smul
    (ENNReal.ofReal_pos.mpr hk_pos).ne' ENNReal.ofReal_ne_top ?_
  rw [gammaMeasure_eq_withDensity_restrict_Ioi c d_rate,
    gammaMeasure_eq_withDensity_restrict_Ioi c' d', ← withDensity_mul _ hpdf_meas hp_meas,
    ← withDensity_smul' (ENNReal.ofReal kReal) (gammaPDF c' d') ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, p, hx0, ↓reduceIte,
    gammaPDF_of_nonneg hx0.le]
  rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hk_num.le (Real.rpow_nonneg hx0.le _))
      (Real.exp_nonneg _)), ← ENNReal.ofReal_mul hk_pos.le]; congr 1
  have hxc : x ^ (c - 1) * x ^ r = x ^ (c' - 1) := by
    rw [← Real.rpow_natCast x r, ← Real.rpow_add hx0]; congr 1; dsimp [c']; ring
  have hexp : Real.exp (-(d_rate * x)) * Real.exp (-(s * x)) = Real.exp (-(d' * x)) := by
    rw [← Real.exp_add]; congr 1; dsimp [d']; ring
  rw [show d_rate ^ c / Real.Gamma c * x ^ (c - 1) * Real.exp (-(d_rate * x)) *
      (x ^ r * Real.exp (-(s * x))) = (d_rate ^ c / Real.Gamma c) * (x ^ (c - 1) * x ^ r) *
      (Real.exp (-(d_rate * x)) * Real.exp (-(s * x))) by ring, hxc, hexp]
  dsimp [kReal]; field_simp [hk_den.ne']

/-- Category-$j$ full conditional posterior of $\lambda_j$ given $(\mathbf{y}, \bm{\phi},
\mathbf{z})$ under prior $\mathrm{Gamma}[c_j, d_j]$. -/
theorem zanimPosteriorLambda_eq_gammaMeasure {n d : ℕ} {c d_rate : Fin d → ℝ} (j : Fin d)
    (hc : 0 < c j) (hd : 0 < d_rate j) (y : Fin n → Fin d → ℕ) {φ : Fin n → ℝ}
    (hφ : ∀ i, 0 ≤ φ i) (z : Fin n → Fin d → Bool) :
    normalizedDensityMeasure (gammaMeasure (c j) (d_rate j))
        (fun x ↦ ENNReal.ofReal
          (if 0 < x then x ^ (weightedCountStat y z j) * Real.exp (-(weightedPhiStat φ z j * x))
          else 0)) =
      gammaMeasure ((weightedCountStat y z j : ℝ) + c j) (weightedPhiStat φ z j + d_rate j) :=
  normalizedDensityMeasure_gammaMeasure_pow_mul_exp_neg hc hd (weightedCountStat y z j)
    (weightedPhiStat_nonneg hφ z j)

/-- Conditional Bernoulli success probability for the latent indicator $z_{ij}$ given an
observed zero count $y_{ij} = 0$. -/
def zanimLatentZProb (ζ_j : I) (φ_i lam_j : ℝ) : ℝ :=
  (1 - (ζ_j : ℝ)) * Real.exp (-(φ_i * lam_j)) /
    ((ζ_j : ℝ) + (1 - (ζ_j : ℝ)) * Real.exp (-(φ_i * lam_j)))

/-- Definitional unfolding of `zanimLatentZProb`. -/
theorem zanimLatentZProb_def (ζ_j : I) (φ_i lam_j : ℝ) :
    zanimLatentZProb ζ_j φ_i lam_j =
      (1 - (ζ_j : ℝ)) * Real.exp (-(φ_i * lam_j)) /
        ((ζ_j : ℝ) + (1 - (ζ_j : ℝ)) * Real.exp (-(φ_i * lam_j))) := (rfl)

/-- The denominator $\zeta_j + (1 - \zeta_j) e^{-\phi_i \lambda_j}$ of `zanimLatentZProb` is
strictly positive for every $\zeta_j \in [0, 1]$. -/
theorem zanimLatentZProb_denom_pos (ζ_j : I) (φ_i lam_j : ℝ) :
    0 < (ζ_j : ℝ) + (1 - (ζ_j : ℝ)) * Real.exp (-(φ_i * lam_j)) := by
  have h0 : 0 ≤ (ζ_j : ℝ) := ζ_j.2.1
  have hexp : 0 < Real.exp (-(φ_i * lam_j)) := Real.exp_pos _
  by_cases hhalf : (ζ_j : ℝ) ≤ 1 / 2
  · linarith [mul_pos (show 0 < 1 - (ζ_j : ℝ) by linarith) hexp]
  · push Not at hhalf; linarith [mul_nonneg (sub_nonneg.mpr ζ_j.2.2) hexp.le]

/-- For every $\zeta_j \in [0, 1]$, `zanimLatentZProb ζ_j φ_i lam_j` belongs to $[0, 1]$. -/
theorem zanimLatentZProb_mem_Icc (ζ_j : I) (φ_i lam_j : ℝ) :
    zanimLatentZProb ζ_j φ_i lam_j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [zanimLatentZProb_def]
  have hden := zanimLatentZProb_denom_pos ζ_j φ_i lam_j
  have hnum : 0 ≤ (1 - (ζ_j : ℝ)) * Real.exp (-(φ_i * lam_j)) :=
    mul_nonneg (sub_nonneg.mpr ζ_j.2.2) (Real.exp_pos _).le
  exact ⟨div_nonneg hnum hden.le, (div_le_one hden).mpr (by linarith [ζ_j.2.1])⟩

/-- Full conditional distribution of $z_{ij}$ when $y_{ij} = 0$: normalizing the single-category
two-point weight against `Measure.dirac true + Measure.dirac false` yields
$\mathrm{Bernoulli}[\mathrm{zanimLatentZProb}\,\zeta_j\,\phi_i\,\lambda_j]$. -/
theorem normalizedDensityMeasure_zanimLatentZ_of_eq_zero (ζ_j : I) (φ_i lam_j : ℝ) :
    normalizedDensityMeasure (Measure.dirac true + Measure.dirac false)
        (fun b : Bool ↦ ENNReal.ofReal
          (if b then (1 - (ζ_j : ℝ)) * Real.exp (-(φ_i * lam_j)) else (ζ_j : ℝ))) =
      bernoulliMeasure true false
        ⟨zanimLatentZProb ζ_j φ_i lam_j, zanimLatentZProb_mem_Icc ζ_j φ_i lam_j⟩ := by
  let D : ℝ := (ζ_j : ℝ) + (1 - (ζ_j : ℝ)) * Real.exp (-(φ_i * lam_j))
  have hD : 0 < D := zanimLatentZProb_denom_pos ζ_j φ_i lam_j
  refine normalizedDensityMeasure_eq_of_withDensity_eq_smul
    (ENNReal.ofReal_pos.mpr hD).ne' ENNReal.ofReal_ne_top ?_
  have hfalse : ENNReal.ofReal (ζ_j : ℝ) =
      ENNReal.ofReal D * ENNReal.ofReal (1 - zanimLatentZProb ζ_j φ_i lam_j) := by
    rw [← ENNReal.ofReal_mul hD.le, zanimLatentZProb_def, mul_sub, mul_one,
      mul_div_cancel₀ _ hD.ne']; congr 1; dsimp [D]; ring
  have htrue : ENNReal.ofReal ((1 - (ζ_j : ℝ)) * Real.exp (-(φ_i * lam_j))) =
      ENNReal.ofReal D * ENNReal.ofReal (zanimLatentZProb ζ_j φ_i lam_j) := by
    rw [← ENNReal.ofReal_mul hD.le, zanimLatentZProb_def, mul_div_cancel₀ _ hD.ne']
  apply Measure.ext_of_singleton; rintro (_ | _) <;>
    rw [withDensity_add_measure, dirac_withDensity, dirac_withDensity, bernoulliMeasure_def]
  · simpa [← ENNReal.ofReal_coe_nnreal] using hfalse
  · simpa [← ENNReal.ofReal_coe_nnreal] using htrue

/-- Full conditional distribution of $z_{ij}$ when $y_{ij} \neq 0$: under $\zeta_j < 1$ and
$\lambda_j > 0$, normalizing the two-point weight yields $\delta_{\mathrm{true}}$. -/
theorem normalizedDensityMeasure_zanimLatentZ_of_ne_zero {ζ_j : I} (hζ : (ζ_j : ℝ) < 1)
    (φ_i : ℝ) {lam_j : ℝ} (hlam : 0 < lam_j) {y_ij : ℕ} (hy : y_ij ≠ 0) :
    normalizedDensityMeasure (Measure.dirac true + Measure.dirac false)
        (fun b : Bool ↦ ENNReal.ofReal
          (if y_ij = 0 then
            (if b then (1 - (ζ_j : ℝ)) * Real.exp (-(φ_i * lam_j)) else (ζ_j : ℝ))
          else
            (if b then (1 - (ζ_j : ℝ)) * lam_j ^ y_ij * Real.exp (-(φ_i * lam_j)) else 0))) =
      Measure.dirac true := by
  let w : ℝ := (1 - (ζ_j : ℝ)) * lam_j ^ y_ij * Real.exp (-(φ_i * lam_j))
  have hw_pos : 0 < w := mul_pos (mul_pos (sub_pos.mpr hζ) (pow_pos hlam y_ij)) (Real.exp_pos _)
  refine normalizedDensityMeasure_eq_of_withDensity_eq_smul
    (ENNReal.ofReal_pos.mpr hw_pos).ne' ENNReal.ofReal_ne_top ?_
  rw [withDensity_add_measure, dirac_withDensity, dirac_withDensity]; simp [hy, w]

/-- Unified piecewise full conditional distribution of $z_{ij}$ given
$(y_{ij}, \phi_i, \lambda_j, \zeta_j)$ across both zero and nonzero count regimes. -/
theorem normalizedDensityMeasure_zanimLatentZ_eq_ite {ζ_j : I} (hζ : (ζ_j : ℝ) < 1)
    (φ_i : ℝ) {lam_j : ℝ} (hlam : 0 < lam_j) (y_ij : ℕ) :
    normalizedDensityMeasure (Measure.dirac true + Measure.dirac false)
        (fun b : Bool ↦ ENNReal.ofReal
          (if y_ij = 0 then
            (if b then (1 - (ζ_j : ℝ)) * Real.exp (-(φ_i * lam_j)) else (ζ_j : ℝ))
          else
            (if b then (1 - (ζ_j : ℝ)) * lam_j ^ y_ij * Real.exp (-(φ_i * lam_j)) else 0))) =
      if y_ij = 0 then
        bernoulliMeasure true false
          ⟨zanimLatentZProb ζ_j φ_i lam_j, zanimLatentZProb_mem_Icc ζ_j φ_i lam_j⟩
      else Measure.dirac true := by
  by_cases hy : y_ij = 0
  · subst hy; simpa using normalizedDensityMeasure_zanimLatentZ_of_eq_zero ζ_j φ_i lam_j
  · rw [normalizedDensityMeasure_zanimLatentZ_of_ne_zero hζ φ_i hlam hy,
      ite_eq_right_iff.mpr fun h0 ↦ (hy h0).elim]

/-- Full conditional Gamma law for $\phi_i$: for $1 \le N_i$ and rate $R > 0$, normalizing
$\phi^{N_i - 1} e^{-R \phi}$ against Lebesgue measure on $(0, \infty)$ yields
$\mathrm{Gamma}[N_i, R]$. -/
theorem normalizedDensityMeasure_Ioi_rpow_mul_exp_neg {N_i : ℕ} (hN : 1 ≤ N_i) {R : ℝ}
    (hR : 0 < R) :
    normalizedDensityMeasure (volume.restrict (Set.Ioi (0 : ℝ)))
        (fun φ ↦ ENNReal.ofReal (φ ^ ((N_i : ℝ) - 1) * Real.exp (-(R * φ)))) =
      gammaMeasure (N_i : ℝ) R := by
  have hN_pos : 0 < (N_i : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have _ : IsProbabilityMeasure (gammaMeasure (N_i : ℝ) R) :=
    isProbabilityMeasure_gammaMeasure hN_pos hR
  let cReal : ℝ := Real.Gamma (N_i : ℝ) / R ^ (N_i : ℝ)
  have hc_pos : 0 < cReal := div_pos (Real.Gamma_pos_of_pos hN_pos) (Real.rpow_pos_of_pos hR _)
  refine normalizedDensityMeasure_eq_of_withDensity_eq_smul
    (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top ?_
  rw [gammaMeasure_eq_withDensity_restrict_Ioi (N_i : ℝ) R,
    ← withDensity_smul' (ENNReal.ofReal cReal) (gammaPDF (N_i : ℝ) R) ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with φ hφ
  have hφ0 : 0 < φ := hφ
  simp only [Pi.smul_apply, smul_eq_mul, gammaPDF_of_nonneg hφ0.le,
    ← ENNReal.ofReal_mul hc_pos.le]; congr 1; dsimp [cReal]
  field_simp [(Real.rpow_pos_of_pos hR (N_i : ℝ)).ne', (Real.Gamma_pos_of_pos hN_pos).ne']

/-- Active-rate full conditional for $\phi_i$: when $1 \le N_i$ and the active intensity sum
$R = \sum_{j=1}^d \lambda_j z_{ij} > 0$, normalizing $\phi^{N_i - 1} e^{-R \phi}$ on
$(0, \infty)$ yields $\mathrm{Gamma}[N_i, \sum_{j=1}^d \lambda_j z_{ij}]$. -/
theorem zanimPosteriorPhi_eq_gammaMeasure {d N_i : ℕ} (hN : 1 ≤ N_i) (lam : Fin d → ℝ)
    (z_i : Fin d → Bool) (hR : 0 < ∑ j : Fin d, if z_i j then lam j else 0) :
    normalizedDensityMeasure (volume.restrict (Set.Ioi (0 : ℝ)))
        (fun φ ↦ ENNReal.ofReal
          (φ ^ ((N_i : ℝ) - 1) *
            Real.exp (-((∑ j : Fin d, if z_i j then lam j else 0) * φ)))) =
      gammaMeasure (N_i : ℝ) (∑ j : Fin d, if z_i j then lam j else 0) :=
  normalizedDensityMeasure_Ioi_rpow_mul_exp_neg hN hR

/-- Direct derivation of the $\phi_i$ full conditional from `zanimAugmentedJointFactored`: when
$1 \le N_i$, $\sum_{j=1}^d y_j = N_i$, $(\mathbf{y}, \mathbf{z})$ is structural-zero compatible,
$\lambda_j > 0$, and $0 < \zeta_j < 1$, normalizing `zanimAugmentedJointFactored` in $\phi$ over
$(0, \infty)$ yields $\mathrm{Gamma}[N_i, \sum_{j=1}^d \lambda_j z_j]$. -/
theorem normalizedDensityMeasure_zanimAugmentedJointFactored_phi {d N_i : ℕ} (hN : 1 ≤ N_i)
    {lam ζ : Fin d → ℝ} (hlam : ∀ j, 0 < lam j) (hζ0 : ∀ j, 0 < ζ j) (hζ1 : ∀ j, ζ j < 1)
    {y : Fin d → ℕ} (hy : ∑ j, y j = N_i) {z : Fin d → Bool}
    (hcompat : ∀ j, y j ≠ 0 → z j = true) :
    normalizedDensityMeasure (volume.restrict (Set.Ioi (0 : ℝ)))
        (fun φ ↦ ENNReal.ofReal (zanimAugmentedJointFactored N_i lam ζ y φ z)) =
      gammaMeasure (N_i : ℝ) (∑ j : Fin d, if z j then lam j else 0) := by
  let R : ℝ := ∑ j : Fin d, if z j then lam j else 0
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin d, y j ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ j : Fin d, y j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j; omega
  have hR : 0 < R := lt_of_lt_of_le (by simp [hcompat j₀ hj₀, hlam j₀])
    (Finset.single_le_sum (fun j _ ↦ by split_ifs <;> [exact (hlam j).le; exact le_rfl])
      (Finset.mem_univ j₀))
  have hN_pos : 0 < (N_i : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have _ : IsProbabilityMeasure (gammaMeasure (N_i : ℝ) R) :=
    isProbabilityMeasure_gammaMeasure hN_pos hR
  let baseFactor : Fin d → ℝ := fun j ↦ if z j then (1 - ζ j) * (lam j) ^ (y j) else ζ j
  let c0 : ℝ := ((Nat.multinomial Finset.univ y : ℝ) / Real.Gamma (N_i : ℝ)) *
    (∏ j : Fin d, baseFactor j) * (Real.Gamma (N_i : ℝ) / R ^ (N_i : ℝ))
  have hc0_pos : 0 < c0 := mul_pos (mul_pos
    (div_pos (Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ y)) (Real.Gamma_pos_of_pos hN_pos))
    (Finset.prod_pos fun j _ ↦ by
      cases hz : z j
      · simpa [baseFactor, hz] using hζ0 j
      · simpa [baseFactor, hz] using mul_pos (sub_pos.mpr (hζ1 j)) (pow_pos (hlam j) (y j))))
    (div_pos (Real.Gamma_pos_of_pos hN_pos) (Real.rpow_pos_of_pos hR _))
  refine normalizedDensityMeasure_eq_of_withDensity_eq_smul
    (ENNReal.ofReal_pos.mpr hc0_pos).ne' ENNReal.ofReal_ne_top ?_
  rw [gammaMeasure_eq_withDensity_restrict_Ioi (N_i : ℝ) R,
    ← withDensity_smul' (ENNReal.ofReal c0) (gammaPDF (N_i : ℝ) R) ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with φ hφ
  have hφ0 : 0 < φ := hφ
  simp only [Pi.smul_apply, smul_eq_mul, gammaPDF_of_nonneg hφ0.le,
    ← ENNReal.ofReal_mul hc0_pos.le]; congr 1; rw [zanimAugmentedJointFactored_def]
  have hcell : ∀ j : Fin d,
      (if y j = 0 then (if z j then (1 - ζ j) * Real.exp (-(φ * lam j)) else ζ j)
      else (if z j then (1 - ζ j) * (lam j) ^ (y j) * Real.exp (-(φ * lam j)) else 0)) =
      baseFactor j * Real.exp (-((if z j then lam j else 0) * φ)) := fun j ↦ by
    dsimp only [baseFactor]
    by_cases hyj : y j = 0 <;>
      [cases z j <;> simp [hyj, mul_comm]; (rw [hcompat j hyj]; simp [hyj, mul_comm, mul_assoc])]
  have hR_eq : (∑ j : Fin d, if z j then lam j else 0) = R := rfl
  rw [Finset.prod_congr rfl (fun j _ ↦ hcell j), Finset.prod_mul_distrib,
    ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul, hR_eq]
  dsimp [c0]
  field_simp [(Real.rpow_pos_of_pos hR (N_i : ℝ)).ne', (Real.Gamma_pos_of_pos hN_pos).ne']

end Papers.arxiv_2501_13879
