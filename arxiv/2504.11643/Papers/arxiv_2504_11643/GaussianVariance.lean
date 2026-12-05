module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Oprea, Alex Townsend, Yunan Yang,
   "The Distributional Koopman Operator for Random Dynamical Systems", arXiv:2504.11643,
   https://arxiv.org/abs/2504.11643, DOI: https://doi.org/10.1007/s00498-025-00423-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2504_11643.Observables
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Gaussian RBF Dictionaries, Multi-Step DMD Prediction, and Variance Basis Computations

This module formalizes under standard Lean axioms the analytical Gaussian radial basis function
(RBF) observable dictionary, multi-step Distributional Koopman Operator (DKO) matrix-power
prediction on invariant subspaces, the 90-observable upper-triangular quadratic variance basis,
diagonal variance selection weight vectors, and the midpoint-convexity counterexample to the strict
off-diagonal index bound in Oprea, Townsend, and Yang (`arXiv:2504.11643`).

## Main declarations

* `Papers.arxiv_2504_11643.gaussianRBFObs`, `norm_gaussianRBFObs`, `gaussianRBFObs_mul_apply`:
  bounded continuous Gaussian RBF state observables $\hat{h}_c(x) = e^{-(x - c)^2 / 2}$, unit
  supremum norm, and closed-form pairwise Gaussian product identity.
* `Papers.arxiv_2504_11643.sdeGaussianCenters`, `sdeGaussianDKOObs`,
  `linearIndependent_exp_mul`, `linearIndependent_gaussianRBFObs`,
  `one_notMem_span_gaussianRBFObs`, `linearIndependent_option_one_gaussianRBFObs`,
  `linearIndependent_linearDKOObservable_gaussianRBFObs`, `linearIndependent_sdeGaussianDKOObs`:
  the nine equidistant centers $\{-2, -1.5, \dots, 1.5, 2\}$ on $[-2, 2]$ and linear independence
  of Gaussian RBF dictionaries (with and without the constant observable `1`) and their induced
  linear DKO observables.
* `Papers.arxiv_2504_11643.dkoMultiStepPred`, `dkoRaw_nsmul_eq_dkoMultiStepPred`,
  `dkoRaw_nsmul_eq_pow_mulVec`, `dkoPredictionMSE`: multi-step matrix-power prediction
  $(D^\ell h(\pi))_i$, exactness across $\ell$ steps for Markov RDS invariant subspaces, and
  spatial mean-square prediction error on $[-2, 2]$.
* `Papers.arxiv_2504_11643.UpperTriPairs`, `card_upperTriPairs`, `card_upperTriPairs_sum_nine`,
  `varianceBasisP`, `varianceBasisQ`, `varianceUpperBasis`, `varianceUpperSubspace`,
  `varianceSelectionWeights`, `sum_varianceSelectionWeights_smul`,
  `dkoRaw_sum_varianceSelectionWeights_dirac`: the upper-triangular index set of cardinality
  $r(r + 1)/2$ ($90$ observables for $r = 9$), quadratic $p_{ij}, q_{ij}$ basis observables,
  diagonal selection weights $w_i$, and conditional variance evolution from Dirac initial laws.
* `Papers.arxiv_2504_11643.StrictUpperTriPairs`, `strictOffDiagVarianceSubspace`, `quadDefect`,
  `varianceObservable_not_mem_strictOffDiag_of_sep`,
  `varianceObservable_not_mem_strictOffDiag_of_linearIndependent`,
  `varianceObservable_sdeGaussian_zero_not_mem_strictOffDiag`: the strict off-diagonal subspace of
  at most $72$ generators for $r = 9$, midpoint quadratic defect functional, and proof that no
  Gaussian RBF variance observable lies in the strict $i < j$ span.

## Source correspondence

* Section 6.2 (`\label{sec:sde}`, lines 795–829): `gaussianRBFObs`,
  `sdeGaussianCenters`, `sdeGaussianDKOObs`, `linearIndependent_sdeGaussianDKOObs`,
  `dkoMultiStepPred`, `dkoRaw_nsmul_eq_pow_mulVec`, `dkoPredictionMSE`.
* Section 6.2.3 (`\label{subsec:variance}`, lines 859–891): `UpperTriPairs`,
  `card_upperTriPairs_sum_nine`, `varianceBasisP`, `varianceBasisQ`, `varianceUpperBasis`,
  `varianceSelectionWeights`, `sum_varianceSelectionWeights_smul`,
  `dkoRaw_sum_varianceSelectionWeights_dirac`.

## Formalization Notes

* In Section 6.2.3 (eq. `\eqref{eq:V}`, line 867) of `arXiv:2504.11643`, the generator index
  range for the quadratic subspace $V$ is written with strict inequality $1 \le i < j \le 9$ ($36$
  off-diagonal pairs, giving $72$ generators), whereas lines 869–888 specify $90$ basis observables
  ($k \le 45$ and $k > 45$) and extract individual variances $g_i(\pi) = \mathrm{Var}_\pi(\hat{h}_i)
  = p_{ii}(\pi) - q_{ii}(\pi)$. Using the midpoint quadratic defect functional `quadDefect` and
  linear independence of $\{1\} \cup \{\hat{h}_i\}_{i=1}^9$, we prove that for every $i$,
  `varianceObservable` of the $i$-th Gaussian RBF is strictly outside
  `strictOffDiagVarianceSubspace` (`varianceObservable_sdeGaussian_not_mem_strictOffDiag`,
  `varianceObservable_sdeGaussian_zero_not_mem_strictOffDiag`), while the non-strict
  upper-triangular family $1 \le i \le j \le 9$ has exact cardinality $90$
  (`card_upperTriPairs_sum_nine`) and spans all linear-combination variances
  (`varianceObservable_sum_mem_varianceUpperSubspace`).
-/

public section

open MeasureTheory Filter Set Topology ProbabilityTheory BoundedContinuousFunction Matrix
open scoped ENNReal NNReal Topology BoundedContinuousFunction Matrix

namespace Papers.arxiv_2504_11643

/-! ### 1. Analytical Gaussian RBF Observables and Linear Independence -/

private theorem exp_neg_sq_div_two_le_one (u : ℝ) : Real.exp (-u ^ 2 / 2) ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  linarith [sq_nonneg u]

private theorem norm_exp_neg_sub_sq_div_two_le_one (c x : ℝ) :
    ‖Real.exp (-(x - c) ^ 2 / 2)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_sq_div_two_le_one (x - c)

/-- Bounded continuous Gaussian radial basis function observable
$\hat{h}_c(x) = \exp(-(x - c)^2 / 2)$ on $\mathbb{R}$ centered at `c`. -/
noncomputable def gaussianRBFObs (c : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ Real.exp (-(x - c) ^ 2 / 2))
    (by fun_prop)
    1
    (norm_exp_neg_sub_sq_div_two_le_one c)

/-- Underlying function characterization of `gaussianRBFObs`. -/
theorem gaussianRBFObs_def (c : ℝ) :
    (gaussianRBFObs c : ℝ → ℝ) = fun x : ℝ ↦ Real.exp (-(x - c) ^ 2 / 2) := by rfl

/-- Pointwise evaluation of `gaussianRBFObs c` at `x : ℝ`. -/
@[simp, grind =]
theorem gaussianRBFObs_apply (c x : ℝ) :
    gaussianRBFObs c x = Real.exp (-(x - c) ^ 2 / 2) := by rfl

/-- Every Gaussian RBF observable is strictly positive on `ℝ`. -/
theorem gaussianRBFObs_pos (c x : ℝ) : 0 < gaussianRBFObs c x :=
  Real.exp_pos _

/-- Pointwise upper bound `gaussianRBFObs c x ≤ 1` for all `c, x : ℝ`. -/
theorem gaussianRBFObs_le_one (c x : ℝ) : gaussianRBFObs c x ≤ 1 :=
  exp_neg_sq_div_two_le_one (x - c)

/-- Evaluating `gaussianRBFObs c` at its center `c` attains its maximum value `1`. -/
@[grind =]
theorem gaussianRBFObs_self (c : ℝ) : gaussianRBFObs c c = 1 := by
  simp [gaussianRBFObs_apply]

/-- Every Gaussian RBF observable `gaussianRBFObs c` has unit supremum norm
`‖gaussianRBFObs c‖ = 1`. -/
@[simp]
theorem norm_gaussianRBFObs (c : ℝ) : ‖gaussianRBFObs c‖ = 1 := by
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le zero_le_one).mpr
      (norm_exp_neg_sub_sq_div_two_le_one c)
  · calc
      (1 : ℝ) = ‖gaussianRBFObs c c‖ := by simp
      _ ≤ ‖gaussianRBFObs c‖ := (gaussianRBFObs c).norm_coe_le_norm c

/-- Closed-form Gaussian product identity: the product of two Gaussian RBFs centered at `c₁` and
`c₂` is a scaled Gaussian centered at `(c₁ + c₂) / 2`. -/
theorem gaussianRBFObs_mul_apply (c₁ c₂ x : ℝ) :
    (gaussianRBFObs c₁ * gaussianRBFObs c₂) x =
      Real.exp (-(c₁ - c₂) ^ 2 / 4) * Real.exp (-(x - (c₁ + c₂) / 2) ^ 2) := by
  change gaussianRBFObs c₁ x * gaussianRBFObs c₂ x = _
  rw [gaussianRBFObs_apply, gaussianRBFObs_apply, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Injectivity of the center-to-observable map `gaussianRBFObs`: distinct centers yield distinct
bounded continuous functions. -/
theorem gaussianRBFObs_injective : Function.Injective gaussianRBFObs := by
  intro c₁ c₂ h
  have hval : gaussianRBFObs c₁ c₁ = gaussianRBFObs c₂ c₁ := congrArg (fun f ↦ f c₁) h
  rw [gaussianRBFObs_self, gaussianRBFObs_apply, ← Real.exp_zero] at hval
  have hexp : -(c₁ - c₂) ^ 2 / 2 = 0 := Real.exp_injective hval.symm
  have hsq : (c₁ - c₂) ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Every Gaussian RBF observable decays to `0` as `x → +∞`. -/
theorem tendsto_gaussianRBFObs_atTop (c : ℝ) :
    Tendsto (fun x : ℝ ↦ gaussianRBFObs c x) atTop (𝓝 0) := by
  have hsub : Tendsto (fun x : ℝ ↦ x - c) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-c) tendsto_id
  have hsq : Tendsto (fun x : ℝ ↦ (x - c) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub
  have hneg : Tendsto (fun x : ℝ ↦ -(x - c) ^ 2 / 2) atTop atBot := by
    have hmul : Tendsto (fun x : ℝ ↦ (-1 / 2 : ℝ) * (x - c) ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) hsq
    refine hmul.congr fun x ↦ ?_
    ring
  exact (Real.tendsto_exp_atBot.comp hneg).congr fun x ↦ rfl

/-- The nine equidistant Gaussian centers `{-2, -1.5, ..., 1.5, 2}` on `[-2, 2]`. -/
noncomputable def sdeGaussianCenters (i : Fin 9) : ℝ :=
  -2 + (i : ℝ) / 2

/-- Function-level unfolding of `sdeGaussianCenters`. -/
theorem sdeGaussianCenters_def :
    sdeGaussianCenters = fun i : Fin 9 ↦ -2 + (i : ℝ) / 2 := by rfl

/-- Evaluation formula for `sdeGaussianCenters`. -/
@[simp, grind =]
theorem sdeGaussianCenters_apply (i : Fin 9) :
    sdeGaussianCenters i = -2 + (i : ℝ) / 2 := by rfl

/-- The first center in `sdeGaussianCenters` equals `-2`. -/
theorem sdeGaussianCenters_zero : sdeGaussianCenters 0 = -2 := by
  simp [sdeGaussianCenters_apply]

/-- The final center in `sdeGaussianCenters` equals `2`. -/
theorem sdeGaussianCenters_last : sdeGaussianCenters ⟨8, by decide⟩ = 2 := by
  norm_num [sdeGaussianCenters_apply]

/-- Strict monotonicity of `sdeGaussianCenters` across `Fin 9`. -/
theorem strictMono_sdeGaussianCenters : StrictMono sdeGaussianCenters := by
  intro i j hij
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  simp only [sdeGaussianCenters_apply]
  linarith

/-- Injectivity of the nine equidistant centers `sdeGaussianCenters`. -/
theorem sdeGaussianCenters_injective : Function.Injective sdeGaussianCenters :=
  strictMono_sdeGaussianCenters.injective

/-- Every center `sdeGaussianCenters i` lies in the spatial domain `[-2, 2]`. -/
theorem sdeGaussianCenters_mem_Icc (i : Fin 9) : sdeGaussianCenters i ∈ Set.Icc (-2 : ℝ) 2 := by
  have hi₀ : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hi₈ : (i : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  simp only [Set.mem_Icc, sdeGaussianCenters_apply]
  constructor <;> linarith

/-- The nine linear DKO observables $h_i(\pi) = \int_{\mathbb{R}} e^{-(x - c_i)^2 / 2}\,d\pi(x)$
associated with the equidistant Gaussian centers `sdeGaussianCenters`. -/
noncomputable def sdeGaussianDKOObs (i : Fin 9) : DKOObservable ℝ :=
  linearDKOObservable (gaussianRBFObs (sdeGaussianCenters i))

/-- Unfolding identity for `sdeGaussianDKOObs`. -/
theorem sdeGaussianDKOObs_def (i : Fin 9) :
    sdeGaussianDKOObs i = linearDKOObservable (gaussianRBFObs (sdeGaussianCenters i)) := by rfl

/-- Pointwise integral evaluation of `sdeGaussianDKOObs`. -/
@[simp, grind =]
theorem sdeGaussianDKOObs_apply (i : Fin 9) (π : ProbabilityMeasure ℝ) :
    sdeGaussianDKOObs i π =
      ∫ x, Real.exp (-(x - sdeGaussianCenters i) ^ 2 / 2) ∂(π : Measure ℝ) := by
  simp [sdeGaussianDKOObs_def]

private theorem tendsto_sum_zero_atTop {α : Type*} (s : Finset α) {F : α → ℝ → ℝ}
    (hF : ∀ i ∈ s, Tendsto (F i) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ ∑ i ∈ s, F i x) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha₀ : Tendsto (F a) atTop (𝓝 0) := hF a (Finset.mem_insert_self a s)
      have hs₀ : Tendsto (fun x : ℝ ↦ ∑ i ∈ s, F i x) atTop (𝓝 0) :=
        ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      simpa only [Finset.sum_insert ha, add_zero] using ha₀.add hs₀

private theorem linearIndependent_exp_mul_fin :
    ∀ {r : ℕ} {a : Fin r → ℝ}, Function.Injective a →
      LinearIndependent ℝ (fun i : Fin r ↦ fun x : ℝ ↦ Real.exp (a i * x))
  | 0, _, _ => linearIndependent_empty_type
  | r + 1, a, ha => by
      classical
      rw [Fintype.linearIndependent_iff]
      intro w hw
      have hfun (x : ℝ) : ∑ i : Fin (r + 1), w i * Real.exp (a i * x) = 0 := by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
          congrFun hw x
      obtain ⟨i₀, _, hi₀_max⟩ :=
        Finset.exists_max_image Finset.univ a Finset.univ_nonempty
      have hscaled (x : ℝ) :
          w i₀ + ∑ i ∈ Finset.univ.erase i₀, w i * Real.exp ((a i - a i₀) * x) = 0 := by
        have hmul :
            (∑ i : Fin (r + 1), w i * Real.exp (a i * x)) * Real.exp (-a i₀ * x) = 0 := by
          rw [hfun x, zero_mul]
        rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hmul
        have hterm₀ : w i₀ * Real.exp (a i₀ * x) * Real.exp (-a i₀ * x) = w i₀ := by
          rw [mul_assoc, ← Real.exp_add]
          have hz : a i₀ * x + -a i₀ * x = 0 := by ring
          rw [hz, Real.exp_zero, mul_one]
        have hrest :
            ∑ i ∈ Finset.univ.erase i₀, w i * Real.exp (a i * x) * Real.exp (-a i₀ * x) =
              ∑ i ∈ Finset.univ.erase i₀, w i * Real.exp ((a i - a i₀) * x) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
        rwa [hterm₀, hrest] at hmul
      have hlim_erase :
          Tendsto
            (fun x : ℝ ↦ ∑ i ∈ Finset.univ.erase i₀, w i * Real.exp ((a i - a i₀) * x))
            atTop (𝓝 0) :=
        tendsto_sum_zero_atTop (Finset.univ.erase i₀) fun i hi ↦ by
          have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
          have hlt : a i < a i₀ :=
            lt_of_le_of_ne (hi₀_max i (Finset.mem_univ i)) (ha.ne hne)
          have hneg : a i - a i₀ < 0 := sub_neg.mpr hlt
          have hbot : Tendsto (fun x : ℝ ↦ (a i - a i₀) * x) atTop atBot :=
            Tendsto.const_mul_atTop_of_neg hneg tendsto_id
          have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp ((a i - a i₀) * x)) atTop (𝓝 0) :=
            (Real.tendsto_exp_atBot.comp hbot).congr fun _ ↦ rfl
          simpa only [mul_zero] using hexp0.const_mul (w i)
      have hlim_lhs :
          Tendsto
            (fun x : ℝ ↦ w i₀ + ∑ i ∈ Finset.univ.erase i₀, w i * Real.exp ((a i - a i₀) * x))
            atTop (𝓝 (w i₀)) := by
        simpa only [add_zero] using tendsto_const_nhds.add hlim_erase
      have hlim_zero :
          Tendsto
            (fun x : ℝ ↦ w i₀ + ∑ i ∈ Finset.univ.erase i₀, w i * Real.exp ((a i - a i₀) * x))
            atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun x ↦ (hscaled x).symm
      have hwi₀ : w i₀ = 0 := tendsto_nhds_unique hlim_lhs hlim_zero
      have ha' : Function.Injective (a ∘ i₀.succAbove) :=
        ha.comp Fin.succAbove_right_injective
      have hw' :
          ∑ j : Fin r, w (i₀.succAbove j) • (fun x : ℝ ↦ Real.exp (a (i₀.succAbove j) * x)) =
            0 := by
        ext x
        have hsplit := Fin.sum_univ_succAbove
          (fun i : Fin (r + 1) ↦ w i * Real.exp (a i * x)) i₀
        have hsum_zero := hfun x
        rw [hsplit, hwi₀, zero_mul, zero_add] at hsum_zero
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hsum_zero
      have hzero_rest : ∀ j : Fin r, w (i₀.succAbove j) = 0 :=
        Fintype.linearIndependent_iff.mp (linearIndependent_exp_mul_fin ha') _ hw'
      intro i
      rcases Fin.eq_self_or_eq_succAbove i₀ i with rfl | ⟨j, rfl⟩
      · exact hwi₀
      · exact hzero_rest j

/-- Exponential functions `x ↦ exp (a i * x)` with pairwise distinct real rates `a i` are linearly
independent over `ℝ`. -/
theorem linearIndependent_exp_mul {ι : Type*} {a : ι → ℝ} (ha : Function.Injective a) :
    LinearIndependent ℝ (fun i : ι ↦ fun x : ℝ ↦ Real.exp (a i * x)) := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  have ha_fin : Function.Injective (fun k : Fin (Fintype.card s) ↦ a (e.symm k)) :=
    ha.comp (Subtype.val_injective.comp e.symm.injective)
  have hcomp := (linearIndependent_exp_mul_fin ha_fin).comp e e.injective
  have hfun_eq :
      ((fun k : Fin (Fintype.card s) ↦ fun x : ℝ ↦ Real.exp (a (e.symm k) * x)) ∘ e) =
        ((fun i : ι ↦ fun x : ℝ ↦ Real.exp (a i * x)) ∘ Subtype.val) := by
    ext ⟨i, hi⟩ x
    simp
  rwa [hfun_eq] at hcomp

/-- Gaussian RBF functions `x ↦ exp (-(x - c i)^2 / 2)` with pairwise distinct centers `c i` are
linearly independent in `ℝ → ℝ`. -/
theorem linearIndependent_gaussianRBFObs_coe {ι : Type*} {c : ι → ℝ}
    (hc : Function.Injective c) :
    LinearIndependent ℝ (fun i : ι ↦ (gaussianRBFObs (c i) : ℝ → ℝ)) := by
  classical
  rw [linearIndependent_iff']
  intro s w hw i hi
  have hexp_indep := linearIndependent_iff'.mp (linearIndependent_exp_mul hc) s
    (fun j ↦ w j * Real.exp (-(c j) ^ 2 / 2))
  have hscaled : ∑ j ∈ s, (w j * Real.exp (-(c j) ^ 2 / 2)) •
      (fun x : ℝ ↦ Real.exp (c j * x)) = 0 := by
    ext x
    have hx : ∑ j ∈ s, w j * gaussianRBFObs (c j) x = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
        congrFun hw x
    have hfactor (j : ι) :
        w j * gaussianRBFObs (c j) x =
          Real.exp (-x ^ 2 / 2) * ((w j * Real.exp (-(c j) ^ 2 / 2)) * Real.exp (c j * x)) := by
      rw [gaussianRBFObs_apply]
      have hexp_eq :
          Real.exp (-(x - c j) ^ 2 / 2) =
            Real.exp (-x ^ 2 / 2) * Real.exp (-(c j) ^ 2 / 2) * Real.exp (c j * x) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [hexp_eq]
      ring
    simp_rw [hfactor] at hx
    rw [← Finset.mul_sum] at hx
    have hzero := (mul_eq_zero.mp hx).resolve_left (Real.exp_pos (-x ^ 2 / 2)).ne'
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hzero
  have hprod_zero : w i * Real.exp (-(c i) ^ 2 / 2) = 0 := hexp_indep hscaled i hi
  exact (mul_eq_zero.mp hprod_zero).resolve_right (Real.exp_pos (-(c i) ^ 2 / 2)).ne'

/-- Gaussian RBF observables `gaussianRBFObs (c i)` with pairwise distinct centers `c i` are
linearly independent in `ℝ →ᵇ ℝ`. -/
theorem linearIndependent_gaussianRBFObs {ι : Type*} {c : ι → ℝ} (hc : Function.Injective c) :
    LinearIndependent ℝ (fun i : ι ↦ gaussianRBFObs (c i)) := by
  let coeLM : (ℝ →ᵇ ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
    { toFun := fun f ↦ (f : ℝ → ℝ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact LinearIndependent.of_comp coeLM (linearIndependent_gaussianRBFObs_coe hc)

/-- Every function in the linear span of Gaussian RBF observables decays to `0` at `+∞`. -/
theorem tendsto_atTop_zero_of_mem_span_gaussianRBFObs {ι : Type*} (c : ι → ℝ)
    {f : ℝ →ᵇ ℝ} (hf : f ∈ Submodule.span ℝ (Set.range fun i : ι ↦ gaussianRBFObs (c i))) :
    Tendsto (fun x : ℝ ↦ f x) atTop (𝓝 0) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨i, rfl⟩
    exact tendsto_gaussianRBFObs_atTop (c i)
  · exact tendsto_const_nhds
  · intro g₁ g₂ _ _ h₁ h₂
    simpa only [FunLike.coe_add, Pi.add_apply, add_zero] using h₁.add h₂
  · intro a g _ hg
    simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_zero] using
      hg.const_mul a

/-- The unit constant observable `1 : ℝ →ᵇ ℝ` does not lie in the linear span of any family of
Gaussian RBF observables, because every linear combination of Gaussian RBFs vanishes at `+∞`. -/
theorem one_notMem_span_gaussianRBFObs {ι : Type*} (c : ι → ℝ) :
    (1 : ℝ →ᵇ ℝ) ∉ Submodule.span ℝ (Set.range fun i : ι ↦ gaussianRBFObs (c i)) := by
  intro hmem
  have h0 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_atTop_zero_of_mem_span_gaussianRBFObs c hmem
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  norm_num at h10

/-- Adjoining the constant observable `1 : ℝ →ᵇ ℝ` to any family of Gaussian RBFs with pairwise
distinct centers preserves linear independence over `ℝ`. -/
theorem linearIndependent_option_one_gaussianRBFObs {ι : Type*} {c : ι → ℝ}
    (hc : Function.Injective c) :
    LinearIndependent ℝ
      (fun o : Option ι ↦ o.elim (1 : ℝ →ᵇ ℝ) (fun i ↦ gaussianRBFObs (c i))) := by
  rw [linearIndependent_option]
  exact ⟨linearIndependent_gaussianRBFObs hc, one_notMem_span_gaussianRBFObs c⟩

/-- Injectivity of `linearDKOObservable` preserves `ℝ`-linear independence of any family of
bounded continuous state observables. -/
theorem linearIndependent_linearDKOObservable_of_linearIndependent {M ι : Type*}
    [MeasurableSpace M] [TopologicalSpace M] [OpensMeasurableSpace M] {ĥ : ι → (M →ᵇ ℝ)}
    (hĥ : LinearIndependent ℝ ĥ) :
    LinearIndependent ℝ (fun i : ι ↦ linearDKOObservable (ĥ i)) := by
  have hinj : Function.Injective (linearDKOObservableLM (M := M)) := by
    intro f g h
    exact linearDKOObservable_injective (by simpa only [linearDKOObservableLM_apply] using h)
  simpa only [Function.comp_def, linearDKOObservableLM_apply] using
    hĥ.map' linearDKOObservableLM (LinearMap.ker_eq_bot.mpr hinj)

/-- Linear DKO observables induced by Gaussian RBFs with pairwise distinct centers `c i` are
linearly independent in `DKOObservable ℝ`. -/
theorem linearIndependent_linearDKOObservable_gaussianRBFObs {ι : Type*} {c : ι → ℝ}
    (hc : Function.Injective c) :
    LinearIndependent ℝ (fun i : ι ↦ linearDKOObservable (gaussianRBFObs (c i))) :=
  linearIndependent_linearDKOObservable_of_linearIndependent (linearIndependent_gaussianRBFObs hc)

/-- Linear independence of the nine equidistant Gaussian DKO observables `sdeGaussianDKOObs`. -/
theorem linearIndependent_sdeGaussianDKOObs : LinearIndependent ℝ sdeGaussianDKOObs :=
  linearIndependent_linearDKOObservable_gaussianRBFObs sdeGaussianCenters_injective

/-! ### 2. Multi-Step Matrix-Power Prediction and Exactness on Invariant Subspaces -/

section MultiStepPrediction

/-- Multi-step DKO matrix-power prediction $(D^\ell h(\pi))_i = \sum_k (D^\ell)_{ik} h_k(\pi)$
associated with a single-step transition matrix `D : Matrix ι ι ℝ` and observable dictionary `h`. -/
def dkoMultiStepPred {ι M : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace M]
    (D : Matrix ι ι ℝ) (h : ι → ProbabilityMeasure M → ℝ) (ℓ : ℕ) (i : ι)
    (π : ProbabilityMeasure M) : ℝ :=
  ((D ^ ℓ) *ᵥ fun k ↦ h k π) i

/-- Function-level unfolding of `dkoMultiStepPred`. -/
theorem dkoMultiStepPred_def {ι M : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace M]
    (D : Matrix ι ι ℝ) (h : ι → ProbabilityMeasure M → ℝ) (ℓ : ℕ) (i : ι)
    (π : ProbabilityMeasure M) :
    dkoMultiStepPred D h ℓ i π = ((D ^ ℓ) *ᵥ fun k ↦ h k π) i := by rfl

/-- Explicit sum expansion of `dkoMultiStepPred`. -/
@[simp, grind =]
theorem dkoMultiStepPred_apply {ι M : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace M]
    (D : Matrix ι ι ℝ) (h : ι → ProbabilityMeasure M → ℝ) (ℓ : ℕ) (i : ι)
    (π : ProbabilityMeasure M) :
    dkoMultiStepPred D h ℓ i π = ∑ k : ι, (D ^ ℓ) i k * h k π := by
  simp [dkoMultiStepPred_def, Matrix.mulVec, dotProduct]

/-- At step `ℓ = 0`, `dkoMultiStepPred` recovers the initial observable value `h i π`. -/
@[grind =]
theorem dkoMultiStepPred_zero {ι M : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace M]
    (D : Matrix ι ι ℝ) (h : ι → ProbabilityMeasure M → ℝ) (i : ι) (π : ProbabilityMeasure M) :
    dkoMultiStepPred D h 0 i π = h i π := by
  rw [dkoMultiStepPred_def, pow_zero, Matrix.one_mulVec]

/-- At step `ℓ = 1`, `dkoMultiStepPred` evaluates the single-step linear combination
`∑ k, D i k * h k π`. -/
theorem dkoMultiStepPred_one {ι M : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace M]
    (D : Matrix ι ι ℝ) (h : ι → ProbabilityMeasure M → ℝ) (i : ι) (π : ProbabilityMeasure M) :
    dkoMultiStepPred D h 1 i π = ∑ k : ι, D i k * h k π := by
  simp [dkoMultiStepPred_apply]

/-- One-step recursion `D^(ℓ + 1) h(π) = D (D^ℓ h(π))` for `dkoMultiStepPred`. -/
theorem dkoMultiStepPred_succ {ι M : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace M]
    (D : Matrix ι ι ℝ) (h : ι → ProbabilityMeasure M → ℝ) (ℓ : ℕ) (i : ι)
    (π : ProbabilityMeasure M) :
    dkoMultiStepPred D h (ℓ + 1) i π = ∑ k : ι, D i k * dkoMultiStepPred D h ℓ k π := by
  change ((D ^ (ℓ + 1)) *ᵥ fun k ↦ h k π) i = (D *ᵥ ((D ^ ℓ) *ᵥ fun k ↦ h k π)) i
  rw [pow_succ', Matrix.mulVec_mulVec]

/-- Weighted row-vector duality: forming a linear combination
`∑ i, w i * dkoMultiStepPred D h ℓ i π` coincides with repeatedly multiplying the weight vector `w`
by `D` (`w ᵥ* D ^ ℓ`) and pairing with `fun k ↦ h k π`. -/
theorem sum_mul_dkoMultiStepPred {ι M : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace M]
    (w : ι → ℝ) (D : Matrix ι ι ℝ) (h : ι → ProbabilityMeasure M → ℝ) (ℓ : ℕ)
    (π : ProbabilityMeasure M) :
    (∑ i : ι, w i * dkoMultiStepPred D h ℓ i π) = (w ᵥ* (D ^ ℓ)) ⬝ᵥ fun k ↦ h k π := by
  change w ⬝ᵥ ((D ^ ℓ) *ᵥ fun k ↦ h k π) = (w ᵥ* (D ^ ℓ)) ⬝ᵥ fun k ↦ h k π
  exact Matrix.dotProduct_mulVec w (D ^ ℓ) (fun k ↦ h k π)

private theorem nsmul_nonneg_of_nonneg {T : Type*} [AddCommMonoid T] [Preorder T]
    [IsOrderedAddMonoid T] {Δt : T} (hΔt : 0 ≤ Δt) : ∀ ℓ : ℕ, 0 ≤ ℓ • Δt
  | 0 => by simp
  | ℓ + 1 => by
      rw [succ_nsmul]
      exact add_nonneg (nsmul_nonneg_of_nonneg hΔt ℓ) hΔt

/-- Exact multi-step matrix-power prediction on `dkoRaw Δt`-invariant subspaces: for any Markov
random dynamical system `rds`, nonnegative timestep `0 ≤ Δt`, and finite observable family
`h : ι → ProbabilityMeasure M → ℝ` satisfying `rds.dkoRaw Δt (h i) π = ∑ k, D i k * h k π`, the
`ℓ`-step DKO evolution at time `ℓ • Δt` equals `dkoMultiStepPred D h ℓ i π` for every `ℓ : ℕ`. -/
theorem dkoRaw_nsmul_eq_dkoMultiStepPred {T Ω M ι : Type*} [AddCommMonoid T] [Preorder T]
    [IsOrderedAddMonoid T] [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace M]
    [Fintype ι] [DecidableEq ι] (rds : RandomDynamicalSystem T Ω M) [IsMarkovRDS rds]
    {Δt : T} (hΔt : 0 ≤ Δt) {h : ι → ProbabilityMeasure M → ℝ} {D : Matrix ι ι ℝ}
    (hinv : ∀ i π, rds.dkoRaw Δt (h i) π = ∑ k : ι, D i k * h k π)
    (ℓ : ℕ) (i : ι) (π : ProbabilityMeasure M) :
    rds.dkoRaw (ℓ • Δt) (h i) π = dkoMultiStepPred D h ℓ i π := by
  induction ℓ generalizing i π with
  | zero => rw [zero_nsmul, rds.dkoRaw_zero, dkoMultiStepPred_zero]
  | succ ℓ ih =>
      have hℓ : 0 ≤ ℓ • Δt := nsmul_nonneg_of_nonneg hΔt ℓ
      have hstep : rds.dkoRaw ((ℓ + 1) • Δt) (h i) π =
          rds.dkoRaw (ℓ • Δt) (rds.dkoRaw Δt (h i)) π := by
        rw [succ_nsmul]
        exact congrFun (congrFun (rds.dkoRaw_add hℓ hΔt) (h i)) π
      have h1 : rds.dkoRaw Δt (h i) = fun μ ↦ ∑ k : ι, D i k * h k μ := by
        ext μ
        exact hinv i μ
      rw [hstep, h1, rds.dkoRaw_apply]
      calc
        (∑ k : ι, D i k * h k (rds.transferOp (ℓ • Δt) π))
          = ∑ k : ι, D i k * dkoMultiStepPred D h ℓ k π := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← rds.dkoRaw_apply (ℓ • Δt) (h k) π, ih k π]
        _ = dkoMultiStepPred D h (ℓ + 1) i π := (dkoMultiStepPred_succ D h ℓ i π).symm

/-- `Fin n`-indexed specialization of exact multi-step DKO matrix-power prediction:
`rds.dkoRaw (ℓ • Δt) (h i) π = ∑ k : Fin n, (D ^ ℓ) i k * h k π`. -/
theorem dkoRaw_nsmul_eq_pow_mulVec {T Ω M : Type*} [AddCommMonoid T] [Preorder T]
    [IsOrderedAddMonoid T] [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace M]
    {n : ℕ} (rds : RandomDynamicalSystem T Ω M) [IsMarkovRDS rds]
    {Δt : T} (hΔt : 0 ≤ Δt) {h : Fin n → ProbabilityMeasure M → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ}
    (hinv : ∀ i π, rds.dkoRaw Δt (h i) π = ∑ k : Fin n, D i k * h k π)
    (ℓ : ℕ) (i : Fin n) (π : ProbabilityMeasure M) :
    rds.dkoRaw (ℓ • Δt) (h i) π = ∑ k : Fin n, (D ^ ℓ) i k * h k π := by
  rw [dkoRaw_nsmul_eq_dkoMultiStepPred rds hΔt hinv ℓ i π, dkoMultiStepPred_apply]

/-- Weighted linear-combination corollary of multi-step exactness: on a `dkoRaw Δt`-invariant
subspace represented by `D`, the `ℓ`-step DKO evolution of `∑ i, w i * h i π` equals
`(w ᵥ* (D ^ ℓ)) ⬝ᵥ fun k ↦ h k π`. -/
theorem dkoRaw_nsmul_sum_mul_eq_vecMul_pow {T Ω M ι : Type*} [AddCommMonoid T] [Preorder T]
    [IsOrderedAddMonoid T] [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace M]
    [Fintype ι] [DecidableEq ι] (rds : RandomDynamicalSystem T Ω M) [IsMarkovRDS rds]
    {Δt : T} (hΔt : 0 ≤ Δt) {h : ι → ProbabilityMeasure M → ℝ} {D : Matrix ι ι ℝ}
    (hinv : ∀ i π, rds.dkoRaw Δt (h i) π = ∑ k : ι, D i k * h k π)
    (w : ι → ℝ) (ℓ : ℕ) (π : ProbabilityMeasure M) :
    rds.dkoRaw (ℓ • Δt) (fun μ ↦ ∑ i : ι, w i * h i μ) π =
      (w ᵥ* (D ^ ℓ)) ⬝ᵥ fun k ↦ h k π := by
  rw [rds.dkoRaw_apply]
  calc
    (∑ i : ι, w i * h i (rds.transferOp (ℓ • Δt) π))
      = ∑ i : ι, w i * dkoMultiStepPred D h ℓ i π := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← rds.dkoRaw_apply (ℓ • Δt) (h i) π,
          dkoRaw_nsmul_eq_dkoMultiStepPred rds hΔt hinv ℓ i π]
    _ = (w ᵥ* (D ^ ℓ)) ⬝ᵥ fun k ↦ h k π := sum_mul_dkoMultiStepPred w D h ℓ π

/-- Spatial mean-square prediction error on `[-2, 2] ⊆ ℝ` comparing the ground-truth Dirac DKO
evaluations `rds.dkoRaw t (h i) (diracProba x)` against predicted profiles `f i t x`. -/
noncomputable def dkoPredictionMSE {T Ω : Type*} [AddCommMonoid T] [Preorder T]
    [MeasurableSpace T] [MeasurableSpace Ω] {n : ℕ}
    (rds : RandomDynamicalSystem T Ω ℝ) (h : Fin n → ProbabilityMeasure ℝ → ℝ)
    (f : Fin n → T → ℝ → ℝ) (t : T) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x in Set.Icc (-2 : ℝ) 2,
    (rds.dkoRaw t (h i) (diracProba x) - f i t x) ^ 2

/-- Definitional unfolding of `dkoPredictionMSE`. -/
theorem dkoPredictionMSE_def {T Ω : Type*} [AddCommMonoid T] [Preorder T]
    [MeasurableSpace T] [MeasurableSpace Ω] {n : ℕ}
    (rds : RandomDynamicalSystem T Ω ℝ) (h : Fin n → ProbabilityMeasure ℝ → ℝ)
    (f : Fin n → T → ℝ → ℝ) (t : T) :
    dkoPredictionMSE rds h f t =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x in Set.Icc (-2 : ℝ) 2,
        (rds.dkoRaw t (h i) (diracProba x) - f i t x) ^ 2 := by rfl

/-- Nonnegativity of the spatial mean-square prediction error `dkoPredictionMSE`. -/
theorem dkoPredictionMSE_nonneg {T Ω : Type*} [AddCommMonoid T] [Preorder T]
    [MeasurableSpace T] [MeasurableSpace Ω] {n : ℕ}
    (rds : RandomDynamicalSystem T Ω ℝ) (h : Fin n → ProbabilityMeasure ℝ → ℝ)
    (f : Fin n → T → ℝ → ℝ) (t : T) :
    0 ≤ dkoPredictionMSE rds h f t := by
  rw [dkoPredictionMSE_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) <|
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg _

/-- On a `dkoRaw Δt`-invariant subspace represented by `D`, the multi-step matrix-power predictor
achieves identically zero spatial mean-square error at all horizons `ℓ • Δt`. -/
theorem dkoPredictionMSE_multiStepPred_eq_zero {T Ω : Type*} [AddCommMonoid T] [Preorder T]
    [IsOrderedAddMonoid T] [MeasurableSpace T] [MeasurableSpace Ω] {n : ℕ}
    (rds : RandomDynamicalSystem T Ω ℝ) [IsMarkovRDS rds] {Δt : T} (hΔt : 0 ≤ Δt)
    {h : Fin n → ProbabilityMeasure ℝ → ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hinv : ∀ i π, rds.dkoRaw Δt (h i) π = ∑ k : Fin n, D i k * h k π) (ℓ : ℕ) :
    dkoPredictionMSE rds h
      (fun i _ x ↦ dkoMultiStepPred D h ℓ i (diracProba x)) (ℓ • Δt) = 0 := by
  rw [dkoPredictionMSE_def]
  have hzero (i : Fin n) (x : ℝ) :
      (rds.dkoRaw (ℓ • Δt) (h i) (diracProba x) -
        dkoMultiStepPred D h ℓ i (diracProba x)) ^ 2 = 0 := by
    rw [dkoRaw_nsmul_eq_dkoMultiStepPred rds hΔt hinv ℓ i (diracProba x), sub_self, sq]
    ring
  simp_rw [hzero]
  simp

end MultiStepPrediction

/-! ### 3. Upper-Triangular Quadratic Basis (`90` Observables) and Selection Vectors -/

/-- Upper-triangular index pairs `(i, j) ∈ Fin r × Fin r` satisfying `i ≤ j`, including the
diagonal pairs `(i, i)`. -/
abbrev UpperTriPairs (r : ℕ) : Type :=
  {p : Fin r × Fin r // p.1 ≤ p.2}

/-- Diagonal embedding `i ↦ ⟨(i, i), le_rfl⟩` into `UpperTriPairs r`. -/
def UpperTriPairs.diag {r : ℕ} (i : Fin r) : UpperTriPairs r :=
  ⟨(i, i), le_rfl⟩

/-- Definitional unfolding of `UpperTriPairs.diag`. -/
theorem UpperTriPairs.diag_def {r : ℕ} (i : Fin r) :
    UpperTriPairs.diag i = ⟨(i, i), le_rfl⟩ := by rfl

/-- Injectivity of the diagonal embedding `UpperTriPairs.diag`. -/
theorem UpperTriPairs.diag_injective {r : ℕ} :
    Function.Injective (UpperTriPairs.diag (r := r)) := by
  intro i j h
  exact (Prod.mk.inj (Subtype.mk.inj h)).1

/-- Exact cardinality `r * (r + 1) / 2` of the upper-triangular index set `UpperTriPairs r`. -/
theorem card_upperTriPairs (r : ℕ) :
    Fintype.card (UpperTriPairs r) = r * (r + 1) / 2 := by
  let upper : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let lower : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  have hcard_upper : Fintype.card (UpperTriPairs r) = upper.card := by
    simpa [upper] using Fintype.card_subtype (fun p : Fin r × Fin r ↦ p.1 ≤ p.2)
  have hswap : lower = upper.map (Equiv.prodComm (Fin r) (Fin r)).toEmbedding := by
    ext ⟨i, j⟩
    simp [upper, lower]
  have hcard_lower : lower.card = upper.card := by
    rw [hswap, Finset.card_map]
  have hunion : upper ∪ lower = Finset.univ := by
    ext ⟨i, j⟩
    simp [upper, lower, le_total]
  have hinter : upper ∩ lower = Finset.univ.image (fun i : Fin r ↦ (i, i)) := by
    ext ⟨i, j⟩
    simp only [upper, lower, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨hij, hji⟩ ↦ ⟨i, rfl, le_antisymm hij hji⟩,
      fun ⟨k, hk₁, hk₂⟩ ↦ ⟨hk₁ ▸ hk₂ ▸ le_rfl, hk₁ ▸ hk₂ ▸ le_rfl⟩⟩
  have hcard_inter : (upper ∩ lower).card = r := by
    rw [hinter, Finset.card_image_of_injective _ fun i j h ↦ (Prod.mk.inj h).1,
      Finset.card_univ, Fintype.card_fin]
  have hcard_union : (upper ∪ lower).card = r * r := by
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hsum := Finset.card_union_add_card_inter upper lower
  rw [hcard_union, hcard_inter, hcard_lower] at hsum
  have htwo : 2 * upper.card = r * (r + 1) := by
    have hexpand : r * (r + 1) = r * r + r := by ring
    omega
  rw [hcard_upper, ← htwo, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- Cardinality of the combined upper-triangular pair index `UpperTriPairs r ⊕ UpperTriPairs r`. -/
theorem card_upperTriPairs_sum (r : ℕ) :
    Fintype.card (UpperTriPairs r ⊕ UpperTriPairs r) = 2 * (r * (r + 1) / 2) := by
  rw [Fintype.card_sum, card_upperTriPairs, two_mul]

/-- For `r = 9`, `UpperTriPairs 9` has exact cardinality `45`. -/
theorem card_upperTriPairs_nine : Fintype.card (UpperTriPairs 9) = 45 := by
  rw [card_upperTriPairs]

/-- For `r = 9`, the combined quadratic variance basis index `UpperTriPairs 9 ⊕ UpperTriPairs 9`
has exact cardinality `90`. -/
theorem card_upperTriPairs_sum_nine :
    Fintype.card (UpperTriPairs 9 ⊕ UpperTriPairs 9) = 90 := by
  rw [card_upperTriPairs_sum]

section VarianceBasis

variable {M : Type*} [MeasurableSpace M] [TopologicalSpace M] [OpensMeasurableSpace M]

/-- Linear product DKO observable $p_{ij}(\pi) = \int_M \hat{h}_i(x)\hat{h}_j(x)\,d\pi(x)$ indexed
by an upper-triangular pair `p : UpperTriPairs r`. -/
noncomputable def varianceBasisP {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) (p : UpperTriPairs r) :
    DKOObservable M :=
  linearDKOObservable (ĥ p.1.1 * ĥ p.1.2)

/-- Unfolding identity for `varianceBasisP`. -/
theorem varianceBasisP_def {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) (p : UpperTriPairs r) :
    varianceBasisP ĥ p = linearDKOObservable (ĥ p.1.1 * ĥ p.1.2) := by rfl

/-- Pointwise integral evaluation of `varianceBasisP`. -/
@[simp, grind =]
theorem varianceBasisP_apply {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) (p : UpperTriPairs r)
    (π : ProbabilityMeasure M) :
    varianceBasisP ĥ p π = ∫ x, ĥ p.1.1 x * ĥ p.1.2 x ∂(π : Measure M) := by
  simp [varianceBasisP_def]

/-- Quadratic product DKO observable
$q_{ij}(\pi) = (\int_M \hat{h}_i\,d\pi)(\int_M \hat{h}_j\,d\pi)$ indexed by an upper-triangular
pair `p : UpperTriPairs r`. -/
noncomputable def varianceBasisQ {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) (p : UpperTriPairs r) :
    DKOObservable M :=
  linearDKOObservable (ĥ p.1.1) * linearDKOObservable (ĥ p.1.2)

/-- Unfolding identity for `varianceBasisQ`. -/
theorem varianceBasisQ_def {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) (p : UpperTriPairs r) :
    varianceBasisQ ĥ p = linearDKOObservable (ĥ p.1.1) * linearDKOObservable (ĥ p.1.2) := by rfl

/-- Pointwise evaluation of `varianceBasisQ`. -/
@[simp, grind =]
theorem varianceBasisQ_apply {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) (p : UpperTriPairs r)
    (π : ProbabilityMeasure M) :
    varianceBasisQ ĥ p π =
      (∫ x, ĥ p.1.1 x ∂(π : Measure M)) * (∫ x, ĥ p.1.2 x ∂(π : Measure M)) := by
  simp [varianceBasisQ_def]

/-- Combined upper-triangular quadratic DKO basis `Sum.elim (varianceBasisP ĥ) (varianceBasisQ ĥ)`
of size `2 * (r * (r + 1) / 2)` (`90` observables when `r = 9`). -/
noncomputable def varianceUpperBasis {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) :
    UpperTriPairs r ⊕ UpperTriPairs r → DKOObservable M :=
  Sum.elim (varianceBasisP ĥ) (varianceBasisQ ĥ)

/-- Unfolding identity for `varianceUpperBasis`. -/
theorem varianceUpperBasis_def {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) :
    varianceUpperBasis ĥ = Sum.elim (varianceBasisP ĥ) (varianceBasisQ ĥ) := by rfl

/-- Left-summand evaluation of `varianceUpperBasis` yields `varianceBasisP`. -/
@[simp, grind =]
theorem varianceUpperBasis_inl {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) (p : UpperTriPairs r) :
    varianceUpperBasis ĥ (Sum.inl p) = varianceBasisP ĥ p := by rfl

/-- Right-summand evaluation of `varianceUpperBasis` yields `varianceBasisQ`. -/
@[simp, grind =]
theorem varianceUpperBasis_inr {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) (p : UpperTriPairs r) :
    varianceUpperBasis ĥ (Sum.inr p) = varianceBasisQ ĥ p := by rfl

/-- Subspace of `DKOObservable M` spanned by the upper-triangular basis `varianceUpperBasis ĥ`. -/
noncomputable def varianceUpperSubspace {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) :
    Submodule ℝ (DKOObservable M) :=
  Submodule.span ℝ (Set.range (varianceUpperBasis ĥ))

/-- Unfolding identity for `varianceUpperSubspace`. -/
theorem varianceUpperSubspace_def {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) :
    varianceUpperSubspace ĥ = Submodule.span ℝ (Set.range (varianceUpperBasis ĥ)) := by rfl

/-- Every `varianceUpperSubspace ĥ` lies inside the continuous quadratic observable space
`H2Cont M`. -/
theorem varianceUpperSubspace_le_H2Cont {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) :
    varianceUpperSubspace ĥ ≤ H2Cont M := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p | p, rfl⟩
  · exact H1Cont_le_H2Cont M (mem_H1Cont_iff.mpr ⟨ĥ p.1.1 * ĥ p.1.2, rfl⟩)
  · exact mul_linearDKOObservable_mem_H2Cont (ĥ p.1.1) (ĥ p.1.2)

/-- For every weight vector `α : Fin r → ℝ`, the distributional variance of `∑ i, α i • ĥ i`
belongs to `varianceUpperSubspace ĥ`. -/
theorem varianceObservable_sum_mem_varianceUpperSubspace {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ))
    (α : Fin r → ℝ) :
    varianceObservable (∑ i, α i • ĥ i) ∈ varianceUpperSubspace ĥ := by
  refine Submodule.span_mono ?_ (varianceObservable_sum_mem_span_le ĥ α)
  rintro h (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
  · exact ⟨Sum.inl ⟨(i, j), hij⟩, rfl⟩
  · exact ⟨Sum.inr ⟨(i, j), hij⟩, rfl⟩

/-- Diagonal variance selection weight vector `w_i` on `UpperTriPairs r ⊕ UpperTriPairs r`, taking
`+1` on the diagonal `p_{ii}` entry, `-1` on the diagonal `q_{ii}` entry, and `0` elsewhere. -/
def varianceSelectionWeights {r : ℕ} (i : Fin r)
    (idx : UpperTriPairs r ⊕ UpperTriPairs r) : ℝ :=
  if idx = Sum.inl (UpperTriPairs.diag i) then 1
  else if idx = Sum.inr (UpperTriPairs.diag i) then -1
  else 0

/-- Unfolding identity for `varianceSelectionWeights`. -/
theorem varianceSelectionWeights_def {r : ℕ} (i : Fin r)
    (idx : UpperTriPairs r ⊕ UpperTriPairs r) :
    varianceSelectionWeights i idx =
      if idx = Sum.inl (UpperTriPairs.diag i) then 1
      else if idx = Sum.inr (UpperTriPairs.diag i) then -1
      else 0 := by rfl

/-- At `Sum.inl (UpperTriPairs.diag i)`, `varianceSelectionWeights i` evaluates to `1`. -/
@[simp, grind =]
theorem varianceSelectionWeights_inl_diag {r : ℕ} (i : Fin r) :
    varianceSelectionWeights i (Sum.inl (UpperTriPairs.diag i)) = 1 := by
  simp [varianceSelectionWeights_def]

/-- At `Sum.inr (UpperTriPairs.diag i)`, `varianceSelectionWeights i` evaluates to `-1`. -/
@[simp, grind =]
theorem varianceSelectionWeights_inr_diag {r : ℕ} (i : Fin r) :
    varianceSelectionWeights i (Sum.inr (UpperTriPairs.diag i)) = -1 := by
  simp [varianceSelectionWeights_def]

/-- Off the `i`-th diagonal entries, `varianceSelectionWeights i` vanishes. -/
theorem varianceSelectionWeights_eq_zero_of_ne {r : ℕ} {i : Fin r}
    {idx : UpperTriPairs r ⊕ UpperTriPairs r}
    (h₁ : idx ≠ Sum.inl (UpperTriPairs.diag i))
    (h₂ : idx ≠ Sum.inr (UpperTriPairs.diag i)) :
    varianceSelectionWeights i idx = 0 := by
  simp [varianceSelectionWeights_def, h₁, h₂]

/-- Pairing `varianceSelectionWeights i` with `varianceUpperBasis ĥ` recovers the exact individual
variance observable `varianceObservable (ĥ i)`. -/
theorem sum_varianceSelectionWeights_smul {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) (i : Fin r) :
    (∑ idx : UpperTriPairs r ⊕ UpperTriPairs r,
      varianceSelectionWeights i idx • varianceUpperBasis ĥ idx) =
      varianceObservable (ĥ i) := by
  rw [Fintype.sum_sum_type]
  have hleft :
      (∑ p : UpperTriPairs r,
        varianceSelectionWeights i (Sum.inl p) • varianceUpperBasis ĥ (Sum.inl p)) =
        linearDKOObservable (ĥ i * ĥ i) := by
    rw [Finset.sum_eq_single (UpperTriPairs.diag i)]
    · rw [varianceSelectionWeights_inl_diag, one_smul, varianceUpperBasis_inl, varianceBasisP_def]
      rfl
    · intro p _ hp
      have hne₁ : (Sum.inl p : UpperTriPairs r ⊕ UpperTriPairs r) ≠
          Sum.inl (UpperTriPairs.diag i) := fun h ↦ hp (Sum.inl.inj h)
      have hne₂ : (Sum.inl p : UpperTriPairs r ⊕ UpperTriPairs r) ≠
          Sum.inr (UpperTriPairs.diag i) := Sum.inl_ne_inr
      rw [varianceSelectionWeights_eq_zero_of_ne hne₁ hne₂, zero_smul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hright :
      (∑ p : UpperTriPairs r,
        varianceSelectionWeights i (Sum.inr p) • varianceUpperBasis ĥ (Sum.inr p)) =
        -(linearDKOObservable (ĥ i) * linearDKOObservable (ĥ i)) := by
    rw [Finset.sum_eq_single (UpperTriPairs.diag i)]
    · rw [varianceSelectionWeights_inr_diag, neg_one_smul, varianceUpperBasis_inr,
        varianceBasisQ_def]
      rfl
    · intro p _ hp
      have hne₁ : (Sum.inr p : UpperTriPairs r ⊕ UpperTriPairs r) ≠
          Sum.inl (UpperTriPairs.diag i) := Sum.inr_ne_inl
      have hne₂ : (Sum.inr p : UpperTriPairs r ⊕ UpperTriPairs r) ≠
          Sum.inr (UpperTriPairs.diag i) := fun h ↦ hp (Sum.inr.inj h)
      rw [varianceSelectionWeights_eq_zero_of_ne hne₁ hne₂, zero_smul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hleft, hright, ← sub_eq_add_neg, ← varianceObservable_def]

/-- Evaluating `rds.dkoRaw t` on the `w_i`-weighted basis combination at a Dirac initial measure
`diracProba x` yields the conditional state-observable variance
$\mathrm{Var}_{\omega \sim p}[\hat{h}_i(\Phi_t(\omega, x))]$. -/
theorem dkoRaw_sum_varianceSelectionWeights_dirac {T Ω : Type*} [AddCommMonoid T] [Preorder T]
    [MeasurableSpace T] [MeasurableSpace Ω] (rds : RandomDynamicalSystem T Ω M) (t : T)
    {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) (i : Fin r) (x : M) :
    rds.dkoRaw t
      (⇑(∑ idx : UpperTriPairs r ⊕ UpperTriPairs r,
        varianceSelectionWeights i idx • varianceUpperBasis ĥ idx))
      (diracProba x) =
      ProbabilityTheory.variance (fun ω ↦ ĥ i (rds.Φ t ω x)) (rds.p : Measure Ω) := by
  rw [sum_varianceSelectionWeights_smul ĥ i, coe_varianceObservable]
  exact dkoRaw_varianceObservable_dirac rds t (isBoundedMeasurable_bcf (ĥ i)) x

/-- Multi-step matrix-vector conditional variance formula: when `varianceUpperBasis ĥ` spans a
`dkoRaw Δt`-invariant subspace of a Markov RDS with representation matrix `D`, repeatedly
multiplying `varianceSelectionWeights i` by `D` (`varianceSelectionWeights i ᵥ* D ^ ℓ`) and
evaluating against `varianceUpperBasis ĥ · (diracProba x)` computes the exact conditional variance
at time `ℓ • Δt`. -/
theorem vecMul_pow_varianceSelectionWeights_dirac {T Ω : Type*} [AddCommMonoid T] [Preorder T]
    [IsOrderedAddMonoid T] [MeasurableSpace T] [MeasurableSpace Ω]
    (rds : RandomDynamicalSystem T Ω M) [IsMarkovRDS rds] {Δt : T} (hΔt : 0 ≤ Δt)
    {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ))
    {D : Matrix (UpperTriPairs r ⊕ UpperTriPairs r) (UpperTriPairs r ⊕ UpperTriPairs r) ℝ}
    (hinv : ∀ idx π, rds.dkoRaw Δt (varianceUpperBasis ĥ idx) π =
      ∑ k, D idx k * varianceUpperBasis ĥ k π)
    (ℓ : ℕ) (i : Fin r) (x : M) :
    ((varianceSelectionWeights i ᵥ* (D ^ ℓ)) ⬝ᵥ
      fun idx ↦ varianceUpperBasis ĥ idx (diracProba x)) =
      ProbabilityTheory.variance (fun ω ↦ ĥ i (rds.Φ (ℓ • Δt) ω x)) (rds.p : Measure Ω) := by
  rw [← dkoRaw_nsmul_sum_mul_eq_vecMul_pow rds hΔt hinv (varianceSelectionWeights i) ℓ
    (diracProba x)]
  have hcoe :
      (fun μ : ProbabilityMeasure M ↦
        ∑ idx : UpperTriPairs r ⊕ UpperTriPairs r,
          varianceSelectionWeights i idx * varianceUpperBasis ĥ idx μ) =
        ⇑(∑ idx : UpperTriPairs r ⊕ UpperTriPairs r,
          varianceSelectionWeights i idx • varianceUpperBasis ĥ idx) := by
    ext μ
    simp
  rw [hcoe]
  exact dkoRaw_sum_varianceSelectionWeights_dirac rds (ℓ • Δt) ĥ i x

end VarianceBasis

/-! ### 4. Midpoint Defect Functional and Counterexample to the Strict `i < j` Index Bound -/

/-- Strictly upper-triangular index pairs `(i, j) ∈ Fin r × Fin r` satisfying `i < j` (omitting all
diagonal pairs `i = j`). -/
abbrev StrictUpperTriPairs (r : ℕ) : Type :=
  {p : Fin r × Fin r // p.1 < p.2}

/-- Exact cardinality `r * (r - 1) / 2` of the strict off-diagonal index set
`StrictUpperTriPairs r`. -/
theorem card_strictUpperTriPairs (r : ℕ) :
    Fintype.card (StrictUpperTriPairs r) = r * (r - 1) / 2 := by
  let strictSet : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 < p.2
  let diagSet : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 = p.2
  let upperSet : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  have hcard_strict : Fintype.card (StrictUpperTriPairs r) = strictSet.card := by
    simpa [strictSet] using Fintype.card_subtype (fun p : Fin r × Fin r ↦ p.1 < p.2)
  have hcard_upper : upperSet.card = r * (r + 1) / 2 := by
    rw [← card_upperTriPairs r]
    simpa [upperSet] using (Fintype.card_subtype (fun p : Fin r × Fin r ↦ p.1 ≤ p.2)).symm
  have hdisj : Disjoint strictSet diagSet := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hlt heq
    simp only [strictSet, diagSet, Finset.mem_filter, Finset.mem_univ, true_and] at hlt heq
    exact hlt.ne heq
  have hunion : strictSet ∪ diagSet = upperSet := by
    ext ⟨i, j⟩
    simp [strictSet, diagSet, upperSet, le_iff_lt_or_eq]
  have hdiag_img : diagSet = Finset.univ.image (fun i : Fin r ↦ (i, i)) := by
    ext ⟨i, j⟩
    simp only [diagSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.mk.injEq]
    exact ⟨fun hij ↦ ⟨i, rfl, hij⟩, fun ⟨k, hk₁, hk₂⟩ ↦ hk₁.symm.trans hk₂⟩
  have hcard_diag : diagSet.card = r := by
    rw [hdiag_img, Finset.card_image_of_injective _ fun i j h ↦ (Prod.mk.inj h).1,
      Finset.card_univ, Fintype.card_fin]
  have hadd : strictSet.card + diagSet.card = r * (r + 1) / 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard_upper]
  rw [hcard_diag] at hadd
  rw [hcard_strict]
  cases r with
  | zero => omega
  | succ m =>
      have hmul : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) := by
        rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
        · have heq : (m + 1) * (m + 2) = 2 * (k * (m + 2)) := by
            rw [hk]
            ring
          rw [heq, Nat.mul_div_right _ (by decide : 0 < 2)]
        · have hm2 : m + 2 = 2 * (k + 1) := by omega
          have heq : (m + 1) * (m + 2) = 2 * ((m + 1) * (k + 1)) := by
            rw [hm2]
            ring
          rw [heq, Nat.mul_div_right _ (by decide : 0 < 2)]
      have htwo_strict : 2 * strictSet.card = (m + 1) * m := by
        have h2 := congrArg (2 * ·) hadd
        have hexpand : (m + 1) * (m + 2) = (m + 1) * m + 2 * (m + 1) := by ring
        have hm12 : m + 1 + 1 = m + 2 := rfl
        rw [mul_add, hm12, hmul, hexpand] at h2
        omega
      rw [Nat.add_sub_cancel, ← htwo_strict, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- For `r = 9`, `StrictUpperTriPairs 9 ⊕ StrictUpperTriPairs 9` has cardinality `72` (strictly
fewer than the `90` upper-triangular pairs). -/
theorem card_strictUpperTriPairs_sum_nine :
    Fintype.card (StrictUpperTriPairs 9 ⊕ StrictUpperTriPairs 9) = 72 := by
  rw [Fintype.card_sum, card_strictUpperTriPairs]

/-- Strict off-diagonal quadratic subspace spanned by `linearDKOObservable (ĥ i * ĥ j)` and
`linearDKOObservable (ĥ i) * linearDKOObservable (ĥ j)` over strict pairs `i < j`. -/
noncomputable def strictOffDiagVarianceSubspace {M : Type*} [MeasurableSpace M]
    [TopologicalSpace M] [OpensMeasurableSpace M] {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) :
    Submodule ℝ (DKOObservable M) :=
  Submodule.span ℝ
    ({h | ∃ i j : Fin r, i < j ∧ h = linearDKOObservable (ĥ i * ĥ j)} ∪
      {h | ∃ i j : Fin r, i < j ∧ h = linearDKOObservable (ĥ i) * linearDKOObservable (ĥ j)})

/-- Unfolding identity for `strictOffDiagVarianceSubspace`. -/
theorem strictOffDiagVarianceSubspace_def {M : Type*} [MeasurableSpace M]
    [TopologicalSpace M] [OpensMeasurableSpace M] {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) :
    strictOffDiagVarianceSubspace ĥ =
      Submodule.span ℝ
        ({h | ∃ i j : Fin r, i < j ∧ h = linearDKOObservable (ĥ i * ĥ j)} ∪
          {h | ∃ i j : Fin r, i < j ∧
            h = linearDKOObservable (ĥ i) * linearDKOObservable (ĥ j)}) := by rfl

/-- Equivalence with the combined generator form
`span {α • p_{ij} + β • q_{ij} | α, β ∈ ℝ, i < j}`: spanning two-term combinations over `i < j`
yields the exact subspace `strictOffDiagVarianceSubspace ĥ`. -/
theorem strictOffDiagVarianceSubspace_eq_span_combo {M : Type*} [MeasurableSpace M]
    [TopologicalSpace M] [OpensMeasurableSpace M] {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) :
    strictOffDiagVarianceSubspace ĥ =
      Submodule.span ℝ
        {h | ∃ (i j : Fin r) (α β : ℝ), i < j ∧
          h = α • linearDKOObservable (ĥ i * ĥ j) +
            β • (linearDKOObservable (ĥ i) * linearDKOObservable (ĥ j))} := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro h (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · refine Submodule.subset_span ⟨i, j, 1, 0, hij, ?_⟩
      simp
    · refine Submodule.subset_span ⟨i, j, 0, 1, hij, ?_⟩
      simp
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, j, α, β, hij, rfl⟩
    exact Submodule.add_mem _
      (Submodule.smul_mem _ α (Submodule.subset_span (Or.inl ⟨i, j, hij, rfl⟩)))
      (Submodule.smul_mem _ β (Submodule.subset_span (Or.inr ⟨i, j, hij, rfl⟩)))

/-- Inclusion `strictOffDiagVarianceSubspace ĥ ≤ varianceUpperSubspace ĥ`. -/
theorem strictOffDiagVarianceSubspace_le_varianceUpperSubspace {M : Type*} [MeasurableSpace M]
    [TopologicalSpace M] [OpensMeasurableSpace M] {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ)) :
    strictOffDiagVarianceSubspace ĥ ≤ varianceUpperSubspace ĥ := by
  refine Submodule.span_le.mpr ?_
  rintro h (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
  · exact Submodule.subset_span ⟨Sum.inl ⟨(i, j), hij.le⟩, rfl⟩
  · exact Submodule.subset_span ⟨Sum.inr ⟨(i, j), hij.le⟩, rfl⟩

private theorem toReal_inv_two_ennreal : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by
  rw [ENNReal.toReal_inv]
  norm_num

section QuadDefect

variable {M : Type*} [MeasurableSpace M] [TopologicalSpace M] [OpensMeasurableSpace M]

/-- Second-difference midpoint convexity defect
$f(\tfrac{1}{2}\pi_1 + \tfrac{1}{2}\pi_2) - \tfrac{1}{2}(f(\pi_1) + f(\pi_2))$ of a DKO observable
`f` across two probability measures `π₁, π₂`. -/
noncomputable def quadDefect (f : DKOObservable M) (π₁ π₂ : ProbabilityMeasure M) : ℝ :=
  f (ProbabilityMeasure.convexComb ENNReal.inv_two_add_inv_two π₁ π₂) - (f π₁ + f π₂) / 2

/-- Unfolding identity for `quadDefect`. -/
theorem quadDefect_def (f : DKOObservable M) (π₁ π₂ : ProbabilityMeasure M) :
    quadDefect f π₁ π₂ =
      f (ProbabilityMeasure.convexComb ENNReal.inv_two_add_inv_two π₁ π₂) -
        (f π₁ + f π₂) / 2 := by rfl

/-- `quadDefect` bundled as an `ℝ`-linear functional `DKOObservable M →ₗ[ℝ] ℝ` at fixed
probability measures `π₁, π₂`. -/
noncomputable def quadDefectLM (π₁ π₂ : ProbabilityMeasure M) : DKOObservable M →ₗ[ℝ] ℝ where
  toFun f := quadDefect f π₁ π₂
  map_add' f₁ f₂ := by
    simp only [quadDefect_def, FunLike.coe_add, Pi.add_apply]
    ring
  map_smul' c f := by
    simp only [quadDefect_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Evaluation of `quadDefectLM` agrees with `quadDefect`. -/
@[simp, grind =]
theorem quadDefectLM_apply (π₁ π₂ : ProbabilityMeasure M) (f : DKOObservable M) :
    quadDefectLM π₁ π₂ f = quadDefect f π₁ π₂ := by rfl

/-- `quadDefect` vanishes identically on every linear DKO observable `linearDKOObservable g` by
midpoint affinity of expectation. -/
@[simp]
theorem quadDefect_linearDKOObservable (g : M →ᵇ ℝ) (π₁ π₂ : ProbabilityMeasure M) :
    quadDefect (linearDKOObservable g) π₁ π₂ = 0 := by
  rw [quadDefect_def]
  have hmid :
      linearDKOObservable g (ProbabilityMeasure.convexComb ENNReal.inv_two_add_inv_two π₁ π₂) =
        (1 / 2 : ℝ) * linearDKOObservable g π₁ + (1 / 2 : ℝ) * linearDKOObservable g π₂ := by
    simpa only [coe_linearDKOObservable, toReal_inv_two_ennreal, RCLike.ofReal_real_eq_id,
      id_eq] using
      linearObservable_convexComb ENNReal.inv_two_add_inv_two (isBoundedMeasurable_bcf g) π₁ π₂
  rw [hmid]
  ring

/-- On a pairwise product `linearDKOObservable g₁ * linearDKOObservable g₂`, `quadDefect` equals
`-(linearDKOObservable g₁ π₁ - linearDKOObservable g₁ π₂) *
  (linearDKOObservable g₂ π₁ - linearDKOObservable g₂ π₂) / 4`. -/
theorem quadDefect_mul_linearDKOObservable (g₁ g₂ : M →ᵇ ℝ) (π₁ π₂ : ProbabilityMeasure M) :
    quadDefect (linearDKOObservable g₁ * linearDKOObservable g₂) π₁ π₂ =
      -(linearDKOObservable g₁ π₁ - linearDKOObservable g₁ π₂) *
        (linearDKOObservable g₂ π₁ - linearDKOObservable g₂ π₂) / 4 := by
  rw [quadDefect_def]
  have hmid₁ :
      linearDKOObservable g₁ (ProbabilityMeasure.convexComb ENNReal.inv_two_add_inv_two π₁ π₂) =
        (1 / 2 : ℝ) * linearDKOObservable g₁ π₁ + (1 / 2 : ℝ) * linearDKOObservable g₁ π₂ := by
    simpa only [coe_linearDKOObservable, toReal_inv_two_ennreal, RCLike.ofReal_real_eq_id,
      id_eq] using
      linearObservable_convexComb ENNReal.inv_two_add_inv_two (isBoundedMeasurable_bcf g₁) π₁ π₂
  have hmid₂ :
      linearDKOObservable g₂ (ProbabilityMeasure.convexComb ENNReal.inv_two_add_inv_two π₁ π₂) =
        (1 / 2 : ℝ) * linearDKOObservable g₂ π₁ + (1 / 2 : ℝ) * linearDKOObservable g₂ π₂ := by
    simpa only [coe_linearDKOObservable, toReal_inv_two_ennreal, RCLike.ofReal_real_eq_id,
      id_eq] using
      linearObservable_convexComb ENNReal.inv_two_add_inv_two (isBoundedMeasurable_bcf g₂) π₁ π₂
  change linearDKOObservable g₁ _ * linearDKOObservable g₂ _ -
      (linearDKOObservable g₁ π₁ * linearDKOObservable g₂ π₁ +
        linearDKOObservable g₁ π₂ * linearDKOObservable g₂ π₂) / 2 = _
  rw [hmid₁, hmid₂]
  ring

/-- On `varianceObservable g`, `quadDefect` evaluates to the nonnegative square
`(linearDKOObservable g π₁ - linearDKOObservable g π₂) ^ 2 / 4`. -/
theorem quadDefect_varianceObservable (g : M →ᵇ ℝ) (π₁ π₂ : ProbabilityMeasure M) :
    quadDefect (varianceObservable g) π₁ π₂ =
      (linearDKOObservable g π₁ - linearDKOObservable g π₂) ^ 2 / 4 := by
  rw [varianceObservable_def, ← quadDefectLM_apply, map_sub, quadDefectLM_apply, quadDefectLM_apply,
    quadDefect_linearDKOObservable, quadDefect_mul_linearDKOObservable]
  ring

/-- General midpoint-defect obstruction: if two probability measures `π₁, π₂` assign distinct
expectations to `ĥ i₀` while agreeing on `ĥ j` for every `j ≠ i₀`, then `quadDefect · π₁ π₂`
vanishes on the entire strict off-diagonal subspace `strictOffDiagVarianceSubspace ĥ` yet is
strictly positive on `varianceObservable (ĥ i₀)`; consequently
`varianceObservable (ĥ i₀) ∉ strictOffDiagVarianceSubspace ĥ`. -/
theorem varianceObservable_not_mem_strictOffDiag_of_sep {r : ℕ} (ĥ : Fin r → (M →ᵇ ℝ))
    (i₀ : Fin r) {π₁ π₂ : ProbabilityMeasure M}
    (hsep : linearDKOObservable (ĥ i₀) π₁ ≠ linearDKOObservable (ĥ i₀) π₂)
    (heq : ∀ j : Fin r, j ≠ i₀ → linearDKOObservable (ĥ j) π₁ = linearDKOObservable (ĥ j) π₂) :
    varianceObservable (ĥ i₀) ∉ strictOffDiagVarianceSubspace ĥ := by
  have hker : strictOffDiagVarianceSubspace ĥ ≤ LinearMap.ker (quadDefectLM π₁ π₂) := by
    refine Submodule.span_le.mpr ?_
    rintro f (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · change quadDefect (linearDKOObservable (ĥ i * ĥ j)) π₁ π₂ = 0
      exact quadDefect_linearDKOObservable _ _ _
    · change quadDefect (linearDKOObservable (ĥ i) * linearDKOObservable (ĥ j)) π₁ π₂ = 0
      rw [quadDefect_mul_linearDKOObservable]
      by_cases hi : i = i₀
      · have hj : j ≠ i₀ := fun hj ↦ hij.ne (hi.trans hj.symm)
        rw [heq j hj, sub_self, mul_zero, zero_div]
      · rw [heq i hi, sub_self, neg_zero, zero_mul, zero_div]
  intro hmem
  have hzero : quadDefect (varianceObservable (ĥ i₀)) π₁ π₂ = 0 := hker hmem
  rw [quadDefect_varianceObservable] at hzero
  have hpos : 0 < (linearDKOObservable (ĥ i₀) π₁ - linearDKOObservable (ĥ i₀) π₂) ^ 2 / 4 :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hsep)) (by norm_num)
  exact hpos.ne' hzero

end QuadDefect

section SeparatingMeasures

private theorem exists_finset_notMem_map_restrict_aux {M : Type*} :
    ∀ (n : ℕ) (W : Submodule ℝ (M → ℝ)) [FiniteDimensional ℝ W],
      Module.finrank ℝ W = n → ∀ {g : M → ℝ}, g ∉ W →
        ∃ S : Finset M,
          (fun x : S ↦ g x) ∉ W.map (LinearMap.funLeft ℝ ℝ (Subtype.val : S → M)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hFD hn g hg
    by_cases hbot : W = ⊥
    · subst hbot
      have hg_ne : g ≠ 0 := fun h0 ↦ hg (by simp [h0])
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hg_ne
      refine ⟨{x₀}, ?_⟩
      simp only [Submodule.map_bot, Submodule.mem_bot]
      intro h0
      exact hx₀ (congrFun h0 ⟨x₀, Finset.mem_singleton_self x₀⟩)
    · classical
      obtain ⟨w₀, hw₀W, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hw₀_ne
      let ev₀ : (M → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj x₀
      let K : Submodule ℝ W := (LinearMap.ker ev₀).comap W.subtype
      let W' : Submodule ℝ (M → ℝ) := K.map W.subtype
      have hW'_le : W' ≤ W := W.map_subtype_le K
      have hK_ne_top : K ≠ ⊤ := by
        intro htop
        have hmem : (⟨w₀, hw₀W⟩ : W) ∈ K := htop ▸ Submodule.mem_top
        exact hx₀ hmem
      have hfin_lt : Module.finrank ℝ W' < n := by
        have heq_rank : Module.finrank ℝ W' = Module.finrank ℝ K :=
          LinearEquiv.finrank_eq
            (K.equivMapOfInjective W.subtype Subtype.val_injective).symm
        rw [heq_rank, ← hn]
        exact Submodule.finrank_lt hK_ne_top
      let c : ℝ := g x₀ / w₀ x₀
      let g' : M → ℝ := g - c • w₀
      have hg'_notMem_W : g' ∉ W := by
        intro hmem
        have hg_eq : g = g' + c • w₀ := (sub_add_cancel g (c • w₀)).symm
        exact hg (hg_eq ▸ W.add_mem hmem (W.smul_mem c hw₀W))
      have hg'_notMem_W' : g' ∉ W' := fun hmem ↦ hg'_notMem_W (hW'_le hmem)
      obtain ⟨S', hS'⟩ := ih (Module.finrank ℝ W') hfin_lt W' rfl hg'_notMem_W'
      refine ⟨insert x₀ S', ?_⟩
      rintro ⟨w, hwW, hw_eq⟩
      have hwx₀ : w x₀ = g x₀ :=
        congrFun hw_eq ⟨x₀, Finset.mem_insert_self x₀ S'⟩
      let w' : M → ℝ := w - c • w₀
      have hw'W : w' ∈ W := W.sub_mem hwW (W.smul_mem c hw₀W)
      have hw'x₀ : w' x₀ = 0 := by
        change w x₀ - (g x₀ / w₀ x₀) * w₀ x₀ = 0
        rw [hwx₀, div_mul_cancel₀ (g x₀) hx₀, sub_self]
      have hw'W' : w' ∈ W' := ⟨⟨w', hw'W⟩, hw'x₀, rfl⟩
      apply hS'
      refine ⟨w', hw'W', ?_⟩
      ext ⟨y, hy⟩
      have hwy : w y = g y :=
        congrFun hw_eq ⟨y, Finset.mem_insert_of_mem hy⟩
      change w y - c * w₀ y = g y - c * w₀ y
      rw [hwy]

private theorem exists_finset_weights_separating {M : Type*} {W : Submodule ℝ (M → ℝ)}
    [FiniteDimensional ℝ W] {g : M → ℝ} (hg : g ∉ W) :
    ∃ (S : Finset M) (v : S → ℝ),
      (∀ w ∈ W, ∑ x : S, v x * w x = 0) ∧ ∑ x : S, v x * g x ≠ 0 := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_notMem_map_restrict_aux (Module.finrank ℝ W) W rfl hg
  let res : (M → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.funLeft ℝ ℝ (Subtype.val : S → M)
  let U : Submodule ℝ (S → ℝ) := W.map res
  obtain ⟨φ, hφ_ne, hφ_bot⟩ := U.exists_dual_map_eq_bot_of_notMem hS inferInstance
  let v : S → ℝ := fun x ↦ φ (Pi.single x 1)
  have hφ_apply (f : S → ℝ) : φ f = ∑ x : S, v x * f x := by
    have hf_eq : f = ∑ x : S, f x • Pi.single x (1 : ℝ) := by
      ext y
      simp [Pi.single_apply]
    conv_lhs => rw [hf_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨S, v, ?_, ?_⟩
  · intro w hw
    have hmem : res w ∈ U := ⟨w, hw, rfl⟩
    have hzero : φ (res w) = 0 := by
      have hbot := Submodule.mem_bot (R := ℝ) |>.mp (hφ_bot ▸ Submodule.mem_map_of_mem hmem)
      exact hbot
    rwa [hφ_apply] at hzero
  · simpa only [hφ_apply] using hφ_ne

private theorem sum_smul_dirac_univ {M α : Type*} [MeasurableSpace M]
    (s : Finset α) (w : α → ℝ≥0∞) (pts : α → M) :
    (∑ a ∈ s, w a • (diracProba (pts a) : Measure M)) Set.univ = ∑ a ∈ s, w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, smul_apply, ih]
      simp

private theorem isFiniteMeasure_sum_smul_dirac {M α : Type*} [MeasurableSpace M]
    (s : Finset α) {w : α → ℝ≥0∞} (hw : ∀ a ∈ s, w a ≠ ∞) (pts : α → M) :
    IsFiniteMeasure (∑ a ∈ s, w a • (diracProba (pts a) : Measure M)) :=
  ⟨by
    rw [sum_smul_dirac_univ]
    exact ENNReal.sum_lt_top.mpr fun a ha ↦ (hw a ha).lt_top⟩

private theorem integral_sum_smul_dirac {M α : Type*} [MeasurableSpace M] [TopologicalSpace M]
    [OpensMeasurableSpace M] (s : Finset α) {w : α → ℝ≥0∞} (hw : ∀ a ∈ s, w a ≠ ∞)
    (pts : α → M) (f : M →ᵇ ℝ) :
    ∫ x, f x ∂(∑ a ∈ s, w a • (diracProba (pts a) : Measure M)) =
      ∑ a ∈ s, (w a).toReal * f (pts a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hwa : w a ≠ ∞ := hw a (Finset.mem_insert_self a s)
      have hws : ∀ b ∈ s, w b ≠ ∞ := fun b hb ↦ hw b (Finset.mem_insert_of_mem hb)
      let μ₁ : Measure M := w a • (diracProba (pts a) : Measure M)
      let μ₂ : Measure M := ∑ b ∈ s, w b • (diracProba (pts b) : Measure M)
      have hfin₁ : IsFiniteMeasure μ₁ := ⟨by simpa [μ₁, lt_top_iff_ne_top] using hwa⟩
      have hfin₂ : IsFiniteMeasure μ₂ := isFiniteMeasure_sum_smul_dirac s hws pts
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change ∫ x, f x ∂(μ₁ + μ₂) = (w a).toReal * f (pts a) + ∑ b ∈ s, (w b).toReal * f (pts b)
      rw [integral_add_measure ((isBoundedMeasurable_bcf f).integrable μ₁)
        ((isBoundedMeasurable_bcf f).integrable μ₂), ← ih hws]
      congr 1
      change ∫ x, f x ∂(w a • Measure.dirac (pts a)) = (w a).toReal * f (pts a)
      rw [integral_smul_measure, integral_dirac' f (pts a) f.continuous.stronglyMeasurable,
        smul_eq_mul]

private theorem exists_proba_pair_of_zero_sum_weights {M α : Type*} [MeasurableSpace M]
    [TopologicalSpace M] [OpensMeasurableSpace M] [Fintype α]
    (pts : α → M) {v : α → ℝ} (hsum_zero : ∑ a : α, v a = 0)
    (hv_ne : ∃ a : α, v a ≠ 0) :
    ∃ (Z : ℝ) (π₁ π₂ : ProbabilityMeasure M), 0 < Z ∧
      ∀ f : M →ᵇ ℝ,
        linearDKOObservable f π₁ - linearDKOObservable f π₂ =
          Z⁻¹ * ∑ a : α, v a * f (pts a) := by
  let vPos : α → ℝ := fun a ↦ max (v a) 0
  let vNeg : α → ℝ := fun a ↦ max (-v a) 0
  have hvPos_nonneg (a : α) : 0 ≤ vPos a := le_max_right _ _
  have hvNeg_nonneg (a : α) : 0 ≤ vNeg a := le_max_right _ _
  have hsub_eq (a : α) : vPos a - vNeg a = v a := by
    by_cases h : 0 ≤ v a
    · have h₁ : vPos a = v a := max_eq_left h
      have h₂ : vNeg a = 0 := max_eq_right (neg_nonpos.mpr h)
      linarith
    · push Not at h
      have h₁ : vPos a = 0 := max_eq_right h.le
      have h₂ : vNeg a = -v a := max_eq_left (neg_nonneg.mpr h.le)
      linarith
  let Z : ℝ := ∑ a : α, vPos a
  have hZ_eq_neg : ∑ a : α, vNeg a = Z := by
    have hdiff : ∑ a : α, vPos a - ∑ a : α, vNeg a = ∑ a : α, v a := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ hsub_eq a
    linarith
  have hZ_nonneg : 0 ≤ Z := Finset.sum_nonneg fun a _ ↦ hvPos_nonneg a
  have hZ_pos : 0 < Z := by
    refine lt_of_le_of_ne hZ_nonneg fun hZ0 ↦ ?_
    obtain ⟨a₀, ha₀⟩ := hv_ne
    have hpos0 : ∀ a : α, vPos a = 0 := fun a ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hvPos_nonneg b).mp hZ0.symm a (Finset.mem_univ a)
    have hneg0 : ∀ a : α, vNeg a = 0 := fun a ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hvNeg_nonneg b).mp
        (hZ_eq_neg.trans hZ0.symm) a (Finset.mem_univ a)
    have hva₀ : v a₀ = 0 := by
      rw [← hsub_eq a₀, hpos0 a₀, hneg0 a₀, sub_zero]
    exact ha₀ hva₀
  let w₁ : α → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (vPos a / Z)
  let w₂ : α → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (vNeg a / Z)
  let μ₁ : Measure M := ∑ a : α, w₁ a • (diracProba (pts a) : Measure M)
  let μ₂ : Measure M := ∑ a : α, w₂ a • (diracProba (pts a) : Measure M)
  have hprob₁ : IsProbabilityMeasure μ₁ := by
    refine ⟨?_⟩
    change (∑ a ∈ Finset.univ, w₁ a • (diracProba (pts a) : Measure M)) Set.univ = 1
    rw [sum_smul_dirac_univ Finset.univ w₁ pts]
    change ∑ a : α, ENNReal.ofReal (vPos a / Z) = 1
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ div_nonneg (hvPos_nonneg a) hZ_pos.le,
      ← Finset.sum_div, div_self hZ_pos.ne', ENNReal.ofReal_one]
  have hprob₂ : IsProbabilityMeasure μ₂ := by
    refine ⟨?_⟩
    change (∑ a ∈ Finset.univ, w₂ a • (diracProba (pts a) : Measure M)) Set.univ = 1
    rw [sum_smul_dirac_univ Finset.univ w₂ pts]
    change ∑ a : α, ENNReal.ofReal (vNeg a / Z) = 1
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ div_nonneg (hvNeg_nonneg a) hZ_pos.le,
      ← Finset.sum_div, hZ_eq_neg, div_self hZ_pos.ne', ENNReal.ofReal_one]
  let π₁ : ProbabilityMeasure M := ⟨μ₁, hprob₁⟩
  let π₂ : ProbabilityMeasure M := ⟨μ₂, hprob₂⟩
  refine ⟨Z, π₁, π₂, hZ_pos, fun f ↦ ?_⟩
  have hint₁ : linearDKOObservable f π₁ = ∑ a : α, (vPos a / Z) * f (pts a) := by
    rw [linearDKOObservable_apply]
    change ∫ x, f x ∂μ₁ = _
    rw [integral_sum_smul_dirac Finset.univ (fun a _ ↦ ENNReal.ofReal_ne_top) pts f]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (hvPos_nonneg a) hZ_pos.le)]
  have hint₂ : linearDKOObservable f π₂ = ∑ a : α, (vNeg a / Z) * f (pts a) := by
    rw [linearDKOObservable_apply]
    change ∫ x, f x ∂μ₂ = _
    rw [integral_sum_smul_dirac Finset.univ (fun a _ ↦ ENNReal.ofReal_ne_top) pts f]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (hvNeg_nonneg a) hZ_pos.le)]
  rw [hint₁, hint₂, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsub := hsub_eq a
  calc
    (vPos a / Z) * f (pts a) - (vNeg a / Z) * f (pts a)
      = ((vPos a - vNeg a) / Z) * f (pts a) := by ring
    _ = (v a / Z) * f (pts a) := by rw [hsub]
    _ = Z⁻¹ * (v a * f (pts a)) := by ring

/-- Whenever `1` and `ĥ 0, ..., ĥ (r - 1)` are linearly independent in `M →ᵇ ℝ`, for every index
`i₀ : Fin r` there exist two finitely supported probability measures `π₁, π₂` on `M` that assign
distinct expectations to `ĥ i₀` and identical expectations to `ĥ j` for all `j ≠ i₀`. -/
theorem exists_separating_probabilityMeasures_of_linearIndependent {M : Type*}
    [MeasurableSpace M] [TopologicalSpace M] [OpensMeasurableSpace M] {r : ℕ}
    {ĥ : Fin r → (M →ᵇ ℝ)}
    (hindep : LinearIndependent ℝ (fun o : Option (Fin r) ↦ o.elim (1 : M →ᵇ ℝ) ĥ))
    (i₀ : Fin r) :
    ∃ π₁ π₂ : ProbabilityMeasure M,
      linearDKOObservable (ĥ i₀) π₁ ≠ linearDKOObservable (ĥ i₀) π₂ ∧
        ∀ j : Fin r, j ≠ i₀ →
          linearDKOObservable (ĥ j) π₁ = linearDKOObservable (ĥ j) π₂ := by
  classical
  let coeLM : (M →ᵇ ℝ) →ₗ[ℝ] (M → ℝ) :=
    { toFun := fun f ↦ (f : M → ℝ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcoe_inj : Function.Injective coeLM := fun _ _ h ↦ DFunLike.ext' h
  have hindep_coe :
      LinearIndependent ℝ (fun o : Option (Fin r) ↦ coeLM (o.elim (1 : M →ᵇ ℝ) ĥ)) :=
    hindep.map' coeLM (LinearMap.ker_eq_bot.mpr hcoe_inj)
  let others : Set (Option (Fin r)) := {o | o ≠ some i₀}
  let W : Submodule ℝ (M → ℝ) :=
    Submodule.span ℝ ((fun o : Option (Fin r) ↦ coeLM (o.elim (1 : M →ᵇ ℝ) ĥ)) '' others)
  have hFD : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  have hnotMem : coeLM (ĥ i₀) ∉ W := by
    have hnot := LinearIndependent.notMem_span_image hindep_coe
      (by simp [others] : some i₀ ∉ others)
    simpa only [Option.elim_some] using hnot
  obtain ⟨S, v, hv_zero, hv_ne_sum⟩ := exists_finset_weights_separating (W := W) hnotMem
  have hone_mem : (fun _ : M ↦ (1 : ℝ)) ∈ W := by
    refine Submodule.subset_span ⟨none, ?_, rfl⟩
    simp [others]
  have hsum_v_zero : ∑ x : S, v x = 0 := by
    simpa only [mul_one] using hv_zero (fun _ : M ↦ (1 : ℝ)) hone_mem
  have hv_exists_ne : ∃ x : S, v x ≠ 0 := by
    by_contra! hzero
    apply hv_ne_sum
    simp [hzero]
  obtain ⟨Z, π₁, π₂, hZ_pos, hdiff⟩ :=
    exists_proba_pair_of_zero_sum_weights (Subtype.val : S → M) hsum_v_zero hv_exists_ne
  refine ⟨π₁, π₂, ?_, ?_⟩
  · intro heq
    have h0 : linearDKOObservable (ĥ i₀) π₁ - linearDKOObservable (ĥ i₀) π₂ = 0 :=
      sub_eq_zero.mpr heq
    rw [hdiff (ĥ i₀)] at h0
    have hsum0 := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hZ_pos.ne')
    exact hv_ne_sum hsum0
  · intro j hj
    have hj_mem : coeLM (ĥ j) ∈ W := by
      refine Submodule.subset_span ⟨some j, ?_, rfl⟩
      simpa [others] using hj
    have hdiff0 : linearDKOObservable (ĥ j) π₁ - linearDKOObservable (ĥ j) π₂ = 0 := by
      rw [hdiff (ĥ j)]
      change Z⁻¹ * ∑ x : S, v x * coeLM (ĥ j) x = 0
      rw [hv_zero (coeLM (ĥ j)) hj_mem, mul_zero]
    exact sub_eq_zero.mp hdiff0

/-- Sharp general theorem: whenever `1` and `ĥ 0, ..., ĥ (r - 1)` are linearly independent in
`M →ᵇ ℝ`, **none** of the individual variance observables `varianceObservable (ĥ i₀)` belongs to
the strict off-diagonal subspace `strictOffDiagVarianceSubspace ĥ`. -/
theorem varianceObservable_not_mem_strictOffDiag_of_linearIndependent {M : Type*}
    [MeasurableSpace M] [TopologicalSpace M] [OpensMeasurableSpace M] {r : ℕ}
    {ĥ : Fin r → (M →ᵇ ℝ)}
    (hindep : LinearIndependent ℝ (fun o : Option (Fin r) ↦ o.elim (1 : M →ᵇ ℝ) ĥ))
    (i₀ : Fin r) :
    varianceObservable (ĥ i₀) ∉ strictOffDiagVarianceSubspace ĥ := by
  obtain ⟨π₁, π₂, hsep, heq⟩ :=
    exists_separating_probabilityMeasures_of_linearIndependent hindep i₀
  exact varianceObservable_not_mem_strictOffDiag_of_sep ĥ i₀ hsep heq

/-- For any pairwise distinct centers `c : Fin r → ℝ`, every Gaussian RBF variance observable
`varianceObservable (gaussianRBFObs (c i₀))` lies outside the strict `i < j` subspace
`strictOffDiagVarianceSubspace (fun i ↦ gaussianRBFObs (c i))`. -/
theorem varianceObservable_gaussianRBFObs_not_mem_strictOffDiag {r : ℕ} {c : Fin r → ℝ}
    (hc : Function.Injective c) (i₀ : Fin r) :
    varianceObservable (gaussianRBFObs (c i₀)) ∉
      strictOffDiagVarianceSubspace (fun i ↦ gaussianRBFObs (c i)) :=
  varianceObservable_not_mem_strictOffDiag_of_linearIndependent
    (linearIndependent_option_one_gaussianRBFObs hc) i₀

/-- For every `i : Fin 9`, the variance observable of the `i`-th equidistant Gaussian RBF centered
at `sdeGaussianCenters i` does not lie in the strict `i < j` quadratic subspace. -/
theorem varianceObservable_sdeGaussian_not_mem_strictOffDiag (i : Fin 9) :
    varianceObservable (gaussianRBFObs (sdeGaussianCenters i)) ∉
      strictOffDiagVarianceSubspace (fun k ↦ gaussianRBFObs (sdeGaussianCenters k)) :=
  varianceObservable_gaussianRBFObs_not_mem_strictOffDiag sdeGaussianCenters_injective i

/-- Concrete counterexample for the `0`-th equidistant Gaussian RBF (`c_1 = -2`): its distributional
variance `varianceObservable (gaussianRBFObs (sdeGaussianCenters 0))` lies in the `90`-observable
upper-triangular subspace `varianceUpperSubspace` (`i ≤ j`) yet is excluded from the `72`-observable
strict off-diagonal subspace `strictOffDiagVarianceSubspace` (`i < j`). -/
theorem varianceObservable_sdeGaussian_zero_not_mem_strictOffDiag :
    varianceObservable (gaussianRBFObs (sdeGaussianCenters 0)) ∉
      strictOffDiagVarianceSubspace (fun i ↦ gaussianRBFObs (sdeGaussianCenters i)) :=
  varianceObservable_sdeGaussian_not_mem_strictOffDiag 0

/-- Strict subspace inclusion `strictOffDiagVarianceSubspace < varianceUpperSubspace` for the nine
equidistant Gaussian RBFs on `ℝ`. -/
theorem strictOffDiagVarianceSubspace_lt_varianceUpperSubspace_sdeGaussian :
    strictOffDiagVarianceSubspace (fun i ↦ gaussianRBFObs (sdeGaussianCenters i)) <
      varianceUpperSubspace (fun i ↦ gaussianRBFObs (sdeGaussianCenters i)) := by
  refine lt_of_le_of_ne (strictOffDiagVarianceSubspace_le_varianceUpperSubspace _) ?_
  intro heq
  apply varianceObservable_sdeGaussian_zero_not_mem_strictOffDiag
  rw [heq]
  have hsum :
      gaussianRBFObs (sdeGaussianCenters 0) =
        ∑ i : Fin 9, (if i = 0 then (1 : ℝ) else 0) •
          gaussianRBFObs (sdeGaussianCenters i) := by
    simp
  rw [hsum]
  exact varianceObservable_sum_mem_varianceUpperSubspace _ _

end SeparatingMeasures

end Papers.arxiv_2504_11643
