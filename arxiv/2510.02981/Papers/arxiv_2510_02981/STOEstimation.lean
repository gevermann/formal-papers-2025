module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Li, Guangyue Lu, Yinghui Ye, Zehui
   Xiong, Liqin Shi, "Symbol Timing Synchronization and Signal Detection for Ambient Backscatter
   Communication", arXiv:2510.02981 (v1), https://arxiv.org/abs/2510.02981. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2510_02981.SystemModel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.StrongLaw

/-!
# Maximum-Likelihood Symbol Timing Offset Estimation for Ambient Backscatter

This file formalizes the maximum-likelihood symbol timing offset (STO) estimator, variance
estimation, concentrated profile log-likelihood optimization, STO recovery bijection, finite-sample
mean absolute error (MAE), and strong consistency as the number of pilot bit-pairs tends to
infinity, all under standard Lean axioms.

## Main declarations

* `preTransitionEnergy`, `postTransitionEnergy`: pre-transition and post-transition squared-modulus
  sums over the pilot matrix `Y : Fin L → Fin Np → ℂ`.
* `pilotLikelihoodProd`, `pilotLikelihood`, `pilotLikelihoodProd_eq_pilotLikelihood`,
  `integral_pilotLikelihood_eq_one`: joint complex Gaussian likelihood of the pilot matrix in
  product and exponential forms, algebraic equivalence, and normalization over Lebesgue volume.
* `pilotReducedLogLikelihood`, `log_pilotLikelihood_eq`: reduced log-likelihood and exact bridge
  from the joint likelihood.
* `hasDerivAt_pilotReducedLogLikelihood_fst`, `hasDerivAt_pilotReducedLogLikelihood_snd`,
  `varianceMLE1`, `varianceMLE2`, `pilotReducedLogLikelihood_le_at_varianceMLE`,
  `pilotLikelihood_le_at_varianceMLE`: partial derivatives, closed-form variance MLEs, and strict
  global maximization over `(0, ∞) × (0, ∞)`.
* `paperPrintedVarianceMLE2`, `eq12_printed_N_ne_stationary_point`: witness showing that
  substituting the data symbol length `N` for `N_p` violates the second variance stationary
  condition when `N ≠ N_p`.
* `profileLogLikelihood`, `pilotReducedLogLikelihood_at_varianceMLE`: concentrated profile
  log-likelihood and exact substitution identity.
* `paperCandidateSet`, `fullCandidateSet`, `argmaxNatOn`, `estimatedTransitionPaper`,
  `estimatedTransitionFull`, `pilotLikelihood_le_joint_paper`, `pilotLikelihood_le_joint_full`:
  candidate transition sets, deterministic argmax, transition estimators, and joint global MLE
  optimality.
* `stoFromTransition`, `trueTransitionOfSTO`, `paperMLEEstimator`, `fullMLEEstimator`,
  `stoFromTransition_trueTransitionOfSTO`, `paperMLEEstimator_ne_neg_one`: STO recovery formula,
  exact inverse recovery under `2 * |τ| < N_p`, and boundary discrepancy at `τ = -1`.
* `stoEstimationError`, `stoMAE`, `populationProfileContrast`,
  `populationProfileContrast_lt_true`, `ae_eventually_fullMLEEstimator_eq`,
  `ae_eventually_paperMLEEstimator_eq`: estimation error, finite-sample MAE, strict global
  maximality of the population Kullback–Leibler contrast, and almost-sure exact STO recovery as
  `L → ∞`.

## Source correspondence

* Section III-B, Eqs. `(7)`–`(14)`, and Algorithm 1 (`table1`) in
  `TO_conference.tex` (lines 164–259): `preTransitionEnergy`,
  `postTransitionEnergy`, `pilotLikelihoodProd`, `pilotLikelihood`,
  `pilotReducedLogLikelihood`, `hasDerivAt_pilotReducedLogLikelihood_fst`,
  `hasDerivAt_pilotReducedLogLikelihood_snd`, `varianceMLE1`, `varianceMLE2`,
  `profileLogLikelihood`, `paperCandidateSet`, `estimatedTransitionPaper`, `stoFromTransition`,
  `paperMLEEstimator`, `stoEstimationError`.
* Section IV (`TO_conference.tex`, lines 280–298): `stoMAE`, parameter examples `L = 30`,
  `Np = 30`, `N = 50`.
-/

@[expose] public section

namespace Papers.arxiv_2510_02981

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators Function

/-! ### Segment Energy Sums, Joint Likelihood, and Reduced Log-Likelihood -/

section Likelihood

/-- Pre-transition energy sum over rows `l : Fin L` and samples `n : Fin Np` with `n.1 < n₀`. -/
noncomputable def preTransitionEnergy {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) : ℝ :=
  ∑ l : Fin L, ∑ n ∈ Finset.univ.filter (fun n : Fin Np ↦ (n : ℕ) < n₀), ‖Y l n‖ ^ 2

/-- Definitional unfolding of `preTransitionEnergy`. -/
lemma preTransitionEnergy_def {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) :
    preTransitionEnergy Y n₀ =
      ∑ l : Fin L, ∑ n ∈ Finset.univ.filter (fun n : Fin Np ↦ (n : ℕ) < n₀), ‖Y l n‖ ^ 2 := rfl

@[simp, grind =]
lemma preTransitionEnergy_apply {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) :
    preTransitionEnergy Y n₀ =
      ∑ l : Fin L, ∑ n ∈ Finset.univ.filter (fun n : Fin Np ↦ (n : ℕ) < n₀), ‖Y l n‖ ^ 2 := rfl

/-- Post-transition energy sum over rows `l : Fin L` and samples `n : Fin Np` with `n₀ ≤ n.1`. -/
noncomputable def postTransitionEnergy {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) : ℝ :=
  ∑ l : Fin L, ∑ n ∈ Finset.univ.filter (fun n : Fin Np ↦ n₀ ≤ (n : ℕ)), ‖Y l n‖ ^ 2

/-- Definitional unfolding of `postTransitionEnergy`. -/
lemma postTransitionEnergy_def {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) :
    postTransitionEnergy Y n₀ =
      ∑ l : Fin L, ∑ n ∈ Finset.univ.filter (fun n : Fin Np ↦ n₀ ≤ (n : ℕ)), ‖Y l n‖ ^ 2 := rfl

@[simp, grind =]
lemma postTransitionEnergy_apply {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) :
    postTransitionEnergy Y n₀ =
      ∑ l : Fin L, ∑ n ∈ Finset.univ.filter (fun n : Fin Np ↦ n₀ ≤ (n : ℕ)), ‖Y l n‖ ^ 2 := rfl

/-- Pre-transition energy is always nonnegative. -/
theorem preTransitionEnergy_nonneg {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) :
    0 ≤ preTransitionEnergy Y n₀ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Post-transition energy is always nonnegative. -/
theorem postTransitionEnergy_nonneg {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) :
    0 ≤ postTransitionEnergy Y n₀ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Pre-transition energy is strictly positive if some entry with `n.1 < n₀` is nonzero. -/
theorem preTransitionEnergy_pos_of_ne_zero {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) {n₀ : ℕ}
    {l : Fin L} {n : Fin Np} (hn : (n : ℕ) < n₀) (hY : Y l n ≠ 0) :
    0 < preTransitionEnergy Y n₀ := by
  have hterm : 0 < ‖Y l n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hY)
  have hrow : 0 < ∑ m ∈ Finset.univ.filter (fun m : Fin Np ↦ (m : ℕ) < n₀), ‖Y l m‖ ^ 2 :=
    lt_of_lt_of_le hterm (Finset.single_le_sum (fun m _ ↦ sq_nonneg (‖Y l m‖))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn⟩))
  rw [preTransitionEnergy_apply]
  exact lt_of_lt_of_le hrow (Finset.single_le_sum
    (f := fun k : Fin L ↦ ∑ m ∈ Finset.univ.filter (fun m : Fin Np ↦ (m : ℕ) < n₀), ‖Y k m‖ ^ 2)
    (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l))

/-- Post-transition energy is strictly positive if some entry with `n₀ ≤ n.1` is nonzero. -/
theorem postTransitionEnergy_pos_of_ne_zero {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) {n₀ : ℕ}
    {l : Fin L} {n : Fin Np} (hn : n₀ ≤ (n : ℕ)) (hY : Y l n ≠ 0) :
    0 < postTransitionEnergy Y n₀ := by
  have hterm : 0 < ‖Y l n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hY)
  have hrow : 0 < ∑ m ∈ Finset.univ.filter (fun m : Fin Np ↦ n₀ ≤ (m : ℕ)), ‖Y l m‖ ^ 2 :=
    lt_of_lt_of_le hterm (Finset.single_le_sum (fun m _ ↦ sq_nonneg (‖Y l m‖))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn⟩))
  rw [postTransitionEnergy_apply]
  exact lt_of_lt_of_le hrow (Finset.single_le_sum
    (f := fun k : Fin L ↦ ∑ m ∈ Finset.univ.filter (fun m : Fin Np ↦ n₀ ≤ (m : ℕ)), ‖Y k m‖ ^ 2)
    (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l))

/-- Splitting the total squared pilot matrix energy at transition point `n₀`. -/
theorem preTransitionEnergy_add_postTransitionEnergy {L Np : ℕ} (Y : Fin L → Fin Np → ℂ)
    (n₀ : ℕ) :
    preTransitionEnergy Y n₀ + postTransitionEnergy Y n₀ =
      ∑ l : Fin L, ∑ n : Fin Np, ‖Y l n‖ ^ 2 := by
  simp only [preTransitionEnergy_apply, postTransitionEnergy_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simpa only [not_lt] using Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin Np))
    (fun n : Fin Np ↦ (n : ℕ) < n₀) (fun n ↦ ‖Y l n‖ ^ 2)

private lemma card_filter_lt_eq {Np n₀ : ℕ} (hn₀ : n₀ ≤ Np) :
    (Finset.univ.filter fun n : Fin Np ↦ (n : ℕ) < n₀).card = n₀ := by
  have hset : (Finset.univ.filter fun n : Fin Np ↦ (n : ℕ) < n₀) =
      (Finset.range n₀).attach.map ⟨fun k ↦ ⟨k.1, Nat.lt_of_lt_of_le
        (Finset.mem_range.mp k.2) hn₀⟩, fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro hn
      exact ⟨n.1, hn, rfl⟩
    · rintro ⟨k, hk, _, rfl⟩
      exact hk
  rw [hset, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma card_filter_ge_eq {Np n₀ : ℕ} (hn₀ : n₀ ≤ Np) :
    (Finset.univ.filter fun n : Fin Np ↦ n₀ ≤ (n : ℕ)).card = Np - n₀ := by
  have hpart := (Finset.univ : Finset (Fin Np)).card_filter_add_card_filter_not
    (fun n : Fin Np ↦ (n : ℕ) < n₀)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at hpart
  rw [card_filter_lt_eq hn₀] at hpart
  omega

/-- Product form of the joint complex Gaussian likelihood of the pilot matrix. -/
noncomputable def pilotLikelihoodProd {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ)
    (σ₁Sq σ₂Sq : ℝ) : ℝ :=
  ∏ l : Fin L,
    ((∏ n ∈ Finset.univ.filter (fun n : Fin Np ↦ (n : ℕ) < n₀),
        (Real.pi * σ₁Sq)⁻¹ * Real.exp (-‖Y l n‖ ^ 2 / σ₁Sq)) *
      (∏ n ∈ Finset.univ.filter (fun n : Fin Np ↦ n₀ ≤ (n : ℕ)),
        (Real.pi * σ₂Sq)⁻¹ * Real.exp (-‖Y l n‖ ^ 2 / σ₂Sq)))

/-- Definitional unfolding of `pilotLikelihoodProd`. -/
lemma pilotLikelihoodProd_def {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) (σ₁Sq σ₂Sq : ℝ) :
    pilotLikelihoodProd Y n₀ σ₁Sq σ₂Sq =
      ∏ l : Fin L,
        ((∏ n ∈ Finset.univ.filter (fun n : Fin Np ↦ (n : ℕ) < n₀),
            (Real.pi * σ₁Sq)⁻¹ * Real.exp (-‖Y l n‖ ^ 2 / σ₁Sq)) *
          (∏ n ∈ Finset.univ.filter (fun n : Fin Np ↦ n₀ ≤ (n : ℕ)),
            (Real.pi * σ₂Sq)⁻¹ * Real.exp (-‖Y l n‖ ^ 2 / σ₂Sq))) := rfl

@[simp, grind =]
lemma pilotLikelihoodProd_apply {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) (σ₁Sq σ₂Sq : ℝ) :
    pilotLikelihoodProd Y n₀ σ₁Sq σ₂Sq =
      ∏ l : Fin L,
        ((∏ n ∈ Finset.univ.filter (fun n : Fin Np ↦ (n : ℕ) < n₀),
            (Real.pi * σ₁Sq)⁻¹ * Real.exp (-‖Y l n‖ ^ 2 / σ₁Sq)) *
          (∏ n ∈ Finset.univ.filter (fun n : Fin Np ↦ n₀ ≤ (n : ℕ)),
            (Real.pi * σ₂Sq)⁻¹ * Real.exp (-‖Y l n‖ ^ 2 / σ₂Sq))) := rfl

/-- Exponential form of the joint complex Gaussian likelihood of the pilot matrix. -/
noncomputable def pilotLikelihood {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ)
    (σ₁Sq σ₂Sq : ℝ) : ℝ :=
  (Real.pi * σ₁Sq)⁻¹ ^ (n₀ * L) * (Real.pi * σ₂Sq)⁻¹ ^ ((Np - n₀) * L) *
    Real.exp (-preTransitionEnergy Y n₀ / σ₁Sq - postTransitionEnergy Y n₀ / σ₂Sq)

/-- Definitional unfolding of `pilotLikelihood`. -/
lemma pilotLikelihood_def {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) (σ₁Sq σ₂Sq : ℝ) :
    pilotLikelihood Y n₀ σ₁Sq σ₂Sq =
      (Real.pi * σ₁Sq)⁻¹ ^ (n₀ * L) * (Real.pi * σ₂Sq)⁻¹ ^ ((Np - n₀) * L) *
        Real.exp (-preTransitionEnergy Y n₀ / σ₁Sq - postTransitionEnergy Y n₀ / σ₂Sq) := rfl

@[simp, grind =]
lemma pilotLikelihood_apply {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) (σ₁Sq σ₂Sq : ℝ) :
    pilotLikelihood Y n₀ σ₁Sq σ₂Sq =
      (Real.pi * σ₁Sq)⁻¹ ^ (n₀ * L) * (Real.pi * σ₂Sq)⁻¹ ^ ((Np - n₀) * L) *
        Real.exp (-preTransitionEnergy Y n₀ / σ₁Sq - postTransitionEnergy Y n₀ / σ₂Sq) := rfl

/-- Exact algebraic equivalence between the product and exponential forms of the joint complex
Gaussian likelihood for `n₀ ≤ Np`. -/
theorem pilotLikelihoodProd_eq_pilotLikelihood {L Np : ℕ} (Y : Fin L → Fin Np → ℂ)
    {n₀ : ℕ} (hn₀ : n₀ ≤ Np) (σ₁Sq σ₂Sq : ℝ) :
    pilotLikelihoodProd Y n₀ σ₁Sq σ₂Sq = pilotLikelihood Y n₀ σ₁Sq σ₂Sq := by
  simp only [pilotLikelihoodProd_apply, pilotLikelihood_apply, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_filter_lt_eq hn₀,
    card_filter_ge_eq hn₀, ← pow_mul, ← Real.exp_sum]
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 1
  simp only [preTransitionEnergy_apply, postTransitionEnergy_apply, neg_div, Finset.sum_div,
    Finset.sum_neg_distrib, sub_eq_add_neg]

private lemma integral_complex_circular_gaussian_eq_one {v : ℝ} (hv : 0 < v) :
    ∫ z : ℂ, (Real.pi * v)⁻¹ * Real.exp (-‖z‖ ^ 2 / v) = 1 := by
  have heq : (fun z : ℂ ↦ (Real.pi * v)⁻¹ * Real.exp (-‖z‖ ^ 2 / v)) =
      fun z : ℂ ↦ (Real.pi * v)⁻¹ *
        (Real.exp (-(Complex.measurableEquivRealProd z).1 ^ 2 / v) *
          Real.exp (-(Complex.measurableEquivRealProd z).2 ^ 2 / v)) := by
    ext z
    simp only [Complex.measurableEquivRealProd_apply, Complex.norm_eq_sqrt_sq_add_sq]
    rw [Real.sq_sqrt (by positivity), neg_add, add_div, Real.exp_add]
  rw [heq, Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun q : ℝ × ℝ ↦ (Real.pi * v)⁻¹ * (Real.exp (-q.1 ^ 2 / v) * Real.exp (-q.2 ^ 2 / v)))]
  change ∫ q : ℝ × ℝ, (Real.pi * v)⁻¹ * (Real.exp (-q.1 ^ 2 / v) * Real.exp (-q.2 ^ 2 / v))
    ∂(volume.prod volume) = 1
  rw [integral_const_mul,
    integral_prod_mul (fun x : ℝ ↦ Real.exp (-x ^ 2 / v)) (fun y : ℝ ↦ Real.exp (-y ^ 2 / v))]
  have h1d : ∫ x : ℝ, Real.exp (-x ^ 2 / v) = Real.sqrt (Real.pi * v) := by
    have hfun : (fun x : ℝ ↦ Real.exp (-x ^ 2 / v)) =
        fun x : ℝ ↦ Real.exp (-(1 / v) * x ^ 2) := by
      ext x; ring_nf
    rw [hfun, integral_gaussian (1 / v), div_eq_mul_inv, one_div, inv_inv]
  rw [h1d, ← Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity),
    inv_mul_cancel₀ (by positivity)]

/-- The joint likelihood integrates to `1` over all pilot matrices `Y : Fin L → Fin Np → ℂ`
under product Lebesgue volume when `0 < σ₁Sq`, `0 < σ₂Sq`, and `n₀ ≤ Np`. -/
theorem integral_pilotLikelihood_eq_one (L Np : ℕ) {n₀ : ℕ} (hn₀ : n₀ ≤ Np)
    {σ₁Sq σ₂Sq : ℝ} (hσ₁ : 0 < σ₁Sq) (hσ₂ : 0 < σ₂Sq) :
    ∫ Y : Fin L → Fin Np → ℂ, pilotLikelihood Y n₀ σ₁Sq σ₂Sq = 1 := by
  simp_rw [← pilotLikelihoodProd_eq_pilotLikelihood _ hn₀, pilotLikelihoodProd_apply]
  let g : (Fin Np → ℂ) → ℝ := fun y ↦
    (∏ n ∈ Finset.univ.filter (fun n : Fin Np ↦ (n : ℕ) < n₀),
        (Real.pi * σ₁Sq)⁻¹ * Real.exp (-‖y n‖ ^ 2 / σ₁Sq)) *
      (∏ n ∈ Finset.univ.filter (fun n : Fin Np ↦ n₀ ≤ (n : ℕ)),
        (Real.pi * σ₂Sq)⁻¹ * Real.exp (-‖y n‖ ^ 2 / σ₂Sq))
  change ∫ Y : Fin L → Fin Np → ℂ, ∏ l : Fin L, g (Y l) ∂(Measure.pi fun _ ↦ volume) = 1
  rw [integral_fintype_prod_eq_prod (fun _ : Fin L ↦ g)]
  refine Finset.prod_eq_one fun l _ ↦ ?_
  let f : Fin Np → ℂ → ℝ := fun n z ↦
    if (n : ℕ) < n₀ then (Real.pi * σ₁Sq)⁻¹ * Real.exp (-‖z‖ ^ 2 / σ₁Sq)
    else (Real.pi * σ₂Sq)⁻¹ * Real.exp (-‖z‖ ^ 2 / σ₂Sq)
  have hsplit : ∀ y : Fin Np → ℂ, g y = ∏ n : Fin Np, f n (y n) := by
    intro y
    have hpart := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin Np))
      (fun n : Fin Np ↦ (n : ℕ) < n₀) (fun n ↦ f n (y n))
    simp only [not_lt] at hpart
    rw [← hpart]
    dsimp only [g]
    congr 1
    · refine Finset.prod_congr rfl fun n hn ↦ ?_
      simp [f, (Finset.mem_filter.mp hn).2]
    · refine Finset.prod_congr rfl fun n hn ↦ ?_
      simp [f, not_lt.mpr (Finset.mem_filter.mp hn).2]
  simp_rw [hsplit]
  change ∫ y : Fin Np → ℂ, ∏ n : Fin Np, f n (y n) ∂(Measure.pi fun _ ↦ volume) = 1
  rw [integral_fintype_prod_eq_prod f]
  refine Finset.prod_eq_one fun n _ ↦ ?_
  dsimp only [f]
  split_ifs
  · exact integral_complex_circular_gaussian_eq_one hσ₁
  · exact integral_complex_circular_gaussian_eq_one hσ₂

/-- Reduced log-likelihood obtained from the joint likelihood after dropping `-Np * L * log π`. -/
noncomputable def pilotReducedLogLikelihood {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ)
    (σ₁Sq σ₂Sq : ℝ) : ℝ :=
  -(n₀ : ℝ) * (L : ℝ) * Real.log σ₁Sq - preTransitionEnergy Y n₀ / σ₁Sq -
    ((Np - n₀ : ℕ) : ℝ) * (L : ℝ) * Real.log σ₂Sq - postTransitionEnergy Y n₀ / σ₂Sq

/-- Definitional unfolding of `pilotReducedLogLikelihood`. -/
lemma pilotReducedLogLikelihood_def {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ)
    (σ₁Sq σ₂Sq : ℝ) :
    pilotReducedLogLikelihood Y n₀ σ₁Sq σ₂Sq =
      -(n₀ : ℝ) * (L : ℝ) * Real.log σ₁Sq - preTransitionEnergy Y n₀ / σ₁Sq -
        ((Np - n₀ : ℕ) : ℝ) * (L : ℝ) * Real.log σ₂Sq -
          postTransitionEnergy Y n₀ / σ₂Sq := rfl

@[simp, grind =]
lemma pilotReducedLogLikelihood_apply {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ)
    (σ₁Sq σ₂Sq : ℝ) :
    pilotReducedLogLikelihood Y n₀ σ₁Sq σ₂Sq =
      -(n₀ : ℝ) * (L : ℝ) * Real.log σ₁Sq - preTransitionEnergy Y n₀ / σ₁Sq -
        ((Np - n₀ : ℕ) : ℝ) * (L : ℝ) * Real.log σ₂Sq -
          postTransitionEnergy Y n₀ / σ₂Sq := rfl

/-- Exact bridge from the joint likelihood to the reduced log-likelihood up to the constant
`-(Np * L * log π)` independent of `n₀`, `σ₁Sq`, and `σ₂Sq`. -/
theorem log_pilotLikelihood_eq {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) {n₀ : ℕ} (hn₀ : n₀ ≤ Np)
    {σ₁Sq σ₂Sq : ℝ} (hσ₁ : 0 < σ₁Sq) (hσ₂ : 0 < σ₂Sq) :
    Real.log (pilotLikelihood Y n₀ σ₁Sq σ₂Sq) =
      pilotReducedLogLikelihood Y n₀ σ₁Sq σ₂Sq - (Np : ℝ) * (L : ℝ) * Real.log Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hp1 : (Real.pi * σ₁Sq)⁻¹ ^ (n₀ * L) ≠ 0 := by positivity
  have hp2 : (Real.pi * σ₂Sq)⁻¹ ^ ((Np - n₀) * L) ≠ 0 := by positivity
  have hexp : Real.exp (-preTransitionEnergy Y n₀ / σ₁Sq -
      postTransitionEnergy Y n₀ / σ₂Sq) ≠ 0 := by positivity
  rw [pilotLikelihood_apply, pilotReducedLogLikelihood_apply]
  rw [Real.log_mul (mul_ne_zero hp1 hp2) hexp, Real.log_mul hp1 hp2, Real.log_exp]
  rw [Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv,
    Real.log_mul hpi.ne' hσ₁.ne', Real.log_mul hpi.ne' hσ₂.ne']
  have hcast : ((Np - n₀ : ℕ) : ℝ) = (Np : ℝ) - (n₀ : ℝ) := Nat.cast_sub hn₀
  push_cast
  rw [hcast]
  ring

end Likelihood

/-! ### Partial Derivatives and Closed-Form Variance MLEs -/

section VarianceMLE

/-- Partial derivative of `pilotReducedLogLikelihood` with respect to the first variance
parameter `σ₁Sq`. -/
theorem hasDerivAt_pilotReducedLogLikelihood_fst {L Np : ℕ} (Y : Fin L → Fin Np → ℂ)
    (n₀ : ℕ) {σ₁Sq : ℝ} (hσ₁ : 0 < σ₁Sq) (σ₂Sq : ℝ) :
    HasDerivAt (fun s₁ ↦ pilotReducedLogLikelihood Y n₀ s₁ σ₂Sq)
      (-(L : ℝ) * (n₀ : ℝ) / σ₁Sq + preTransitionEnergy Y n₀ / σ₁Sq ^ 2) σ₁Sq := by
  simp only [pilotReducedLogLikelihood_apply]
  have hd_log : HasDerivAt (fun s₁ ↦ -(n₀ : ℝ) * (L : ℝ) * Real.log s₁)
      (-(n₀ : ℝ) * (L : ℝ) * σ₁Sq⁻¹) σ₁Sq :=
    (Real.hasDerivAt_log hσ₁.ne').const_mul (-(n₀ : ℝ) * (L : ℝ))
  have hd_div : HasDerivAt (fun s₁ ↦ preTransitionEnergy Y n₀ / s₁)
      (-(preTransitionEnergy Y n₀ * (σ₁Sq ^ 2)⁻¹)) σ₁Sq := by
    simpa only [div_eq_mul_inv, mul_neg] using
      ((hasDerivAt_inv hσ₁.ne').const_mul (preTransitionEnergy Y n₀))
  have hsub := ((hd_log.sub hd_div).sub_const (((Np - n₀ : ℕ) : ℝ) * (L : ℝ) *
    Real.log σ₂Sq)).sub_const (postTransitionEnergy Y n₀ / σ₂Sq)
  convert hsub using 1
  ring

/-- Partial derivative of `pilotReducedLogLikelihood` with respect to the second variance
parameter `σ₂Sq`. -/
theorem hasDerivAt_pilotReducedLogLikelihood_snd {L Np : ℕ} (Y : Fin L → Fin Np → ℂ)
    (n₀ : ℕ) (σ₁Sq : ℝ) {σ₂Sq : ℝ} (hσ₂ : 0 < σ₂Sq) :
    HasDerivAt (fun s₂ ↦ pilotReducedLogLikelihood Y n₀ σ₁Sq s₂)
      (-(L : ℝ) * ((Np - n₀ : ℕ) : ℝ) / σ₂Sq + postTransitionEnergy Y n₀ / σ₂Sq ^ 2) σ₂Sq := by
  simp only [pilotReducedLogLikelihood_apply]
  have hd_log : HasDerivAt (fun s₂ ↦ ((Np - n₀ : ℕ) : ℝ) * (L : ℝ) * Real.log s₂)
      (((Np - n₀ : ℕ) : ℝ) * (L : ℝ) * σ₂Sq⁻¹) σ₂Sq :=
    (Real.hasDerivAt_log hσ₂.ne').const_mul (((Np - n₀ : ℕ) : ℝ) * (L : ℝ))
  have hd_div : HasDerivAt (fun s₂ ↦ postTransitionEnergy Y n₀ / s₂)
      (-(postTransitionEnergy Y n₀ * (σ₂Sq ^ 2)⁻¹)) σ₂Sq := by
    simpa only [div_eq_mul_inv, mul_neg] using
      ((hasDerivAt_inv hσ₂.ne').const_mul (postTransitionEnergy Y n₀))
  have hc : HasDerivAt (fun _ : ℝ ↦
      -(n₀ : ℝ) * (L : ℝ) * Real.log σ₁Sq - preTransitionEnergy Y n₀ / σ₁Sq) 0 σ₂Sq :=
    hasDerivAt_const σ₂Sq _
  have hsub := (hc.sub hd_log).sub hd_div
  convert hsub using 1
  ring

/-- Closed-form maximum-likelihood estimate of the pre-transition segment variance `σ₁²`. -/
noncomputable def varianceMLE1 {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) : ℝ :=
  preTransitionEnergy Y n₀ / ((L : ℝ) * (n₀ : ℝ))

/-- Definitional unfolding of `varianceMLE1`. -/
lemma varianceMLE1_def {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) :
    varianceMLE1 Y n₀ = preTransitionEnergy Y n₀ / ((L : ℝ) * (n₀ : ℝ)) := rfl

@[simp, grind =]
lemma varianceMLE1_apply {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) :
    varianceMLE1 Y n₀ = preTransitionEnergy Y n₀ / ((L : ℝ) * (n₀ : ℝ)) := rfl

/-- Closed-form maximum-likelihood estimate of the post-transition segment variance `σ₂²`. -/
noncomputable def varianceMLE2 {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) : ℝ :=
  postTransitionEnergy Y n₀ / ((L : ℝ) * ((Np - n₀ : ℕ) : ℝ))

/-- Definitional unfolding of `varianceMLE2`. -/
lemma varianceMLE2_def {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) :
    varianceMLE2 Y n₀ = postTransitionEnergy Y n₀ / ((L : ℝ) * ((Np - n₀ : ℕ) : ℝ)) := rfl

@[simp, grind =]
lemma varianceMLE2_apply {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) :
    varianceMLE2 Y n₀ = postTransitionEnergy Y n₀ / ((L : ℝ) * ((Np - n₀ : ℕ) : ℝ)) := rfl

/-- Nonnegativity of `varianceMLE1`. -/
theorem varianceMLE1_nonneg {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) :
    0 ≤ varianceMLE1 Y n₀ :=
  div_nonneg (preTransitionEnergy_nonneg Y n₀) (by positivity)

/-- Nonnegativity of `varianceMLE2`. -/
theorem varianceMLE2_nonneg {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) :
    0 ≤ varianceMLE2 Y n₀ :=
  div_nonneg (postTransitionEnergy_nonneg Y n₀) (by positivity)

/-- Strict positivity of `varianceMLE1` when `0 < L`, `0 < n₀`, and pre-transition energy is
strictly positive. -/
theorem varianceMLE1_pos {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) {n₀ : ℕ}
    (hL : 0 < L) (hn₀ : 0 < n₀) (hE : 0 < preTransitionEnergy Y n₀) :
    0 < varianceMLE1 Y n₀ := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hn₀' : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  exact div_pos hE (mul_pos hL' hn₀')

/-- Strict positivity of `varianceMLE2` when `0 < L`, `n₀ < Np`, and post-transition energy is
strictly positive. -/
theorem varianceMLE2_pos {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) {n₀ : ℕ}
    (hL : 0 < L) (hn₀ : n₀ < Np) (hE : 0 < postTransitionEnergy Y n₀) :
    0 < varianceMLE2 Y n₀ := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hrem : (0 : ℝ) < ((Np - n₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn₀)
  exact div_pos hE (mul_pos hL' hrem)

/-- Unique stationary point condition for the first partial derivative on `(0, ∞)`. -/
theorem fst_partial_eq_zero_iff {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) {n₀ : ℕ}
    (hL : 0 < L) (hn₀ : 0 < n₀) {s₁ : ℝ} (hs₁ : 0 < s₁) :
    -(L : ℝ) * (n₀ : ℝ) / s₁ + preTransitionEnergy Y n₀ / s₁ ^ 2 = 0 ↔
      s₁ = varianceMLE1 Y n₀ := by
  have hden : (0 : ℝ) < (L : ℝ) * (n₀ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hL) (Nat.cast_pos.mpr hn₀)
  rw [varianceMLE1_apply]
  refine ⟨fun h ↦ (eq_div_iff hden.ne').mpr ?_, fun h ↦ by rw [h]; field_simp; ring⟩
  have hmul := congrArg (fun x ↦ x * s₁ ^ 2) h
  have : -(L : ℝ) * (n₀ : ℝ) * s₁ + preTransitionEnergy Y n₀ = 0 := by
    calc -(L : ℝ) * (n₀ : ℝ) * s₁ + preTransitionEnergy Y n₀ =
          (-(L : ℝ) * (n₀ : ℝ) / s₁ + preTransitionEnergy Y n₀ / s₁ ^ 2) * s₁ ^ 2 := by
            field_simp
      _ = 0 := by rw [hmul, zero_mul]
  linarith

/-- Unique stationary point condition for the second partial derivative on `(0, ∞)`. -/
theorem snd_partial_eq_zero_iff {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) {n₀ : ℕ}
    (hL : 0 < L) (hn₀ : n₀ < Np) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    -(L : ℝ) * ((Np - n₀ : ℕ) : ℝ) / s₂ + postTransitionEnergy Y n₀ / s₂ ^ 2 = 0 ↔
      s₂ = varianceMLE2 Y n₀ := by
  have hden : (0 : ℝ) < (L : ℝ) * ((Np - n₀ : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hL) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn₀))
  rw [varianceMLE2_apply]
  refine ⟨fun h ↦ (eq_div_iff hden.ne').mpr ?_, fun h ↦ by rw [h]; field_simp; ring⟩
  have hmul := congrArg (fun x ↦ x * s₂ ^ 2) h
  have : -(L : ℝ) * ((Np - n₀ : ℕ) : ℝ) * s₂ + postTransitionEnergy Y n₀ = 0 := by
    calc -(L : ℝ) * ((Np - n₀ : ℕ) : ℝ) * s₂ + postTransitionEnergy Y n₀ =
          (-(L : ℝ) * ((Np - n₀ : ℕ) : ℝ) / s₂ +
            postTransitionEnergy Y n₀ / s₂ ^ 2) * s₂ ^ 2 := by field_simp
      _ = 0 := by rw [hmul, zero_mul]
  linarith

private lemma one_var_gibbs_ineq {c E s : ℝ} (hc : 0 < c) (hE : 0 < E) (hs : 0 < s) :
    -c * Real.log s - E / s ≤ -c * Real.log (E / c) - E / (E / c) ∧
      (-c * Real.log s - E / s = -c * Real.log (E / c) - E / (E / c) ↔ s = E / c) := by
  set m := E / c with hm
  have hm_pos : 0 < m := div_pos hE hc
  have hm_div : E / m = c := by simp [m]; field_simp
  have hratio_pos : 0 < m / s := div_pos hm_pos hs
  have hdiff : (-c * Real.log m - E / m) - (-c * Real.log s - E / s) =
      c * (m / s - 1 - Real.log (m / s)) := by
    rw [Real.log_div hm_pos.ne' hs.ne', hm_div, show E = c * m by simp [m]; field_simp]
    field_simp; ring
  have hlog : Real.log (m / s) ≤ m / s - 1 := Real.log_le_sub_one_of_pos hratio_pos
  refine ⟨by linarith [mul_nonneg hc.le (sub_nonneg.mpr hlog)], ?_⟩
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  have hzero : m / s - 1 - Real.log (m / s) = 0 := by nlinarith
  by_contra hne
  have hlt := Real.log_lt_sub_one_of_pos hratio_pos fun h1 ↦
    hne ((div_eq_one_iff_eq hs.ne').mp h1).symm
  linarith

/-- Strict global optimality of `(varianceMLE1 Y n₀, varianceMLE2 Y n₀)` for the reduced
log-likelihood over all `(s₁, s₂) ∈ (0, ∞) × (0, ∞)`. -/
theorem pilotReducedLogLikelihood_le_at_varianceMLE {L Np : ℕ} (Y : Fin L → Fin Np → ℂ)
    {n₀ : ℕ} (hL : 0 < L) (hn₀_pos : 0 < n₀) (hn₀_lt : n₀ < Np)
    (hE₁ : 0 < preTransitionEnergy Y n₀) (hE₂ : 0 < postTransitionEnergy Y n₀)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    pilotReducedLogLikelihood Y n₀ s₁ s₂ ≤
      pilotReducedLogLikelihood Y n₀ (varianceMLE1 Y n₀) (varianceMLE2 Y n₀) := by
  have h1 := (one_var_gibbs_ineq
    (mul_pos (Nat.cast_pos.mpr hn₀_pos) (Nat.cast_pos.mpr hL)) hE₁ hs₁).1
  have h2 := (one_var_gibbs_ineq
    (mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn₀_lt)) (Nat.cast_pos.mpr hL)) hE₂ hs₂).1
  rw [show preTransitionEnergy Y n₀ / ((n₀ : ℝ) * (L : ℝ)) = varianceMLE1 Y n₀ by
      rw [varianceMLE1_apply, mul_comm (L : ℝ) (n₀ : ℝ)]] at h1
  rw [show postTransitionEnergy Y n₀ / (((Np - n₀ : ℕ) : ℝ) * (L : ℝ)) = varianceMLE2 Y n₀ by
      rw [varianceMLE2_apply, mul_comm (L : ℝ) ((Np - n₀ : ℕ) : ℝ)]] at h2
  simp only [pilotReducedLogLikelihood_apply]
  linarith

/-- Strict uniqueness of the global maximizer `(varianceMLE1 Y n₀, varianceMLE2 Y n₀)` of the
reduced log-likelihood on `(0, ∞) × (0, ∞)`. -/
theorem pilotReducedLogLikelihood_eq_at_varianceMLE_iff {L Np : ℕ} (Y : Fin L → Fin Np → ℂ)
    {n₀ : ℕ} (hL : 0 < L) (hn₀_pos : 0 < n₀) (hn₀_lt : n₀ < Np)
    (hE₁ : 0 < preTransitionEnergy Y n₀) (hE₂ : 0 < postTransitionEnergy Y n₀)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    pilotReducedLogLikelihood Y n₀ s₁ s₂ =
        pilotReducedLogLikelihood Y n₀ (varianceMLE1 Y n₀) (varianceMLE2 Y n₀) ↔
      s₁ = varianceMLE1 Y n₀ ∧ s₂ = varianceMLE2 Y n₀ := by
  have h1 := one_var_gibbs_ineq
    (mul_pos (Nat.cast_pos.mpr hn₀_pos) (Nat.cast_pos.mpr hL)) hE₁ hs₁
  have h2 := one_var_gibbs_ineq
    (mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn₀_lt)) (Nat.cast_pos.mpr hL)) hE₂ hs₂
  rw [show preTransitionEnergy Y n₀ / ((n₀ : ℝ) * (L : ℝ)) = varianceMLE1 Y n₀ by
      rw [varianceMLE1_apply, mul_comm (L : ℝ) (n₀ : ℝ)]] at h1
  rw [show postTransitionEnergy Y n₀ / (((Np - n₀ : ℕ) : ℝ) * (L : ℝ)) = varianceMLE2 Y n₀ by
      rw [varianceMLE2_apply, mul_comm (L : ℝ) ((Np - n₀ : ℕ) : ℝ)]] at h2
  simp only [pilotReducedLogLikelihood_apply]
  refine ⟨fun heq ↦ ⟨h1.2.mp (by simpa only [neg_mul] using (by linarith [h1.1, h2.1])),
      h2.2.mp (by simpa only [neg_mul] using (by linarith [h1.1, h2.1]))⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Global maximization of the joint likelihood `pilotLikelihood` at
`(varianceMLE1 Y n₀, varianceMLE2 Y n₀)` over `(0, ∞) × (0, ∞)`. -/
theorem pilotLikelihood_le_at_varianceMLE {L Np : ℕ} (Y : Fin L → Fin Np → ℂ)
    {n₀ : ℕ} (hL : 0 < L) (hn₀_pos : 0 < n₀) (hn₀_lt : n₀ < Np)
    (hE₁ : 0 < preTransitionEnergy Y n₀) (hE₂ : 0 < postTransitionEnergy Y n₀)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    pilotLikelihood Y n₀ s₁ s₂ ≤
      pilotLikelihood Y n₀ (varianceMLE1 Y n₀) (varianceMLE2 Y n₀) := by
  have hm₁ : 0 < varianceMLE1 Y n₀ := varianceMLE1_pos Y hL hn₀_pos hE₁
  have hm₂ : 0 < varianceMLE2 Y n₀ := varianceMLE2_pos Y hL hn₀_lt hE₂
  have hp_lhs : 0 < pilotLikelihood Y n₀ s₁ s₂ := by
    rw [pilotLikelihood_apply]; positivity
  have hp_rhs : 0 < pilotLikelihood Y n₀ (varianceMLE1 Y n₀) (varianceMLE2 Y n₀) := by
    rw [pilotLikelihood_apply]; positivity
  rw [← Real.log_le_log_iff hp_lhs hp_rhs,
    log_pilotLikelihood_eq Y hn₀_lt.le hs₁ hs₂,
    log_pilotLikelihood_eq Y hn₀_lt.le hm₁ hm₂]
  linarith [pilotReducedLogLikelihood_le_at_varianceMLE Y hL hn₀_pos hn₀_lt hE₁ hE₂ hs₁ hs₂]

/-- The expression printed with symbol length `N` in place of pilot bit length `N_p` in the
denominator of the second variance estimator. -/
noncomputable def paperPrintedVarianceMLE2 {L Np : ℕ} (Y : Fin L → Fin Np → ℂ)
    (N n₀ : ℕ) : ℝ :=
  postTransitionEnergy Y n₀ / ((L : ℝ) * ((N - n₀ : ℕ) : ℝ))

/-- Definitional unfolding of `paperPrintedVarianceMLE2`. -/
lemma paperPrintedVarianceMLE2_def {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (N n₀ : ℕ) :
    paperPrintedVarianceMLE2 Y N n₀ =
      postTransitionEnergy Y n₀ / ((L : ℝ) * ((N - n₀ : ℕ) : ℝ)) := rfl

@[simp, grind =]
lemma paperPrintedVarianceMLE2_apply {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (N n₀ : ℕ) :
    paperPrintedVarianceMLE2 Y N n₀ =
      postTransitionEnergy Y n₀ / ((L : ℝ) * ((N - n₀ : ℕ) : ℝ)) := rfl

/-- When `N ≠ Np` (e.g., on the simulation parameters `L = 30, Np = 30, N = 50, n₀ = 10`),
using `N` instead of `Np` in `paperPrintedVarianceMLE2` fails the stationary condition for
`pilotReducedLogLikelihood` and achieves strictly smaller log-likelihood than `varianceMLE2`. -/
theorem eq12_printed_N_ne_stationary_point {L Np N n₀ : ℕ} (Y : Fin L → Fin Np → ℂ)
    (hL : 0 < L) (hn₀_pos : 0 < n₀) (hn₀_lt : n₀ < Np) (hN_gt : n₀ < N) (hN_ne : N ≠ Np)
    (hE₁ : 0 < preTransitionEnergy Y n₀) (hE₂ : 0 < postTransitionEnergy Y n₀)
    {s₁ : ℝ} (hs₁ : 0 < s₁) :
    -(L : ℝ) * ((Np - n₀ : ℕ) : ℝ) / paperPrintedVarianceMLE2 Y N n₀ +
        postTransitionEnergy Y n₀ / paperPrintedVarianceMLE2 Y N n₀ ^ 2 ≠ 0 ∧
      pilotReducedLogLikelihood Y n₀ s₁ (paperPrintedVarianceMLE2 Y N n₀) <
        pilotReducedLogLikelihood Y n₀ (varianceMLE1 Y n₀) (varianceMLE2 Y n₀) := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hN_sub : (0 : ℝ) < ((N - n₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hN_gt)
  have hp_pos : 0 < paperPrintedVarianceMLE2 Y N n₀ := by
    rw [paperPrintedVarianceMLE2_apply]
    exact div_pos hE₂ (mul_pos hL' hN_sub)
  have hne_val : paperPrintedVarianceMLE2 Y N n₀ ≠ varianceMLE2 Y n₀ := by
    intro heq
    rw [paperPrintedVarianceMLE2_apply, varianceMLE2_apply,
      div_eq_div_iff (mul_pos hL' hN_sub).ne'
        (mul_pos hL' (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn₀_lt))).ne'] at heq
    have hmul : (L : ℝ) * ((Np - n₀ : ℕ) : ℝ) = (L : ℝ) * ((N - n₀ : ℕ) : ℝ) :=
      mul_left_cancel₀ hE₂.ne' (by linarith)
    have hsub : Np - n₀ = N - n₀ := by
      exact_mod_cast mul_left_cancel₀ hL'.ne' hmul
    omega
  refine ⟨?_, ?_⟩
  · rw [ne_eq, snd_partial_eq_zero_iff Y hL hn₀_lt hp_pos]
    exact hne_val
  · have hle := pilotReducedLogLikelihood_le_at_varianceMLE Y hL hn₀_pos hn₀_lt hE₁ hE₂ hs₁ hp_pos
    refine lt_of_le_of_ne hle ?_
    intro heq
    rw [pilotReducedLogLikelihood_eq_at_varianceMLE_iff Y hL hn₀_pos hn₀_lt hE₁ hE₂ hs₁ hp_pos]
      at heq
    exact hne_val heq.2

/-- Explicit constant-modulus benchmark witnessing the `N` vs `N_p` discrepancy on the
simulation parameters `L = 30`, `Np = 30`, `N = 50`, `n₀ = 10`. -/
theorem eq12_simulation_parameters_witness :
    let L := 30;
    let Np := 30;
    let N := 50;
    let n₀ := 10;
    let Y : Fin L → Fin Np → ℂ := fun _ _ ↦ (1 : ℂ);
    -(L : ℝ) * ((Np - n₀ : ℕ) : ℝ) / paperPrintedVarianceMLE2 Y N n₀ +
        postTransitionEnergy Y n₀ / paperPrintedVarianceMLE2 Y N n₀ ^ 2 ≠ 0 ∧
      pilotReducedLogLikelihood Y n₀ (varianceMLE1 Y n₀) (paperPrintedVarianceMLE2 Y N n₀) <
        pilotReducedLogLikelihood Y n₀ (varianceMLE1 Y n₀) (varianceMLE2 Y n₀) := by
  intro L Np N n₀ Y
  have hE₁ : 0 < preTransitionEnergy Y n₀ :=
    preTransitionEnergy_pos_of_ne_zero Y (l := ⟨0, by decide⟩) (n := ⟨0, by decide⟩)
      (by decide) one_ne_zero
  have hE₂ : 0 < postTransitionEnergy Y n₀ :=
    postTransitionEnergy_pos_of_ne_zero Y (l := ⟨0, by decide⟩) (n := ⟨10, by decide⟩)
      (by decide) one_ne_zero
  have hm₁ : 0 < varianceMLE1 Y n₀ :=
    varianceMLE1_pos Y (by decide) (by decide) hE₁
  exact eq12_printed_N_ne_stationary_point Y (by decide) (by decide) (by decide)
    (by decide) (by decide) hE₁ hE₂ hm₁

end VarianceMLE

/-! ### Concentrated Profile Log-Likelihood and Transition Estimator -/

section ProfileLikelihood

/-- Concentrated profile log-likelihood evaluated at the variance MLEs `(σ̂₁², σ̂₂²)`. -/
noncomputable def profileLogLikelihood {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) : ℝ :=
  -(n₀ : ℝ) * (L : ℝ) * Real.log (varianceMLE1 Y n₀) -
    ((Np - n₀ : ℕ) : ℝ) * (L : ℝ) * Real.log (varianceMLE2 Y n₀)

/-- Definitional unfolding of `profileLogLikelihood`. -/
lemma profileLogLikelihood_def {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) :
    profileLogLikelihood Y n₀ =
      -(n₀ : ℝ) * (L : ℝ) * Real.log (varianceMLE1 Y n₀) -
        ((Np - n₀ : ℕ) : ℝ) * (L : ℝ) * Real.log (varianceMLE2 Y n₀) := rfl

@[simp, grind =]
lemma profileLogLikelihood_apply {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) (n₀ : ℕ) :
    profileLogLikelihood Y n₀ =
      -(n₀ : ℝ) * (L : ℝ) * Real.log (varianceMLE1 Y n₀) -
        ((Np - n₀ : ℕ) : ℝ) * (L : ℝ) * Real.log (varianceMLE2 Y n₀) := rfl

/-- Exact substitution identity relating `pilotReducedLogLikelihood` at
`(varianceMLE1, varianceMLE2)` to `profileLogLikelihood` minus `(Np * L : ℝ)`. -/
theorem pilotReducedLogLikelihood_at_varianceMLE {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) {n₀ : ℕ}
    (hn₀_lt : n₀ < Np) (hE₁ : 0 < preTransitionEnergy Y n₀)
    (hE₂ : 0 < postTransitionEnergy Y n₀) :
    pilotReducedLogLikelihood Y n₀ (varianceMLE1 Y n₀) (varianceMLE2 Y n₀) =
      profileLogLikelihood Y n₀ - (Np : ℝ) * (L : ℝ) := by
  have h1 : preTransitionEnergy Y n₀ / varianceMLE1 Y n₀ = (n₀ : ℝ) * (L : ℝ) := by
    rw [varianceMLE1_apply, div_div_eq_mul_div, mul_div_cancel_left₀ _ hE₁.ne']
    ring
  have h2 : postTransitionEnergy Y n₀ / varianceMLE2 Y n₀ = ((Np - n₀ : ℕ) : ℝ) * (L : ℝ) := by
    rw [varianceMLE2_apply, div_div_eq_mul_div, mul_div_cancel_left₀ _ hE₂.ne']
    ring
  have hcast : ((Np - n₀ : ℕ) : ℝ) = (Np : ℝ) - (n₀ : ℝ) := Nat.cast_sub hn₀_lt.le
  rw [pilotReducedLogLikelihood_apply, profileLogLikelihood_apply, h1, h2, hcast]
  ring

/-- Restricted interior transition index set `{2, 3, …, Np - 1}` for profile search. -/
def paperCandidateSet (Np : ℕ) : Finset ℕ := Finset.Icc 2 (Np - 1)

/-- Definitional unfolding of `paperCandidateSet`. -/
lemma paperCandidateSet_def (Np : ℕ) :
    paperCandidateSet Np = Finset.Icc 2 (Np - 1) := rfl

@[simp, grind =]
lemma mem_paperCandidateSet_iff {Np n₀ : ℕ} :
    n₀ ∈ paperCandidateSet Np ↔ 2 ≤ n₀ ∧ n₀ ≤ Np - 1 := by
  simp [paperCandidateSet]

/-- Full interior transition index set `{1, 2, …, Np - 1}` covering all nonzero STO values
satisfying `2 * |τ| < Np`. -/
def fullCandidateSet (Np : ℕ) : Finset ℕ := Finset.Icc 1 (Np - 1)

/-- Definitional unfolding of `fullCandidateSet`. -/
lemma fullCandidateSet_def (Np : ℕ) :
    fullCandidateSet Np = Finset.Icc 1 (Np - 1) := rfl

@[simp, grind =]
lemma mem_fullCandidateSet_iff {Np n₀ : ℕ} :
    n₀ ∈ fullCandidateSet Np ↔ 1 ≤ n₀ ∧ n₀ ≤ Np - 1 := by
  simp [fullCandidateSet]

/-- Every element of `paperCandidateSet Np` belongs to `fullCandidateSet Np`. -/
theorem paperCandidateSet_subset_fullCandidateSet (Np : ℕ) :
    paperCandidateSet Np ⊆ fullCandidateSet Np := by
  intro n₀ hn₀
  rw [mem_paperCandidateSet_iff] at hn₀
  rw [mem_fullCandidateSet_iff]
  omega

/-- Deterministic argmax of `f : ℕ → ℝ` over a finite set `S : Finset ℕ`, breaking ties by
choosing the smallest maximizer in `S` (and `0` if `S` is empty). -/
noncomputable def argmaxNatOn (S : Finset ℕ) (f : ℕ → ℝ) : ℕ :=
  if hS : S.Nonempty then
    (S.filter fun n ↦ f n = S.sup' hS f).min' (by
      obtain ⟨m, hmS, hfm⟩ := Finset.exists_mem_eq_sup' hS f
      exact ⟨m, Finset.mem_filter.mpr ⟨hmS, hfm.symm⟩⟩)
  else 0

/-- Definitional unfolding of `argmaxNatOn`. -/
lemma argmaxNatOn_def (S : Finset ℕ) (f : ℕ → ℝ) :
    argmaxNatOn S f =
      if hS : S.Nonempty then
        (S.filter fun n ↦ f n = S.sup' hS f).min' (by
          obtain ⟨m, hmS, hfm⟩ := Finset.exists_mem_eq_sup' hS f
          exact ⟨m, Finset.mem_filter.mpr ⟨hmS, hfm.symm⟩⟩)
      else 0 := rfl

private lemma argmaxNatOn_mem_filter {S : Finset ℕ} (hS : S.Nonempty) (f : ℕ → ℝ) :
    argmaxNatOn S f ∈ S.filter (fun n ↦ f n = S.sup' hS f) := by
  rw [argmaxNatOn_def, dite_eq_left hS]
  exact Finset.min'_mem (S.filter fun n ↦ f n = S.sup' hS f) _

/-- When `S` is nonempty, `argmaxNatOn S f` belongs to `S`. -/
theorem argmaxNatOn_mem {S : Finset ℕ} (hS : S.Nonempty) (f : ℕ → ℝ) :
    argmaxNatOn S f ∈ S :=
  (Finset.mem_filter.mp (argmaxNatOn_mem_filter hS f)).1

private lemma argmaxNatOn_eq_sup' {S : Finset ℕ} (hS : S.Nonempty) (f : ℕ → ℝ) :
    f (argmaxNatOn S f) = S.sup' hS f :=
  (Finset.mem_filter.mp (argmaxNatOn_mem_filter hS f)).2

/-- On a nonempty finite set `S`, `argmaxNatOn S f` achieves the maximum value of `f` on `S`. -/
theorem le_apply_argmaxNatOn {S : Finset ℕ} (hS : S.Nonempty) (f : ℕ → ℝ)
    {m : ℕ} (hm : m ∈ S) : f m ≤ f (argmaxNatOn S f) := by
  rw [argmaxNatOn_eq_sup' hS f]
  exact Finset.le_sup' f hm

/-- If `m ∈ S` is a strict global maximizer of `f` on `S`, then `argmaxNatOn S f = m`. -/
theorem argmaxNatOn_eq_of_strict_max {S : Finset ℕ} (f : ℕ → ℝ) {m : ℕ} (hm : m ∈ S)
    (hstrict : ∀ k ∈ S, k ≠ m → f k < f m) : argmaxNatOn S f = m := by
  have hS : S.Nonempty := ⟨m, hm⟩
  by_contra hne
  have hmem : argmaxNatOn S f ∈ S := argmaxNatOn_mem hS f
  have hle := le_apply_argmaxNatOn hS f hm
  have hlt := hstrict (argmaxNatOn S f) hmem hne
  linarith

/-- If `argmaxNatOn S f = m` and `m ∈ T ⊆ S`, then `argmaxNatOn T f = m`. -/
theorem argmaxNatOn_eq_of_subset {S T : Finset ℕ} {f : ℕ → ℝ} {m : ℕ}
    (hTS : T ⊆ S) (hmT : m ∈ T) (harg : argmaxNatOn S f = m) :
    argmaxNatOn T f = m := by
  have hS : S.Nonempty := ⟨m, hTS hmT⟩
  have hT : T.Nonempty := ⟨m, hmT⟩
  have hmax_S : f m = S.sup' hS f := by
    rw [← harg]
    exact argmaxNatOn_eq_sup' hS f
  have hmax_T : f m = T.sup' hT f := by
    apply le_antisymm (Finset.le_sup' f hmT)
    exact Finset.sup'_le hT f fun k hkT ↦ hmax_S ▸ Finset.le_sup' f (hTS hkT)
  have hmin_T_le_m : argmaxNatOn T f ≤ m := by
    rw [argmaxNatOn_def, dite_eq_left hT]
    exact Finset.min'_le _ m (Finset.mem_filter.mpr ⟨hmT, hmax_T⟩)
  have hm_le_min_T : m ≤ argmaxNatOn T f := by
    have hmem_T : argmaxNatOn T f ∈ T := argmaxNatOn_mem hT f
    have hval_T : f (argmaxNatOn T f) = T.sup' hT f := argmaxNatOn_eq_sup' hT f
    have hmem_filt_S : argmaxNatOn T f ∈ S.filter (fun n ↦ f n = S.sup' hS f) :=
      Finset.mem_filter.mpr ⟨hTS hmem_T, by rw [hval_T, ← hmax_T, hmax_S]⟩
    have hmin_S_le : argmaxNatOn S f ≤ argmaxNatOn T f := by
      rw [argmaxNatOn_def, dite_eq_left hS]
      exact Finset.min'_le _ (argmaxNatOn T f) hmem_filt_S
    simpa [harg] using hmin_S_le
  exact le_antisymm hmin_T_le_m hm_le_min_T

/-- Transition-point estimator restricted to `paperCandidateSet Np = {2, …, Np - 1}`. -/
noncomputable def estimatedTransitionPaper {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) : ℕ :=
  argmaxNatOn (paperCandidateSet Np) (profileLogLikelihood Y)

/-- Definitional unfolding of `estimatedTransitionPaper`. -/
lemma estimatedTransitionPaper_def {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) :
    estimatedTransitionPaper Y =
      argmaxNatOn (paperCandidateSet Np) (profileLogLikelihood Y) := rfl

/-- Transition-point estimator over the full interior set `fullCandidateSet Np = {1, …, Np - 1}`. -/
noncomputable def estimatedTransitionFull {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) : ℕ :=
  argmaxNatOn (fullCandidateSet Np) (profileLogLikelihood Y)

/-- Definitional unfolding of `estimatedTransitionFull`. -/
lemma estimatedTransitionFull_def {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) :
    estimatedTransitionFull Y =
      argmaxNatOn (fullCandidateSet Np) (profileLogLikelihood Y) := rfl

private lemma joint_mle_on_set {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) {S : Finset ℕ}
    (hS : S.Nonempty) (hsub : S ⊆ fullCandidateSet Np)
    (hL : 0 < L)
    (hE₁ : ∀ m ∈ S, 0 < preTransitionEnergy Y m)
    (hE₂ : ∀ m ∈ S, 0 < postTransitionEnergy Y m)
    {n₀ : ℕ} (hn₀ : n₀ ∈ S) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    pilotLikelihood Y n₀ s₁ s₂ ≤
      pilotLikelihood Y (argmaxNatOn S (profileLogLikelihood Y))
        (varianceMLE1 Y (argmaxNatOn S (profileLogLikelihood Y)))
        (varianceMLE2 Y (argmaxNatOn S (profileLogLikelihood Y))) := by
  set nHat := argmaxNatOn S (profileLogLikelihood Y)
  have hnHat : nHat ∈ S := argmaxNatOn_mem hS (profileLogLikelihood Y)
  have hn₀_full := mem_fullCandidateSet_iff.mp (hsub hn₀)
  have hnHat_full := mem_fullCandidateSet_iff.mp (hsub hnHat)
  have hn₀_lt : n₀ < Np := by omega
  have hnHat_lt : nHat < Np := by omega
  have hm₁_hat := varianceMLE1_pos Y hL hnHat_full.1 (hE₁ nHat hnHat)
  have hm₂_hat := varianceMLE2_pos Y hL hnHat_lt (hE₂ nHat hnHat)
  have hp_lhs : 0 < pilotLikelihood Y n₀ s₁ s₂ := by rw [pilotLikelihood_apply]; positivity
  have hp_rhs : 0 < pilotLikelihood Y nHat (varianceMLE1 Y nHat) (varianceMLE2 Y nHat) := by
    rw [pilotLikelihood_apply]; positivity
  rw [← Real.log_le_log_iff hp_lhs hp_rhs,
    log_pilotLikelihood_eq Y hn₀_lt.le hs₁ hs₂,
    log_pilotLikelihood_eq Y hnHat_lt.le hm₁_hat hm₂_hat]
  have hstep1 := pilotReducedLogLikelihood_le_at_varianceMLE Y hL hn₀_full.1 hn₀_lt
    (hE₁ n₀ hn₀) (hE₂ n₀ hn₀) hs₁ hs₂
  have hstep2 := pilotReducedLogLikelihood_at_varianceMLE Y hn₀_lt
    (hE₁ n₀ hn₀) (hE₂ n₀ hn₀)
  have hstep3 := pilotReducedLogLikelihood_at_varianceMLE Y hnHat_lt
    (hE₁ nHat hnHat) (hE₂ nHat hnHat)
  have hprof := le_apply_argmaxNatOn hS (profileLogLikelihood Y) hn₀
  linarith

/-- Joint global MLE optimality over `(n₀, σ₁², σ₂²) ∈ paperCandidateSet Np × (0, ∞) × (0, ∞)`. -/
theorem pilotLikelihood_le_joint_paper {L Np : ℕ} (Y : Fin L → Fin Np → ℂ)
    (hL : 0 < L) (hNp : 3 ≤ Np)
    (hE₁ : ∀ m ∈ paperCandidateSet Np, 0 < preTransitionEnergy Y m)
    (hE₂ : ∀ m ∈ paperCandidateSet Np, 0 < postTransitionEnergy Y m)
    {n₀ : ℕ} (hn₀ : n₀ ∈ paperCandidateSet Np) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    pilotLikelihood Y n₀ s₁ s₂ ≤
      pilotLikelihood Y (estimatedTransitionPaper Y)
        (varianceMLE1 Y (estimatedTransitionPaper Y))
        (varianceMLE2 Y (estimatedTransitionPaper Y)) := by
  have hS : (paperCandidateSet Np).Nonempty :=
    ⟨2, mem_paperCandidateSet_iff.mpr ⟨le_rfl, by omega⟩⟩
  exact joint_mle_on_set Y hS (paperCandidateSet_subset_fullCandidateSet Np) hL hE₁ hE₂
    hn₀ hs₁ hs₂

/-- Joint global MLE optimality over `(n₀, σ₁², σ₂²) ∈ fullCandidateSet Np × (0, ∞) × (0, ∞)`. -/
theorem pilotLikelihood_le_joint_full {L Np : ℕ} (Y : Fin L → Fin Np → ℂ)
    (hL : 0 < L) (hNp : 2 ≤ Np)
    (hE₁ : ∀ m ∈ fullCandidateSet Np, 0 < preTransitionEnergy Y m)
    (hE₂ : ∀ m ∈ fullCandidateSet Np, 0 < postTransitionEnergy Y m)
    {n₀ : ℕ} (hn₀ : n₀ ∈ fullCandidateSet Np) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    pilotLikelihood Y n₀ s₁ s₂ ≤
      pilotLikelihood Y (estimatedTransitionFull Y)
        (varianceMLE1 Y (estimatedTransitionFull Y))
        (varianceMLE2 Y (estimatedTransitionFull Y)) := by
  have hS : (fullCandidateSet Np).Nonempty :=
    ⟨1, mem_fullCandidateSet_iff.mpr ⟨le_rfl, by omega⟩⟩
  exact joint_mle_on_set Y hS (Finset.Subset.refl _) hL hE₁ hE₂ hn₀ hs₁ hs₂

end ProfileLikelihood

/-! ### STO Recovery Formula, Inverse Bijection, and Boundary Discrepancy -/

section STORecovery

/-- Equivalence between the integer condition `2 * n₀ < Np` and real midpoint comparison
`(n₀ : ℝ) < (Np : ℝ) / 2`. -/
@[simp]
theorem two_mul_lt_iff_lt_half_real (Np n₀ : ℕ) :
    2 * n₀ < Np ↔ (n₀ : ℝ) < (Np : ℝ) / 2 := by
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast (show 2 * n₀ < Np ↔ n₀ * 2 < Np by rw [mul_comm])

/-- Recovery of the integer symbol timing offset `τ̂` from a transition index `n₀`. -/
def stoFromTransition (Np n₀ : ℕ) : ℤ :=
  if 2 * n₀ < Np then -(n₀ : ℤ) else (Np : ℤ) - (n₀ : ℤ)

/-- Definitional unfolding of `stoFromTransition`. -/
lemma stoFromTransition_def (Np n₀ : ℕ) :
    stoFromTransition Np n₀ =
      if 2 * n₀ < Np then -(n₀ : ℤ) else (Np : ℤ) - (n₀ : ℤ) := rfl

@[simp, grind =]
lemma stoFromTransition_apply (Np n₀ : ℕ) :
    stoFromTransition Np n₀ =
      if 2 * n₀ < Np then -(n₀ : ℤ) else (Np : ℤ) - (n₀ : ℤ) := rfl

/-- True transition index `n₀` induced by a symbol timing offset `τ : ℤ` within a pilot block
of length `Np`. -/
def trueTransitionOfSTO (Np : ℕ) (τ : ℤ) : ℕ :=
  if τ < 0 then (-τ).toNat else Np - τ.toNat

/-- Definitional unfolding of `trueTransitionOfSTO`. -/
lemma trueTransitionOfSTO_def (Np : ℕ) (τ : ℤ) :
    trueTransitionOfSTO Np τ = if τ < 0 then (-τ).toNat else Np - τ.toNat := rfl

@[simp, grind =]
lemma trueTransitionOfSTO_apply (Np : ℕ) (τ : ℤ) :
    trueTransitionOfSTO Np τ = if τ < 0 then (-τ).toNat else Np - τ.toNat := rfl

/-- MLE-based STO estimator using `paperCandidateSet Np = {2, …, Np - 1}`. -/
noncomputable def paperMLEEstimator {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) : ℤ :=
  stoFromTransition Np (estimatedTransitionPaper Y)

/-- Definitional unfolding of `paperMLEEstimator`. -/
lemma paperMLEEstimator_def {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) :
    paperMLEEstimator Y = stoFromTransition Np (estimatedTransitionPaper Y) := rfl

/-- MLE-based STO estimator using `fullCandidateSet Np = {1, …, Np - 1}`. -/
noncomputable def fullMLEEstimator {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) : ℤ :=
  stoFromTransition Np (estimatedTransitionFull Y)

/-- Definitional unfolding of `fullMLEEstimator`. -/
lemma fullMLEEstimator_def {L Np : ℕ} (Y : Fin L → Fin Np → ℂ) :
    fullMLEEstimator Y = stoFromTransition Np (estimatedTransitionFull Y) := rfl

/-- Exact inverse recovery theorem: for every nonzero `τ : ℤ` satisfying `2 * |τ| < Np`,
the true transition point lies in `fullCandidateSet Np` (and in `paperCandidateSet Np` whenever
`2 ≤ |τ|` or `0 < τ` with `3 ≤ Np`), and `stoFromTransition` recovers `τ` identically. -/
theorem stoFromTransition_trueTransitionOfSTO {Np : ℕ} {τ : ℤ} (hτ_ne : τ ≠ 0)
    (hbound : 2 * |τ| < (Np : ℤ)) :
    trueTransitionOfSTO Np τ ∈ fullCandidateSet Np ∧
      stoFromTransition Np (trueTransitionOfSTO Np τ) = τ ∧
      ((2 ≤ |τ| ∨ (0 < τ ∧ 3 ≤ Np)) → trueTransitionOfSTO Np τ ∈ paperCandidateSet Np) := by
  rw [trueTransitionOfSTO_apply, stoFromTransition_apply]
  rcases lt_or_gt_of_ne hτ_ne with hneg | hpos
  · have habs : |τ| = -τ := abs_of_neg hneg
    have hnat : ((-τ).toNat : ℤ) = -τ := Int.toNat_of_nonneg (by omega)
    rw [ite_eq_left hneg]
    have hlt_half : 2 * (-τ).toNat < Np := by omega
    refine ⟨mem_fullCandidateSet_iff.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · rw [ite_eq_left hlt_half]
      omega
    · rintro (h2 | ⟨h0, _⟩)
      · exact mem_paperCandidateSet_iff.mpr ⟨by omega, by omega⟩
      · omega
  · have habs : |τ| = τ := abs_of_pos hpos
    have hnat : (τ.toNat : ℤ) = τ := Int.toNat_of_nonneg hpos.le
    rw [ite_eq_right (not_lt.mpr hpos.le)]
    have hge_half : ¬ (2 * (Np - τ.toNat) < Np) := by omega
    refine ⟨mem_fullCandidateSet_iff.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · rw [ite_eq_right hge_half]
      omega
    · rintro (h2 | ⟨_, h3⟩)
      · exact mem_paperCandidateSet_iff.mpr ⟨by omega, by omega⟩
      · exact mem_paperCandidateSet_iff.mpr ⟨by omega, by omega⟩

/-- Injectivity of `stoFromTransition Np` on `fullCandidateSet Np`. -/
theorem stoFromTransition_injOn (Np : ℕ) :
    Set.InjOn (stoFromTransition Np) (fullCandidateSet Np : Set ℕ) := by
  intro a ha b hb hab
  rw [Finset.mem_coe, mem_fullCandidateSet_iff] at ha hb
  simp only [stoFromTransition_apply] at hab
  split_ifs at hab with h1 h2 <;> omega

/-- Every candidate `n₀ ∈ paperCandidateSet Np` maps under `stoFromTransition Np` to a value
satisfying `τ̂ ≤ -2 ∨ 1 ≤ τ̂`, so `paperMLEEstimator Y` can never return `-1` for any pilot
matrix `Y`, even when `Np ≥ 4` (e.g., `Np = 30`) and `τ = -1` satisfies `Np > 2 * |-1|`. -/
theorem paperMLEEstimator_ne_neg_one {L Np : ℕ} (hNp : 4 ≤ Np) (Y : Fin L → Fin Np → ℂ) :
    paperMLEEstimator Y ≠ -1 ∧
      trueTransitionOfSTO Np (-1) = 1 ∧
      trueTransitionOfSTO Np (-1) ∉ paperCandidateSet Np ∧
      trueTransitionOfSTO Np (-1) ∈ fullCandidateSet Np := by
  have hS : (paperCandidateSet Np).Nonempty :=
    ⟨2, mem_paperCandidateSet_iff.mpr ⟨le_rfl, by omega⟩⟩
  have hmem := mem_paperCandidateSet_iff.mp
    (argmaxNatOn_mem hS (profileLogLikelihood Y))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [paperMLEEstimator_def, estimatedTransitionPaper_def, stoFromTransition_apply]
    split_ifs <;> omega
  · simp [trueTransitionOfSTO]
  · simp [trueTransitionOfSTO]
  · rw [mem_fullCandidateSet_iff, trueTransitionOfSTO_apply]
    norm_num
    omega

end STORecovery

/-! ### Estimation Error, MAE, Population Contrast, and Strong Consistency -/

section Consistency

/-- STO estimation error `ε = τ - τ̂`. -/
def stoEstimationError (τ τHat : ℤ) : ℤ := τ - τHat

/-- Definitional unfolding of `stoEstimationError`. -/
lemma stoEstimationError_def (τ τHat : ℤ) : stoEstimationError τ τHat = τ - τHat := rfl

@[simp, grind =]
lemma stoEstimationError_apply (τ τHat : ℤ) : stoEstimationError τ τHat = τ - τHat := rfl

/-- Finite-sample mean absolute error (MAE) over `M` trials (totalized to `0` when `M = 0`). -/
noncomputable def stoMAE {M : ℕ} (τ τHat : Fin M → ℤ) : ℝ :=
  (∑ m : Fin M, |(τ m - τHat m : ℝ)|) / (M : ℝ)

/-- Definitional unfolding of `stoMAE`. -/
lemma stoMAE_def {M : ℕ} (τ τHat : Fin M → ℤ) :
    stoMAE τ τHat = (∑ m : Fin M, |(τ m - τHat m : ℝ)|) / (M : ℝ) := rfl

@[simp, grind =]
lemma stoMAE_apply {M : ℕ} (τ τHat : Fin M → ℤ) :
    stoMAE τ τHat = (∑ m : Fin M, |(τ m - τHat m : ℝ)|) / (M : ℝ) := rfl

/-- Nonnegativity of `stoMAE`. -/
theorem stoMAE_nonneg {M : ℕ} (τ τHat : Fin M → ℤ) : 0 ≤ stoMAE τ τHat :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

/-- For `0 < M`, `stoMAE τ τHat = 0` iff every trial has exact STO recovery. -/
theorem stoMAE_eq_zero_iff {M : ℕ} (hM : 0 < M) (τ τHat : Fin M → ℤ) :
    stoMAE τ τHat = 0 ↔ ∀ m : Fin M, τ m = τHat m := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [stoMAE_apply, div_eq_zero_iff, or_iff_left hM'.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, abs_eq_zero, sub_eq_zero, Int.cast_inj]

/-- Expected pre-transition sample variance at candidate transition `n₀` when the true transition
is `n₀True` with segment powers `σ₁Sq` (for `n < n₀True`) and `σ₂Sq` (for `n₀True ≤ n`). -/
noncomputable def populationPreVariance (n₀True : ℕ) (σ₁Sq σ₂Sq : ℝ) (n₀ : ℕ) : ℝ :=
  if n₀ ≤ n₀True then σ₁Sq
  else (((n₀True : ℝ) * σ₁Sq + ((n₀ - n₀True : ℕ) : ℝ) * σ₂Sq) / (n₀ : ℝ))

/-- Definitional unfolding of `populationPreVariance`. -/
lemma populationPreVariance_def (n₀True : ℕ) (σ₁Sq σ₂Sq : ℝ) (n₀ : ℕ) :
    populationPreVariance n₀True σ₁Sq σ₂Sq n₀ =
      if n₀ ≤ n₀True then σ₁Sq
      else (((n₀True : ℝ) * σ₁Sq + ((n₀ - n₀True : ℕ) : ℝ) * σ₂Sq) / (n₀ : ℝ)) := rfl

/-- Expected post-transition sample variance at candidate transition `n₀` when the true
transition is `n₀True` with segment powers `σ₁Sq` and `σ₂Sq`. -/
noncomputable def populationPostVariance (Np n₀True : ℕ) (σ₁Sq σ₂Sq : ℝ) (n₀ : ℕ) : ℝ :=
  if n₀ ≤ n₀True then
    (((n₀True - n₀ : ℕ) : ℝ) * σ₁Sq + ((Np - n₀True : ℕ) : ℝ) * σ₂Sq) / ((Np - n₀ : ℕ) : ℝ)
  else σ₂Sq

/-- Definitional unfolding of `populationPostVariance`. -/
lemma populationPostVariance_def (Np n₀True : ℕ) (σ₁Sq σ₂Sq : ℝ) (n₀ : ℕ) :
    populationPostVariance Np n₀True σ₁Sq σ₂Sq n₀ =
      if n₀ ≤ n₀True then
        (((n₀True - n₀ : ℕ) : ℝ) * σ₁Sq + ((Np - n₀True : ℕ) : ℝ) * σ₂Sq) / ((Np - n₀ : ℕ) : ℝ)
      else σ₂Sq := rfl

/-- Scaled population profile log-likelihood contrast `(1 / L) E[profileLogLikelihood]` as a
function of candidate transition `n₀`. -/
noncomputable def populationProfileContrast (Np n₀True : ℕ) (σ₁Sq σ₂Sq : ℝ) (n₀ : ℕ) : ℝ :=
  -(n₀ : ℝ) * Real.log (populationPreVariance n₀True σ₁Sq σ₂Sq n₀) -
    ((Np - n₀ : ℕ) : ℝ) * Real.log (populationPostVariance Np n₀True σ₁Sq σ₂Sq n₀)

/-- Definitional unfolding of `populationProfileContrast`. -/
lemma populationProfileContrast_def (Np n₀True : ℕ) (σ₁Sq σ₂Sq : ℝ) (n₀ : ℕ) :
    populationProfileContrast Np n₀True σ₁Sq σ₂Sq n₀ =
      -(n₀ : ℝ) * Real.log (populationPreVariance n₀True σ₁Sq σ₂Sq n₀) -
        ((Np - n₀ : ℕ) : ℝ) * Real.log (populationPostVariance Np n₀True σ₁Sq σ₂Sq n₀) := rfl

@[simp, grind =]
lemma populationProfileContrast_apply (Np n₀True : ℕ) (σ₁Sq σ₂Sq : ℝ) (n₀ : ℕ) :
    populationProfileContrast Np n₀True σ₁Sq σ₂Sq n₀ =
      -(n₀ : ℝ) * Real.log (populationPreVariance n₀True σ₁Sq σ₂Sq n₀) -
        ((Np - n₀ : ℕ) : ℝ) * Real.log (populationPostVariance Np n₀True σ₁Sq σ₂Sq n₀) := rfl

private lemma weighted_log_strict_concave {a b : ℝ} {x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    a * Real.log x + b * Real.log y <
      (a + b) * Real.log ((a * x + b * y) / (a + b)) := by
  have hab : 0 < a + b := add_pos ha hb
  have hconc := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hy)
    hxy (div_pos ha hab) (div_pos hb hab) (by field_simp)
  simp only [smul_eq_mul] at hconc
  rw [show a / (a + b) * x + b / (a + b) * y = (a * x + b * y) / (a + b) by field_simp] at hconc
  have hmul := mul_lt_mul_of_pos_left hconc hab
  calc a * Real.log x + b * Real.log y
      = (a + b) * (a / (a + b) * Real.log x + b / (a + b) * Real.log y) := by field_simp
    _ < (a + b) * Real.log ((a * x + b * y) / (a + b)) := hmul

/-- Strict global maximality of the true transition point `n₀True` in the population profile
contrast whenever `σ₁Sq ≠ σ₂Sq` and `n₀True ∈ fullCandidateSet Np`. -/
theorem populationProfileContrast_lt_true {Np n₀True n₀ : ℕ}
    {σ₁Sq σ₂Sq : ℝ} (hσ₁ : 0 < σ₁Sq) (hσ₂ : 0 < σ₂Sq) (hne : σ₁Sq ≠ σ₂Sq)
    (htrue : n₀True ∈ fullCandidateSet Np) (hn₀ : n₀ ∈ fullCandidateSet Np)
    (hdiff : n₀ ≠ n₀True) :
    populationProfileContrast Np n₀True σ₁Sq σ₂Sq n₀ <
      populationProfileContrast Np n₀True σ₁Sq σ₂Sq n₀True := by
  rw [mem_fullCandidateSet_iff] at htrue hn₀
  have htrue_lt : n₀True < Np := by omega
  have hn₀_lt : n₀ < Np := by omega
  simp only [populationProfileContrast_apply, populationPreVariance_def,
    populationPostVariance_def, ite_eq_left (le_refl n₀True), Nat.sub_self, Nat.cast_zero,
    zero_mul, zero_add]
  have htrue_self : ((Np - n₀True : ℕ) : ℝ) * σ₂Sq / ((Np - n₀True : ℕ) : ℝ) = σ₂Sq := by
    have hpos : ((Np - n₀True : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.sub_pos_of_lt htrue_lt)).ne'
    field_simp
  rw [htrue_self]
  rcases lt_or_gt_of_ne hdiff with hlt | hgt
  · simp only [ite_eq_left hlt.le]
    have hconc := weighted_log_strict_concave
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt) : (0 : ℝ) < ((n₀True - n₀ : ℕ) : ℝ))
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt htrue_lt)) hσ₁ hσ₂ hne
    rw [show ((n₀True - n₀ : ℕ) : ℝ) + ((Np - n₀True : ℕ) : ℝ) = ((Np - n₀ : ℕ) : ℝ) by
      exact_mod_cast (by omega : (n₀True - n₀) + (Np - n₀True) = Np - n₀)] at hconc
    rw [show (n₀True : ℝ) = (n₀ : ℝ) + ((n₀True - n₀ : ℕ) : ℝ) by
      exact_mod_cast (by omega : n₀True = n₀ + (n₀True - n₀))]
    linarith
  · simp only [ite_eq_right (not_le.mpr hgt)]
    have hconc := weighted_log_strict_concave (Nat.cast_pos.mpr htrue.1)
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hgt) : (0 : ℝ) < ((n₀ - n₀True : ℕ) : ℝ)) hσ₁ hσ₂ hne
    rw [show (n₀True : ℝ) + ((n₀ - n₀True : ℕ) : ℝ) = (n₀ : ℝ) by
      exact_mod_cast (by omega : n₀True + (n₀ - n₀True) = n₀)] at hconc
    rw [show ((Np - n₀True : ℕ) : ℝ) = ((n₀ - n₀True : ℕ) : ℝ) + ((Np - n₀ : ℕ) : ℝ) by
      exact_mod_cast (by omega : Np - n₀True = (n₀ - n₀True) + (Np - n₀))]
    linarith

private lemma populationPreVariance_pos {n₀True n₀ : ℕ} {σ₁Sq σ₂Sq : ℝ}
    (hσ₁ : 0 < σ₁Sq) (hσ₂ : 0 < σ₂Sq) (hn₀ : 0 < n₀) (htrue : 0 < n₀True) :
    0 < populationPreVariance n₀True σ₁Sq σ₂Sq n₀ := by
  rw [populationPreVariance_def]
  split_ifs with h
  · exact hσ₁
  · have hn₀' : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
    have htrue' : (0 : ℝ) < n₀True := Nat.cast_pos.mpr htrue
    have hnum : 0 < (n₀True : ℝ) * σ₁Sq + ((n₀ - n₀True : ℕ) : ℝ) * σ₂Sq :=
      add_pos_of_pos_of_nonneg (mul_pos htrue' hσ₁) (mul_nonneg (Nat.cast_nonneg _) hσ₂.le)
    exact div_pos hnum hn₀'

private lemma populationPostVariance_pos {Np n₀True n₀ : ℕ} {σ₁Sq σ₂Sq : ℝ}
    (hσ₁ : 0 < σ₁Sq) (hσ₂ : 0 < σ₂Sq) (hn₀ : n₀ < Np) (htrue : n₀True < Np) :
    0 < populationPostVariance Np n₀True σ₁Sq σ₂Sq n₀ := by
  rw [populationPostVariance_def]
  split_ifs with h
  · have hrem : (0 : ℝ) < ((Np - n₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn₀)
    have hrem_true : (0 : ℝ) < ((Np - n₀True : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt htrue)
    have hnum : 0 < ((n₀True - n₀ : ℕ) : ℝ) * σ₁Sq + ((Np - n₀True : ℕ) : ℝ) * σ₂Sq :=
      add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hσ₁.le) (mul_pos hrem_true hσ₂)
    exact div_pos hnum hrem
  · exact hσ₂

private lemma populationPreVariance_eq_avg {Np n₀True n₀ : ℕ} (σ₁Sq σ₂Sq : ℝ)
    (hn₀ : 0 < n₀) (hn₀_le : n₀ ≤ Np) (htrue : n₀True ≤ Np) :
    populationPreVariance n₀True σ₁Sq σ₂Sq n₀ =
      (∑ n ∈ Finset.univ.filter (fun n : Fin Np ↦ (n : ℕ) < n₀),
        if (n : ℕ) < n₀True then σ₁Sq else σ₂Sq) / (n₀ : ℝ) := by
  have hn₀_ne : (n₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn₀).ne'
  let A := Finset.univ.filter fun n : Fin Np ↦ (n : ℕ) < n₀
  have hsplit := Finset.sum_filter_add_sum_filter_not A
    (fun n : Fin Np ↦ (n : ℕ) < n₀True) (fun n ↦ if (n : ℕ) < n₀True then σ₁Sq else σ₂Sq)
  have hsum1 : ∑ n ∈ A.filter (fun n : Fin Np ↦ (n : ℕ) < n₀True),
      (if (n : ℕ) < n₀True then σ₁Sq else σ₂Sq) =
      ((A.filter (fun n : Fin Np ↦ (n : ℕ) < n₀True)).card : ℝ) * σ₁Sq := by
    rw [Finset.sum_congr rfl fun n hn ↦ ite_eq_left (Finset.mem_filter.mp hn).2,
      Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ n ∈ A.filter (fun n : Fin Np ↦ ¬ (n : ℕ) < n₀True),
      (if (n : ℕ) < n₀True then σ₁Sq else σ₂Sq) =
      ((A.filter (fun n : Fin Np ↦ ¬ (n : ℕ) < n₀True)).card : ℝ) * σ₂Sq := by
    rw [Finset.sum_congr rfl fun n hn ↦ ite_eq_right (Finset.mem_filter.mp hn).2,
      Finset.sum_const, nsmul_eq_mul]
  rw [show (∑ n ∈ A, if (n : ℕ) < n₀True then σ₁Sq else σ₂Sq) = _ from
      hsplit.symm.trans (congrArg₂ (· + ·) hsum1 hsum2), populationPreVariance_def]
  split_ifs with hle
  · have hc1 : A.filter (fun n : Fin Np ↦ (n : ℕ) < n₀True) = A := by
      ext n; simp only [Finset.mem_filter, A, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      exact fun hn ↦ lt_of_lt_of_le hn hle
    have hc2 : A.filter (fun n : Fin Np ↦ ¬ (n : ℕ) < n₀True) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun n hn ↦ not_not.mpr (lt_of_lt_of_le (Finset.mem_filter.mp hn).2 hle)
    rw [hc1, hc2, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero,
      card_filter_lt_eq hn₀_le, mul_div_cancel_left₀ _ hn₀_ne]
  · have hc1_set : A.filter (fun n : Fin Np ↦ (n : ℕ) < n₀True) =
        Finset.univ.filter fun n : Fin Np ↦ (n : ℕ) < n₀True := by
      ext n; simp only [Finset.mem_filter, A, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      exact fun hn ↦ lt_trans hn (not_le.mp hle)
    have hc1 : (A.filter (fun n : Fin Np ↦ (n : ℕ) < n₀True)).card = n₀True := by
      rw [hc1_set, card_filter_lt_eq htrue]
    have hcard_sum : (A.filter (fun n : Fin Np ↦ (n : ℕ) < n₀True)).card +
        (A.filter (fun n : Fin Np ↦ ¬ (n : ℕ) < n₀True)).card = A.card := by
      simp only [Finset.card_filter_add_card_filter_not]
    have hA : A.card = n₀ := card_filter_lt_eq hn₀_le
    have hc2 : (A.filter (fun n : Fin Np ↦ ¬ (n : ℕ) < n₀True)).card = n₀ - n₀True := by omega
    rw [hc1, hc2]

private lemma populationPostVariance_eq_avg {Np n₀True n₀ : ℕ} (σ₁Sq σ₂Sq : ℝ)
    (hn₀_lt : n₀ < Np) (htrue : n₀True ≤ Np) :
    populationPostVariance Np n₀True σ₁Sq σ₂Sq n₀ =
      (∑ n ∈ Finset.univ.filter (fun n : Fin Np ↦ n₀ ≤ (n : ℕ)),
        if (n : ℕ) < n₀True then σ₁Sq else σ₂Sq) / ((Np - n₀ : ℕ) : ℝ) := by
  have hrem_ne : ((Np - n₀ : ℕ) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn₀_lt)).ne'
  let B := Finset.univ.filter fun n : Fin Np ↦ n₀ ≤ (n : ℕ)
  have hsplit := Finset.sum_filter_add_sum_filter_not B
    (fun n : Fin Np ↦ (n : ℕ) < n₀True) (fun n ↦ if (n : ℕ) < n₀True then σ₁Sq else σ₂Sq)
  have hsum1 : ∑ n ∈ B.filter (fun n : Fin Np ↦ (n : ℕ) < n₀True),
      (if (n : ℕ) < n₀True then σ₁Sq else σ₂Sq) =
      ((B.filter (fun n : Fin Np ↦ (n : ℕ) < n₀True)).card : ℝ) * σ₁Sq := by
    rw [Finset.sum_congr rfl fun n hn ↦ ite_eq_left (Finset.mem_filter.mp hn).2,
      Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ n ∈ B.filter (fun n : Fin Np ↦ ¬ (n : ℕ) < n₀True),
      (if (n : ℕ) < n₀True then σ₁Sq else σ₂Sq) =
      ((B.filter (fun n : Fin Np ↦ ¬ (n : ℕ) < n₀True)).card : ℝ) * σ₂Sq := by
    rw [Finset.sum_congr rfl fun n hn ↦ ite_eq_right (Finset.mem_filter.mp hn).2,
      Finset.sum_const, nsmul_eq_mul]
  rw [show (∑ n ∈ B, if (n : ℕ) < n₀True then σ₁Sq else σ₂Sq) = _ from
      hsplit.symm.trans (congrArg₂ (· + ·) hsum1 hsum2), populationPostVariance_def]
  split_ifs with hle
  · have hc2_set : B.filter (fun n : Fin Np ↦ ¬ (n : ℕ) < n₀True) =
        Finset.univ.filter fun n : Fin Np ↦ n₀True ≤ (n : ℕ) := by
      ext n; simp only [Finset.mem_filter, B, Finset.mem_univ, true_and, not_lt]
      exact ⟨fun hn ↦ hn.2, fun hn ↦ ⟨le_trans hle hn, hn⟩⟩
    have hc2 : (B.filter (fun n : Fin Np ↦ ¬ (n : ℕ) < n₀True)).card = Np - n₀True := by
      rw [hc2_set, card_filter_ge_eq htrue]
    have hcard_sum : (B.filter (fun n : Fin Np ↦ (n : ℕ) < n₀True)).card +
        (B.filter (fun n : Fin Np ↦ ¬ (n : ℕ) < n₀True)).card = B.card :=
      B.card_filter_add_card_filter_not (fun n : Fin Np ↦ (n : ℕ) < n₀True)
    have hB : B.card = Np - n₀ := card_filter_ge_eq hn₀_lt.le
    have hc1 : (B.filter (fun n : Fin Np ↦ (n : ℕ) < n₀True)).card = n₀True - n₀ := by omega
    rw [hc1, hc2]
  · have hc1 : B.filter (fun n : Fin Np ↦ (n : ℕ) < n₀True) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn; have := (Finset.mem_filter.mp hn).2; omega
    have hc2 : B.filter (fun n : Fin Np ↦ ¬ (n : ℕ) < n₀True) = B := by
      ext n; simp only [Finset.mem_filter, B, Finset.mem_univ, true_and, and_iff_left_iff_imp,
        not_lt]
      exact fun hn ↦ le_trans (le_of_lt (not_le.mp hle)) hn
    rw [hc1, hc2, Finset.card_empty, Nat.cast_zero, zero_mul, zero_add,
      card_filter_ge_eq hn₀_lt.le, mul_div_cancel_left₀ _ hrem_ne]

private lemma sum_fin_eq_sum_range {α : Type*} [AddCommMonoid α] (L : ℕ) (f : ℕ → α) :
    (∑ l : Fin L, f l.1) = ∑ l ∈ Finset.range L, f l := by
  rw [Fin.sum_univ_eq_sum_range]

private lemma tendsto_finset_sum_of_forall {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun L ↦ ∑ i ∈ s, f i L) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using h1.add h2

/-- Almost-sure convergence of the scaled profile log-likelihood to the population contrast and
consequent almost-sure exact recovery of `trueTransitionOfSTO Np τ` and `τ` as `L → ∞`. -/
theorem ae_eventually_fullMLEEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Np : ℕ} {τ : ℤ} (hτ_ne : τ ≠ 0) (hbound : 2 * |τ| < (Np : ℤ))
    (Y : ℕ → Fin Np → Ω → ℂ)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on fun l ω n ↦ Y l n ω))
    (hident : ∀ l, IdentDistrib (fun ω n ↦ Y l n ω) (fun ω n ↦ Y 0 n ω) P P)
    {σ₁Sq σ₂Sq : ℝ} (hσ₁ : 0 < σ₁Sq) (hσ₂ : 0 < σ₂Sq) (hne : σ₁Sq ≠ σ₂Sq)
    (hint : ∀ n : Fin Np, Integrable (fun ω ↦ ‖Y 0 n ω‖ ^ 2) P)
    (hmean : ∀ n : Fin Np, ∫ ω, ‖Y 0 n ω‖ ^ 2 ∂P =
      if (n : ℕ) < trueTransitionOfSTO Np τ then σ₁Sq else σ₂Sq) :
    ∀ᵐ ω ∂P, ∀ᶠ L : ℕ in atTop,
      estimatedTransitionFull (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) =
          trueTransitionOfSTO Np τ ∧
        fullMLEEstimator (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) = τ := by
  set n₀True := trueTransitionOfSTO Np τ
  obtain ⟨htrue_mem, hrec_τ, _⟩ := stoFromTransition_trueTransitionOfSTO hτ_ne hbound
  have htrue_bounds := mem_fullCandidateSet_iff.mp htrue_mem
  have htrue_lt : n₀True < Np := by omega
  have hcoord : ∀ n : Fin Np, ∀ᵐ ω ∂P,
      Tendsto (fun L : ℕ ↦ (∑ l ∈ Finset.range L, ‖Y l n ω‖ ^ 2) / (L : ℝ))
        atTop (𝓝 (if (n : ℕ) < n₀True then σ₁Sq else σ₂Sq)) := by
    intro n
    let g : (Fin Np → ℂ) → ℝ := fun v ↦ ‖v n‖ ^ 2
    have hg_meas : Measurable g :=
      ((continuous_norm.comp (continuous_apply n)).pow 2).measurable
    have hind_n : Pairwise ((· ⟂ᵢ[P] ·) on fun l ω ↦ ‖Y l n ω‖ ^ 2) := by
      intro i j hij
      exact (hindep hij).comp hg_meas hg_meas
    have hident_n : ∀ l, IdentDistrib (fun ω ↦ ‖Y l n ω‖ ^ 2) (fun ω ↦ ‖Y 0 n ω‖ ^ 2) P P := by
      intro l
      exact (hident l).comp hg_meas
    have hsl := strong_law_ae_real (fun l ω ↦ ‖Y l n ω‖ ^ 2) (hint n) hind_n hident_n
    rwa [hmean n] at hsl
  have h_all_coords : ∀ᵐ ω ∂P, ∀ n : Fin Np,
      Tendsto (fun L : ℕ ↦ (∑ l ∈ Finset.range L, ‖Y l n ω‖ ^ 2) / (L : ℝ))
        atTop (𝓝 (if (n : ℕ) < n₀True then σ₁Sq else σ₂Sq)) :=
    ae_all_iff.mpr hcoord
  filter_upwards [h_all_coords] with ω hω
  have hprof_lim : ∀ m ∈ fullCandidateSet Np,
      Tendsto (fun L : ℕ ↦
          profileLogLikelihood (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) m / (L : ℝ))
        atTop (𝓝 (populationProfileContrast Np n₀True σ₁Sq σ₂Sq m)) := by
    intro m hm
    have hm_b := mem_fullCandidateSet_iff.mp hm
    have hm_pos : 0 < m := hm_b.1
    have hm_lt : m < Np := by omega
    have hv1 : Tendsto (fun L : ℕ ↦
        varianceMLE1 (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) m)
        atTop (𝓝 (populationPreVariance n₀True σ₁Sq σ₂Sq m)) := by
      rw [populationPreVariance_eq_avg σ₁Sq σ₂Sq hm_pos hm_lt.le htrue_lt.le]
      have hrewrite : (fun L : ℕ ↦ varianceMLE1 (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) m) =
          fun L : ℕ ↦ (∑ n ∈ Finset.univ.filter (fun n : Fin Np ↦ (n : ℕ) < m),
            (∑ l ∈ Finset.range L, ‖Y l n ω‖ ^ 2) / (L : ℝ)) / (m : ℝ) := by
        ext L
        simp only [varianceMLE1_apply, preTransitionEnergy_apply]
        rw [Finset.sum_comm, ← Finset.sum_div, div_div]
        congr 1
        exact Finset.sum_congr rfl fun n _ ↦ sum_fin_eq_sum_range L fun l ↦ ‖Y l n ω‖ ^ 2
      rw [hrewrite]
      exact (tendsto_finset_sum_of_forall _ fun n _ ↦ hω n).div_const (m : ℝ)
    have hv2 : Tendsto (fun L : ℕ ↦
        varianceMLE2 (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) m)
        atTop (𝓝 (populationPostVariance Np n₀True σ₁Sq σ₂Sq m)) := by
      rw [populationPostVariance_eq_avg σ₁Sq σ₂Sq hm_lt htrue_lt.le]
      have hrewrite : (fun L : ℕ ↦ varianceMLE2 (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) m) =
          fun L : ℕ ↦ (∑ n ∈ Finset.univ.filter (fun n : Fin Np ↦ m ≤ (n : ℕ)),
            (∑ l ∈ Finset.range L, ‖Y l n ω‖ ^ 2) / (L : ℝ)) / ((Np - m : ℕ) : ℝ) := by
        ext L
        simp only [varianceMLE2_apply, postTransitionEnergy_apply]
        rw [Finset.sum_comm, ← Finset.sum_div, div_div]
        congr 1
        exact Finset.sum_congr rfl fun n _ ↦ sum_fin_eq_sum_range L fun l ↦ ‖Y l n ω‖ ^ 2
      rw [hrewrite]
      exact (tendsto_finset_sum_of_forall _ fun n _ ↦ hω n).div_const ((Np - m : ℕ) : ℝ)
    have hlog1 := hv1.log (populationPreVariance_pos hσ₁ hσ₂ hm_pos htrue_bounds.1).ne'
    have hlog2 := hv2.log (populationPostVariance_pos hσ₁ hσ₂ hm_lt htrue_lt).ne'
    have hcomb := (hlog1.const_mul (-(m : ℝ))).sub (hlog2.const_mul ((Np - m : ℕ) : ℝ))
    have hev : (fun L : ℕ ↦
        -(m : ℝ) * Real.log (varianceMLE1 (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) m) -
          ((Np - m : ℕ) : ℝ) *
            Real.log (varianceMLE2 (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) m))
        =ᶠ[atTop] fun L : ℕ ↦
          profileLogLikelihood (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) m / (L : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with L hL
      have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
      simp only [profileLogLikelihood_apply]
      field_simp
    exact hcomb.congr' hev
  have hpair : ∀ m ∈ fullCandidateSet Np, m ≠ n₀True → ∀ᶠ L : ℕ in atTop,
      profileLogLikelihood (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) m <
        profileLogLikelihood (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) n₀True := by
    intro m hm hdiff
    have hgap := populationProfileContrast_lt_true hσ₁ hσ₂ hne htrue_mem hm hdiff
    have hlim_m := hprof_lim m hm
    have hlim_t := hprof_lim n₀True htrue_mem
    have hdiff_lim := hlim_t.sub hlim_m
    have hpos_lim : 0 < populationProfileContrast Np n₀True σ₁Sq σ₂Sq n₀True -
        populationProfileContrast Np n₀True σ₁Sq σ₂Sq m := sub_pos.mpr hgap
    have hev_pos := hdiff_lim.eventually (Ioi_mem_nhds hpos_lim)
    filter_upwards [hev_pos, eventually_ge_atTop 1] with L hL_ineq hL1
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL1
    have hsub_pos : 0 < (profileLogLikelihood (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) n₀True -
        profileLogLikelihood (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) m) / (L : ℝ) := by
      rw [sub_div]
      exact hL_ineq
    have hnum_pos : 0 < profileLogLikelihood (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) n₀True -
        profileLogLikelihood (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) m :=
      (div_pos_iff_of_pos_right hL_pos).mp hsub_pos
    linarith
  have hall_pair : ∀ᶠ L : ℕ in atTop, ∀ m ∈ fullCandidateSet Np, m ≠ n₀True →
      profileLogLikelihood (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) m <
        profileLogLikelihood (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) n₀True := by
    rw [eventually_all_finset]
    intro m hm
    by_cases hdiff : m = n₀True
    · exact Eventually.of_forall fun _ h ↦ absurd hdiff h
    · exact Eventually.mono (hpair m hm hdiff) fun _ h _ ↦ h
  filter_upwards [hall_pair] with L hL_strict
  have hest : estimatedTransitionFull (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) = n₀True :=
    argmaxNatOn_eq_of_strict_max _ htrue_mem hL_strict
  refine ⟨hest, ?_⟩
  rw [fullMLEEstimator_def, hest, hrec_τ]

/-- Almost-sure exact STO recovery for `paperMLEEstimator` when the true STO satisfies `2 ≤ |τ|`
(or `0 < τ` with `3 ≤ Np`) and `2 * |τ| < Np`. -/
theorem ae_eventually_paperMLEEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Np : ℕ} {τ : ℤ} (hτ_ne : τ ≠ 0) (hbound : 2 * |τ| < (Np : ℤ))
    (hpaper : 2 ≤ |τ| ∨ (0 < τ ∧ 3 ≤ Np))
    (Y : ℕ → Fin Np → Ω → ℂ)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on fun l ω n ↦ Y l n ω))
    (hident : ∀ l, IdentDistrib (fun ω n ↦ Y l n ω) (fun ω n ↦ Y 0 n ω) P P)
    {σ₁Sq σ₂Sq : ℝ} (hσ₁ : 0 < σ₁Sq) (hσ₂ : 0 < σ₂Sq) (hne : σ₁Sq ≠ σ₂Sq)
    (hint : ∀ n : Fin Np, Integrable (fun ω ↦ ‖Y 0 n ω‖ ^ 2) P)
    (hmean : ∀ n : Fin Np, ∫ ω, ‖Y 0 n ω‖ ^ 2 ∂P =
      if (n : ℕ) < trueTransitionOfSTO Np τ then σ₁Sq else σ₂Sq) :
    ∀ᵐ ω ∂P, ∀ᶠ L : ℕ in atTop,
      estimatedTransitionPaper (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) =
          trueTransitionOfSTO Np τ ∧
        paperMLEEstimator (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) = τ ∧
        stoEstimationError τ (paperMLEEstimator (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω)) = 0 := by
  set n₀True := trueTransitionOfSTO Np τ
  obtain ⟨_, hrec_τ, htrue_paper_fn⟩ := stoFromTransition_trueTransitionOfSTO hτ_ne hbound
  have htrue_paper : n₀True ∈ paperCandidateSet Np := htrue_paper_fn hpaper
  have hfull := ae_eventually_fullMLEEstimator_eq hτ_ne hbound Y hindep hident hσ₁ hσ₂ hne
    hint hmean
  filter_upwards [hfull] with ω hω
  filter_upwards [hω] with L ⟨hL_full, _⟩
  have hL_paper :
      estimatedTransitionPaper (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) = n₀True := by
    rw [estimatedTransitionPaper_def]
    exact argmaxNatOn_eq_of_subset (paperCandidateSet_subset_fullCandidateSet Np) htrue_paper
      hL_full
  refine ⟨hL_paper, ?_, ?_⟩
  · rw [paperMLEEstimator_def, hL_paper, hrec_τ]
  · rw [stoEstimationError_apply, paperMLEEstimator_def, hL_paper, hrec_τ, sub_self]

/-- `trueTransitionOfSTO Np τ` coincides with `stoTransitionIndex Np τ` from `SystemModel`. -/
theorem trueTransitionOfSTO_eq_stoTransitionIndex (Np : ℕ) (τ : ℤ) :
    trueTransitionOfSTO Np τ = stoTransitionIndex Np τ := by
  rw [trueTransitionOfSTO_def, stoTransitionIndex_def]

/-- Exact second-moment identity on a single pilot row distributed according to `SystemModel`. -/
theorem integral_norm_sq_pilotRow {Np : ℕ} (n₀ : ℕ) {σ₁Sq σ₂Sq : ℝ}
    (hσ₁ : 0 ≤ σ₁Sq) (hσ₂ : 0 ≤ σ₂Sq) (n : Fin Np) :
    Integrable (fun y : Fin Np → ℂ ↦ ‖y n‖ ^ 2)
        (Measure.pi fun m : Fin Np ↦
          circularComplexGaussian (if (m : ℕ) < n₀ then σ₁Sq else σ₂Sq)) ∧
      ∫ y : Fin Np → ℂ, ‖y n‖ ^ 2
        ∂(Measure.pi fun m : Fin Np ↦
          circularComplexGaussian (if (m : ℕ) < n₀ then σ₁Sq else σ₂Sq)) =
        if (n : ℕ) < n₀ then σ₁Sq else σ₂Sq := by
  let μRow : Fin Np → Measure ℂ := fun m ↦
    circularComplexGaussian (if (m : ℕ) < n₀ then σ₁Sq else σ₂Sq)
  have hlaw : HasLaw (Function.eval n) (μRow n) (Measure.pi μRow) :=
    (measurePreserving_eval μRow n).hasLaw
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ 2) (μRow n) :=
    (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aestronglyMeasurable
  refine ⟨hlaw.integrable_comp (integrable_norm_sq_circularComplexGaussian _), ?_⟩
  rw [show (fun y : Fin Np → ℂ ↦ ‖y n‖ ^ 2) = (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ Function.eval n from rfl,
    hlaw.integral_comp hmeas]
  dsimp only [μRow]
  split_ifs
  · exact integral_norm_sq_circularComplexGaussian hσ₁
  · exact integral_norm_sq_circularComplexGaussian hσ₂

/-- End-to-end strong consistency connecting `SystemModel` pilot row laws to `fullMLEEstimator`
over an `AmBCChannel` with `ch.P0 ≠ ch.P1`, `0 ≤ ch.σsSq`, `0 < ch.σwSq`, and `2 * |τ| < Np`. -/
theorem ae_eventually_fullMLEEstimator_ambc_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Np : ℕ} (ch : AmBCChannel) (hs0 : 0 ≤ ch.σsSq) (hw0 : 0 < ch.σwSq) (hsep : ch.P0 ≠ ch.P1)
    {τ : ℤ} (hτ_ne : τ ≠ 0) (hbound : 2 * |τ| < (Np : ℤ))
    (Y : ℕ → Fin Np → Ω → ℂ)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on fun l ω n ↦ Y l n ω))
    (hlaw : ∀ l, HasLaw (fun ω n ↦ Y l n ω) (Measure.pi fun n : Fin Np ↦
      circularComplexGaussian (if (n : ℕ) < stoTransitionIndex Np τ then
        segmentVariance (if τ < 0 then ch.h else ch.μ) ch.σsSq ch.σwSq
      else segmentVariance (if τ < 0 then ch.μ else ch.h) ch.σsSq ch.σwSq)) P) :
    ∀ᵐ ω ∂P, ∀ᶠ L : ℕ in atTop,
      estimatedTransitionFull (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) =
          stoTransitionIndex Np τ ∧
        fullMLEEstimator (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) = τ := by
  let α₁ : ℂ := if τ < 0 then ch.h else ch.μ
  let α₂ : ℂ := if τ < 0 then ch.μ else ch.h
  let σ₁Sq : ℝ := segmentVariance α₁ ch.σsSq ch.σwSq
  let σ₂Sq : ℝ := segmentVariance α₂ ch.σsSq ch.σwSq
  have hσ₁ : 0 < σ₁Sq := segmentVariance_pos α₁ hs0 hw0
  have hσ₂ : 0 < σ₂Sq := segmentVariance_pos α₂ hs0 hw0
  have hne : σ₁Sq ≠ σ₂Sq := by
    have hseg_h : segmentVariance ch.h ch.σsSq ch.σwSq = ch.P0 := by
      rw [segmentVariance_def, AmBCChannel.P0_def, directLinkPower_def]
    have hseg_μ : segmentVariance ch.μ ch.σsSq ch.σwSq = ch.P1 := by
      rw [AmBCChannel.P1_def, backscatterLinkPower_def, ← AmBCChannel.μ_def, segmentVariance_def]
    by_cases hneg : τ < 0
    · simpa only [σ₁Sq, σ₂Sq, α₁, α₂, ite_eq_left hneg, hseg_h, hseg_μ] using hsep
    · simpa only [σ₁Sq, σ₂Sq, α₁, α₂, ite_eq_right hneg, hseg_h, hseg_μ] using hsep.symm
  have hident : ∀ l, IdentDistrib (fun ω n ↦ Y l n ω) (fun ω n ↦ Y 0 n ω) P P := fun l ↦
    ⟨(hlaw l).aemeasurable, (hlaw 0).aemeasurable, (hlaw l).map_eq.trans (hlaw 0).map_eq.symm⟩
  have hint : ∀ n : Fin Np, Integrable (fun ω ↦ ‖Y 0 n ω‖ ^ 2) P := fun n ↦
    (hlaw 0).integrable_comp (integral_norm_sq_pilotRow (stoTransitionIndex Np τ) hσ₁.le hσ₂.le n).1
  have hmean : ∀ n : Fin Np, ∫ ω, ‖Y 0 n ω‖ ^ 2 ∂P =
      if (n : ℕ) < trueTransitionOfSTO Np τ then σ₁Sq else σ₂Sq := fun n ↦ by
    have hrow := (integral_norm_sq_pilotRow (stoTransitionIndex Np τ) hσ₁.le hσ₂.le n).2
    have hm : AEStronglyMeasurable (fun y : Fin Np → ℂ ↦ ‖y n‖ ^ 2)
        (Measure.pi fun m : Fin Np ↦
          circularComplexGaussian (if (m : ℕ) < stoTransitionIndex Np τ then σ₁Sq else σ₂Sq)) :=
      (by fun_prop : Measurable fun y : Fin Np → ℂ ↦ ‖y n‖ ^ 2).aestronglyMeasurable
    rw [trueTransitionOfSTO_eq_stoTransitionIndex,
      show (fun ω ↦ ‖Y 0 n ω‖ ^ 2) = (fun y : Fin Np → ℂ ↦ ‖y n‖ ^ 2) ∘ (fun ω n ↦ Y 0 n ω)
        from rfl,
      (hlaw 0).integral_comp hm, hrow]
  simpa only [trueTransitionOfSTO_eq_stoTransitionIndex] using
    ae_eventually_fullMLEEstimator_eq hτ_ne hbound Y hindep hident hσ₁ hσ₂ hne hint hmean

end Consistency

end Papers.arxiv_2510_02981
